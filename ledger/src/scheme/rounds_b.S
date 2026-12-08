// RFC 7693 section 3.2, the twelve BLAKE2b rounds only. AAPCS, no calls.
// Each 64-bit word is a pair of registers, low word first. r0-r7 hold
// a, b, c and d of one G call, loaded from and stored back to v. r8 points
// to v, r9 to m, r10 walks the public schedule of byte offsets into m.
// r11, r12 and lr are scratch. No load address or branch depends on v or m.
.syntax unified
.thumb
.section .text.b2b_rounds,"ax",%progbits
.p2align 2
.global b2b_rounds
.type b2b_rounds,%function
.thumb_func
b2b_rounds:
    push.w {r4-r11,lr}
    sub sp, #4
    add.w r3, r2, #192
    str r3, [sp]
    mov r8, r0
    mov r9, r1
    mov r10, r2

// a, b, c and d are byte offsets of the four words in v.
.macro b2b_g a,b,c,d
    ldrd r0, r1, [r8, #\a]
    ldrd r2, r3, [r8, #\b]
    ldrd r4, r5, [r8, #\c]
    ldrd r6, r7, [r8, #\d]
    // a = a + b + m[x]
    ldrb r11, [r10], #1
    add r11, r9
    ldrd r11, r12, [r11]
    adds r0, r0, r2
    adc r1, r1, r3
    adds r0, r0, r11
    adc r1, r1, r12
    // d = (d ^ a) >>> 32 swaps the halves.
    eor r12, r6, r0
    eor r6, r7, r1
    mov r7, r12
    // c = c + d
    adds r4, r4, r6
    adc r5, r5, r7
    // b = (b ^ c) >>> 24
    eor r2, r2, r4
    eor r3, r3, r5
    lsr r12, r2, #24
    orr r12, r12, r3, lsl #8
    lsr lr, r3, #24
    orr r3, lr, r2, lsl #8
    mov r2, r12
    // a = a + b + m[y]
    ldrb r11, [r10], #1
    add r11, r9
    ldrd r11, r12, [r11]
    adds r0, r0, r2
    adc r1, r1, r3
    adds r0, r0, r11
    adc r1, r1, r12
    // d = (d ^ a) >>> 16
    eor r6, r6, r0
    eor r7, r7, r1
    lsr r12, r6, #16
    orr r12, r12, r7, lsl #16
    lsr lr, r7, #16
    orr r7, lr, r6, lsl #16
    mov r6, r12
    // c = c + d
    adds r4, r4, r6
    adc r5, r5, r7
    // b = (b ^ c) >>> 63, a left rotation by one
    eor r2, r2, r4
    eor r3, r3, r5
    lsl r12, r2, #1
    orr r12, r12, r3, lsr #31
    lsl lr, r3, #1
    orr r3, lr, r2, lsr #31
    mov r2, r12
    strd r0, r1, [r8, #\a]
    strd r2, r3, [r8, #\b]
    strd r4, r5, [r8, #\c]
    strd r6, r7, [r8, #\d]
.endm

.Lb2b_round:
    b2b_g 0, 32, 64, 96
    b2b_g 8, 40, 72, 104
    b2b_g 16, 48, 80, 112
    b2b_g 24, 56, 88, 120
    b2b_g 0, 40, 80, 120
    b2b_g 8, 48, 88, 96
    b2b_g 16, 56, 64, 104
    b2b_g 24, 32, 72, 112
    ldr r11, [sp]
    cmp r10, r11
    bne .Lb2b_round
    // Clear the scratch registers that the caller does not restore.
    movs r0, #0
    movs r1, #0
    movs r2, #0
    movs r3, #0
    mov r12, r0
    add sp, #4
    pop.w {r4-r11,pc}
.size b2b_rounds, .-b2b_rounds

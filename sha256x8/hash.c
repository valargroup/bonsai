// Namespace the upstream symbols so another SPHINCS+ library can coexist.
#define transpose bonsai_sha256_transpose
#define sha256_init8x bonsai_sha256_init8x
#define sha256_final8x bonsai_sha256_final8x
#define sha256_transform8x bonsai_sha256_transform8x
#include "vendor/sha256avx.c"

// Save the eight parallel compression states after the common first block.
void bonsai_seed8(const unsigned char prefix[64], unsigned char state[256]) {
    sha256ctx ctx;
    sha256_init8x(&ctx);
    sha256_transform8x(&ctx, prefix, prefix, prefix, prefix, prefix, prefix, prefix, prefix);
    _Static_assert(sizeof(ctx.s) == 256, "seed state ABI");
    memcpy(state, ctx.s, sizeof(ctx.s));
}

void bonsai_hash8(const unsigned char state[256], const unsigned char tails[8][42],
                  unsigned char out[8][32]) {
    sha256ctx ctx;
    memcpy(ctx.s, state, sizeof(ctx.s));
    for (int lane = 0; lane < 8; ++lane) {
        memcpy(&ctx.msgblocks[64 * lane], tails[lane], 42);
    }
    ctx.msglen = 512; // upstream counts completed blocks in bits
    ctx.datalen = 42;
    sha256_final8x(&ctx, out[0], out[1], out[2], out[3], out[4], out[5], out[6], out[7]);
}

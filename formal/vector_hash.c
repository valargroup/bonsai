/* Only the vector runner links OpenSSL 3. Proofs use the finite oracle model. */
#include <lean/lean.h>
#include <openssl/evp.h>

LEAN_EXPORT lean_obj_res zpq_vector_hash(uint8_t width, b_lean_obj_arg key,
                                         b_lean_obj_arg bytes) {
    const uint8_t *input = lean_sarray_cptr(bytes);
    size_t size = lean_sarray_size(bytes);
    size_t keylen = lean_sarray_size(key);
    if (width != 32 && width != 64) lean_internal_panic("invalid BLAKE2 width");
    lean_object *result = lean_alloc_sarray(1, width, width);
    uint8_t *out = lean_sarray_cptr(result);
    if (keylen) {
        size_t written = 0;
        if (width != 64 ||
            !EVP_Q_mac(NULL, "BLAKE2BMAC", NULL, NULL, NULL,
                       lean_sarray_cptr(key), keylen, input, size, out, width, &written) ||
            written != width)
            lean_internal_panic("keyed BLAKE2b-512 failed");
    } else {
        const EVP_MD *md = width == 32 ? EVP_blake2s256() : EVP_blake2b512();
        unsigned int written = 0;
        if (!EVP_Digest(input, size, out, &written, md, NULL) || written != width)
            lean_internal_panic("BLAKE2 digest failed");
    }
    return result;
}

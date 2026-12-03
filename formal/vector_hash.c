/* Byte-vector tests delegate only raw SHA computations to the platform library. */
#include <lean/lean.h>
#ifdef __APPLE__
#include <CommonCrypto/CommonDigest.h>
#else
#include <openssl/sha.h>
#endif

LEAN_EXPORT lean_obj_res zpq_vector_hash(uint8_t width, b_lean_obj_arg bytes) {
    const uint8_t *input = lean_sarray_cptr(bytes);
    size_t size = lean_sarray_size(bytes);
    lean_object *result = lean_alloc_sarray(1, width, width);
    uint8_t *out = lean_sarray_cptr(result);
#ifdef __APPLE__
    if (size > UINT32_MAX) lean_internal_panic("vector hash input exceeds CommonCrypto limit");
    if (width == 32) CC_SHA256(input, (CC_LONG)size, out);
    else if (width == 48) CC_SHA384(input, (CC_LONG)size, out);
    else if (width == 64) CC_SHA512(input, (CC_LONG)size, out);
#else
    if (width == 32) SHA256(input, size, out);
    else if (width == 48) SHA384(input, size, out);
    else if (width == 64) SHA512(input, size, out);
#endif
    else lean_internal_panic("invalid vector hash width");
    return result;
}

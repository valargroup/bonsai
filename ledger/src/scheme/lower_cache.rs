//! Authenticated companion cache for the pruned lower trees.
use super::cache_tag::cache_tag;
use super::*;

impl Stream {
    fn cache_position(&self, layer: u8) -> Option<(u32, u32, WotsHash)> {
        // At this point the signed child has been converted to its public leaf locally.
        if !self.path_accepted
            || usize::from(layer) >= LOWER_LAYERS
            || self.piece != FORS_TREES + 2 + 2 * usize::from(layer)
        {
            return None;
        }
        let shift: u32 = HEIGHTS[..usize::from(layer)]
            .iter()
            .copied()
            .map(u32::from)
            .sum();
        let height = HEIGHTS[usize::from(layer)];
        let index = self.address >> shift;
        // A lower tree number fits in 32 bits: the constants in `scheme.rs` check it.
        let tree = (index >> height) as u32;
        let leaf = (index & ((1 << height) - 1)) as u32;
        let mut address = tree_address(u32::from(layer), tree.into());
        address.key_pair_adrs.set(leaf);
        Some((tree, leaf, address))
    }

    /// Generates all live public leaves locally, writes them to `leaves`, and certifies only the
    /// root they give with the derived siblings above them. Returns the path and its tag, the
    /// length of both, and the bytes of `leaves` written.
    ///
    /// The leaves are folded into a stack of subtree roots as they are made, as for a FORS tree,
    /// so no second copy of them is kept.
    pub fn fill_cache(
        &mut self,
        key: &Key,
        secret: &[u8; 32],
        layer: u8,
        leaves: &mut [u8; MAX_LOWER_LEAVES * N],
    ) -> Option<([u8; CACHE_ENTRY_BYTES], usize, usize)> {
        let (tree, leaf, address) = self.cache_position(layer)?;
        let height = usize::from(HEIGHTS[usize::from(layer)]);
        let live = usize::from(LIVE_HEIGHTS[usize::from(layer)]);
        let count = 1usize << live;
        let path_bytes = height * N;
        let mut entry = [0; CACHE_ENTRY_BYTES];
        let mut stack: [Node; MAX_LOWER_HEIGHT + 1] = Default::default();
        let mut depth = 0;
        for (i, slot) in (0..count as u32).zip(leaves.chunks_exact_mut(N)) {
            let mut node = if i == leaf {
                self.message.clone()
            } else {
                key.xmss_node(&address, 0, i)
            };
            slot.copy_from_slice(&node);
            // While the node is a right child, join it with the subtree root on its left.
            let (mut z, mut index) = (0, i);
            loop {
                if index == (leaf >> z) ^ 1 {
                    entry[z * N..(z + 1) * N].copy_from_slice(&node);
                }
                if index & 1 == 0 {
                    break;
                }
                depth -= 1;
                z += 1;
                index >>= 1;
                node = key.parent(&address, z as u32, index, &stack[depth], &node);
            }
            stack[depth] = node;
            depth += 1;
        }
        let mut root = stack[0].clone();
        for h in live..height {
            let right = key.surrogate(&address, h);
            entry[h * N..(h + 1) * N].copy_from_slice(&right);
            root = key.parent(&address, h as u32 + 1, 0, &root, &right);
        }
        entry[path_bytes..path_bytes + 32].copy_from_slice(
            &cache_tag(secret, &key.public_key(), layer, tree, &root.0)
                .finalize()
                .into_bytes(),
        );
        self.message = root;
        self.piece += 1;
        Some((entry, path_bytes + 32, count * N))
    }

    /// Advances to the parent signing layer only after verifying the addressed root.
    pub fn use_cache(
        &mut self,
        key: &Key,
        secret: &[u8; 32],
        layer: u8,
        entry: &[u8],
    ) -> Option<()> {
        let (tree, leaf, address) = self.cache_position(layer)?;
        let path_bytes = usize::from(HEIGHTS[usize::from(layer)]) * N;
        if entry.len() != path_bytes + 32 {
            return None;
        }
        let (path, tag) = entry.split_at(path_bytes);
        let mut node = self.message.clone();
        for (h, bytes) in path.chunks_exact(N).enumerate() {
            node = key.join(
                &address,
                h as u32,
                leaf >> h,
                &node,
                &Node::try_from(bytes).ok()?,
            );
        }
        cache_tag(secret, &key.public_key(), layer, tree, &node.0)
            .verify_slice(tag)
            .ok()?;
        self.message = node;
        self.piece += 1;
        Some(())
    }
}

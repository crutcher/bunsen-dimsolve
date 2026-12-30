# Tensor operations, such as used in pytorch or burn

Process signatures of tensor operations, such as used in pytorch or burn, each at a fixed rank, with its options as parameters: `flatten` (`flatten`); `matmul` with equal batch dims (`matmul`); `narrow`, and a slice that runs past its dim (`narrow`); `reshape` with an inferred dim (`reshape`); `unfold` on one dim, and a dim shorter than a window rejected (`unfold`); `conv2d` with stride, padding, dilation and groups (`conv2d`); `conv_transpose2d` (`conv_transpose2d`).

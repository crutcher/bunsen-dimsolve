* [fits](fits.yaml) - Accepted: a 3×3 kernel takes 32 to 30
* [strided](strided.yaml) - Accepted: stride 2 and padding 1 take 32 to 16
* [grouped](grouped.yaml) - Accepted: 2 groups of 2 channels, with dilation 2, take 10 to 8
* [channel_mismatch](channel_mismatch.yaml) - Rejected: `x` has 4 channels, and `weight` takes 3
* [input_too_small](input_too_small.yaml) - Rejected: a 2×2 input is smaller than the 3×3 kernel

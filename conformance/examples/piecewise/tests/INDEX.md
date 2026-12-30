* [fits](fits.yaml) - Accepted: w = 9, since w = -1 fails w >= 1
* [unpadded](unpadded.yaml) - Accepted: with pad 0, h = x[0] / s = 5
* [two_solutions](two_solutions.yaml) - Rejected: w = 7 and w = 1 both hold
* [wrong_max](wrong_max.yaml) - Rejected: in both cases x[3] is 5, but max(6, 5) is 6
* [too_wide](too_wide.yaml) - Rejected: w = 21 fails narrow, and w = -13 fails w >= 1
* [zero_s](zero_s.yaml) - Not run: with pad 0 and s 0, the instance leaves h free

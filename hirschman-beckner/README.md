# The entropic uncertainty inequality on ℝ

For a Schwartz function φ with ∫|φ|² = 1,

> H(|φ|²) + H(|𝓕φ|²) ≥ log(e/2), where H(ρ) = −∫ ρ log ρ

and 𝓕 is the Fourier transform with e^(−2πixξ). In Lean: `entropic_uncertainty_real` in
[EntropicUncertainty.lean](EntropicUncertainty.lean).

Hirschman proved the inequality with 0 on the right in 1957 and conjectured the sharp constant. Beckner obtained it in 1975
from his sharp Hausdorff–Young inequality. The proof here is his: the sharp inequality is an equality at p = 2, so its
derivative there gives the entropy inequality.

**What it uses.** PaperLib proves the sharp Hausdorff–Young inequality on ℝ
(`SchwartzMap.eLpNorm_fourier_real_le_becknerYoungConst`). This file proves the step from there to the entropies.

**What it leaves out.** Functions that are not Schwartz, higher dimensions, and the fact that Gaussians give equality.

The same argument with the sharp inequality as a hypothesis, and the finite-dimensional version, are in
[spectral-arithmetic](https://github.com/LocalField/spectral-arithmetic).

Library: [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers), commit `6fbdced1be`, Lean 4.36.0.

- I. I. Hirschman, *A note on entropy*, Amer. J. Math. 79 (1957).
- W. Beckner, *Inequalities in Fourier analysis*, Ann. of Math. 102 (1975).

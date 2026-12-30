import PaperLib.Analysis.Fourier.SharpHausdorffYoung.OneDimBeckner
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Hirschman–Beckner entropic uncertainty on `ℝ`

For a Schwartz function `φ` with `∫ ‖φ‖² = 1`, the entropies of `‖φ‖²` and `‖𝓕 φ‖²` add up to at least `log (e/2)`
(`entropic_uncertainty_real`).

The proof is Beckner's. The sharp Hausdorff–Young inequality is an equality at `p = 2`, and its derivative there is the
entropy inequality. §0–§4 carry this out with the sharp inequality as a hypothesis (`entropic_uncertainty_real_of_sharpHY`).
§5 supplies the hypothesis from PaperLib's `SchwartzMap.eLpNorm_fourier_real_le_becknerYoungConst`, which is stated with
`eLpNorm` at `p : ℝ≥0∞`, by rewriting it with real integrals.
-/

namespace PaperLibFollowup.EntropicUncertainty

open MeasureTheory Filter Topology SchwartzMap
open scoped FourierTransform

noncomputable section

/-! ## §0 The constant -/

/-- Beckner's sharp Hausdorff–Young constant `A_p = (p^{1/p} / p'^{1/p'})^{1/2}`, `p' = p/(p−1)`.
Same formula as PaperLib's `becknerYoungConst`. -/
def becknerConst (p : ℝ) : ℝ := Real.sqrt (p ^ (1 / p) / (p / (p - 1)) ^ (1 - 1 / p))

/-- `log A_p`, written without square roots or powers. -/
def logBecknerConst (p : ℝ) : ℝ := 2⁻¹ * (p⁻¹ * Real.log p - (1 - p⁻¹) * Real.log (p / (p - 1)))

theorem log_becknerConst {p : ℝ} (hp : 1 < p) : Real.log (becknerConst p) = logBecknerConst p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < p / (p - 1) := div_pos hp0 (by linarith)
  have hnum : 0 < p ^ (1 / p) := Real.rpow_pos_of_pos hp0 _
  have hden : 0 < (p / (p - 1)) ^ (1 - 1 / p) := Real.rpow_pos_of_pos hq0 _
  rw [becknerConst, Real.log_sqrt (div_pos hnum hden).le, Real.log_div hnum.ne' hden.ne',
    Real.log_rpow hp0, Real.log_rpow hq0, logBecknerConst, one_div]
  ring

theorem becknerConst_pos {p : ℝ} (hp : 1 < p) : 0 < becknerConst p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < p / (p - 1) := div_pos hp0 (by linarith)
  exact Real.sqrt_pos.mpr (div_pos (Real.rpow_pos_of_pos hp0 _) (Real.rpow_pos_of_pos hq0 _))

/-- `(log A_p)'(2) = (1 − log 2)/4`. -/
theorem hasDerivAt_logBecknerConst :
    HasDerivAt logBecknerConst ((1 - Real.log 2) / 4) 2 := by
  have h1 : HasDerivAt (fun p : ℝ => p⁻¹) _ 2 := (hasDerivAt_id' (2 : ℝ)).inv (by norm_num)
  have h2 : HasDerivAt Real.log (2 : ℝ)⁻¹ 2 := Real.hasDerivAt_log (by norm_num)
  have h3 := (hasDerivAt_id' (2 : ℝ)).div ((hasDerivAt_id' (2 : ℝ)).sub_const 1) (by norm_num)
  have h4 := h3.log (by norm_num)
  have h5 := (hasDerivAt_const (2 : ℝ) (1 : ℝ)).sub h1
  have h := ((h1.mul h2).sub (h5.mul h4)).const_mul (2⁻¹ : ℝ)
  -- The combinators state pointwise function operations, so `convert` leaves the function goal.
  convert h using 1
  · rfl
  · norm_num [Pi.sub_apply, Pi.div_apply]
    ring

/-! ## §1 The pointwise domination -/

/-- For `0 ≤ t` and `3/2 ≤ p ≤ 5/2`: `t^p |log t| ≤ 2t + t^{7/2}`. -/
theorem rpow_mul_abs_log_le {t p : ℝ} (ht : 0 ≤ t) (hp1 : 3 / 2 ≤ p) (hp2 : p ≤ 5 / 2) :
    t ^ p * |Real.log t| ≤ 2 * t + t ^ (7 / 2 : ℝ) := by
  rcases ht.eq_or_lt with rfl | ht0
  · simp only [Real.log_zero, abs_zero, mul_zero]
    positivity
  have h72 : 0 ≤ t ^ (7 / 2 : ℝ) := Real.rpow_nonneg ht _
  rcases le_or_gt t 1 with ht1 | ht1
  · have hA : t ^ p ≤ t ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hp1
    have hB := Real.abs_log_mul_self_rpow_lt t (1 / 2) ht0 ht1 (by norm_num)
    rw [one_div_one_div, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht _)] at hB
    have hsplit : t ^ (3 / 2 : ℝ) = t * t ^ (1 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht0, Real.rpow_one]
    calc t ^ p * |Real.log t| ≤ t ^ (3 / 2 : ℝ) * |Real.log t| :=
          mul_le_mul_of_nonneg_right hA (abs_nonneg _)
      _ = t * (|Real.log t| * t ^ (1 / 2 : ℝ)) := by rw [hsplit]; ring
      _ ≤ t * 2 := mul_le_mul_of_nonneg_left hB.le ht0.le
      _ ≤ 2 * t + t ^ (7 / 2 : ℝ) := by linarith
  · have hA : t ^ p ≤ t ^ (5 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1.le hp2
    have hlog : |Real.log t| ≤ t := by
      rw [abs_of_nonneg (Real.log_nonneg ht1.le)]
      linarith [Real.log_le_sub_one_of_pos ht0]
    have hsplit : t ^ (7 / 2 : ℝ) = t ^ (5 / 2 : ℝ) * t := by
      rw [show (7 / 2 : ℝ) = 5 / 2 + 1 by norm_num, Real.rpow_add ht0, Real.rpow_one]
    calc t ^ p * |Real.log t| ≤ t ^ (5 / 2 : ℝ) * t :=
          mul_le_mul hA hlog (abs_nonneg _) (Real.rpow_nonneg ht _)
      _ = t ^ (7 / 2 : ℝ) := hsplit.symm
      _ ≤ 2 * t + t ^ (7 / 2 : ℝ) := by linarith

/-! ## §2 The `L^p` mass and its derivative at `p = 2` -/

/-- `N_ψ(p) = ∫ ‖ψ x‖ ^ p`. -/
def lpMass (ψ : 𝓢(ℝ, ℂ)) (p : ℝ) : ℝ := ∫ x, ‖ψ x‖ ^ p

theorem integrable_norm_rpow (ψ : 𝓢(ℝ, ℂ)) {r : ℝ} (hr : 0 < r) :
    Integrable (fun x => ‖ψ x‖ ^ r) := by
  have h := (ψ.memLp (ENNReal.ofReal r)).integrable_norm_rpow
    (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hr) ENNReal.ofReal_ne_top
  simpa [ENNReal.toReal_ofReal hr.le] using h

/-- `N_ψ'(2) = ∫ ‖ψ‖² log ‖ψ‖`, and that integrand is integrable. -/
theorem hasDerivAt_lpMass_two (ψ : 𝓢(ℝ, ℂ)) :
    Integrable (fun x => ‖ψ x‖ ^ (2 : ℝ) * Real.log ‖ψ x‖) ∧
      HasDerivAt (lpMass ψ) (∫ x, ‖ψ x‖ ^ (2 : ℝ) * Real.log ‖ψ x‖) 2 := by
  have hs : Set.Icc (3 / 2 : ℝ) (5 / 2) ∈ 𝓝 (2 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hmeas : Measurable fun x => ‖ψ x‖ := ψ.continuous.measurable.norm
  have hbound_int : Integrable (fun x => 2 * ‖ψ x‖ + ‖ψ x‖ ^ (7 / 2 : ℝ)) :=
    (ψ.integrable.norm.const_mul 2).add (integrable_norm_rpow ψ (by norm_num))
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun (p : ℝ) (x : ℝ) => ‖ψ x‖ ^ p)
    (F' := fun (p : ℝ) (x : ℝ) => ‖ψ x‖ ^ p * Real.log ‖ψ x‖)
    (bound := fun x => 2 * ‖ψ x‖ + ‖ψ x‖ ^ (7 / 2 : ℝ)) hs
    (Filter.Eventually.of_forall fun p => (hmeas.pow_const p).aestronglyMeasurable)
    (integrable_norm_rpow ψ (by norm_num))
    ((hmeas.pow_const (2 : ℝ)).mul (Real.measurable_log.comp hmeas)).aestronglyMeasurable
    ?_ hbound_int ?_
  · refine Filter.Eventually.of_forall fun x p hp => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact rpow_mul_abs_log_le (norm_nonneg _) hp.1 hp.2
  · refine Filter.Eventually.of_forall fun x p hp => ?_
    rcases (norm_nonneg (ψ x)).eq_or_lt with h0 | hpos
    · have hp0 : 0 < p := by linarith [hp.1]
      simp only [← h0, Real.log_zero, mul_zero]
      refine (hasDerivAt_const p (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hp0] with q hq
      exact Real.zero_rpow hq.ne'
    · exact (Real.hasStrictDerivAt_const_rpow hpos p).hasDerivAt

/-- `∫ negMulLog (‖ψ‖²) = −2 ∫ ‖ψ‖² log ‖ψ‖`. -/
theorem integral_negMulLog_norm_sq (ψ : 𝓢(ℝ, ℂ)) :
    ∫ x, Real.negMulLog (‖ψ x‖ ^ 2) = -2 * ∫ x, ‖ψ x‖ ^ (2 : ℝ) * Real.log ‖ψ x‖ := by
  have h : (fun x => Real.negMulLog (‖ψ x‖ ^ 2))
      = fun x => (-2 : ℝ) * (‖ψ x‖ ^ (2 : ℝ) * Real.log ‖ψ x‖) := by
    funext x
    rw [Real.negMulLog, Real.log_pow, Real.rpow_two]
    push_cast
    ring
  rw [h, integral_const_mul]

theorem lpMass_two (ψ : 𝓢(ℝ, ℂ)) : lpMass ψ 2 = ∫ x, ‖ψ x‖ ^ 2 := by
  simp only [lpMass, Real.rpow_two]

/-! ## §3 The endpoint slope -/

/-- A function `≤ 0` to the left of `a`, `= 0` at `a`, and differentiable at `a` has `f'(a) ≥ 0`. -/
theorem nonneg_deriv_of_le_zero_left {f : ℝ → ℝ} {d a : ℝ} (hf : HasDerivAt f d a) (ha : f a = 0)
    (hle : ∀ᶠ p in 𝓝[<] a, f p ≤ 0) : 0 ≤ d := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp hf
  refine ge_of_tendsto (hslope.mono_left (nhdsLT_le_nhdsNE a)) ?_
  filter_upwards [hle, self_mem_nhdsWithin] with p hp hpa
  rw [slope_def_field, ha, sub_zero]
  exact div_nonneg_of_nonpos hp (sub_nonpos.mpr (le_of_lt hpa))

/-! ## §4 The theorem, from the sharp inequality -/

/-- **Hirschman–Beckner entropic uncertainty on `ℝ`, conditional on sharp Hausdorff–Young.** -/
theorem entropic_uncertainty_real_of_sharpHY (φ : 𝓢(ℝ, ℂ)) (hφ : ∫ x, ‖φ x‖ ^ 2 = 1)
    (hBB : ∀ p : ℝ, 1 < p → p < 2 →
      (∫ ξ, ‖𝓕 φ ξ‖ ^ (p / (p - 1))) ^ (1 - 1 / p) ≤ becknerConst p * (∫ x, ‖φ x‖ ^ p) ^ (1 / p)) :
    Real.log (Real.exp 1 / 2) ≤
      (∫ x, Real.negMulLog (‖φ x‖ ^ 2)) + ∫ ξ, Real.negMulLog (‖𝓕 φ ξ‖ ^ 2) := by
  have hN := (hasDerivAt_lpMass_two φ).2
  have hNF := (hasDerivAt_lpMass_two (𝓕 φ)).2
  have hH : (∫ x, Real.negMulLog (‖φ x‖ ^ 2)) + ∫ ξ, Real.negMulLog (‖𝓕 φ ξ‖ ^ 2)
      = -2 * (∫ x, ‖φ x‖ ^ (2 : ℝ) * Real.log ‖φ x‖)
        + -2 * ∫ ξ, ‖𝓕 φ ξ‖ ^ (2 : ℝ) * Real.log ‖𝓕 φ ξ‖ := by
    rw [integral_negMulLog_norm_sq φ, integral_negMulLog_norm_sq (𝓕 φ)]
  set N := lpMass φ with hNdef
  set NF := lpMass (𝓕 φ) with hNFdef
  set dN := ∫ x, ‖φ x‖ ^ (2 : ℝ) * Real.log ‖φ x‖ with hdN
  set dNF := ∫ ξ, ‖𝓕 φ ξ‖ ^ (2 : ℝ) * Real.log ‖𝓕 φ ξ‖ with hdNF
  have hN2 : N 2 = 1 := by rw [hNdef, lpMass_two, hφ]
  have hNF2 : NF 2 = 1 := by rw [hNFdef, lpMass_two, SchwartzMap.integral_norm_sq_fourier, hφ]
  -- `q(p) = p/(p−1)`, `q(2) = 2`, `q'(2) = −1`
  set q : ℝ → ℝ := fun p => p / (p - 1) with hqdef
  have hq2 : q 2 = 2 := by norm_num [hqdef]
  have hq : HasDerivAt q (-1) 2 := by
    have h := (hasDerivAt_id' (2 : ℝ)).div ((hasDerivAt_id' (2 : ℝ)).sub_const 1) (by norm_num)
    convert h using 1
    norm_num
  have hNFq : HasDerivAt (NF ∘ q) (dNF * (-1)) 2 := by
    have h := hNF
    rw [← hq2] at h
    exact h.comp 2 hq
  -- the three pieces of `Φ`
  have hA : HasDerivAt (fun p : ℝ => (1 - p⁻¹) * Real.log (NF (q p))) (-(dNF / 2)) 2 := by
    have h1 : HasDerivAt (fun p : ℝ => 1 - p⁻¹) (-(-(1 : ℝ) / 2 ^ 2)) 2 :=
      ((hasDerivAt_id' (2 : ℝ)).inv (by norm_num)).const_sub 1
    have h2 : HasDerivAt (fun p : ℝ => Real.log (NF (q p))) (dNF * (-1) / NF (q 2)) 2 :=
      hNFq.log (by rw [Function.comp_apply, hq2, hNF2]; norm_num)
    convert h1.mul h2 using 1
    simp only [hq2, hNF2, Real.log_one]
    ring
  have hB : HasDerivAt (fun p : ℝ => p⁻¹ * Real.log (N p)) (dN / 2) 2 := by
    have h1 : HasDerivAt (fun p : ℝ => p⁻¹) (-(1 : ℝ) / 2 ^ 2) 2 :=
      (hasDerivAt_id' (2 : ℝ)).inv (by norm_num)
    have h2 : HasDerivAt (fun p : ℝ => Real.log (N p)) (dN / N 2) 2 :=
      hN.log (by rw [hN2]; norm_num)
    convert h1.mul h2 using 1
    simp only [hN2, Real.log_one]
    ring
  -- `Φ(p) = (1 − 1/p) log NF(q p) − (1/p) log N(p) − log A_p`
  have hΦ := (hA.sub hB).sub hasDerivAt_logBecknerConst
  have hΦ2 : (1 - (2 : ℝ)⁻¹) * Real.log (NF (q 2)) - (2 : ℝ)⁻¹ * Real.log (N 2)
      - logBecknerConst 2 = 0 := by
    rw [hq2, hNF2, hN2]
    norm_num [logBecknerConst]
  -- `Φ ≤ 0` to the left of `2`, from sharp Hausdorff–Young
  have hNpos : ∀ᶠ p in 𝓝 (2 : ℝ), 0 < N p :=
    Filter.Tendsto.eventually hN.continuousAt (lt_mem_nhds (by rw [hN2]; norm_num))
  have hNFpos : ∀ᶠ p in 𝓝 (2 : ℝ), 0 < NF (q p) :=
    Filter.Tendsto.eventually hNFq.continuousAt
      (lt_mem_nhds (by rw [Function.comp_apply, hq2, hNF2]; norm_num))
  have hle : ∀ᶠ p in 𝓝[<] (2 : ℝ),
      (1 - p⁻¹) * Real.log (NF (q p)) - p⁻¹ * Real.log (N p) - logBecknerConst p ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsLT (show (1 : ℝ) < 2 by norm_num),
      nhdsWithin_le_nhds hNpos, nhdsWithin_le_nhds hNFpos] with p hp hNp hNFp
    have hp1 := hp.1
    have hBBp : NF (q p) ^ (1 - 1 / p) ≤ becknerConst p * N p ^ (1 / p) := hBB p hp1 hp.2
    have hL : 0 < NF (q p) ^ (1 - 1 / p) := Real.rpow_pos_of_pos hNFp _
    have hR2 : 0 < N p ^ (1 / p) := Real.rpow_pos_of_pos hNp _
    have hlog := Real.log_le_log hL hBBp
    rw [Real.log_rpow hNFp, Real.log_mul (becknerConst_pos hp1).ne' hR2.ne', Real.log_rpow hNp,
      log_becknerConst hp1] at hlog
    simp only [one_div] at hlog
    linarith
  have hd := nonneg_deriv_of_le_zero_left hΦ hΦ2 hle
  -- entropies
  rw [hH, Real.log_div (Real.exp_ne_zero 1) two_ne_zero, Real.log_exp]
  linarith


/-! ## §5 PaperLib's sharp inequality, and the theorem -/

open scoped ENNReal

theorem conjExponent_ofReal {p : ℝ} (hp : 1 < p) :
    (ENNReal.ofReal p).conjExponent = ENNReal.ofReal (p / (p - 1)) := by
  have hp1 : 0 < p - 1 := by linarith
  rw [ENNReal.conjExponent, show ENNReal.ofReal p - 1 = ENNReal.ofReal (p - 1) by
      rw [ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_one],
    ← ENNReal.ofReal_inv_of_pos hp1, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
      (inv_nonneg.mpr hp1.le)]
  congr 1
  field_simp
  ring

/-- PaperLib's sharp Hausdorff–Young, restated as `hBB` needs it (real integral powers). -/
theorem sharpHY_integral_form (φ : 𝓢(ℝ, ℂ)) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    (∫ ξ, ‖𝓕 φ ξ‖ ^ (p / (p - 1))) ^ (1 - 1 / p) ≤
      becknerConst p * (∫ x, ‖φ x‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq1 : 1 < p / (p - 1) := by rw [one_lt_div (by linarith)]; linarith
  set P : ℝ≥0∞ := ENNReal.ofReal p with hPdef
  have hP1 : 1 < P := by rw [hPdef, ← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff hp0).mpr hp1
  have hP2 : P ≤ 2 := by
    rw [hPdef, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]; exact ENNReal.ofReal_le_ofReal hp2.le
  have hPr : P.toReal = p := ENNReal.toReal_ofReal hp0.le
  have hQ : P.conjExponent = ENNReal.ofReal (p / (p - 1)) := conjExponent_ofReal hp1
  have hQr : (ENNReal.ofReal (p / (p - 1))).toReal = p / (p - 1) :=
    ENNReal.toReal_ofReal (by positivity)
  have h := SchwartzMap.eLpNorm_fourier_real_le_becknerYoungConst φ hP1 hP2
  have hPne0 : P ≠ 0 := (zero_lt_one.trans hP1).ne'
  have hQne0 : ENNReal.ofReal (p / (p - 1)) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hmem : MeasureTheory.MemLp (FourierTransform.fourier (⇑φ)) (ENNReal.ofReal (p / (p - 1))) := by
    have := SchwartzMap.memLp (𝓕 φ) (ENNReal.ofReal (p / (p - 1)))
    rwa [SchwartzMap.fourier_coe] at this
  have hmemφ : MeasureTheory.MemLp (⇑φ) P := SchwartzMap.memLp φ P
  rw [hQ, hmem.eLpNorm_eq_integral_rpow_norm hQne0 ENNReal.ofReal_ne_top,
    hmemφ.eLpNorm_eq_integral_rpow_norm hPne0 (by rw [hPdef]; exact ENNReal.ofReal_ne_top), hQr, hPr,
    ← ENNReal.ofReal_mul (le_of_lt (becknerYoungConst_pos hp1))] at h
  rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg (le_of_lt (becknerYoungConst_pos hp1))
    (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _))] at h
  have e1 : (p / (p - 1))⁻¹ = 1 - 1 / p := by field_simp
  have e2 : p⁻¹ = 1 / p := (one_div p).symm
  rw [e1, e2] at h
  exact h

/-- **Hirschman–Beckner entropic uncertainty on `ℝ`**, for Schwartz functions. -/
theorem entropic_uncertainty_real (φ : 𝓢(ℝ, ℂ)) (hφ : ∫ x, ‖φ x‖ ^ 2 = 1) :
    Real.log (Real.exp 1 / 2) ≤
      (∫ x, Real.negMulLog (‖φ x‖ ^ 2)) + ∫ ξ, Real.negMulLog (‖𝓕 φ ξ‖ ^ 2) :=
  entropic_uncertainty_real_of_sharpHY φ hφ fun _ hp1 hp2 => sharpHY_integral_form φ hp1 hp2

end

end PaperLibFollowup.EntropicUncertainty
#print axioms PaperLibFollowup.EntropicUncertainty.entropic_uncertainty_real

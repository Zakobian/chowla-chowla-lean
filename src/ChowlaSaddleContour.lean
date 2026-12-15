/-
  ChowlaSaddleContour.lean — Lean 4.36.0 + Mathlib v4.36.0
  Leibniz–FTC Strip Identity, Dominated Convergence at Critical Heights (`cut_jump_limit`),
  Sorted-List Telescoping (`strip_telescope_list`), and Exact Saddle-Point Decomposition of
  `fullLineIntegral` (even `d ≥ 4`) and `halfRayIntegral (+1) + halfRayIntegral (-1)` (odd `d ≥ 3`)
  for all real `u > 0`.

  Target toolchain: Lean 4.36.0 + Mathlib v4.36.0 (`autoImplicit = false`,
  `relaxedAutoImplicit = false`). Every public declaration depends on no axioms outside
  the standard three `[propext, Classical.choice, Quot.sound]`.
-/

import ChowlaSaddleKernels
import ChowlaPoissonSummation

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Classical Topology Real NNReal
open MeasureTheory Filter Set

noncomputable section

namespace ChowlaChowla

/-!
## Section 1: Horizontal-Ray Integrand `sheetIntegrand` & Leibniz–FTC Strip Identity
-/

/-- Canonical Laplace-transformed horizontal integrand `H_u(w) = Y(w)^L * (P'_+(Y(w)))⁻¹ * exp(-u * w)`. -/
def sheetIntegrand (d L : ℕ) (u : ℝ) (w : ℂ) : ℂ :=
  (horizSheet d w) ^ L * (phasePolyDeriv d (horizSheet d w))⁻¹ * Complex.exp (-(u : ℂ) * w)

/-- Right-half-plane saddles with strictly negative imaginary part (used for odd `d`). -/
def posReSaddlesNegIm (d : ℕ) : Finset (Fin (d - 1)) :=
  (posReSaddles d).filter fun ν => (saddleValue d 1 ν.val).im < 0

private lemma continuous_phasePolyDeriv (d : ℕ) : Continuous (phasePolyDeriv d) := by
  unfold phasePolyDeriv
  exact (continuous_const.mul (continuous_pow (d - 1))).sub continuous_const

private lemma horizSheet_phasePoly_xy {d : ℕ} (hd : 3 ≤ d) {x y : ℝ}
    (hy : Even d ∨ y ≤ 0) (hx : |y| ^ d ≤ x)
    (havoid : ∀ ν : Fin (d - 1), 0 < (saddleValue d 1 ν.val).re →
      y = (saddleValue d 1 ν.val).im → x < (saddleValue d 1 ν.val).re) :
    phasePoly d (horizSheet d ((x : ℂ) + (y : ℂ) * Complex.I)) = (x : ℂ) + (y : ℂ) * Complex.I :=
  horizSheet_phasePoly hd (by simpa using hy) (by simpa using hx) (by simpa using havoid)

private lemma sheetIntegrand_exp_re (u x y : ℝ) :
    (-(u : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)).re = -u * x := by
  simp [Complex.mul_re]

/-- Public polynomial-weighted Gamma-tail integrability on `(0, ∞)` (shared with `ChowlaPoissonSaddle`). -/
lemma integrable_rpow_mul_poly_exp_neg_s2b {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c) (m : ℕ) :
    IntegrableOn (fun r : ℝ => Real.exp (-c * r) * r ^ (κ - 1) * (1 + r) ^ m) (Ioi 0) := by
  have hbase : ∀ {a : ℝ}, 0 < a → IntegrableOn (fun r : ℝ => Real.exp (-c * r) * r ^ (a - 1)) (Ioi 0) := fun {a} ha => by
    have hc1 : IntegrableOn (fun r : ℝ => Real.exp (-(c * r)) * (c * r) ^ (a - 1)) (Ioi 0) :=
      (integrableOn_Ioi_comp_mul_left_iff (fun x : ℝ => Real.exp (-x) * x ^ (a - 1)) 0 hc).mpr
        (by simpa [mul_zero] using Real.GammaIntegral_convergent ha)
    refine IntegrableOn.congr_fun (hc1.const_mul (c ^ (-(a - 1)))) (fun r hr => ?_) measurableSet_Ioi
    have hr_pos : (0 : ℝ) < r := hr
    rw [Real.mul_rpow hc.le hr_pos.le]
    have hcancel : c ^ (-(a - 1)) * c ^ (a - 1) = 1 := by
      rw [← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero]
    calc c ^ (-(a - 1)) * (Real.exp (-(c * r)) * (c ^ (a - 1) * r ^ (a - 1)))
        = (c ^ (-(a - 1)) * c ^ (a - 1)) * (Real.exp (-c * r) * r ^ (a - 1)) := by rw [← neg_mul]; ring
      _ = Real.exp (-c * r) * r ^ (a - 1) := by rw [hcancel, one_mul]
  have hdom : IntegrableOn (fun r : ℝ => (2 : ℝ) ^ m *
      (Real.exp (-c * r) * r ^ (κ - 1) + Real.exp (-c * r) * r ^ (κ + (m : ℝ) - 1))) (Ioi 0) :=
    ((hbase hκ).add (hbase (add_pos_of_pos_of_nonneg hκ (Nat.cast_nonneg m)))).const_mul ((2 : ℝ) ^ m)
  have hcont : ContinuousOn (fun r : ℝ => Real.exp (-c * r) * r ^ (κ - 1) * (1 + r) ^ m) (Ioi 0) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (continuousOn_id.rpow_const fun _ hr => Or.inl (ne_of_gt hr))).mul
      ((continuous_const.add continuous_id).pow m).continuousOn
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr_pos : (0 : ℝ) < r := hr
  have hpoly : (1 + r) ^ m ≤ (2 : ℝ) ^ m * (1 + r ^ m) := by
    by_cases h1 : r ≤ 1
    · calc (1 + r) ^ m ≤ (2 : ℝ) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
        _ ≤ (2 : ℝ) ^ m * (1 + r ^ m) := le_mul_of_one_le_right (pow_nonneg zero_le_two m) (by linarith [pow_nonneg hr_pos.le m])
    · have hgt : 1 < r := lt_of_not_ge h1
      calc (1 + r) ^ m ≤ (2 * r) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
        _ = (2 : ℝ) ^ m * r ^ m := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ m * (1 + r ^ m) := mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg zero_le_two m)
  have hrm : r ^ (κ - 1) * r ^ m = r ^ (κ + (m : ℝ) - 1) := by
    rw [← Real.rpow_natCast r m, ← Real.rpow_add hr_pos]; congr 1; ring
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hr_pos.le _))
    (pow_nonneg (by linarith) m))]
  calc Real.exp (-c * r) * r ^ (κ - 1) * (1 + r) ^ m
      ≤ Real.exp (-c * r) * r ^ (κ - 1) * ((2 : ℝ) ^ m * (1 + r ^ m)) :=
        mul_le_mul_of_nonneg_left hpoly (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hr_pos.le _))
    _ = (2 : ℝ) ^ m * (Real.exp (-c * r) * r ^ (κ - 1) + Real.exp (-c * r) * (r ^ (κ - 1) * r ^ m)) := by ring
    _ = (2 : ℝ) ^ m * (Real.exp (-c * r) * r ^ (κ - 1) + Real.exp (-c * r) * r ^ (κ + (m : ℝ) - 1)) := by rw [hrm]

/-- Derivative of the curved left boundary `y ↦ |y|^d + i y` equals `-P'_+(-y)` in BOTH parities! -/
lemma hasDerivAt_leftCurve_eq_neg_phasePolyDeriv {d : ℕ} (hd : 3 ≤ d) {y : ℝ} (hy : Even d ∨ y < 0) :
    HasDerivAt (fun t : ℝ => ((|t| ^ d : ℝ) : ℂ) + (t : ℂ) * Complex.I)
      (-phasePolyDeriv d ((-y : ℝ) : ℂ)) y := by
  have habs_d : HasDerivAt (fun t : ℝ => |t| ^ d)
      ((d : ℝ) * (if 0 ≤ y then (1 : ℝ) else -1) * |y| ^ (d - 1)) y := by
    by_cases hy0 : 0 < y
    · have hev : (fun t : ℝ => |t| ^ d) =ᶠ[𝓝 y] fun t : ℝ => t ^ d := by
        filter_upwards [Ioi_mem_nhds hy0] with t ht
        rw [abs_of_pos ht]
      refine ((hasDerivAt_pow d y).congr_of_eventuallyEq hev).congr_deriv ?_
      simp only [hy0.le, ↓reduceIte, mul_one, abs_of_pos hy0]
    · by_cases hy_neg : y < 0
      · have hev : (fun t : ℝ => |t| ^ d) =ᶠ[𝓝 y] fun t : ℝ => (-t) ^ d := by
          filter_upwards [Iio_mem_nhds hy_neg] with t ht
          rw [abs_of_neg ht]
        have h1 : HasDerivAt (fun t : ℝ => (-t) ^ d) ((d : ℝ) * (-y) ^ (d - 1) * (-1)) y := by
          change HasDerivAt ((fun x : ℝ => x ^ d) ∘ Neg.neg) _ y
          exact ((hasDerivAt_pow d (-y)).comp y (hasDerivAt_neg y)).congr_deriv (by ring)
        refine (h1.congr_of_eventuallyEq hev).congr_deriv ?_
        simp only [not_le.mpr hy_neg, ↓reduceIte, abs_of_neg hy_neg]; ring
      · have hy_eq : y = 0 := le_antisymm (not_lt.mp hy0) (not_lt.mp hy_neg)
        rcases hy_eq with rfl
        rw [hasDerivAt_iff_tendsto_slope_zero]
        have hzero : (d : ℝ) * (if (0 : ℝ) ≤ 0 then (1 : ℝ) else -1) * |(0 : ℝ)| ^ (d - 1) = 0 := by
          rw [abs_zero, zero_pow (by omega : d - 1 ≠ 0), mul_zero]
        rw [hzero]
        have htend : Tendsto (fun t : ℝ => |t| ^ (d - 1)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
          have h0 : (|(0 : ℝ)| ^ (d - 1)) = 0 := by rw [abs_zero, zero_pow (by omega : d - 1 ≠ 0)]
          have hc : Continuous (fun t : ℝ => |t| ^ (d - 1)) := continuous_abs.pow (d - 1)
          have h1 := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
            (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
          rwa [h0] at h1
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero_norm' (a := fun t : ℝ => |t| ^ (d - 1)) ?_ htend
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht0 : t ≠ 0 := ht
        have hpow : |t| ^ d = |t| ^ (d - 1) * |t| := by
          rw [← pow_succ, show d - 1 + 1 = d by omega]
        rw [norm_norm, zero_add, abs_zero, zero_pow (by omega : d ≠ 0), sub_zero, smul_eq_mul,
          Real.norm_eq_abs, abs_mul, abs_inv, abs_pow, abs_abs, hpow, mul_left_comm,
          inv_mul_cancel₀ (abs_pos.mpr ht0).ne', mul_one]
  have hcast : HasDerivAt (fun t : ℝ => ((|t| ^ d : ℝ) : ℂ) + (t : ℂ) * Complex.I)
      ((((d : ℝ) * (if 0 ≤ y then (1 : ℝ) else -1) * |y| ^ (d - 1) : ℝ) : ℂ) + Complex.I) y := by
    have h1 := habs_d.ofReal_comp
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I y := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I
    exact h1.add h2
  refine hcast.congr_deriv ?_
  unfold phasePolyDeriv
  rw [neg_sub, sub_eq_neg_add, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, ← Complex.ofReal_neg]
  congr 1; congr 1
  rcases hy with ⟨k, hk⟩ | hlt
  · have hodd_dm1 : Odd (d - 1) := ⟨k - 1, by omega⟩
    by_cases h0 : 0 ≤ y
    · simp only [h0, ↓reduceIte, mul_one, abs_of_nonneg h0, hodd_dm1.neg_pow]; ring
    · simp only [h0, ↓reduceIte, abs_of_neg (lt_of_not_ge h0)]; ring
  · simp only [not_le.mpr hlt, ↓reduceIte, abs_of_neg hlt]; ring

/-- Uniform bound & integrability of `sheetIntegrand d L u (x + i y)` along any non-critical horizontal
ray `y` (`Even d ∨ y ≤ 0`, `IsNonCritHeight d y`, `u > 0`). -/
theorem sheetIntegrand_integrableOn {d L : ℕ} (hd : 3 ≤ d) {u y : ℝ} (hu : 0 < u)
    (hy : Even d ∨ y ≤ 0) (hnc : IsNonCritHeight d y) :
    ∃ C_y : ℝ, 0 < C_y ∧
      (∀ x : ℝ, |y| ^ d ≤ x → ‖sheetIntegrand d L u ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        C_y * (1 + x) ^ L * Real.exp (-u * x)) ∧
      IntegrableOn (fun x : ℝ => sheetIntegrand d L u ((x : ℂ) + (y : ℂ) * Complex.I)) (Ioi (|y| ^ d)) := by
  let K_y : Set ℂ := {w : ℂ | |y| ^ d ≤ w.re ∧ w.im = y}
  have hK_cl : IsClosed K_y :=
    (isClosed_le continuous_const Complex.continuous_re).inter (isClosed_eq Complex.continuous_im continuous_const)
  have hK_av : ∀ μ : Fin (d - 1), saddleValue d 1 μ.val ∉ K_y := fun μ hmem => by
    have hre : 0 < (saddleValue d 1 μ.val).re := by
      have hne := saddleValue_re_ne_zero d (by omega) 1 (Or.inl rfl) μ.val
      exact lt_of_le_of_ne (le_trans (pow_nonneg (abs_nonneg y) d) hmem.1) (Ne.symm hne)
    exact hnc μ hre hmem.2.symm
  obtain ⟨c_y, hc_y, hc_y_bd⟩ := phasePolyDeriv_uniform_lower_of_isClosed hd hK_cl hK_av
  let C_y : ℝ := (2 * (1 + |y|)) ^ L / c_y + 1
  have hbd : ∀ x : ℝ, |y| ^ d ≤ x → ‖sheetIntegrand d L u ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      C_y * (1 + x) ^ L * Real.exp (-u * x) := fun x hx => by
    have hx_nn : 0 ≤ x := le_trans (pow_nonneg (abs_nonneg y) d) hx
    have hP := horizSheet_phasePoly_xy hd hy hx (fun μ hre_μ him_μ => (hnc μ hre_μ him_μ).elim)
    have hP'_ge : c_y ≤ ‖phasePolyDeriv d (horizSheet d ((x : ℂ) + (y : ℂ) * Complex.I))‖ :=
      hc_y_bd _ (by rw [hP]; exact ⟨by simpa using hx, by simp⟩)
    have hw_le : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ x + |y| := by
      calc ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ ‖(x : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = x + |y| := by rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_of_nonneg hx_nn, Real.norm_eq_abs]
    have hY_le : ‖horizSheet d ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 2 * (1 + |y|) * (1 + x) := by
      have h1 := phasePoly_root_norm_le_linear hd hP
      nlinarith [abs_nonneg y]
    unfold sheetIntegrand
    rw [norm_mul, norm_mul, norm_pow, norm_inv, Complex.norm_exp, sheetIntegrand_exp_re]
    have hfac : ‖horizSheet d ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ L *
        ‖phasePolyDeriv d (horizSheet d ((x : ℂ) + (y : ℂ) * Complex.I))‖⁻¹ ≤
        C_y * (1 + x) ^ L := by
      calc _ ≤ (2 * (1 + |y|) * (1 + x)) ^ L * c_y⁻¹ :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hY_le L) (inv_anti₀ hc_y hP'_ge)
              (inv_nonneg.mpr (norm_nonneg _)) (pow_nonneg (by nlinarith [abs_nonneg y]) L)
        _ = ((2 * (1 + |y|)) ^ L / c_y) * (1 + x) ^ L := by rw [mul_pow, div_eq_mul_inv]; ring
        _ ≤ C_y * (1 + x) ^ L := mul_le_mul_of_nonneg_right (by dsimp [C_y]; linarith) (pow_nonneg (by linarith) L)
    exact mul_le_mul_of_nonneg_right hfac (Real.exp_pos _).le
  have hcont : ContinuousOn (fun x : ℝ => sheetIntegrand d L u ((x : ℂ) + (y : ℂ) * Complex.I)) (Ioi (|y| ^ d)) := fun x hx => by
    have hx_gt : |y| ^ d < x := hx
    obtain ⟨α, hα0, hαP, hαd⟩ := rayLift_exists hd (((|y| ^ d : ℝ) : ℂ) + (y : ℂ) * Complex.I) 1 ((-y : ℝ) : ℂ)
      (by linarith : 0 ≤ (x + 1) - |y| ^ d) (phasePoly_neg_real hd hy)
      (horizRay_avoids_saddles hd (fun μ hre_μ him_μ => (hnc μ hre_μ him_μ).elim))
    have hαc : ContinuousOn α (Icc 0 (x + 1 - |y| ^ d)) := fun s hs => (hαd s hs).continuousWithinAt
    have heq : Set.EqOn (fun t : ℝ => horizSheet d ((t : ℂ) + (y : ℂ) * Complex.I)) (fun t => α (t - |y| ^ d))
        (Icc (|y| ^ d) (x + 1)) := fun t ht =>
      horizSheet_eq_of_lift hd hy (by linarith) (fun μ hre_μ him_μ => (hnc μ hre_μ him_μ).elim)
        hα0 (fun s hs => by simpa using hαP s hs) hαc ht
    have hhs_c : ContinuousAt (fun t : ℝ => horizSheet d ((t : ℂ) + (y : ℂ) * Complex.I)) x := by
      have hg : ContinuousWithinAt (fun t : ℝ => t - |y| ^ d) (Icc (|y| ^ d) (x + 1)) x :=
        (continuous_id.sub continuous_const).continuousWithinAt
      have hmap : MapsTo (fun t : ℝ => t - |y| ^ d) (Icc (|y| ^ d) (x + 1)) (Icc 0 (x + 1 - |y| ^ d)) :=
        fun t ht => ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
      have hsub : ContinuousWithinAt (fun t : ℝ => α (t - |y| ^ d)) (Icc (|y| ^ d) (x + 1)) x :=
        (hαc (x - |y| ^ d) ⟨sub_nonneg.mpr hx_gt.le, by linarith⟩).comp_of_eq hg hmap rfl
      exact (hsub.congr heq (heq ⟨hx_gt.le, by linarith⟩)).continuousAt (Icc_mem_nhds hx_gt (lt_add_one x))
    have hP'_ne : phasePolyDeriv d (horizSheet d ((x : ℂ) + (y : ℂ) * Complex.I)) ≠ 0 := by
      have hP := horizSheet_phasePoly_xy hd hy hx_gt.le (fun μ hre_μ him_μ => (hnc μ hre_μ him_μ).elim)
      exact norm_pos_iff.mp (lt_of_lt_of_le hc_y (hc_y_bd _ (by rw [hP]; exact ⟨by simpa using hx_gt.le, by simp⟩)))
    unfold sheetIntegrand
    exact (((hhs_c.pow L).mul (((continuous_phasePolyDeriv d).continuousAt.comp hhs_c).inv₀ hP'_ne)).mul
      ((continuous_const.mul (Complex.continuous_ofReal.add continuous_const)).cexp).continuousAt).continuousWithinAt
  have hdom_int : IntegrableOn (fun x : ℝ => C_y * (1 + x) ^ L * Real.exp (-u * x)) (Ioi (|y| ^ d)) := by
    have h0 : IntegrableOn (fun x : ℝ => C_y * (Real.exp (-u * x) * x ^ ((1 : ℝ) - 1) * (1 + x) ^ L)) (Ioi 0) :=
      (integrable_rpow_mul_poly_exp_neg_s2b (κ := 1) (c := u) zero_lt_one hu L).const_mul C_y
    refine IntegrableOn.congr_fun (h0.mono_set (Ioi_subset_Ioi (pow_nonneg (abs_nonneg y) d))) (fun x _ => ?_) measurableSet_Ioi
    simp only [sub_self, Real.rpow_zero, mul_one]; ring
  exact ⟨C_y, add_pos_of_nonneg_of_pos (div_nonneg (pow_nonneg (by linarith [abs_nonneg y]) L) hc_y.le) zero_lt_one, hbd,
    hdom_int.mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => hbd x (le_of_lt hx))⟩

private lemma strip_open_band {d : ℕ} {y₁ y₂ : ℝ} (hy_ok : Even d ∨ y₂ < 0)
    (hnc : ∀ y ∈ Icc y₁ y₂, IsNonCritHeight d y) :
    ∃ η : ℝ, 0 < η ∧ (Even d ∨ y₂ + η < 0) ∧ (∀ y ∈ Icc (y₁ - η) (y₂ + η), IsNonCritHeight d y) := by
  let S_crit : Finset (Fin (d - 1)) := posReSaddles d
  let dist_y : Fin (d - 1) → ℝ := fun μ =>
    if (saddleValue d 1 μ.val).im < y₁ then y₁ - (saddleValue d 1 μ.val).im
    else (saddleValue d 1 μ.val).im - y₂
  have hdist_pos : ∀ μ ∈ S_crit, 0 < dist_y μ := fun μ hμ => by
    have hre := (Finset.mem_filter.mp hμ).2
    dsimp [dist_y]
    split_ifs with hlt
    · linarith
    · have hge : y₁ ≤ (saddleValue d 1 μ.val).im := not_lt.mp hlt
      have hgt : y₂ < (saddleValue d 1 μ.val).im := by
        by_contra hle2
        exact hnc (saddleValue d 1 μ.val).im ⟨hge, not_lt.mp hle2⟩ μ hre rfl
      linarith
  let η_c : ℝ := if h : S_crit.Nonempty then S_crit.inf' h dist_y / 2 else 1
  have hη_c : 0 < η_c := by
    dsimp [η_c]
    split_ifs with h
    · exact half_pos ((Finset.lt_inf'_iff _).mpr hdist_pos)
    · exact zero_lt_one
  let η_z : ℝ := if Even d then 1 else (-y₂) / 2
  have hη_z : 0 < η_z := by
    dsimp [η_z]
    split_ifs with hev
    · exact zero_lt_one
    · exact hy_ok.elim (fun h => (hev h).elim) (fun hlt => half_pos (neg_pos.mpr hlt))
  refine ⟨min η_c η_z, lt_min hη_c hη_z, ?_, fun y hy μ hre_μ him_μ => ?_⟩
  · by_cases hev : Even d
    · exact Or.inl hev
    · right
      have hlt : y₂ < 0 := hy_ok.resolve_left hev
      have hηz_eq : η_z = (-y₂) / 2 := by dsimp [η_z]; simp only [hev, ↓reduceIte]
      rw [hηz_eq]
      linarith [min_le_right η_c ((-y₂) / 2)]
  · have hμS : μ ∈ S_crit := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hre_μ⟩
    have hle_c : min η_c η_z ≤ η_c := min_le_left _ _
    have hinf : 2 * η_c ≤ dist_y μ := by
      dsimp [η_c]
      split_ifs with hne
      · have hle := Finset.inf'_le dist_y hμS
        linarith
      · exact (hne ⟨μ, hμS⟩).elim
    dsimp [dist_y] at hinf
    rw [← him_μ] at hinf
    split_ifs at hinf with hlt
    · linarith [hy.1]
    · linarith [hy.2]

private lemma mem_reProdIm_add_mul_I {x y : ℝ} {s t : Set ℝ} (hx : x ∈ s) (hy : y ∈ t) :
    (x : ℂ) + (y : ℂ) * Complex.I ∈ s ×ℂ t := by
  rw [Complex.mem_reProdIm]
  exact ⟨by simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, mul_one, sub_zero, add_zero] using hx,
    by simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, add_zero, zero_add] using hy⟩

private lemma continuousWithinAt_comp_add_mul_I {H : ℂ → ℂ} {s : Set ℝ} {x y : ℝ}
    (hH : DifferentiableAt ℂ H ((x : ℂ) + (y : ℂ) * Complex.I)) :
    ContinuousWithinAt (fun t : ℝ => H ((t : ℂ) + (y : ℂ) * Complex.I)) s x := by
  have hlin : Continuous (fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  exact ContinuousAt.continuousWithinAt (hH.continuousAt.tendsto.comp (hlin.continuousAt (x := x)).tendsto)

private lemma strip_delta_deriv_phi1 {H : ℂ → ℂ} {a : ℝ → ℝ} {y₀ R r_v a' : ℝ}
    (hr_v : 0 < r_v) (ha_lt_R : a y₀ < R) (ha_plus_R : a y₀ + r_v ≤ R)
    (ha_d : HasDerivAt a a' y₀)
    (hH_diff : ∀ (x y : ℝ), x ∈ Icc (a y₀ - r_v) R → |y - y₀| ≤ r_v →
      DifferentiableAt ℂ H ((x : ℂ) + (y : ℂ) * Complex.I)) :
    HasDerivAt (fun y : ℝ => ∫ x in a y..a y₀, H ((x : ℂ) + (y : ℂ) * Complex.I))
      (-(a' : ℂ) * H ((a y₀ : ℂ) + (y₀ : ℂ) * Complex.I)) y₀ := by
  let Φ₁ : ℝ → ℂ := fun y => ∫ x in a y..a y₀, H ((x : ℂ) + (y : ℂ) * Complex.I)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hΦ₁_0 : Φ₁ y₀ = 0 := intervalIntegral.integral_same
  have hH_cont_at : ContinuousAt H ((a y₀ : ℂ) + (y₀ : ℂ) * Complex.I) :=
    (hH_diff (a y₀) y₀ ⟨by linarith, ha_lt_R.le⟩ (by simp [hr_v.le])).continuousAt
  have hadd_t : Tendsto (fun t : ℝ => y₀ + t) (𝓝 0) (𝓝 y₀) := by
    have hc : Continuous (fun t : ℝ => y₀ + t) := continuous_const.add continuous_id
    simpa only [add_zero] using (hc.continuousAt (x := (0 : ℝ))).tendsto
  have hshift_a : Tendsto (fun t : ℝ => a (y₀ + t)) (𝓝 0) (𝓝 (a y₀)) :=
    ha_d.continuousAt.tendsto.comp hadd_t
  have hmain : Tendsto (fun t : ℝ => -(((a (y₀ + t) - a y₀) / t : ℝ) : ℂ) * H ((a y₀ : ℂ) + (y₀ : ℂ) * Complex.I))
      (𝓝[≠] (0 : ℝ)) (𝓝 (-(a' : ℂ) * H ((a y₀ : ℂ) + (y₀ : ℂ) * Complex.I))) := by
    have h1 := hasDerivAt_iff_tendsto_slope_zero.mp ha_d
    have h2 : Tendsto (fun t : ℝ => (a (y₀ + t) - a y₀) / t) (𝓝[≠] (0 : ℝ)) (𝓝 a') := by
      simpa [smul_eq_mul, div_eq_inv_mul] using h1
    exact ((Complex.continuous_ofReal.continuousAt.tendsto.comp h2).neg).mul_const _
  have hrem : Tendsto (fun t : ℝ =>
      (t : ℂ)⁻¹ * ∫ x in a (y₀ + t)..a y₀, (H ((x : ℂ) + ((y₀ + t : ℝ) : ℂ) * Complex.I) - H ((a y₀ : ℂ) + (y₀ : ℂ) * Complex.I)))
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let M_a : ℝ := |a'| + 1
    have hM_a : 0 < M_a := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
    obtain ⟨δ_H, hδ_H, hδ_H_p⟩ := Metric.eventually_nhds_iff.mp
      (hH_cont_at.eventually (Metric.ball_mem_nhds _ (div_pos (half_pos hε) hM_a)))
    have hev_a : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), |a (y₀ + t) - a y₀| < δ_H / 2 := by
      have hb : ∀ᶠ z : ℝ in 𝓝 (a y₀), |z - a y₀| < δ_H / 2 := by
        filter_upwards [Metric.ball_mem_nhds (a y₀) (half_pos hδ_H)] with z hz
        simpa only [Metric.mem_ball, Real.dist_eq] using hz
      exact (hshift_a.eventually hb).filter_mono nhdsWithin_le_nhds
    have hev_t : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), |t| < δ_H / 2 := by
      have hb : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), |t| < δ_H / 2 := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hδ_H)] with t ht
        simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht
      exact hb.filter_mono nhdsWithin_le_nhds
    have hev_sl : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), |(a (y₀ + t) - a y₀) / t| ≤ M_a := by
      have h1 := hasDerivAt_iff_tendsto_slope_zero.mp ha_d
      have h2 : Tendsto (fun t : ℝ => |(a (y₀ + t) - a y₀) / t|) (𝓝[≠] (0 : ℝ)) (𝓝 |a'|) :=
        continuous_abs.continuousAt.tendsto.comp (by simpa [smul_eq_mul, div_eq_inv_mul] using h1)
      exact (h2.eventually (Iio_mem_nhds (by dsimp [M_a]; linarith))).mono fun _ h => h.le
    filter_upwards [hev_a, hev_t, hev_sl] with t hta htt htsl
    rw [dist_zero_right, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    let g_t : ℝ → ℂ := fun x => H ((x : ℂ) + ((y₀ + t : ℝ) : ℂ) * Complex.I) - H ((a y₀ : ℂ) + (y₀ : ℂ) * Complex.I)
    have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const (f := g_t) (a := a (y₀ + t)) (b := a y₀)
      (C := (ε / 2) / M_a) fun x hx => by
        have hx_close : |x - a y₀| ≤ |a (y₀ + t) - a y₀| := by
          rcases Set.mem_uIoc.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_nonpos (by linarith), neg_sub, abs_of_nonpos (by linarith), neg_sub]; linarith
          · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        have hdist : dist ((x : ℂ) + ((y₀ + t : ℝ) : ℂ) * Complex.I) ((a y₀ : ℂ) + (y₀ : ℂ) * Complex.I) < δ_H := by
          rw [dist_eq_norm, show ((x : ℂ) + ((y₀ + t : ℝ) : ℂ) * Complex.I) - ((a y₀ : ℂ) + (y₀ : ℂ) * Complex.I) =
            ((x - a y₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I by push_cast; ring]
          calc ‖((x - a y₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I‖ ≤ |x - a y₀| + |t| := by
                refine (norm_add_le _ _).trans ?_
                rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
            _ < δ_H / 2 + δ_H / 2 := add_lt_add (lt_of_le_of_lt hx_close hta) htt
            _ = δ_H := add_halves δ_H
        exact le_of_lt (by simpa [g_t, dist_eq_norm] using hδ_H_p hdist)
    calc |t|⁻¹ * ‖∫ x in a (y₀ + t)..a y₀, g_t x‖
        ≤ |t|⁻¹ * ((ε / 2) / M_a * |a y₀ - a (y₀ + t)|) := mul_le_mul_of_nonneg_left hint_bd (inv_nonneg.mpr (abs_nonneg t))
      _ = (ε / 2) / M_a * |(a (y₀ + t) - a y₀) / t| := by rw [abs_sub_comm, abs_div, div_eq_mul_inv]; ring
      _ ≤ (ε / 2) / M_a * M_a := mul_le_mul_of_nonneg_left htsl (div_nonneg (half_pos hε).le hM_a.le)
      _ = ε / 2 := div_mul_cancel₀ (ε / 2) hM_a.ne'
      _ < ε := half_lt_self hε
  have hadd := hmain.add hrem; rw [add_zero] at hadd; refine hadd.congr' ?_
  have hev_t2 : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), |t| < r_v := by
    have hb : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), |t| < r_v := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr_v] with t ht
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht
    exact hb.filter_mono nhdsWithin_le_nhds
  have hev_a2 : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), |a (y₀ + t) - a y₀| < r_v := by
    have hb : ∀ᶠ z : ℝ in 𝓝 (a y₀), |z - a y₀| < r_v := by
      filter_upwards [Metric.ball_mem_nhds (a y₀) hr_v] with z hz
      simpa only [Metric.mem_ball, Real.dist_eq] using hz
    exact (hshift_a.eventually hb).filter_mono nhdsWithin_le_nhds
  filter_upwards [hev_t2, hev_a2] with t ht_rv ha_rv
  have hint_H : IntervalIntegrable (fun x : ℝ => H ((x : ℂ) + ((y₀ + t : ℝ) : ℂ) * Complex.I)) volume (a (y₀ + t)) (a y₀) := by
    refine ContinuousOn.intervalIntegrable fun x hx => ?_
    have hx_ge : a y₀ - r_v ≤ x := by
      have hle_m : a y₀ - r_v ≤ min (a (y₀ + t)) (a y₀) := le_min (by linarith [(abs_lt.mp ha_rv).1]) (by linarith)
      linarith [hx.1]
    have hx_le : x ≤ R := by
      have hle_M : max (a (y₀ + t)) (a y₀) ≤ R := max_le (by linarith [(abs_lt.mp ha_rv).2, ha_plus_R]) ha_lt_R.le
      linarith [hx.2]
    exact continuousWithinAt_comp_add_mul_I (hH_diff x (y₀ + t) ⟨hx_ge, hx_le⟩ (by simpa using ht_rv.le))
  rw [intervalIntegral.integral_sub hint_H intervalIntegrable_const, intervalIntegral.integral_const]
  simp only [Complex.real_smul, hΦ₁_0, sub_zero, Φ₁]
  push_cast; rw [div_eq_mul_inv]; ring

private lemma strip_delta_deriv {d L : ℕ} (hd : 3 ≤ d) {u y₁ y₂ η R δ y₀ : ℝ}
    (hη : 0 < η) (hη_ok : Even d ∨ y₂ + η < 0) (hδ : 0 < δ)
    (hpow_lt_R : ∀ y ∈ Icc (y₁ - η) (y₂ + η), |y| ^ d + 1 ≤ R)
    (hδ2 : δ < 1 / 2) (hy₀ : y₀ ∈ Icc y₁ y₂)
    (hH_diff_int : ∀ w : ℂ, |w.im| ^ d < w.re → w.im ∈ Ioo (y₁ - η) (y₂ + η) →
      DifferentiableAt ℂ (sheetIntegrand d L u) w) :
    HasDerivAt (fun y : ℝ => ∫ x in (|y| ^ d + δ)..R, sheetIntegrand d L u ((x : ℂ) + (y : ℂ) * Complex.I))
      (phasePolyDeriv d ((-y₀ : ℝ) : ℂ) * sheetIntegrand d L u (((|y₀| ^ d + δ : ℝ) : ℂ) + (y₀ : ℂ) * Complex.I) +
        Complex.I * sheetIntegrand d L u ((R : ℂ) + (y₀ : ℂ) * Complex.I)) y₀ := by
  let H : ℂ → ℂ := sheetIntegrand d L u
  let a : ℝ → ℝ := fun y => |y| ^ d + δ
  let Φ : ℝ → ℂ := fun y => ∫ x in a y..R, H ((x : ℂ) + (y : ℂ) * Complex.I)
  have hy₀_ioo : y₀ ∈ Ioo (y₁ - η) (y₂ + η) := ⟨by linarith [hy₀.1], by linarith [hy₀.2]⟩
  have ha_lt_R : a y₀ < R := by dsimp [a]; linarith [hpow_lt_R y₀ ⟨hy₀_ioo.1.le, hy₀_ioo.2.le⟩]
  have hopen_dom : IsOpen {w : ℂ | |w.im| ^ d < w.re ∧ w.im ∈ Ioo (y₁ - η) (y₂ + η)} :=
    (isOpen_lt ((continuous_abs.comp Complex.continuous_im).pow d) Complex.continuous_re).inter
      (isOpen_Ioo.preimage Complex.continuous_im)
  have hseg_in : ∀ x ∈ Icc (a y₀) R, (x : ℂ) + (y₀ : ℂ) * Complex.I ∈
      {w : ℂ | |w.im| ^ d < w.re ∧ w.im ∈ Ioo (y₁ - η) (y₂ + η)} := fun x hx => by
    simp only [mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
    exact ⟨by dsimp [a] at hx; linarith [hx.1], hy₀_ioo⟩
  have hrv_ex : ∃ r_v : ℝ, 0 < r_v ∧ r_v < 1 / 4 ∧
      ∀ (x y : ℝ), x ∈ Icc (a y₀ - r_v) R → |y - y₀| ≤ r_v →
        |y| ^ d < x ∧ y ∈ Ioo (y₁ - η) (y₂ + η) := by
    have hc_pow : ContinuousAt (fun y : ℝ => |y| ^ d) y₀ := (continuous_abs.pow d).continuousAt
    obtain ⟨r₁, hr₁, hr₁_p⟩ := Metric.eventually_nhds_iff.mp
      (hc_pow.eventually (Iio_mem_nhds (by dsimp [a]; linarith : |y₀| ^ d < a y₀ - δ / 2)))
    let r_v : ℝ := min (min (r₁ / 2) (η / 4)) (δ / 4)
    refine ⟨r_v, lt_min (lt_min (half_pos hr₁) (by linarith)) (by linarith),
      lt_of_le_of_lt (min_le_right _ _) (by linarith), fun x y hx hy => ?_⟩
    have hy_dist : dist y y₀ ≤ r_v := by rw [Real.dist_eq]; exact hy
    have hy_r1 : dist y y₀ < r₁ := lt_of_le_of_lt hy_dist
      (lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hr₁))
    have hpow_y : |y| ^ d < a y₀ - δ / 2 := hr₁_p hy_r1
    have hrv_d : r_v ≤ δ / 4 := min_le_right _ _
    have hrv_η : r_v ≤ η / 4 := (min_le_left _ _).trans (min_le_right _ _)
    exact ⟨by linarith [hx.1], ⟨by linarith [(abs_le.mp hy).1, hy₀.1], by linarith [(abs_le.mp hy).2, hy₀.2]⟩⟩
  obtain ⟨r_v, hr_v, hr_v_small, hrv_in⟩ := hrv_ex
  have ha_plus_R : a y₀ + r_v ≤ R := by dsimp [a]; linarith [hpow_lt_R y₀ ⟨hy₀_ioo.1.le, hy₀_ioo.2.le⟩]
  let Φ₁ : ℝ → ℂ := fun y => ∫ x in a y..a y₀, H ((x : ℂ) + (y : ℂ) * Complex.I)
  let Φ₂ : ℝ → ℂ := fun y => ∫ x in a y₀..R, H ((x : ℂ) + (y : ℂ) * Complex.I)
  have hH_ana : AnalyticOnNhd ℂ H {w : ℂ | |w.im| ^ d < w.re ∧ w.im ∈ Ioo (y₁ - η) (y₂ + η)} :=
    DifferentiableOn.analyticOnNhd (fun w hw => (hH_diff_int w hw.1 hw.2).differentiableWithinAt) hopen_dom
  have hH'_cont : ContinuousOn (deriv H) (Icc (a y₀ - r_v) R ×ℂ Icc (y₀ - r_v) (y₀ + r_v)) := fun w hw => by
    have hmem : w ∈ {w : ℂ | |w.im| ^ d < w.re ∧ w.im ∈ Ioo (y₁ - η) (y₂ + η)} :=
      hrv_in w.re w.im hw.1 (abs_le.mpr ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩)
    exact (hH_ana w hmem).deriv.continuousAt.continuousWithinAt
  have hrect_comp : IsCompact (Icc (a y₀ - r_v) R ×ℂ Icc (y₀ - r_v) (y₀ + r_v)) :=
    isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨M_H', hM_H'⟩ := hrect_comp.exists_bound_of_continuousOn hH'_cont
  have hΦ₂_d : HasDerivAt Φ₂ (∫ x in a y₀..R, Complex.I * deriv H ((x : ℂ) + (y₀ : ℂ) * Complex.I)) y₀ := by
    have hstep := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioc (a y₀) R)) (x₀ := y₀)
      (F := fun (y : ℝ) (x : ℝ) => H ((x : ℂ) + (y : ℂ) * Complex.I))
      (F' := fun (y : ℝ) (x : ℝ) => Complex.I * deriv H ((x : ℂ) + (y : ℂ) * Complex.I))
      (Metric.ball_mem_nhds y₀ hr_v)
      (Filter.mem_of_superset (Metric.ball_mem_nhds y₀ hr_v) fun y hy => by
        have hc : ContinuousOn (fun x : ℝ => H ((x : ℂ) + (y : ℂ) * Complex.I)) (Icc (a y₀) R) := fun x hx => by
          have hmem := hrv_in x y ⟨by linarith [hx.1], hx.2⟩ (le_of_lt (by simpa [Metric.mem_ball, Real.dist_eq] using hy))
          exact continuousWithinAt_comp_add_mul_I (hH_diff_int ((x : ℂ) + (y : ℂ) * Complex.I) (by simpa using hmem.1) (by simpa using hmem.2))
        exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (by
        have hc : ContinuousOn (fun x : ℝ => H ((x : ℂ) + (y₀ : ℂ) * Complex.I)) (Icc (a y₀) R) := fun x hx =>
          continuousWithinAt_comp_add_mul_I (hH_diff_int ((x : ℂ) + (y₀ : ℂ) * Complex.I) (hseg_in x hx).1 (hseg_in x hx).2)
        exact (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
      (by
        have hlin_c : Continuous (fun t : ℝ => (t : ℂ) + (y₀ : ℂ) * Complex.I) :=
          Complex.continuous_ofReal.add continuous_const
        have hc : ContinuousOn (fun x : ℝ => Complex.I * deriv H ((x : ℂ) + (y₀ : ℂ) * Complex.I)) (Icc (a y₀) R) :=
          continuousOn_const.mul (hH'_cont.comp hlin_c.continuousOn fun x hx =>
            mem_reProdIm_add_mul_I ⟨by linarith [hx.1], hx.2⟩ ⟨by linarith, by linarith⟩)
        exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx y hy
        rw [norm_mul, Complex.norm_I, one_mul]
        have hy_le : |y - y₀| ≤ r_v := le_of_lt (by simpa [Metric.mem_ball, Real.dist_eq] using hy)
        exact hM_H' ((x : ℂ) + (y : ℂ) * Complex.I)
          (mem_reProdIm_add_mul_I ⟨by linarith [hx.1], hx.2⟩ ⟨by linarith [(abs_le.mp hy_le).1], by linarith [(abs_le.mp hy_le).2]⟩))
      (integrableOn_const (by simp))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx y hy
        have hy_le : |y - y₀| ≤ r_v := le_of_lt (by simpa [Metric.mem_ball, Real.dist_eq] using hy)
        have hmem := hrv_in x y ⟨by linarith [hx.1], hx.2⟩ hy_le
        have hHd := (hH_diff_int ((x : ℂ) + (y : ℂ) * Complex.I) (by simpa using hmem.1) (by simpa using hmem.2)).hasDerivAt
        have hlinC : HasDerivAt (fun z : ℂ => (x : ℂ) + z * Complex.I) Complex.I (y : ℂ) :=
          (((hasDerivAt_id (y : ℂ)).mul_const Complex.I).const_add (x : ℂ)).congr_deriv (one_mul _)
        exact (hHd.comp (y : ℂ) hlinC).comp_ofReal.congr_deriv (mul_comm _ _))
    have heq_int : Φ₂ = fun (y : ℝ) => ∫ x in Ioc (a y₀) R, H ((x : ℂ) + (y : ℂ) * Complex.I) :=
      funext fun y => intervalIntegral.integral_of_le ha_lt_R.le
    rw [heq_int, intervalIntegral.integral_of_le ha_lt_R.le]
    exact hstep.2
  have hΦ₂_val : (∫ x in a y₀..R, Complex.I * deriv H ((x : ℂ) + (y₀ : ℂ) * Complex.I)) =
      Complex.I * (H ((R : ℂ) + (y₀ : ℂ) * Complex.I) - H ((a y₀ : ℂ) + (y₀ : ℂ) * Complex.I)) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => H ((x : ℂ) + (y₀ : ℂ) * Complex.I)) ?_ ?_
    · intro x hx
      rw [uIcc_of_le ha_lt_R.le] at hx
      have hHd := (hH_diff_int ((x : ℂ) + (y₀ : ℂ) * Complex.I) (hseg_in x hx).1 (hseg_in x hx).2).hasDerivAt
      have hlinC : HasDerivAt (fun z : ℂ => z + (y₀ : ℂ) * Complex.I) 1 (x : ℂ) :=
        (hasDerivAt_id (x : ℂ)).add_const ((y₀ : ℂ) * Complex.I)
      exact (hHd.comp (x : ℂ) hlinC).comp_ofReal.congr_deriv (mul_one _)
    · have hlin_c : Continuous (fun t : ℝ => (t : ℂ) + (y₀ : ℂ) * Complex.I) :=
        Complex.continuous_ofReal.add continuous_const
      exact (hH'_cont.comp hlin_c.continuousOn fun x hx => by
        rw [uIcc_of_le ha_lt_R.le] at hx
        exact mem_reProdIm_add_mul_I ⟨by linarith [hx.1], hx.2⟩ ⟨by linarith, by linarith⟩).intervalIntegrable
  rw [hΦ₂_val] at hΦ₂_d
  have ha_deriv_c := hasDerivAt_leftCurve_eq_neg_phasePolyDeriv hd (y := y₀)
    (hη_ok.imp id (fun h => by linarith [hy₀.2] : y₂ + η < 0 → y₀ < 0))
  have ha_deriv_re : HasDerivAt a ((-phasePolyDeriv d ((-y₀ : ℝ) : ℂ)).re) y₀ := by
    have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y₀ ha_deriv_c
    have heq_re : (Complex.reCLM ∘ fun t : ℝ => ((|t| ^ d : ℝ) : ℂ) + (t : ℂ) * Complex.I) = fun t => |t| ^ d := by
      ext t
      rw [Function.comp_apply, Complex.reCLM_apply, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [heq_re] at h1
    exact h1.add_const δ
  have ha'_eq : (((-phasePolyDeriv d ((-y₀ : ℝ) : ℂ)).re : ℝ) : ℂ) = -phasePolyDeriv d ((-y₀ : ℝ) : ℂ) - Complex.I := by
    let r : ℝ := (d : ℝ) * (-y₀) ^ (d - 1)
    have hP_eq : phasePolyDeriv d ((-y₀ : ℝ) : ℂ) = (r : ℂ) - Complex.I := by
      unfold phasePolyDeriv; dsimp [r]; push_cast; rfl
    rw [hP_eq]; apply Complex.ext <;> simp
  have hΦ₁_d : HasDerivAt Φ₁ (-(((-phasePolyDeriv d ((-y₀ : ℝ) : ℂ)).re : ℝ) : ℂ) * H ((a y₀ : ℂ) + (y₀ : ℂ) * Complex.I)) y₀ :=
    strip_delta_deriv_phi1 hr_v ha_lt_R ha_plus_R ha_deriv_re fun x y hx hy =>
      let hm := hrv_in x y hx hy
      hH_diff_int ((x : ℂ) + (y : ℂ) * Complex.I) (by simpa using hm.1) (by simpa using hm.2)
  have hev_split : ∀ᶠ y in 𝓝 y₀, Φ y = Φ₁ y + Φ₂ y := by
    have hev1 : ∀ᶠ y in 𝓝 y₀, |y - y₀| < r_v := by
      filter_upwards [Metric.ball_mem_nhds y₀ hr_v] with y hy
      simpa only [Metric.mem_ball, Real.dist_eq] using hy
    have hev2 : ∀ᶠ y in 𝓝 y₀, |a y - a y₀| < r_v := by
      have hb : ∀ᶠ z : ℝ in 𝓝 (a y₀), |z - a y₀| < r_v := by
        filter_upwards [Metric.ball_mem_nhds (a y₀) hr_v] with z hz
        simpa only [Metric.mem_ball, Real.dist_eq] using hz
      exact ha_deriv_re.continuousAt.eventually hb
    filter_upwards [hev1, hev2] with y hy_rv ha_rv
    have hc1 : ContinuousOn (fun x : ℝ => H ((x : ℂ) + (y : ℂ) * Complex.I)) (uIcc (a y) (a y₀)) := fun x hx => by
      have hmem := hrv_in x y
        ⟨by linarith [hx.1, le_min (by linarith [(abs_lt.mp ha_rv).1] : a y₀ - r_v ≤ a y) (by linarith : a y₀ - r_v ≤ a y₀)],
         by linarith [hx.2, max_le (by linarith [(abs_lt.mp ha_rv).2, ha_plus_R] : a y ≤ R) ha_lt_R.le]⟩
        hy_rv.le
      exact continuousWithinAt_comp_add_mul_I (hH_diff_int ((x : ℂ) + (y : ℂ) * Complex.I) (by simpa using hmem.1) (by simpa using hmem.2))
    have hc2 : ContinuousOn (fun x : ℝ => H ((x : ℂ) + (y : ℂ) * Complex.I)) (uIcc (a y₀) R) := fun x hx => by
      rw [uIcc_of_le ha_lt_R.le] at hx
      have hmem := hrv_in x y ⟨by linarith [hx.1], hx.2⟩ hy_rv.le
      exact continuousWithinAt_comp_add_mul_I (hH_diff_int ((x : ℂ) + (y : ℂ) * Complex.I) (by simpa using hmem.1) (by simpa using hmem.2))
    exact (intervalIntegral.integral_add_adjacent_intervals hc1.intervalIntegrable hc2.intervalIntegrable).symm
  refine ((hΦ₁_d.add hΦ₂_d).congr_of_eventuallyEq hev_split).congr_deriv ?_
  rw [ha'_eq]; ring

private lemma strip_finite_R_identity {d L : ℕ} (hd : 3 ≤ d) {u y₁ y₂ η c_st R : ℝ}
    (hu : 0 < u) (hle : y₁ ≤ y₂) (hη : 0 < η) (hη_ok : Even d ∨ y₂ + η < 0)
    (hη_nc : ∀ y ∈ Icc (y₁ - η) (y₂ + η), IsNonCritHeight d y)
    (hc_st : 0 < c_st)
    (hc_st_bd : ∀ y : ℂ, |((phasePoly d y).im)| ^ d ≤ (phasePoly d y).re ∧
      (phasePoly d y).im ∈ Icc (y₁ - η) (y₂ + η) → c_st ≤ ‖phasePolyDeriv d y‖)
    (hpow_lt_R : ∀ y ∈ Icc (y₁ - η) (y₂ + η), |y| ^ d + 1 ≤ R) :
    (∫ y in y₁..y₂, ((-y : ℝ) : ℂ) ^ L * Complex.exp (-(u : ℂ) * (((|y| ^ d : ℝ) : ℂ) + (y : ℂ) * Complex.I))) =
      (∫ x in (|y₂| ^ d)..R, sheetIntegrand d L u ((x : ℂ) + (y₂ : ℂ) * Complex.I)) -
      (∫ x in (|y₁| ^ d)..R, sheetIntegrand d L u ((x : ℂ) + (y₁ : ℂ) * Complex.I)) -
      Complex.I * ∫ y in y₁..y₂, sheetIntegrand d L u ((R : ℂ) + (y : ℂ) * Complex.I) := by
  let H : ℂ → ℂ := sheetIntegrand d L u
  let M_y : ℝ := max |y₁ - η| |y₂ + η|
  have hnc : ∀ y ∈ Icc y₁ y₂, IsNonCritHeight d y := fun y hy => hη_nc y ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hH_diff_int : ∀ (w : ℂ), |w.im| ^ d < w.re → w.im ∈ Ioo (y₁ - η) (y₂ + η) →
      DifferentiableAt ℂ H w := fun w hwx hwy => by
    have hwy_ok : Even d ∨ w.im < 0 := hη_ok.imp id (fun h => lt_trans hwy.2 h)
    have hsd := horizSheet_hasStrictDerivAt hd hwy_ok hwx
      (fun μ hre_μ him_μ => (hη_nc w.im ⟨hwy.1.le, hwy.2.le⟩ μ hre_μ him_μ).elim)
    have hP := horizSheet_phasePoly hd (hwy_ok.imp id le_of_lt) hwx.le
      (fun μ hre_μ him_μ => (hη_nc w.im ⟨hwy.1.le, hwy.2.le⟩ μ hre_μ him_μ).elim)
    have hP'_ne : phasePolyDeriv d (horizSheet d w) ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le hc_st (hc_st_bd _ (by rw [hP]; exact ⟨hwx.le, hwy.1.le, hwy.2.le⟩)))
    unfold H sheetIntegrand
    exact (((hsd.hasDerivAt.differentiableAt.pow L).mul
      (((hasDerivAt_phasePolyDeriv (by omega) (horizSheet d w)).differentiableAt.comp w hsd.hasDerivAt.differentiableAt).inv hP'_ne)).mul
      ((differentiableAt_id.const_mul (-(u : ℂ))).cexp))
  have hH_open_rect : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      (∫ y in y₁..y₂, -(-(phasePolyDeriv d ((-y : ℝ) : ℂ))) * H (((|y| ^ d + δ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
        (∫ x in (|y₂| ^ d + δ)..R, H ((x : ℂ) + (y₂ : ℂ) * Complex.I)) -
        (∫ x in (|y₁| ^ d + δ)..R, H ((x : ℂ) + (y₁ : ℂ) * Complex.I)) -
        Complex.I * ∫ y in y₁..y₂, H ((R : ℂ) + (y : ℂ) * Complex.I) := fun δ hδ hδ2 => by
    let a : ℝ → ℝ := fun y => |y| ^ d + δ
    let Φ : ℝ → ℂ := fun y => ∫ x in a y..R, H ((x : ℂ) + (y : ℂ) * Complex.I)
    have hcont1 : ContinuousOn (fun y : ℝ => phasePolyDeriv d ((-y : ℝ) : ℂ) * H ((a y : ℂ) + (y : ℂ) * Complex.I)) (uIcc y₁ y₂) := by
      rw [uIcc_of_le hle]; intro y hy
      have hy_ioo : y ∈ Ioo (y₁ - η) (y₂ + η) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hc1 : ContinuousAt (fun t : ℝ => phasePolyDeriv d ((-t : ℝ) : ℂ)) y :=
        ((continuous_phasePolyDeriv d).comp (Complex.continuous_ofReal.comp continuous_neg)).continuousAt
      have hc2 : ContinuousAt (fun t : ℝ => H ((a t : ℂ) + (t : ℂ) * Complex.I)) y :=
        (hH_diff_int _ (by dsimp [a]; simp; exact hδ) (by simpa using hy_ioo)).continuousAt.comp
          ((Complex.continuous_ofReal.comp ((continuous_abs.pow d).add continuous_const)).add
            (Complex.continuous_ofReal.mul continuous_const)).continuousAt
      exact (hc1.mul hc2).continuousWithinAt
    have hcont2 : ContinuousOn (fun y : ℝ => Complex.I * H ((R : ℂ) + (y : ℂ) * Complex.I)) (uIcc y₁ y₂) := by
      rw [uIcc_of_le hle]; intro y hy
      have hy_ioo : y ∈ Ioo (y₁ - η) (y₂ + η) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hc3 : ContinuousAt (fun t : ℝ => H ((R : ℂ) + (t : ℂ) * Complex.I)) y :=
        (hH_diff_int _ (by simp; linarith [hpow_lt_R y ⟨hy_ioo.1.le, hy_ioo.2.le⟩]) (by simpa using hy_ioo)).continuousAt.comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
      exact (hc3.const_mul Complex.I).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Φ)
      (fun y hy => strip_delta_deriv hd hη hη_ok hδ hpow_lt_R hδ2 (by rwa [uIcc_of_le hle] at hy) hH_diff_int)
      (hcont1.add hcont2).intervalIntegrable
    rw [intervalIntegral.integral_add hcont1.intervalIntegrable hcont2.intervalIntegrable,
      intervalIntegral.integral_const_mul] at hftc
    have hneg_cancel : (∫ y in y₁..y₂, -(-phasePolyDeriv d ((-y : ℝ) : ℂ)) * H (((|y| ^ d + δ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
        ∫ y in y₁..y₂, phasePolyDeriv d ((-y : ℝ) : ℂ) * H ((a y : ℂ) + (y : ℂ) * Complex.I) :=
      intervalIntegral.integral_congr fun y _ => by simp [a]
    rw [hneg_cancel]
    linear_combination hftc
  have hH_cont_left : ∀ y ∈ Icc y₁ y₂,
      Tendsto (fun δ : ℝ => H (((|y| ^ d + δ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) (𝓝[>] (0 : ℝ))
        (𝓝 (H (((|y| ^ d : ℝ) : ℂ) + (y : ℂ) * Complex.I))) := fun y hy => by
    have hy_y : Even d ∨ y ≤ 0 := hη_ok.imp id (fun h => by linarith [hy.2])
    have hav : ∀ r ∈ Icc (0 : ℝ) 1, ∀ ν : Fin (d - 1),
        (((|y| ^ d : ℝ) : ℂ) + (y : ℂ) * Complex.I) + (r : ℂ) * 1 ≠ saddleValue d 1 ν.val := by
      have h0 := horizRay_avoids_saddles hd (y := y) (R := |y| ^ d + 1)
        (fun μ hre_μ him_μ => (hnc y hy μ hre_μ him_μ).elim)
      rwa [add_sub_cancel_left] at h0
    obtain ⟨α, hα0, hαP, hαd⟩ := rayLift_exists hd (((|y| ^ d : ℝ) : ℂ) + (y : ℂ) * Complex.I) 1 ((-y : ℝ) : ℂ)
      zero_le_one (phasePoly_neg_real hd hy_y) hav
    have hαc : ContinuousOn α (Icc 0 1) := fun s hs => (hαd s hs).continuousWithinAt
    have hhs_tend : Tendsto (fun δ : ℝ => horizSheet d (((|y| ^ d + δ : ℝ) : ℂ) + (y : ℂ) * Complex.I))
        (𝓝[>] (0 : ℝ)) (𝓝 (horizSheet d (((|y| ^ d : ℝ) : ℂ) + (y : ℂ) * Complex.I))) := by
      rw [horizSheet_left_edge hd hy_y, ← hα0]
      have h1 : Tendsto α (𝓝[>] (0 : ℝ)) (𝓝 (α 0)) :=
        (hαc 0 (left_mem_Icc.mpr zero_le_one)).tendsto.mono_left (by
          rw [nhdsWithin_le_iff]; exact Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun s hs => ⟨hs.1.le, hs.2.le⟩)
      refine h1.congr' (by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
        have h := horizSheet_eq_of_lift hd hy_y (x := |y| ^ d + δ) (by linarith : |y| ^ d ≤ |y| ^ d + 1)
          (fun μ hre_μ him_μ => (hnc y hy μ hre_μ him_μ).elim) hα0
          (fun s hs => by simpa [add_sub_cancel_left] using hαP s (by simpa [add_sub_cancel_left] using hs))
          (by simpa [add_sub_cancel_left] using hαc) ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
        simpa [add_sub_cancel_left] using h.symm)
    have hP'_ne : phasePolyDeriv d (horizSheet d (((|y| ^ d : ℝ) : ℂ) + (y : ℂ) * Complex.I)) ≠ 0 := by
      rw [horizSheet_left_edge hd hy_y]; unfold phasePolyDeriv; intro h0
      have him := congrArg Complex.im h0
      have hpim : (((-y : ℝ) : ℂ) ^ (d - 1)).im = 0 := by rw [← Complex.ofReal_pow, Complex.ofReal_im]
      rw [Complex.sub_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero,
        hpim, mul_zero, Complex.I_im, zero_sub, Complex.zero_im] at him
      norm_num at him
    have hexp_t : Tendsto (fun δ : ℝ => Complex.exp (-(u : ℂ) * (((|y| ^ d + δ : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
        (𝓝[>] (0 : ℝ)) (𝓝 (Complex.exp (-(u : ℂ) * (((|y| ^ d : ℝ) : ℂ) + (y : ℂ) * Complex.I)))) := by
      have hce : Continuous (fun δ : ℝ => Complex.exp (-(u : ℂ) * (((|y| ^ d + δ : ℝ) : ℂ) + (y : ℂ) * Complex.I))) :=
        (continuous_const.mul ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).add continuous_const)).cexp
      simpa only [add_zero] using (hce.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    unfold H sheetIntegrand
    exact ((hhs_tend.pow L).mul (((continuous_phasePolyDeriv d).continuousAt.tendsto.comp hhs_tend).inv₀ hP'_ne)).mul hexp_t
  have hH_val_left : ∀ y ∈ Icc y₁ y₂,
      phasePolyDeriv d ((-y : ℝ) : ℂ) * H (((|y| ^ d : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
        ((-y : ℝ) : ℂ) ^ L * Complex.exp (-(u : ℂ) * (((|y| ^ d : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := fun y hy => by
    have hy_y : Even d ∨ y ≤ 0 := hη_ok.imp id (fun h => by linarith [hy.2])
    unfold H sheetIntegrand
    rw [horizSheet_left_edge hd hy_y]
    have hP'_ne : phasePolyDeriv d ((-y : ℝ) : ℂ) ≠ 0 := by
      unfold phasePolyDeriv; intro h0
      have him := congrArg Complex.im h0
      have hpim : (((-y : ℝ) : ℂ) ^ (d - 1)).im = 0 := by rw [← Complex.ofReal_pow, Complex.ofReal_im]
      rw [Complex.sub_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero,
        hpim, mul_zero, Complex.I_im, zero_sub, Complex.zero_im] at him
      norm_num at him
    rw [← mul_assoc, mul_left_comm (phasePolyDeriv d _), mul_assoc, mul_inv_cancel₀ hP'_ne, one_mul]
  have hseq_lhs : Tendsto (fun n : ℕ =>
      ∫ y in y₁..y₂, -(-phasePolyDeriv d ((-y : ℝ) : ℂ)) * H (((|y| ^ d + (1 / (2 * ((n : ℝ) + 2))) : ℝ) : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (∫ y in y₁..y₂, ((-y : ℝ) : ℂ) ^ L * Complex.exp (-(u : ℂ) * (((|y| ^ d : ℝ) : ℂ) + (y : ℂ) * Complex.I)))) := by
    simp_rw [intervalIntegral.integral_of_le hle]
    let B_unif : ℝ := ((d : ℝ) * M_y ^ (d - 1) + 1) * (2 * (1 + M_y ^ d + 1 + M_y)) ^ L / c_st + 1
    refine tendsto_integral_of_dominated_convergence (fun _ => B_unif) ?_ (integrableOn_const (by simp)) ?_ ?_
    · intro n
      have hδn : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 2)) := by positivity
      have hc : ContinuousOn (fun y : ℝ => -(-phasePolyDeriv d ((-y : ℝ) : ℂ)) *
          H (((|y| ^ d + (1 / (2 * ((n : ℝ) + 2))) : ℝ) : ℂ) + (y : ℂ) * Complex.I)) (Icc y₁ y₂) := fun y hy => by
        have hy_ioo : y ∈ Ioo (y₁ - η) (y₂ + η) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have hc1 : ContinuousAt (fun t : ℝ => -(-phasePolyDeriv d ((-t : ℝ) : ℂ))) y :=
          (((continuous_phasePolyDeriv d).comp (Complex.continuous_ofReal.comp continuous_neg)).neg.neg).continuousAt
        have hre_n : |(((|y| ^ d + (1 / (2 * ((n : ℝ) + 2))) : ℝ) : ℂ) + (y : ℂ) * Complex.I).im| ^ d <
            (((|y| ^ d + (1 / (2 * ((n : ℝ) + 2))) : ℝ) : ℂ) + (y : ℂ) * Complex.I).re := by
          simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
          linarith
        have him_n : (((|y| ^ d + (1 / (2 * ((n : ℝ) + 2))) : ℝ) : ℂ) + (y : ℂ) * Complex.I).im ∈ Ioo (y₁ - η) (y₂ + η) := by
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]
          exact hy_ioo
        have hg_c : Continuous (fun t : ℝ => (((|t| ^ d + (1 / (2 * ((n : ℝ) + 2))) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) :=
          (Complex.continuous_ofReal.comp ((continuous_abs.pow d).add continuous_const)).add
            (Complex.continuous_ofReal.mul continuous_const)
        have hcH : ContinuousAt H (((|y| ^ d + (1 / (2 * ((n : ℝ) + 2))) : ℝ) : ℂ) + (y : ℂ) * Complex.I) :=
          (hH_diff_int _ hre_n him_n).continuousAt
        have hc2 : ContinuousAt (fun t : ℝ => H (((|t| ^ d + (1 / (2 * ((n : ℝ) + 2))) : ℝ) : ℂ) + (t : ℂ) * Complex.I)) y :=
          hcH.tendsto.comp (hg_c.continuousAt (x := y)).tendsto
        exact (hc1.mul hc2).continuousWithinAt
      exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have hδn : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 2)) := by positivity
      have hδn1 : 1 / (2 * ((n : ℝ) + 2)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hy_abs : |y| ≤ M_y := abs_le.mpr ⟨by linarith [hy.1, neg_abs_le (y₁ - η), le_max_left |y₁ - η| |y₂ + η|],
        by linarith [hy.2, le_abs_self (y₂ + η), le_max_right |y₁ - η| |y₂ + η|]⟩
      have hMy_nn : 0 ≤ M_y := le_trans (abs_nonneg y) hy_abs
      have hy_y : Even d ∨ y ≤ 0 := hη_ok.imp id (fun h => by linarith [hy.2])
      let x_n : ℝ := |y| ^ d + 1 / (2 * ((n : ℝ) + 2))
      let w : ℂ := (x_n : ℂ) + (y : ℂ) * Complex.I
      have hx_n_ge : |y| ^ d ≤ x_n := by dsimp [x_n]; linarith
      have hP := horizSheet_phasePoly_xy hd (x := x_n) hy_y hx_n_ge
        (fun μ hre_μ him_μ => (hnc y ⟨hy.1.le, hy.2⟩ μ hre_μ him_μ).elim)
      have hP'_ge : c_st ≤ ‖phasePolyDeriv d (horizSheet d w)‖ :=
        hc_st_bd _ (by
          dsimp only [w]; rw [hP]
          refine ⟨?_, ?_⟩
          · simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
              Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
            exact hx_n_ge
          · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
              Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]
            exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      have hw_norm : ‖w‖ ≤ M_y ^ d + 1 + M_y := by
        dsimp [w, x_n]
        calc ‖((|y| ^ d + 1 / (2 * ((n : ℝ) + 2)) : ℝ) : ℂ) + (y : ℂ) * Complex.I‖
            ≤ |y| ^ d + 1 / (2 * ((n : ℝ) + 2)) + |y| := by
              refine (norm_add_le _ _).trans ?_
              rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
                Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
          _ ≤ M_y ^ d + 1 + M_y := add_le_add (add_le_add (pow_le_pow_left₀ (abs_nonneg y) hy_abs d) hδn1) hy_abs
      have hY_le : ‖horizSheet d w‖ ≤ 2 * (1 + M_y ^ d + 1 + M_y) := by
        have := phasePoly_root_norm_le_linear hd hP
        dsimp only [w] at hw_norm ⊢; linarith
      have hexp_le1 : ‖Complex.exp (-(u : ℂ) * w)‖ ≤ 1 := by
        dsimp only [w]
        rw [Complex.norm_exp, Real.exp_le_one_iff, sheetIntegrand_exp_re]
        have hx_nn : 0 ≤ x_n := le_trans (pow_nonneg (abs_nonneg y) d) hx_n_ge
        nlinarith
      have hP'neg_le : ‖phasePolyDeriv d ((-y : ℝ) : ℂ)‖ ≤ (d : ℝ) * M_y ^ (d - 1) + 1 := by
        unfold phasePolyDeriv
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs, abs_neg]
        exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hy_abs (d - 1)) (Nat.cast_nonneg d)) le_rfl
      rw [neg_neg, norm_mul]
      unfold H sheetIntegrand
      rw [norm_mul, norm_mul, norm_pow, norm_inv]
      have hmid_bd : ‖horizSheet d w‖ ^ L * ‖phasePolyDeriv d (horizSheet d w)‖⁻¹ * ‖Complex.exp (-(u : ℂ) * w)‖ ≤
          (2 * (1 + M_y ^ d + 1 + M_y)) ^ L * c_st⁻¹ * 1 :=
        mul_le_mul
          (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hY_le L) (inv_anti₀ hc_st hP'_ge)
            (inv_nonneg.mpr (norm_nonneg _)) (pow_nonneg (by linarith [pow_nonneg hMy_nn d]) L))
          hexp_le1 (norm_nonneg _) (mul_nonneg (pow_nonneg (by linarith [pow_nonneg hMy_nn d]) L) (inv_nonneg.mpr hc_st.le))
      calc ‖phasePolyDeriv d ((-y : ℝ) : ℂ)‖ * (‖horizSheet d w‖ ^ L * ‖phasePolyDeriv d (horizSheet d w)‖⁻¹ * ‖Complex.exp (-(u : ℂ) * w)‖)
          ≤ ((d : ℝ) * M_y ^ (d - 1) + 1) * ((2 * (1 + M_y ^ d + 1 + M_y)) ^ L * c_st⁻¹ * 1) :=
            mul_le_mul hP'neg_le hmid_bd (mul_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) L) (inv_nonneg.mpr (norm_nonneg _))) (norm_nonneg _))
              (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (pow_nonneg hMy_nn (d - 1))])
        _ = ((d : ℝ) * M_y ^ (d - 1) + 1) * (2 * (1 + M_y ^ d + 1 + M_y)) ^ L / c_st := by rw [mul_one, div_eq_mul_inv]; ring
        _ ≤ B_unif := by dsimp [B_unif]; linarith
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have hδ_tend : Tendsto (fun n : ℕ => (1 : ℝ) / (2 * ((n : ℝ) + 2))) atTop (𝓝[>] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n => show (0 : ℝ) < 1 / (2 * ((n : ℝ) + 2)) by positivity⟩
        have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n => by
            dsimp only [Function.comp_apply]; push_cast; ring
        simpa using (h1.const_mul (1 / 2 : ℝ)).congr fun n => by ring
      have h1 := (hH_cont_left y ⟨hy.1.le, hy.2⟩).comp hδ_tend
      have h2 := h1.const_mul (phasePolyDeriv d ((-y : ℝ) : ℂ))
      rw [hH_val_left y ⟨hy.1.le, hy.2⟩] at h2
      simpa [neg_neg] using h2
  have hseq_rhs : ∀ y ∈ Icc y₁ y₂,
      Tendsto (fun n : ℕ => ∫ x in (|y| ^ d + 1 / (2 * ((n : ℝ) + 2)))..R, H ((x : ℂ) + (y : ℂ) * Complex.I))
        atTop (𝓝 (∫ x in (|y| ^ d)..R, H ((x : ℂ) + (y : ℂ) * Complex.I))) := fun y hy => by
    have hy_y : Even d ∨ y ≤ 0 := hη_ok.imp id (fun h => by linarith [hy.2])
    have hle_R : |y| ^ d ≤ R := by linarith [hpow_lt_R y ⟨by linarith [hy.1], by linarith [hy.2]⟩]
    have hint_Icc : IntegrableOn (fun x : ℝ => H ((x : ℂ) + (y : ℂ) * Complex.I)) (uIcc (|y| ^ d) R) volume := by
      obtain ⟨_, _, _, hint_Ioi⟩ := sheetIntegrand_integrableOn (L := L) hd hu hy_y (hnc y hy)
      rw [uIcc_of_le hle_R, integrableOn_Icc_iff_integrableOn_Ioc]
      exact hint_Ioi.mono_set Ioc_subset_Ioi_self
    have hprim_c : ContinuousOn (fun a : ℝ => ∫ x in a..R, H ((x : ℂ) + (y : ℂ) * Complex.I)) (Icc (|y| ^ d) R) := by
      simpa [uIcc_of_le hle_R] using intervalIntegral.continuousOn_primitive_interval_left hint_Icc
    have ht : Tendsto (fun n : ℕ => |y| ^ d + 1 / (2 * ((n : ℝ) + 2))) atTop (𝓝[Icc (|y| ^ d) R] (|y| ^ d)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n => ⟨le_add_of_nonneg_right (by positivity), by
        have h1 : (1 : ℝ) / (2 * ((n : ℝ) + 2)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
        linarith [hpow_lt_R y ⟨by linarith [hy.1], by linarith [hy.2]⟩]⟩⟩
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (2 * ((n : ℝ) + 2))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n => by
            dsimp only [Function.comp_apply]; push_cast; ring
        simpa using (h1.const_mul (1 / 2 : ℝ)).congr fun n => by ring
      simpa using (tendsto_const_nhds (x := |y| ^ d)).add h0
    exact (hprim_c (|y| ^ d) ⟨le_rfl, hle_R⟩).tendsto.comp ht
  have hseq_eq : ∀ n : ℕ,
      (∫ y in y₁..y₂, -(-phasePolyDeriv d ((-y : ℝ) : ℂ)) * H (((|y| ^ d + (1 / (2 * ((n : ℝ) + 2))) : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
      (∫ x in (|y₂| ^ d + 1 / (2 * ((n : ℝ) + 2)))..R, H ((x : ℂ) + (y₂ : ℂ) * Complex.I)) -
      (∫ x in (|y₁| ^ d + 1 / (2 * ((n : ℝ) + 2)))..R, H ((x : ℂ) + (y₁ : ℂ) * Complex.I)) -
      Complex.I * ∫ y in y₁..y₂, H ((R : ℂ) + (y : ℂ) * Complex.I) := fun n =>
    hH_open_rect (1 / (2 * ((n : ℝ) + 2))) (by positivity) (by
      rw [div_lt_div_iff₀ (by positivity) zero_lt_two]; linarith [Nat.cast_nonneg (α := ℝ) n])
  have hrhs_tend := ((hseq_rhs y₂ ⟨hle, le_rfl⟩).sub (hseq_rhs y₁ ⟨le_rfl, hle⟩)).sub
    (tendsto_const_nhds (x := Complex.I * ∫ y in y₁..y₂, H ((R : ℂ) + (y : ℂ) * Complex.I)))
  exact tendsto_nhds_unique hseq_lhs (hrhs_tend.congr fun n => (hseq_eq n).symm)

/-- **Leibniz–FTC Strip Identity:** for any closed horizontal strip `[y₁, y₂]` (`y₁ ≤ y₂`,
`Even d ∨ y₂ < 0`) containing NO right-half-plane critical height, and ANY real `u > 0`:
`∫_{y₁}^{y₂} (-y)^L exp(-u (|y|^d + i y)) dy = ∫_{Ioi (|y₂|^d)} H_u(x + i y₂) dx - ∫_{Ioi (|y₁|^d)} H_u(x + i y₁) dx`. -/
theorem strip_leibniz_identity {d L : ℕ} (hd : 3 ≤ d) {u y₁ y₂ : ℝ} (hu : 0 < u)
    (hle : y₁ ≤ y₂) (hy_ok : Even d ∨ y₂ < 0)
    (hnc : ∀ y ∈ Icc y₁ y₂, IsNonCritHeight d y) :
    (∫ y in y₁..y₂, ((-y : ℝ) : ℂ) ^ L * Complex.exp (-(u : ℂ) * (((|y| ^ d : ℝ) : ℂ) + (y : ℂ) * Complex.I))) =
      (∫ x in Ioi (|y₂| ^ d), sheetIntegrand d L u ((x : ℂ) + (y₂ : ℂ) * Complex.I)) -
      (∫ x in Ioi (|y₁| ^ d), sheetIntegrand d L u ((x : ℂ) + (y₁ : ℂ) * Complex.I)) := by
  obtain ⟨η, hη, hη_ok, hη_nc⟩ := strip_open_band hy_ok hnc
  let K_st : Set ℂ := {w : ℂ | |w.im| ^ d ≤ w.re ∧ w.im ∈ Icc (y₁ - η) (y₂ + η)}
  have hK_cl : IsClosed K_st :=
    (isClosed_le ((continuous_abs.comp Complex.continuous_im).pow d) Complex.continuous_re).inter
      (isClosed_Icc.preimage Complex.continuous_im)
  have hK_av : ∀ μ : Fin (d - 1), saddleValue d 1 μ.val ∉ K_st := fun μ hmem => by
    have hre : 0 < (saddleValue d 1 μ.val).re := by
      have hne := saddleValue_re_ne_zero d (by omega) 1 (Or.inl rfl) μ.val
      exact lt_of_le_of_ne (le_trans (pow_nonneg (abs_nonneg _) d) hmem.1) (Ne.symm hne)
    exact hη_nc (saddleValue d 1 μ.val).im hmem.2 μ hre rfl
  obtain ⟨c_st, hc_st, hc_st_bd⟩ := phasePolyDeriv_uniform_lower_of_isClosed hd hK_cl hK_av
  let M_y : ℝ := max |y₁ - η| |y₂ + η|
  let R_min : ℝ := M_y ^ d + 1
  have hpow_lt_R : ∀ (R : ℝ), R_min ≤ R → ∀ y ∈ Icc (y₁ - η) (y₂ + η), |y| ^ d + 1 ≤ R := fun R hR y hy => by
    have habs : |y| ≤ M_y := abs_le.mpr ⟨by linarith [hy.1, neg_abs_le (y₁ - η), le_max_left |y₁ - η| |y₂ + η|],
      by linarith [hy.2, le_abs_self (y₂ + η), le_max_right |y₁ - η| |y₂ + η|]⟩
    dsimp [R_min] at hR
    linarith [pow_le_pow_left₀ (abs_nonneg y) habs d]
  have hy1_ok : Even d ∨ y₁ ≤ 0 := hη_ok.imp id (fun h => by linarith)
  have hy2_ok : Even d ∨ y₂ ≤ 0 := hη_ok.imp id (fun h => by linarith)
  obtain ⟨_, _, _, hint1⟩ := sheetIntegrand_integrableOn hd hu hy1_ok (hnc y₁ ⟨le_rfl, hle⟩)
  obtain ⟨_, _, _, hint2⟩ := sheetIntegrand_integrableOn hd hu hy2_ok (hnc y₂ ⟨hle, le_rfl⟩)
  have htend1 : Tendsto (fun R : ℝ => ∫ x in (|y₁| ^ d)..R, sheetIntegrand d L u ((x : ℂ) + (y₁ : ℂ) * Complex.I))
      atTop (𝓝 (∫ x in Ioi (|y₁| ^ d), sheetIntegrand d L u ((x : ℂ) + (y₁ : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral_Ioi (|y₁| ^ d) hint1 tendsto_id
  have htend2 : Tendsto (fun R : ℝ => ∫ x in (|y₂| ^ d)..R, sheetIntegrand d L u ((x : ℂ) + (y₂ : ℂ) * Complex.I))
      atTop (𝓝 (∫ x in Ioi (|y₂| ^ d), sheetIntegrand d L u ((x : ℂ) + (y₂ : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral_Ioi (|y₂| ^ d) hint2 tendsto_id
  have hvert_zero : Tendsto (fun R : ℝ => Complex.I * ∫ y in y₁..y₂, sheetIntegrand d L u ((R : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let C_v : ℝ := |y₂ - y₁| * (2 * (1 + M_y)) ^ L / c_st + 1
    have hbd_v : ∀ᶠ R : ℝ in atTop,
        ‖Complex.I * ∫ y in y₁..y₂, sheetIntegrand d L u ((R : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          C_v * ((1 + R) ^ L * Real.exp (-u * R)) := by
      filter_upwards [Ici_mem_atTop (max R_min 1)] with R hR
      have hR_min : R_min ≤ R := le_trans (le_max_left _ _) hR
      have hR1 : 1 ≤ R := le_trans (le_max_right _ _) hR
      rw [norm_mul, Complex.norm_I, one_mul]
      have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun y : ℝ => sheetIntegrand d L u ((R : ℂ) + (y : ℂ) * Complex.I)) (a := y₁) (b := y₂)
        (C := (2 * (1 + M_y)) ^ L / c_st * ((1 + R) ^ L * Real.exp (-u * R))) fun y hy => by
          rw [uIoc_of_le hle] at hy
          have hy_abs : |y| ≤ M_y := abs_le.mpr ⟨by linarith [hy.1, neg_abs_le (y₁ - η), le_max_left |y₁ - η| |y₂ + η|],
            by linarith [hy.2, le_abs_self (y₂ + η), le_max_right |y₁ - η| |y₂ + η|]⟩
          have hMy_nn : 0 ≤ M_y := le_trans (abs_nonneg y) hy_abs
          have hy_y : Even d ∨ y ≤ 0 := hη_ok.imp id (fun h => by linarith [hy.2])
          have hpow_le : |y| ^ d ≤ R := by linarith [hpow_lt_R R hR_min y ⟨by linarith [hy.1], by linarith [hy.2]⟩]
          have hP := horizSheet_phasePoly_xy hd hy_y hpow_le (fun μ hre_μ him_μ => (hnc y ⟨hy.1.le, hy.2⟩ μ hre_μ him_μ).elim)
          have hP'_ge : c_st ≤ ‖phasePolyDeriv d (horizSheet d ((R : ℂ) + (y : ℂ) * Complex.I))‖ :=
            hc_st_bd _ (by rw [hP]; exact ⟨by simpa using hpow_le, by simp; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩)
          have hY_le : ‖horizSheet d ((R : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 2 * (1 + M_y) * (1 + R) := by
            have h1 := phasePoly_root_norm_le_linear hd hP
            have hw : ‖(R : ℂ) + (y : ℂ) * Complex.I‖ ≤ R + M_y := by
              calc ‖(R : ℂ) + (y : ℂ) * Complex.I‖ ≤ R + |y| := by
                    refine (norm_add_le _ _).trans ?_
                    rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
                      Real.norm_of_nonneg (by linarith), Real.norm_eq_abs]
                _ ≤ R + M_y := by linarith
            nlinarith [hMy_nn]
          unfold sheetIntegrand
          rw [norm_mul, norm_mul, norm_pow, norm_inv, Complex.norm_exp, sheetIntegrand_exp_re]
          calc ‖horizSheet d _‖ ^ L * ‖phasePolyDeriv d _‖⁻¹ * Real.exp (-u * R)
              ≤ (2 * (1 + M_y) * (1 + R)) ^ L * c_st⁻¹ * Real.exp (-u * R) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hY_le L) (inv_anti₀ hc_st hP'_ge)
                    (inv_nonneg.mpr (norm_nonneg _)) (pow_nonneg (by nlinarith [hMy_nn]) L))
                  (Real.exp_pos _).le
            _ = (2 * (1 + M_y)) ^ L / c_st * ((1 + R) ^ L * Real.exp (-u * R)) := by rw [mul_pow, div_eq_mul_inv]; ring
      calc ‖∫ y in y₁..y₂, _‖ ≤ ((2 * (1 + M_y)) ^ L / c_st * ((1 + R) ^ L * Real.exp (-u * R))) * |y₂ - y₁| := hint_bd
        _ = (|y₂ - y₁| * (2 * (1 + M_y)) ^ L / c_st) * ((1 + R) ^ L * Real.exp (-u * R)) := by ring
        _ ≤ C_v * ((1 + R) ^ L * Real.exp (-u * R)) :=
            mul_le_mul_of_nonneg_right (by dsimp [C_v]; linarith) (mul_nonneg (pow_nonneg (by linarith) L) (Real.exp_pos _).le)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbd_v ?_
    have h0 : Tendsto (fun t : ℝ => t ^ L * Real.exp (-u * t)) atTop (𝓝 0) := by
      have hbase := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero L).comp (tendsto_id.const_mul_atTop hu)
      have hrew : (fun t : ℝ => t ^ L * Real.exp (-u * t)) =
          fun t : ℝ => u⁻¹ ^ L * ((u * t) ^ L * Real.exp (-(u * t))) := by
        ext t
        rw [← mul_assoc, show u⁻¹ ^ L * (u * t) ^ L = (u⁻¹ * u) ^ L * t ^ L by rw [mul_pow, mul_pow]; ring,
          inv_mul_cancel₀ hu.ne', one_pow, one_mul, neg_mul]
      rw [hrew]; simpa using hbase.const_mul (u⁻¹ ^ L)
    have hshift : Tendsto (fun R : ℝ => (1 + R) ^ L * Real.exp (-u * R)) atTop (𝓝 0) := by
      have h1 := (h0.comp (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)).const_mul (Real.exp u)
      simpa using h1.congr fun R => by
        dsimp only [Function.comp_apply, id_eq]
        rw [mul_left_comm, ← Real.exp_add, show u + -u * (1 + R) = -u * R by ring, neg_mul]
    simpa using hshift.const_mul C_v
  have htend_rhs := (htend2.sub htend1).sub hvert_zero
  rw [sub_zero] at htend_rhs
  exact tendsto_nhds_unique tendsto_const_nhds
    (htend_rhs.congr' (Filter.mem_of_superset (Ici_mem_atTop R_min) fun R hR =>
      (strip_finite_R_identity hd hu hle hη hη_ok hη_nc hc_st hc_st_bd (hpow_lt_R R hR)).symm))

/-!
## Section 2: Outer-Ray Decay & Critical-Height Cut-Jump Limit (`cut_jump_limit`)
-/

private lemma exists_im_saddle_bound {d : ℕ} (hd : 3 ≤ d) :
    ∃ M : ℝ, 0 < M ∧ ∀ μ : Fin (d - 1), |(saddleValue d 1 μ.val).im| < M := by
  let f : Fin (d - 1) → ℝ := fun μ => |(saddleValue d 1 μ.val).im|
  have hne : (Finset.univ : Finset (Fin (d - 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine ⟨(Finset.univ : Finset (Fin (d - 1))).sup' hne f + 1, ?_, fun μ => ?_⟩
  · have h0 : 0 ≤ (Finset.univ : Finset (Fin (d - 1))).sup' hne f :=
      le_trans (abs_nonneg _) (Finset.le_sup' f (Finset.mem_univ (⟨0, by omega⟩ : Fin (d - 1))))
    linarith
  · have hle : f μ ≤ (Finset.univ : Finset (Fin (d - 1))).sup' hne f :=
      Finset.le_sup' f (Finset.mem_univ μ)
    dsimp [f] at hle; linarith

/-- Outer horizontal rays at `y = ±M` vanish exponentially as `M → +∞`. -/
theorem outer_ray_tendsto_zero {d L : ℕ} (hd : 3 ≤ d) {u : ℝ} (hu : 0 < u) (sgn : ℝ)
    (hsgn : sgn = 1 ∨ sgn = -1) (hpar : Even d ∨ sgn = -1) :
    Tendsto (fun M : ℝ => ∫ x in Ioi (M ^ d), sheetIntegrand d L u ((x : ℂ) + ((sgn * M : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 0) := by
  obtain ⟨M₀, hM₀_pos, hM₀_gt⟩ := exists_im_saddle_bound hd
  let K_out : Set ℂ := {w : ℂ | M₀ ≤ |w.im|}
  have hK_cl : IsClosed K_out := isClosed_le continuous_const (continuous_abs.comp Complex.continuous_im)
  have hK_av : ∀ μ : Fin (d - 1), saddleValue d 1 μ.val ∉ K_out := fun μ hmem => by
    have hlt := hM₀_gt μ
    dsimp [K_out] at hmem; linarith
  obtain ⟨c_out, hc_out, hc_out_bd⟩ := phasePolyDeriv_uniform_lower_of_isClosed hd hK_cl hK_av
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hdom_all : IntegrableOn (fun x : ℝ => (4 : ℝ) ^ L / c_out * ((1 + x) ^ (L + 1) * Real.exp (-u * x))) (Ioi 0) := by
    have h := (integrable_rpow_mul_poly_exp_neg_s2b (κ := 1) (c := u) zero_lt_one hu (L + 1)).const_mul ((4 : ℝ) ^ L / c_out)
    refine IntegrableOn.congr_fun h (fun x _ => ?_) measurableSet_Ioi
    simp only [sub_self, Real.rpow_zero, mul_one]; ring
  have hbd : ∀ᶠ M : ℝ in atTop,
      ‖∫ x in Ioi (M ^ d), sheetIntegrand d L u ((x : ℂ) + ((sgn * M : ℝ) : ℂ) * Complex.I)‖ ≤
        ∫ x in Ioi (M ^ d), (4 : ℝ) ^ L / c_out * ((1 + x) ^ (L + 1) * Real.exp (-u * x)) := by
    filter_upwards [Ici_mem_atTop (max M₀ 1)] with M hM
    have hM_ge0 : M₀ ≤ M := le_trans (le_max_left _ _) hM
    have hM1 : 1 ≤ M := le_trans (le_max_right _ _) hM
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
    have habs_sM : |sgn * M| = M := by
      rw [abs_mul, show |sgn| = 1 by rcases hsgn with rfl | rfl <;> simp, one_mul, abs_of_pos hM_pos]
    have hnc : IsNonCritHeight d (sgn * M) := fun μ _ him => by
      have hlt := hM₀_gt μ
      rw [← him, habs_sM] at hlt; linarith
    have hy_ok : Even d ∨ sgn * M ≤ 0 := hpar.imp id (fun h => by rw [h]; linarith)
    obtain ⟨_, _, _, hint_s⟩ := sheetIntegrand_integrableOn hd hu hy_ok hnc
    rw [habs_sM] at hint_s
    refine (norm_integral_le_integral_norm _).trans ?_
    refine setIntegral_mono_on hint_s.norm (hdom_all.mono_set (Ioi_subset_Ioi (pow_nonneg hM_pos.le d)))
      measurableSet_Ioi fun x hx => ?_
    have hx_gt : M ^ d < x := hx
    have hM_le_x : M ≤ x := by
      have : M ≤ M ^ d := by
        calc M = M ^ 1 := (pow_one M).symm
          _ ≤ M ^ d := pow_le_pow_right₀ hM1 (by omega)
      linarith
    have hP := horizSheet_phasePoly_xy hd (x := x) hy_ok (by rw [habs_sM]; exact hx_gt.le)
      (fun μ hre_μ him_μ => (hnc μ hre_μ him_μ).elim)
    have hP'_ge : c_out ≤ ‖phasePolyDeriv d (horizSheet d ((x : ℂ) + ((sgn * M : ℝ) : ℂ) * Complex.I))‖ :=
      hc_out_bd _ (by rw [hP]; simp [K_out, habs_sM]; exact hM_ge0)
    have hY_le : ‖horizSheet d ((x : ℂ) + ((sgn * M : ℝ) : ℂ) * Complex.I)‖ ≤ 4 * (1 + x) := by
      have h1 := phasePoly_root_norm_le_linear hd hP
      have hw : ‖(x : ℂ) + ((sgn * M : ℝ) : ℂ) * Complex.I‖ ≤ x + M := by
        calc ‖(x : ℂ) + ((sgn * M : ℝ) : ℂ) * Complex.I‖ ≤ |x| + |sgn * M| := by
              refine (norm_add_le _ _).trans ?_
              rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
          _ = x + M := by rw [abs_of_pos (lt_of_lt_of_le hM_pos hM_le_x), habs_sM]
      linarith
    unfold sheetIntegrand
    rw [norm_mul, norm_mul, norm_pow, norm_inv, Complex.norm_exp, sheetIntegrand_exp_re]
    calc ‖horizSheet d _‖ ^ L * ‖phasePolyDeriv d _‖⁻¹ * Real.exp (-u * x)
        ≤ (4 * (1 + x)) ^ L * c_out⁻¹ * Real.exp (-u * x) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hY_le L) (inv_anti₀ hc_out hP'_ge)
              (inv_nonneg.mpr (norm_nonneg _)) (pow_nonneg (by linarith [hM_pos, hM_le_x]) L))
            (Real.exp_pos _).le
      _ = (4 : ℝ) ^ L / c_out * ((1 + x) ^ L * Real.exp (-u * x)) := by rw [mul_pow, div_eq_mul_inv]; ring
      _ ≤ (4 : ℝ) ^ L / c_out * ((1 + x) ^ (L + 1) * Real.exp (-u * x)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [hM_pos, hM_le_x]) (Nat.le_succ L)) (Real.exp_pos _).le)
            (div_nonneg (pow_nonneg (by norm_num) L) hc_out.le)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbd ?_
  let f_dom : ℝ → ℝ := fun x => (4 : ℝ) ^ L / c_out * ((1 + x) ^ (L + 1) * Real.exp (-u * x))
  have htend_full : Tendsto (fun M : ℝ => ∫ x in (0 : ℝ)..(M ^ d), f_dom x) atTop (𝓝 (∫ x in Ioi (0 : ℝ), f_dom x)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hdom_all (tendsto_pow_atTop (by omega : d ≠ 0))
  have htend_tail : Tendsto (fun M : ℝ => (∫ x in Ioi (0 : ℝ), f_dom x) - ∫ x in (0 : ℝ)..(M ^ d), f_dom x)
      atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := ∫ x in Ioi (0 : ℝ), f_dom x)).sub htend_full
    rwa [sub_self] at h
  refine htend_tail.congr' (by
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with M hM
    have hMd_nn : 0 ≤ M ^ d := pow_nonneg hM d
    rw [intervalIntegral.integral_of_le hMd_nn]
    have hunion : Ioi (0 : ℝ) = Ioc 0 (M ^ d) ∪ Ioi (M ^ d) := (Ioc_union_Ioi_eq_Ioi hMd_nn).symm
    have hsplit := setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi
      (hdom_all.mono_set Ioc_subset_Ioi_self) (hdom_all.mono_set (Ioi_subset_Ioi hMd_nn))
    rw [← hunion] at hsplit; linarith)

private lemma integral_Ioi_add_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (f : ℝ → E) :
    ∫ x in Ioi a, f x = ∫ r in Ioi (0 : ℝ), f (a + r) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self (fun x : ℝ => (Ioi a).indicator f x) a]
  congr 1; ext r
  by_cases hr : 0 < r
  · rw [Set.indicator_of_mem (show a < a + r by linarith), Set.indicator_of_mem hr]
  · rw [Set.indicator_of_notMem (show ¬ a < a + r by linarith), Set.indicator_of_notMem hr]

private lemma integrableOn_Ioi_add_left {E : Type*} [NormedAddCommGroup E]
    {a : ℝ} {f : ℝ → E} (hf : IntegrableOn f (Ioi a)) :
    IntegrableOn (fun r : ℝ => f (a + r)) (Ioi 0) := by
  rw [← integrable_indicator_iff measurableSet_Ioi] at hf ⊢
  refine (hf.comp_add_left a).congr (ae_of_all _ fun r => ?_)
  dsimp only
  by_cases hr : 0 < r
  · rw [Set.indicator_of_mem (show a < a + r by linarith), Set.indicator_of_mem hr]
  · rw [Set.indicator_of_notMem (show ¬ a < a + r by linarith), Set.indicator_of_notMem hr]

private lemma cut_jump_exp_split (u c_ν x ε : ℝ) :
    Complex.exp (-(u : ℂ) * ((x : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (-(u : ℂ) * ((x : ℂ) + (c_ν : ℂ) * Complex.I)) * Complex.exp ((u * ε : ℝ) * Complex.I) ∧
    Complex.exp (-(u : ℂ) * ((x : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (-(u : ℂ) * ((x : ℂ) + (c_ν : ℂ) * Complex.I)) * Complex.exp (-((u * ε : ℝ) * Complex.I)) := by
  constructor <;> (rw [← Complex.exp_add]; congr 1; push_cast; ring)

private lemma cut_jump_piece1 {d L : ℕ} (hd : 3 ≤ d) {ν : Fin (d - 1)}
    (hy_ok : Even d ∨ (saddleValue d 1 ν.val).im ≤ 0) {u δ_cut ε_cut c_L : ℝ}
    (hu : 0 < u) (hδ_cut : 0 < δ_cut) (hδ_lt : δ_cut < (saddleValue d 1 ν.val).re - |(saddleValue d 1 ν.val).im| ^ d)
    (hε_cut : 0 < ε_cut) (hc_L : 0 < c_L)
    (hε_h : ∀ ε : ℝ, 0 < ε → ε < ε_cut →
      IsNonCritHeight d ((saddleValue d 1 ν.val).im - ε) ∧
      IsNonCritHeight d ((saddleValue d 1 ν.val).im + ε) ∧
      (Even d ∨ (saddleValue d 1 ν.val).im + ε ≤ 0) ∧
      |(saddleValue d 1 ν.val).im - ε| ^ d < (saddleValue d 1 ν.val).re - δ_cut ∧
      |(saddleValue d 1 ν.val).im + ε| ^ d < (saddleValue d 1 ν.val).re - δ_cut)
    (hc_L_bd : ∀ y : ℂ, |(phasePoly d y).im| ^ d ≤ (phasePoly d y).re ∧
      (phasePoly d y).re ≤ (saddleValue d 1 ν.val).re - δ_cut ∧
      |(phasePoly d y).im - (saddleValue d 1 ν.val).im| ≤ ε_cut / 2 → c_L ≤ ‖phasePolyDeriv d y‖) :
    let c_ν := (saddleValue d 1 ν.val).im
    let x_m := (saddleValue d 1 ν.val).re - δ_cut
    Tendsto (fun ε : ℝ =>
      (∫ x in Ioc (|c_ν - ε| ^ d) x_m, sheetIntegrand d L u ((x : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I)) -
      (∫ x in Ioc (|c_ν + ε| ^ d) x_m, sheetIntegrand d L u ((x : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  intro c_ν x_m
  let ε₂ : ℝ := ε_cut / 2
  have hε₂ : 0 < ε₂ := half_pos hε_cut
  have hx_m_pos : 0 < x_m := by
    have : 0 ≤ |c_ν| ^ d := pow_nonneg (abs_nonneg _) d
    dsimp [x_m, c_ν] at *; linarith
  let B₁ : ℝ := 2 * (2 * (1 + x_m + |c_ν| + ε₂)) ^ L / c_L + 1
  have hrew : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∫ x in Ioc (|c_ν - ε| ^ d) x_m, sheetIntegrand d L u ((x : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I)) -
      (∫ x in Ioc (|c_ν + ε| ^ d) x_m, sheetIntegrand d L u ((x : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I)) =
      ∫ x in Ioc (0 : ℝ) x_m,
        ((Ioc (|c_ν - ε| ^ d) x_m).indicator (fun x => sheetIntegrand d L u ((x : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I)) x -
         (Ioc (|c_ν + ε| ^ d) x_m).indicator (fun x => sheetIntegrand d L u ((x : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I)) x) := by
    filter_upwards [Ioo_mem_nhdsGT hε₂] with ε hε
    obtain ⟨hnc_m, hnc_p, hy_p_ok, _, _⟩ := hε_h ε hε.1 (lt_trans hε.2 (half_lt_self hε_cut))
    obtain ⟨_, _, _, hint_m⟩ := sheetIntegrand_integrableOn (L := L) hd hu (hy_ok.imp id (fun h => by linarith [hε.1])) hnc_m
    obtain ⟨_, _, _, hint_p⟩ := sheetIntegrand_integrableOn (L := L) hd hu hy_p_ok hnc_p
    have hsub_m : Ioc (|c_ν - ε| ^ d) x_m ⊆ Ioc (0 : ℝ) x_m :=
      fun x hx => ⟨lt_of_le_of_lt (pow_nonneg (abs_nonneg _) d) hx.1, hx.2⟩
    have hsub_p : Ioc (|c_ν + ε| ^ d) x_m ⊆ Ioc (0 : ℝ) x_m :=
      fun x hx => ⟨lt_of_le_of_lt (pow_nonneg (abs_nonneg _) d) hx.1, hx.2⟩
    have hi1 : IntegrableOn ((Ioc (|c_ν - ε| ^ d) x_m).indicator
        (fun x => sheetIntegrand d L u ((x : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I))) (Ioc 0 x_m) := by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc, IntegrableOn, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr hsub_m]
      exact hint_m.mono_set Ioc_subset_Ioi_self
    have hi2 : IntegrableOn ((Ioc (|c_ν + ε| ^ d) x_m).indicator
        (fun x => sheetIntegrand d L u ((x : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I))) (Ioc 0 x_m) := by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc, IntegrableOn, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr hsub_p]
      exact hint_p.mono_set Ioc_subset_Ioi_self
    rw [integral_sub hi1 hi2, setIntegral_indicator measurableSet_Ioc, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr hsub_m, inter_eq_right.mpr hsub_p]
  refine Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
  have hzero_int : (0 : ℂ) = ∫ _ in Ioc (0 : ℝ) x_m, (0 : ℂ) := by simp
  rw [hzero_int]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B₁) ?_ ?_ (integrableOn_const (by simp)) ?_
  · filter_upwards [Ioo_mem_nhdsGT hε₂] with ε hε
    obtain ⟨hnc_m, hnc_p, hy_p_ok, _, _⟩ := hε_h ε hε.1 (lt_trans hε.2 (half_lt_self hε_cut))
    obtain ⟨_, _, _, hint_m⟩ := sheetIntegrand_integrableOn (L := L) hd hu (hy_ok.imp id (fun h => by linarith [hε.1])) hnc_m
    obtain ⟨_, _, _, hint_p⟩ := sheetIntegrand_integrableOn (L := L) hd hu hy_p_ok hnc_p
    have hsub_m : Ioc (|c_ν - ε| ^ d) x_m ⊆ Ioc (0 : ℝ) x_m :=
      fun x hx => ⟨lt_of_le_of_lt (pow_nonneg (abs_nonneg _) d) hx.1, hx.2⟩
    have hsub_p : Ioc (|c_ν + ε| ^ d) x_m ⊆ Ioc (0 : ℝ) x_m :=
      fun x hx => ⟨lt_of_le_of_lt (pow_nonneg (abs_nonneg _) d) hx.1, hx.2⟩
    have hi1 : IntegrableOn ((Ioc (|c_ν - ε| ^ d) x_m).indicator
        (fun x => sheetIntegrand d L u ((x : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I))) (Ioc 0 x_m) := by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc, IntegrableOn, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr hsub_m]
      exact hint_m.mono_set Ioc_subset_Ioi_self
    have hi2 : IntegrableOn ((Ioc (|c_ν + ε| ^ d) x_m).indicator
        (fun x => sheetIntegrand d L u ((x : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I))) (Ioc 0 x_m) := by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc, IntegrableOn, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr hsub_p]
      exact hint_p.mono_set Ioc_subset_Ioi_self
    exact (hi1.sub hi2).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT hε₂] with ε hε
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    obtain ⟨hnc_m, hnc_p, hy_p_ok, _, _⟩ := hε_h ε hε.1 (lt_trans hε.2 (half_lt_self hε_cut))
    have hy_m_ok : Even d ∨ c_ν - ε ≤ 0 := hy_ok.imp id (fun h => by linarith [hε.1])
    have hbd_side : ∀ (y : ℝ), (Even d ∨ y ≤ 0) → IsNonCritHeight d y → |y - c_ν| ≤ ε₂ →
        ‖(Ioc (|y| ^ d) x_m).indicator (fun t => sheetIntegrand d L u ((t : ℂ) + (y : ℂ) * Complex.I)) x‖ ≤
          (2 * (1 + x_m + |c_ν| + ε₂)) ^ L / c_L := fun y hy_y hnc_y hyd => by
      by_cases hxm : x ∈ Ioc (|y| ^ d) x_m
      · rw [Set.indicator_of_mem hxm]
        have hP := horizSheet_phasePoly_xy hd hy_y hxm.1.le (fun μ hre_μ him_μ => (hnc_y μ hre_μ him_μ).elim)
        have hP'_ge : c_L ≤ ‖phasePolyDeriv d (horizSheet d ((x : ℂ) + (y : ℂ) * Complex.I))‖ :=
          hc_L_bd _ (by rw [hP]; exact ⟨by simpa using hxm.1.le, by simpa using hxm.2, by simpa using hyd⟩)
        have hw_le : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ x_m + |c_ν| + ε₂ := by
          have hy_abs : |y| ≤ |c_ν| + ε₂ := by have := abs_sub_abs_le_abs_sub y c_ν; linarith
          calc ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ x + |y| := by
                refine (norm_add_le _ _).trans ?_
                rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
                  Real.norm_of_nonneg hx.1.le, Real.norm_eq_abs]
            _ ≤ x_m + |c_ν| + ε₂ := by linarith [hx.2]
        have hY_le : ‖horizSheet d ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 2 * (1 + x_m + |c_ν| + ε₂) := by
          have := phasePoly_root_norm_le_linear hd hP; linarith
        have hexp_le1 : ‖Complex.exp (-(u : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))‖ ≤ 1 := by
          rw [Complex.norm_exp, Real.exp_le_one_iff, sheetIntegrand_exp_re]
          nlinarith [hx.1]
        unfold sheetIntegrand
        rw [norm_mul, norm_mul, norm_pow, norm_inv]
        have hbase_nn : 0 ≤ 2 * (1 + x_m + |c_ν| + ε₂) := by linarith [abs_nonneg c_ν]
        calc ‖horizSheet d _‖ ^ L * ‖phasePolyDeriv d _‖⁻¹ * ‖Complex.exp _‖
            ≤ (2 * (1 + x_m + |c_ν| + ε₂)) ^ L * c_L⁻¹ * 1 :=
              mul_le_mul
                (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hY_le L) (inv_anti₀ hc_L hP'_ge)
                  (inv_nonneg.mpr (norm_nonneg _)) (pow_nonneg hbase_nn L))
                hexp_le1 (norm_nonneg _) (mul_nonneg (pow_nonneg hbase_nn L) (inv_nonneg.mpr hc_L.le))
          _ = (2 * (1 + x_m + |c_ν| + ε₂)) ^ L / c_L := by rw [mul_one, div_eq_mul_inv]
      · rw [Set.indicator_of_notMem hxm, norm_zero]
        exact div_nonneg (pow_nonneg (by linarith [abs_nonneg c_ν]) L) hc_L.le
    have hb1 := hbd_side (c_ν - ε) hy_m_ok hnc_m (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hε.1]; exact hε.2.le)
    have hb2 := hbd_side (c_ν + ε) hy_p_ok hnc_p (by rw [add_sub_cancel_left, abs_of_pos hε.1]; exact hε.2.le)
    have h2div : 2 * (2 * (1 + x_m + |c_ν| + ε₂)) ^ L / c_L =
        (2 * (1 + x_m + |c_ν| + ε₂)) ^ L / c_L + (2 * (1 + x_m + |c_ν| + ε₂)) ^ L / c_L := by ring
    calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
      _ ≤ 2 * (2 * (1 + x_m + |c_ν| + ε₂)) ^ L / c_L := by rw [h2div]; exact add_le_add hb1 hb2
      _ ≤ B₁ := by dsimp [B₁]; linarith
  · have hae_ne : ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) x_m), x ≠ |c_ν| ^ d := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := |c_ν| ^ d))] with x hx _
      exact hx
    have ht_sub : Tendsto (fun ε : ℝ => c_ν - ε) (𝓝[>] (0 : ℝ)) (𝓝 c_ν) := by
      have hc : Continuous (fun ε : ℝ => c_ν - ε) := continuous_const.sub continuous_id
      have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
      simpa only [sub_zero] using ht
    have ht_add : Tendsto (fun ε : ℝ => c_ν + ε) (𝓝[>] (0 : ℝ)) (𝓝 c_ν) := by
      have hc : Continuous (fun ε : ℝ => c_ν + ε) := continuous_const.add continuous_id
      have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
      simpa only [add_zero] using ht
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_ne] with x hx hx_ne
    have hc_pow : ContinuousAt (fun y : ℝ => |y| ^ d) c_ν := (continuous_abs.pow d).continuousAt
    rcases lt_or_gt_of_ne hx_ne with hlt | hgt
    · have hev_m : ∀ᶠ ε in 𝓝[>] (0 : ℝ), x < |c_ν - ε| ^ d :=
        (hc_pow.tendsto.comp ht_sub).eventually (Ioi_mem_nhds hlt)
      have hev_p : ∀ᶠ ε in 𝓝[>] (0 : ℝ), x < |c_ν + ε| ^ d :=
        (hc_pow.tendsto.comp ht_add).eventually (Ioi_mem_nhds hlt)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev_m, hev_p] with ε h1 h2
      have hnm : x ∉ Ioc (|c_ν - ε| ^ d) x_m := fun hm => not_lt_of_ge hm.1.le h1
      have hnp : x ∉ Ioc (|c_ν + ε| ^ d) x_m := fun hp => not_lt_of_ge hp.1.le h2
      rw [Set.indicator_of_notMem hnm, Set.indicator_of_notMem hnp, sub_self]
    · have hev_m : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |c_ν - ε| ^ d < x :=
        (hc_pow.tendsto.comp ht_sub).eventually (Iio_mem_nhds hgt)
      have hev_p : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |c_ν + ε| ^ d < x :=
        (hc_pow.tendsto.comp ht_add).eventually (Iio_mem_nhds hgt)
      have hy_strict : Even d ∨ c_ν < 0 := by
        rcases hy_ok with hev | hle
        · exact Or.inl hev
        · by_cases hev : Even d
          · exact Or.inl hev
          · exact Or.inr (lt_of_le_of_ne hle (saddleValue_im_ne_zero_of_odd hd (Nat.not_even_iff_odd.mp hev) ν.val))
      have hav_x : ∀ μ : Fin (d - 1), 0 < (saddleValue d 1 μ.val).re →
          c_ν = (saddleValue d 1 μ.val).im → x < (saddleValue d 1 μ.val).re := fun μ _ him => by
        have hμ : ν = μ := saddleValue_im_inj hd him
        rw [← hμ]; dsimp [x_m] at hx; linarith [hx.2]
      have hsd := horizSheet_hasStrictDerivAt hd (w := (x : ℂ) + (c_ν : ℂ) * Complex.I)
        (by simpa using hy_strict) (by simpa using hgt) (by simpa using hav_x)
      have hP := horizSheet_phasePoly_xy hd hy_ok hgt.le hav_x
      have hP'_ne : phasePolyDeriv d (horizSheet d ((x : ℂ) + (c_ν : ℂ) * Complex.I)) ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le hc_L (hc_L_bd _ (by
          rw [hP]
          refine ⟨by simpa using hgt.le, by simpa using hx.2, ?_⟩
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add, sub_self, abs_zero]
          exact (half_pos hε_cut).le)))
      have hH_c : ContinuousAt (sheetIntegrand d L u) ((x : ℂ) + (c_ν : ℂ) * Complex.I) := by
        unfold sheetIntegrand
        exact ((hsd.hasDerivAt.continuousAt.pow L).mul
          (((continuous_phasePolyDeriv d).continuousAt.comp hsd.hasDerivAt.continuousAt).inv₀ hP'_ne)).mul
          ((continuous_const.mul continuous_id).cexp).continuousAt
      have h1 : Tendsto (fun ε : ℝ => sheetIntegrand d L u ((x : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I))
          (𝓝[>] (0 : ℝ)) (𝓝 (sheetIntegrand d L u ((x : ℂ) + (c_ν : ℂ) * Complex.I))) :=
        hH_c.tendsto.comp (tendsto_const_nhds.add ((Complex.continuous_ofReal.continuousAt.tendsto.comp ht_sub).mul_const Complex.I))
      have h2 : Tendsto (fun ε : ℝ => sheetIntegrand d L u ((x : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I))
          (𝓝[>] (0 : ℝ)) (𝓝 (sheetIntegrand d L u ((x : ℂ) + (c_ν : ℂ) * Complex.I))) :=
        hH_c.tendsto.comp (tendsto_const_nhds.add ((Complex.continuous_ofReal.continuousAt.tendsto.comp ht_add).mul_const Complex.I))
      have hsub := h1.sub h2
      rw [sub_self] at hsub
      refine hsub.congr' ?_
      filter_upwards [hev_m, hev_p] with ε hm hp
      have h1m : x ∈ Ioc (|c_ν - ε| ^ d) x_m := ⟨hm, hx.2⟩
      have h1p : x ∈ Ioc (|c_ν + ε| ^ d) x_m := ⟨hp, hx.2⟩
      rw [Set.indicator_of_mem h1m, Set.indicator_of_mem h1p]

private lemma cut_jump_piece2 {d L : ℕ} (hd : 3 ≤ d) {ν : Fin (d - 1)}
    (hy_ok : Even d ∨ (saddleValue d 1 ν.val).im ≤ 0) {u δ_cut ε_cut C_cut : ℝ}
    (hu : 0 < u) (hδ_lt : δ_cut < (saddleValue d 1 ν.val).re - |(saddleValue d 1 ν.val).im| ^ d)
    (hε_cut : 0 < ε_cut)
    (hε_h : ∀ ε : ℝ, 0 < ε → ε < ε_cut →
      IsNonCritHeight d ((saddleValue d 1 ν.val).im - ε) ∧
      IsNonCritHeight d ((saddleValue d 1 ν.val).im + ε) ∧
      (Even d ∨ (saddleValue d 1 ν.val).im + ε ≤ 0) ∧
      |(saddleValue d 1 ν.val).im - ε| ^ d < (saddleValue d 1 ν.val).re - δ_cut ∧
      |(saddleValue d 1 ν.val).im + ε| ^ d < (saddleValue d 1 ν.val).re - δ_cut)
    (hleft_lim : ∀ x : ℝ, (saddleValue d 1 ν.val).re - δ_cut ≤ x → x < (saddleValue d 1 ν.val).re →
      Tendsto (fun ε : ℝ =>
        (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)) ^ L *
          (phasePolyDeriv d (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)))⁻¹ -
        (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)) ^ L *
          (phasePolyDeriv d (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)))⁻¹)
        (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hleft_bd : ∀ x : ℝ, (saddleValue d 1 ν.val).re - δ_cut ≤ x → x < (saddleValue d 1 ν.val).re →
      ∀ ε : ℝ, 0 < ε → ε < ε_cut →
        ‖(horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)) ^ L *
          (phasePolyDeriv d (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)))⁻¹‖ +
        ‖(horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)) ^ L *
          (phasePolyDeriv d (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)))⁻¹‖ ≤
          C_cut * ((saddleValue d 1 ν.val).re - x) ^ (-(1 / 2 : ℝ))) :
    let c_ν := (saddleValue d 1 ν.val).im
    let σ_re := (saddleValue d 1 ν.val).re
    let x_m := σ_re - δ_cut
    Tendsto (fun ε : ℝ =>
      (∫ x in Ioc x_m σ_re, sheetIntegrand d L u ((x : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I)) -
      (∫ x in Ioc x_m σ_re, sheetIntegrand d L u ((x : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  intro c_ν σ_re x_m
  have hx_m_pos : 0 < x_m := by
    have : 0 ≤ |c_ν| ^ d := pow_nonneg (abs_nonneg _) d
    dsimp [x_m, σ_re, c_ν] at *; linarith
  have hdom2 : IntegrableOn (fun x : ℝ => C_cut * (σ_re - x) ^ (-(1 / 2 : ℝ))) (Ioc x_m σ_re) := by
    have h1 : IntervalIntegrable (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) volume 0 δ_cut :=
      intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ)) (by norm_num)
    have hsub := h1.comp_sub_left σ_re
    rw [sub_zero] at hsub
    exact hsub.symm.1.const_mul C_cut
  have hrew2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∫ x in Ioc x_m σ_re, sheetIntegrand d L u ((x : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I)) -
      (∫ x in Ioc x_m σ_re, sheetIntegrand d L u ((x : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I)) =
      ∫ x in Ioc x_m σ_re,
        (sheetIntegrand d L u ((x : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I) -
         sheetIntegrand d L u ((x : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I)) := by
    filter_upwards [Ioo_mem_nhdsGT hε_cut] with ε hε
    obtain ⟨hnc_m, hnc_p, hy_p_ok, hpow_m, hpow_p⟩ := hε_h ε hε.1 hε.2
    obtain ⟨_, _, _, hint_m⟩ := sheetIntegrand_integrableOn (L := L) hd hu (hy_ok.imp id (fun h => by linarith [hε.1])) hnc_m
    obtain ⟨_, _, _, hint_p⟩ := sheetIntegrand_integrableOn (L := L) hd hu hy_p_ok hnc_p
    have hsub_m : Ioc x_m σ_re ⊆ Ioi (|c_ν - ε| ^ d) := fun x hx => lt_trans hpow_m hx.1
    have hsub_p : Ioc x_m σ_re ⊆ Ioi (|c_ν + ε| ^ d) := fun x hx => lt_trans hpow_p hx.1
    rw [integral_sub (hint_m.mono_set hsub_m) (hint_p.mono_set hsub_p)]
  refine Tendsto.congr' (hrew2.mono fun _ h => h.symm) ?_
  have hzero_int : (0 : ℂ) = ∫ _ in Ioc x_m σ_re, (0 : ℂ) := by simp
  rw [hzero_int]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => C_cut * (σ_re - x) ^ (-(1 / 2 : ℝ))) ?_ ?_ hdom2 ?_
  · filter_upwards [Ioo_mem_nhdsGT hε_cut] with ε hε
    obtain ⟨hnc_m, hnc_p, hy_p_ok, hpow_m, hpow_p⟩ := hε_h ε hε.1 hε.2
    obtain ⟨_, _, _, hint_m⟩ := sheetIntegrand_integrableOn (L := L) hd hu (hy_ok.imp id (fun h => by linarith [hε.1])) hnc_m
    obtain ⟨_, _, _, hint_p⟩ := sheetIntegrand_integrableOn (L := L) hd hu hy_p_ok hnc_p
    have hsub_m : Ioc x_m σ_re ⊆ Ioi (|c_ν - ε| ^ d) := fun x hx => lt_trans hpow_m hx.1
    have hsub_p : Ioc x_m σ_re ⊆ Ioi (|c_ν + ε| ^ d) := fun x hx => lt_trans hpow_p hx.1
    exact ((hint_m.mono_set hsub_m).sub (hint_p.mono_set hsub_p)).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT hε_cut] with ε hε
    have hae_lt : ∀ᵐ x ∂volume.restrict (Ioc x_m σ_re), x < σ_re := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := σ_re))] with x hx hmem
      exact lt_of_le_of_ne hmem.2 hx
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_lt] with x hx hx_lt
    have hexp_le1 : ∀ (y : ℝ), ‖Complex.exp (-(u : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))‖ ≤ 1 := fun y => by
      rw [Complex.norm_exp, Real.exp_le_one_iff, sheetIntegrand_exp_re]; nlinarith [hx.1, hx_m_pos]
    unfold sheetIntegrand
    calc ‖_ - _‖
        ≤ ‖(horizSheet d ((x : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I)) ^ L *
            (phasePolyDeriv d (horizSheet d ((x : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I)))⁻¹ *
            Complex.exp (-(u : ℂ) * ((x : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I))‖ +
          ‖(horizSheet d ((x : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I)) ^ L *
            (phasePolyDeriv d (horizSheet d ((x : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I)))⁻¹ *
            Complex.exp (-(u : ℂ) * ((x : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I))‖ := norm_sub_le _ _
      _ ≤ ‖(horizSheet d ((x : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I)) ^ L *
            (phasePolyDeriv d (horizSheet d ((x : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I)))⁻¹‖ +
          ‖(horizSheet d ((x : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I)) ^ L *
            (phasePolyDeriv d (horizSheet d ((x : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I)))⁻¹‖ := by
            refine add_le_add ?_ ?_
            · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hexp_le1 _)
            · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hexp_le1 _)
      _ ≤ C_cut * (σ_re - x) ^ (-(1 / 2 : ℝ)) := hleft_bd x hx.1.le hx_lt ε hε.1 hε.2
  · have hae_lt : ∀ᵐ x ∂volume.restrict (Ioc x_m σ_re), x < σ_re := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := σ_re))] with x hx hmem
      exact lt_of_le_of_ne hmem.2 hx
    have ht_e1 : Tendsto (fun ε : ℝ => Complex.exp ((u * ε : ℝ) * Complex.I)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hc : Continuous (fun ε : ℝ => Complex.exp ((u * ε : ℝ) * Complex.I)) :=
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const).cexp
      have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
      simpa only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero] using ht
    have ht_e2 : Tendsto (fun ε : ℝ => Complex.exp (-((u * ε : ℝ) * Complex.I))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hc : Continuous (fun ε : ℝ => Complex.exp (-((u * ε : ℝ) * Complex.I))) :=
        (((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const).neg).cexp
      have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
      simpa only [mul_zero, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero] using ht
    have ht_ediff : Tendsto (fun ε : ℝ => ‖Complex.exp ((u * ε : ℝ) * Complex.I) - Complex.exp (-((u * ε : ℝ) * Complex.I))‖)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hd0 := ht_e1.sub ht_e2
      rw [sub_self] at hd0
      exact tendsto_zero_iff_norm_tendsto_zero.mp hd0
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_lt] with x hx hx_lt
    let Am : ℝ → ℂ := fun ε => (horizSheet d ((x : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I)) ^ L *
      (phasePolyDeriv d (horizSheet d ((x : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I)))⁻¹
    let Ap : ℝ → ℂ := fun ε => (horizSheet d ((x : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I)) ^ L *
      (phasePolyDeriv d (horizSheet d ((x : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I)))⁻¹
    have hfactor : ∀ ε : ℝ,
        sheetIntegrand d L u ((x : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I) -
        sheetIntegrand d L u ((x : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-(u : ℂ) * ((x : ℂ) + (c_ν : ℂ) * Complex.I)) *
          (Complex.exp ((u * ε : ℝ) * Complex.I) * (Am ε - Ap ε) +
           (Complex.exp ((u * ε : ℝ) * Complex.I) - Complex.exp (-((u * ε : ℝ) * Complex.I))) * Ap ε) := fun ε => by
      unfold sheetIntegrand
      rw [(cut_jump_exp_split u c_ν x ε).1, (cut_jump_exp_split u c_ν x ε).2]
      dsimp [Am, Ap]; ring
    simp_rw [hfactor]
    have hlim_Am : Tendsto (fun ε : ℝ => Am ε - Ap ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := hleft_lim x hx.1.le hx_lt
    have ht1 : Tendsto (fun ε : ℝ => Complex.exp ((u * ε : ℝ) * Complex.I) * (Am ε - Ap ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := ht_e1.mul hlim_Am; rw [mul_zero] at h; exact h
    have ht2 : Tendsto (fun ε : ℝ => (Complex.exp ((u * ε : ℝ) * Complex.I) - Complex.exp (-((u * ε : ℝ) * Complex.I))) * Ap ε)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbd_lim := ht_ediff.mul_const (C_cut * (σ_re - x) ^ (-(1 / 2 : ℝ)))
      rw [zero_mul] at hbd_lim
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hbd_lim
      filter_upwards [Ioo_mem_nhdsGT hε_cut] with ε hε
      rw [norm_mul]
      have hAp_bd : ‖Ap ε‖ ≤ C_cut * (σ_re - x) ^ (-(1 / 2 : ℝ)) :=
        le_trans (le_add_of_nonneg_left (norm_nonneg (Am ε))) (hleft_bd x hx.1.le hx_lt ε hε.1 hε.2)
      exact mul_le_mul_of_nonneg_left hAp_bd (norm_nonneg _)
    have ht_sum := (ht1.add ht2).const_mul (Complex.exp (-(u : ℂ) * ((x : ℂ) + (c_ν : ℂ) * Complex.I)))
    rw [add_zero, mul_zero] at ht_sum
    exact ht_sum

private lemma cut_jump_piece3 {d L : ℕ} (hd : 3 ≤ d) {ν : Fin (d - 1)}
    (hy_ok : Even d ∨ (saddleValue d 1 ν.val).im ≤ 0) {u : ℝ} (hu : 0 < u)
    {b : ℂ → ℂ} {δ_cut ε_cut C_cut : ℝ} (hδ_cut : 0 < δ_cut) (hε_cut : 0 < ε_cut)
    (hε_h : ∀ ε : ℝ, 0 < ε → ε < ε_cut →
      IsNonCritHeight d ((saddleValue d 1 ν.val).im - ε) ∧
      IsNonCritHeight d ((saddleValue d 1 ν.val).im + ε) ∧
      (Even d ∨ (saddleValue d 1 ν.val).im + ε ≤ 0) ∧
      |(saddleValue d 1 ν.val).im - ε| ^ d < (saddleValue d 1 ν.val).re - δ_cut ∧
      |(saddleValue d 1 ν.val).im + ε| ^ d < (saddleValue d 1 ν.val).re - δ_cut)
    (hright_lim : ∀ r : ℝ, 0 < r →
      Tendsto (fun ε : ℝ =>
        (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)) ^ L *
          (phasePolyDeriv d (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)))⁻¹ -
        (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)) ^ L *
          (phasePolyDeriv d (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)))⁻¹)
        (𝓝[>] (0 : ℝ)) (𝓝 (((r : ℂ) ^ (-(1 / 2 : ℝ) : ℂ)) * b (r : ℂ))))
    (hright_bd : ∀ r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε → ε < ε_cut →
      ‖(horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)) ^ L *
        (phasePolyDeriv d (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)))⁻¹‖ +
      ‖(horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)) ^ L *
        (phasePolyDeriv d (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)))⁻¹‖ ≤
        C_cut * r ^ (-(1 / 2 : ℝ)) * (1 + r) ^ (L + 2)) :
    let σ := saddleValue d 1 ν.val
    Tendsto (fun ε : ℝ =>
      (∫ x in Ioi σ.re, sheetIntegrand d L u ((x : ℂ) + ((σ.im - ε : ℝ) : ℂ) * Complex.I)) -
      (∫ x in Ioi σ.re, sheetIntegrand d L u ((x : ℂ) + ((σ.im + ε : ℝ) : ℂ) * Complex.I)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (Complex.exp (-(u : ℂ) * σ) * laplaceRay b (1 / 2 : ℝ) 0 (u : ℂ))) := by
  intro σ
  let c_ν := σ.im
  let σ_re := σ.re
  have hdom3 : IntegrableOn (fun r : ℝ => C_cut * Real.exp (-u * σ_re) * (r ^ (-(1 / 2 : ℝ)) * (1 + r) ^ (L + 2) * Real.exp (-u * r))) (Ioi 0) := by
    have h0 := (integrable_rpow_mul_poly_exp_neg_s2b (κ := 1 / 2) (c := u) one_half_pos hu (L + 2)).const_mul (C_cut * Real.exp (-u * σ_re))
    refine IntegrableOn.congr_fun h0 (fun r _ => ?_) measurableSet_Ioi
    have : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
    rw [this]; ring
  have hrew3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∫ x in Ioi σ_re, sheetIntegrand d L u ((x : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I)) -
      (∫ x in Ioi σ_re, sheetIntegrand d L u ((x : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I)) =
      ∫ r in Ioi (0 : ℝ),
        (sheetIntegrand d L u (((σ_re + r : ℝ) : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I) -
         sheetIntegrand d L u (((σ_re + r : ℝ) : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I)) := by
    filter_upwards [Ioo_mem_nhdsGT hε_cut] with ε hε
    obtain ⟨hnc_m, hnc_p, hy_p_ok, hpow_m, hpow_p⟩ := hε_h ε hε.1 hε.2
    obtain ⟨_, _, _, hint_m⟩ := sheetIntegrand_integrableOn (L := L) hd hu (hy_ok.imp id (fun h => by linarith [hε.1])) hnc_m
    obtain ⟨_, _, _, hint_p⟩ := sheetIntegrand_integrableOn (L := L) hd hu hy_p_ok hnc_p
    rw [integral_Ioi_add_left σ_re, integral_Ioi_add_left σ_re,
      integral_sub (integrableOn_Ioi_add_left (hint_m.mono_set (Ioi_subset_Ioi (by linarith : |c_ν - ε| ^ d ≤ σ_re))))
        (integrableOn_Ioi_add_left (hint_p.mono_set (Ioi_subset_Ioi (by linarith : |c_ν + ε| ^ d ≤ σ_re))))]
  refine Tendsto.congr' (hrew3.mono fun _ h => h.symm) ?_
  have hlim_eq : Complex.exp (-(u : ℂ) * σ) * laplaceRay b (1 / 2 : ℝ) 0 (u : ℂ) =
      ∫ r in Ioi (0 : ℝ), Complex.exp (-(u : ℂ) * (((σ_re + r : ℝ) : ℂ) + (c_ν : ℂ) * Complex.I)) *
        (((r : ℂ) ^ (-(1 / 2 : ℝ) : ℂ)) * b (r : ℂ)) := by
    unfold laplaceRay
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    have hre_σ : (((σ_re + r : ℝ) : ℂ) + (c_ν : ℂ) * Complex.I) = σ + (r : ℂ) := by
      apply Complex.ext <;> simp [σ, σ_re, c_ν]
    have hexp_eq : Complex.exp (-(u : ℂ) * (σ + (r : ℂ))) =
        Complex.exp (-(u : ℂ) * σ) * Complex.exp (-(u : ℂ) * (r : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hpow_eq : ((r : ℂ) ^ (((1 / 2 : ℝ) - 1 : ℝ) : ℂ)) = ((r : ℂ) ^ (-(1 / 2 : ℝ) : ℂ)) := by
      congr 1; push_cast; ring
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, mul_one]
    rw [hre_σ, hexp_eq, hpow_eq]; ring
  rw [hlim_eq]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun r => C_cut * Real.exp (-u * σ_re) * (r ^ (-(1 / 2 : ℝ)) * (1 + r) ^ (L + 2) * Real.exp (-u * r))) ?_ ?_ hdom3 ?_
  · filter_upwards [Ioo_mem_nhdsGT hε_cut] with ε hε
    obtain ⟨hnc_m, hnc_p, hy_p_ok, hpow_m, hpow_p⟩ := hε_h ε hε.1 hε.2
    obtain ⟨_, _, _, hint_m⟩ := sheetIntegrand_integrableOn (L := L) hd hu (hy_ok.imp id (fun h => by linarith [hε.1])) hnc_m
    obtain ⟨_, _, _, hint_p⟩ := sheetIntegrand_integrableOn (L := L) hd hu hy_p_ok hnc_p
    exact ((integrableOn_Ioi_add_left (hint_m.mono_set (Ioi_subset_Ioi (by linarith : |c_ν - ε| ^ d ≤ σ_re)))).sub
      (integrableOn_Ioi_add_left (hint_p.mono_set (Ioi_subset_Ioi (by linarith : |c_ν + ε| ^ d ≤ σ_re))))).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT hε_cut] with ε hε
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hexp_norm : ∀ y : ℝ, ‖Complex.exp (-(u : ℂ) * (((σ_re + r : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖ =
        Real.exp (-u * σ_re) * Real.exp (-u * r) := fun y => by
      rw [Complex.norm_exp, ← Real.exp_add, sheetIntegrand_exp_re]; congr 1; ring
    unfold sheetIntegrand
    have hnm1 : ‖(horizSheet d (((σ_re + r : ℝ) : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I)) ^ L *
          (phasePolyDeriv d (horizSheet d (((σ_re + r : ℝ) : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I)))⁻¹ *
          Complex.exp (-(u : ℂ) * (((σ_re + r : ℝ) : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I))‖ =
        ‖(horizSheet d (((σ_re + r : ℝ) : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I)) ^ L *
          (phasePolyDeriv d (horizSheet d (((σ_re + r : ℝ) : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I)))⁻¹‖ *
          (Real.exp (-u * σ_re) * Real.exp (-u * r)) := by
      rw [norm_mul, hexp_norm]
    have hnm2 : ‖(horizSheet d (((σ_re + r : ℝ) : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I)) ^ L *
          (phasePolyDeriv d (horizSheet d (((σ_re + r : ℝ) : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I)))⁻¹ *
          Complex.exp (-(u : ℂ) * (((σ_re + r : ℝ) : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I))‖ =
        ‖(horizSheet d (((σ_re + r : ℝ) : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I)) ^ L *
          (phasePolyDeriv d (horizSheet d (((σ_re + r : ℝ) : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I)))⁻¹‖ *
          (Real.exp (-u * σ_re) * Real.exp (-u * r)) := by
      rw [norm_mul, hexp_norm]
    calc ‖_ - _‖
        ≤ ‖(horizSheet d (((σ_re + r : ℝ) : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I)) ^ L *
            (phasePolyDeriv d (horizSheet d (((σ_re + r : ℝ) : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I)))⁻¹ *
            Complex.exp (-(u : ℂ) * (((σ_re + r : ℝ) : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I))‖ +
          ‖(horizSheet d (((σ_re + r : ℝ) : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I)) ^ L *
            (phasePolyDeriv d (horizSheet d (((σ_re + r : ℝ) : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I)))⁻¹ *
            Complex.exp (-(u : ℂ) * (((σ_re + r : ℝ) : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I))‖ := norm_sub_le _ _
      _ = (‖(horizSheet d (((σ_re + r : ℝ) : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I)) ^ L *
            (phasePolyDeriv d (horizSheet d (((σ_re + r : ℝ) : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I)))⁻¹‖ +
           ‖(horizSheet d (((σ_re + r : ℝ) : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I)) ^ L *
            (phasePolyDeriv d (horizSheet d (((σ_re + r : ℝ) : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I)))⁻¹‖) *
            (Real.exp (-u * σ_re) * Real.exp (-u * r)) := by rw [hnm1, hnm2, add_mul]
      _ ≤ (C_cut * r ^ (-(1 / 2 : ℝ)) * (1 + r) ^ (L + 2)) * (Real.exp (-u * σ_re) * Real.exp (-u * r)) :=
            mul_le_mul_of_nonneg_right (hright_bd r hr ε hε.1 hε.2) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      _ = C_cut * Real.exp (-u * σ_re) * (r ^ (-(1 / 2 : ℝ)) * (1 + r) ^ (L + 2) * Real.exp (-u * r)) := by ring
  · have ht_e1 : Tendsto (fun ε : ℝ => Complex.exp ((u * ε : ℝ) * Complex.I)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hc : Continuous (fun ε : ℝ => Complex.exp ((u * ε : ℝ) * Complex.I)) :=
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const).cexp
      have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
      simpa only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero] using ht
    have ht_e2 : Tendsto (fun ε : ℝ => Complex.exp (-((u * ε : ℝ) * Complex.I))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hc : Continuous (fun ε : ℝ => Complex.exp (-((u * ε : ℝ) * Complex.I))) :=
        (((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const).neg).cexp
      have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
      simpa only [mul_zero, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero] using ht
    have ht_ediff : Tendsto (fun ε : ℝ => ‖Complex.exp ((u * ε : ℝ) * Complex.I) - Complex.exp (-((u * ε : ℝ) * Complex.I))‖)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hd0 := ht_e1.sub ht_e2
      rw [sub_self] at hd0
      exact tendsto_zero_iff_norm_tendsto_zero.mp hd0
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    let Am : ℝ → ℂ := fun ε => (horizSheet d (((σ_re + r : ℝ) : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I)) ^ L *
      (phasePolyDeriv d (horizSheet d (((σ_re + r : ℝ) : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I)))⁻¹
    let Ap : ℝ → ℂ := fun ε => (horizSheet d (((σ_re + r : ℝ) : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I)) ^ L *
      (phasePolyDeriv d (horizSheet d (((σ_re + r : ℝ) : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I)))⁻¹
    have hfactor : ∀ ε : ℝ,
        sheetIntegrand d L u (((σ_re + r : ℝ) : ℂ) + ((c_ν - ε : ℝ) : ℂ) * Complex.I) -
        sheetIntegrand d L u (((σ_re + r : ℝ) : ℂ) + ((c_ν + ε : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-(u : ℂ) * (((σ_re + r : ℝ) : ℂ) + (c_ν : ℂ) * Complex.I)) *
          (Complex.exp ((u * ε : ℝ) * Complex.I) * (Am ε - Ap ε) +
           (Complex.exp ((u * ε : ℝ) * Complex.I) - Complex.exp (-((u * ε : ℝ) * Complex.I))) * Ap ε) := fun ε => by
      unfold sheetIntegrand
      rw [(cut_jump_exp_split u c_ν (σ_re + r) ε).1, (cut_jump_exp_split u c_ν (σ_re + r) ε).2]
      dsimp [Am, Ap]; ring
    simp_rw [hfactor]
    have hlim_Am : Tendsto (fun ε : ℝ => Am ε - Ap ε)
        (𝓝[>] (0 : ℝ)) (𝓝 (((r : ℂ) ^ (-(1 / 2 : ℝ) : ℂ)) * b (r : ℂ))) := hright_lim r hr
    have ht1 : Tendsto (fun ε : ℝ => Complex.exp ((u * ε : ℝ) * Complex.I) * (Am ε - Ap ε))
        (𝓝[>] (0 : ℝ)) (𝓝 (((r : ℂ) ^ (-(1 / 2 : ℝ) : ℂ)) * b (r : ℂ))) := by
      have h := ht_e1.mul hlim_Am; rw [one_mul] at h; exact h
    have ht2 : Tendsto (fun ε : ℝ => (Complex.exp ((u * ε : ℝ) * Complex.I) - Complex.exp (-((u * ε : ℝ) * Complex.I))) * Ap ε)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbd_lim := ht_ediff.mul_const (C_cut * r ^ (-(1 / 2 : ℝ)) * (1 + r) ^ (L + 2))
      rw [zero_mul] at hbd_lim
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hbd_lim
      filter_upwards [Ioo_mem_nhdsGT hε_cut] with ε hε
      rw [norm_mul]
      have hAp_bd : ‖Ap ε‖ ≤ C_cut * r ^ (-(1 / 2 : ℝ)) * (1 + r) ^ (L + 2) :=
        le_trans (le_add_of_nonneg_left (norm_nonneg (Am ε))) (hright_bd r hr ε hε.1 hε.2)
      exact mul_le_mul_of_nonneg_left hAp_bd (norm_nonneg _)
    have ht_sum := (ht1.add ht2).const_mul (Complex.exp (-(u : ℂ) * (((σ_re + r : ℝ) : ℂ) + (c_ν : ℂ) * Complex.I)))
    rw [add_zero] at ht_sum
    exact ht_sum

/-- **Exact Cut-Jump Limit (`cut_jump_limit`):** at every right-half-plane critical height `c_ν = Im σ_ν`,
the difference of the lower and upper horizontal ray integrals converges as `ε → 0⁺` to
`exp(-u * σ_ν) * laplaceRay (b L) (1/2) 0 u`! -/
theorem cut_jump_limit {d L : ℕ} (hd : 3 ≤ d) {ν : Fin (d - 1)}
    (hre : 0 < (saddleValue d 1 ν.val).re) (hy_ok : Even d ∨ (saddleValue d 1 ν.val).im ≤ 0)
    {u : ℝ} (hu : 0 < u)
    {b : ℂ → ℂ} {δ_cut ε_cut C_cut : ℝ}
    (hδ_cut : 0 < δ_cut) (hδ_lt : δ_cut < (saddleValue d 1 ν.val).re - |(saddleValue d 1 ν.val).im| ^ d)
    (hε_cut : 0 < ε_cut) (hC_cut : 0 < C_cut)
    (hε_h : ∀ ε : ℝ, 0 < ε → ε < ε_cut →
      IsNonCritHeight d ((saddleValue d 1 ν.val).im - ε) ∧
      IsNonCritHeight d ((saddleValue d 1 ν.val).im + ε) ∧
      (Even d ∨ (saddleValue d 1 ν.val).im + ε ≤ 0) ∧
      |(saddleValue d 1 ν.val).im - ε| ^ d < (saddleValue d 1 ν.val).re - δ_cut ∧
      |(saddleValue d 1 ν.val).im + ε| ^ d < (saddleValue d 1 ν.val).re - δ_cut)
    (hleft_lim : ∀ x : ℝ, (saddleValue d 1 ν.val).re - δ_cut ≤ x → x < (saddleValue d 1 ν.val).re →
      Tendsto (fun ε : ℝ =>
        (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)) ^ L *
          (phasePolyDeriv d (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)))⁻¹ -
        (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)) ^ L *
          (phasePolyDeriv d (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)))⁻¹)
        (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hleft_bd : ∀ x : ℝ, (saddleValue d 1 ν.val).re - δ_cut ≤ x → x < (saddleValue d 1 ν.val).re →
      ∀ ε : ℝ, 0 < ε → ε < ε_cut →
        ‖(horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)) ^ L *
          (phasePolyDeriv d (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)))⁻¹‖ +
        ‖(horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)) ^ L *
          (phasePolyDeriv d (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)))⁻¹‖ ≤
          C_cut * ((saddleValue d 1 ν.val).re - x) ^ (-(1 / 2 : ℝ)))
    (hright_lim : ∀ r : ℝ, 0 < r →
      Tendsto (fun ε : ℝ =>
        (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)) ^ L *
          (phasePolyDeriv d (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)))⁻¹ -
        (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)) ^ L *
          (phasePolyDeriv d (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)))⁻¹)
        (𝓝[>] (0 : ℝ)) (𝓝 (((r : ℂ) ^ (-(1 / 2 : ℝ) : ℂ)) * b (r : ℂ))))
    (hright_bd : ∀ r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε → ε < ε_cut →
      ‖(horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)) ^ L *
        (phasePolyDeriv d (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)))⁻¹‖ +
      ‖(horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)) ^ L *
        (phasePolyDeriv d (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)))⁻¹‖ ≤
        C_cut * r ^ (-(1 / 2 : ℝ)) * (1 + r) ^ (L + 2)) :
    Tendsto (fun ε : ℝ =>
      (∫ x in Ioi (|(saddleValue d 1 ν.val).im - ε| ^ d),
        sheetIntegrand d L u ((x : ℂ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)) -
      (∫ x in Ioi (|(saddleValue d 1 ν.val).im + ε| ^ d),
        sheetIntegrand d L u ((x : ℂ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (Complex.exp (-(u : ℂ) * saddleValue d 1 ν.val) * laplaceRay b (1 / 2 : ℝ) 0 (u : ℂ))) := by
  have _ : 0 < (saddleValue d 1 ν.val).re ∧ 0 < C_cut := ⟨hre, hC_cut⟩
  let σ := saddleValue d 1 ν.val
  let c_ν := σ.im
  let σ_re := σ.re
  let x_m : ℝ := σ_re - δ_cut
  let K_left : Set ℂ := {w : ℂ | |w.im| ^ d ≤ w.re ∧ w.re ≤ x_m ∧ |w.im - c_ν| ≤ ε_cut / 2}
  have hK_left_cl : IsClosed K_left :=
    (isClosed_le ((continuous_abs.comp Complex.continuous_im).pow d) Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
        (isClosed_le (continuous_abs.comp (Complex.continuous_im.sub continuous_const)) continuous_const))
  have hK_left_av : ∀ μ : Fin (d - 1), saddleValue d 1 μ.val ∉ K_left := fun μ hmem => by
    have hre_μ : 0 < (saddleValue d 1 μ.val).re := by
      have hne := saddleValue_re_ne_zero d (by omega) 1 (Or.inl rfl) μ.val
      exact lt_of_le_of_ne (le_trans (pow_nonneg (abs_nonneg _) d) hmem.1) (Ne.symm hne)
    by_cases hμν : μ = ν
    · rw [hμν] at hmem
      have hle_xm : (saddleValue d 1 ν.val).re ≤ x_m := hmem.2.1
      dsimp [x_m, σ_re, σ] at hle_xm; linarith
    · have him_ne : (saddleValue d 1 μ.val).im ≠ c_ν := fun h => hμν (saddleValue_im_inj hd h)
      have hlt_ε : |(saddleValue d 1 μ.val).im - c_ν| < ε_cut := lt_of_le_of_lt hmem.2.2 (half_lt_self hε_cut)
      rcases lt_or_gt_of_ne him_ne with h1 | h2
      · exact (hε_h _ (sub_pos.mpr h1) (by rwa [abs_of_neg (sub_neg.mpr h1), neg_sub] at hlt_ε)).1 μ hre_μ (by ring)
      · exact (hε_h _ (sub_pos.mpr h2) (by rwa [abs_of_pos (sub_pos.mpr h2)] at hlt_ε)).2.1 μ hre_μ (by ring)
  obtain ⟨c_L, hc_L, hc_L_bd⟩ := phasePolyDeriv_uniform_lower_of_isClosed hd hK_left_cl hK_left_av
  have hpiece1 := cut_jump_piece1 (L := L) hd hy_ok hu hδ_cut hδ_lt hε_cut hc_L hε_h hc_L_bd
  have hpiece2 := cut_jump_piece2 (L := L) hd hy_ok hu hδ_lt hε_cut hε_h hleft_lim hleft_bd
  have hpiece3 := cut_jump_piece3 (L := L) hd hy_ok hu hδ_cut hε_cut hε_h hright_lim hright_bd
  have hsum_all := (hpiece1.add hpiece2).add hpiece3
  rw [zero_add, zero_add] at hsum_all
  refine hsum_all.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hε_cut] with ε hε
  obtain ⟨hnc_m, hnc_p, hy_p_ok, hpow_m, hpow_p⟩ := hε_h ε hε.1 hε.2
  obtain ⟨_, _, _, hint_m⟩ := sheetIntegrand_integrableOn (L := L) hd hu (hy_ok.imp id (fun h => by linarith [hε.1])) hnc_m
  obtain ⟨_, _, _, hint_p⟩ := sheetIntegrand_integrableOn (L := L) hd hu hy_p_ok hnc_p
  have hsplit_ray : ∀ (y : ℝ) (hpow_y : |y| ^ d < x_m)
      (hint_y : IntegrableOn (fun x : ℝ => sheetIntegrand d L u ((x : ℂ) + (y : ℂ) * Complex.I)) (Ioi (|y| ^ d))),
      ∫ x in Ioi (|y| ^ d), sheetIntegrand d L u ((x : ℂ) + (y : ℂ) * Complex.I) =
        (∫ x in Ioc (|y| ^ d) x_m, sheetIntegrand d L u ((x : ℂ) + (y : ℂ) * Complex.I)) +
        (∫ x in Ioc x_m σ_re, sheetIntegrand d L u ((x : ℂ) + (y : ℂ) * Complex.I)) +
        (∫ x in Ioi σ_re, sheetIntegrand d L u ((x : ℂ) + (y : ℂ) * Complex.I)) := fun y hpow_y hint_y => by
    have hxm_lt : x_m < σ_re := by dsimp [x_m]; linarith
    have hu1 : Ioi (|y| ^ d) = Ioc (|y| ^ d) x_m ∪ Ioi x_m := (Ioc_union_Ioi_eq_Ioi hpow_y.le).symm
    have hu2 : Ioi x_m = Ioc x_m σ_re ∪ Ioi σ_re := (Ioc_union_Ioi_eq_Ioi hxm_lt.le).symm
    rw [hu1, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_y.mono_set Ioc_subset_Ioi_self) (hint_y.mono_set (Ioi_subset_Ioi hpow_y.le)),
      hu2, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_y.mono_set (fun x hx => lt_trans hpow_y hx.1))
      (hint_y.mono_set (Ioi_subset_Ioi (le_of_lt (lt_trans hpow_y hxm_lt))))]
    ring
  rw [hsplit_ray (c_ν - ε) hpow_m hint_m, hsplit_ray (c_ν + ε) hpow_p hint_p]
  ring

/-!
## Section 3: Bundled Kernel Specs, Strip Telescoping, & Exact Saddle Decompositions (Even & Odd `d`)
-/

/-- Bundled saddle kernel package for one right-half-plane saddle `ν : Fin (d - 1)`. -/
structure SaddleKernelSpec (d : ℕ) (ν : Fin (d - 1)) where
  ρ : ℝ
  α : ℝ
  lead : ℂ
  b : ℕ → ℂ → ℂ
  hρ : 0 < ρ
  hα : 0 < α
  hα4 : α ≤ Real.pi / 4
  hlead0 : ν.val = 0 → lead ≠ 0
  hb0 : ∀ L : ℕ, b L 0 = (saddlePoint d 1 ν.val) ^ L * lead
  hb_diff : ∀ L : ℕ, DifferentiableOn ℂ (b L) (Metric.ball 0 ρ ∪ openCone α)
  hb_poly : ∀ L : ℕ, ∃ M_b : ℝ, 0 < M_b ∧
    ∀ t ∈ Metric.ball (0 : ℂ) ρ ∪ openCone α, ‖b L t‖ ≤ M_b * (1 + ‖t‖) ^ (L + 2)
  hcut : ∀ L : ℕ, ∃ (δ_cut ε_cut C_cut : ℝ),
    0 < δ_cut ∧ δ_cut < (saddleValue d 1 ν.val).re - |(saddleValue d 1 ν.val).im| ^ d ∧
    0 < ε_cut ∧ 0 < C_cut ∧
    (∀ ε : ℝ, 0 < ε → ε < ε_cut →
      IsNonCritHeight d ((saddleValue d 1 ν.val).im - ε) ∧
      IsNonCritHeight d ((saddleValue d 1 ν.val).im + ε) ∧
      (Even d ∨ (saddleValue d 1 ν.val).im + ε ≤ 0) ∧
      |(saddleValue d 1 ν.val).im - ε| ^ d < (saddleValue d 1 ν.val).re - δ_cut ∧
      |(saddleValue d 1 ν.val).im + ε| ^ d < (saddleValue d 1 ν.val).re - δ_cut) ∧
    (∀ x : ℝ, (saddleValue d 1 ν.val).re - δ_cut ≤ x → x < (saddleValue d 1 ν.val).re →
      Tendsto (fun ε : ℝ =>
        (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)) ^ L *
          (phasePolyDeriv d (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)))⁻¹ -
        (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)) ^ L *
          (phasePolyDeriv d (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)))⁻¹)
        (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
    (∀ x : ℝ, (saddleValue d 1 ν.val).re - δ_cut ≤ x → x < (saddleValue d 1 ν.val).re →
      ∀ ε : ℝ, 0 < ε → ε < ε_cut →
        ‖(horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)) ^ L *
          (phasePolyDeriv d (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)))⁻¹‖ +
        ‖(horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)) ^ L *
          (phasePolyDeriv d (horizSheet d ((x : ℂ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)))⁻¹‖ ≤
          C_cut * ((saddleValue d 1 ν.val).re - x) ^ (-(1 / 2 : ℝ))) ∧
    (∀ r : ℝ, 0 < r →
      Tendsto (fun ε : ℝ =>
        (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)) ^ L *
          (phasePolyDeriv d (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)))⁻¹ -
        (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)) ^ L *
          (phasePolyDeriv d (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)))⁻¹)
        (𝓝[>] (0 : ℝ)) (𝓝 (((r : ℂ) ^ (-(1 / 2 : ℝ) : ℂ)) * b L (r : ℂ)))) ∧
    (∀ r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε → ε < ε_cut →
      ‖(horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)) ^ L *
        (phasePolyDeriv d (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im - ε : ℝ) : ℂ) * Complex.I)))⁻¹‖ +
      ‖(horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)) ^ L *
        (phasePolyDeriv d (horizSheet d (((saddleValue d 1 ν.val).re + r : ℝ) + (((saddleValue d 1 ν.val).im + ε : ℝ) : ℂ) * Complex.I)))⁻¹‖ ≤
        C_cut * r ^ (-(1 / 2 : ℝ)) * (1 + r) ^ (L + 2))

/-- Canonical choice of `SaddleKernelSpec` from `exists_saddle_kernel`. -/
def chosenSaddleKernel {d : ℕ} (hd : 3 ≤ d) (ν : Fin (d - 1))
    (hre : 0 < (saddleValue d 1 ν.val).re) (hy_ok : Even d ∨ (saddleValue d 1 ν.val).im ≤ 0) :
    SaddleKernelSpec d ν := by
  have h := exists_saddle_kernel hd hre hy_ok
  exact
    { ρ := h.choose
      α := h.choose_spec.choose
      lead := h.choose_spec.choose_spec.choose
      b := h.choose_spec.choose_spec.choose_spec.choose
      hρ := h.choose_spec.choose_spec.choose_spec.choose_spec.1
      hα := h.choose_spec.choose_spec.choose_spec.choose_spec.2.1
      hα4 := h.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
      hlead0 := h.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1
      hb0 := h.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.1
      hb_diff := h.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1
      hb_poly := h.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1
      hcut := h.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2 }

/-- Bundled odd-`d` paired endpoint Borel kernel package from `exists_endpoint_kernel`. -/
structure EndpointKernelSpec (d : ℕ) where
  ρ : ℝ
  α : ℝ
  e : ℕ → ℂ → ℂ
  hρ : 0 < ρ
  hα : 0 < α
  hα4 : α ≤ Real.pi / 4
  he_diff : ∀ L : ℕ, DifferentiableOn ℂ (e L) (Metric.ball 0 ρ ∪ openCone α)
  he_poly : ∀ L : ℕ, ∃ M_ep C_ep : ℝ, 0 < M_ep ∧ 0 < C_ep ∧
    (∀ t ∈ Metric.ball (0 : ℂ) ρ ∪ openCone α, ‖e L t‖ ≤ M_ep * (1 + ‖t‖) ^ (L + 2)) ∧
    (L = 0 → ∀ t ∈ Metric.ball (0 : ℂ) ρ, ‖e 0 t‖ ≤ C_ep * ‖t‖ ^ (d - 1)) ∧
    (1 ≤ L → ∀ t ∈ Metric.ball (0 : ℂ) ρ, ‖e L t‖ ≤ C_ep * ‖t‖ ^ L)
  he_ray : ∀ (L : ℕ) (r : ℝ), 0 < r →
    e L (r : ℂ) =
      (horizSheet d (r : ℂ)) ^ L * (phasePolyDeriv d (horizSheet d (r : ℂ)))⁻¹ +
      starRingEnd ℂ ((horizSheet d (r : ℂ)) ^ L * (phasePolyDeriv d (horizSheet d (r : ℂ)))⁻¹)

/-- Canonical choice of `EndpointKernelSpec` for odd `d ≥ 3`. -/
def chosenEndpointKernel {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) : EndpointKernelSpec d := by
  have h := exists_endpoint_kernel hd hodd
  exact
    { ρ := h.choose
      α := h.choose_spec.choose
      e := h.choose_spec.choose_spec.choose
      hρ := h.choose_spec.choose_spec.choose_spec.1
      hα := h.choose_spec.choose_spec.choose_spec.2.1
      hα4 := h.choose_spec.choose_spec.choose_spec.2.2.1
      he_diff := h.choose_spec.choose_spec.choose_spec.2.2.2.1
      he_poly := h.choose_spec.choose_spec.choose_spec.2.2.2.2.1
      he_ray := h.choose_spec.choose_spec.choose_spec.2.2.2.2.2 }

private lemma sum_attach_eq_of_eq {α β : Type*} [AddCommMonoid β] {S T : Finset α}
    (hST : S = T) (f : ∀ a, a ∈ S → β) (g : ∀ a, a ∈ T → β)
    (hfg : ∀ a (haS : a ∈ S) (haT : a ∈ T), f a haS = g a haT) :
    (∑ x ∈ S.attach, f x.val x.property) = ∑ x ∈ T.attach, g x.val x.property := by
  subst hST
  exact Finset.sum_congr rfl fun x _ => hfg x.val x.property x.property

private lemma continuous_bdyIntegrand (d L : ℕ) (u : ℝ) :
    Continuous (fun y : ℝ => ((-y : ℝ) : ℂ) ^ L * Complex.exp (-(u : ℂ) * (((|y| ^ d : ℝ) : ℂ) + (y : ℂ) * Complex.I))) :=
  (((Complex.continuous_ofReal.comp continuous_neg).pow L).mul
    ((continuous_const.mul ((Complex.continuous_ofReal.comp (continuous_abs.pow d)).add
      (Complex.continuous_ofReal.mul continuous_const))).cexp))

/-- **Telescoped Strip Identity (`strip_telescope`):** for ANY interval `[A, B]` (`A ≤ B`, `Even d ∨ B < 0`)
with non-critical endpoints `A, B` and ANY real `u > 0`, the boundary integral over `[A, B]` equals
`R(B) - R(A)` plus the sum of cut-jump Laplace integrals over all right-half-plane saddles with `Im σ_ν ∈ (A, B)`. -/
theorem strip_telescope {d L : ℕ} (hd : 3 ≤ d) {u : ℝ} (hu : 0 < u)
    (K : ∀ ν : Fin (d - 1), 0 < (saddleValue d 1 ν.val).re → (Even d ∨ (saddleValue d 1 ν.val).im ≤ 0) →
      SaddleKernelSpec d ν) :
    ∀ (n : ℕ) (A B : ℝ), A ≤ B → ∀ (hy_ok : Even d ∨ B < 0),
      IsNonCritHeight d A → IsNonCritHeight d B →
      ((posReSaddles d).filter fun ν => (saddleValue d 1 ν.val).im ∈ Ioo A B).card = n →
      (∫ y in A..B, ((-y : ℝ) : ℂ) ^ L * Complex.exp (-(u : ℂ) * (((|y| ^ d : ℝ) : ℂ) + (y : ℂ) * Complex.I))) =
        (∫ x in Ioi (|B| ^ d), sheetIntegrand d L u ((x : ℂ) + (B : ℂ) * Complex.I)) -
        (∫ x in Ioi (|A| ^ d), sheetIntegrand d L u ((x : ℂ) + (A : ℂ) * Complex.I)) +
        ∑ ν ∈ ((posReSaddles d).filter fun ν => (saddleValue d 1 ν.val).im ∈ Ioo A B).attach,
          Complex.exp (-(u : ℂ) * saddleValue d 1 ν.val.val) *
            laplaceRay ((K ν.val (Finset.mem_filter.mp (Finset.mem_filter.mp ν.property).1).2
              (hy_ok.imp id fun hlt => le_of_lt (lt_trans (Finset.mem_filter.mp ν.property).2.2 hlt))).b L)
              (1 / 2 : ℝ) 0 (u : ℂ) := by
  intro n
  induction n with
  | zero =>
    intro A B hAB hy_ok hncA hncB hcard
    have hempty : ((posReSaddles d).filter fun ν => (saddleValue d 1 ν.val).im ∈ Ioo A B) = ∅ :=
      Finset.card_eq_zero.mp hcard
    have hnc_all : ∀ y ∈ Icc A B, IsNonCritHeight d y := fun y hy μ hre_μ him_μ => by
      rcases him_μ with rfl
      by_cases hA : (saddleValue d 1 μ.val).im = A
      · exact hncA μ hre_μ hA.symm
      · by_cases hB : (saddleValue d 1 μ.val).im = B
        · exact hncB μ hre_μ hB.symm
        · have hmem : μ ∈ (posReSaddles d).filter fun ν => (saddleValue d 1 ν.val).im ∈ Ioo A B :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hre_μ⟩,
              ⟨lt_of_le_of_ne hy.1 (Ne.symm hA), lt_of_le_of_ne hy.2 hB⟩⟩
          rw [hempty] at hmem; exact (Finset.notMem_empty _ hmem).elim
    rw [strip_leibniz_identity hd hu hAB hy_ok hnc_all]
    have hsum0 : (∑ ν ∈ ((posReSaddles d).filter fun ν => (saddleValue d 1 ν.val).im ∈ Ioo A B).attach,
        Complex.exp (-(u : ℂ) * saddleValue d 1 ν.val.val) *
          laplaceRay ((K ν.val (Finset.mem_filter.mp (Finset.mem_filter.mp ν.property).1).2
            (hy_ok.imp id fun hlt => le_of_lt (lt_trans (Finset.mem_filter.mp ν.property).2.2 hlt))).b L)
            (1 / 2 : ℝ) 0 (u : ℂ)) = 0 := by
      refine Finset.sum_eq_zero fun ν _ => ?_
      exact (Finset.notMem_empty ν.val (hempty ▸ ν.property)).elim
    rw [hsum0, add_zero]
  | succ n ih =>
    intro A B hAB hy_ok hncA hncB hcard
    let S : Finset (Fin (d - 1)) := (posReSaddles d).filter fun ν => (saddleValue d 1 ν.val).im ∈ Ioo A B
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by dsimp [S]; rw [hcard]; exact Nat.succ_pos n)
    obtain ⟨ν₀, hν₀_mem, hν₀_min⟩ := Finset.exists_min_image S (fun ν => (saddleValue d 1 ν.val).im) hS_ne
    have hre₀ : 0 < (saddleValue d 1 ν₀.val).re := (Finset.mem_filter.mp (Finset.mem_filter.mp hν₀_mem).1).2
    have him₀ : (saddleValue d 1 ν₀.val).im ∈ Ioo A B := (Finset.mem_filter.mp hν₀_mem).2
    have hy₀_ok : Even d ∨ (saddleValue d 1 ν₀.val).im ≤ 0 := hy_ok.imp id fun hlt => le_of_lt (lt_trans him₀.2 hlt)
    let c₀ : ℝ := (saddleValue d 1 ν₀.val).im
    let K₀ := K ν₀ hre₀ hy₀_ok
    obtain ⟨δ_cut, ε_cut, C_cut, hδ_cut, hδ_lt, hε_cut, hC_cut, hε_h, hleft_lim, hleft_bd, hright_lim, hright_bd⟩ := K₀.hcut L
    -- Pick `ε_max > 0` strictly smaller than `ε_cut`, `c₀ - A`, `B - c₀`, and `(Im σ_ν - c₀)` for all `ν ∈ S.erase ν₀`!
    let S' : Finset (Fin (d - 1)) := S.erase ν₀
    let d_next : ℝ := if h : S'.Nonempty then S'.inf' h (fun ν => (saddleValue d 1 ν.val).im - c₀) else 1
    have hd_next : 0 < d_next := by
      dsimp [d_next]; split_ifs with h
      · rw [Finset.lt_inf'_iff]; intro ν hν
        have hle := hν₀_min ν (Finset.mem_of_mem_erase hν)
        have hne : (saddleValue d 1 ν.val).im ≠ c₀ := fun hEq => Finset.ne_of_mem_erase hν (saddleValue_im_inj hd hEq)
        exact sub_pos.mpr (lt_of_le_of_ne hle (Ne.symm hne))
      · exact zero_lt_one
    let ε_max : ℝ := min (min ε_cut d_next) (min (c₀ - A) (B - c₀)) / 2
    have hε_max : 0 < ε_max := by
      dsimp [ε_max]
      exact half_pos (lt_min (lt_min hε_cut hd_next) (lt_min (sub_pos.mpr him₀.1) (sub_pos.mpr him₀.2)))
    let f_bdy : ℝ → ℂ := fun y => ((-y : ℝ) : ℂ) ^ L * Complex.exp (-(u : ℂ) * (((|y| ^ d : ℝ) : ℂ) + (y : ℂ) * Complex.I))
    have hf_cont : Continuous f_bdy := continuous_bdyIntegrand d L u
    -- For EVERY `ε ∈ (0, ε_max)`, decompose `[A, B] = [A, c₀ - ε] ∪ [c₀ - ε, c₀ + ε] ∪ [c₀ + ε, B]`!
    let J_rem : ℂ := ∑ ν ∈ S'.attach,
      Complex.exp (-(u : ℂ) * saddleValue d 1 ν.val.val) *
        laplaceRay ((K ν.val (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase ν.property)).1).2
          (hy_ok.imp id fun hlt => le_of_lt (lt_trans (Finset.mem_filter.mp (Finset.mem_of_mem_erase ν.property)).2.2 hlt))).b L)
          (1 / 2 : ℝ) 0 (u : ℂ)
    have hstep_ε : ∀ ε : ℝ, 0 < ε → ε < ε_max →
        (∫ y in A..B, f_bdy y) - (∫ y in (c₀ - ε)..(c₀ + ε), f_bdy y) =
          (∫ x in Ioi (|B| ^ d), sheetIntegrand d L u ((x : ℂ) + (B : ℂ) * Complex.I)) -
          (∫ x in Ioi (|A| ^ d), sheetIntegrand d L u ((x : ℂ) + (A : ℂ) * Complex.I)) +
          ((∫ x in Ioi (|c₀ - ε| ^ d), sheetIntegrand d L u ((x : ℂ) + ((c₀ - ε : ℝ) : ℂ) * Complex.I)) -
           (∫ x in Ioi (|c₀ + ε| ^ d), sheetIntegrand d L u ((x : ℂ) + ((c₀ + ε : ℝ) : ℂ) * Complex.I))) +
          J_rem := fun ε hε0 hεlt => by
      have hε_half : 2 * ε < min (min ε_cut d_next) (min (c₀ - A) (B - c₀)) := by
        dsimp [ε_max] at hεlt; linarith
      have hε_cut' : ε < ε_cut := by
        have h1 : min (min ε_cut d_next) (min (c₀ - A) (B - c₀)) ≤ ε_cut :=
          (min_le_left _ _).trans (min_le_left _ _)
        linarith
      have hε_next : ε < d_next := by
        have h1 : min (min ε_cut d_next) (min (c₀ - A) (B - c₀)) ≤ d_next :=
          (min_le_left _ _).trans (min_le_right _ _)
        linarith
      have hε_A : A < c₀ - ε := by
        have : ε < (c₀ - A) / 2 := lt_of_lt_of_le hεlt (div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) zero_le_two)
        linarith [him₀.1]
      have hε_B : c₀ + ε < B := by
        have : ε < (B - c₀) / 2 := lt_of_lt_of_le hεlt (div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) zero_le_two)
        linarith [him₀.2]
      obtain ⟨hnc_m, hnc_p, _, _, _⟩ := hε_h ε hε0 hε_cut'
      -- Left piece `[A, c₀ - ε]` has NO critical heights!
      have hnc_left : ∀ y ∈ Icc A (c₀ - ε), IsNonCritHeight d y := fun y hy μ hre_μ him_μ => by
        rcases him_μ with rfl
        by_cases hA : (saddleValue d 1 μ.val).im = A
        · exact hncA μ hre_μ hA.symm
        · have hmemS : μ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hre_μ⟩,
            ⟨lt_of_le_of_ne hy.1 (Ne.symm hA), by linarith [hy.2]⟩⟩
          have hmin := hν₀_min μ hmemS
          linarith [hy.2]
      have hleft_eq := strip_leibniz_identity (L := L) hd hu hε_A.le
        (hy_ok.imp id fun hlt => by linarith) hnc_left
      -- Right piece `[c₀ + ε, B]` has critical set EXACTLY `S'` (of cardinality `n`)!
      have hS_eq : ((posReSaddles d).filter fun ν => (saddleValue d 1 ν.val).im ∈ Ioo (c₀ + ε) B) = S' := by
        ext ν
        simp only [S', S, Finset.mem_erase, Finset.mem_filter, mem_Ioo]
        constructor
        · rintro ⟨hre_ν, h1, h2⟩
          exact ⟨fun hEq => by rw [hEq] at h1; dsimp [c₀] at h1; linarith, hre_ν, lt_trans (by linarith) h1, h2⟩
        · rintro ⟨hne, hre_ν, h1, h2⟩
          have hνS' : ν ∈ S' := Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨hre_ν, h1, h2⟩⟩
          have hgap : d_next ≤ (saddleValue d 1 ν.val).im - c₀ := by
            dsimp [d_next]
            split_ifs with hne'
            · exact Finset.inf'_le _ hνS'
            · exact (hne' ⟨ν, hνS'⟩).elim
          exact ⟨hre_ν, by linarith, h2⟩
      have hcard' : ((posReSaddles d).filter fun ν => (saddleValue d 1 ν.val).im ∈ Ioo (c₀ + ε) B).card = n := by
        have hScard : S.card = n + 1 := hcard
        rw [hS_eq, Finset.card_erase_of_mem hν₀_mem, hScard]; omega
      have hright_eq := ih (c₀ + ε) B hε_B.le hy_ok hnc_p hncB hcard'
      have hsum_cast : (∑ ν ∈ ((posReSaddles d).filter fun ν => (saddleValue d 1 ν.val).im ∈ Ioo (c₀ + ε) B).attach,
          Complex.exp (-(u : ℂ) * saddleValue d 1 ν.val.val) *
            laplaceRay ((K ν.val (Finset.mem_filter.mp (Finset.mem_filter.mp ν.property).1).2
              (hy_ok.imp id fun hlt => le_of_lt (lt_trans (Finset.mem_filter.mp ν.property).2.2 hlt))).b L)
              (1 / 2 : ℝ) 0 (u : ℂ)) = J_rem :=
        sum_attach_eq_of_eq hS_eq
          (fun a ha => Complex.exp (-(u : ℂ) * saddleValue d 1 a.val) *
            laplaceRay ((K a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
              (hy_ok.imp id fun hlt => le_of_lt (lt_trans (Finset.mem_filter.mp ha).2.2 hlt))).b L) (1 / 2 : ℝ) 0 (u : ℂ))
          (fun a ha => Complex.exp (-(u : ℂ) * saddleValue d 1 a.val) *
            laplaceRay ((K a (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha)).1).2
              (hy_ok.imp id fun hlt => le_of_lt (lt_trans (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha)).2.2 hlt))).b L) (1 / 2 : ℝ) 0 (u : ℂ))
          (fun _ _ _ => rfl)
      rw [hsum_cast] at hright_eq
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hf_cont.intervalIntegrable A (c₀ - ε)) (hf_cont.intervalIntegrable (c₀ - ε) B)
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hf_cont.intervalIntegrable (c₀ - ε) (c₀ + ε)) (hf_cont.intervalIntegrable (c₀ + ε) B)
      have hcomb : (∫ y in A..B, f_bdy y) - (∫ y in (c₀ - ε)..(c₀ + ε), f_bdy y) =
          (∫ y in A..(c₀ - ε), f_bdy y) + (∫ y in (c₀ + ε)..B, f_bdy y) := by linear_combination -hsplit1 - hsplit2
      rw [hcomb]; dsimp only [f_bdy]; rw [hleft_eq, hright_eq]; ring
    -- Send `ε → 0⁺`!
    have hlhs_tend : Tendsto (fun ε : ℝ => (∫ y in A..B, f_bdy y) - ∫ y in (c₀ - ε)..(c₀ + ε), f_bdy y)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ y in A..B, f_bdy y)) := by
      have hmid0 : Tendsto (fun ε : ℝ => ∫ y in (c₀ - ε)..(c₀ + ε), f_bdy y) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        obtain ⟨M_f, hM_f⟩ := (isCompact_Icc (a := A) (b := B)).exists_bound_of_continuousOn hf_cont.continuousOn
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
          (by simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).const_mul (2 * max M_f 1)))
        filter_upwards [Ioo_mem_nhdsGT hε_max] with ε hε
        have hε_A : A ≤ c₀ - ε := by
          have : ε < (c₀ - A) / 2 := lt_of_lt_of_le hε.2 (div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) zero_le_two)
          linarith [him₀.1]
        have hε_B : c₀ + ε ≤ B := by
          have : ε < (B - c₀) / 2 := lt_of_lt_of_le hε.2 (div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) zero_le_two)
          linarith [him₀.2]
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := c₀ - ε) (b := c₀ + ε)
          (C := max M_f 1) fun y hy => by
            rw [uIoc_of_le (by linarith [hε.1])] at hy
            exact (hM_f y ⟨by linarith [hy.1], by linarith [hy.2]⟩).trans (le_max_left _ _)
        calc ‖∫ y in (c₀ - ε)..(c₀ + ε), f_bdy y‖ ≤ max M_f 1 * |(c₀ + ε) - (c₀ - ε)| := hbd
          _ = 2 * max M_f 1 * ε := by rw [show (c₀ + ε) - (c₀ - ε) = 2 * ε by ring, abs_of_pos (by linarith [hε.1])]; ring
      simpa using (tendsto_const_nhds (x := ∫ y in A..B, f_bdy y)).sub hmid0
    have hjump := cut_jump_limit hd hre₀ hy₀_ok hu hδ_cut hδ_lt hε_cut hC_cut hε_h hleft_lim hleft_bd hright_lim hright_bd
    have hrhs_tend := ((tendsto_const_nhds (x :=
        (∫ x in Ioi (|B| ^ d), sheetIntegrand d L u ((x : ℂ) + (B : ℂ) * Complex.I)) -
        (∫ x in Ioi (|A| ^ d), sheetIntegrand d L u ((x : ℂ) + (A : ℂ) * Complex.I)))).add hjump).add
      (tendsto_const_nhds (x := J_rem))
    have hlim_eq := tendsto_nhds_unique hlhs_tend
      (hrhs_tend.congr' (Filter.mem_of_superset (Ioo_mem_nhdsGT hε_max) fun ε hε => (hstep_ε ε hε.1 hε.2).symm))
    rw [hlim_eq]
    -- Merge `ν₀`'s term + `J_rem` into the sum over `S.attach`!
    have hsum_merge : Complex.exp (-(u : ℂ) * saddleValue d 1 ν₀.val) * laplaceRay (K₀.b L) (1 / 2 : ℝ) 0 (u : ℂ) + J_rem =
        ∑ ν ∈ S.attach,
          Complex.exp (-(u : ℂ) * saddleValue d 1 ν.val.val) *
            laplaceRay ((K ν.val (Finset.mem_filter.mp (Finset.mem_filter.mp ν.property).1).2
              (hy_ok.imp id fun hlt => le_of_lt (lt_trans (Finset.mem_filter.mp ν.property).2.2 hlt))).b L)
              (1 / 2 : ℝ) 0 (u : ℂ) := by
      let g_term : {x // x ∈ S} → ℂ := fun ν =>
        Complex.exp (-(u : ℂ) * saddleValue d 1 ν.val.val) *
          laplaceRay ((K ν.val (Finset.mem_filter.mp (Finset.mem_filter.mp ν.property).1).2
            (hy_ok.imp id fun hlt => le_of_lt (lt_trans (Finset.mem_filter.mp ν.property).2.2 hlt))).b L)
            (1 / 2 : ℝ) 0 (u : ℂ)
      change g_term ⟨ν₀, hν₀_mem⟩ + J_rem = ∑ ν ∈ S.attach, g_term ν
      rw [← Finset.add_sum_erase S.attach g_term (Finset.mem_attach S ⟨ν₀, hν₀_mem⟩)]
      congr 1
      refine Finset.sum_bij (fun ν _ => ⟨ν.val, Finset.mem_of_mem_erase ν.property⟩)
        (fun ν _ => Finset.mem_erase.mpr ⟨fun h => Finset.ne_of_mem_erase ν.property (congrArg Subtype.val h), Finset.mem_attach _ _⟩)
        (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
        (fun ν hν => ⟨⟨ν.val, Finset.mem_erase.mpr ⟨fun h => (Finset.ne_of_mem_erase hν) (Subtype.ext h), ν.property⟩⟩, Finset.mem_attach _ _, rfl⟩)
        (fun _ _ => rfl)
    rw [add_assoc, hsum_merge]

private lemma integrable_pow_mul_exp_neg_pow {d : ℕ} (hd : 1 ≤ d) (L : ℕ) {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun x : ℝ => x ^ L * Real.exp (-u * x ^ d)) (Ioi 0) := by
  have h1 : IntegrableOn (fun x : ℝ => x ^ L * Real.exp (-u * x ^ d)) (Ioc 0 1) := by
    refine (integrableOn_const (C := (1 : ℝ)) (by simp)).mono'
      (((continuous_pow L).mul ((continuous_const.mul (continuous_pow d)).rexp)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx.1.le L) (Real.exp_pos _).le)]
    calc x ^ L * Real.exp (-u * x ^ d) ≤ 1 * 1 :=
          mul_le_mul (pow_le_one₀ hx.1.le hx.2) (Real.exp_le_one_iff.mpr (by nlinarith [pow_nonneg hx.1.le d]))
            (Real.exp_pos _).le zero_le_one
      _ = 1 := mul_one 1
  have h2 : IntegrableOn (fun x : ℝ => x ^ L * Real.exp (-u * x ^ d)) (Ioi 1) := by
    have hdom := (integrable_rpow_mul_poly_exp_neg_s2b (κ := 1) (c := u) zero_lt_one hu L).mono_set (Ioi_subset_Ioi zero_le_one)
    refine hdom.mono'
      (((continuous_pow L).mul ((continuous_const.mul (continuous_pow d)).rexp)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : (1 : ℝ) < x := hx
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by linarith) L) (Real.exp_pos _).le),
      sub_self, Real.rpow_zero, mul_one, mul_comm (Real.exp (-u * x))]
    have hxd : x ≤ x ^ d := by
      calc x = x ^ 1 := (pow_one x).symm
        _ ≤ x ^ d := pow_le_pow_right₀ hx1.le hd
    exact mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) L)
      (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (pow_nonneg (by linarith) L)
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact h1.union h2

private lemma fullLineIntegral_eq_bdy_and_integrable {d L : ℕ} (hd : 3 ≤ d) (heven : Even d) {u : ℝ} (hu : 0 < u) :
    fullLineIntegral d L u =
        (∫ y : ℝ, ((-y : ℝ) : ℂ) ^ L * Complex.exp (-(u : ℂ) * (((|y| ^ d : ℝ) : ℂ) + (y : ℂ) * Complex.I))) ∧
    Integrable (fun y : ℝ => ((-y : ℝ) : ℂ) ^ L * Complex.exp (-(u : ℂ) * (((|y| ^ d : ℝ) : ℂ) + (y : ℂ) * Complex.I))) := by
  refine ⟨?_, ?_⟩
  · unfold fullLineIntegral
    rw [← integral_neg_eq_self _ volume]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have habs_d : ((-y : ℝ) : ℂ) ^ d = ((|y| ^ d : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow]; congr 1
      rcases heven with ⟨k, rfl⟩; rw [← two_mul, pow_mul, pow_mul, neg_sq, sq_abs]
    dsimp only; rw [habs_d, show -(u : ℂ) * (((|y| ^ d : ℝ) : ℂ) - Complex.I * ((-y : ℝ) : ℂ)) =
      -(u : ℂ) * (((|y| ^ d : ℝ) : ℂ) + (y : ℂ) * Complex.I) by push_cast; ring]
  · have h1 := integrable_pow_mul_exp_neg_pow (by omega : 1 ≤ d) L hu
    have hdom : Integrable (fun y : ℝ => |y| ^ L * Real.exp (-u * |y| ^ d)) := by
      have hpos : IntegrableOn (fun y : ℝ => |y| ^ L * Real.exp (-u * |y| ^ d)) (Ioi 0) :=
        h1.congr_fun (fun y hy => by rw [abs_of_pos hy]) measurableSet_Ioi
      have hneg : IntegrableOn (fun y : ℝ => |y| ^ L * Real.exp (-u * |y| ^ d)) (Iic 0) := by
        rw [← integrable_indicator_iff measurableSet_Iic]
        refine (((integrable_indicator_iff measurableSet_Ioi).mpr hpos).comp_neg).congr ?_
        filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := (0 : ℝ)))] with y hy0
        by_cases hy : y < 0
        · rw [Set.indicator_of_mem (show y ∈ Iic (0 : ℝ) from hy.le), Set.indicator_of_mem (show (0 : ℝ) < -y by linarith), abs_neg]
        · have hy_pos : 0 < y := lt_of_le_of_ne (not_lt.mp hy) (Ne.symm hy0)
          rw [Set.indicator_of_notMem (show y ∉ Iic (0 : ℝ) from not_le.mpr hy_pos),
            Set.indicator_of_notMem (show -y ∉ Ioi (0 : ℝ) by simp; linarith)]
      rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
      exact hneg.union hpos
    refine hdom.mono' (continuous_bdyIntegrand d L u).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_neg, Complex.norm_exp, sheetIntegrand_exp_re]

/-- **Exact Full-Line Saddle Decomposition (Even `d ≥ 4`):** for every even `d ≥ 4`, `L : ℕ`, and `u > 0`,
`fullLineIntegral d L u = ∑ ν ∈ posReSaddles d, exp(-u * σ_ν) * laplaceRay (b_ν L) (1/2) 0 u`. -/
theorem fullLineIntegral_eq_saddle_sum {d L : ℕ} (hd : 3 ≤ d) (heven : Even d) {u : ℝ} (hu : 0 < u)
    (K : ∀ ν : Fin (d - 1), 0 < (saddleValue d 1 ν.val).re → SaddleKernelSpec d ν) :
    fullLineIntegral d L u =
      ∑ ν ∈ (posReSaddles d).attach,
        Complex.exp (-(u : ℂ) * saddleValue d 1 ν.val.val) *
          laplaceRay ((K ν.val (Finset.mem_filter.mp ν.property).2).b L) (1 / 2 : ℝ) 0 (u : ℂ) := by
  let f_bdy : ℝ → ℂ := fun y => ((-y : ℝ) : ℂ) ^ L * Complex.exp (-(u : ℂ) * (((|y| ^ d : ℝ) : ℂ) + (y : ℂ) * Complex.I))
  let S_sum : ℂ := ∑ ν ∈ (posReSaddles d).attach,
    Complex.exp (-(u : ℂ) * saddleValue d 1 ν.val.val) *
      laplaceRay ((K ν.val (Finset.mem_filter.mp ν.property).2).b L) (1 / 2 : ℝ) 0 (u : ℂ)
  obtain ⟨hfull_eq, hf_int⟩ := fullLineIntegral_eq_bdy_and_integrable (L := L) hd heven hu
  obtain ⟨M_crit, hM_crit, hM_crit_gt⟩ := exists_im_saddle_bound hd
  have hlhs_tend : Tendsto (fun M : ℝ => ∫ y in (-M)..M, f_bdy y) atTop (𝓝 (∫ y : ℝ, f_bdy y)) :=
    intervalIntegral_tendsto_integral hf_int tendsto_neg_atTop_atBot tendsto_id
  have houter_p := outer_ray_tendsto_zero (L := L) hd hu 1 (Or.inl rfl) (Or.inl heven)
  have houter_m := outer_ray_tendsto_zero (L := L) hd hu (-1) (Or.inr rfl) (Or.inl heven)
  have hrhs_tend : Tendsto (fun M : ℝ =>
      (∫ x in Ioi (M ^ d), sheetIntegrand d L u ((x : ℂ) + ((1 * M : ℝ) : ℂ) * Complex.I)) -
      (∫ x in Ioi (M ^ d), sheetIntegrand d L u ((x : ℂ) + ((-1 * M : ℝ) : ℂ) * Complex.I)) + S_sum)
      atTop (𝓝 S_sum) := by
    have h := (houter_p.sub houter_m).add (tendsto_const_nhds (x := S_sum))
    rwa [sub_self, zero_add] at h
  rw [hfull_eq]
  refine tendsto_nhds_unique hlhs_tend (hrhs_tend.congr' ?_)
  filter_upwards [Ici_mem_atTop M_crit] with M hM
  have hM_ge : M_crit ≤ M := hM
  have hM_pos : 0 < M := lt_of_lt_of_le hM_crit hM_ge
  have hnc_M : IsNonCritHeight d M := fun μ _ him => by
    have hlt := hM_crit_gt μ; rw [← him, abs_of_pos hM_pos] at hlt; linarith
  have hnc_nM : IsNonCritHeight d (-M) := fun μ _ him => by
    have hlt := hM_crit_gt μ; rw [← him, abs_neg, abs_of_pos hM_pos] at hlt; linarith
  have hS_eq : ((posReSaddles d).filter fun ν => (saddleValue d 1 ν.val).im ∈ Ioo (-M) M) = posReSaddles d := by
    ext ν; simp only [Finset.mem_filter, mem_Ioo, and_iff_left_iff_imp]
    intro _; exact abs_lt.mp (lt_of_lt_of_le (hM_crit_gt ν) hM_ge)
  have htel := strip_telescope (L := L) hd hu (fun ν hre _ => K ν hre)
    ((posReSaddles d).filter fun ν => (saddleValue d 1 ν.val).im ∈ Ioo (-M) M).card
    (-M) M (by linarith) (Or.inl heven) hnc_nM hnc_M rfl
  have hsum_eq : (∑ ν ∈ ((posReSaddles d).filter fun ν => (saddleValue d 1 ν.val).im ∈ Ioo (-M) M).attach,
      Complex.exp (-(u : ℂ) * saddleValue d 1 ν.val.val) *
        laplaceRay ((K ν.val (Finset.mem_filter.mp (Finset.mem_filter.mp ν.property).1).2).b L) (1 / 2 : ℝ) 0 (u : ℂ)) =
      S_sum :=
    sum_attach_eq_of_eq hS_eq
      (fun a ha => Complex.exp (-(u : ℂ) * saddleValue d 1 a.val) *
        laplaceRay ((K a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2).b L) (1 / 2 : ℝ) 0 (u : ℂ))
      (fun a ha => Complex.exp (-(u : ℂ) * saddleValue d 1 a.val) *
        laplaceRay ((K a (Finset.mem_filter.mp ha).2).b L) (1 / 2 : ℝ) 0 (u : ℂ))
      (fun _ _ _ => rfl)
  rw [hsum_eq, abs_of_pos hM_pos, abs_neg, abs_of_pos hM_pos] at htel
  rw [one_mul, neg_one_mul]; exact htel.symm

private lemma horizRay_tendsto_zero_odd_pointwise {d L : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    {u δ₀ c₀ x : ℝ} (hδ₀ : 0 < δ₀) (hc₀ : 0 < c₀) (hx : 0 < x)
    (hnc_neg : ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ₀ → IsNonCritHeight d (-δ))
    (hc₀_bd : ∀ y : ℂ, |(phasePoly d y).im| ^ d ≤ (phasePoly d y).re ∧
      -δ₀ ≤ (phasePoly d y).im ∧ (phasePoly d y).im ≤ 0 → c₀ ≤ ‖phasePolyDeriv d y‖) :
    Tendsto (fun δ : ℝ => (Ioi (δ ^ d)).indicator
        (fun t => sheetIntegrand d L u ((t : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I)) x)
      (𝓝[>] (0 : ℝ)) (𝓝 (sheetIntegrand d L u (x : ℂ))) := by
  have hnc0 : IsNonCritHeight d 0 := fun μ _ him => saddleValue_im_ne_zero_of_odd hd hodd μ.val him.symm
  have hP0 : phasePoly d 0 = 0 := by unfold phasePoly; simp [zero_pow (by omega : d ≠ 0)]
  have hav0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ μ : Fin (d - 1), (0 : ℂ) + (s : ℂ) * (x : ℂ) ≠ saddleValue d 1 μ.val := fun s _ μ hEq => by
    have him := congrArg Complex.im hEq
    simp only [zero_add, ← Complex.ofReal_mul, Complex.ofReal_im] at him
    exact saddleValue_im_ne_zero_of_odd hd hodd μ.val him.symm
  obtain ⟨α, hα0, hαP, hαd⟩ := rayLift_exists hd 0 (x : ℂ) 0 zero_le_one hP0 hav0
  have hαc : ContinuousOn α (Icc 0 1) := fun s hs => (hαd s hs).continuousWithinAt
  have hα1 : α 1 = horizSheet d (x : ℂ) := by
    have h := horizSheet_eq_of_lift hd (Or.inr le_rfl) (by simp [zero_pow (by omega : d ≠ 0), hx.le])
      (fun μ hre_μ him_μ => (hnc0 μ hre_μ him_μ).elim) (y := 0) (R := x)
      (α := fun t => α (t / x)) (by simp [hα0])
      (fun t ht => by
        have ht0 : 0 ≤ t / x := div_nonneg (by simpa [zero_pow (by omega : d ≠ 0)] using ht.1) hx.le
        have ht1 : t / x ≤ 1 := (div_le_one hx).mpr (by simpa [zero_pow (by omega : d ≠ 0)] using ht.2)
        have := hαP (t / x) ⟨ht0, ht1⟩
        rw [zero_add, ← Complex.ofReal_mul, div_mul_cancel₀ _ hx.ne'] at this
        simpa [zero_pow (by omega : d ≠ 0)] using this)
      (hαc.comp (continuous_id.div_const x).continuousOn fun t ht =>
        ⟨div_nonneg (by simpa [zero_pow (by omega : d ≠ 0)] using ht.1) hx.le,
         (div_le_one hx).mpr (by simpa [zero_pow (by omega : d ≠ 0)] using ht.2)⟩)
      ⟨by simp [zero_pow (by omega : d ≠ 0), hx.le], le_rfl⟩
    simpa [zero_pow (by omega : d ≠ 0), sub_zero, div_self hx.ne'] using h.symm
  obtain ⟨δ₁, _, ψ, hδ₁, _, hψ_sd, _, hψ_match⟩ :=
    rayLift_holomorphic_end hd 0 (x : ℂ) 0 zero_le_one hP0 hav0 hα0 hαP hαc
  have hψ_x : ψ (x : ℂ) = horizSheet d (x : ℂ) := by
    have h1 := hψ_match 0 (x : ℂ) 0 α (by simpa using hδ₁) (by simpa using hδ₁) (by simpa using hδ₁) hα0 hαc hαP
    simpa [hα1] using h1.symm
  have hpath : Tendsto (fun δ : ℝ => (x : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I) (𝓝[>] (0 : ℝ)) (𝓝 (x : ℂ)) := by
    have hc : Continuous (fun δ : ℝ => (x : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I) :=
      continuous_const.add ((Complex.continuous_ofReal.comp continuous_neg).mul continuous_const)
    have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    simpa only [neg_zero, Complex.ofReal_zero, zero_mul, add_zero] using ht
  have hhs_tend : Tendsto (fun δ : ℝ => horizSheet d ((x : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 (horizSheet d (x : ℂ))) := by
    rw [← hψ_x]
    have hψ_lim : Tendsto (fun δ : ℝ => ψ ((x : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I))
        (𝓝[>] (0 : ℝ)) (𝓝 (ψ (x : ℂ))) := by
      have hsd_x : ContinuousAt ψ (x : ℂ) := by simpa using hψ_sd.hasDerivAt.continuousAt
      exact hsd_x.tendsto.comp hpath
    refine hψ_lim.congr' ?_
    have hev_pow : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ ^ d < min x δ₁ ∧ δ ^ d + δ < δ₁ := by
      have h0_p : Tendsto (fun δ : ℝ => δ ^ d) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa [zero_pow (by omega : d ≠ 0)] using ((continuous_pow d).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
      have h0_s : Tendsto (fun δ : ℝ => δ ^ d + δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using h0_p.add (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
      exact (h0_p.eventually (Iio_mem_nhds (lt_min hx hδ₁))).and (h0_s.eventually (Iio_mem_nhds hδ₁))
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₀ hδ₁), hev_pow] with δ hδ ⟨hpow_lt, hsum_lt⟩
    have hδ_lt_δ₀ : δ < δ₀ := lt_of_lt_of_le hδ.2 (min_le_left _ _)
    have hδ_lt_δ₁ : δ < δ₁ := lt_of_lt_of_le hδ.2 (min_le_right _ _)
    have hpow_x : δ ^ d < x := lt_of_lt_of_le hpow_lt (min_le_left _ _)
    have hpow_δ₁ : δ ^ d < δ₁ := lt_of_lt_of_le hpow_lt (min_le_right _ _)
    let w₀' : ℂ := ((δ ^ d : ℝ) : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I
    let v' : ℂ := ((x - δ ^ d : ℝ) : ℂ)
    let β : ℝ → ℂ := fun s => horizSheet d (w₀' + (s : ℂ) * v')
    have hβ0 : β 0 = (δ : ℂ) := by
      dsimp [β, w₀']; rw [zero_mul, add_zero]
      have h := horizSheet_left_edge hd (y := -δ) (Or.inr (by linarith [hδ.1]))
      simpa [abs_neg, abs_of_pos hδ.1] using h
    have hβ_c : ContinuousOn β (Icc 0 1) := by
      obtain ⟨γ_l, hγ0, hγP, hγd⟩ := rayLift_exists hd w₀' 1 (δ : ℂ) (sub_nonneg.mpr hpow_x.le)
        (by simpa [w₀', abs_neg, abs_of_pos hδ.1] using phasePoly_neg_real hd (y := -δ) (Or.inr (by linarith [hδ.1])))
        (by
          have h := horizRay_avoids_saddles hd (y := -δ) (R := x)
            (fun μ hre_μ him_μ => (hnc_neg δ hδ.1.le hδ_lt_δ₀.le μ hre_μ him_μ).elim)
          simpa [w₀', abs_neg, abs_of_pos hδ.1] using h)
      have hγc : ContinuousOn γ_l (Icc 0 (x - δ ^ d)) := fun s hs => (hγd s hs).continuousWithinAt
      have heq_β : Set.EqOn β (fun s => γ_l (s * (x - δ ^ d))) (Icc 0 1) := fun s hs => by
        have h := horizSheet_eq_of_lift hd (y := -δ) (x := δ ^ d + s * (x - δ ^ d))
          (Or.inr (by linarith [hδ.1])) (R := x) (by simp [abs_of_pos hδ.1]; exact hpow_x.le)
          (fun μ hre_μ him_μ => (hnc_neg δ hδ.1.le hδ_lt_δ₀.le μ hre_μ him_μ).elim) (by simpa using hγ0)
          (fun t ht => by simpa [w₀', abs_neg, abs_of_pos hδ.1] using hγP t (by simpa [abs_neg, abs_of_pos hδ.1] using ht))
          (by simpa [abs_neg, abs_of_pos hδ.1] using hγc)
          ⟨by simp [abs_of_pos hδ.1]; nlinarith [hs.1, hpow_x], by nlinarith [hs.2, hpow_x]⟩
        have hw_eq : w₀' + (s : ℂ) * v' = ((δ ^ d + s * (x - δ ^ d) : ℝ) : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I := by
          dsimp [w₀', v']; push_cast; ring
        simpa [β, hw_eq, abs_neg, abs_of_pos hδ.1, add_sub_cancel_left] using h
      have hmap : MapsTo (fun s : ℝ => s * (x - δ ^ d)) (Icc 0 1) (Icc 0 (x - δ ^ d)) := fun s hs =>
        ⟨mul_nonneg hs.1 (sub_nonneg.mpr hpow_x.le), by nlinarith [hs.2, hpow_x]⟩
      exact (hγc.comp (continuous_id.mul continuous_const : Continuous fun s : ℝ => s * (x - δ ^ d)).continuousOn hmap).congr heq_β
    have hβ_P : ∀ s ∈ Icc (0 : ℝ) 1, phasePoly d (β s) = w₀' + (s : ℂ) * v' := fun s hs => by
      dsimp [β]
      have hw_eq : w₀' + (s : ℂ) * v' = ((δ ^ d + s * (x - δ ^ d) : ℝ) : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I := by
        dsimp [w₀', v']; push_cast; ring
      rw [hw_eq]
      exact horizSheet_phasePoly_xy hd (Or.inr (by linarith [hδ.1]))
        (by rw [abs_neg, abs_of_pos hδ.1]; nlinarith [hs.1, hpow_x])
        (fun μ hre_μ him_μ => (hnc_neg δ hδ.1.le hδ_lt_δ₀.le μ hre_μ him_μ).elim)
    have hw_d : ‖w₀' - 0‖ < δ₁ := by
      rw [sub_zero]; dsimp [w₀']
      calc ‖((δ ^ d : ℝ) : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I‖ ≤ δ ^ d + δ := by
            refine (norm_add_le _ _).trans ?_
            rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
              Real.norm_of_nonneg (pow_nonneg hδ.1.le d), Real.norm_eq_abs, abs_neg, abs_of_pos hδ.1]
        _ < δ₁ := hsum_lt
    have hv_d : ‖v' - (x : ℂ)‖ < δ₁ := by
      dsimp [v']; rw [show ((x - δ ^ d : ℝ) : ℂ) - (x : ℂ) = -((δ ^ d : ℝ) : ℂ) by push_cast; ring,
        norm_neg, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hδ.1.le d)]
      exact hpow_δ₁
    have hy_d : ‖(δ : ℂ) - 0‖ < δ₁ := by
      rw [sub_zero, Complex.norm_real, Real.norm_of_nonneg hδ.1.le]; exact hδ_lt_δ₁
    have hmatch := hψ_match w₀' v' (δ : ℂ) β hw_d hv_d hy_d hβ0 hβ_c hβ_P
    have hend_eq : w₀' + v' = (x : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I := by
      dsimp [w₀', v']; push_cast; ring
    dsimp only [β] at hmatch
    rw [Complex.ofReal_one, one_mul, hend_eq] at hmatch
    exact hmatch.symm
  have hP'_ne : phasePolyDeriv d (horizSheet d (x : ℂ)) ≠ 0 := by
    have hP := horizSheet_phasePoly_xy hd (x := x) (y := 0) (Or.inr le_rfl)
      (by simp only [abs_zero, zero_pow (by omega : d ≠ 0)]; exact hx.le)
      (fun μ hre_μ him_μ => (hnc0 μ hre_μ him_μ).elim)
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at hP
    exact norm_pos_iff.mp (lt_of_lt_of_le hc₀ (hc₀_bd _ (by rw [hP]; exact ⟨by simp [zero_pow (by omega : d ≠ 0), hx.le], by simp [hδ₀.le], by simp⟩)))
  have hSI_tend : Tendsto (fun δ : ℝ => sheetIntegrand d L u ((x : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 (sheetIntegrand d L u (x : ℂ))) := by
    unfold sheetIntegrand
    refine ((hhs_tend.pow L).mul (((continuous_phasePolyDeriv d).continuousAt.tendsto.comp hhs_tend).inv₀ hP'_ne)).mul ?_
    exact ((continuous_const.mul continuous_id).cexp).continuousAt.tendsto.comp hpath
  refine hSI_tend.congr' ?_
  have h0_p : Tendsto (fun δ : ℝ => δ ^ d) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [zero_pow (by omega : d ≠ 0)] using ((continuous_pow d).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
  filter_upwards [h0_p.eventually (Iio_mem_nhds hx)] with δ hδx
  have hmem : x ∈ Ioi (δ ^ d) := hδx
  exact (Set.indicator_of_mem hmem (fun t : ℝ => sheetIntegrand d L u ((t : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I))).symm

/-- For odd `d ≥ 3` and real `u > 0`, the horizontal ray integral at height `y = -δ` converges
as `δ → 0⁺` to the horizontal ray integral at height `y = 0`! -/
theorem horizRay_tendsto_zero_odd {d L : ℕ} (hd : 3 ≤ d) (hodd : Odd d) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun δ : ℝ => ∫ x in Ioi (δ ^ d), sheetIntegrand d L u ((x : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x in Ioi (0 : ℝ), sheetIntegrand d L u (x : ℂ))) := by
  let δ₀ : ℝ := min 1 (((Finset.univ : Finset (Fin (d - 1))).inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    fun μ => |(saddleValue d 1 μ.val).im|) / 2)
  have hδ₀ : 0 < δ₀ := by
    refine lt_min zero_lt_one (half_pos ((Finset.lt_inf'_iff _).mpr fun μ _ => ?_))
    exact abs_pos.mpr (saddleValue_im_ne_zero_of_odd hd hodd μ.val)
  have hnc_neg : ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ₀ → IsNonCritHeight d (-δ) := fun δ hδ0 hδ1 μ _ him => by
    have hle := Finset.inf'_le (fun μ : Fin (d - 1) => |(saddleValue d 1 μ.val).im|) (Finset.mem_univ μ)
    rw [← him, abs_neg, abs_of_nonneg hδ0] at hle
    have h1 : δ₀ ≤ ((Finset.univ : Finset (Fin (d - 1))).inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      fun μ => |(saddleValue d 1 μ.val).im|) / 2 := min_le_right _ _
    have hpos : 0 < ((Finset.univ : Finset (Fin (d - 1))).inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      fun μ => |(saddleValue d 1 μ.val).im|) :=
      (Finset.lt_inf'_iff _).mpr fun μ _ => abs_pos.mpr (saddleValue_im_ne_zero_of_odd hd hodd μ.val)
    linarith
  let K₀ : Set ℂ := {w : ℂ | |w.im| ^ d ≤ w.re ∧ -δ₀ ≤ w.im ∧ w.im ≤ 0}
  have hK₀_cl : IsClosed K₀ :=
    (isClosed_le ((continuous_abs.comp Complex.continuous_im).pow d) Complex.continuous_re).inter
      ((isClosed_le continuous_const Complex.continuous_im).inter (isClosed_le Complex.continuous_im continuous_const))
  have hK₀_av : ∀ μ : Fin (d - 1), saddleValue d 1 μ.val ∉ K₀ := fun μ hmem => by
    have hre : 0 < (saddleValue d 1 μ.val).re :=
      lt_of_le_of_ne (le_trans (pow_nonneg (abs_nonneg _) d) hmem.1) (Ne.symm (saddleValue_re_ne_zero d (by omega) 1 (Or.inl rfl) μ.val))
    exact hnc_neg (-(saddleValue d 1 μ.val).im) (by linarith [hmem.2.2]) (by linarith [hmem.2.1]) μ hre (by ring)
  obtain ⟨c₀, hc₀, hc₀_bd⟩ := phasePolyDeriv_uniform_lower_of_isClosed hd hK₀_cl hK₀_av
  let C_dom : ℝ := (4 : ℝ) ^ L / c₀ + 1
  have hdom : IntegrableOn (fun x : ℝ => C_dom * (1 + x) ^ L * Real.exp (-u * x)) (Ioi 0) := by
    have h := (integrable_rpow_mul_poly_exp_neg_s2b (κ := 1) (c := u) zero_lt_one hu L).const_mul C_dom
    refine IntegrableOn.congr_fun h (fun x _ => ?_) measurableSet_Ioi
    simp only [sub_self, Real.rpow_zero, mul_one]; ring
  have hrew : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (∫ (x : ℝ) in Ioi (δ ^ d), sheetIntegrand d L u ((x : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I)) =
      ∫ (x : ℝ) in Ioi (0 : ℝ), (Ioi (δ ^ d)).indicator (fun x => sheetIntegrand d L u ((x : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I)) x := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    rw [setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi (pow_nonneg hδ.le d))]
  refine Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun x => C_dom * (1 + x) ^ L * Real.exp (-u * x)) ?_ ?_ hdom ?_
  · filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
    obtain ⟨_, _, _, hint⟩ := sheetIntegrand_integrableOn (L := L) hd hu (Or.inr (by linarith [hδ.1])) (hnc_neg δ hδ.1.le hδ.2.le)
    rw [abs_neg, abs_of_pos hδ.1] at hint
    have hi : IntegrableOn ((Ioi (δ ^ d)).indicator (fun x => sheetIntegrand d L u ((x : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I))) (Ioi 0) := by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn, Measure.restrict_restrict measurableSet_Ioi,
        inter_eq_left.mpr (Ioi_subset_Ioi (pow_nonneg hδ.1.le d))]
      exact hint
    exact hi.aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_pos : 0 < x := hx
    by_cases hxm : δ ^ d < x
    · rw [Set.indicator_of_mem hxm]
      have hδ1 : δ ≤ 1 := le_trans hδ.2.le (min_le_left _ _)
      have hP := horizSheet_phasePoly_xy hd (x := x) (Or.inr (by linarith [hδ.1] : -δ ≤ 0))
        (by rw [abs_neg, abs_of_pos hδ.1]; exact hxm.le)
        (fun μ hre_μ him_μ => (hnc_neg δ hδ.1.le hδ.2.le μ hre_μ him_μ).elim)
      have hP'_ge : c₀ ≤ ‖phasePolyDeriv d (horizSheet d ((x : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I))‖ :=
        hc₀_bd _ (by rw [hP]; exact ⟨by simp [abs_of_pos hδ.1]; exact hxm.le, by simp; linarith [hδ.2], by simp; linarith [hδ.1]⟩)
      have hw_le : ‖(x : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I‖ ≤ x + 1 := by
        calc ‖(x : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I‖ ≤ x + δ := by
              refine (norm_add_le _ _).trans ?_
              rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
                Real.norm_of_nonneg hx_pos.le, Real.norm_eq_abs, abs_neg, abs_of_pos hδ.1]
          _ ≤ x + 1 := by linarith
      have hY_le : ‖horizSheet d ((x : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I)‖ ≤ 4 * (1 + x) := by
        have := phasePoly_root_norm_le_linear hd hP; linarith [hx_pos]
      unfold sheetIntegrand
      rw [norm_mul, norm_mul, norm_pow, norm_inv, Complex.norm_exp, sheetIntegrand_exp_re]
      calc ‖horizSheet d _‖ ^ L * ‖phasePolyDeriv d _‖⁻¹ * Real.exp (-u * x)
          ≤ (4 * (1 + x)) ^ L * c₀⁻¹ * Real.exp (-u * x) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hY_le L) (inv_anti₀ hc₀ hP'_ge)
                (inv_nonneg.mpr (norm_nonneg _)) (pow_nonneg (by linarith [hx_pos]) L))
              (Real.exp_pos _).le
        _ = ((4 : ℝ) ^ L / c₀) * (1 + x) ^ L * Real.exp (-u * x) := by rw [mul_pow, div_eq_mul_inv]; ring
        _ ≤ C_dom * (1 + x) ^ L * Real.exp (-u * x) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp [C_dom]; linarith) (pow_nonneg (by linarith [hx_pos]) L)) (Real.exp_pos _).le
    · rw [Set.indicator_of_notMem hxm, norm_zero]
      exact mul_nonneg (mul_nonneg (add_nonneg (div_nonneg (pow_nonneg (by norm_num) L) hc₀.le) zero_le_one) (pow_nonneg (by linarith [hx_pos]) L)) (Real.exp_pos _).le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact horizRay_tendsto_zero_odd_pointwise hd hodd hδ₀ hc₀ hx hnc_neg hc₀_bd

private lemma halfRayIntegral_eq_Iic_and_integrable {d L : ℕ} (hd : 3 ≤ d) {u : ℝ} (hu : 0 < u) :
    halfRayIntegral d L 1 u =
        (∫ y in Iic (0 : ℝ), ((-y : ℝ) : ℂ) ^ L * Complex.exp (-(u : ℂ) * (((|y| ^ d : ℝ) : ℂ) + (y : ℂ) * Complex.I))) ∧
    IntegrableOn (fun y : ℝ => ((-y : ℝ) : ℂ) ^ L * Complex.exp (-(u : ℂ) * (((|y| ^ d : ℝ) : ℂ) + (y : ℂ) * Complex.I))) (Iic 0) := by
  refine ⟨?_, ?_⟩
  · rw [MeasureTheory.integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio, ← integral_neg_eq_self _ volume]
    unfold halfRayIntegral
    rw [← integral_indicator measurableSet_Ioi]
    congr 1; ext t
    by_cases ht : 0 < t
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (show -t < 0 by linarith),
        neg_neg, abs_neg, abs_of_pos ht, Int.cast_one, one_mul]
      congr 1; congr 1; push_cast; ring
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (show -t ∉ Iio (0 : ℝ) by simp; linarith)]
  · have h1 := integrable_pow_mul_exp_neg_pow (by omega : 1 ≤ d) L hu
    rw [← integrable_indicator_iff measurableSet_Iic]
    have hdom_neg := ((integrable_indicator_iff measurableSet_Ioi).mpr h1).comp_neg
    refine hdom_neg.mono' ((continuous_bdyIntegrand d L u).aestronglyMeasurable.indicator measurableSet_Iic) ?_
    filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := (0 : ℝ)))] with y hy0
    by_cases hy : y < 0
    · rw [Set.indicator_of_mem (show y ∈ Iic (0 : ℝ) from hy.le), Set.indicator_of_mem (show (0 : ℝ) < -y by linarith),
        norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_neg, Complex.norm_exp, sheetIntegrand_exp_re, abs_of_neg hy]
    · have hy_pos : 0 < y := lt_of_le_of_ne (not_lt.mp hy) (Ne.symm hy0)
      rw [Set.indicator_of_notMem (show y ∉ Iic (0 : ℝ) from not_le.mpr hy_pos),
        Set.indicator_of_notMem (show -y ∉ Ioi (0 : ℝ) by simp; linarith), norm_zero]

private lemma halfRay_Iic_eq_horizRay_add_saddles {d L : ℕ} (hd : 3 ≤ d) (hodd : Odd d) {u δ : ℝ} (hu : 0 < u)
    (hδ0 : 0 < δ) (hδlt : δ < min 1 (((Finset.univ : Finset (Fin (d - 1))).inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      fun μ => |(saddleValue d 1 μ.val).im|) / 2))
    (K : ∀ ν : Fin (d - 1), 0 < (saddleValue d 1 ν.val).re → (saddleValue d 1 ν.val).im < 0 → SaddleKernelSpec d ν) :
    (∫ y in Iic (-δ), ((-y : ℝ) : ℂ) ^ L * Complex.exp (-(u : ℂ) * (((|y| ^ d : ℝ) : ℂ) + (y : ℂ) * Complex.I))) =
      (∫ x in Ioi (δ ^ d), sheetIntegrand d L u ((x : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I)) +
      ∑ ν ∈ (posReSaddlesNegIm d).attach,
        Complex.exp (-(u : ℂ) * saddleValue d 1 ν.val.val) *
          laplaceRay ((K ν.val (Finset.mem_filter.mp (Finset.mem_filter.mp ν.property).1).2
            (Finset.mem_filter.mp ν.property).2).b L) (1 / 2 : ℝ) 0 (u : ℂ) := by
  let f_bdy : ℝ → ℂ := fun y => ((-y : ℝ) : ℂ) ^ L * Complex.exp (-(u : ℂ) * (((|y| ^ d : ℝ) : ℂ) + (y : ℂ) * Complex.I))
  let S_neg : Finset (Fin (d - 1)) := posReSaddlesNegIm d
  let sum_pos : ℂ := ∑ ν ∈ S_neg.attach,
    Complex.exp (-(u : ℂ) * saddleValue d 1 ν.val.val) *
      laplaceRay ((K ν.val (Finset.mem_filter.mp (Finset.mem_filter.mp ν.property).1).2
        (Finset.mem_filter.mp ν.property).2).b L) (1 / 2 : ℝ) 0 (u : ℂ)
  have hf_int_Iic : IntegrableOn f_bdy (Iic 0) := (halfRayIntegral_eq_Iic_and_integrable (L := L) hd hu).2
  obtain ⟨M_crit, hM_crit, hM_crit_gt⟩ := exists_im_saddle_bound hd
  have h1_min : δ < ((Finset.univ : Finset (Fin (d - 1))).inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      fun μ => |(saddleValue d 1 μ.val).im|) / 2 := lt_of_lt_of_le hδlt (min_le_right _ _)
  have hnc_d : IsNonCritHeight d (-δ) := fun μ _ him => by
    have hle := Finset.inf'_le (fun μ : Fin (d - 1) => |(saddleValue d 1 μ.val).im|) (Finset.mem_univ μ)
    rw [← him, abs_neg, abs_of_pos hδ0] at hle; linarith
  have hlhs_t : Tendsto (fun M : ℝ => ∫ y in (-M)..(-δ), f_bdy y) atTop (𝓝 (∫ y in Iic (-δ), f_bdy y)) :=
    intervalIntegral_tendsto_integral_Iic (-δ) (hf_int_Iic.mono_set (Iic_subset_Iic.mpr (by linarith))) tendsto_neg_atTop_atBot
  have houter_m := outer_ray_tendsto_zero (L := L) hd hu (-1) (Or.inr rfl) (Or.inr rfl)
  have hrhs_t : Tendsto (fun M : ℝ =>
      (∫ x in Ioi (δ ^ d), sheetIntegrand d L u ((x : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I)) -
      (∫ x in Ioi (M ^ d), sheetIntegrand d L u ((x : ℂ) + ((-1 * M : ℝ) : ℂ) * Complex.I)) + sum_pos)
      atTop (𝓝 ((∫ x in Ioi (δ ^ d), sheetIntegrand d L u ((x : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I)) + sum_pos)) := by
    have h := ((tendsto_const_nhds (x := ∫ x in Ioi (δ ^ d), sheetIntegrand d L u ((x : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I))).sub houter_m).add
      (tendsto_const_nhds (x := sum_pos))
    rwa [sub_zero] at h
  refine tendsto_nhds_unique hlhs_t (hrhs_t.congr' ?_)
  filter_upwards [Ici_mem_atTop (max M_crit (δ + 1))] with M hM
  have hM_crit_le : M_crit ≤ M := le_trans (le_max_left _ _) hM
  have hM_pos : 0 < M := lt_of_lt_of_le hM_crit hM_crit_le
  have hM_gt_d : δ < M := lt_of_lt_of_le (lt_add_one δ) (le_trans (le_max_right _ _) hM)
  have hnc_nM : IsNonCritHeight d (-M) := fun μ _ him => by
    have hlt := hM_crit_gt μ; rw [← him, abs_neg, abs_of_pos hM_pos] at hlt; linarith
  have hS_eq : ((posReSaddles d).filter fun ν => (saddleValue d 1 ν.val).im ∈ Ioo (-M) (-δ)) = S_neg := by
    ext ν; simp only [S_neg, posReSaddlesNegIm, Finset.mem_filter, mem_Ioo]
    constructor
    · rintro ⟨h1, _, h2⟩; exact ⟨h1, by linarith⟩
    · rintro ⟨h1, hneg⟩
      have hlt := hM_crit_gt ν
      have hinf := Finset.inf'_le (fun μ : Fin (d - 1) => |(saddleValue d 1 μ.val).im|) (Finset.mem_univ ν)
      rw [abs_of_neg hneg] at hlt hinf
      exact ⟨h1, by linarith, by linarith⟩
  let hK_wrap : ∀ ν : Fin (d - 1), 0 < (saddleValue d 1 ν.val).re → (Even d ∨ (saddleValue d 1 ν.val).im ≤ 0) →
      SaddleKernelSpec d ν := fun ν hre hy =>
    K ν hre (lt_of_le_of_ne (hy.resolve_left (Nat.not_even_iff_odd.mpr hodd)) (saddleValue_im_ne_zero_of_odd hd hodd ν.val))
  have htel := strip_telescope (L := L) hd hu hK_wrap
    ((posReSaddles d).filter fun ν => (saddleValue d 1 ν.val).im ∈ Ioo (-M) (-δ)).card
    (-M) (-δ) (by linarith) (Or.inr (neg_lt_zero.mpr hδ0)) hnc_nM hnc_d rfl
  have hsum_eq : (∑ ν ∈ ((posReSaddles d).filter fun ν => (saddleValue d 1 ν.val).im ∈ Ioo (-M) (-δ)).attach,
      Complex.exp (-(u : ℂ) * saddleValue d 1 ν.val.val) *
        laplaceRay ((hK_wrap ν.val (Finset.mem_filter.mp (Finset.mem_filter.mp ν.property).1).2
          (Or.inr (le_of_lt (lt_trans (Finset.mem_filter.mp ν.property).2.2 (neg_lt_zero.mpr hδ0))))).b L)
          (1 / 2 : ℝ) 0 (u : ℂ)) = sum_pos :=
    sum_attach_eq_of_eq hS_eq
      (fun a ha => Complex.exp (-(u : ℂ) * saddleValue d 1 a.val) *
        laplaceRay ((hK_wrap a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
          (Or.inr (le_of_lt (lt_trans (Finset.mem_filter.mp ha).2.2 (neg_lt_zero.mpr hδ0))))).b L) (1 / 2 : ℝ) 0 (u : ℂ))
      (fun a ha => Complex.exp (-(u : ℂ) * saddleValue d 1 a.val) *
        laplaceRay ((K a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
          (Finset.mem_filter.mp ha).2).b L) (1 / 2 : ℝ) 0 (u : ℂ))
      (fun _ _ _ => rfl)
  rw [hsum_eq, abs_neg, abs_of_pos hδ0, abs_neg, abs_of_pos hM_pos] at htel
  rw [neg_one_mul]; exact htel.symm

/-- **Exact Paired Half-Ray Decomposition (Odd `d ≥ 3`):** for every odd `d ≥ 3`, `L : ℕ`, and `u > 0`,
`halfRayIntegral d L 1 u + halfRayIntegral d L (-1) u` equals the paired endpoint Laplace integral
`laplaceRay (E.e L) 1 0 u` plus the conjugate-paired saddle Laplace sums over `posReSaddlesNegIm d`! -/
theorem halfRayIntegral_sum_eq_endpoint_add_saddle_sum {d L : ℕ} (hd : 3 ≤ d) (hodd : Odd d) {u : ℝ} (hu : 0 < u)
    (E : EndpointKernelSpec d)
    (K : ∀ ν : Fin (d - 1), 0 < (saddleValue d 1 ν.val).re → (saddleValue d 1 ν.val).im < 0 → SaddleKernelSpec d ν) :
    halfRayIntegral d L 1 u + halfRayIntegral d L (-1) u =
      laplaceRay (E.e L) 1 0 (u : ℂ) +
      ∑ ν ∈ (posReSaddlesNegIm d).attach,
        (Complex.exp (-(u : ℂ) * saddleValue d 1 ν.val.val) *
           laplaceRay ((K ν.val (Finset.mem_filter.mp (Finset.mem_filter.mp ν.property).1).2
             (Finset.mem_filter.mp ν.property).2).b L) (1 / 2 : ℝ) 0 (u : ℂ) +
         Complex.exp (-(u : ℂ) * saddleValue d (-1) ν.val.val) *
           laplaceRay (conjKernel ((K ν.val (Finset.mem_filter.mp (Finset.mem_filter.mp ν.property).1).2
             (Finset.mem_filter.mp ν.property).2).b L)) (1 / 2 : ℝ) 0 (u : ℂ)) := by
  let f_bdy : ℝ → ℂ := fun y => ((-y : ℝ) : ℂ) ^ L * Complex.exp (-(u : ℂ) * (((|y| ^ d : ℝ) : ℂ) + (y : ℂ) * Complex.I))
  obtain ⟨hhalf_eq, hf_int_Iic⟩ := halfRayIntegral_eq_Iic_and_integrable (L := L) hd hu
  let S_neg : Finset (Fin (d - 1)) := posReSaddlesNegIm d
  let sum_pos : ℂ := ∑ ν ∈ S_neg.attach,
    Complex.exp (-(u : ℂ) * saddleValue d 1 ν.val.val) *
      laplaceRay ((K ν.val (Finset.mem_filter.mp (Finset.mem_filter.mp ν.property).1).2
        (Finset.mem_filter.mp ν.property).2).b L) (1 / 2 : ℝ) 0 (u : ℂ)
  let δ_min : ℝ := min 1 (((Finset.univ : Finset (Fin (d - 1))).inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    fun μ => |(saddleValue d 1 μ.val).im|) / 2)
  have hδ_min : 0 < δ_min := lt_min zero_lt_one (half_pos ((Finset.lt_inf'_iff _).mpr fun μ _ =>
    abs_pos.mpr (saddleValue_im_ne_zero_of_odd hd hodd μ.val)))
  -- Send `δ → 0⁺` in `halfRay_Iic_eq_horizRay_add_saddles`!
  have hIic_tend : Tendsto (fun δ : ℝ => ∫ y in Iic (-δ), f_bdy y) (𝓝[>] (0 : ℝ)) (𝓝 (∫ y in Iic (0 : ℝ), f_bdy y)) := by
    have hsplit : ∀ δ : ℝ, 0 < δ → (∫ y in Iic (0 : ℝ), f_bdy y) - (∫ y in Iic (-δ), f_bdy y) =
        ∫ y in (-δ)..0, f_bdy y := fun δ hδ => by
      rw [intervalIntegral.integral_of_le (by linarith)]
      have hu : Iic (0 : ℝ) = Iic (-δ) ∪ Ioc (-δ) 0 := (Iic_union_Ioc_eq_Iic (by linarith)).symm
      have hs := setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        (hf_int_Iic.mono_set (Iic_subset_Iic.mpr (by linarith : -δ ≤ (0 : ℝ))))
        (hf_int_Iic.mono_set (fun y hy => hy.2))
      rw [← hu] at hs; linear_combination hs
    have htail0 : Tendsto (fun δ : ℝ => ∫ y in (-δ)..0, f_bdy y) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hf_cont : Continuous f_bdy := continuous_bdyIntegrand d L u
      obtain ⟨M_f, hM_f⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 0)).exists_bound_of_continuousOn hf_cont.continuousOn
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
        (by simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).const_mul (max M_f 1)))
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := -δ) (b := 0) (C := max M_f 1) fun y hy => by
        rw [uIoc_of_le (by linarith [hδ.1])] at hy
        exact (hM_f y ⟨by linarith [hy.1, hδ.2], hy.2⟩).trans (le_max_left _ _)
      simpa [abs_of_pos hδ.1] using hbd
    have hsub := tendsto_const_nhds (x := ∫ y in Iic (0 : ℝ), f_bdy y) |>.sub htail0
    rw [sub_zero] at hsub
    refine hsub.congr' (by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      linear_combination hsplit δ hδ)
  have hrhs_0 := (horizRay_tendsto_zero_odd (L := L) hd hodd hu).add (tendsto_const_nhds (x := sum_pos))
  have hhalf_pos : halfRayIntegral d L 1 u =
      (∫ x in Ioi (0 : ℝ), sheetIntegrand d L u (x : ℂ)) + sum_pos := by
    rw [hhalf_eq]
    refine tendsto_nhds_unique hIic_tend (hrhs_0.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT hδ_min] with δ hδ
    exact (halfRay_Iic_eq_horizRay_add_saddles (L := L) hd hodd hu hδ.1 hδ.2 K).symm
  -- Step 2: Add `halfRayIntegral d L (-1) u = conj (halfRayIntegral d L 1 u)`!
  rw [halfRayIntegral_neg_one_eq_conj, hhalf_pos, map_add]
  have hconj_ep : (∫ x in Ioi (0 : ℝ), sheetIntegrand d L u (x : ℂ)) +
      starRingEnd ℂ (∫ x in Ioi (0 : ℝ), sheetIntegrand d L u (x : ℂ)) =
      laplaceRay (E.e L) 1 0 (u : ℂ) := by
    rw [← integral_conj]
    have hnc0 : IsNonCritHeight d 0 := fun μ _ him => saddleValue_im_ne_zero_of_odd hd hodd μ.val him.symm
    obtain ⟨_, _, _, hint0⟩ := sheetIntegrand_integrableOn (L := L) hd hu (Or.inr le_rfl) hnc0
    simp only [abs_zero, zero_pow (by omega : d ≠ 0), Complex.ofReal_zero, zero_mul, add_zero] at hint0
    have hint0_conj : IntegrableOn (fun x : ℝ => starRingEnd ℂ (sheetIntegrand d L u (x : ℂ))) (Ioi (0 : ℝ)) :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp hint0
    rw [← integral_add hint0 hint0_conj]
    unfold laplaceRay
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, sub_self, Complex.cpow_zero, one_mul]
    rw [E.he_ray L r hr]
    unfold sheetIntegrand
    simp only [map_mul, ← Complex.exp_conj, map_neg, Complex.conj_ofReal]
    ring
  have hconj_sum : sum_pos + starRingEnd ℂ sum_pos =
      ∑ ν ∈ S_neg.attach,
        (Complex.exp (-(u : ℂ) * saddleValue d 1 ν.val.val) *
           laplaceRay ((K ν.val (Finset.mem_filter.mp (Finset.mem_filter.mp ν.property).1).2
             (Finset.mem_filter.mp ν.property).2).b L) (1 / 2 : ℝ) 0 (u : ℂ) +
         Complex.exp (-(u : ℂ) * saddleValue d (-1) ν.val.val) *
           laplaceRay (conjKernel ((K ν.val (Finset.mem_filter.mp (Finset.mem_filter.mp ν.property).1).2
             (Finset.mem_filter.mp ν.property).2).b L)) (1 / 2 : ℝ) 0 (u : ℂ)) := by
    dsimp [sum_pos]
    rw [map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [map_mul, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal,
      conj_saddleValue_pos (d := d) ν.val.val, conj_laplaceRay_zero _ (1 / 2 : ℝ) hu]
  linear_combination hconj_ep + hconj_sum

end ChowlaChowla

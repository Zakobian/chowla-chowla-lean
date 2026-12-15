/-
  ChowlaPoissonSummation.lean — Lean 4.36.0 + Mathlib v4.36.0
  Unconditional Discharge of Stage-2 Obligation B (`ChowlaPoissonSaddleExpansion`,
  paper Section 4.1):
  Even `C²` Poisson Summation on `F_even(x) = |x|^(d j) exp(-s |x|^d)`, Exact Gamma Zero Mode,
  and Universal Rescaling to `J_{d, ε, d j}(p a^d)` for ALL `d ≥ 3` (odd and even).

  Target toolchain: Lean 4.36.0 + Mathlib v4.36.0 (`autoImplicit = false`,
  `relaxedAutoImplicit = false`). Every public declaration depends on no axioms outside
  the standard three `[propext, Classical.choice, Quot.sound]`.
-/

import ChowlaChowlaDiffIndep

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Classical Topology Real FourierTransform RealInnerProductSpace
open MeasureTheory Filter Set

noncomputable section

namespace ChowlaChowla

/-!
## Section 1: The Even `C²` Function `evenPowExp d j s x = |x|^(d j) exp(-s |x|^d)`
-/

/-- The even real-valued `C²` test function `|x|^(d j) * exp(-s * |x|^d)` on `ℝ` (`d ≥ 3`, `s > 0`). -/
def evenPowExp (d j : ℕ) (s : ℝ) (x : ℝ) : ℂ :=
  (((|x| ^ d : ℝ) : ℂ) ^ j) * Complex.exp (-(s : ℂ) * ((|x| ^ d : ℝ) : ℂ))

/-- Real-valued scalar version `|x|^k * exp(-s * |x|^d)` used for integrability and `O(|x|^{-2})`. -/
def absPowExpReal (d k : ℕ) (s : ℝ) (x : ℝ) : ℝ :=
  |x| ^ k * Real.exp (-s * |x| ^ d)

/-- Universal half-ray oscillatory integral `∫_0^∞ y^L exp(-u (y^d - ε i y)) dy` (`u > 0`). -/
def halfRayIntegral (d L : ℕ) (ε : ℤ) (u : ℝ) : ℂ :=
  ∫ y in Ioi (0 : ℝ),
    (y : ℂ) ^ L * Complex.exp (-(u : ℂ) * ((y : ℂ) ^ d - (ε : ℂ) * Complex.I * (y : ℂ)))

/-- Universal full-line oscillatory integral `∫_{-∞}^∞ y^L exp(-u (y^d - i y)) dy` (even `d`, `u > 0`). -/
def fullLineIntegral (d L : ℕ) (u : ℝ) : ℂ :=
  ∫ y : ℝ,
    (y : ℂ) ^ L * Complex.exp (-(u : ℂ) * ((y : ℂ) ^ d - Complex.I * (y : ℂ)))

/-- Mode scaling parameter `a(d, m) = (2 π |m|)^(1 / (d - 1))`. -/
def modeScale (d : ℕ) (m : ℕ) : ℝ :=
  (2 * Real.pi * (m : ℝ)) ^ ((1 : ℝ) / ((d : ℝ) - 1))

theorem modeScale_pos {d m : ℕ} (hm : 0 < m) : 0 < modeScale d m :=
  Real.rpow_pos_of_pos (by positivity) _

theorem modeScale_pow_sub_one {d m : ℕ} (hd : 2 ≤ d) :
    (modeScale d m) ^ (d - 1) = 2 * Real.pi * (m : ℝ) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdm1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  unfold modeScale
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), hcast, one_div_mul_cancel hdm1,
    Real.rpow_one]

theorem modeScale_pow_d {d m : ℕ} (_hd : 2 ≤ d) :
    (modeScale d m) ^ d = (2 * Real.pi * (m : ℝ)) ^ ((d : ℝ) / ((d : ℝ) - 1)) := by
  unfold modeScale
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_eq_div]

/-- Exact derivative of `x ↦ |x| ^ d` for `d ≥ 2`. -/
private lemma hasDerivAt_abs_pow {d : ℕ} (hd : 2 ≤ d) (x : ℝ) :
    HasDerivAt (fun t : ℝ => |t| ^ d)
      ((d : ℝ) * (if 0 ≤ x then (1 : ℝ) else -1) * |x| ^ (d - 1)) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun t : ℝ => |t| ^ d) =ᶠ[𝓝 x] fun t : ℝ => (-t) ^ d := by
      filter_upwards [gt_mem_nhds hx] with t ht
      rw [abs_of_neg ht]
    have hder : HasDerivAt (fun t : ℝ => (-t) ^ d) ((d : ℝ) * (-x) ^ (d - 1) * (-1)) x :=
      (hasDerivAt_pow d (-x)).comp x (hasDerivAt_neg x)
    refine (hder.congr_of_eventuallyEq hev).congr_deriv ?_
    simp only [not_le_of_gt hx, ↓reduceIte, abs_of_neg hx]; ring
  · have hzero : (d : ℝ) * (if (0 : ℝ) ≤ 0 then (1 : ℝ) else -1) * |(0 : ℝ)| ^ (d - 1) = 0 := by
      rw [abs_zero, zero_pow (by omega : d - 1 ≠ 0), mul_zero]
    rw [hzero, hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Tendsto (fun t : ℝ => |t| ^ (d - 1)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => |t| ^ (d - 1)) (𝓝 (0 : ℝ)) (𝓝 (|(0 : ℝ)| ^ (d - 1))) :=
        (continuous_abs.pow (d - 1)).continuousAt.tendsto
      rw [abs_zero, zero_pow (by omega : d - 1 ≠ 0)] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ (by simpa using hlim)
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
    rw [zero_add, abs_zero, zero_pow (by omega : d ≠ 0), sub_zero, smul_eq_mul,
      norm_mul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_abs]
    have hd1 : d = (d - 1) + 1 := by omega
    calc |t|⁻¹ * |t| ^ d = |t|⁻¹ * (|t| ^ (d - 1) * |t|) := by rw [← pow_succ, ← hd1]
      _ = |t| ^ (d - 1) * (|t|⁻¹ * |t|) := by ring
      _ = |t| ^ (d - 1) := by rw [inv_mul_cancel₀ (abs_ne_zero.mpr ht), mul_one]
      _ ≤ |t| ^ (d - 1) := le_rfl
  · have hev : (fun t : ℝ => |t| ^ d) =ᶠ[𝓝 x] fun t : ℝ => t ^ d := by
      filter_upwards [lt_mem_nhds hx] with t ht
      rw [abs_of_pos ht]
    have hder : HasDerivAt (fun t : ℝ => t ^ d) ((d : ℝ) * x ^ (d - 1)) x := hasDerivAt_pow d x
    refine (hder.congr_of_eventuallyEq hev).congr_deriv ?_
    simp only [hx.le, ↓reduceIte, abs_of_pos hx]; ring

/-- Exact second derivative of `x ↦ |x| ^ d` for `d ≥ 3`. -/
private lemma hasDerivAt_sgn_abs_pow {d : ℕ} (hd : 3 ≤ d) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (d : ℝ) * (if 0 ≤ t then (1 : ℝ) else -1) * |t| ^ (d - 1))
      ((d : ℝ) * ((d - 1 : ℕ) : ℝ) * |x| ^ (d - 2)) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun t : ℝ => (d : ℝ) * (if 0 ≤ t then (1 : ℝ) else -1) * |t| ^ (d - 1)) =ᶠ[𝓝 x]
        fun t : ℝ => -((d : ℝ) * (-t) ^ (d - 1)) := by
      filter_upwards [gt_mem_nhds hx] with t ht
      simp only [not_le_of_gt ht, ↓reduceIte, abs_of_neg ht]; ring
    have hder : HasDerivAt (fun t : ℝ => -((d : ℝ) * (-t) ^ (d - 1)))
        (-((d : ℝ) * (((d - 1 : ℕ) : ℝ) * (-x) ^ (d - 1 - 1) * (-1)))) x :=
      (((hasDerivAt_pow (d - 1) (-x)).comp x (hasDerivAt_neg x)).const_mul (d : ℝ)).neg
    refine (hder.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_neg hx, show d - 1 - 1 = d - 2 by omega]; ring
  · have hzero : (d : ℝ) * ((d - 1 : ℕ) : ℝ) * |(0 : ℝ)| ^ (d - 2) = 0 := by
      rw [abs_zero, zero_pow (by omega : d - 2 ≠ 0), mul_zero]
    rw [hzero, hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Tendsto (fun t : ℝ => (d : ℝ) * |t| ^ (d - 2)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => (d : ℝ) * |t| ^ (d - 2)) (𝓝 (0 : ℝ)) (𝓝 ((d : ℝ) * |(0 : ℝ)| ^ (d - 2))) :=
        (continuous_const.mul (continuous_abs.pow (d - 2))).continuousAt.tendsto
      rw [abs_zero, zero_pow (by omega : d - 2 ≠ 0), mul_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ (by simpa using hlim)
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
    rw [zero_add, abs_zero, zero_pow (by omega : d - 1 ≠ 0), mul_zero, sub_zero, smul_eq_mul,
      norm_mul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d),
      show |(if (0 : ℝ) ≤ t then (1 : ℝ) else -1)| = 1 by split_ifs <;> norm_num,
      mul_one, abs_pow, abs_abs]
    have hd2 : d - 1 = (d - 2) + 1 := by omega
    calc |t|⁻¹ * ((d : ℝ) * |t| ^ (d - 1))
        = |t|⁻¹ * ((d : ℝ) * (|t| ^ (d - 2) * |t|)) := by rw [← pow_succ, ← hd2]
      _ = (d : ℝ) * |t| ^ (d - 2) * (|t|⁻¹ * |t|) := by ring
      _ = (d : ℝ) * |t| ^ (d - 2) := by rw [inv_mul_cancel₀ (abs_ne_zero.mpr ht), mul_one]
      _ ≤ (d : ℝ) * |t| ^ (d - 2) := le_rfl
  · have hev : (fun t : ℝ => (d : ℝ) * (if 0 ≤ t then (1 : ℝ) else -1) * |t| ^ (d - 1)) =ᶠ[𝓝 x]
        fun t : ℝ => (d : ℝ) * t ^ (d - 1) := by
      filter_upwards [lt_mem_nhds hx] with t ht
      simp only [ht.le, ↓reduceIte, abs_of_pos ht]; ring
    have hder : HasDerivAt (fun t : ℝ => (d : ℝ) * t ^ (d - 1))
        ((d : ℝ) * (((d - 1 : ℕ) : ℝ) * x ^ (d - 1 - 1))) x :=
      (hasDerivAt_pow (d - 1) x).const_mul (d : ℝ)
    refine (hder.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos hx, show d - 1 - 1 = d - 2 by omega]; ring

theorem contDiff_abs_pow_two {d : ℕ} (hd : 3 ≤ d) : ContDiff ℝ 2 (fun x : ℝ => |x| ^ d) := by
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x => (hasDerivAt_abs_pow (by omega) x).differentiableAt, fun h => by simp at h, ?_⟩
  have hderiv_eq : deriv (fun x : ℝ => |x| ^ d) =
      fun x : ℝ => (d : ℝ) * (if 0 ≤ x then (1 : ℝ) else -1) * |x| ^ (d - 1) :=
    funext fun x => (hasDerivAt_abs_pow (by omega) x).deriv
  rw [hderiv_eq, contDiff_one_iff_deriv]
  refine ⟨fun x => (hasDerivAt_sgn_abs_pow hd x).differentiableAt, ?_⟩
  have hderiv2_eq : deriv (fun x : ℝ => (d : ℝ) * (if 0 ≤ x then (1 : ℝ) else -1) * |x| ^ (d - 1)) =
      fun x : ℝ => (d : ℝ) * ((d - 1 : ℕ) : ℝ) * |x| ^ (d - 2) :=
    funext fun x => (hasDerivAt_sgn_abs_pow hd x).deriv
  rw [hderiv2_eq]
  exact continuous_const.mul (continuous_abs.pow (d - 2))

theorem contDiff_evenPowExp {d j : ℕ} (hd : 3 ≤ d) (s : ℝ) :
    ContDiff ℝ 2 (evenPowExp d j s) := by
  let g : ℝ → ℂ := fun u => (u : ℂ) ^ j * Complex.exp (-(s : ℂ) * (u : ℂ))
  have hg : ContDiff ℝ 2 g := by
    have h1 : ContDiff ℝ 2 (fun u : ℝ => (u : ℂ)) := Complex.ofRealCLM.contDiff
    have h2 : ContDiff ℝ 2 (fun u : ℝ => (u : ℂ) ^ j) := h1.pow j
    have h3 : ContDiff ℝ 2 (fun u : ℝ => Complex.exp (-(s : ℂ) * (u : ℂ))) :=
      Complex.contDiff_exp.comp (contDiff_const.mul h1)
    exact h2.mul h3
  exact hg.comp (contDiff_abs_pow_two hd)

/-!
## Section 2: Super-Exponential Decay, Integrability of Derivatives, & Quadratic Fourier Decay
-/

private lemma norm_evenPowExp_eq (d j : ℕ) (s x : ℝ) :
    ‖evenPowExp d j s x‖ = absPowExpReal d (d * j) s x := by
  unfold evenPowExp absPowExpReal
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (abs_nonneg x) d),
    ← pow_mul, Complex.norm_exp,
    show (-(s : ℂ) * ((|x| ^ d : ℝ) : ℂ)).re = -s * |x| ^ d by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]]

private lemma integrable_absPowExpReal {d k : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) :
    Integrable (absPowExpReal d k s) := by
  have hcont : Continuous (absPowExpReal d k s) :=
    (continuous_abs.pow k).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_abs.pow d)))
  have hexp_int : Integrable (fun x : ℝ => Real.exp (-(s / 2) * |x|)) := by
    have h1 : IntegrableOn (fun x : ℝ => Real.exp (-(s / 2) * x)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    have hpos : IntegrableOn (fun x : ℝ => Real.exp (-(s / 2) * |x|)) (Ioi 0) :=
      h1.congr_fun (fun x hx => by rw [abs_of_pos hx]) measurableSet_Ioi
    have hneg : IntegrableOn (fun x : ℝ => Real.exp (-(s / 2) * |x|)) (Iic 0) := by
      have hcomp := (integrableOn_exp_mul_Iic (by linarith : 0 < s / 2) 0)
      refine hcomp.congr_fun (fun x hx => ?_) measurableSet_Iic
      rw [abs_of_nonpos hx]; ring_nf
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hneg.union hpos
  have hdom : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, ‖absPowExpReal d k s x‖ ≤ C * Real.exp (-(s / 2) * |x|) := by
    have htend : Tendsto (fun r : ℝ => r ^ k * Real.exp (-(s / 2) * r)) atTop (𝓝 0) := by
      have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
      have hcomp := h.comp (tendsto_id.const_mul_atTop (half_pos hs))
      have hrew : (fun r : ℝ => r ^ k * Real.exp (-(s / 2) * r)) =
          fun r : ℝ => (s / 2)⁻¹ ^ k * ((s / 2 * r) ^ k * Real.exp (-(s / 2 * r))) := by
        ext r; rw [← mul_assoc, ← mul_pow, ← mul_assoc, inv_mul_cancel₀ (half_pos hs).ne', one_mul]
        congr 2; ring
      rw [hrew]
      simpa using hcomp.const_mul ((s / 2)⁻¹ ^ k)
    obtain ⟨R, hR⟩ := (htend.eventually (Metric.ball_mem_nhds 0 zero_lt_one)).exists_forall_of_atTop
    let R₁ := max R 1
    let M := R₁ ^ k * Real.exp ((s / 2) * R₁) + 1
    refine ⟨M, by positivity, fun x => ?_⟩
    unfold absPowExpReal
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg x) k) (Real.exp_pos _).le)]
    by_cases hx : |x| ≤ R₁
    · have h1 : |x| ^ k ≤ R₁ ^ k := pow_le_pow_left₀ (abs_nonneg x) hx k
      have h2 : Real.exp (-s * |x| ^ d) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [pow_nonneg (abs_nonneg x) d])
      have h3 : Real.exp (-(s / 2) * R₁) ≤ Real.exp (-(s / 2) * |x|) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have h4 : 1 ≤ Real.exp ((s / 2) * R₁) * Real.exp (-(s / 2) * |x|) := by
        calc (1 : ℝ) = Real.exp ((s / 2) * R₁) * Real.exp (-(s / 2) * R₁) := by
              rw [← Real.exp_add]; simp
          _ ≤ Real.exp ((s / 2) * R₁) * Real.exp (-(s / 2) * |x|) :=
              mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
      calc |x| ^ k * Real.exp (-s * |x| ^ d)
          ≤ R₁ ^ k * 1 := mul_le_mul h1 h2 (Real.exp_pos _).le (pow_nonneg (by positivity) k)
        _ ≤ R₁ ^ k * (Real.exp ((s / 2) * R₁) * Real.exp (-(s / 2) * |x|)) :=
            mul_le_mul_of_nonneg_left h4 (pow_nonneg (by positivity) k)
        _ = (R₁ ^ k * Real.exp ((s / 2) * R₁)) * Real.exp (-(s / 2) * |x|) := by ring
        _ ≤ M * Real.exp (-(s / 2) * |x|) := by
            gcongr; dsimp [M]; linarith
    · push Not at hx
      have h1le : (1 : ℝ) ≤ |x| := le_trans (le_max_right R 1) hx.le
      have hpow_ge : |x| ≤ |x| ^ d := by
        calc |x| = |x| ^ 1 := (pow_one _).symm
          _ ≤ |x| ^ d := pow_le_pow_right₀ h1le hd
      have hR_le : R ≤ |x| := le_trans (le_max_left R 1) hx.le
      have hlt1 : |x| ^ k * Real.exp (-(s / 2) * |x|) < 1 := by
        have hb := hR |x| hR_le
        rw [dist_zero_right, Real.norm_of_nonneg
          (mul_nonneg (pow_nonneg (abs_nonneg x) k) (Real.exp_pos _).le)] at hb
        exact hb
      have hexp_split : Real.exp (-s * |x| ^ d) ≤ Real.exp (-(s / 2) * |x|) * Real.exp (-(s / 2) * |x|) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith)
      calc |x| ^ k * Real.exp (-s * |x| ^ d)
          ≤ |x| ^ k * (Real.exp (-(s / 2) * |x|) * Real.exp (-(s / 2) * |x|)) :=
            mul_le_mul_of_nonneg_left hexp_split (pow_nonneg (abs_nonneg x) k)
        _ = (|x| ^ k * Real.exp (-(s / 2) * |x|)) * Real.exp (-(s / 2) * |x|) := by ring
        _ ≤ 1 * Real.exp (-(s / 2) * |x|) := mul_le_mul_of_nonneg_right hlt1.le (Real.exp_pos _).le
        _ ≤ M * Real.exp (-(s / 2) * |x|) := by
            gcongr; dsimp [M]; linarith [mul_nonneg (pow_nonneg (le_trans zero_le_one (le_max_right R 1)) k) (Real.exp_pos ((s / 2) * R₁)).le]
  rcases hdom with ⟨C, _, hC⟩
  exact (hexp_int.const_mul C).mono' hcont.aestronglyMeasurable (ae_of_all _ hC)

private lemma evenPowExp_isBigO_cocompact {d j : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) :
    evenPowExp d j s =O[cocompact ℝ] fun x : ℝ => |x| ^ (-(2 : ℝ)) := by
  have htend : Tendsto (fun r : ℝ => r ^ (d * j + 2) * Real.exp (-s * r)) atTop (𝓝 0) := by
    have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (d * j + 2)
    have hcomp := h.comp (tendsto_id.const_mul_atTop hs)
    have hrew : (fun r : ℝ => r ^ (d * j + 2) * Real.exp (-s * r)) =
        fun r : ℝ => s⁻¹ ^ (d * j + 2) * ((s * r) ^ (d * j + 2) * Real.exp (-(s * r))) := by
      ext r; rw [← mul_assoc, ← mul_pow, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
      congr 2; ring
    rw [hrew]
    simpa using hcomp.const_mul (s⁻¹ ^ (d * j + 2))
  obtain ⟨R, hR⟩ := (htend.eventually (Metric.ball_mem_nhds 0 zero_lt_one)).exists_forall_of_atTop
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  rw [cocompact_eq_atBot_atTop, eventually_sup]
  have hmain : ∀ x : ℝ, max R 1 ≤ |x| → ‖evenPowExp d j s x‖ ≤ 1 * ‖|x| ^ (-(2 : ℝ))‖ := by
    intro x hx
    have h1le : (1 : ℝ) ≤ |x| := le_trans (le_max_right R 1) hx
    have hpos : (0 : ℝ) < |x| := lt_of_lt_of_le zero_lt_one h1le
    have hpow_ge : |x| ≤ |x| ^ d := by
      calc |x| = |x| ^ 1 := (pow_one _).symm
        _ ≤ |x| ^ d := pow_le_pow_right₀ h1le hd
    have hlt1 : |x| ^ (d * j + 2) * Real.exp (-s * |x|) ≤ 1 := by
      have hb := hR |x| (le_trans (le_max_left R 1) hx)
      rw [dist_zero_right, Real.norm_of_nonneg
        (mul_nonneg (pow_nonneg (abs_nonneg x) _) (Real.exp_pos _).le)] at hb
      exact hb.le
    rw [norm_evenPowExp_eq, absPowExpReal, one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _),
      show |x| ^ (-(2 : ℝ)) = (|x| ^ (2 : ℕ))⁻¹ by
        rw [Real.rpow_neg (abs_nonneg x), Real.rpow_two],
      ← one_div, le_div_iff₀ (pow_pos hpos 2), mul_comm]
    calc |x| ^ 2 * (|x| ^ (d * j) * Real.exp (-s * |x| ^ d))
        = |x| ^ (d * j + 2) * Real.exp (-s * |x| ^ d) := by rw [pow_add]; ring
      _ ≤ |x| ^ (d * j + 2) * Real.exp (-s * |x|) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (pow_nonneg (abs_nonneg x) _)
      _ ≤ 1 := hlt1
  constructor
  · filter_upwards [Iic_mem_atBot (-(max R 1))] with x hx
    have hx' : x ≤ -(max R 1) := hx
    exact hmain x (by rw [abs_of_nonpos (by linarith [le_max_right R 1])]; linarith)
  · filter_upwards [Ici_mem_atTop (max R 1)] with x hx
    have hx' : max R 1 ≤ x := hx
    exact hmain x (by rw [abs_of_nonneg (le_trans (by positivity) hx')]; exact hx')

private def powExpG (j : ℕ) (s : ℝ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ j * Complex.exp (-(s : ℂ) * (t : ℂ))

private def powExpG' (j : ℕ) (s : ℝ) (t : ℝ) : ℂ :=
  ((j : ℂ) * (t : ℂ) ^ (j - 1) - (s : ℂ) * (t : ℂ) ^ j) * Complex.exp (-(s : ℂ) * (t : ℂ))

private def powExpG'' (j : ℕ) (s : ℝ) (t : ℝ) : ℂ :=
  (((j : ℂ) * ((j - 1 : ℕ) : ℂ) * (t : ℂ) ^ (j - 2) -
      2 * (s : ℂ) * (j : ℂ) * (t : ℂ) ^ (j - 1)) +
    (s : ℂ) ^ 2 * (t : ℂ) ^ j) * Complex.exp (-(s : ℂ) * (t : ℂ))

private lemma hasDerivAt_powExpG (j : ℕ) (s t : ℝ) :
    HasDerivAt (powExpG j s) (powExpG' j s t) t := by
  have h1 : HasDerivAt (fun r : ℝ => (r : ℂ) ^ j) ((j : ℂ) * (t : ℂ) ^ (j - 1)) t := by
    simpa using (hasDerivAt_pow j (t : ℂ)).comp_ofReal
  have h2 : HasDerivAt (fun r : ℝ => Complex.exp (-(s : ℂ) * (r : ℂ)))
      (Complex.exp (-(s : ℂ) * (t : ℂ)) * (-(s : ℂ))) t := by
    have hc : HasDerivAt (fun r : ℝ => -(s : ℂ) * (r : ℂ)) (-(s : ℂ)) t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-(s : ℂ)))
    exact hc.cexp
  refine (h1.mul h2).congr_deriv ?_
  unfold powExpG'; ring

private lemma hasDerivAt_powExpG' (j : ℕ) (s t : ℝ) :
    HasDerivAt (powExpG' j s) (powExpG'' j s t) t := by
  have hp1 : HasDerivAt (fun r : ℝ => (j : ℂ) * (r : ℂ) ^ (j - 1))
      ((j : ℂ) * (((j - 1 : ℕ) : ℂ) * (t : ℂ) ^ (j - 1 - 1))) t := by
    simpa using ((hasDerivAt_pow (j - 1) (t : ℂ)).comp_ofReal).const_mul (j : ℂ)
  have hp2 : HasDerivAt (fun r : ℝ => (s : ℂ) * (r : ℂ) ^ j)
      ((s : ℂ) * ((j : ℂ) * (t : ℂ) ^ (j - 1))) t := by
    simpa using ((hasDerivAt_pow j (t : ℂ)).comp_ofReal).const_mul (s : ℂ)
  have h2 : HasDerivAt (fun r : ℝ => Complex.exp (-(s : ℂ) * (r : ℂ)))
      (Complex.exp (-(s : ℂ) * (t : ℂ)) * (-(s : ℂ))) t := by
    have hc : HasDerivAt (fun r : ℝ => -(s : ℂ) * (r : ℂ)) (-(s : ℂ)) t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-(s : ℂ)))
    exact hc.cexp
  refine ((hp1.sub hp2).mul h2).congr_deriv ?_
  dsimp only [Pi.sub_apply]
  unfold powExpG''
  have hsub : j - 1 - 1 = j - 2 := by omega
  rw [hsub]; ring

private lemma deriv_evenPowExp_eq {d j : ℕ} (hd : 3 ≤ d) (s : ℝ) :
    deriv (evenPowExp d j s) =
      (fun x : ℝ => ((d : ℝ) * (if 0 ≤ x then (1 : ℝ) else -1) * |x| ^ (d - 1)) •
        powExpG' j s (|x| ^ d)) := by
  have hd2 : 2 ≤ d := by omega
  have heq : evenPowExp d j s = powExpG j s ∘ (fun t : ℝ => |t| ^ d) := rfl
  rw [heq]
  refine funext fun x => ?_
  exact (HasDerivAt.scomp x (hasDerivAt_powExpG j s (|x| ^ d)) (hasDerivAt_abs_pow hd2 x)).deriv

private lemma deriv2_evenPowExp_eq {d j : ℕ} (hd : 3 ≤ d) (s : ℝ) :
    deriv (deriv (evenPowExp d j s)) =
      (fun x : ℝ =>
        ((d : ℝ) * ((d - 1 : ℕ) : ℝ) * |x| ^ (d - 2)) • powExpG' j s (|x| ^ d) +
        ((d : ℝ) * (if 0 ≤ x then (1 : ℝ) else -1) * |x| ^ (d - 1)) •
          (((d : ℝ) * (if 0 ≤ x then (1 : ℝ) else -1) * |x| ^ (d - 1)) • powExpG'' j s (|x| ^ d))) := by
  have hd2 : 2 ≤ d := by omega
  have hfun : (fun x : ℝ => ((d : ℝ) * (if 0 ≤ x then (1 : ℝ) else -1) * |x| ^ (d - 1)) •
      powExpG' j s (|x| ^ d)) =
      (fun t : ℝ => (d : ℝ) * (if 0 ≤ t then (1 : ℝ) else -1) * |t| ^ (d - 1)) •
        (powExpG' j s ∘ fun t : ℝ => |t| ^ d) := rfl
  rw [deriv_evenPowExp_eq hd s, hfun]
  refine funext fun x => ?_
  have hcomp : HasDerivAt (powExpG' j s ∘ fun t : ℝ => |t| ^ d)
      (((d : ℝ) * (if 0 ≤ x then (1 : ℝ) else -1) * |x| ^ (d - 1)) • powExpG'' j s (|x| ^ d)) x :=
    HasDerivAt.scomp x (hasDerivAt_powExpG' j s (|x| ^ d)) (hasDerivAt_abs_pow hd2 x)
  exact (((hasDerivAt_sgn_abs_pow hd x).smul hcomp).congr_deriv (add_comm _ _)).deriv

private lemma norm_powExpG'_le (d j : ℕ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    ‖powExpG' j s (|x| ^ d)‖ ≤
      ((j : ℝ) + s) * (absPowExpReal d (d * (j - 1)) s x + absPowExpReal d (d * j) s x) := by
  unfold powExpG'
  have hexp : ‖Complex.exp (-(s : ℂ) * ((|x| ^ d : ℝ) : ℂ))‖ = Real.exp (-s * |x| ^ d) := by
    rw [Complex.norm_exp, show (-(s : ℂ) * ((|x| ^ d : ℝ) : ℂ)).re = -s * |x| ^ d by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]]
  rw [norm_mul, hexp]
  have htri : ‖(j : ℂ) * ((|x| ^ d : ℝ) : ℂ) ^ (j - 1) - (s : ℂ) * ((|x| ^ d : ℝ) : ℂ) ^ j‖ ≤
      (j : ℝ) * |x| ^ (d * (j - 1)) + s * |x| ^ (d * j) := by
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg hs.le, Real.norm_of_nonneg (pow_nonneg (abs_nonneg x) d), ← pow_mul]
    exact le_rfl
  have hle_in : (j : ℝ) * |x| ^ (d * (j - 1)) + s * |x| ^ (d * j) ≤
      ((j : ℝ) + s) * (|x| ^ (d * (j - 1)) + |x| ^ (d * j)) := by
    nlinarith [pow_nonneg (abs_nonneg x) (d * (j - 1)), pow_nonneg (abs_nonneg x) (d * j),
      Nat.cast_nonneg (α := ℝ) j, hs.le]
  calc _ ≤ ((j : ℝ) + s) * (|x| ^ (d * (j - 1)) + |x| ^ (d * j)) * Real.exp (-s * |x| ^ d) :=
        mul_le_mul_of_nonneg_right (htri.trans hle_in) (Real.exp_pos _).le
    _ = ((j : ℝ) + s) * (absPowExpReal d (d * (j - 1)) s x + absPowExpReal d (d * j) s x) := by
        unfold absPowExpReal; ring

private lemma norm_powExpG''_le (d j : ℕ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    ‖powExpG'' j s (|x| ^ d)‖ ≤
      ((j : ℝ) * ((j - 1 : ℕ) : ℝ) + 2 * s * (j : ℝ) + s ^ 2) *
        (absPowExpReal d (d * (j - 2)) s x + absPowExpReal d (d * (j - 1)) s x +
          absPowExpReal d (d * j) s x) := by
  unfold powExpG''
  have hexp : ‖Complex.exp (-(s : ℂ) * ((|x| ^ d : ℝ) : ℂ))‖ = Real.exp (-s * |x| ^ d) := by
    rw [Complex.norm_exp, show (-(s : ℂ) * ((|x| ^ d : ℝ) : ℂ)).re = -s * |x| ^ d by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]]
  rw [norm_mul, hexp]
  have htri : ‖((j : ℂ) * ((j - 1 : ℕ) : ℂ) * ((|x| ^ d : ℝ) : ℂ) ^ (j - 2) -
        2 * (s : ℂ) * (j : ℂ) * ((|x| ^ d : ℝ) : ℂ) ^ (j - 1)) + (s : ℂ) ^ 2 * ((|x| ^ d : ℝ) : ℂ) ^ j‖ ≤
      (j : ℝ) * ((j - 1 : ℕ) : ℝ) * |x| ^ (d * (j - 2)) +
        2 * s * (j : ℝ) * |x| ^ (d * (j - 1)) + s ^ 2 * |x| ^ (d * j) := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_)
    · simp only [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real, Complex.norm_ofNat,
        Real.norm_of_nonneg hs.le, Real.norm_of_nonneg (pow_nonneg (abs_nonneg x) d), ← pow_mul]
      exact le_rfl
    · simp only [norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hs.le, Real.norm_of_nonneg (pow_nonneg (abs_nonneg x) d), ← pow_mul]
      exact le_rfl
  have hle_in : (j : ℝ) * ((j - 1 : ℕ) : ℝ) * |x| ^ (d * (j - 2)) +
        2 * s * (j : ℝ) * |x| ^ (d * (j - 1)) + s ^ 2 * |x| ^ (d * j) ≤
      ((j : ℝ) * ((j - 1 : ℕ) : ℝ) + 2 * s * (j : ℝ) + s ^ 2) *
        (|x| ^ (d * (j - 2)) + |x| ^ (d * (j - 1)) + |x| ^ (d * j)) := by
    have h1 : 0 ≤ (j : ℝ) * ((j - 1 : ℕ) : ℝ) := by positivity
    have h2 : 0 ≤ 2 * s * (j : ℝ) := by positivity
    have h3 : 0 ≤ s ^ 2 := by positivity
    have hp0 := pow_nonneg (abs_nonneg x) (d * (j - 2))
    have hp1 := pow_nonneg (abs_nonneg x) (d * (j - 1))
    have hp2 := pow_nonneg (abs_nonneg x) (d * j)
    nlinarith
  calc _ ≤ ((j : ℝ) * ((j - 1 : ℕ) : ℝ) + 2 * s * (j : ℝ) + s ^ 2) *
          (|x| ^ (d * (j - 2)) + |x| ^ (d * (j - 1)) + |x| ^ (d * j)) * Real.exp (-s * |x| ^ d) :=
        mul_le_mul_of_nonneg_right (htri.trans hle_in) (Real.exp_pos _).le
    _ = ((j : ℝ) * ((j - 1 : ℕ) : ℝ) + 2 * s * (j : ℝ) + s ^ 2) *
          (absPowExpReal d (d * (j - 2)) s x + absPowExpReal d (d * (j - 1)) s x +
            absPowExpReal d (d * j) s x) := by
        unfold absPowExpReal; ring

private lemma integrable_iteratedDeriv_evenPowExp {d j : ℕ} (hd : 3 ≤ d) {s : ℝ} (hs : 0 < s) :
    ∀ k ≤ 2, Integrable (iteratedDeriv k (evenPowExp d j s)) := by
  have hd1_eq := deriv_evenPowExp_eq (j := j) hd s
  have hd2_eq := deriv2_evenPowExp_eq (j := j) hd s
  have hterm_int : ∀ m : ℕ, Integrable (fun x : ℝ => absPowExpReal d m s x) :=
    fun m => integrable_absPowExpReal (by omega) hs
  have hlist_int : ∀ ms : List ℕ, Integrable (fun x : ℝ => (ms.map (fun m => absPowExpReal d m s x)).sum) := by
    intro ms
    induction ms with
    | nil => simp
    | cons m tl ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (hterm_int m).add ih
  have hint_of_bound : ∀ (φ : ℝ → ℂ), Continuous φ →
      (∃ C : ℝ, ∃ ms : List ℕ, ∀ x : ℝ, ‖φ x‖ ≤ C * (ms.map (fun m => absPowExpReal d m s x)).sum) →
      Integrable φ := fun φ hφ ⟨C, ms, hbd⟩ =>
    ((hlist_int ms).const_mul C).mono' hφ.aestronglyMeasurable (ae_of_all _ hbd)
  have hu'_norm : ∀ x : ℝ, ‖(d : ℝ) * (if 0 ≤ x then (1 : ℝ) else -1) * |x| ^ (d - 1)‖ = (d : ℝ) * |x| ^ (d - 1) := fun x => by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d),
      show |(if (0 : ℝ) ≤ x then (1 : ℝ) else -1)| = 1 by split_ifs <;> norm_num,
      mul_one, abs_pow, abs_abs]
  have hu''_norm : ∀ x : ℝ, ‖(d : ℝ) * ((d - 1 : ℕ) : ℝ) * |x| ^ (d - 2)‖ = (d : ℝ) * ((d - 1 : ℕ) : ℝ) * |x| ^ (d - 2) := fun x => by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (d - 1)), abs_pow, abs_abs]
  intro k hk
  interval_cases k
  · simp only [iteratedDeriv_zero]
    exact (hterm_int (d * j)).mono' (contDiff_evenPowExp (j := j) hd s).continuous.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [norm_evenPowExp_eq])
  · rw [iteratedDeriv_one, hd1_eq]
    refine hint_of_bound _ (((contDiff_evenPowExp (j := j) hd s).continuous_deriv (by norm_num)).congr fun x =>
      congrFun hd1_eq x) ⟨(d : ℝ) * ((j : ℝ) + s), [d - 1 + d * (j - 1), d - 1 + d * j], fun x => ?_⟩
    rw [norm_smul, hu'_norm]
    have hmul := mul_le_mul_of_nonneg_left (norm_powExpG'_le d j hs x) (by positivity : 0 ≤ (d : ℝ) * |x| ^ (d - 1))
    refine hmul.trans (le_of_eq ?_)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, absPowExpReal, pow_add]
    ring
  · rw [iteratedDeriv_succ, iteratedDeriv_one, hd2_eq]
    have hcont2 : Continuous (fun x : ℝ =>
        ((d : ℝ) * ((d - 1 : ℕ) : ℝ) * |x| ^ (d - 2)) • powExpG' j s (|x| ^ d) +
        ((d : ℝ) * (if 0 ≤ x then (1 : ℝ) else -1) * |x| ^ (d - 1)) •
          (((d : ℝ) * (if 0 ≤ x then (1 : ℝ) else -1) * |x| ^ (d - 1)) • powExpG'' j s (|x| ^ d))) := by
      have hc := (((contDiff_evenPowExp (j := j) hd s).deriv' (n := 1)).continuous_deriv (by norm_num))
      exact hc.congr fun x => congrFun hd2_eq x
    let C1 := (d : ℝ) * ((d - 1 : ℕ) : ℝ) * ((j : ℝ) + s)
    let C2 := (d : ℝ) ^ 2 * ((j : ℝ) * ((j - 1 : ℕ) : ℝ) + 2 * s * (j : ℝ) + s ^ 2)
    refine hint_of_bound _ hcont2 ⟨C1 + C2,
      [d - 2 + d * (j - 1), d - 2 + d * j,
        2 * (d - 1) + d * (j - 2), 2 * (d - 1) + d * (j - 1), 2 * (d - 1) + d * j], fun x => ?_⟩
    have hb1 : ‖((d : ℝ) * ((d - 1 : ℕ) : ℝ) * |x| ^ (d - 2)) • powExpG' j s (|x| ^ d)‖ ≤
        C1 * (absPowExpReal d (d - 2 + d * (j - 1)) s x + absPowExpReal d (d - 2 + d * j) s x) := by
      rw [norm_smul, hu''_norm]
      refine (mul_le_mul_of_nonneg_left (norm_powExpG'_le d j hs x) (by positivity)).trans (le_of_eq ?_)
      dsimp [C1]; unfold absPowExpReal; simp only [pow_add]; ring
    have hb2 : ‖((d : ℝ) * (if 0 ≤ x then (1 : ℝ) else -1) * |x| ^ (d - 1)) •
          (((d : ℝ) * (if 0 ≤ x then (1 : ℝ) else -1) * |x| ^ (d - 1)) • powExpG'' j s (|x| ^ d))‖ ≤
        C2 * (absPowExpReal d (2 * (d - 1) + d * (j - 2)) s x +
          absPowExpReal d (2 * (d - 1) + d * (j - 1)) s x +
          absPowExpReal d (2 * (d - 1) + d * j) s x) := by
      rw [norm_smul, norm_smul, hu'_norm]
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (norm_powExpG''_le d j hs x) (by positivity : 0 ≤ (d : ℝ) * |x| ^ (d - 1)))
        (by positivity : 0 ≤ (d : ℝ) * |x| ^ (d - 1))
      refine hmul.trans (le_of_eq ?_)
      dsimp [C2]; unfold absPowExpReal
      rw [show 2 * (d - 1) = (d - 1) + (d - 1) by omega]
      simp only [pow_add]; ring
    refine (norm_add_le _ _).trans ((add_le_add hb1 hb2).trans ?_)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hnn : ∀ m, 0 ≤ absPowExpReal d m s x := fun m =>
      mul_nonneg (pow_nonneg (abs_nonneg x) m) (Real.exp_pos _).le
    have hC1 : 0 ≤ C1 := by dsimp [C1]; positivity
    have hC2 : 0 ≤ C2 := by dsimp [C2]; positivity
    nlinarith [hnn (d - 2 + d * (j - 1)), hnn (d - 2 + d * j),
      hnn (2 * (d - 1) + d * (j - 2)), hnn (2 * (d - 1) + d * (j - 1)), hnn (2 * (d - 1) + d * j)]

theorem fourier_evenPowExp_isBigO_cocompact {d j : ℕ} (hd : 3 ≤ d) {s : ℝ} (hs : 0 < s) :
    𝓕 (evenPowExp d j s) =O[cocompact ℝ] fun u : ℝ => |u| ^ (-(2 : ℝ)) := by
  let C := (∫ v : ℝ, ‖evenPowExp d j s v‖) +
    (4 * Real.pi ^ 2)⁻¹ * ∫ v : ℝ, ‖iteratedDeriv 2 (evenPowExp d j s) v‖
  rw [Asymptotics.isBigO_iff]
  refine ⟨max C 0, ?_⟩
  rw [cocompact_eq_atBot_atTop, eventually_sup]
  have hmain : ∀ u : ℝ, 1 ≤ |u| → ‖𝓕 (evenPowExp d j s) u‖ ≤ max C 0 * ‖|u| ^ (-(2 : ℝ))‖ := by
    intro u hu
    have hpos : (0 : ℝ) < |u| := lt_of_lt_of_le zero_lt_one hu
    have hsq : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
    have hbound := Real.one_add_sq_mul_norm_fourier_le (contDiff_evenPowExp (j := j) hd s)
      (integrable_iteratedDeriv_evenPowExp (j := j) hd hs) u
    have hle1 : |u| ^ 2 * ‖𝓕 (evenPowExp d j s) u‖ ≤ max C 0 := by
      calc |u| ^ 2 * ‖𝓕 (evenPowExp d j s) u‖
          ≤ (1 + u ^ 2) * ‖𝓕 (evenPowExp d j s) u‖ := by
            rw [hsq]; nlinarith [norm_nonneg (𝓕 (evenPowExp d j s) u)]
        _ ≤ C := hbound
        _ ≤ max C 0 := le_max_left _ _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg u) _),
      show |u| ^ (-(2 : ℝ)) = (|u| ^ (2 : ℕ))⁻¹ by
        rw [Real.rpow_neg (abs_nonneg u), Real.rpow_two],
      ← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos 2), mul_comm]
    exact hle1
  constructor
  · filter_upwards [Iic_mem_atBot (-1 : ℝ)] with u hu
    have hu' : u ≤ -1 := hu
    exact hmain u (by rw [abs_of_nonpos (by linarith)]; linarith)
  · filter_upwards [Ici_mem_atTop (1 : ℝ)] with u hu
    have hu' : 1 ≤ u := hu
    exact hmain u (by rw [abs_of_nonneg (by linarith)]; exact hu')

theorem summable_fourier_evenPowExp_int {d j : ℕ} (hd : 3 ≤ d) {s : ℝ} (hs : 0 < s) :
    Summable (fun m : ℤ => 𝓕 (evenPowExp d j s) (m : ℝ)) :=
  summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
    ((fourier_evenPowExp_isBigO_cocompact hd hs).comp_tendsto Int.tendsto_coe_cofinite)

/-!
## Section 3: Exact Poisson Summation for `chowlaFJet d j s`, Zero Mode, & Mode Rescaling
-/

private lemma evenPowExp_even (d j : ℕ) (s x : ℝ) :
    evenPowExp d j s (-x) = evenPowExp d j s x := by
  simp [evenPowExp]

private lemma fourier_evenPowExp_even (d j : ℕ) (s w : ℝ) :
    𝓕 (evenPowExp d j s) (-w) = 𝓕 (evenPowExp d j s) w := by
  rw [← Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_comp_neg]
  exact congrFun (congrArg 𝓕 (funext (evenPowExp_even d j s))) w

/-- Exact unified Poisson summation formula for `chowlaFJet d j (s : ℂ)` (`d ≥ 3`, `j ≥ 0`, `s > 0`). -/
theorem chowlaFJet_poisson_fourier {d j : ℕ} (hd : 3 ≤ d) {s : ℝ} (hs : 0 < s) :
    chowlaFJet d j (s : ℂ) =
      -(if j = 0 then (1 / 2 : ℂ) else 0) +
        (1 / 2 : ℂ) * 𝓕 (evenPowExp d j s) 0 +
        ∑' m : ℕ, 𝓕 (evenPowExp d j s) ((m + 1 : ℕ) : ℝ) := by
  have hpois := Real.tsum_eq_tsum_fourier_of_rpow_decay (contDiff_evenPowExp (j := j) hd s).continuous
    one_lt_two (evenPowExp_isBigO_cocompact (j := j) (by omega) hs)
    (fourier_evenPowExp_isBigO_cocompact (j := j) hd hs) 0
  have hfourier0 : ∀ m : ℤ, fourier m ((0 : ℝ) : UnitAddCircle) = 1 := fun m => by
    simp
  simp only [zero_add, hfourier0, mul_one] at hpois
  have hsum_int : Summable (fun n : ℤ => evenPowExp d j s (n : ℝ)) :=
    summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      ((evenPowExp_isBigO_cocompact (by omega) hs).comp_tendsto Int.tendsto_coe_cofinite)
  have heven_lhs : Function.Even (fun n : ℤ => evenPowExp d j s (n : ℝ)) := fun n => by
    simpa [Int.cast_neg] using evenPowExp_even d j s (n : ℝ)
  have heven_rhs : Function.Even (fun m : ℤ => 𝓕 (evenPowExp d j s) (m : ℝ)) := fun m => by
    simpa [Int.cast_neg] using fourier_evenPowExp_even d j s (m : ℝ)
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat heven_lhs hsum_int,
    tsum_int_eq_zero_add_two_mul_tsum_pnat heven_rhs (summable_fourier_evenPowExp_int hd hs)] at hpois
  have h0_lhs : evenPowExp d j s ((0 : ℤ) : ℝ) = if j = 0 then 1 else 0 := by
    unfold evenPowExp
    simp only [Int.cast_zero, abs_zero, zero_pow (by omega : d ≠ 0), Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, mul_one]
    by_cases hj : j = 0 <;> simp [hj]
  have hpnat_lhs : ∑' n : ℕ+, evenPowExp d j s ((n : ℤ) : ℝ) = chowlaFJet d j (s : ℂ) := by
    simp_rw [Int.cast_natCast]
    rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => evenPowExp d j s (n : ℝ))]
    unfold chowlaFJet
    refine tsum_congr fun n => ?_
    unfold evenPowExp
    have hnonneg : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [abs_of_nonneg hnonneg]
    push_cast; ring
  have hpnat_rhs : ∑' m : ℕ+, 𝓕 (evenPowExp d j s) ((m : ℤ) : ℝ) =
      ∑' m : ℕ, 𝓕 (evenPowExp d j s) ((m + 1 : ℕ) : ℝ) := by
    simp_rw [Int.cast_natCast]
    rw [tsum_pnat_eq_tsum_succ (f := fun m : ℕ => 𝓕 (evenPowExp d j s) (m : ℝ))]
  rw [h0_lhs, hpnat_lhs, hpnat_rhs, Int.cast_zero, two_smul, two_smul] at hpois
  have h2 : (2 : ℂ) * chowlaFJet d j (s : ℂ) =
      -(if j = 0 then (1 : ℂ) else 0) + 𝓕 (evenPowExp d j s) 0 +
        (2 : ℂ) * ∑' m : ℕ, 𝓕 (evenPowExp d j s) ((m + 1 : ℕ) : ℝ) := by
    linear_combination hpois
  have hmul := congrArg (fun z : ℂ => (1 / 2 : ℂ) * z) h2
  have hif : (1 / 2 : ℂ) * -(if j = 0 then (1 : ℂ) else 0) = -(if j = 0 then (1 / 2 : ℂ) else 0) := by
    split_ifs <;> ring
  calc chowlaFJet d j (s : ℂ) = (1 / 2 : ℂ) * ((2 : ℂ) * chowlaFJet d j (s : ℂ)) := by ring
    _ = (1 / 2 : ℂ) * (-(if j = 0 then (1 : ℂ) else 0) + 𝓕 (evenPowExp d j s) 0 +
          (2 : ℂ) * ∑' m : ℕ, 𝓕 (evenPowExp d j s) ((m + 1 : ℕ) : ℝ)) := hmul
    _ = (1 / 2 : ℂ) * -(if j = 0 then (1 : ℂ) else 0) +
          (1 / 2 : ℂ) * 𝓕 (evenPowExp d j s) 0 +
          ∑' m : ℕ, 𝓕 (evenPowExp d j s) ((m + 1 : ℕ) : ℝ) := by ring
    _ = _ := by rw [hif]

private lemma integral_Iic_zero_eq_Ioi_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    ∫ x in Iic (0 : ℝ), f x = ∫ x in Ioi (0 : ℝ), f (-x) := by
  rw [MeasureTheory.integral_Iic_eq_integral_Iio,
    ← MeasureTheory.integral_indicator measurableSet_Iio,
    ← MeasureTheory.integral_indicator measurableSet_Ioi,
    ← integral_neg_eq_self (fun x : ℝ => (Iio (0 : ℝ)).indicator f x) volume]
  congr 1; ext x
  by_cases hx : 0 < x
  · rw [Set.indicator_of_mem (Set.mem_Iio.mpr (by linarith)), Set.indicator_of_mem (Set.mem_Ioi.mpr hx)]
  · rw [Set.indicator_of_notMem (show -x ∉ Iio (0 : ℝ) by simp; linarith),
      Set.indicator_of_notMem (show x ∉ Ioi (0 : ℝ) by simp; linarith)]

/-- Exact Gamma evaluation of the zero mode `(1/2) * 𝓕(evenPowExp d j s)(0)`. -/
theorem zeroMode_fourier_eq_gamma {d j : ℕ} (hd : 3 ≤ d) {s : ℝ} (hs : 0 < s) :
    (1 / 2 : ℂ) * 𝓕 (evenPowExp d j s) 0 =
      (((1 / (d : ℝ)) * Real.Gamma ((j : ℝ) + 1 / (d : ℝ)) *
        s ^ (-((j : ℝ) + 1 / (d : ℝ))) : ℝ) : ℂ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hf_int : Integrable (evenPowExp d j s) := by
    simpa [iteratedDeriv_zero] using integrable_iteratedDeriv_evenPowExp hd hs 0 (by omega)
  have hf0 : 𝓕 (evenPowExp d j s) 0 = ∫ x : ℝ, evenPowExp d j s x := by
    rw [Real.fourier_eq']
    simp
  have hsplit : ∫ x : ℝ, evenPowExp d j s x = 2 * ∫ x in Ioi (0 : ℝ), evenPowExp d j s x := by
    have huniv : ∫ x : ℝ, evenPowExp d j s x =
        (∫ x in Iic (0 : ℝ), evenPowExp d j s x) + ∫ x in Ioi (0 : ℝ), evenPowExp d j s x := by
      rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
        setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hf_int.integrableOn hf_int.integrableOn]
    have hneg : ∫ x in Iic (0 : ℝ), evenPowExp d j s x = ∫ x in Ioi (0 : ℝ), evenPowExp d j s x := by
      rw [integral_Iic_zero_eq_Ioi_neg]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ => evenPowExp_even d j s x
    rw [huniv, hneg]; ring
  rw [hf0, hsplit, show (1 / 2 : ℂ) * (2 * ∫ x in Ioi (0 : ℝ), evenPowExp d j s x) =
    ∫ x in Ioi (0 : ℝ), evenPowExp d j s x by ring]
  have hreal_int : ∫ x in Ioi (0 : ℝ), evenPowExp d j s x =
      ((∫ x in Ioi (0 : ℝ), x ^ (d * j) * Real.exp (-s * x ^ d) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    unfold evenPowExp
    rw [abs_of_pos hx, ← Complex.ofReal_pow, ← pow_mul, ← Complex.ofReal_neg,
      ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  rw [hreal_int]
  congr 1
  let a : ℝ := (j : ℝ) + 1 / (d : ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  have hgam := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hs
  have hsub := MeasureTheory.integral_comp_rpow_Ioi_of_pos
    (g := fun y : ℝ => y ^ (a - 1) * Real.exp (-(s * y))) hd_pos
  have hmul_eq : ∫ x in Ioi (0 : ℝ), x ^ (d * j) * Real.exp (-s * x ^ d) =
      (1 / (d : ℝ)) * ∫ x in Ioi (0 : ℝ), ((d : ℝ) * x ^ ((d : ℝ) - 1)) •
        ((x ^ (d : ℝ)) ^ (a - 1) * Real.exp (-(s * x ^ (d : ℝ)))) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [smul_eq_mul, Real.rpow_natCast]
    have hpow_comb : x ^ ((d : ℝ) - 1) * (x ^ d) ^ (a - 1) = x ^ (d * j) := by
      rw [← Real.rpow_natCast x d, ← Real.rpow_mul hx.le, ← Real.rpow_add hx]
      have hexp : ((d : ℝ) - 1) + (d : ℝ) * (a - 1) = ((d * j : ℕ) : ℝ) := by
        dsimp [a]; push_cast; rw [mul_sub, mul_add, mul_one_div_cancel hd_pos.ne']; ring
      rw [hexp, Real.rpow_natCast]
    calc x ^ (d * j) * Real.exp (-s * x ^ d)
        = x ^ (d * j) * Real.exp (-(s * x ^ d)) := by rw [neg_mul]
      _ = (1 / (d : ℝ)) * ((d : ℝ) * (x ^ (d * j) * Real.exp (-(s * x ^ d)))) := by
          rw [← mul_assoc, one_div_mul_cancel hd_pos.ne', one_mul]
      _ = (1 / (d : ℝ)) * ((d : ℝ) * x ^ ((d : ℝ) - 1) *
            ((x ^ d) ^ (a - 1) * Real.exp (-(s * x ^ d)))) := by
          rw [← hpow_comb]; ring
  rw [hmul_eq, hsub, hgam]
  simp_rw [one_div]
  rw [Real.inv_rpow hs.le, Real.rpow_neg hs.le]
  dsimp [a]; ring_nf

private lemma scale_param_pow_eq {d : ℕ} (hd : 3 ≤ d) {s : ℝ} (hs : 0 < s) :
    s * (s ^ (-(1 : ℝ) / ((d : ℝ) - 1))) ^ d = s ^ (-(1 : ℝ) / ((d : ℝ) - 1)) := by
  let p : ℝ := s ^ (-(1 : ℝ) / ((d : ℝ) - 1))
  change s * p ^ d = p
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 2 ≤ d by omega)
  have hdm1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hpow : p ^ (d - 1) = s⁻¹ := by
    dsimp [p]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le, hcast,
      show -(1 : ℝ) / ((d : ℝ) - 1) * ((d : ℝ) - 1) = -1 by rw [div_mul_cancel₀ _ hdm1], Real.rpow_neg_one]
  calc s * p ^ d = s * (p ^ (d - 1) * p) := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
    _ = (s * p ^ (d - 1)) * p := by ring
    _ = (s * s⁻¹) * p := by rw [hpow]
    _ = p := by rw [mul_inv_cancel₀ hs.ne', one_mul]

private lemma rescaled_phase_exponent {d m : ℕ} (hd : 3 ≤ d) {s p a : ℝ}
    (hps : s * p ^ d = p) (ha_pow : a ^ (d - 1) = 2 * Real.pi * (m : ℝ)) (ε : ℤ) (y : ℝ) :
    -(s : ℂ) * ((p * a * y : ℝ) : ℂ) ^ d +
      (ε : ℂ) * 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((p * a * y : ℝ) : ℂ) =
    -((p * a ^ d : ℝ) : ℂ) * ((y : ℂ) ^ d - (ε : ℂ) * Complex.I * (y : ℂ)) := by
  have h1 : (s : ℂ) * (p : ℂ) ^ d = (p : ℂ) := by exact_mod_cast hps
  have h2 : (a : ℂ) ^ d = (a : ℂ) ^ (d - 1) * (a : ℂ) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
  have h3 : (a : ℂ) ^ (d - 1) = 2 * (Real.pi : ℂ) * (m : ℂ) := by exact_mod_cast ha_pow
  have h23 : (a : ℂ) ^ d = 2 * (Real.pi : ℂ) * (m : ℂ) * (a : ℂ) := by rw [h2, h3]
  push_cast
  rw [mul_pow, mul_pow]
  linear_combination -(a : ℂ) ^ d * (y : ℂ) ^ d * h1 -
    (p : ℂ) * (ε : ℂ) * Complex.I * (y : ℂ) * h23

private lemma fourier_evenPowExp_eq_fullLine_unscaled {d j m : ℕ} (heven : Even d) (s : ℝ) :
    𝓕 (evenPowExp d j s) (m : ℝ) =
      ∫ x : ℝ, (x : ℂ) ^ (d * j) *
        Complex.exp (-(s : ℂ) * (x : ℂ) ^ d + 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ)) := by
  rw [← fourier_evenPowExp_even d j s (m : ℝ), Real.fourier_eq']
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  unfold evenPowExp
  dsimp only
  have habs_d : |x| ^ d = x ^ d := by
    rcases heven with ⟨k, rfl⟩; rw [← two_mul, pow_mul, sq_abs, ← pow_mul]
  rw [habs_d, smul_eq_mul, Complex.ofReal_pow, ← pow_mul, RCLike.inner_apply, conj_trivial]
  have hexp_eq : Complex.exp (↑(-2 * Real.pi * (-(m : ℝ) * x)) * Complex.I) *
      Complex.exp (-(s : ℂ) * (x : ℂ) ^ d) =
      Complex.exp (-(s : ℂ) * (x : ℂ) ^ d + 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc Complex.exp (↑(-2 * Real.pi * (-(m : ℝ) * x)) * Complex.I) *
          ((x : ℂ) ^ (d * j) * Complex.exp (-(s : ℂ) * (x : ℂ) ^ d))
      = (x : ℂ) ^ (d * j) * (Complex.exp (↑(-2 * Real.pi * (-(m : ℝ) * x)) * Complex.I) *
          Complex.exp (-(s : ℂ) * (x : ℂ) ^ d)) := by ring
    _ = _ := by rw [hexp_eq]

/-- Exact rescaling of the `m`-th Fourier mode (`m ≥ 1`) for **EVEN** `d ≥ 4`:
`𝓕(evenPowExp d j s)(m) = (p a)^(d j + 1) * fullLineIntegral d (d j) (p a^d)`. -/
theorem fourier_mode_even_eq_fullLine {d j m : ℕ} (hd : 3 ≤ d) (heven : Even d) (hm : 0 < m)
    {s : ℝ} (hs : 0 < s) :
    let p : ℝ := s ^ (-(1 : ℝ) / ((d : ℝ) - 1))
    let a : ℝ := modeScale d m
    𝓕 (evenPowExp d j s) (m : ℝ) =
      ((p * a : ℝ) : ℂ) ^ (d * j + 1) * fullLineIntegral d (d * j) (p * a ^ d) := by
  intro p a
  have hp : 0 < p := Real.rpow_pos_of_pos hs _
  have ha : 0 < a := modeScale_pos hm
  have hpa : 0 < p * a := mul_pos hp ha
  have hps : s * p ^ d = p := scale_param_pow_eq hd hs
  have ha_pow : a ^ (d - 1) = 2 * Real.pi * (m : ℝ) := modeScale_pow_sub_one (by omega)
  rw [fourier_evenPowExp_eq_fullLine_unscaled heven s]
  have hcomp := Measure.integral_comp_mul_left (g := fun x : ℝ =>
    (x : ℂ) ^ (d * j) *
      Complex.exp (-(s : ℂ) * (x : ℂ) ^ d + 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ)))
    (a := p * a)
  rw [abs_of_pos (inv_pos.mpr hpa), Complex.real_smul] at hcomp
  have hsolve : ∫ x : ℝ, (x : ℂ) ^ (d * j) *
      Complex.exp (-(s : ℂ) * (x : ℂ) ^ d + 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ)) =
      ((p * a : ℝ) : ℂ) * ∫ y : ℝ, ((p * a * y : ℝ) : ℂ) ^ (d * j) *
        Complex.exp (-(s : ℂ) * ((p * a * y : ℝ) : ℂ) ^ d +
          2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((p * a * y : ℝ) : ℂ)) := by
    have hmul := congrArg (fun z : ℂ => ((p * a : ℝ) : ℂ) * z) hcomp
    have hcancel : ((p * a : ℝ) : ℂ) * (((p * a)⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hpa.ne', Complex.ofReal_one]
    rw [← mul_assoc, hcancel, one_mul] at hmul
    exact hmul.symm
  rw [hsolve, pow_succ', mul_assoc ((p * a : ℝ) : ℂ)]
  refine congrArg (((p * a : ℝ) : ℂ) * ·) ?_
  unfold fullLineIntegral
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hexp1 : -(s : ℂ) * ((p * a * y : ℝ) : ℂ) ^ d +
      2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((p * a * y : ℝ) : ℂ) =
      -((p * a ^ d : ℝ) : ℂ) * ((y : ℂ) ^ d - Complex.I * (y : ℂ)) := by
    have h := rescaled_phase_exponent hd hps ha_pow 1 y
    simp only [Int.cast_one, one_mul] at h
    exact h
  dsimp only
  rw [hexp1, Complex.ofReal_mul (p * a) y, mul_pow, mul_assoc]

private lemma fourier_evenPowExp_eq_split_Ioi {d j m : ℕ} (hd : 3 ≤ d) {s : ℝ} (hs : 0 < s) :
    𝓕 (evenPowExp d j s) (m : ℝ) =
      (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (d * j) *
        Complex.exp (-(s : ℂ) * (x : ℂ) ^ d + 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ))) +
      (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (d * j) *
        Complex.exp (-(s : ℂ) * (x : ℂ) ^ d - 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ))) := by
  have hf_int : Integrable (evenPowExp d j s) := by
    simpa [iteratedDeriv_zero] using integrable_iteratedDeriv_evenPowExp hd hs 0 (by omega)
  have hφ_int : Integrable (fun x : ℝ => 𝐞 (-⟪x, (m : ℝ)⟫) • evenPowExp d j s x) :=
    (Real.fourierIntegral_convergent_iff (m : ℝ)).mpr hf_int
  rw [Real.fourier_eq, ← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hφ_int.integrableOn hφ_int.integrableOn]
  have hpos : ∫ x in Ioi (0 : ℝ), 𝐞 (-⟪x, (m : ℝ)⟫) • evenPowExp d j s x =
      ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (d * j) *
        Complex.exp (-(s : ℂ) * (x : ℂ) ^ d - 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial]
    unfold evenPowExp
    rw [abs_of_pos hx, Complex.ofReal_pow, ← pow_mul]
    calc Complex.exp (↑(2 * Real.pi * -(m * x)) * Complex.I) *
            ((x : ℂ) ^ (d * j) * Complex.exp (-(s : ℂ) * (x : ℂ) ^ d))
        = (x : ℂ) ^ (d * j) * (Complex.exp (↑(2 * Real.pi * -(m * x)) * Complex.I) *
            Complex.exp (-(s : ℂ) * (x : ℂ) ^ d)) := by ring
      _ = _ := by rw [← Complex.exp_add]; congr 2; push_cast; ring
  have hneg : ∫ x in Iic (0 : ℝ), 𝐞 (-⟪x, (m : ℝ)⟫) • evenPowExp d j s x =
      ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (d * j) *
        Complex.exp (-(s : ℂ) * (x : ℂ) ^ d + 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ)) := by
    rw [integral_Iic_zero_eq_Ioi_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial,
      evenPowExp_even]
    unfold evenPowExp
    rw [abs_of_pos hx, Complex.ofReal_pow, ← pow_mul]
    calc Complex.exp (↑(2 * Real.pi * -(m * -x)) * Complex.I) *
            ((x : ℂ) ^ (d * j) * Complex.exp (-(s : ℂ) * (x : ℂ) ^ d))
        = (x : ℂ) ^ (d * j) * (Complex.exp (↑(2 * Real.pi * -(m * -x)) * Complex.I) *
            Complex.exp (-(s : ℂ) * (x : ℂ) ^ d)) := by ring
      _ = _ := by rw [← Complex.exp_add]; congr 2; push_cast; ring
  rw [hpos, hneg]

/-- Exact rescaling of the `m`-th Fourier mode (`m ≥ 1`) for **ALL** `d ≥ 3` (used for odd `d`):
`𝓕(evenPowExp d j s)(m) = (p a)^(d j + 1) * (halfRayIntegral d (d j) 1 (p a^d) + halfRayIntegral d (d j) (-1) (p a^d))`. -/
theorem fourier_mode_eq_halfRay_sum {d j m : ℕ} (hd : 3 ≤ d) (hm : 0 < m)
    {s : ℝ} (hs : 0 < s) :
    let p : ℝ := s ^ (-(1 : ℝ) / ((d : ℝ) - 1))
    let a : ℝ := modeScale d m
    𝓕 (evenPowExp d j s) (m : ℝ) =
      ((p * a : ℝ) : ℂ) ^ (d * j + 1) *
        (halfRayIntegral d (d * j) 1 (p * a ^ d) + halfRayIntegral d (d * j) (-1) (p * a ^ d)) := by
  intro p a
  have hp : 0 < p := Real.rpow_pos_of_pos hs _
  have ha : 0 < a := modeScale_pos hm
  have hpa : 0 < p * a := mul_pos hp ha
  have hps : s * p ^ d = p := scale_param_pow_eq hd hs
  have ha_pow : a ^ (d - 1) = 2 * Real.pi * (m : ℝ) := modeScale_pow_sub_one (by omega)
  have hscale : ∀ ε : ℤ,
      ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (d * j) *
        Complex.exp (-(s : ℂ) * (x : ℂ) ^ d + (ε : ℂ) * 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ)) =
      ((p * a : ℝ) : ℂ) ^ (d * j + 1) * halfRayIntegral d (d * j) ε (p * a ^ d) := fun ε => by
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi' (g := fun x : ℝ =>
      (x : ℂ) ^ (d * j) *
        Complex.exp (-(s : ℂ) * (x : ℂ) ^ d + (ε : ℂ) * 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ)))
      0 hpa
    rw [mul_zero, Complex.real_smul] at hcomp
    rw [← hcomp, pow_succ', mul_assoc ((p * a : ℝ) : ℂ)]
    refine congrArg (((p * a : ℝ) : ℂ) * ·) ?_
    unfold halfRayIntegral
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    rw [rescaled_phase_exponent hd hps ha_pow ε y, Complex.ofReal_mul (p * a) y, mul_pow, mul_assoc]
  rw [fourier_evenPowExp_eq_split_Ioi hd hs, mul_add]
  have hplus : ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (d * j) *
      Complex.exp (-(s : ℂ) * (x : ℂ) ^ d + 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ)) =
      ((p * a : ℝ) : ℂ) ^ (d * j + 1) * halfRayIntegral d (d * j) 1 (p * a ^ d) := by
    rw [← hscale 1]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by simp only [Int.cast_one, one_mul]
  have hminus : ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (d * j) *
      Complex.exp (-(s : ℂ) * (x : ℂ) ^ d - 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ)) =
      ((p * a : ℝ) : ℂ) ^ (d * j + 1) * halfRayIntegral d (d * j) (-1) (p * a ^ d) := by
    rw [← hscale (-1)]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    congr 2; simp only [Int.cast_neg, Int.cast_one]; ring
  rw [hplus, hminus]

/-- Exact complex conjugation symmetry between `ε = +1` and `ε = -1` half-ray integrals (`u > 0`). -/
theorem halfRayIntegral_neg_one_eq_conj (d L : ℕ) (u : ℝ) :
    halfRayIntegral d L (-1) u = starRingEnd ℂ (halfRayIntegral d L 1 u) := by
  unfold halfRayIntegral
  rw [← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
  simp only [map_mul, map_pow, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, map_sub,
    Int.cast_neg, Int.cast_one, Complex.conj_I, neg_mul, one_mul, sub_neg_eq_add]

end ChowlaChowla

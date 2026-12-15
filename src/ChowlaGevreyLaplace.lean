/-
  ChowlaGevreyLaplace.lean — Lean 4.36.0 + Mathlib v4.36.0
  Universal Sectorial Borel–Laplace Theorem (`κ ∈ {1/2, 1}`), Cauchy Circle-Integral Taylor
  Remainder, Contour Rotation, Gevrey-1 Watson Bound, and `GevreySubring d` Membership
  (including exact `order` and `leadingCoeff` for saddle amplitudes and zero mode).

  Target toolchain: Lean 4.36.0 + Mathlib v4.36.0 (`autoImplicit = false`,
  `relaxedAutoImplicit = false`). Every public declaration depends on no axioms outside
  the standard three `[propext, Classical.choice, Quot.sound]`.
-/

import ChowlaGevreyField

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Classical Topology Real NNReal
open MeasureTheory Filter Set

noncomputable section

namespace ChowlaChowla

/-!
## Section 4: Universal Sectorial Borel–Laplace Theorem (`κ ∈ {1/2, 1}`)
-/

/-- Rotated Laplace integral `∫_0^∞ exp(-u * e^{i ψ} r) * (e^{i ψ} r)^{κ - 1} * b(e^{i ψ} r) * e^{i ψ} dr`. -/
def laplaceRay (b : ℂ → ℂ) (κ ψ : ℝ) (u : ℂ) : ℂ :=
  ∫ r in Ioi (0 : ℝ),
    Complex.exp (-u * (Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ))) *
      ((Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ)) ^ ((κ - 1 : ℝ) : ℂ)) *
      b (Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ)) *
      Complex.exp ((ψ : ℂ) * Complex.I)

/-- Glued analytic continuation of `laplaceRay b κ 0` across `|arg u| < π/2 + α/2` using 3 rays `±α/2, 0`. -/
def laplaceSector (b : ℂ → ℂ) (κ α : ℝ) (u : ℂ) : ℂ :=
  if Complex.arg u ≤ -(Real.pi / 4) then laplaceRay b κ (α / 2) u
  else if Real.pi / 4 ≤ Complex.arg u then laplaceRay b κ (-(α / 2)) u
  else laplaceRay b κ 0 u

private lemma re_mul_exp_I_eq (u : ℂ) (ψ : ℝ) :
    (u * Complex.exp ((ψ : ℂ) * Complex.I)).re = ‖u‖ * Real.cos (Complex.arg u + ψ) := by
  by_cases hu : u = 0
  · subst hu; simp
  · have hu_polar : u = (‖u‖ : ℂ) * Complex.exp ((Complex.arg u : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I u).symm
    conv_lhs => rw [hu_polar]
    rw [mul_assoc, ← Complex.exp_add, show ((Complex.arg u : ℂ) * Complex.I + (ψ : ℂ) * Complex.I) =
      (((Complex.arg u + ψ : ℝ) : ℂ)) * Complex.I by push_cast; ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]

private lemma norm_exp_I_mul_real_cpow {ψ r : ℝ} (hr : 0 < r) (s : ℝ) :
    ‖(Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ)) ^ (s : ℂ)‖ = r ^ s := by
  rw [Complex.norm_cpow_real, norm_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]

private lemma arg_exp_I_mul_real {ψ r : ℝ} (hr : 0 < r) (hψ : |ψ| < Real.pi) :
    Complex.arg (Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ)) = ψ := by
  rw [mul_comm, Complex.arg_real_mul _ hr]
  have him : ((ψ : ℂ) * Complex.I).im = ψ := by simp
  have h := arg_exp_eq_im (z := (ψ : ℂ) * Complex.I)
    (by rw [him]; exact (abs_lt.mp hψ).1) (by rw [him]; exact le_of_lt (abs_lt.mp hψ).2)
  rwa [him] at h

private lemma re_neg_mul_exp_I_mul_real (u : ℂ) (ψ r : ℝ) :
    (-u * (Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ))).re =
      -(u * Complex.exp ((ψ : ℂ) * Complex.I)).re * r := by
  rw [← mul_assoc, neg_mul, neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, neg_mul]

private lemma log_mul_exp_I_eq {u : ℂ} {ψ : ℝ} (hu : u ≠ 0)
    (h1 : -Real.pi < Complex.arg u + ψ) (h2 : Complex.arg u + ψ ≤ Real.pi) :
    Complex.log (u * Complex.exp ((ψ : ℂ) * Complex.I)) = Complex.log u + (ψ : ℂ) * Complex.I := by
  conv_lhs => rw [← Complex.exp_log hu, ← Complex.exp_add]
  have him : (Complex.log u + (ψ : ℂ) * Complex.I).im = Complex.arg u + ψ := by
    simp [Complex.log_im]
  exact Complex.log_exp (by rwa [him]) (by rwa [him])

private lemma exp_I_mul_real_cpow_mul {ψ r κ : ℝ} (hr : 0 < r) (hψ : |ψ| < Real.pi) :
    ((Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ)) ^ ((κ - 1 : ℝ) : ℂ)) *
      Complex.exp ((ψ : ℂ) * Complex.I) =
      Complex.exp ((κ : ℂ) * ((ψ : ℂ) * Complex.I)) * ((r : ℂ) ^ ((κ - 1 : ℝ) : ℂ)) := by
  have hz_eq : Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ) =
      Complex.exp ((Real.log r : ℂ) + (ψ : ℂ) * Complex.I) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr, mul_comm]
  have him : ((Real.log r : ℂ) + (ψ : ℂ) * Complex.I).im = ψ := by simp
  have hlog : Complex.log (Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ)) =
      (Real.log r : ℂ) + (ψ : ℂ) * Complex.I := by
    rw [hz_eq]
    exact Complex.log_exp (by rw [him]; exact (abs_lt.mp hψ).1) (by rw [him]; exact le_of_lt (abs_lt.mp hψ).2)
  have hne : Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr hr.ne')
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero hne, Complex.cpow_def_of_ne_zero hr_ne, hlog,
    Complex.ofReal_log hr.le, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma integrable_rpow_mul_exp_neg {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c) :
    IntegrableOn (fun r : ℝ => Real.exp (-c * r) * r ^ (κ - 1)) (Ioi 0) := by
  have hc1 : IntegrableOn (fun r : ℝ => Real.exp (-(c * r)) * (c * r) ^ (κ - 1)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff (fun x : ℝ => Real.exp (-x) * x ^ (κ - 1)) 0 hc).mpr
      (by simpa [mul_zero] using Real.GammaIntegral_convergent hκ)
  refine IntegrableOn.congr_fun (hc1.const_mul (c ^ (-(κ - 1)))) (fun r hr => ?_) measurableSet_Ioi
  have hr_pos : (0 : ℝ) < r := hr
  rw [Real.mul_rpow hc.le hr_pos.le]
  have hcancel : c ^ (-(κ - 1)) * c ^ (κ - 1) = 1 := by
    rw [← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero]
  calc c ^ (-(κ - 1)) * (Real.exp (-(c * r)) * (c ^ (κ - 1) * r ^ (κ - 1)))
      = (c ^ (-(κ - 1)) * c ^ (κ - 1)) * (Real.exp (-c * r) * r ^ (κ - 1)) := by rw [← neg_mul]; ring
    _ = Real.exp (-c * r) * r ^ (κ - 1) := by rw [hcancel, one_mul]

private lemma integrable_rpow_mul_poly_exp_neg {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c) (m : ℕ) :
    IntegrableOn (fun r : ℝ => Real.exp (-c * r) * r ^ (κ - 1) * (1 + r) ^ m) (Ioi 0) := by
  have hdom : IntegrableOn (fun r : ℝ => (2 : ℝ) ^ m *
      (Real.exp (-c * r) * r ^ (κ - 1) + Real.exp (-c * r) * r ^ (κ + (m : ℝ) - 1))) (Ioi 0) :=
    ((integrable_rpow_mul_exp_neg hκ hc).add
      (integrable_rpow_mul_exp_neg (by positivity : 0 < κ + (m : ℝ)) hc)).const_mul ((2 : ℝ) ^ m)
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
        _ ≤ (2 : ℝ) ^ m * (1 + r ^ m) := by nlinarith [pow_nonneg hr_pos.le m, pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) m]
    · push Not at h1
      calc (1 + r) ^ m ≤ (2 * r) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
        _ = (2 : ℝ) ^ m * r ^ m := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ m * (1 + r ^ m) := by nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) m]
  have hrm : r ^ (κ - 1) * r ^ m = r ^ (κ + (m : ℝ) - 1) := by
    rw [← Real.rpow_natCast r m, ← Real.rpow_add hr_pos]; congr 1; ring
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hr_pos.le _))
    (pow_nonneg (by linarith) m))]
  calc Real.exp (-c * r) * r ^ (κ - 1) * (1 + r) ^ m
      ≤ Real.exp (-c * r) * r ^ (κ - 1) * ((2 : ℝ) ^ m * (1 + r ^ m)) :=
        mul_le_mul_of_nonneg_left hpoly (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hr_pos.le _))
    _ = (2 : ℝ) ^ m * (Real.exp (-c * r) * r ^ (κ - 1) + Real.exp (-c * r) * (r ^ (κ - 1) * r ^ m)) := by ring
    _ = (2 : ℝ) ^ m * (Real.exp (-c * r) * r ^ (κ - 1) + Real.exp (-c * r) * r ^ (κ + (m : ℝ) - 1)) := by rw [hrm]

/-- Exact elementary Gamma integral `∫_0^∞ exp(-u * r) * r^(a - 1) dr = Γ(a) * u^(-a)` for `Re u > 0`, `a > 0`. -/
theorem laplace_rpow_exact {a : ℝ} (ha : 0 < a) {u : ℂ} (hu : 0 < u.re) :
    ∫ r in Ioi (0 : ℝ), Complex.exp (-u * (r : ℂ)) * ((r : ℂ) ^ ((a - 1 : ℝ) : ℂ)) =
      (Real.Gamma a : ℂ) * u ^ (-(a : ℂ)) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  let F : ℂ → ℂ := fun z => ∫ r in Ioi (0 : ℝ), Complex.exp (-z * (r : ℂ)) * ((r : ℂ) ^ ((a - 1 : ℝ) : ℂ))
  let G : ℂ → ℂ := fun z => (Real.Gamma a : ℂ) * z ^ (-(a : ℂ))
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := fun x hx y hy s t hs ht hst => by
    simp only [U, mem_ofPred_eq] at hx hy ⊢
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    rcases eq_or_lt_of_le hs with rfl | hs'
    · have ht1 : t = 1 := by linarith
      subst ht1; linarith
    · nlinarith
  have hreal : ∀ x : ℝ, 0 < x → F (x : ℂ) = G (x : ℂ) := fun x hx => by
    dsimp [F, G]
    have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hx
    have hcast : ∫ r in Ioi (0 : ℝ), Complex.exp (-(x : ℂ) * (r : ℂ)) * ((r : ℂ) ^ ((a - 1 : ℝ) : ℂ)) =
        ((∫ r in Ioi (0 : ℝ), r ^ (a - 1) * Real.exp (-(x * r)) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
        ← Complex.ofReal_cpow hr.le, ← Complex.ofReal_mul]
      congr 1; ring_nf
    rw [hcast, h1, Complex.ofReal_mul, one_div, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le,
      Complex.ofReal_cpow hx.le, Complex.ofReal_neg]; ring
  have hF_diff : DifferentiableOn ℂ F U := fun z hz => by
    have hz_re : 0 < z.re := hz
    let c : ℝ := z.re / 2
    have hc : 0 < c := half_pos hz_re
    let f : ℂ → ℝ → ℂ := fun w r => Complex.exp (-w * (r : ℂ)) * ((r : ℂ) ^ ((a - 1 : ℝ) : ℂ))
    let f' : ℂ → ℝ → ℂ := fun w r => -(r : ℂ) * Complex.exp (-w * (r : ℂ)) * ((r : ℂ) ^ ((a - 1 : ℝ) : ℂ))
    have hmeas : ∀ w : ℂ, AEStronglyMeasurable (f w) (volume.restrict (Ioi 0)) := fun w => by
      have hcont : ContinuousOn (f w) (Ioi 0) :=
        (((continuous_const.mul Complex.continuous_ofReal).cexp).continuousOn).mul
          (ContinuousOn.congr (f := fun r : ℝ => ((r ^ (a - 1) : ℝ) : ℂ))
            (Complex.continuous_ofReal.comp_continuousOn
              (continuousOn_id.rpow_const fun _ hr => Or.inl (ne_of_gt hr)))
            fun r hr => (Complex.ofReal_cpow hr.le _).symm)
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    have hmeas' : AEStronglyMeasurable (f' z) (volume.restrict (Ioi 0)) := by
      have hcont : ContinuousOn (f' z) (Ioi 0) :=
        ((Complex.continuous_ofReal.neg.continuousOn).mul
          ((continuous_const.mul Complex.continuous_ofReal).cexp).continuousOn).mul
          (ContinuousOn.congr (f := fun r : ℝ => ((r ^ (a - 1) : ℝ) : ℂ))
            (Complex.continuous_ofReal.comp_continuousOn
              (continuousOn_id.rpow_const fun _ hr => Or.inl (ne_of_gt hr)))
            fun r hr => (Complex.ofReal_cpow hr.le _).symm)
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    have hint_z : Integrable (f z) (volume.restrict (Ioi 0)) := by
      refine (integrable_rpow_mul_exp_neg ha hz_re).mono' (hmeas z) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr_pos : (0 : ℝ) < r := hr
      dsimp [f]
      rw [norm_mul, Complex.norm_exp, ← Complex.ofReal_cpow hr_pos.le, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le _)]
      have hre : (-z * (r : ℂ)).re = -z.re * r := by simp [Complex.mul_re]
      rw [hre]
    have hbd_int : Integrable (fun r : ℝ => Real.exp (-c * r) * r ^ ((a + 1) - 1)) (volume.restrict (Ioi 0)) :=
      integrable_rpow_mul_exp_neg (by linarith) hc
    have hstep := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z hc)
      (Eventually.of_forall hmeas) hint_z hmeas'
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr w hw
        have hr_pos : (0 : ℝ) < r := hr
        have hw_re : c ≤ w.re := by
          have hdist : ‖w - z‖ < c := by simpa [Metric.mem_ball, dist_eq_norm] using hw
          have habs : |w.re - z.re| ≤ ‖w - z‖ := by
            rw [← Complex.sub_re]; exact Complex.abs_re_le_norm (w - z)
          have hre_le := (abs_le.mp (habs.trans hdist.le)).1
          dsimp [c] at hre_le ⊢
          linarith
        dsimp [f']
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
          Complex.norm_exp, ← Complex.ofReal_cpow hr_pos.le, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le _)]
        have hre : (-w * (r : ℂ)).re = -w.re * r := by simp [Complex.mul_re]
        rw [hre]
        have hpow : r * r ^ (a - 1) = r ^ ((a + 1) - 1) := by
          calc r * r ^ (a - 1)
              = r ^ (1 : ℝ) * r ^ (a - 1) := by rw [Real.rpow_one]
            _ = r ^ (1 + (a - 1)) := (Real.rpow_add hr_pos _ _).symm
            _ = r ^ ((a + 1) - 1) := by congr 1; ring
        calc r * Real.exp (-w.re * r) * r ^ (a - 1)
            = Real.exp (-w.re * r) * (r * r ^ (a - 1)) := by ring
          _ = Real.exp (-w.re * r) * r ^ ((a + 1) - 1) := by rw [hpow]
          _ ≤ Real.exp (-c * r) * r ^ ((a + 1) - 1) :=
              mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (Real.rpow_nonneg hr_pos.le _))
      hbd_int
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _ w _
        dsimp [f, f']
        have h1 : HasDerivAt (fun s : ℂ => -s * (r : ℂ)) (-(r : ℂ)) w := by
          simpa using ((hasDerivAt_id w).neg.mul_const (r : ℂ))
        refine ((h1.cexp).mul_const ((r : ℂ) ^ ((a - 1 : ℝ) : ℂ))).congr_deriv ?_
        ring)
    exact hstep.2.differentiableAt.differentiableWithinAt
  have hG_diff : DifferentiableOn ℂ G U := fun z hz => by
    have hz_ne : z ≠ 0 := fun h0 => by subst h0; simp [U] at hz
    have heq : ∀ᶠ w in 𝓝 z, G w = (Real.Gamma a : ℂ) * Complex.exp (Complex.log w * -(a : ℂ)) := by
      filter_upwards [hU_open.mem_nhds hz] with w hw
      have hw_ne : w ≠ 0 := fun h0 => by subst h0; simp [U] at hw
      dsimp [G]; rw [Complex.cpow_def_of_ne_zero hw_ne]
    have hd : DifferentiableAt ℂ (fun w : ℂ => (Real.Gamma a : ℂ) * Complex.exp (Complex.log w * -(a : ℂ))) z :=
      (((Complex.differentiableAt_log (Or.inl hz)).mul_const (-(a : ℂ))).cexp).const_mul _
    exact (hd.congr_of_eventuallyEq heq).differentiableWithinAt
  have hF_ana : AnalyticOnNhd ℂ F U := hF_diff.analyticOnNhd hU_open
  have hG_ana : AnalyticOnNhd ℂ G U := hG_diff.analyticOnNhd hU_open
  have h1_mem : (1 : ℂ) ∈ U := by simp [U]
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), F z = G z := by
    let seq : ℕ → ℂ := fun n => ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)
    have htend : Tendsto seq atTop (𝓝[≠] (1 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h0 : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at h0
        have h1 : Tendsto seq atTop (𝓝 ((1 : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.continuousAt.tendsto.comp h0
        simpa only [Complex.ofReal_one] using h1
      · simp only [seq, Set.mem_compl_iff, Set.mem_singleton_iff]
        intro hEq
        have hre : (1 : ℝ) + 1 / ((n : ℝ) + 1) = 1 := by exact_mod_cast hEq
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    exact htend.frequently (Eventually.of_forall fun n => hreal _ (by positivity)).frequently
  exact hF_ana.eqOn_of_preconnected_of_frequently_eq hG_ana hU_conv.isPreconnected h1_mem hfreq hu

/-- Cauchy circle-integral Taylor coefficient `a_n = (2πi)⁻¹ ∮_{C(0, R)} b(ζ) / ζ^{n+1} dζ`. -/
def cauchyTaylorCoeff (b : ℂ → ℂ) (R : ℝ) (n : ℕ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * circleIntegral (fun ζ : ℂ => b ζ / ζ ^ (n + 1)) 0 R

private lemma continuousOn_finset_sum_b {ι : Type*} {α : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℂ) (t : Set α) (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) t := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuousOn_const
  | @insert a u hau ih =>
    have hstep : (fun x => ∑ i ∈ insert a u, f i x) = fun x => f a x + ∑ i ∈ u, f i x :=
      funext fun x => Finset.sum_insert hau
    rw [hstep]
    exact (hf a (Finset.mem_insert_self a u)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_b {ι : Type*} {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact integrable_zero α ℂ μ
  | @insert a u hau ih =>
    have hstep : (fun x => ∑ i ∈ insert a u, f i x) = f a + fun x => ∑ i ∈ u, f i x :=
      funext fun x => Finset.sum_insert hau
    rw [hstep]
    exact (hf a (Finset.mem_insert_self a u)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_b {ι : Type*} {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, integral_zero]
  | @insert a u hau ih =>
    have hstep : (fun x => ∑ i ∈ insert a u, f i x) = fun x => f a x + ∑ i ∈ u, f i x :=
      funext fun x => Finset.sum_insert hau
    have hu : ∀ i ∈ u, Integrable (f i) μ := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [hstep, integral_add (hf a (Finset.mem_insert_self a u)) (integrable_finset_sum_b u f hu),
      Finset.sum_insert hau, ih hu]

private lemma circleIntegrable_finset_sum_b {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (c : ℂ) (R : ℝ)
    (hf : ∀ i ∈ s, CircleIntegrable (f i) c R) :
    CircleIntegrable (fun ζ => ∑ i ∈ s, f i ζ) c R := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact circleIntegrable_const (0 : ℂ) c R
  | @insert a t hat ih =>
    have hstep : (fun ζ => ∑ i ∈ insert a t, f i ζ) = f a + fun ζ => ∑ i ∈ t, f i ζ :=
      funext fun ζ => Finset.sum_insert hat
    rw [hstep]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma circleIntegral_finset_sum_b {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (c : ℂ) (R : ℝ)
    (hf : ∀ i ∈ s, CircleIntegrable (f i) c R) :
    circleIntegral (fun ζ => ∑ i ∈ s, f i ζ) c R = ∑ i ∈ s, circleIntegral (f i) c R := by
  induction s using Finset.induction_on with
  | empty => simp [circleIntegral]
  | @insert a t hat ih =>
    have ha : CircleIntegrable (f a) c R := hf a (Finset.mem_insert_self a t)
    have ht_all : ∀ i ∈ t, CircleIntegrable (f i) c R := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have ht : CircleIntegrable (fun ζ => ∑ i ∈ t, f i ζ) c R :=
      circleIntegrable_finset_sum_b t f c R ht_all
    have hstep : (fun ζ => ∑ i ∈ insert a t, f i ζ) = fun ζ => f a ζ + ∑ i ∈ t, f i ζ :=
      funext fun ζ => Finset.sum_insert hat
    rw [hstep, circleIntegral.integral_add ha ht, Finset.sum_insert hat, ih ht_all]

theorem cauchyTaylorCoeff_zero {b : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hb : DifferentiableOn ℂ b (Metric.closedBall 0 R)) :
    cauchyTaylorCoeff b R 0 = b 0 := by
  unfold cauchyTaylorCoeff
  have hci := Complex.circleIntegral_div_sub_of_differentiable_on_off_countable
    (c := (0 : ℂ)) (w := (0 : ℂ)) (R := R) Set.countable_empty (Metric.mem_ball_self hR)
    hb.continuousOn (fun z hz => (hb z (Metric.ball_subset_closedBall hz.1)).differentiableAt
      (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz.1) Metric.ball_subset_closedBall))
  simp only [sub_zero] at hci
  simp only [zero_add, pow_one]
  rw [hci]
  have h2piI : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
  rw [← mul_assoc, inv_mul_cancel₀ h2piI, one_mul]

theorem norm_cauchyTaylorCoeff_le {b : ℂ → ℂ} {R M : ℝ} (hR : 0 < R) (_hM : 0 ≤ M)
    (hbd : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, ‖b ζ‖ ≤ M) (n : ℕ) :
    ‖cauchyTaylorCoeff b R n‖ ≤ M / R ^ n := by
  unfold cauchyTaylorCoeff
  rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have hci := circleIntegral.norm_integral_le_of_norm_le_const (c := (0 : ℂ)) hR.le
    (f := fun ζ : ℂ => b ζ / ζ ^ (n + 1)) (C := M / R ^ (n + 1)) fun ζ hζ => by
      have hζR : ‖ζ‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
      rw [norm_div, norm_pow, hζR]
      exact div_le_div_of_nonneg_right (hbd ζ hζ) (pow_nonneg hR.le _)
  calc (2 * Real.pi)⁻¹ * ‖circleIntegral (fun ζ : ℂ => b ζ / ζ ^ (n + 1)) 0 R‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * R * (M / R ^ (n + 1))) :=
        mul_le_mul_of_nonneg_left hci (by positivity)
    _ = ((2 * Real.pi)⁻¹ * (2 * Real.pi)) * (R * (M / (R ^ n * R))) := by rw [pow_succ]; ring
    _ = M / R ^ n := by
        rw [inv_mul_cancel₀ (mul_ne_zero two_ne_zero Real.pi_pos.ne'), one_mul,
          mul_div_assoc', mul_comm R M, mul_div_mul_right _ _ hR.ne']

theorem norm_sub_cauchyTaylor_le {b : ℂ → ℂ} {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hb : DifferentiableOn ℂ b (Metric.closedBall 0 R))
    (hbd : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, ‖b ζ‖ ≤ M)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) R) (N : ℕ) :
    ‖b w - ∑ n ∈ Finset.range N, cauchyTaylorCoeff b R n * w ^ n‖ ≤
      M * R / (R - ‖w‖) * (‖w‖ / R) ^ N := by
  have hwR : ‖w‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hw
  have h2piI : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
  have hbw : b w = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * circleIntegral (fun ζ => b ζ / (ζ - w)) 0 R := by
    have hci := Complex.circleIntegral_div_sub_of_differentiable_on_off_countable
      (c := (0 : ℂ)) (w := w) (R := R) Set.countable_empty hw
      hb.continuousOn (fun z hz => (hb z (Metric.ball_subset_closedBall hz.1)).differentiableAt
        (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz.1) Metric.ball_subset_closedBall))
    rw [hci, ← mul_assoc, inv_mul_cancel₀ h2piI, one_mul]
  have hint_sub : CircleIntegrable (fun ζ : ℂ => b ζ / (ζ - w)) 0 R := by
    refine ContinuousOn.circleIntegrable hR.le ?_
    refine (hb.continuousOn.mono Metric.sphere_subset_closedBall).div
      (continuousOn_id.sub continuousOn_const) fun ζ hζ => ?_
    have hζR : ‖ζ‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
    intro h0; rw [sub_eq_zero.mp h0] at hζR; linarith
  have hint_term : ∀ n : ℕ, CircleIntegrable (fun ζ : ℂ => b ζ / ζ ^ (n + 1) * w ^ n) 0 R := fun n => by
    refine ContinuousOn.circleIntegrable hR.le ?_
    refine ((hb.continuousOn.mono Metric.sphere_subset_closedBall).div
      (continuousOn_id.pow (n + 1)) fun ζ hζ => ?_).mul continuousOn_const
    have hζR : ‖ζ‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
    exact pow_ne_zero _ (norm_pos_iff.mp (hζR.symm ▸ hR))
  have hsum_ci : ∑ n ∈ Finset.range N, cauchyTaylorCoeff b R n * w ^ n =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        circleIntegral (fun ζ : ℂ => ∑ n ∈ Finset.range N, b ζ / ζ ^ (n + 1) * w ^ n) 0 R := by
    rw [circleIntegral_finset_sum_b _ _ _ _ (fun n _ => hint_term n), Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold cauchyTaylorCoeff
    rw [mul_assoc, mul_comm (circleIntegral _ _ _) (w ^ n), ← circleIntegral.integral_const_mul]
    refine congrArg ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ·) ?_
    exact circleIntegral.integral_congr hR.le fun ζ _ => mul_comm _ _
  have hint_sum : CircleIntegrable (fun ζ : ℂ => ∑ n ∈ Finset.range N, b ζ / ζ ^ (n + 1) * w ^ n) 0 R := by
    refine ContinuousOn.circleIntegrable hR.le ?_
    refine continuousOn_finset_sum_b _ _ _ fun n _ => ?_
    refine ((hb.continuousOn.mono Metric.sphere_subset_closedBall).div
      (continuousOn_id.pow (n + 1)) fun ζ hζ => ?_).mul continuousOn_const
    have hζR : ‖ζ‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
    exact pow_ne_zero _ (norm_pos_iff.mp (hζR.symm ▸ hR))
  have hrem_eq : b w - ∑ n ∈ Finset.range N, cauchyTaylorCoeff b R n * w ^ n =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        circleIntegral (fun ζ : ℂ => b ζ * (w ^ N / (ζ ^ N * (ζ - w)))) 0 R := by
    rw [hbw, hsum_ci, ← mul_sub, ← circleIntegral.integral_sub hint_sub hint_sum]
    refine congrArg ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ·) ?_
    refine circleIntegral.integral_congr hR.le fun ζ hζ => ?_
    have hζR : ‖ζ‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
    have hζ_ne : ζ ≠ 0 := norm_pos_iff.mp (hζR.symm ▸ hR)
    have hζw_ne : ζ - w ≠ 0 := fun h0 => by rw [sub_eq_zero.mp h0] at hζR; linarith
    have hgeom := mul_geom_sum (w / ζ) N
    have hsum_alg : ∑ n ∈ Finset.range N, (w / ζ) ^ n = (1 - (w / ζ) ^ N) * (ζ / (ζ - w)) := by
      have h1mw : (1 - w / ζ) * (ζ / (ζ - w)) = 1 := by
        rw [sub_mul, one_mul, div_mul_div_comm, mul_comm w ζ, mul_div_mul_left _ _ hζ_ne,
          ← sub_div, div_self hζw_ne]
      have hmul : (1 - w / ζ) * ∑ n ∈ Finset.range N, (w / ζ) ^ n = 1 - (w / ζ) ^ N := by
        linear_combination -hgeom
      calc ∑ n ∈ Finset.range N, (w / ζ) ^ n
          = (ζ / (ζ - w)) * ((1 - w / ζ) * ∑ n ∈ Finset.range N, (w / ζ) ^ n) := by
            rw [← mul_assoc, mul_comm (ζ / (ζ - w)), h1mw, one_mul]
        _ = (1 - (w / ζ) ^ N) * (ζ / (ζ - w)) := by rw [hmul, mul_comm]
    have hrewrite : ∑ n ∈ Finset.range N, b ζ / ζ ^ (n + 1) * w ^ n =
        (b ζ / ζ) * ∑ n ∈ Finset.range N, (w / ζ) ^ n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [div_pow, pow_succ, div_mul_div_comm, div_mul_eq_mul_div, mul_comm (ζ ^ n) ζ]
    have hstep1 : (b ζ / ζ) * ((1 - (w / ζ) ^ N) * (ζ / (ζ - w))) =
        b ζ * (1 - w ^ N / ζ ^ N) / (ζ - w) := by
      calc (b ζ / ζ) * ((1 - (w / ζ) ^ N) * (ζ / (ζ - w)))
          = ((b ζ / ζ) * (ζ / (ζ - w))) * (1 - w ^ N / ζ ^ N) := by rw [div_pow]; ring
        _ = (b ζ / (ζ - w)) * (1 - w ^ N / ζ ^ N) := by
            rw [div_mul_div_comm, mul_comm (b ζ) ζ, mul_div_mul_left _ _ hζ_ne]
        _ = b ζ * (1 - w ^ N / ζ ^ N) / (ζ - w) := by rw [div_mul_eq_mul_div]
    rw [hrewrite, hsum_alg, hstep1]
    calc b ζ / (ζ - w) - b ζ * (1 - w ^ N / ζ ^ N) / (ζ - w)
        = (b ζ - b ζ * (1 - w ^ N / ζ ^ N)) / (ζ - w) := (sub_div _ _ _).symm
      _ = (b ζ * (w ^ N / ζ ^ N)) / (ζ - w) := by ring
      _ = b ζ * (w ^ N / (ζ ^ N * (ζ - w))) := by rw [mul_div_assoc, div_div]
  rw [hrem_eq, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have hci := circleIntegral.norm_integral_le_of_norm_le_const (c := (0 : ℂ)) hR.le
    (f := fun ζ : ℂ => b ζ * (w ^ N / (ζ ^ N * (ζ - w))))
    (C := M * (‖w‖ ^ N / (R ^ N * (R - ‖w‖)))) fun ζ hζ => by
      have hζR : ‖ζ‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
      have hlow : R - ‖w‖ ≤ ‖ζ - w‖ := by rw [← hζR]; exact norm_sub_norm_le ζ w
      have hlow_pos : 0 < R - ‖w‖ := by linarith
      rw [norm_mul, norm_div, norm_mul, norm_pow, norm_pow, hζR]
      refine mul_le_mul (hbd ζ hζ) ?_ (by positivity) hM
      exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg w) N)
        (mul_pos (pow_pos hR N) hlow_pos)
        (mul_le_mul_of_nonneg_left hlow (pow_nonneg hR.le N))
  calc (2 * Real.pi)⁻¹ * ‖circleIntegral (fun ζ : ℂ => b ζ * (w ^ N / (ζ ^ N * (ζ - w)))) 0 R‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * R * (M * (‖w‖ ^ N / (R ^ N * (R - ‖w‖))))) :=
        mul_le_mul_of_nonneg_left hci (by positivity)
    _ = ((2 * Real.pi)⁻¹ * (2 * Real.pi)) * (R * (M * (‖w‖ ^ N / (R ^ N * (R - ‖w‖))))) := by ring
    _ = M * R / (R - ‖w‖) * (‖w‖ / R) ^ N := by
        rw [inv_mul_cancel₀ (mul_ne_zero two_ne_zero Real.pi_pos.ne'), one_mul, div_pow,
          div_mul_div_comm, mul_comm (R - ‖w‖) (R ^ N)]
        ring

private lemma laplaceRay_integrable {b : ℂ → ℂ} {κ ψ ρ α M_b : ℝ} {m_b : ℕ} {u : ℂ}
    (hκ : 0 < κ) (_hρ : 0 < ρ) (_hα : 0 < α) (hα_lt : α < Real.pi) (_hM_b : 0 < M_b)
    (hψ : |ψ| < α) (hu : 0 < (u * Complex.exp ((ψ : ℂ) * Complex.I)).re)
    (hb_diff : DifferentiableOn ℂ b (Metric.ball 0 ρ ∪ {t : ℂ | t ≠ 0 ∧ |Complex.arg t| < α}))
    (hb_poly : ∀ t : ℂ, (t ∈ Metric.ball 0 ρ ∨ (t ≠ 0 ∧ |Complex.arg t| < α)) →
      ‖b t‖ ≤ M_b * (1 + ‖t‖) ^ m_b) :
    IntegrableOn (fun r : ℝ =>
      Complex.exp (-u * (Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ))) *
        ((Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ)) ^ ((κ - 1 : ℝ) : ℂ)) *
        b (Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ)) *
        Complex.exp ((ψ : ℂ) * Complex.I)) (Ioi 0) := by
  let c : ℝ := (u * Complex.exp ((ψ : ℂ) * Complex.I)).re
  have hcont_b : ContinuousOn (fun r : ℝ => b (Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ))) (Ioi 0) :=
    hb_diff.continuousOn.comp (continuousOn_const.mul Complex.continuous_ofReal.continuousOn) fun r hr =>
      Or.inr ⟨mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr (ne_of_gt hr)),
        by rwa [arg_exp_I_mul_real hr (lt_trans hψ hα_lt)]⟩
  have hcont_cpow : ContinuousOn (fun r : ℝ =>
      ((Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ)) ^ ((κ - 1 : ℝ) : ℂ)) *
        Complex.exp ((ψ : ℂ) * Complex.I)) (Ioi 0) := by
    refine ContinuousOn.congr (f := fun r : ℝ =>
      Complex.exp ((κ : ℂ) * ((ψ : ℂ) * Complex.I)) * ((r ^ (κ - 1) : ℝ) : ℂ)) ?_ fun r hr => ?_
    · exact continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_id.rpow_const fun _ hr => Or.inl (ne_of_gt hr)))
    · dsimp only; rw [exp_I_mul_real_cpow_mul hr (lt_trans hψ hα_lt), Complex.ofReal_cpow (le_of_lt hr)]
  have hcont_all : ContinuousOn (fun r : ℝ =>
      Complex.exp (-u * (Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ))) *
        ((Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ)) ^ ((κ - 1 : ℝ) : ℂ)) *
        b (Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ)) *
        Complex.exp ((ψ : ℂ) * Complex.I)) (Ioi 0) := by
    have hrew : (fun r : ℝ =>
        Complex.exp (-u * (Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ))) *
          ((Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ)) ^ ((κ - 1 : ℝ) : ℂ)) *
          b (Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ)) *
          Complex.exp ((ψ : ℂ) * Complex.I)) =
      fun r : ℝ =>
        Complex.exp (-u * (Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ))) *
          (((Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ)) ^ ((κ - 1 : ℝ) : ℂ)) *
            Complex.exp ((ψ : ℂ) * Complex.I)) *
          b (Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ)) := funext fun r => by ring
    rw [hrew]
    exact (((continuous_const.mul (continuous_const.mul Complex.continuous_ofReal)).cexp).continuousOn.mul
      hcont_cpow).mul hcont_b
  refine ((integrable_rpow_mul_poly_exp_neg hκ hu m_b).const_mul M_b).mono'
    (hcont_all.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr_pos : (0 : ℝ) < r := hr
  have hnorm_t : ‖Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ)‖ = r := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  have hb_bd : ‖b (Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ))‖ ≤ M_b * (1 + r) ^ m_b := by
    have h := hb_poly (Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ))
      (Or.inr ⟨mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr hr_pos.ne'),
        by rwa [arg_exp_I_mul_real hr_pos (lt_trans hψ hα_lt)]⟩)
    rwa [hnorm_t] at h
  have hre : (-u * (Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ))).re = -c * r :=
    re_neg_mul_exp_I_mul_real u ψ r
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp, hre,
    norm_exp_I_mul_real_cpow hr_pos, Complex.norm_exp_ofReal_mul_I, mul_one]
  calc Real.exp (-c * r) * r ^ (κ - 1) * ‖b (Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ))‖
      ≤ Real.exp (-c * r) * r ^ (κ - 1) * (M_b * (1 + r) ^ m_b) :=
        mul_le_mul_of_nonneg_left hb_bd (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hr_pos.le _))
    _ = M_b * (Real.exp (-c * r) * r ^ (κ - 1) * (1 + r) ^ m_b) := by ring

theorem laplaceRay_differentiableAt {b : ℂ → ℂ} {κ ψ ρ α M_b : ℝ} {m_b : ℕ} {u : ℂ}
    (hκ : 0 < κ) (hρ : 0 < ρ) (hα : 0 < α) (hα_lt : α < Real.pi) (hM_b : 0 < M_b)
    (hψ : |ψ| < α) (hu : 0 < (u * Complex.exp ((ψ : ℂ) * Complex.I)).re)
    (hb_diff : DifferentiableOn ℂ b (Metric.ball 0 ρ ∪ {t : ℂ | t ≠ 0 ∧ |Complex.arg t| < α}))
    (hb_poly : ∀ t : ℂ, (t ∈ Metric.ball 0 ρ ∨ (t ≠ 0 ∧ |Complex.arg t| < α)) →
      ‖b t‖ ≤ M_b * (1 + ‖t‖) ^ m_b) :
    DifferentiableAt ℂ (laplaceRay b κ ψ) u := by
  let c : ℝ := (u * Complex.exp ((ψ : ℂ) * Complex.I)).re / 2
  have hc : 0 < c := half_pos hu
  let eψ : ℂ := Complex.exp ((ψ : ℂ) * Complex.I)
  have heψ_norm : ‖eψ‖ = 1 := Complex.norm_exp_ofReal_mul_I ψ
  let f : ℂ → ℝ → ℂ := fun w r =>
    Complex.exp (-w * (eψ * (r : ℂ))) * ((eψ * (r : ℂ)) ^ ((κ - 1 : ℝ) : ℂ)) * b (eψ * (r : ℂ)) * eψ
  let f' : ℂ → ℝ → ℂ := fun w r =>
    -(eψ * (r : ℂ)) * Complex.exp (-w * (eψ * (r : ℂ))) *
      ((eψ * (r : ℂ)) ^ ((κ - 1 : ℝ) : ℂ)) * b (eψ * (r : ℂ)) * eψ
  have hmeas : ∀ w : ℂ, AEStronglyMeasurable (f w) (volume.restrict (Ioi 0)) := fun w => by
    have hcont_b : ContinuousOn (fun r : ℝ => b (eψ * (r : ℂ))) (Ioi 0) :=
      hb_diff.continuousOn.comp (continuousOn_const.mul Complex.continuous_ofReal.continuousOn) fun r hr =>
        Or.inr ⟨mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr (ne_of_gt hr)),
          by rwa [arg_exp_I_mul_real hr (lt_trans hψ hα_lt)]⟩
    have hcont_cpow : ContinuousOn (fun r : ℝ => ((eψ * (r : ℂ)) ^ ((κ - 1 : ℝ) : ℂ)) * eψ) (Ioi 0) := by
      refine ContinuousOn.congr (f := fun r : ℝ =>
        Complex.exp ((κ : ℂ) * ((ψ : ℂ) * Complex.I)) * ((r ^ (κ - 1) : ℝ) : ℂ)) ?_ fun r hr => ?_
      · exact continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_id.rpow_const fun _ hr => Or.inl (ne_of_gt hr)))
      · dsimp only; rw [exp_I_mul_real_cpow_mul hr (lt_trans hψ hα_lt), Complex.ofReal_cpow (le_of_lt hr)]
    have hrew : f w = fun r : ℝ => Complex.exp (-w * (eψ * (r : ℂ))) *
        (((eψ * (r : ℂ)) ^ ((κ - 1 : ℝ) : ℂ)) * eψ) * b (eψ * (r : ℂ)) := funext fun r => by dsimp [f]; ring
    rw [hrew]
    exact ((((continuous_const.mul (continuous_const.mul Complex.continuous_ofReal)).cexp).continuousOn.mul
      hcont_cpow).mul hcont_b).aestronglyMeasurable measurableSet_Ioi
  have hmeas' : AEStronglyMeasurable (f' u) (volume.restrict (Ioi 0)) := by
    have hrew : f' u = fun r : ℝ => -(eψ * (r : ℂ)) * f u r := funext fun r => by dsimp [f, f']; ring
    rw [hrew]
    exact ((continuous_const.mul Complex.continuous_ofReal).neg.aestronglyMeasurable).mul (hmeas u)
  have hint_u : Integrable (f u) (volume.restrict (Ioi 0)) :=
    laplaceRay_integrable hκ hρ hα hα_lt hM_b hψ hu hb_diff hb_poly
  have hbd_int : Integrable (fun r : ℝ => M_b * (Real.exp (-c * r) * r ^ (κ - 1) * (1 + r) ^ (m_b + 1)))
      (volume.restrict (Ioi 0)) :=
    (integrable_rpow_mul_poly_exp_neg hκ hc (m_b + 1)).const_mul M_b
  have hstep := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds u hc)
    (Eventually.of_forall hmeas) hint_u hmeas'
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr w hw
      have hr_pos : (0 : ℝ) < r := hr
      have hw_re : c ≤ (w * eψ).re := by
        have hdist : ‖w - u‖ < c := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        have hdiff_norm : ‖w * eψ - u * eψ‖ < c := by
          rw [← sub_mul, norm_mul, heψ_norm, mul_one]; exact hdist
        have habs : |(w * eψ).re - (u * eψ).re| ≤ ‖w * eψ - u * eψ‖ := by
          rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
        have hre_le := (abs_le.mp (habs.trans hdiff_norm.le)).1
        dsimp [c, eψ] at hre_le ⊢
        linarith
      have hnorm_t : ‖eψ * (r : ℂ)‖ = r := by
        rw [norm_mul, heψ_norm, one_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      have hb_bd : ‖b (eψ * (r : ℂ))‖ ≤ M_b * (1 + r) ^ m_b := by
        have h := hb_poly (eψ * (r : ℂ))
          (Or.inr ⟨mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr hr_pos.ne'),
            by rwa [arg_exp_I_mul_real hr_pos (lt_trans hψ hα_lt)]⟩)
        rwa [hnorm_t] at h
      have hre : (-w * (eψ * (r : ℂ))).re = -(w * eψ).re * r :=
        re_neg_mul_exp_I_mul_real w ψ r
      dsimp [f']
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, hnorm_t, Complex.norm_exp, hre,
        norm_exp_I_mul_real_cpow hr_pos, heψ_norm, mul_one]
      calc r * Real.exp (-(w * eψ).re * r) * r ^ (κ - 1) * ‖b (eψ * (r : ℂ))‖
          ≤ r * Real.exp (-c * r) * r ^ (κ - 1) * (M_b * (1 + r) ^ m_b) := by gcongr
        _ ≤ (1 + r) * Real.exp (-c * r) * r ^ (κ - 1) * (M_b * (1 + r) ^ m_b) := by
            gcongr; linarith
        _ = M_b * (Real.exp (-c * r) * r ^ (κ - 1) * (1 + r) ^ (m_b + 1)) := by rw [pow_succ']; ring)
    hbd_int
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _ w _
      dsimp [f, f']
      have h1 : HasDerivAt (fun s : ℂ => -s * (eψ * (r : ℂ))) (-(eψ * (r : ℂ))) w := by
        simpa using ((hasDerivAt_id w).neg.mul_const (eψ * (r : ℂ)))
      refine ((((h1.cexp).mul_const ((eψ * (r : ℂ)) ^ ((κ - 1 : ℝ) : ℂ))).mul_const
        (b (eψ * (r : ℂ)))).mul_const eψ).congr_deriv ?_
      ring)
  exact hstep.2.differentiableAt

theorem laplaceRay_norm_le {b : ℂ → ℂ} {κ ψ ρ α M_b : ℝ} {m_b : ℕ} {u : ℂ}
    (hκ : 0 < κ) (hρ : 0 < ρ) (hα : 0 < α) (hα_lt : α < Real.pi) (hM_b : 0 < M_b)
    (hψ : |ψ| < α) (hu : 0 < (u * Complex.exp ((ψ : ℂ) * Complex.I)).re)
    (hb_diff : DifferentiableOn ℂ b (Metric.ball 0 ρ ∪ {t : ℂ | t ≠ 0 ∧ |Complex.arg t| < α}))
    (hb_poly : ∀ t : ℂ, (t ∈ Metric.ball 0 ρ ∨ (t ≠ 0 ∧ |Complex.arg t| < α)) →
      ‖b t‖ ≤ M_b * (1 + ‖t‖) ^ m_b) :
    let c : ℝ := (u * Complex.exp ((ψ : ℂ) * Complex.I)).re
    ‖laplaceRay b κ ψ u‖ ≤ M_b * (2 : ℝ) ^ m_b *
      (Real.Gamma κ * c ^ (-κ) + Real.Gamma (κ + (m_b : ℝ)) * c ^ (-(κ + (m_b : ℝ)))) := by
  intro c
  unfold laplaceRay
  have hint := laplaceRay_integrable hκ hρ hα hα_lt hM_b hψ hu hb_diff hb_poly
  have h1 := norm_integral_le_integral_norm (f := fun r : ℝ =>
    Complex.exp (-u * (Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ))) *
      ((Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ)) ^ ((κ - 1 : ℝ) : ℂ)) *
      b (Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ)) *
      Complex.exp ((ψ : ℂ) * Complex.I)) (μ := volume.restrict (Ioi 0))
  have hdom_int : IntegrableOn (fun r : ℝ => M_b * (2 : ℝ) ^ m_b *
      (Real.exp (-c * r) * r ^ (κ - 1) + Real.exp (-c * r) * r ^ (κ + (m_b : ℝ) - 1))) (Ioi 0) :=
    ((integrable_rpow_mul_exp_neg hκ hu).add
      (integrable_rpow_mul_exp_neg (by positivity : 0 < κ + (m_b : ℝ)) hu)).const_mul _
  have hle_int : ∫ r in Ioi (0 : ℝ), ‖Complex.exp (-u * (Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ))) *
        ((Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ)) ^ ((κ - 1 : ℝ) : ℂ)) *
        b (Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ)) *
        Complex.exp ((ψ : ℂ) * Complex.I)‖ ≤
      ∫ r in Ioi (0 : ℝ), M_b * (2 : ℝ) ^ m_b *
        (Real.exp (-c * r) * r ^ (κ - 1) + Real.exp (-c * r) * r ^ (κ + (m_b : ℝ) - 1)) := by
    refine setIntegral_mono_on hint.norm hdom_int measurableSet_Ioi fun r hr => ?_
    have hr_pos : (0 : ℝ) < r := hr
    have hnorm_t : ‖Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ)‖ = r := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have hb_bd : ‖b (Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ))‖ ≤ M_b * (1 + r) ^ m_b := by
      have h := hb_poly (Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ))
        (Or.inr ⟨mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr hr_pos.ne'),
          by rwa [arg_exp_I_mul_real hr_pos (lt_trans hψ hα_lt)]⟩)
      rwa [hnorm_t] at h
    have hre : (-u * (Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ))).re = -c * r :=
      re_neg_mul_exp_I_mul_real u ψ r
    have hpoly : (1 + r) ^ m_b ≤ (2 : ℝ) ^ m_b * (1 + r ^ m_b) := by
      by_cases hle1 : r ≤ 1
      · calc (1 + r) ^ m_b ≤ (2 : ℝ) ^ m_b := pow_le_pow_left₀ (by linarith) (by linarith) m_b
          _ ≤ (2 : ℝ) ^ m_b * (1 + r ^ m_b) := by nlinarith [pow_nonneg hr_pos.le m_b, pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) m_b]
      · push Not at hle1
        calc (1 + r) ^ m_b ≤ (2 * r) ^ m_b := pow_le_pow_left₀ (by linarith) (by linarith) m_b
          _ = (2 : ℝ) ^ m_b * r ^ m_b := mul_pow _ _ _
          _ ≤ (2 : ℝ) ^ m_b * (1 + r ^ m_b) := by nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) m_b]
    have hrm : r ^ (κ - 1) * r ^ m_b = r ^ (κ + (m_b : ℝ) - 1) := by
      rw [← Real.rpow_natCast r m_b, ← Real.rpow_add hr_pos]; congr 1; ring
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp, hre,
      norm_exp_I_mul_real_cpow hr_pos, Complex.norm_exp_ofReal_mul_I, mul_one]
    calc Real.exp (-c * r) * r ^ (κ - 1) * ‖b (Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ))‖
        ≤ Real.exp (-c * r) * r ^ (κ - 1) * (M_b * ((2 : ℝ) ^ m_b * (1 + r ^ m_b))) :=
          mul_le_mul_of_nonneg_left (hb_bd.trans (mul_le_mul_of_nonneg_left hpoly hM_b.le))
            (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hr_pos.le _))
      _ = M_b * (2 : ℝ) ^ m_b * (Real.exp (-c * r) * r ^ (κ - 1) +
            Real.exp (-c * r) * (r ^ (κ - 1) * r ^ m_b)) := by ring
      _ = _ := by rw [hrm]
  have heval_gam : ∀ s : ℝ, 0 < s →
      ∫ r in Ioi (0 : ℝ), Real.exp (-c * r) * r ^ (s - 1) = Real.Gamma s * c ^ (-s) := fun s hs => by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi hs hu
    have hrew : (∫ r in Ioi (0 : ℝ), Real.exp (-c * r) * r ^ (s - 1)) =
        ∫ r in Ioi (0 : ℝ), r ^ (s - 1) * Real.exp (-(c * r)) :=
      setIntegral_congr_fun measurableSet_Ioi fun r _ => by rw [neg_mul]; ring
    rw [hrew, h, one_div, Real.inv_rpow hu.le, Real.rpow_neg hu.le]; ring
  calc ‖∫ r in Ioi (0 : ℝ), _‖
      ≤ ∫ r in Ioi (0 : ℝ), ‖_‖ := h1
    _ ≤ ∫ r in Ioi (0 : ℝ), M_b * (2 : ℝ) ^ m_b *
          (Real.exp (-c * r) * r ^ (κ - 1) + Real.exp (-c * r) * r ^ (κ + (m_b : ℝ) - 1)) := hle_int
    _ = M_b * (2 : ℝ) ^ m_b * ((∫ r in Ioi (0 : ℝ), Real.exp (-c * r) * r ^ (κ - 1)) +
          (∫ r in Ioi (0 : ℝ), Real.exp (-c * r) * r ^ (κ + (m_b : ℝ) - 1))) := by
        rw [integral_const_mul, integral_add (integrable_rpow_mul_exp_neg hκ hu)
          (integrable_rpow_mul_exp_neg (by positivity) hu)]
    _ = M_b * (2 : ℝ) ^ m_b *
          (Real.Gamma κ * c ^ (-κ) + Real.Gamma (κ + (m_b : ℝ)) * c ^ (-(κ + (m_b : ℝ)))) := by
        rw [heval_gam κ hκ, heval_gam (κ + (m_b : ℝ)) (by positivity)]

private lemma intervalIntegral_comp_exp_complex {f : ℝ → ℂ} {a b : ℝ}
    (hf : ContinuousOn f (Real.exp '' uIcc a b)) :
    (∫ x in a..b, f (Real.exp x) * (Real.exp x : ℂ)) = ∫ r in Real.exp a..Real.exp b, f r := by
  have hre_f : ContinuousOn (fun r => (f r).re) (Real.exp '' uIcc a b) :=
    Complex.continuous_re.comp_continuousOn hf
  have him_f : ContinuousOn (fun r => (f r).im) (Real.exp '' uIcc a b) :=
    Complex.continuous_im.comp_continuousOn hf
  have h1 := intervalIntegral.integral_comp_mul_deriv' (a := a) (b := b)
    (f := Real.exp) (f' := Real.exp) (g := fun r => (f r).re)
    (fun x _ => Real.hasDerivAt_exp x) Real.continuous_exp.continuousOn hre_f
  have h2 := intervalIntegral.integral_comp_mul_deriv' (a := a) (b := b)
    (f := Real.exp) (f' := Real.exp) (g := fun r => (f r).im)
    (fun x _ => Real.hasDerivAt_exp x) Real.continuous_exp.continuousOn him_f
  have hint_lhs : IntervalIntegrable (fun x => f (Real.exp x) * (Real.exp x : ℂ)) volume a b :=
    ((hf.comp Real.continuous_exp.continuousOn (Set.mapsTo_image _ _)).mul
      (Complex.continuous_ofReal.comp Real.continuous_exp).continuousOn).intervalIntegrable
  have hint_rhs : IntervalIntegrable f volume (Real.exp a) (Real.exp b) := by
    have hsub : uIcc (Real.exp a) (Real.exp b) ⊆ Real.exp '' uIcc a b := by
      intro r hr
      have hpos : 0 < r := lt_of_lt_of_le (lt_min (Real.exp_pos a) (Real.exp_pos b))
        (by simpa [uIcc, min_def] using hr.1)
      refine ⟨Real.log r, ?_, Real.exp_log hpos⟩
      have hmin : min a b ≤ Real.log r := by
        rw [← Real.exp_le_exp, Real.exp_log hpos, Real.exp_strictMono.monotone.map_min]
        exact hr.1
      have hmax : Real.log r ≤ max a b := by
        rw [← Real.exp_le_exp, Real.exp_log hpos, Real.exp_strictMono.monotone.map_max]
        exact hr.2
      exact ⟨hmin, hmax⟩
    exact (hf.mono hsub).intervalIntegrable
  apply Complex.ext
  · rw [← Complex.reCLM_apply, ← Complex.reCLM_apply,
      ← Complex.reCLM.intervalIntegral_comp_comm hint_lhs,
      ← Complex.reCLM.intervalIntegral_comp_comm hint_rhs]
    simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    exact h1
  · rw [← Complex.imCLM_apply, ← Complex.imCLM_apply,
      ← Complex.imCLM.intervalIntegral_comp_comm hint_lhs,
      ← Complex.imCLM.intervalIntegral_comp_comm hint_rhs]
    simp only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_add]
    exact h2

/-- Contour rotation invariance of `laplaceRay` between angles `ψ₁, ψ₂ ∈ (-α, α)` whenever
`Re(u * e^{iψ}) > 0` across the whole closed interval between `ψ₁` and `ψ₂`. -/
theorem laplaceRay_eq_of_angle {b : ℂ → ℂ} {κ ψ₁ ψ₂ ρ α M_b : ℝ} {m_b : ℕ} {u : ℂ}
    (hκ : 0 < κ) (hρ : 0 < ρ) (hα : 0 < α) (hα_lt : α < Real.pi) (hM_b : 0 < M_b)
    (hψ₁ : |ψ₁| < α) (hψ₂ : |ψ₂| < α)
    (hpos : ∀ ψ ∈ uIcc ψ₁ ψ₂, 0 < (u * Complex.exp ((ψ : ℂ) * Complex.I)).re)
    (hb_diff : DifferentiableOn ℂ b (Metric.ball 0 ρ ∪ {t : ℂ | t ≠ 0 ∧ |Complex.arg t| < α}))
    (hb_poly : ∀ t : ℂ, (t ∈ Metric.ball 0 ρ ∨ (t ≠ 0 ∧ |Complex.arg t| < α)) →
      ‖b t‖ ≤ M_b * (1 + ‖t‖) ^ m_b) :
    laplaceRay b κ ψ₁ u = laplaceRay b κ ψ₂ u := by
  have hcomp_ne : (uIcc ψ₁ ψ₂).Nonempty := ⟨ψ₁, left_mem_uIcc⟩
  have hcont_re : ContinuousOn (fun ψ : ℝ => (u * Complex.exp ((ψ : ℂ) * Complex.I)).re) (uIcc ψ₁ ψ₂) :=
    (Complex.continuous_re.comp (continuous_const.mul
      ((Complex.continuous_ofReal.mul continuous_const).cexp))).continuousOn
  obtain ⟨ψ_min, hψ_min_mem, hψ_min_le⟩ := isCompact_uIcc.exists_isMinOn hcomp_ne hcont_re
  let c_min : ℝ := (u * Complex.exp ((ψ_min : ℂ) * Complex.I)).re
  have hc_min : 0 < c_min := hpos ψ_min hψ_min_mem
  let g : ℂ → ℂ := fun ζ =>
    Complex.exp (-u * Complex.exp ζ) * Complex.exp ((κ : ℂ) * ζ) * b (Complex.exp ζ)
  have hg_diff : ∀ a b_x : ℝ, DifferentiableOn ℂ g (uIcc a b_x ×ℂ uIcc ψ₁ ψ₂) := fun a b_x ζ hζ => by
    have hψ_lt : |ζ.im| < α := by
      have him_mem : ζ.im ∈ uIcc ψ₁ ψ₂ := hζ.2
      rw [abs_lt]
      exact ⟨lt_of_lt_of_le (lt_min (abs_lt.mp hψ₁).1 (abs_lt.mp hψ₂).1) him_mem.1,
        lt_of_le_of_lt him_mem.2 (max_lt (abs_lt.mp hψ₁).2 (abs_lt.mp hψ₂).2)⟩
    have harg_exp : |Complex.arg (Complex.exp ζ)| < α := by
      rw [arg_exp_eq_im (lt_trans (neg_lt_neg hα_lt) (abs_lt.mp hψ_lt).1)
        (le_of_lt (lt_trans (abs_lt.mp hψ_lt).2 hα_lt))]
      exact hψ_lt
    have hopen : IsOpen (Metric.ball (0 : ℂ) ρ ∪ {t : ℂ | t ≠ 0 ∧ |Complex.arg t| < α}) := by
      refine Metric.isOpen_ball.union ?_
      rw [isOpen_iff_mem_nhds]
      intro t ht
      have hslit : t ∈ Complex.slitPlane := by
        by_contra hnot
        have hpi : Complex.arg t = Real.pi := by
          simp only [Complex.slitPlane, mem_ofPred_eq, not_or, not_lt, not_ne_iff] at hnot
          exact Complex.arg_eq_pi_iff.mpr ⟨lt_of_le_of_ne hnot.1 (fun h0 => ht.1 (Complex.ext h0 hnot.2)), hnot.2⟩
        have hlt := ht.2
        rw [hpi, abs_of_pos Real.pi_pos] at hlt
        linarith
      have harg_cont : ContinuousAt Complex.arg t := Complex.continuousAt_arg hslit
      have h1 : {z : ℂ | |Complex.arg z| < α} ∈ 𝓝 t :=
        harg_cont.preimage_mem_nhds (isOpen_lt continuous_abs continuous_const |>.mem_nhds ht.2)
      have h2 : {z : ℂ | z ≠ 0} ∈ 𝓝 t := isOpen_ne.mem_nhds ht.1
      exact Filter.inter_mem h2 h1
    have hb_at : DifferentiableAt ℂ b (Complex.exp ζ) :=
      (hb_diff (Complex.exp ζ) (Or.inr ⟨Complex.exp_ne_zero ζ, harg_exp⟩)).differentiableAt
        (hopen.mem_nhds (Or.inr ⟨Complex.exp_ne_zero ζ, harg_exp⟩))
    exact (((((Complex.differentiableAt_exp.const_mul (-u)).cexp).mul
      ((differentiableAt_id.const_mul (κ : ℂ)).cexp)).mul
      (hb_at.comp ζ Complex.differentiableAt_exp)).differentiableWithinAt)
  have hhoriz : ∀ (ψ : ℝ) (a b_x : ℝ), |ψ| < α →
      (∫ x in a..b_x, g ((x : ℂ) + (ψ : ℂ) * Complex.I)) =
      ∫ r in Real.exp a..Real.exp b_x,
        Complex.exp (-u * (Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ))) *
          ((Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ)) ^ ((κ - 1 : ℝ) : ℂ)) *
          b (Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ)) *
          Complex.exp ((ψ : ℂ) * Complex.I) := fun ψ a b_x hψ => by
    let F_ψ : ℝ → ℂ := fun r =>
      Complex.exp (-u * (Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ))) *
        ((Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ)) ^ ((κ - 1 : ℝ) : ℂ)) *
        b (Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ)) *
        Complex.exp ((ψ : ℂ) * Complex.I)
    have hcont_F : ContinuousOn F_ψ (Real.exp '' uIcc a b_x) := by
      have hsub : Real.exp '' uIcc a b_x ⊆ Ioi (0 : ℝ) := fun r ⟨x, _, hx⟩ => hx ▸ Real.exp_pos x
      refine ContinuousOn.mono ?_ hsub
      have hcont_b : ContinuousOn (fun r : ℝ => b (Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ))) (Ioi 0) :=
        hb_diff.continuousOn.comp (continuousOn_const.mul Complex.continuous_ofReal.continuousOn) fun r hr =>
          Or.inr ⟨mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr (ne_of_gt hr)),
            by rwa [arg_exp_I_mul_real hr (lt_trans hψ hα_lt)]⟩
      have hcont_cpow : ContinuousOn (fun r : ℝ =>
          ((Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ)) ^ ((κ - 1 : ℝ) : ℂ)) *
            Complex.exp ((ψ : ℂ) * Complex.I)) (Ioi 0) := by
        refine ContinuousOn.congr (f := fun r : ℝ =>
          Complex.exp ((κ : ℂ) * ((ψ : ℂ) * Complex.I)) * ((r ^ (κ - 1) : ℝ) : ℂ)) ?_ fun r hr => ?_
        · exact continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
            (continuousOn_id.rpow_const fun _ hr => Or.inl (ne_of_gt hr)))
        · dsimp only; rw [exp_I_mul_real_cpow_mul hr (lt_trans hψ hα_lt), Complex.ofReal_cpow (le_of_lt hr)]
      have hrew : F_ψ = fun r : ℝ =>
          Complex.exp (-u * (Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ))) *
            (((Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ)) ^ ((κ - 1 : ℝ) : ℂ)) *
              Complex.exp ((ψ : ℂ) * Complex.I)) *
            b (Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ)) := funext fun r => by dsimp [F_ψ]; ring
      rw [hrew]
      exact (((continuous_const.mul (continuous_const.mul Complex.continuous_ofReal)).cexp).continuousOn.mul
        hcont_cpow).mul hcont_b
    rw [← intervalIntegral_comp_exp_complex hcont_F]
    refine intervalIntegral.integral_congr fun x _ => ?_
    dsimp [g, F_ψ]
    have hrexp : Complex.exp ((x : ℂ) + (ψ : ℂ) * Complex.I) =
        Complex.exp ((ψ : ℂ) * Complex.I) * (Real.exp x : ℂ) := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, mul_comm]
    rw [hrexp]
    have hcp := exp_I_mul_real_cpow_mul (Real.exp_pos x) (lt_trans hψ hα_lt) (κ := κ)
    have hcp2 : ((Real.exp x : ℂ) ^ ((κ - 1 : ℝ) : ℂ)) * (Real.exp x : ℂ) =
        Complex.exp ((κ : ℂ) * (x : ℂ)) := by
      rw [← Complex.ofReal_cpow (Real.exp_pos x).le, ← Complex.ofReal_mul,
        ← Real.rpow_add_one (Real.exp_pos x).ne', sub_add_cancel,
        Real.rpow_def_of_pos (Real.exp_pos x), Real.log_exp, mul_comm x κ,
        Complex.ofReal_exp, Complex.ofReal_mul]
    have hmid : Complex.exp ((κ : ℂ) * ((ψ : ℂ) * Complex.I)) * Complex.exp ((κ : ℂ) * (x : ℂ)) =
        (Complex.exp ((ψ : ℂ) * Complex.I) * (Real.exp x : ℂ)) ^ ((κ - 1 : ℝ) : ℂ) *
          Complex.exp ((ψ : ℂ) * Complex.I) * (Real.exp x : ℂ) := by
      rw [← hcp2, ← mul_assoc, ← hcp]
    calc Complex.exp (-u * (Complex.exp ((ψ : ℂ) * Complex.I) * (Real.exp x : ℂ))) *
            Complex.exp ((κ : ℂ) * ((x : ℂ) + (ψ : ℂ) * Complex.I)) *
            b (Complex.exp ((ψ : ℂ) * Complex.I) * (Real.exp x : ℂ))
        = Complex.exp (-u * (Complex.exp ((ψ : ℂ) * Complex.I) * (Real.exp x : ℂ))) *
            (Complex.exp ((κ : ℂ) * ((ψ : ℂ) * Complex.I)) * Complex.exp ((κ : ℂ) * (x : ℂ))) *
            b (Complex.exp ((ψ : ℂ) * Complex.I) * (Real.exp x : ℂ)) := by
          rw [mul_add, Complex.exp_add, mul_comm (Complex.exp ((κ : ℂ) * (x : ℂ)))]
      _ = Complex.exp (-u * (Complex.exp ((ψ : ℂ) * Complex.I) * (Real.exp x : ℂ))) *
            ((Complex.exp ((ψ : ℂ) * Complex.I) * (Real.exp x : ℂ)) ^ ((κ - 1 : ℝ) : ℂ) *
              Complex.exp ((ψ : ℂ) * Complex.I) * (Real.exp x : ℂ)) *
            b (Complex.exp ((ψ : ℂ) * Complex.I) * (Real.exp x : ℂ)) := by
          rw [hmid]
      _ = _ := by ring
  have htend_ray : ∀ ψ : ℝ, |ψ| < α → 0 < (u * Complex.exp ((ψ : ℂ) * Complex.I)).re →
      Tendsto (fun n : ℕ => ∫ x in (-(n : ℝ))..(n : ℝ), g ((x : ℂ) + (ψ : ℂ) * Complex.I))
        atTop (𝓝 (laplaceRay b κ ψ u)) := fun ψ hψ hψ_pos => by
    let F_ψ : ℝ → ℂ := fun r =>
      Complex.exp (-u * (Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ))) *
        ((Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ)) ^ ((κ - 1 : ℝ) : ℂ)) *
        b (Complex.exp ((ψ : ℂ) * Complex.I) * (r : ℂ)) *
        Complex.exp ((ψ : ℂ) * Complex.I)
    have hF_int : IntegrableOn F_ψ (Ioi 0) :=
      laplaceRay_integrable hκ hρ hα hα_lt hM_b hψ hψ_pos hb_diff hb_poly
    have hrew : (fun n : ℕ => ∫ x in (-(n : ℝ))..(n : ℝ), g ((x : ℂ) + (ψ : ℂ) * Complex.I)) =
        fun n : ℕ => ∫ r in Ioi (0 : ℝ), (Ioc (Real.exp (-(n : ℝ))) (Real.exp (n : ℝ))).indicator F_ψ r := by
      ext n
      rw [hhoriz ψ (-(n : ℝ)) (n : ℝ) hψ,
        intervalIntegral.integral_of_le (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])),
        setIntegral_indicator measurableSet_Ioc]
      have hinter : Ioi (0 : ℝ) ∩ Ioc (Real.exp (-(n : ℝ))) (Real.exp (n : ℝ)) =
          Ioc (Real.exp (-(n : ℝ))) (Real.exp (n : ℝ)) :=
        Set.inter_eq_right.mpr fun r hr => lt_trans (Real.exp_pos _) hr.1
      rw [hinter]
    rw [hrew]
    refine tendsto_integral_of_dominated_convergence (fun r => ‖F_ψ r‖)
      (fun n => hF_int.aestronglyMeasurable.indicator measurableSet_Ioc) hF_int.norm
      (fun n => ae_of_all _ fun r => by
        by_cases hr : r ∈ Ioc (Real.exp (-(n : ℝ))) (Real.exp (n : ℝ))
        · simp [hr]
        · simp [hr, norm_nonneg]) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr_pos : (0 : ℝ) < r := hr
    have hev : ∀ᶠ n : ℕ in atTop, r ∈ Ioc (Real.exp (-(n : ℝ))) (Real.exp (n : ℝ)) := by
      have h1 : ∀ᶠ n : ℕ in atTop, Real.exp (-(n : ℝ)) < r :=
        (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).eventually
          (gt_mem_nhds hr_pos)
      have h2 : ∀ᶠ n : ℕ in atTop, r ≤ Real.exp (n : ℝ) :=
        (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).eventually (Ici_mem_atTop r)
      filter_upwards [h1, h2] with n hn1 hn2 using ⟨hn1, hn2⟩
    exact tendsto_const_nhds.congr' (hev.mono fun n hn => (Set.indicator_of_mem hn F_ψ).symm)
  have hg_vert_bd : ∀ (x : ℝ) (ψ : ℝ), ψ ∈ uIcc ψ₁ ψ₂ →
      ‖g ((x : ℂ) + (ψ : ℂ) * Complex.I)‖ ≤
        M_b * Real.exp (-c_min * Real.exp x) * Real.exp (κ * x) * (1 + Real.exp x) ^ m_b := fun x ψ hψ => by
    dsimp [g]
    have hψ_lt : |ψ| < α := by
      rw [abs_lt]
      exact ⟨lt_of_lt_of_le (lt_min (abs_lt.mp hψ₁).1 (abs_lt.mp hψ₂).1) hψ.1,
        lt_of_le_of_lt hψ.2 (max_lt (abs_lt.mp hψ₁).2 (abs_lt.mp hψ₂).2)⟩
    have hrexp : Complex.exp ((x : ℂ) + (ψ : ℂ) * Complex.I) =
        Complex.exp ((ψ : ℂ) * Complex.I) * (Real.exp x : ℂ) := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, mul_comm]
    have hnorm_e : ‖Complex.exp ((x : ℂ) + (ψ : ℂ) * Complex.I)‖ = Real.exp x := by
      rw [Complex.norm_exp]; simp
    have hre1 : (-u * Complex.exp ((x : ℂ) + (ψ : ℂ) * Complex.I)).re ≤ -c_min * Real.exp x := by
      rw [hrexp, re_neg_mul_exp_I_mul_real u ψ (Real.exp x)]
      have hge : c_min ≤ (u * Complex.exp ((ψ : ℂ) * Complex.I)).re := hψ_min_le hψ
      nlinarith [Real.exp_pos x]
    have hre2 : ((κ : ℂ) * ((x : ℂ) + (ψ : ℂ) * Complex.I)).re = κ * x := by
      simp [Complex.mul_re]
    have hb_bd : ‖b (Complex.exp ((x : ℂ) + (ψ : ℂ) * Complex.I))‖ ≤ M_b * (1 + Real.exp x) ^ m_b := by
      rw [← hnorm_e]
      exact hb_poly _ (Or.inr ⟨Complex.exp_ne_zero _, by
        rw [arg_exp_eq_im (by simp; exact lt_trans (neg_lt_neg hα_lt) (abs_lt.mp hψ_lt).1)
          (by simp; exact le_of_lt (lt_trans (abs_lt.mp hψ_lt).2 hα_lt))]
        simpa using hψ_lt⟩)
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, hre2]
    calc Real.exp (-u * Complex.exp ((x : ℂ) + (ψ : ℂ) * Complex.I)).re * Real.exp (κ * x) *
            ‖b (Complex.exp ((x : ℂ) + (ψ : ℂ) * Complex.I))‖
        ≤ Real.exp (-c_min * Real.exp x) * Real.exp (κ * x) * (M_b * (1 + Real.exp x) ^ m_b) := by
          gcongr
      _ = M_b * Real.exp (-c_min * Real.exp x) * Real.exp (κ * x) * (1 + Real.exp x) ^ m_b := by ring
  have hrect : ∀ n : ℕ,
      (∫ x in (-(n : ℝ))..(n : ℝ), g ((x : ℂ) + (ψ₁ : ℂ) * Complex.I)) -
      (∫ x in (-(n : ℝ))..(n : ℝ), g ((x : ℂ) + (ψ₂ : ℂ) * Complex.I)) =
      Complex.I * (∫ ψ in ψ₁..ψ₂, g ((-(n : ℝ) : ℂ) + (ψ : ℂ) * Complex.I)) -
      Complex.I * (∫ ψ in ψ₁..ψ₂, g (((n : ℝ) : ℂ) + (ψ : ℂ) * Complex.I)) := fun n => by
    have hc := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g
      ((-(n : ℝ) : ℂ) + (ψ₁ : ℂ) * Complex.I) (((n : ℝ) : ℂ) + (ψ₂ : ℂ) * Complex.I)
      (by
        simpa [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] using hg_diff (-(n : ℝ)) (n : ℝ))
    simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.ofReal_neg, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, zero_add, add_zero, neg_zero, smul_eq_mul] at hc
    linear_combination hc
  have hleft_zero : Tendsto (fun n : ℕ =>
      Complex.I * (∫ ψ in ψ₁..ψ₂, g ((-(n : ℝ) : ℂ) + (ψ : ℂ) * Complex.I))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd : ∀ n : ℕ, ‖Complex.I * (∫ ψ in ψ₁..ψ₂, g ((-(n : ℝ) : ℂ) + (ψ : ℂ) * Complex.I))‖ ≤
        (|ψ₂ - ψ₁| * M_b * (2 : ℝ) ^ m_b) * Real.exp (-κ * (n : ℝ)) := fun n => by
      rw [norm_mul, Complex.norm_I, one_mul]
      have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const (a := ψ₁) (b := ψ₂)
        (C := M_b * (2 : ℝ) ^ m_b * Real.exp (-κ * (n : ℝ))) fun ψ hψ => by
          have hmem : ψ ∈ uIcc ψ₁ ψ₂ := Set.Ioc_subset_Icc_self hψ
          have h1 := hg_vert_bd (-(n : ℝ)) ψ hmem
          have hexp_le1 : Real.exp (-(n : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
          have hexp_c : Real.exp (-c_min * Real.exp (-(n : ℝ))) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [Real.exp_pos (-(n : ℝ))])
          calc ‖g ((-(n : ℝ) : ℂ) + (ψ : ℂ) * Complex.I)‖
              ≤ M_b * Real.exp (-c_min * Real.exp (-(n : ℝ))) * Real.exp (κ * (-(n : ℝ))) *
                  (1 + Real.exp (-(n : ℝ))) ^ m_b := by simpa using h1
            _ ≤ M_b * 1 * Real.exp (-κ * (n : ℝ)) * (1 + 1) ^ m_b := by
                rw [show κ * (-(n : ℝ)) = -κ * (n : ℝ) by ring]; gcongr
            _ = M_b * (2 : ℝ) ^ m_b * Real.exp (-κ * (n : ℝ)) := by norm_num; ring
      calc ‖∫ ψ in ψ₁..ψ₂, g ((-(n : ℝ) : ℂ) + (ψ : ℂ) * Complex.I)‖
          ≤ M_b * (2 : ℝ) ^ m_b * Real.exp (-κ * (n : ℝ)) * |ψ₂ - ψ₁| := hint_bd
        _ = (|ψ₂ - ψ₁| * M_b * (2 : ℝ) ^ m_b) * Real.exp (-κ * (n : ℝ)) := by ring
    refine squeeze_zero (fun _ => norm_nonneg _) hbd ?_
    have h0 : Tendsto (fun n : ℕ => Real.exp (-κ * (n : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hκ)).congr fun n => by
          dsimp only [Function.comp]; ring)
    simpa using h0.const_mul (|ψ₂ - ψ₁| * M_b * (2 : ℝ) ^ m_b)
  have hright_zero : Tendsto (fun n : ℕ =>
      Complex.I * (∫ ψ in ψ₁..ψ₂, g (((n : ℝ) : ℂ) + (ψ : ℂ) * Complex.I))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let K_pow : ℕ := Nat.ceil κ + m_b
    have hbd : ∀ n : ℕ, ‖Complex.I * (∫ ψ in ψ₁..ψ₂, g (((n : ℝ) : ℂ) + (ψ : ℂ) * Complex.I))‖ ≤
        (|ψ₂ - ψ₁| * M_b * (2 : ℝ) ^ m_b) * ((Real.exp (n : ℝ)) ^ K_pow * Real.exp (-c_min * Real.exp (n : ℝ))) := fun n => by
      rw [norm_mul, Complex.norm_I, one_mul]
      have hge1 : (1 : ℝ) ≤ Real.exp (n : ℝ) := Real.one_le_exp (Nat.cast_nonneg n)
      have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const (a := ψ₁) (b := ψ₂)
        (C := M_b * (2 : ℝ) ^ m_b * ((Real.exp (n : ℝ)) ^ K_pow * Real.exp (-c_min * Real.exp (n : ℝ)))) fun ψ hψ => by
          have hmem : ψ ∈ uIcc ψ₁ ψ₂ := Set.Ioc_subset_Icc_self hψ
          have h1 := hg_vert_bd (n : ℝ) ψ hmem
          have hκ_le : Real.exp (κ * (n : ℝ)) ≤ (Real.exp (n : ℝ)) ^ (Nat.ceil κ) := by
            rw [← Real.exp_nat_mul]
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.le_ceil κ) (Nat.cast_nonneg n))
          have h1e : (1 + Real.exp (n : ℝ)) ^ m_b ≤ (2 : ℝ) ^ m_b * (Real.exp (n : ℝ)) ^ m_b := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) m_b
          calc ‖g (((n : ℝ) : ℂ) + (ψ : ℂ) * Complex.I)‖
              ≤ M_b * Real.exp (-c_min * Real.exp (n : ℝ)) * Real.exp (κ * (n : ℝ)) *
                  (1 + Real.exp (n : ℝ)) ^ m_b := h1
            _ ≤ M_b * Real.exp (-c_min * Real.exp (n : ℝ)) * (Real.exp (n : ℝ)) ^ (Nat.ceil κ) *
                  ((2 : ℝ) ^ m_b * (Real.exp (n : ℝ)) ^ m_b) := by gcongr
            _ = M_b * (2 : ℝ) ^ m_b * ((Real.exp (n : ℝ)) ^ K_pow * Real.exp (-c_min * Real.exp (n : ℝ))) := by
                dsimp [K_pow]; rw [pow_add]; ring
      calc ‖∫ ψ in ψ₁..ψ₂, g (((n : ℝ) : ℂ) + (ψ : ℂ) * Complex.I)‖
          ≤ M_b * (2 : ℝ) ^ m_b * ((Real.exp (n : ℝ)) ^ K_pow * Real.exp (-c_min * Real.exp (n : ℝ))) * |ψ₂ - ψ₁| := hint_bd
        _ = (|ψ₂ - ψ₁| * M_b * (2 : ℝ) ^ m_b) *
              ((Real.exp (n : ℝ)) ^ K_pow * Real.exp (-c_min * Real.exp (n : ℝ))) := by ring
    refine squeeze_zero (fun _ => norm_nonneg _) hbd ?_
    have h0 : Tendsto (fun t : ℝ => t ^ K_pow * Real.exp (-c_min * t)) atTop (𝓝 0) := by
      have hbase := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero K_pow).comp (tendsto_id.const_mul_atTop hc_min)
      have hrew : (fun t : ℝ => t ^ K_pow * Real.exp (-c_min * t)) =
          fun t : ℝ => c_min⁻¹ ^ K_pow * ((c_min * t) ^ K_pow * Real.exp (-(c_min * t))) := by
        ext t
        have hmul : c_min⁻¹ ^ K_pow * (c_min * t) ^ K_pow = t ^ K_pow := by
          rw [← mul_pow, ← mul_assoc, inv_mul_cancel₀ hc_min.ne', one_mul]
        rw [← mul_assoc, hmul, neg_mul]
      rw [hrew]; simpa using hbase.const_mul (c_min⁻¹ ^ K_pow)
    have hcomp := h0.comp (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using hcomp.const_mul (|ψ₂ - ψ₁| * M_b * (2 : ℝ) ^ m_b)
  have hlhs := (htend_ray ψ₁ hψ₁ (hpos ψ₁ left_mem_uIcc)).sub (htend_ray ψ₂ hψ₂ (hpos ψ₂ right_mem_uIcc))
  have hrhs : Tendsto (fun n : ℕ =>
      (∫ x in (-(n : ℝ))..(n : ℝ), g ((x : ℂ) + (ψ₁ : ℂ) * Complex.I)) -
      (∫ x in (-(n : ℝ))..(n : ℝ), g ((x : ℂ) + (ψ₂ : ℂ) * Complex.I))) atTop (𝓝 0) := by
    simp_rw [hrect]; simpa using hleft_zero.sub hright_zero
  exact sub_eq_zero.mp (tendsto_nhds_unique hlhs hrhs)

/-- On the positive real axis, `laplaceSector b κ α` equals the unrotated ray `laplaceRay b κ 0`. -/
theorem laplaceSector_eq_ray_zero (b : ℂ → ℂ) (κ α : ℝ) {r : ℝ} (hr : 0 < r) :
    laplaceSector b κ α (r : ℂ) = laplaceRay b κ 0 (r : ℂ) := by
  unfold laplaceSector
  rw [Complex.arg_ofReal_of_nonneg hr.le]
  have h1 : ¬ ((0 : ℝ) ≤ -(Real.pi / 4)) := by linarith [Real.pi_pos]
  have h2 : ¬ (Real.pi / 4 ≤ (0 : ℝ)) := by linarith [Real.pi_pos]
  simp [h1, h2]

private lemma arg_angle_choice {α : ℝ} (hα : 0 < α) (hα4 : α ≤ Real.pi / 4) {u : ℂ}
    (hu : u ≠ 0) (harg : |Complex.arg u| < Real.pi / 2 + α / 2) :
    let ψ : ℝ := if Complex.arg u ≤ -(Real.pi / 4) then α / 2
      else if Real.pi / 4 ≤ Complex.arg u then -(α / 2) else 0
    |ψ| < α ∧ 0 < (u * Complex.exp ((ψ : ℂ) * Complex.I)).re ∧
    |Complex.arg u + ψ| < Real.pi / 2 := by
  intro ψ
  have harg_bd := abs_lt.mp harg
  have hcos_pos : ∀ θ : ℝ, |θ| < Real.pi / 2 → 0 < Real.cos θ := fun θ hθ =>
    Real.cos_pos_of_mem_Ioo ⟨(abs_lt.mp hθ).1, (abs_lt.mp hθ).2⟩
  dsimp only [ψ]
  split_ifs with h1 h2
  · have habs : |Complex.arg u + α / 2| < Real.pi / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    refine ⟨by rw [abs_of_pos (half_pos hα)]; linarith, ?_, habs⟩
    rw [re_mul_exp_I_eq]; exact mul_pos (norm_pos_iff.mpr hu) (hcos_pos _ habs)
  · have habs : |Complex.arg u + -(α / 2)| < Real.pi / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    refine ⟨by rw [abs_neg, abs_of_pos (half_pos hα)]; linarith, ?_, habs⟩
    rw [re_mul_exp_I_eq]; exact mul_pos (norm_pos_iff.mpr hu) (hcos_pos _ habs)
  · push Not at h1 h2
    have habs : |Complex.arg u + 0| < Real.pi / 2 := by rw [add_zero]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
    refine ⟨by simpa using hα, ?_, habs⟩
    rw [re_mul_exp_I_eq]; exact mul_pos (norm_pos_iff.mpr hu) (hcos_pos _ habs)

/-- `laplaceSector b κ α` is holomorphic on the wide symmetric sector `{u ≠ 0 | |arg u| < π/2 + α/2}`. -/
theorem laplaceSector_differentiableAt {b : ℂ → ℂ} {κ ρ α M_b : ℝ} {m_b : ℕ} {u : ℂ}
    (hκ : 0 < κ) (hρ : 0 < ρ) (hα : 0 < α) (hα4 : α ≤ Real.pi / 4) (hM_b : 0 < M_b)
    (hu : u ≠ 0) (harg : |Complex.arg u| < Real.pi / 2 + α / 2)
    (hb_diff : DifferentiableOn ℂ b (Metric.ball 0 ρ ∪ {t : ℂ | t ≠ 0 ∧ |Complex.arg t| < α}))
    (hb_poly : ∀ t : ℂ, (t ∈ Metric.ball 0 ρ ∨ (t ≠ 0 ∧ |Complex.arg t| < α)) →
      ‖b t‖ ≤ M_b * (1 + ‖t‖) ^ m_b) :
    DifferentiableAt ℂ (laplaceSector b κ α) u := by
  have hα_lt : α < Real.pi := by linarith [Real.pi_pos]
  let ψ₀ : ℝ := if Complex.arg u ≤ -(Real.pi / 4) then α / 2
    else if Real.pi / 4 ≤ Complex.arg u then -(α / 2) else 0
  obtain ⟨hψ₀_lt, hu_re, harg_sum⟩ := arg_angle_choice hα hα4 hu harg
  have hdiff_ray : DifferentiableAt ℂ (laplaceRay b κ ψ₀) u :=
    laplaceRay_differentiableAt hκ hρ hα hα_lt hM_b hψ₀_lt hu_re hb_diff hb_poly
  have hslit : u ∈ Complex.slitPlane := by
    by_contra hnot
    have hpi : Complex.arg u = Real.pi := by
      simp only [Complex.slitPlane, mem_ofPred_eq, not_or, not_lt, not_ne_iff] at hnot
      exact Complex.arg_eq_pi_iff.mpr ⟨lt_of_le_of_ne hnot.1 (fun h0 => hu (Complex.ext h0 hnot.2)), hnot.2⟩
    rw [hpi, abs_of_pos Real.pi_pos] at harg; linarith [Real.pi_pos]
  have hcont_arg : ContinuousAt Complex.arg u := Complex.continuousAt_arg hslit
  have hev : ∀ᶠ w in 𝓝 u, laplaceSector b κ α w = laplaceRay b κ ψ₀ w := by
    have hnb_ne : ∀ᶠ w in 𝓝 u, w ≠ 0 := isOpen_ne.mem_nhds hu
    have hnb1 : ∀ᶠ w in 𝓝 u, |Complex.arg w - Complex.arg u| < Real.pi / 8 := by
      have hopen1 : IsOpen {x : ℝ | |x - Complex.arg u| < Real.pi / 8} :=
        isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
      exact hcont_arg.preimage_mem_nhds (hopen1.mem_nhds (by simp [Real.pi_pos]))
    have hnb2 : ∀ᶠ w in 𝓝 u, |Complex.arg w| < Real.pi / 2 + α / 2 := by
      have hopen2 : IsOpen {x : ℝ | |x| < Real.pi / 2 + α / 2} :=
        isOpen_lt continuous_abs continuous_const
      exact hcont_arg.preimage_mem_nhds (hopen2.mem_nhds harg)
    filter_upwards [hnb_ne, hnb1, hnb2] with w hw hw_close hw_arg
    let ψw : ℝ := if Complex.arg w ≤ -(Real.pi / 4) then α / 2
      else if Real.pi / 4 ≤ Complex.arg w then -(α / 2) else 0
    have hsec_w : laplaceSector b κ α w = laplaceRay b κ ψw w := by
      unfold laplaceSector; dsimp [ψw]; split_ifs <;> rfl
    rw [hsec_w]
    by_cases hsame : ψw = ψ₀
    · rw [hsame]
    · obtain ⟨hψw_lt, _, _⟩ := arg_angle_choice hα hα4 hw hw_arg
      refine laplaceRay_eq_of_angle hκ hρ hα hα_lt hM_b hψw_lt hψ₀_lt ?_ hb_diff hb_poly
      intro ψ hψ_mem
      rw [re_mul_exp_I_eq]
      refine mul_pos (norm_pos_iff.mpr hw) (Real.cos_pos_of_mem_Ioo ?_)
      have hclose_bd := abs_lt.mp hw_close
      have hψw_le : |ψw| ≤ α / 2 := by
        dsimp [ψw]; split_ifs <;> simp [abs_of_pos (half_pos hα), (half_pos hα).le]
      have hψ₀_le : |ψ₀| ≤ α / 2 := by
        dsimp [ψ₀]; split_ifs <;> simp [abs_of_pos (half_pos hα), (half_pos hα).le]
      have hψ_bd : |ψ| ≤ α / 2 := abs_le.mpr
        ⟨le_trans (le_min (abs_le.mp hψw_le).1 (abs_le.mp hψ₀_le).1) hψ_mem.1,
         le_trans hψ_mem.2 (max_le (abs_le.mp hψw_le).2 (abs_le.mp hψ₀_le).2)⟩
      -- Note `ψw ≠ ψ₀` implies `|arg u|` is within `π/8` of `π/4`, hence `|arg w| < 3π/8 + π/8`?
      -- Even tighter: if `ψw ≠ ψ₀`, then `arg u` and `arg w` straddle `±π/4`, so `|arg w| ≤ π/4 + π/8 = 3π/8`!
      have harg_w_small : |Complex.arg w| < 3 * Real.pi / 8 := by
        dsimp [ψw, ψ₀] at hsame
        split_ifs at hsame with h1 h2 h3 h4 h5 h6
        all_goals first
          | exact (hsame rfl).elim
          | exact abs_lt.mpr ⟨by linarith, by linarith⟩
      exact ⟨by linarith [(abs_lt.mp harg_w_small).1, (abs_le.mp hψ_bd).1],
        by linarith [(abs_lt.mp harg_w_small).2, (abs_le.mp hψ_bd).2]⟩
  exact hdiff_ray.congr_of_eventuallyEq hev

/-- Uniform inverse-power bound on `laplaceSector b κ α` across `{‖u‖ ≥ 1, |arg u| ≤ π/2 + α/4}`. -/
theorem laplaceSector_norm_le {b : ℂ → ℂ} {κ ρ α M_b : ℝ} {m_b : ℕ}
    (hκ : 0 < κ) (hρ : 0 < ρ) (hα : 0 < α) (hα4 : α ≤ Real.pi / 4) (hM_b : 0 < M_b)
    (hb_diff : DifferentiableOn ℂ b (Metric.ball 0 ρ ∪ {t : ℂ | t ≠ 0 ∧ |Complex.arg t| < α}))
    (hb_poly : ∀ t : ℂ, (t ∈ Metric.ball 0 ρ ∨ (t ≠ 0 ∧ |Complex.arg t| < α)) →
      ‖b t‖ ≤ M_b * (1 + ‖t‖) ^ m_b) :
    ∃ C_u : ℝ, 0 < C_u ∧ ∀ u : ℂ, 1 ≤ ‖u‖ → |Complex.arg u| ≤ Real.pi / 2 + α / 4 →
      ‖laplaceSector b κ α u‖ ≤ C_u * ‖u‖ ^ (-κ) := by
  have hα_lt : α < Real.pi := by linarith [Real.pi_pos]
  let s₀ : ℝ := Real.sin (α / 4)
  have hs₀ : 0 < s₀ := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  let C_u : ℝ := M_b * (2 : ℝ) ^ m_b *
    (Real.Gamma κ * s₀ ^ (-κ) + Real.Gamma (κ + (m_b : ℝ)) * s₀ ^ (-(κ + (m_b : ℝ))))
  have hC_u : 0 < C_u := by
    dsimp [C_u]
    exact mul_pos (mul_pos hM_b (pow_pos zero_lt_two _))
      (add_pos (mul_pos (Real.Gamma_pos_of_pos hκ) (Real.rpow_pos_of_pos hs₀ _))
        (mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.rpow_pos_of_pos hs₀ _)))
  refine ⟨C_u, hC_u, fun u hu1 harg => ?_⟩
  have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le zero_lt_one hu1
  have hu_ne : u ≠ 0 := norm_pos_iff.mp hu_pos
  let ψ : ℝ := if Complex.arg u ≤ -(Real.pi / 4) then α / 2
    else if Real.pi / 4 ≤ Complex.arg u then -(α / 2) else 0
  have harg_lt : |Complex.arg u| < Real.pi / 2 + α / 2 := lt_of_le_of_lt harg (by linarith)
  obtain ⟨hψ_lt, hu_re, _⟩ := arg_angle_choice hα hα4 hu_ne harg_lt
  have hcos_ge : s₀ ≤ Real.cos (Complex.arg u + ψ) := by
    have habs_le : |Complex.arg u + ψ| ≤ Real.pi / 2 - α / 4 := by
      dsimp [ψ]
      have hb := abs_le.mp harg
      split_ifs with h1 h2
      · exact abs_le.mpr ⟨by linarith, by linarith⟩
      · exact abs_le.mpr ⟨by linarith, by linarith⟩
      · push Not at h1 h2; exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [← Real.cos_abs (Complex.arg u + ψ)]
    have hcos_eq : s₀ = Real.cos (Real.pi / 2 - α / 4) := (Real.cos_pi_div_two_sub _).symm
    rw [hcos_eq]
    exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, by linarith⟩
      ⟨by linarith, by linarith⟩ habs_le
  have hc_ge : s₀ * ‖u‖ ≤ (u * Complex.exp ((ψ : ℂ) * Complex.I)).re := by
    rw [re_mul_exp_I_eq]; nlinarith
  have hstep := laplaceRay_norm_le hκ hρ hα hα_lt hM_b hψ_lt hu_re hb_diff hb_poly
  have hsec_u : laplaceSector b κ α u = laplaceRay b κ ψ u := by
    unfold laplaceSector; dsimp [ψ]; split_ifs <;> rfl
  rw [hsec_u]
  set c : ℝ := (u * Complex.exp ((ψ : ℂ) * Complex.I)).re
  have h1 : c ^ (-κ) ≤ (s₀ * ‖u‖) ^ (-κ) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos hs₀ hu_pos) hc_ge (by linarith)
  have h2 : c ^ (-(κ + (m_b : ℝ))) ≤ (s₀ * ‖u‖) ^ (-(κ + (m_b : ℝ))) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos hs₀ hu_pos) hc_ge (by linarith)
  have hu_pow_le : ‖u‖ ^ (-(κ + (m_b : ℝ))) ≤ ‖u‖ ^ (-κ) :=
    Real.rpow_le_rpow_of_exponent_le hu1 (by linarith [Nat.cast_nonneg (α := ℝ) m_b])
  rw [Real.mul_rpow hs₀.le hu_pos.le] at h1 h2
  calc ‖laplaceRay b κ ψ u‖
      ≤ M_b * (2 : ℝ) ^ m_b * (Real.Gamma κ * c ^ (-κ) + Real.Gamma (κ + (m_b : ℝ)) * c ^ (-(κ + (m_b : ℝ)))) := hstep
    _ ≤ M_b * (2 : ℝ) ^ m_b * (Real.Gamma κ * (s₀ ^ (-κ) * ‖u‖ ^ (-κ)) +
          Real.Gamma (κ + (m_b : ℝ)) * (s₀ ^ (-(κ + (m_b : ℝ))) * ‖u‖ ^ (-κ))) := by
        gcongr
        · exact h2.trans (mul_le_mul_of_nonneg_left hu_pow_le (Real.rpow_nonneg hs₀.le _))
    _ = C_u * ‖u‖ ^ (-κ) := by dsimp [C_u]; ring

private lemma cauchyTaylor_tail_all {b : ℂ → ℂ} {ρ R α M_b M₁ : ℝ} {m_b : ℕ}
    (hR : 0 < R) (_hM_b : 0 < M_b) (hM₁ : 0 < M₁) (hM_le_M₁ : M_b ≤ M₁)
    (hb_cb : DifferentiableOn ℂ b (Metric.closedBall 0 R))
    (hbd_sph : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, ‖b ζ‖ ≤ M₁)
    (hb_poly : ∀ t : ℂ, (t ∈ Metric.ball 0 ρ ∨ (t ≠ 0 ∧ |Complex.arg t| < α)) →
      ‖b t‖ ≤ M_b * (1 + ‖t‖) ^ m_b)
    (t : ℂ) (N : ℕ) (ht : t ≠ 0) (harg_t : |Complex.arg t| < α) :
    ‖b t - ∑ n ∈ Finset.range N, cauchyTaylorCoeff b R n * t ^ n‖ ≤
      3 * M₁ * (2 / R) ^ N * (1 + ‖t‖) ^ m_b * ‖t‖ ^ N := by
  have h1t_ge : (1 : ℝ) ≤ (1 + ‖t‖) ^ m_b := one_le_pow₀ (by linarith [norm_nonneg t])
  by_cases hsmall : ‖t‖ ≤ R / 2
  · have ht_ball : t ∈ Metric.ball (0 : ℂ) R := by rw [Metric.mem_ball, dist_zero_right]; linarith
    have h1 := norm_sub_cauchyTaylor_le hR hM₁.le hb_cb hbd_sph ht_ball N
    have hden : R / 2 ≤ R - ‖t‖ := by linarith
    have hfrac : M₁ * R / (R - ‖t‖) ≤ 2 * M₁ := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have hpow : (‖t‖ / R) ^ N ≤ (2 / R) ^ N * ‖t‖ ^ N := by
      rw [div_pow, div_pow, div_mul_eq_mul_div, mul_comm ((2 : ℝ) ^ N)]
      exact div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (pow_nonneg (norm_nonneg t) N) (one_le_pow₀ (by norm_num)))
        (pow_nonneg hR.le N)
    calc ‖b t - ∑ n ∈ Finset.range N, cauchyTaylorCoeff b R n * t ^ n‖
        ≤ M₁ * R / (R - ‖t‖) * (‖t‖ / R) ^ N := h1
      _ ≤ (2 * M₁) * ((2 / R) ^ N * ‖t‖ ^ N) := mul_le_mul hfrac hpow (by positivity) (by positivity)
      _ ≤ (3 * M₁) * ((2 / R) ^ N * ‖t‖ ^ N) := by gcongr; linarith
      _ ≤ (3 * M₁) * ((2 / R) ^ N * ‖t‖ ^ N) * (1 + ‖t‖) ^ m_b :=
          le_mul_of_one_le_right (by positivity) h1t_ge
      _ = 3 * M₁ * (2 / R) ^ N * (1 + ‖t‖) ^ m_b * ‖t‖ ^ N := by ring
  · push Not at hsmall
    have hge1 : 1 ≤ (2 / R) * ‖t‖ := by
      have : R / 2 < ‖t‖ := hsmall
      rw [div_mul_eq_mul_div, one_le_div hR]; linarith
    have hbt : ‖b t‖ ≤ M₁ * (2 / R) ^ N * (1 + ‖t‖) ^ m_b * ‖t‖ ^ N := by
      have hb1 := hb_poly t (Or.inr ⟨ht, harg_t⟩)
      have hpow1 : (1 : ℝ) ≤ ((2 / R) * ‖t‖) ^ N := one_le_pow₀ hge1
      rw [mul_pow] at hpow1
      calc ‖b t‖ ≤ M_b * (1 + ‖t‖) ^ m_b := hb1
        _ ≤ M₁ * (1 + ‖t‖) ^ m_b := mul_le_mul_of_nonneg_right hM_le_M₁ (by positivity)
        _ ≤ M₁ * (1 + ‖t‖) ^ m_b * ((2 / R) ^ N * ‖t‖ ^ N) := le_mul_of_one_le_right (by positivity) hpow1
        _ = M₁ * (2 / R) ^ N * (1 + ‖t‖) ^ m_b * ‖t‖ ^ N := by ring
    have hsum_bd : ‖∑ n ∈ Finset.range N, cauchyTaylorCoeff b R n * t ^ n‖ ≤
        2 * M₁ * (2 / R) ^ N * (1 + ‖t‖) ^ m_b * ‖t‖ ^ N := by
      refine (norm_sum_le _ _).trans ?_
      have hgeom_sum : ∑ n ∈ Finset.range N, ((1 / 2 : ℝ) ^ n) ≤ 2 := by
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have hnn : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
        have hval : ((1 / 2 : ℝ) ^ N - 1) / ((1 / 2 : ℝ) - 1) = 2 * (1 - (1 / 2 : ℝ) ^ N) := by ring
        rw [hval]; linarith
      calc ∑ n ∈ Finset.range N, ‖cauchyTaylorCoeff b R n * t ^ n‖
          ≤ ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n * (M₁ * (2 / R) ^ N * ‖t‖ ^ N) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn_lt : n < N := Finset.mem_range.mp hn
            rw [norm_mul, norm_pow]
            have hc_n := norm_cauchyTaylorCoeff_le hR hM₁.le hbd_sph n
            have hpow_n : ((2 / R) * ‖t‖) ^ n ≤ ((2 / R) * ‖t‖) ^ N := pow_le_pow_right₀ hge1 hn_lt.le
            have hsplit : M₁ / R ^ n * ‖t‖ ^ n = (1 / 2 : ℝ) ^ n * (M₁ * ((2 / R) * ‖t‖) ^ n) := by
              rw [one_div, inv_pow, mul_pow, div_pow]
              have h2n : ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ n = 1 := inv_mul_cancel₀ (pow_ne_zero n two_ne_zero)
              calc M₁ / R ^ n * ‖t‖ ^ n = 1 * (M₁ * (‖t‖ ^ n / R ^ n)) := by ring
                _ = (((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ n) * (M₁ * (‖t‖ ^ n / R ^ n)) := by rw [h2n]
                _ = ((2 : ℝ) ^ n)⁻¹ * (M₁ * ((2 : ℝ) ^ n / R ^ n * ‖t‖ ^ n)) := by ring
            calc ‖cauchyTaylorCoeff b R n‖ * ‖t‖ ^ n
                ≤ M₁ / R ^ n * ‖t‖ ^ n := mul_le_mul_of_nonneg_right hc_n (pow_nonneg (norm_nonneg t) n)
              _ = (1 / 2 : ℝ) ^ n * (M₁ * ((2 / R) * ‖t‖) ^ n) := hsplit
              _ ≤ (1 / 2 : ℝ) ^ n * (M₁ * ((2 / R) * ‖t‖) ^ N) := by gcongr
              _ = (1 / 2 : ℝ) ^ n * (M₁ * (2 / R) ^ N * ‖t‖ ^ N) := by rw [mul_pow]; ring
        _ = (∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n) * (M₁ * (2 / R) ^ N * ‖t‖ ^ N) := (Finset.sum_mul _ _ _).symm
        _ ≤ 2 * (M₁ * (2 / R) ^ N * ‖t‖ ^ N) := mul_le_mul_of_nonneg_right hgeom_sum (by positivity)
        _ ≤ 2 * (M₁ * (2 / R) ^ N * ‖t‖ ^ N) * (1 + ‖t‖) ^ m_b := le_mul_of_one_le_right (by positivity) h1t_ge
        _ = 2 * M₁ * (2 / R) ^ N * (1 + ‖t‖) ^ m_b * ‖t‖ ^ N := by ring
    calc ‖b t - ∑ n ∈ Finset.range N, cauchyTaylorCoeff b R n * t ^ n‖
        ≤ ‖b t‖ + ‖∑ n ∈ Finset.range N, cauchyTaylorCoeff b R n * t ^ n‖ := norm_sub_le _ _
      _ ≤ M₁ * (2 / R) ^ N * (1 + ‖t‖) ^ m_b * ‖t‖ ^ N +
          2 * M₁ * (2 / R) ^ N * (1 + ‖t‖) ^ m_b * ‖t‖ ^ N := add_le_add hbt hsum_bd
      _ = 3 * M₁ * (2 / R) ^ N * (1 + ‖t‖) ^ m_b * ‖t‖ ^ N := by ring

private lemma laplaceRay_monomial_int_and_integrable {b : ℂ → ℂ} {κ ψ R : ℝ} {u : ℂ}
    (hκ : 0 < κ) (hψ_pi : |ψ| < Real.pi) (hu_ne : u ≠ 0)
    (hu_re : 0 < (u * Complex.exp ((ψ : ℂ) * Complex.I)).re)
    (harg_sum : |Complex.arg u + ψ| < Real.pi / 2) (n : ℕ) :
    let eψ : ℂ := Complex.exp ((ψ : ℂ) * Complex.I)
    (∫ r in Ioi (0 : ℝ), Complex.exp (-u * (eψ * (r : ℂ))) * ((eψ * (r : ℂ)) ^ ((κ - 1 : ℝ) : ℂ)) *
        (cauchyTaylorCoeff b R n * (eψ * (r : ℂ)) ^ n) * eψ) =
      cauchyTaylorCoeff b R n * (Real.Gamma ((n : ℝ) + κ) : ℂ) * u ^ (-((n : ℝ) + κ : ℂ)) ∧
    IntegrableOn (fun r : ℝ =>
      Complex.exp (-u * (eψ * (r : ℂ))) * ((eψ * (r : ℂ)) ^ ((κ - 1 : ℝ) : ℂ)) *
        (cauchyTaylorCoeff b R n * (eψ * (r : ℂ)) ^ n) * eψ) (Ioi 0) := by
  intro eψ
  let c : ℝ := (u * eψ).re
  have heq_f : ∀ r ∈ Ioi (0 : ℝ),
      Complex.exp (-u * (eψ * (r : ℂ))) * ((eψ * (r : ℂ)) ^ ((κ - 1 : ℝ) : ℂ)) *
        (cauchyTaylorCoeff b R n * (eψ * (r : ℂ)) ^ n) * eψ =
      (cauchyTaylorCoeff b R n * Complex.exp ((((n : ℝ) + κ : ℝ) : ℂ) * ((ψ : ℂ) * Complex.I))) *
        (Complex.exp (-(u * eψ) * (r : ℂ)) * ((r : ℂ) ^ ((((n : ℝ) + κ) - 1 : ℝ) : ℂ))) := fun r hr => by
    have hr_pos : (0 : ℝ) < r := hr
    have hcp := exp_I_mul_real_cpow_mul hr_pos hψ_pi (κ := κ)
    have hpow_e : eψ ^ n = Complex.exp ((n : ℂ) * ((ψ : ℂ) * Complex.I)) := by
      dsimp [eψ]; rw [← Complex.exp_nat_mul]
    have hr_pow : ((r : ℂ) ^ ((κ - 1 : ℝ) : ℂ)) * (r : ℂ) ^ n = (r : ℂ) ^ ((((n : ℝ) + κ) - 1 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_cpow hr_pos.le, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        ← Real.rpow_natCast r n, ← Real.rpow_add hr_pos, Complex.ofReal_cpow hr_pos.le]
      congr 2; ring
    have hadd_e : Complex.exp ((κ : ℂ) * ((ψ : ℂ) * Complex.I)) * Complex.exp ((n : ℂ) * ((ψ : ℂ) * Complex.I)) =
        Complex.exp ((((n : ℝ) + κ : ℝ) : ℂ) * ((ψ : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc Complex.exp (-u * (eψ * (r : ℂ))) * ((eψ * (r : ℂ)) ^ ((κ - 1 : ℝ) : ℂ)) *
            (cauchyTaylorCoeff b R n * (eψ * (r : ℂ)) ^ n) * eψ
        = cauchyTaylorCoeff b R n * Complex.exp (-(u * eψ) * (r : ℂ)) *
            (((eψ * (r : ℂ)) ^ ((κ - 1 : ℝ) : ℂ)) * eψ) * (eψ ^ n * (r : ℂ) ^ n) := by
          rw [mul_pow, ← mul_assoc (-u) eψ]; ring_nf
      _ = cauchyTaylorCoeff b R n * Complex.exp (-(u * eψ) * (r : ℂ)) *
            (Complex.exp ((κ : ℂ) * ((ψ : ℂ) * Complex.I)) * ((r : ℂ) ^ ((κ - 1 : ℝ) : ℂ))) *
            (Complex.exp ((n : ℂ) * ((ψ : ℂ) * Complex.I)) * (r : ℂ) ^ n) := by
          rw [hcp, hpow_e]
      _ = cauchyTaylorCoeff b R n *
            (Complex.exp ((κ : ℂ) * ((ψ : ℂ) * Complex.I)) * Complex.exp ((n : ℂ) * ((ψ : ℂ) * Complex.I))) *
            (Complex.exp (-(u * eψ) * (r : ℂ)) * (((r : ℂ) ^ ((κ - 1 : ℝ) : ℂ)) * (r : ℂ) ^ n)) := by ring
      _ = _ := by rw [hadd_e, hr_pow]
  refine ⟨?_, ?_⟩
  · rw [setIntegral_congr_fun measurableSet_Ioi heq_f, integral_const_mul,
      laplace_rpow_exact (by positivity : 0 < (n : ℝ) + κ) hu_re]
    have hlog_ue := log_mul_exp_I_eq (ψ := ψ) hu_ne
      (by linarith [(abs_lt.mp harg_sum).1, Real.pi_pos])
      (by linarith [(abs_lt.mp harg_sum).2, Real.pi_pos])
    have hue_ne : u * eψ ≠ 0 := mul_ne_zero hu_ne (Complex.exp_ne_zero _)
    have hrot : Complex.exp ((((n : ℝ) + κ : ℝ) : ℂ) * ((ψ : ℂ) * Complex.I)) *
        (u * eψ) ^ (-(((n : ℝ) + κ : ℝ) : ℂ)) = u ^ (-(((n : ℝ) + κ : ℝ) : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero hue_ne, Complex.cpow_def_of_ne_zero hu_ne,
        hlog_ue, ← Complex.exp_add]
      congr 1; ring
    calc cauchyTaylorCoeff b R n * Complex.exp ((((n : ℝ) + κ : ℝ) : ℂ) * ((ψ : ℂ) * Complex.I)) *
            ((Real.Gamma ((n : ℝ) + κ) : ℂ) * (u * eψ) ^ (-(((n : ℝ) + κ : ℝ) : ℂ)))
        = cauchyTaylorCoeff b R n * (Real.Gamma ((n : ℝ) + κ) : ℂ) *
            (Complex.exp ((((n : ℝ) + κ : ℝ) : ℂ) * ((ψ : ℂ) * Complex.I)) *
              (u * eψ) ^ (-(((n : ℝ) + κ : ℝ) : ℂ))) := by ring
      _ = cauchyTaylorCoeff b R n * (Real.Gamma ((n : ℝ) + κ) : ℂ) * u ^ (-((n : ℝ) + κ : ℂ)) := by
          rw [hrot]; congr 1; push_cast; ring
  · have hpoly_n : IntegrableOn (fun r : ℝ => (‖cauchyTaylorCoeff b R n‖ + 1) *
        (Real.exp (-c * r) * r ^ (κ - 1) * (1 + r) ^ n)) (Ioi 0) :=
      (integrable_rpow_mul_poly_exp_neg hκ hu_re n).const_mul _
    refine hpoly_n.mono' ?_ ?_
    · have hcont : ContinuousOn (fun r : ℝ =>
          (cauchyTaylorCoeff b R n * Complex.exp ((((n : ℝ) + κ : ℝ) : ℂ) * ((ψ : ℂ) * Complex.I))) *
            (Complex.exp (-(u * eψ) * (r : ℂ)) * (((r ^ ((n : ℝ) + κ - 1) : ℝ) : ℂ)))) (Ioi 0) :=
        continuousOn_const.mul ((((continuous_const.mul Complex.continuous_ofReal).cexp).continuousOn).mul
          (Complex.continuous_ofReal.comp_continuousOn
            (continuousOn_id.rpow_const fun _ hr => Or.inl (ne_of_gt hr))))
      refine (hcont.aestronglyMeasurable measurableSet_Ioi).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr_pos : (0 : ℝ) < r := hr
      rw [heq_f r hr, Complex.ofReal_cpow hr_pos.le]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr_pos : (0 : ℝ) < r := hr
      have hre : (-u * (eψ * (r : ℂ))).re = -c * r := re_neg_mul_exp_I_mul_real u ψ r
      have hnt : ‖eψ * (r : ℂ)‖ = r := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_exp, hre,
        norm_exp_I_mul_real_cpow hr_pos, hnt, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hpow_le : r ^ n ≤ (1 + r) ^ n := pow_le_pow_left₀ hr_pos.le (by linarith) n
      calc Real.exp (-c * r) * r ^ (κ - 1) * (‖cauchyTaylorCoeff b R n‖ * r ^ n)
          ≤ Real.exp (-c * r) * r ^ (κ - 1) * ((‖cauchyTaylorCoeff b R n‖ + 1) * (1 + r) ^ n) := by
            gcongr; linarith
        _ = (‖cauchyTaylorCoeff b R n‖ + 1) * (Real.exp (-c * r) * r ^ (κ - 1) * (1 + r) ^ n) := by ring

private lemma laplaceRay_rem_eq_and_bd {b : ℂ → ℂ} {κ ψ ρ α M_b R M₁ : ℝ} {m_b N : ℕ} {u : ℂ}
    (hκ : 0 < κ) (hρ : 0 < ρ) (hα : 0 < α) (hα_lt : α < Real.pi) (hM_b : 0 < M_b)
    (hψ_lt : |ψ| < α) (hu_ne : u ≠ 0)
    (hu_re : 0 < (u * Complex.exp ((ψ : ℂ) * Complex.I)).re)
    (harg_sum : |Complex.arg u + ψ| < Real.pi / 2)
    (hb_diff : DifferentiableOn ℂ b (Metric.ball 0 ρ ∪ {t : ℂ | t ≠ 0 ∧ |Complex.arg t| < α}))
    (hb_poly : ∀ t : ℂ, (t ∈ Metric.ball 0 ρ ∨ (t ≠ 0 ∧ |Complex.arg t| < α)) →
      ‖b t‖ ≤ M_b * (1 + ‖t‖) ^ m_b)
    (htail_all : ∀ t : ℂ, t ≠ 0 → |Complex.arg t| < α →
      ‖b t - ∑ n ∈ Finset.range N, cauchyTaylorCoeff b R n * t ^ n‖ ≤
        3 * M₁ * (2 / R) ^ N * (1 + ‖t‖) ^ m_b * ‖t‖ ^ N) :
    let eψ : ℂ := Complex.exp ((ψ : ℂ) * Complex.I)
    let c : ℝ := (u * eψ).re
    ‖laplaceRay b κ ψ u -
      ∑ n ∈ Finset.range N, cauchyTaylorCoeff b R n * (Real.Gamma ((n : ℝ) + κ) : ℂ) * u ^ (-((n : ℝ) + κ : ℂ))‖ ≤
      3 * M₁ * (2 / R) ^ N * (2 : ℝ) ^ m_b *
        (Real.Gamma ((N : ℝ) + κ) * c ^ (-((N : ℝ) + κ)) +
          Real.Gamma ((N : ℝ) + κ + (m_b : ℝ)) * c ^ (-((N : ℝ) + κ + (m_b : ℝ)))) := by
  intro eψ c
  have hmon := fun n => laplaceRay_monomial_int_and_integrable (b := b) (R := R) hκ (lt_trans hψ_lt hα_lt)
    hu_ne hu_re harg_sum n
  have hmon_int : ∀ n : ℕ,
      (∫ r in Ioi (0 : ℝ), Complex.exp (-u * (eψ * (r : ℂ))) * ((eψ * (r : ℂ)) ^ ((κ - 1 : ℝ) : ℂ)) *
        (cauchyTaylorCoeff b R n * (eψ * (r : ℂ)) ^ n) * eψ) =
      cauchyTaylorCoeff b R n * (Real.Gamma ((n : ℝ) + κ) : ℂ) * u ^ (-((n : ℝ) + κ : ℂ)) :=
    fun n => (hmon n).1
  have hterm_int : ∀ n : ℕ, IntegrableOn (fun r : ℝ =>
      Complex.exp (-u * (eψ * (r : ℂ))) * ((eψ * (r : ℂ)) ^ ((κ - 1 : ℝ) : ℂ)) *
        (cauchyTaylorCoeff b R n * (eψ * (r : ℂ)) ^ n) * eψ) (Ioi 0) :=
    fun n => (hmon n).2
  have hrem_int_eq : laplaceRay b κ ψ u -
      ∑ n ∈ Finset.range N, cauchyTaylorCoeff b R n * (Real.Gamma ((n : ℝ) + κ) : ℂ) * u ^ (-((n : ℝ) + κ : ℂ)) =
      ∫ r in Ioi (0 : ℝ), Complex.exp (-u * (eψ * (r : ℂ))) * ((eψ * (r : ℂ)) ^ ((κ - 1 : ℝ) : ℂ)) *
        (b (eψ * (r : ℂ)) - ∑ n ∈ Finset.range N, cauchyTaylorCoeff b R n * (eψ * (r : ℂ)) ^ n) * eψ := by
    simp_rw [← hmon_int]
    rw [← integral_finset_sum_b (Finset.range N) _ (fun n _ => hterm_int n)]
    unfold laplaceRay
    rw [← integral_sub (laplaceRay_integrable hκ hρ hα hα_lt hM_b hψ_lt hu_re hb_diff hb_poly)
      (integrable_finset_sum_b (Finset.range N) _ fun n _ => hterm_int n)]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    dsimp only [eψ]
    simp only [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
  rw [hrem_int_eq]
  have hrem_i : IntegrableOn (fun r : ℝ =>
      Complex.exp (-u * (eψ * (r : ℂ))) * ((eψ * (r : ℂ)) ^ ((κ - 1 : ℝ) : ℂ)) *
        (b (eψ * (r : ℂ)) - ∑ n ∈ Finset.range N, cauchyTaylorCoeff b R n * (eψ * (r : ℂ)) ^ n) * eψ) (Ioi 0) := by
    have hsub := (laplaceRay_integrable hκ hρ hα hα_lt hM_b hψ_lt hu_re hb_diff hb_poly).sub
      (integrable_finset_sum_b (Finset.range N) _ fun n _ => hterm_int n)
    refine IntegrableOn.congr_fun hsub (fun r _ => ?_) measurableSet_Ioi
    dsimp only [eψ]
    simp only [Pi.sub_apply, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
  have hdom_i : IntegrableOn (fun r : ℝ => 3 * M₁ * (2 / R) ^ N * (2 : ℝ) ^ m_b *
      (Real.exp (-c * r) * r ^ (((N : ℝ) + κ) - 1) +
        Real.exp (-c * r) * r ^ (((N : ℝ) + κ + (m_b : ℝ)) - 1))) (Ioi 0) :=
    ((integrable_rpow_mul_exp_neg (by positivity : 0 < (N : ℝ) + κ) hu_re).add
      (integrable_rpow_mul_exp_neg (by positivity : 0 < (N : ℝ) + κ + (m_b : ℝ)) hu_re)).const_mul _
  refine (norm_integral_le_integral_norm _).trans ?_
  have hmono : (∫ r in Ioi (0 : ℝ),
      ‖Complex.exp (-u * (eψ * (r : ℂ))) * ((eψ * (r : ℂ)) ^ ((κ - 1 : ℝ) : ℂ)) *
        (b (eψ * (r : ℂ)) - ∑ n ∈ Finset.range N, cauchyTaylorCoeff b R n * (eψ * (r : ℂ)) ^ n) * eψ‖) ≤
      ∫ r in Ioi (0 : ℝ), 3 * M₁ * (2 / R) ^ N * (2 : ℝ) ^ m_b *
        (Real.exp (-c * r) * r ^ (((N : ℝ) + κ) - 1) +
          Real.exp (-c * r) * r ^ (((N : ℝ) + κ + (m_b : ℝ)) - 1)) := by
    refine setIntegral_mono_on hrem_i.norm hdom_i measurableSet_Ioi fun r hr => ?_
    have hr_pos : (0 : ℝ) < r := hr
    have hre : (-u * (eψ * (r : ℂ))).re = -c * r := re_neg_mul_exp_I_mul_real u ψ r
    have hnt : ‖eψ * (r : ℂ)‖ = r := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have ht_tail := htail_all (eψ * (r : ℂ))
      (mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr hr_pos.ne'))
      (by rwa [arg_exp_I_mul_real hr_pos (lt_trans hψ_lt hα_lt)])
    rw [hnt] at ht_tail
    have hpoly : (1 + r) ^ m_b ≤ (2 : ℝ) ^ m_b * (1 + r ^ m_b) := by
      by_cases hle1 : r ≤ 1
      · calc (1 + r) ^ m_b ≤ (2 : ℝ) ^ m_b := pow_le_pow_left₀ (by linarith) (by linarith) m_b
          _ ≤ (2 : ℝ) ^ m_b * (1 + r ^ m_b) := by nlinarith [pow_nonneg hr_pos.le m_b, pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) m_b]
      · push Not at hle1
        calc (1 + r) ^ m_b ≤ (2 * r) ^ m_b := pow_le_pow_left₀ (by linarith) (by linarith) m_b
          _ = (2 : ℝ) ^ m_b * r ^ m_b := mul_pow _ _ _
          _ ≤ (2 : ℝ) ^ m_b * (1 + r ^ m_b) := by nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) m_b]
    have hrN : r ^ (κ - 1) * r ^ N = r ^ (((N : ℝ) + κ) - 1) := by
      rw [← Real.rpow_natCast r N, ← Real.rpow_add hr_pos]; congr 1; ring
    have hrNm : r ^ (κ - 1) * r ^ N * r ^ m_b = r ^ (((N : ℝ) + κ + (m_b : ℝ)) - 1) := by
      rw [hrN, ← Real.rpow_natCast r m_b, ← Real.rpow_add hr_pos]; congr 1; ring
    have hC_nn : 0 ≤ 3 * M₁ * (2 / R) ^ N :=
      nonneg_of_mul_nonneg_left
        (nonneg_of_mul_nonneg_left ((norm_nonneg _).trans ht_tail) (pow_pos hr_pos N))
        (pow_pos (by linarith : (0 : ℝ) < 1 + r) m_b)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp, hre,
      norm_exp_I_mul_real_cpow hr_pos, Complex.norm_exp_ofReal_mul_I, mul_one]
    calc Real.exp (-c * r) * r ^ (κ - 1) * ‖b (eψ * (r : ℂ)) - _‖
        ≤ Real.exp (-c * r) * r ^ (κ - 1) * (3 * M₁ * (2 / R) ^ N * ((2 : ℝ) ^ m_b * (1 + r ^ m_b)) * r ^ N) :=
          mul_le_mul_of_nonneg_left (ht_tail.trans (by gcongr))
            (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hr_pos.le _))
      _ = 3 * M₁ * (2 / R) ^ N * (2 : ℝ) ^ m_b *
            (Real.exp (-c * r) * (r ^ (κ - 1) * r ^ N) + Real.exp (-c * r) * (r ^ (κ - 1) * r ^ N * r ^ m_b)) := by ring
      _ = _ := by rw [hrNm, hrN]
  refine hmono.trans_eq ?_
  have heval_g : ∀ s : ℝ, 0 < s →
      ∫ r in Ioi (0 : ℝ), Real.exp (-c * r) * r ^ (s - 1) = Real.Gamma s * c ^ (-s) := fun s hs => by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi hs hu_re
    have hrew : (∫ r in Ioi (0 : ℝ), Real.exp (-c * r) * r ^ (s - 1)) =
        ∫ r in Ioi (0 : ℝ), r ^ (s - 1) * Real.exp (-(c * r)) :=
      setIntegral_congr_fun measurableSet_Ioi fun r _ => by rw [neg_mul]; ring
    rw [hrew, h, one_div, Real.inv_rpow hu_re.le, Real.rpow_neg hu_re.le]; ring
  rw [integral_const_mul, integral_add (integrable_rpow_mul_exp_neg (by positivity) hu_re)
    (integrable_rpow_mul_exp_neg (by positivity) hu_re),
    heval_g ((N : ℝ) + κ) (by positivity), heval_g ((N : ℝ) + κ + (m_b : ℝ)) (by positivity)]

private lemma laplaceSector_gamma_and_c_bounds {κ s₀ c u_norm : ℝ} {m_b N : ℕ}
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hs₀ : 0 < s₀) (hu1 : 1 ≤ u_norm)
    (hc_ge : s₀ * u_norm ≤ c) :
    Real.Gamma ((N : ℝ) + κ) * c ^ (-((N : ℝ) + κ)) +
      Real.Gamma ((N : ℝ) + κ + (m_b : ℝ)) * c ^ (-((N : ℝ) + κ + (m_b : ℝ))) ≤
      (1 + κ⁻¹) * Real.exp 1 *
        (s₀ ^ (-κ) + Real.exp ((m_b : ℝ) * (1 + (m_b : ℝ))) * s₀ ^ (-(κ + (m_b : ℝ)))) *
        (s₀⁻¹) ^ N * (Real.exp (m_b : ℝ)) ^ N * Real.Gamma (1 + (N : ℝ)) *
        u_norm ^ (-κ) * u_norm ^ (-(N : ℤ)) := by
  have hu_pos : 0 < u_norm := lt_of_lt_of_le zero_lt_one hu1
  have hc_pos : 0 < c := lt_of_lt_of_le (mul_pos hs₀ hu_pos) hc_ge
  have hgamN : 0 ≤ Real.Gamma (1 + (N : ℝ)) := (Real.Gamma_pos_of_pos (by positivity)).le
  have hgam1 : Real.Gamma ((N : ℝ) + κ) ≤ (1 + κ⁻¹) * Real.exp 1 * Real.Gamma (1 + (N : ℝ)) := by
    by_cases hN0 : N = 0
    · subst hN0
      simp only [Nat.cast_zero, zero_add, add_zero, Real.Gamma_one, mul_one]
      have hrec : Real.Gamma (κ + 1) = κ * Real.Gamma κ := Real.Gamma_add_one hκ.ne'
      have hκ1_bd : Real.Gamma (1 + κ) ≤ Real.exp 1 * Real.Gamma (1 + 1) :=
        gamma_one_add_le_exp_mul_b hκ.le hκ1
      rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, mul_one, add_comm] at hκ1_bd
      have hgam_le : Real.Gamma κ ≤ κ⁻¹ * Real.exp 1 := by
        rw [le_inv_mul_iff₀' hκ, mul_comm, ← hrec]; exact hκ1_bd
      have h1k : κ⁻¹ ≤ 1 + κ⁻¹ := by linarith
      exact hgam_le.trans (mul_le_mul_of_nonneg_right h1k (Real.exp_pos 1).le)
    · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
      have hx : 0 ≤ (N : ℝ) + κ - 1 := by
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
        linarith
      have hstep := gamma_one_add_le_exp_mul_b hx (show (N : ℝ) + κ - 1 ≤ (N : ℝ) by linarith)
      rw [show 1 + ((N : ℝ) + κ - 1) = (N : ℝ) + κ by ring] at hstep
      have h1k : (1 : ℝ) ≤ 1 + κ⁻¹ := by linarith [inv_pos.mpr hκ]
      calc Real.Gamma ((N : ℝ) + κ) ≤ Real.exp 1 * Real.Gamma (1 + (N : ℝ)) := hstep
        _ = 1 * Real.exp 1 * Real.Gamma (1 + (N : ℝ)) := by ring
        _ ≤ (1 + κ⁻¹) * Real.exp 1 * Real.Gamma (1 + (N : ℝ)) := by gcongr
  have hgam2 : Real.Gamma ((N : ℝ) + κ + (m_b : ℝ)) ≤
      (1 + κ⁻¹) * Real.exp 1 * Real.exp ((m_b : ℝ) * (1 + (m_b : ℝ))) *
        (Real.exp (m_b : ℝ)) ^ N * Real.Gamma (1 + (N : ℝ)) := by
    by_cases hm0 : m_b = 0
    · subst hm0
      simp only [Nat.cast_zero, add_zero, Real.exp_zero, one_pow, mul_one]
      exact hgam1
    · have hm1 : 1 ≤ m_b := Nat.pos_of_ne_zero hm0
      have hx : 0 ≤ (N : ℝ) + κ + (m_b : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (m_b : ℝ) := by exact_mod_cast hm1
        linarith [Nat.cast_nonneg (α := ℝ) N]
      have hstep1 := gamma_one_add_le_exp_mul_b hx
        (show (N : ℝ) + κ + (m_b : ℝ) - 1 ≤ (N : ℝ) + (m_b : ℝ) by linarith)
      rw [show 1 + ((N : ℝ) + κ + (m_b : ℝ) - 1) = (N : ℝ) + κ + (m_b : ℝ) by ring,
        show 1 + ((N : ℝ) + (m_b : ℝ)) = 1 + (N : ℝ) + (m_b : ℝ) by ring] at hstep1
      have hstep2 := gamma_one_add_nat_shift_le (x := (N : ℝ)) (Nat.cast_nonneg N) m_b
      have hexp_split : Real.exp ((m_b : ℝ) * ((N : ℝ) + (m_b : ℝ))) ≤
          Real.exp ((m_b : ℝ) * (1 + (m_b : ℝ))) * (Real.exp (m_b : ℝ)) ^ N := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m_b])
      have h1k : (1 : ℝ) ≤ 1 + κ⁻¹ := by linarith [inv_pos.mpr hκ]
      calc Real.Gamma ((N : ℝ) + κ + (m_b : ℝ))
          ≤ Real.exp 1 * Real.Gamma (1 + (N : ℝ) + (m_b : ℝ)) := hstep1
        _ ≤ Real.exp 1 * (Real.exp ((m_b : ℝ) * ((N : ℝ) + (m_b : ℝ))) * Real.Gamma (1 + (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hstep2 (Real.exp_pos 1).le
        _ ≤ Real.exp 1 * ((Real.exp ((m_b : ℝ) * (1 + (m_b : ℝ))) * (Real.exp (m_b : ℝ)) ^ N) *
              Real.Gamma (1 + (N : ℝ))) := by gcongr
        _ = 1 * Real.exp 1 * Real.exp ((m_b : ℝ) * (1 + (m_b : ℝ))) *
              (Real.exp (m_b : ℝ)) ^ N * Real.Gamma (1 + (N : ℝ)) := by ring
        _ ≤ (1 + κ⁻¹) * Real.exp 1 * Real.exp ((m_b : ℝ) * (1 + (m_b : ℝ))) *
              (Real.exp (m_b : ℝ)) ^ N * Real.Gamma (1 + (N : ℝ)) := by gcongr
  have hc1 : c ^ (-((N : ℝ) + κ)) ≤ s₀ ^ (-κ) * (s₀⁻¹) ^ N * u_norm ^ (-κ) * u_norm ^ (-(N : ℤ)) := by
    have hle := Real.rpow_le_rpow_of_nonpos (z := -((N : ℝ) + κ)) (mul_pos hs₀ hu_pos) hc_ge
      (by linarith [Nat.cast_nonneg (α := ℝ) N])
    rw [Real.mul_rpow hs₀.le hu_pos.le] at hle
    have hs_sp : s₀ ^ (-((N : ℝ) + κ)) = s₀ ^ (-κ) * (s₀⁻¹) ^ N := by
      rw [neg_add, add_comm, Real.rpow_add hs₀, Real.rpow_neg hs₀.le (N : ℝ), Real.rpow_natCast, inv_pow]
    have hu_sp : u_norm ^ (-((N : ℝ) + κ)) = u_norm ^ (-κ) * u_norm ^ (-(N : ℤ)) := by
      rw [neg_add, add_comm, Real.rpow_add hu_pos, ← Real.rpow_intCast,
        show ((-(N : ℤ) : ℤ) : ℝ) = -(N : ℝ) by push_cast; ring]
    rw [hs_sp, hu_sp] at hle
    exact hle.trans_eq (by ring)
  have hc2 : c ^ (-((N : ℝ) + κ + (m_b : ℝ))) ≤
      s₀ ^ (-(κ + (m_b : ℝ))) * (s₀⁻¹) ^ N * u_norm ^ (-κ) * u_norm ^ (-(N : ℤ)) := by
    have hle := Real.rpow_le_rpow_of_nonpos (z := -((N : ℝ) + κ + (m_b : ℝ))) (mul_pos hs₀ hu_pos) hc_ge
      (by linarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) m_b])
    have hu_mb : u_norm ^ (-((N : ℝ) + κ + (m_b : ℝ))) ≤ u_norm ^ (-((N : ℝ) + κ)) :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by linarith [Nat.cast_nonneg (α := ℝ) m_b])
    rw [Real.mul_rpow hs₀.le hu_pos.le] at hle
    have hs_split : s₀ ^ (-((N : ℝ) + κ + (m_b : ℝ))) = s₀ ^ (-(κ + (m_b : ℝ))) * (s₀⁻¹) ^ N := by
      rw [show -((N : ℝ) + κ + (m_b : ℝ)) = -(κ + (m_b : ℝ)) + -(N : ℝ) by ring,
        Real.rpow_add hs₀, Real.rpow_neg hs₀.le (N : ℝ), Real.rpow_natCast, inv_pow]
    have hu_split : u_norm ^ (-((N : ℝ) + κ)) = u_norm ^ (-κ) * u_norm ^ (-(N : ℤ)) := by
      rw [neg_add, add_comm, Real.rpow_add hu_pos, ← Real.rpow_intCast,
        show ((-(N : ℤ) : ℤ) : ℝ) = -(N : ℝ) by push_cast; ring]
    calc c ^ (-((N : ℝ) + κ + (m_b : ℝ)))
        ≤ s₀ ^ (-((N : ℝ) + κ + (m_b : ℝ))) * u_norm ^ (-((N : ℝ) + κ + (m_b : ℝ))) := hle
      _ ≤ s₀ ^ (-((N : ℝ) + κ + (m_b : ℝ))) * u_norm ^ (-((N : ℝ) + κ)) :=
          mul_le_mul_of_nonneg_left hu_mb (Real.rpow_nonneg hs₀.le _)
      _ = s₀ ^ (-(κ + (m_b : ℝ))) * (s₀⁻¹) ^ N * u_norm ^ (-κ) * u_norm ^ (-(N : ℤ)) := by
          rw [hs_split, hu_split]; ring
  have h1_le_expN : (1 : ℝ) ≤ (Real.exp (m_b : ℝ)) ^ N :=
    one_le_pow₀ (Real.one_le_exp (Nat.cast_nonneg m_b))
  have ht1 : Real.Gamma ((N : ℝ) + κ) * c ^ (-((N : ℝ) + κ)) ≤
      ((1 + κ⁻¹) * Real.exp 1 * Real.Gamma (1 + (N : ℝ))) *
        (s₀ ^ (-κ) * (s₀⁻¹) ^ N * u_norm ^ (-κ) * u_norm ^ (-(N : ℤ))) :=
    mul_le_mul hgam1 hc1 (Real.rpow_nonneg hc_pos.le _)
      (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos 1).le) hgamN)
  have ht1' : ((1 + κ⁻¹) * Real.exp 1 * Real.Gamma (1 + (N : ℝ))) *
        (s₀ ^ (-κ) * (s₀⁻¹) ^ N * u_norm ^ (-κ) * u_norm ^ (-(N : ℤ))) ≤
      (1 + κ⁻¹) * Real.exp 1 * s₀ ^ (-κ) * (s₀⁻¹) ^ N * (Real.exp (m_b : ℝ)) ^ N *
        Real.Gamma (1 + (N : ℝ)) * u_norm ^ (-κ) * u_norm ^ (-(N : ℤ)) := by
    have hfac : ((1 + κ⁻¹) * Real.exp 1 * Real.Gamma (1 + (N : ℝ))) *
        (s₀ ^ (-κ) * (s₀⁻¹) ^ N * u_norm ^ (-κ) * u_norm ^ (-(N : ℤ))) =
        1 * ((1 + κ⁻¹) * Real.exp 1 * s₀ ^ (-κ) * (s₀⁻¹) ^ N *
          Real.Gamma (1 + (N : ℝ)) * u_norm ^ (-κ) * u_norm ^ (-(N : ℤ))) := by ring
    rw [hfac]
    have hnn : 0 ≤ (1 + κ⁻¹) * Real.exp 1 * s₀ ^ (-κ) * (s₀⁻¹) ^ N *
        Real.Gamma (1 + (N : ℝ)) * u_norm ^ (-κ) * u_norm ^ (-(N : ℤ)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hgamN) (Real.rpow_nonneg hu_pos.le _))
        (zpow_nonneg hu_pos.le _)
    calc 1 * _ ≤ (Real.exp (m_b : ℝ)) ^ N * _ := mul_le_mul_of_nonneg_right h1_le_expN hnn
      _ = _ := by ring
  have ht2 : Real.Gamma ((N : ℝ) + κ + (m_b : ℝ)) * c ^ (-((N : ℝ) + κ + (m_b : ℝ))) ≤
      ((1 + κ⁻¹) * Real.exp 1 * Real.exp ((m_b : ℝ) * (1 + (m_b : ℝ))) *
        (Real.exp (m_b : ℝ)) ^ N * Real.Gamma (1 + (N : ℝ))) *
        (s₀ ^ (-(κ + (m_b : ℝ))) * (s₀⁻¹) ^ N * u_norm ^ (-κ) * u_norm ^ (-(N : ℤ))) :=
    mul_le_mul hgam2 hc2 (Real.rpow_nonneg hc_pos.le _) (mul_nonneg (by positivity) hgamN)
  calc Real.Gamma ((N : ℝ) + κ) * c ^ (-((N : ℝ) + κ)) +
        Real.Gamma ((N : ℝ) + κ + (m_b : ℝ)) * c ^ (-((N : ℝ) + κ + (m_b : ℝ)))
      ≤ (1 + κ⁻¹) * Real.exp 1 * s₀ ^ (-κ) * (s₀⁻¹) ^ N * (Real.exp (m_b : ℝ)) ^ N *
          Real.Gamma (1 + (N : ℝ)) * u_norm ^ (-κ) * u_norm ^ (-(N : ℤ)) +
        ((1 + κ⁻¹) * Real.exp 1 * Real.exp ((m_b : ℝ) * (1 + (m_b : ℝ))) *
          (Real.exp (m_b : ℝ)) ^ N * Real.Gamma (1 + (N : ℝ))) *
          (s₀ ^ (-(κ + (m_b : ℝ))) * (s₀⁻¹) ^ N * u_norm ^ (-κ) * u_norm ^ (-(N : ℤ))) :=
        add_le_add (ht1.trans ht1') ht2
    _ = _ := by ring

/-- Universal Watson's-Lemma Gevrey-1 asymptotic bound for `laplaceSector b κ α u`
on `{‖u‖ ≥ 1, |arg u| ≤ π/2 + α/4}` (for every `κ > 0` and polynomial growth `m_b`). -/
theorem laplaceSector_gevrey_bound {b : ℂ → ℂ} {κ ρ α M_b : ℝ} {m_b : ℕ}
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hρ : 0 < ρ) (hα : 0 < α) (hα4 : α ≤ Real.pi / 4) (hM_b : 0 < M_b)
    (hb_diff : DifferentiableOn ℂ b (Metric.ball 0 ρ ∪ {t : ℂ | t ≠ 0 ∧ |Complex.arg t| < α}))
    (hb_poly : ∀ t : ℂ, (t ∈ Metric.ball 0 ρ ∨ (t ≠ 0 ∧ |Complex.arg t| < α)) →
      ‖b t‖ ≤ M_b * (1 + ‖t‖) ^ m_b) :
    ∃ (C A : ℝ), 0 < C ∧ 0 < A ∧
      ∀ u : ℂ, 1 ≤ ‖u‖ → |Complex.arg u| ≤ Real.pi / 2 + α / 4 → ∀ N : ℕ,
        ‖u ^ (κ : ℂ) * laplaceSector b κ α u -
          ∑ n ∈ Finset.range N,
            cauchyTaylorCoeff b (ρ / 2) n * (Real.Gamma ((n : ℝ) + κ) : ℂ) * u ^ (-(n : ℤ))‖ ≤
          C * A ^ N * Real.Gamma (1 + (N : ℝ)) * ‖u‖ ^ (-(N : ℤ)) := by
  have hα_lt : α < Real.pi := by linarith [Real.pi_pos]
  let R : ℝ := ρ / 2
  have hR : 0 < R := half_pos hρ
  let M₁ : ℝ := M_b * (1 + R) ^ m_b
  have hM₁ : 0 < M₁ := mul_pos hM_b (pow_pos (by linarith) _)
  have hM_le_M₁ : M_b ≤ M₁ := le_mul_of_one_le_right hM_b.le (one_le_pow₀ (by linarith))
  have hb_cb : DifferentiableOn ℂ b (Metric.closedBall 0 R) :=
    hb_diff.mono fun t ht => Or.inl (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp ht) (half_lt_self hρ)))
  have hbd_sph : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, ‖b ζ‖ ≤ M₁ := fun ζ hζ => by
    have hζR : ‖ζ‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
    have hmem : ζ ∈ Metric.ball (0 : ℂ) ρ := by rw [Metric.mem_ball, dist_zero_right, hζR]; exact half_lt_self hρ
    simpa [M₁, hζR] using hb_poly ζ (Or.inl hmem)
  let s₀ : ℝ := Real.sin (α / 4)
  have hs₀ : 0 < s₀ := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  let C_out : ℝ := 3 * M₁ * (2 : ℝ) ^ m_b * (1 + κ⁻¹) *
    (s₀ ^ (-κ) + Real.exp ((m_b : ℝ) * (1 + (m_b : ℝ))) * s₀ ^ (-(κ + (m_b : ℝ)))) * Real.exp 1
  let A_out : ℝ := (2 / R) * s₀⁻¹ * Real.exp (m_b : ℝ)
  have hC_out : 0 < C_out := by dsimp [C_out]; positivity
  have hA_out : 0 < A_out := by dsimp [A_out]; positivity
  refine ⟨C_out, A_out, hC_out, hA_out, fun u hu1 harg N => ?_⟩
  have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le zero_lt_one hu1
  have hu_ne : u ≠ 0 := norm_pos_iff.mp hu_pos
  have harg_lt : |Complex.arg u| < Real.pi / 2 + α / 2 := lt_of_le_of_lt harg (by linarith)
  let ψ : ℝ := if Complex.arg u ≤ -(Real.pi / 4) then α / 2
    else if Real.pi / 4 ≤ Complex.arg u then -(α / 2) else 0
  obtain ⟨hψ_lt, hu_re, harg_sum⟩ := arg_angle_choice hα hα4 hu_ne harg_lt
  have hcos_ge : s₀ ≤ Real.cos (Complex.arg u + ψ) := by
    have habs_le : |Complex.arg u + ψ| ≤ Real.pi / 2 - α / 4 := by
      dsimp [ψ]; have hb := abs_le.mp harg
      split_ifs with h1 h2
      · exact abs_le.mpr ⟨by linarith, by linarith⟩
      · exact abs_le.mpr ⟨by linarith, by linarith⟩
      · push Not at h1 h2; exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [← Real.cos_abs (Complex.arg u + ψ), show s₀ = Real.cos (Real.pi / 2 - α / 4) from (Real.cos_pi_div_two_sub _).symm]
    exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, by linarith⟩ ⟨by linarith, by linarith⟩ habs_le
  have hc_ge : s₀ * ‖u‖ ≤ (u * Complex.exp ((ψ : ℂ) * Complex.I)).re := by
    rw [re_mul_exp_I_eq]; nlinarith
  have hfactor : u ^ (κ : ℂ) * laplaceSector b κ α u -
      ∑ n ∈ Finset.range N, cauchyTaylorCoeff b R n * (Real.Gamma ((n : ℝ) + κ) : ℂ) * u ^ (-(n : ℤ)) =
      u ^ (κ : ℂ) * (laplaceRay b κ ψ u -
        ∑ n ∈ Finset.range N, cauchyTaylorCoeff b R n * (Real.Gamma ((n : ℝ) + κ) : ℂ) * u ^ (-((n : ℝ) + κ : ℂ))) := by
    have hsec_u : laplaceSector b κ α u = laplaceRay b κ ψ u := by
      unfold laplaceSector; dsimp [ψ]; split_ifs <;> rfl
    rw [hsec_u, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    have hpow_add : u ^ (κ : ℂ) * u ^ (-((n : ℝ) + κ : ℂ)) = u ^ (-(n : ℤ)) := by
      rw [← Complex.cpow_add _ _ hu_ne, show (κ : ℂ) + -((n : ℝ) + κ : ℂ) = ((-(n : ℤ) : ℤ) : ℂ) by push_cast; ring,
        Complex.cpow_intCast]
    calc cauchyTaylorCoeff b R n * (Real.Gamma ((n : ℝ) + κ) : ℂ) * u ^ (-(n : ℤ))
        = cauchyTaylorCoeff b R n * (Real.Gamma ((n : ℝ) + κ) : ℂ) * (u ^ (κ : ℂ) * u ^ (-((n : ℝ) + κ : ℂ))) := by
          rw [hpow_add]
      _ = u ^ (κ : ℂ) * (cauchyTaylorCoeff b R n * (Real.Gamma ((n : ℝ) + κ) : ℂ) * u ^ (-((n : ℝ) + κ : ℂ))) := by ring
  have hrem_bd := laplaceRay_rem_eq_and_bd hκ hρ hα hα_lt hM_b hψ_lt hu_ne hu_re harg_sum hb_diff hb_poly
    (fun t ht harg_t => cauchyTaylor_tail_all hR hM_b hM₁ hM_le_M₁ hb_cb hbd_sph hb_poly t N ht harg_t)
  have hcomb := laplaceSector_gamma_and_c_bounds (m_b := m_b) (N := N) hκ hκ1 hs₀ hu1 hc_ge
  have hcancel_u : ‖u‖ ^ κ * ‖u‖ ^ (-κ) = 1 := by
    rw [← Real.rpow_add hu_pos, add_neg_cancel, Real.rpow_zero]
  rw [hfactor, norm_mul, Complex.norm_cpow_real]
  calc ‖u‖ ^ κ * ‖laplaceRay b κ ψ u - _‖
      ≤ ‖u‖ ^ κ * (3 * M₁ * (2 / R) ^ N * (2 : ℝ) ^ m_b *
          (Real.Gamma ((N : ℝ) + κ) * (u * Complex.exp ((ψ : ℂ) * Complex.I)).re ^ (-((N : ℝ) + κ)) +
            Real.Gamma ((N : ℝ) + κ + (m_b : ℝ)) * (u * Complex.exp ((ψ : ℂ) * Complex.I)).re ^ (-((N : ℝ) + κ + (m_b : ℝ))))) :=
        mul_le_mul_of_nonneg_left hrem_bd (Real.rpow_nonneg hu_pos.le _)
    _ ≤ ‖u‖ ^ κ * (3 * M₁ * (2 / R) ^ N * (2 : ℝ) ^ m_b *
          ((1 + κ⁻¹) * Real.exp 1 *
            (s₀ ^ (-κ) + Real.exp ((m_b : ℝ) * (1 + (m_b : ℝ))) * s₀ ^ (-(κ + (m_b : ℝ)))) *
            (s₀⁻¹) ^ N * (Real.exp (m_b : ℝ)) ^ N * Real.Gamma (1 + (N : ℝ)) *
            ‖u‖ ^ (-κ) * ‖u‖ ^ (-(N : ℤ)))) := by gcongr
    _ = C_out * A_out ^ N * Real.Gamma (1 + (N : ℝ)) * (‖u‖ ^ κ * ‖u‖ ^ (-κ)) * ‖u‖ ^ (-(N : ℤ)) := by
        dsimp [C_out, A_out]; rw [mul_pow, mul_pow]; ring
    _ = C_out * A_out ^ N * Real.Gamma (1 + (N : ℝ)) * ‖u‖ ^ (-(N : ℤ)) := by rw [hcancel_u, mul_one]

/-!
## Section 5: `GevreySubring d` Membership for Saddle Amplitudes (`κ = 1/2`), Summed Endpoint (`κ = 1`),
and Zero Mode
-/

/-- Saddle amplitude representative in the `p`-variable (`p = (-log t)^(-1/(d-1))`). -/
def saddleAmpRep (L : ℕ) (a scale α : ℝ) (b : ℂ → ℂ) (p : ℂ) : ℂ :=
  (p * (a : ℂ)) ^ (L + 1) * laplaceSector b (1 / 2 : ℝ) α (p * (scale : ℂ))

/-- Summed endpoint amplitude representative in the `p`-variable (`κ = 1`, `scale = 1`). -/
def endpointAmpRep (L : ℕ) (α : ℝ) (K : ℂ → ℂ) (p : ℂ) : ℂ :=
  p ^ (L + 1) * laplaceSector K 1 α p

private lemma v_inv_sq_scale_props {scale α : ℝ} (hscale : 0 < scale) (hα : 0 < α) (hα4 : α ≤ Real.pi / 4)
    {v : ℂ} (hv0 : 0 < ‖v‖) (hv_r : ‖v‖ < min (scale ^ (1 / 2 : ℝ)) 1)
    (hv_a : |Complex.arg v| < Real.pi / 4 + α / 8) :
    let u : ℂ := v ^ (-(2 : ℤ)) * (scale : ℂ)
    1 ≤ ‖u‖ ∧ u ≠ 0 ∧ |Complex.arg u| ≤ Real.pi / 2 + α / 4 ∧
    u ^ ((1 / 2 : ℝ) : ℂ) = ((scale ^ (1 / 2 : ℝ) : ℝ) : ℂ) * v⁻¹ := by
  intro u
  have hv_ne : v ≠ 0 := norm_pos_iff.mp hv0
  have hv_le_sc : ‖v‖ ≤ scale ^ (1 / 2 : ℝ) := le_of_lt (lt_of_lt_of_le hv_r (min_le_left _ _))
  have hu_norm : ‖u‖ = ‖v‖ ^ (-(2 : ℤ)) * scale := by
    dsimp [u]; rw [norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hscale.le]
  have hu_ge1 : 1 ≤ ‖u‖ := by
    rw [hu_norm]
    have hv_sq : ‖v‖ ^ 2 ≤ scale := by
      calc ‖v‖ ^ 2 ≤ (scale ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ hv0.le hv_le_sc 2
        _ = scale := by rw [← Real.rpow_natCast, ← Real.rpow_mul hscale.le]; norm_num
    rw [zpow_neg, zpow_two, ← sq, inv_mul_eq_div, one_le_div (pow_pos hv0 2)]
    exact hv_sq
  have hu_ne : u ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hu_ge1)
  have hu_exp : u = Complex.exp ((Real.log scale : ℂ) - 2 * Complex.log v) := by
    dsimp [u]
    rw [Complex.exp_sub, ← Complex.ofReal_exp, Real.exp_log hscale,
      show (2 : ℂ) * Complex.log v = ((2 : ℕ) : ℂ) * Complex.log v by norm_num,
      Complex.exp_nat_mul, Complex.exp_log hv_ne, zpow_neg, zpow_two, ← sq, div_eq_inv_mul]
  have him : ((Real.log scale : ℂ) - 2 * Complex.log v).im = -2 * Complex.arg v := by
    simp [Complex.sub_im, Complex.mul_im, Complex.log_im]
  have him_lt : |-2 * Complex.arg v| < Real.pi / 2 + α / 4 := by
    rw [abs_mul, abs_neg, abs_of_pos zero_lt_two]; linarith
  have harg_u : Complex.arg u = -2 * Complex.arg v := by
    rw [hu_exp, ← him]
    exact arg_exp_eq_im (by rw [him]; linarith [(abs_lt.mp him_lt).1, Real.pi_pos])
      (by rw [him]; linarith [(abs_lt.mp him_lt).2, Real.pi_pos])
  have hlog_u : Complex.log u = (Real.log scale : ℂ) - 2 * Complex.log v := by
    rw [hu_exp]
    exact Complex.log_exp (by rw [him]; linarith [(abs_lt.mp him_lt).1, Real.pi_pos])
      (by rw [him]; linarith [(abs_lt.mp him_lt).2, Real.pi_pos])
  have hsqrt : u ^ ((1 / 2 : ℝ) : ℂ) = ((scale ^ (1 / 2 : ℝ) : ℝ) : ℂ) * v⁻¹ := by
    rw [Complex.cpow_def_of_ne_zero hu_ne, hlog_u,
      show ((Real.log scale : ℂ) - 2 * Complex.log v) * ((1 / 2 : ℝ) : ℂ) =
        (((1 / 2 : ℝ) * Real.log scale : ℝ) : ℂ) + (-Complex.log v) by push_cast; ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_log hv_ne, ← Complex.ofReal_exp,
      Real.rpow_def_of_pos hscale, mul_comm (Real.log scale)]
  exact ⟨hu_ge1, hu_ne, by rw [harg_u]; exact him_lt.le, hsqrt⟩

/-- Every saddle amplitude `(p a)^(L+1) * laplaceSector b (1/2) α (p * scale)` lies in
`GevreySubring d hd`, with exact asymptotic order `-((2*L+1) * K₀)` and exact leading coefficient
`a^(L+1) * scale^(-1/2) * √π * b 0` whenever `b 0 ≠ 0`. -/
theorem laplaceSector_mem_gevreySubring_half {d L : ℕ} (hd : 3 ≤ d) {a scale ρ α M_b : ℝ} {m_b : ℕ}
    {b : ℂ → ℂ} (_ha : 0 < a) (hscale : 0 < scale) (hρ : 0 < ρ) (hα : 0 < α) (hα4 : α ≤ Real.pi / 4)
    (hM_b : 0 < M_b)
    (hb_diff : DifferentiableOn ℂ b (Metric.ball 0 ρ ∪ {t : ℂ | t ≠ 0 ∧ |Complex.arg t| < α}))
    (hb_poly : ∀ t : ℂ, (t ∈ Metric.ball 0 ρ ∨ (t ≠ 0 ∧ |Complex.arg t| < α)) →
      ‖b t‖ ≤ M_b * (1 + ‖t‖) ^ m_b) :
    let f_germ : GermOneMinus :=
      (↑(fun t : ℝ => saddleAmpRep L a scale α b ((((-Real.log t) ^ (-(1 : ℝ) / ((d : ℝ) - 1))) : ℝ) : ℂ)) : GermOneMinus)
    ∃ hmem : f_germ ∈ GevreySubring d hd,
      (∀ m : ℤ, m < -((2 * L + 1 : ℕ) : ℤ) * (intrinsicHalfLevel d : ℤ) →
        (gevreySubringAsymp d hd ⟨f_germ, hmem⟩).coeff m = 0) ∧
      (gevreySubringAsymp d hd ⟨f_germ, hmem⟩).coeff
          (-((2 * L + 1 : ℕ) : ℤ) * (intrinsicHalfLevel d : ℤ)) =
        (a : ℂ) ^ (L + 1) * ((scale ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ) * b 0 := by
  intro f_germ
  let N₀ : ℤ := -((2 * L + 1 : ℕ) : ℤ)
  let c_pre : ℂ := (a : ℂ) ^ (L + 1) * ((scale ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
  let S₁ : HahnSeries ℤ ℂ :=
    HahnSeries.ofSuppBddBelow
      (fun m : ℤ =>
        if h : 0 ≤ m - N₀ ∧ (m - N₀) % 2 = 0 then
          let n : ℕ := Int.toNat ((m - N₀) / 2)
          c_pre * cauchyTaylorCoeff b (ρ / 2) n *
            (Real.Gamma ((n : ℝ) + 1 / 2) : ℂ) * ((scale : ℂ) ^ (-(n : ℤ)))
        else 0)
      (by
        refine ⟨N₀, fun m hm => ?_⟩
        simp only [Function.mem_support, ne_eq] at hm
        by_contra hlt; push Not at hlt
        have hneg : ¬ (0 ≤ m - N₀ ∧ (m - N₀) % 2 = 0) := by omega
        apply hm; simp only [hneg, ↓reduceDIte])
  have hS1_coeff_even : ∀ n : ℕ, S₁.coeff (N₀ + (2 * n : ℤ)) =
      c_pre * cauchyTaylorCoeff b (ρ / 2) n *
        (Real.Gamma ((n : ℝ) + 1 / 2) : ℂ) * ((scale : ℂ) ^ (-(n : ℤ))) := fun n => by
    change (if h : 0 ≤ (N₀ + (2 * n : ℤ)) - N₀ ∧ ((N₀ + (2 * n : ℤ)) - N₀) % 2 = 0 then _ else 0) = _
    have hc : 0 ≤ (N₀ + (2 * n : ℤ)) - N₀ ∧ ((N₀ + (2 * n : ℤ)) - N₀) % 2 = 0 := by omega
    simp only [hc, and_self, ↓reduceDIte]
    have hidx : Int.toNat (((N₀ + (2 * n : ℤ)) - N₀) / 2) = n := by omega
    rw [hidx]
  have hS1_coeff_odd : ∀ n : ℕ, S₁.coeff (N₀ + (2 * n + 1 : ℤ)) = 0 := fun n => by
    change (if h : 0 ≤ (N₀ + (2 * n + 1 : ℤ)) - N₀ ∧ ((N₀ + (2 * n + 1 : ℤ)) - N₀) % 2 = 0 then _ else 0) = 0
    have hneg : ¬ (0 ≤ (N₀ + (2 * n + 1 : ℤ)) - N₀ ∧ ((N₀ + (2 * n + 1 : ℤ)) - N₀) % 2 = 0) := by omega
    simp only [hneg, ↓reduceDIte]
  have hS1_lt : ∀ m : ℤ, m < N₀ → S₁.coeff m = 0 := fun m hm => by
    change (if h : 0 ≤ m - N₀ ∧ (m - N₀) % 2 = 0 then _ else 0) = 0
    have hneg : ¬ (0 ≤ m - N₀ ∧ (m - N₀) % 2 = 0) := by omega
    simp only [hneg, ↓reduceDIte]
  obtain ⟨C_g, A_g, hCg, hAg, hGev⟩ := laplaceSector_gevrey_bound
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hρ hα hα4 hM_b hb_diff hb_poly
  let r₀ : ℝ := min (scale ^ (1 / 2 : ℝ)) 1
  have hr₀ : 0 < r₀ := lt_min (Real.rpow_pos_of_pos hscale _) zero_lt_one
  let δ : ℝ := Real.pi / 4 + α / 8
  have hδ : Real.pi / (2 * (2 : ℝ)) < δ := by dsimp [δ]; linarith
  let A_eff : ℝ := max (A_g / scale) 1
  let C_v : ℝ := (‖c_pre‖ + 1) * C_g * A_eff * Real.exp 2
  let A_v : ℝ := A_eff * Real.exp 1
  have hAeff_pos : 0 < A_eff := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hAeff_ge1 : 1 ≤ A_eff := le_max_right _ _
  have hGev2 : HasSectorGevreyAsymp 2 (2 * (d - 1)) f_germ S₁ := by
    refine ⟨r₀, δ, C_v, A_v, N₀, fun v => saddleAmpRep L a scale α b (v ^ (-(2 : ℤ))),
      hr₀, by simpa using hδ, by dsimp [C_v]; positivity, by dsimp [A_v]; positivity,
      hS1_lt, ?_, ?_, ?_⟩
    · intro v hv0 hvr hva
      obtain ⟨_, hu_ne, hu_arg, _⟩ := v_inv_sq_scale_props hscale hα hα4 hv0 hvr hva
      have hv_ne : v ≠ 0 := norm_pos_iff.mp hv0
      have hdiff_v2 : DifferentiableAt ℂ (fun z : ℂ => z ^ (-(2 : ℤ))) v :=
        differentiableAt_zpow.mpr (Or.inl hv_ne)
      have hdiff_lap := laplaceSector_differentiableAt (by norm_num : (0 : ℝ) < 1 / 2)
        hρ hα hα4 hM_b hu_ne (lt_of_le_of_lt hu_arg (by linarith)) hb_diff hb_poly
      unfold saddleAmpRep
      have hcomp : DifferentiableAt ℂ (fun z : ℂ => laplaceSector b (1 / 2 : ℝ) α (z ^ (-(2 : ℤ)) * (scale : ℂ))) v :=
        DifferentiableAt.comp (f := fun z : ℂ => z ^ (-(2 : ℤ)) * (scale : ℂ))
          (g := laplaceSector b (1 / 2 : ℝ) α) v hdiff_lap (hdiff_v2.mul_const (scale : ℂ))
      exact ((hdiff_v2.mul_const (a : ℂ)).pow (L + 1)).mul hcomp
    · refine Filter.Germ.coe_eq.mpr (eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun t ht => ?_)
      have hs_pos : 0 < -Real.log t := neg_pos.mpr (Real.log_neg ht.1 ht.2)
      dsimp only
      refine congrArg (saddleAmpRep L a scale α b) ?_
      have hdm1 : (d : ℝ) - 1 ≠ 0 := by
        have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      rw [← Complex.ofReal_zpow]
      refine congrArg (fun r : ℝ => (r : ℂ)) ?_
      rw [← Real.rpow_intCast, ← Real.rpow_mul hs_pos.le]
      congr 1
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_ofNat, Nat.cast_one]
      push_cast; field_simp [hdm1]
    · intro v hv0 hvr hva N
      have hv_ne : v ≠ 0 := norm_pos_iff.mp hv0
      have hv_le1 : ‖v‖ ≤ 1 := le_of_lt (lt_of_lt_of_le hvr (min_le_right _ _))
      obtain ⟨hu1, hu_ne, hu_arg, hu_sqrt⟩ := v_inv_sq_scale_props hscale hα hα4 hv0 hvr hva
      set u : ℂ := v ^ (-(2 : ℤ)) * (scale : ℂ)
      let N' : ℕ := (N + 1) / 2
      have h2N'_ge : N ≤ 2 * N' := by dsimp [N']; omega
      have hN'_le_nat : N' ≤ N + 1 := by dsimp [N']; omega
      have hN'_le_real : (N' : ℝ) ≤ (N : ℝ) / 2 + 1 := by
        have h1 : 2 * N' ≤ N + 1 := by dsimp [N']; omega
        have h2 : (2 : ℝ) * (N' : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast h1
        linarith
      have hsum_eq : ∑ m ∈ Finset.range N, S₁.coeff (N₀ + (m : ℤ)) * v ^ m =
          c_pre * ∑ n ∈ Finset.range N',
            cauchyTaylorCoeff b (ρ / 2) n * (Real.Gamma ((n : ℝ) + 1 / 2) : ℂ) * u ^ (-(n : ℤ)) := by
        have hsub : (Finset.range N').image (fun n => 2 * n) ⊆ Finset.range N := fun m hm => by
          rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
          exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hn; dsimp [N'] at this; omega)
        rw [← Finset.sum_subset hsub, Finset.sum_image (fun _ _ _ _ h => by omega), Finset.mul_sum]
        · refine Finset.sum_congr rfl fun n _ => ?_
          rw [show N₀ + ((2 * n : ℕ) : ℤ) = N₀ + (2 * n : ℤ) by push_cast; rfl, hS1_coeff_even n]
          have hun : u ^ (-(n : ℤ)) = ((scale : ℂ) ^ (-(n : ℤ))) * v ^ (2 * n) := by
            dsimp [u]
            rw [mul_zpow, ← zpow_mul, show (-(2 : ℤ)) * (-(n : ℤ)) = ((2 * n : ℕ) : ℤ) by push_cast; ring,
              zpow_natCast, mul_comm]
          rw [hun]; ring
        · intro m hm hnot
          by_cases hev : m % 2 = 0
          · exfalso
            have hn_lt : m / 2 < N' := by have := Finset.mem_range.mp hm; dsimp [N']; omega
            exact hnot (Finset.mem_image.mpr ⟨m / 2, Finset.mem_range.mpr hn_lt, by omega⟩)
          · have hcast_odd : N₀ + (m : ℤ) = N₀ + (2 * ((m / 2 : ℕ) : ℤ) + 1) := by omega
            rw [hcast_odd, hS1_coeff_odd (m / 2), zero_mul]
      have hfac_lhs : v ^ (-N₀) * saddleAmpRep L a scale α b (v ^ (-(2 : ℤ))) =
          c_pre * (u ^ ((1 / 2 : ℝ) : ℂ) * laplaceSector b (1 / 2 : ℝ) α u) := by
        unfold saddleAmpRep
        rw [hu_sqrt]
        have hsc_canc : ((scale ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((scale ^ (1 / 2 : ℝ) : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, ← Real.rpow_add hscale, neg_add_cancel, Real.rpow_zero, Complex.ofReal_one]
        have hv_pow : v ^ (-N₀) * (v ^ (-(2 : ℤ))) ^ (L + 1) = v⁻¹ := by
          dsimp [N₀]
          rw [neg_neg, ← zpow_natCast (v ^ (-(2 : ℤ))) (L + 1), ← zpow_mul,
            ← zpow_add₀ hv_ne, show (2 * (L : ℤ) + 1 + -(2 : ℤ) * ((L + 1 : ℕ) : ℤ)) = -1 by push_cast; ring,
            zpow_neg_one]
        calc v ^ (-N₀) * ((v ^ (-(2 : ℤ)) * (a : ℂ)) ^ (L + 1) * laplaceSector b (1 / 2 : ℝ) α u)
            = (a : ℂ) ^ (L + 1) * (v ^ (-N₀) * (v ^ (-(2 : ℤ))) ^ (L + 1)) * laplaceSector b (1 / 2 : ℝ) α u := by
              rw [mul_pow]; ring
          _ = (a : ℂ) ^ (L + 1) * v⁻¹ * laplaceSector b (1 / 2 : ℝ) α u := by rw [hv_pow]
          _ = (a : ℂ) ^ (L + 1) * (((scale ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((scale ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
                v⁻¹ * laplaceSector b (1 / 2 : ℝ) α u := by rw [hsc_canc, mul_one]
          _ = c_pre * (((scale ^ (1 / 2 : ℝ) : ℝ) : ℂ) * v⁻¹ * laplaceSector b (1 / 2 : ℝ) α u) := by
              dsimp [c_pre]; ring
      rw [hfac_lhs, hsum_eq, ← mul_sub, norm_mul]
      have hstep := hGev u hu1 hu_arg N'
      have hu_norm_inv : ‖u‖ ^ (-(N' : ℤ)) = scale ^ (-(N' : ℤ)) * ‖v‖ ^ (2 * N') := by
        dsimp [u]
        rw [norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hscale.le,
          mul_zpow, ← zpow_mul, show (-(2 : ℤ)) * (-(N' : ℤ)) = ((2 * N' : ℕ) : ℤ) by push_cast; ring,
          zpow_natCast, mul_comm]
      rw [hu_norm_inv] at hstep
      have hA_comb : A_g ^ N' * scale ^ (-(N' : ℤ)) ≤ A_eff * A_eff ^ N := by
        rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, ← div_pow]
        calc (A_g / scale) ^ N' ≤ A_eff ^ N' := pow_le_pow_left₀ (by positivity) (le_max_left _ _) N'
          _ ≤ A_eff ^ (N + 1) := pow_le_pow_right₀ hAeff_ge1 hN'_le_nat
          _ = A_eff * A_eff ^ N := by rw [pow_succ']
      have hv_pow_le : ‖v‖ ^ (2 * N') ≤ ‖v‖ ^ N := pow_le_pow_of_le_one (norm_nonneg v) hv_le1 h2N'_ge
      have hgam_le : Real.Gamma (1 + (N' : ℝ)) ≤ Real.exp 2 * (Real.exp 1) ^ N * Real.Gamma (1 + (N : ℝ) / 2) := by
        have h1 := gamma_one_add_le_exp_mul_b (Nat.cast_nonneg N') hN'_le_real
        have h2 := gamma_one_add_nat_shift_le (x := (N : ℝ) / 2) (by positivity) 1
        rw [Nat.cast_one] at h2
        have hmerge : Real.exp 1 * Real.exp (1 * ((N : ℝ) / 2 + 1)) ≤ Real.exp 2 * (Real.exp 1) ^ N := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) N])
        calc Real.Gamma (1 + (N' : ℝ))
            ≤ Real.exp 1 * Real.Gamma (1 + ((N : ℝ) / 2 + 1)) := h1
          _ = Real.exp 1 * Real.Gamma (1 + (N : ℝ) / 2 + 1) := by rw [← add_assoc]
          _ ≤ Real.exp 1 * (Real.exp (1 * ((N : ℝ) / 2 + 1)) * Real.Gamma (1 + (N : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left h2 (Real.exp_pos 1).le
          _ = (Real.exp 1 * Real.exp (1 * ((N : ℝ) / 2 + 1))) * Real.Gamma (1 + (N : ℝ) / 2) := by ring
          _ ≤ (Real.exp 2 * (Real.exp 1) ^ N) * Real.Gamma (1 + (N : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right hmerge (Real.Gamma_pos_of_pos (by positivity)).le
      have hcast2 : ((2 : ℕ) : ℝ) = 2 := Nat.cast_ofNat
      rw [hcast2]
      calc ‖c_pre‖ * ‖u ^ ((1 / 2 : ℝ) : ℂ) * laplaceSector b (1 / 2 : ℝ) α u - _‖
          ≤ (‖c_pre‖ + 1) * (C_g * A_g ^ N' * Real.Gamma (1 + (N' : ℝ)) * (scale ^ (-(N' : ℤ)) * ‖v‖ ^ (2 * N'))) :=
            mul_le_mul (by linarith) hstep (norm_nonneg _) (by positivity)
        _ = (‖c_pre‖ + 1) * C_g * (A_g ^ N' * scale ^ (-(N' : ℤ))) * Real.Gamma (1 + (N' : ℝ)) * ‖v‖ ^ (2 * N') := by ring
        _ ≤ (‖c_pre‖ + 1) * C_g * (A_eff * A_eff ^ N) *
              (Real.exp 2 * (Real.exp 1) ^ N * Real.Gamma (1 + (N : ℝ) / 2)) * ‖v‖ ^ N := by gcongr
        _ = C_v * A_v ^ N * Real.Gamma (1 + (N : ℝ) / 2) * ‖v‖ ^ N := by dsimp [C_v, A_v]; rw [mul_pow]; ring
  -- Pull back from `(2, 2(d-1))` to `(intrinsicLevel d, intrinsicRamif d)` via `q = intrinsicHalfLevel d`!
  let K₀ : ℕ := intrinsicHalfLevel d
  have hK₀ : 0 < K₀ := intrinsicHalfLevel_pos hd
  have hpb := hasSectorGevreyAsymp_pullback_pow (k₀ := 2) (M₀ := 2 * (d - 1)) (q := K₀)
    (by omega) (by omega) hK₀ hGev2
  have hk_eq : K₀ * 2 = intrinsicLevel d := by rw [mul_comm, intrinsicLevel_eq_two_mul_half hd]
  have hM_eq : K₀ * (2 * (d - 1)) = intrinsicRamif d :=
    Nat.div_mul_cancel (Nat.dvd_lcm_right d (2 * (d - 1)))
  rw [hk_eq, hM_eq] at hpb
  let k_emb : ℤ ↪o ℤ :=
    { toFun := fun n => (K₀ : ℤ) * n
      inj' := fun _ _ h => mul_left_cancel₀ (by exact_mod_cast hK₀.ne') h
      map_rel_iff' := by intro a b; exact mul_le_mul_iff_right₀ (by exact_mod_cast hK₀ : (0 : ℤ) < K₀) }
  have hpb' : HasSectorGevreyAsymp (intrinsicLevel d) (intrinsicRamif d) f_germ (HahnSeries.embDomain k_emb S₁) := hpb
  have hmem : f_germ ∈ GevreySubring d hd := ⟨HahnSeries.embDomain k_emb S₁, hpb'⟩
  refine ⟨hmem, ?_, ?_⟩
  · intro m hm
    rw [gevreySubringAsymp_eq hd hpb']
    by_cases hr : m ∈ Set.range k_emb
    · rcases hr with ⟨n, rfl⟩
      rw [HahnSeries.embDomain_coeff]
      have hm' : (K₀ : ℤ) * n < N₀ * (K₀ : ℤ) := hm
      have hK0_pos : (0 : ℤ) < (K₀ : ℤ) := by exact_mod_cast hK₀
      exact hS1_lt n (by nlinarith)
    · exact HahnSeries.embDomain_of_notMem_range hr
  · rw [gevreySubringAsymp_eq hd hpb',
      show -((2 * L + 1 : ℕ) : ℤ) * (K₀ : ℤ) = k_emb N₀ by
        change _ = (K₀ : ℤ) * N₀; dsimp [N₀]; ring,
      HahnSeries.embDomain_coeff]
    have h0 := hS1_coeff_even 0
    simp only [Nat.cast_zero, mul_zero, add_zero, zero_add, neg_zero, zpow_zero, mul_one] at h0
    rw [h0, cauchyTaylorCoeff_zero (half_pos hρ)
      (hb_diff.mono fun t ht => Or.inl (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp ht) (half_lt_self hρ)))),
      Real.Gamma_one_half_eq]
    dsimp [c_pre]; ring

/-- Every summed endpoint amplitude `p^(L+1) * laplaceSector K 1 α p` lies in `GevreySubring d hd`. -/
theorem laplaceSector_mem_gevreySubring_one {d L : ℕ} (hd : 3 ≤ d) {ρ α M_K : ℝ} {m_K : ℕ}
    {K : ℂ → ℂ} (hρ : 0 < ρ) (hα : 0 < α) (hα4 : α ≤ Real.pi / 4) (hM_K : 0 < M_K)
    (hK_diff : DifferentiableOn ℂ K (Metric.ball 0 ρ ∪ {t : ℂ | t ≠ 0 ∧ |Complex.arg t| < α}))
    (hK_poly : ∀ t : ℂ, (t ∈ Metric.ball 0 ρ ∨ (t ≠ 0 ∧ |Complex.arg t| < α)) →
      ‖K t‖ ≤ M_K * (1 + ‖t‖) ^ m_K) :
    (↑(fun t : ℝ => endpointAmpRep L α K ((((-Real.log t) ^ (-(1 : ℝ) / ((d : ℝ) - 1))) : ℝ) : ℂ)) : GermOneMinus) ∈
      GevreySubring d hd := by
  let f_germ : GermOneMinus :=
    (↑(fun t : ℝ => endpointAmpRep L α K ((((-Real.log t) ^ (-(1 : ℝ) / ((d : ℝ) - 1))) : ℝ) : ℂ)) : GermOneMinus)
  let N₀ : ℤ := -((2 * L : ℕ) : ℤ)
  let S₁ : HahnSeries ℤ ℂ :=
    HahnSeries.ofSuppBddBelow
      (fun m : ℤ =>
        if h : 0 ≤ m - N₀ ∧ (m - N₀) % 2 = 0 then
          let n : ℕ := Int.toNat ((m - N₀) / 2)
          cauchyTaylorCoeff K (ρ / 2) n * (Real.Gamma ((n : ℝ) + 1) : ℂ)
        else 0)
      (by
        refine ⟨N₀, fun m hm => ?_⟩
        simp only [Function.mem_support, ne_eq] at hm
        by_contra hlt; push Not at hlt
        have hneg : ¬ (0 ≤ m - N₀ ∧ (m - N₀) % 2 = 0) := by omega
        apply hm; simp only [hneg, ↓reduceDIte])
  have hS1_coeff_even : ∀ n : ℕ, S₁.coeff (N₀ + (2 * n : ℤ)) =
      cauchyTaylorCoeff K (ρ / 2) n * (Real.Gamma ((n : ℝ) + 1) : ℂ) := fun n => by
    change (if h : 0 ≤ (N₀ + (2 * n : ℤ)) - N₀ ∧ ((N₀ + (2 * n : ℤ)) - N₀) % 2 = 0 then _ else 0) = _
    have hc : 0 ≤ (N₀ + (2 * n : ℤ)) - N₀ ∧ ((N₀ + (2 * n : ℤ)) - N₀) % 2 = 0 := by omega
    simp only [hc, and_self, ↓reduceDIte]
    have hidx : Int.toNat (((N₀ + (2 * n : ℤ)) - N₀) / 2) = n := by omega
    rw [hidx]
  have hS1_coeff_odd : ∀ n : ℕ, S₁.coeff (N₀ + (2 * n + 1 : ℤ)) = 0 := fun n => by
    change (if h : 0 ≤ (N₀ + (2 * n + 1 : ℤ)) - N₀ ∧ ((N₀ + (2 * n + 1 : ℤ)) - N₀) % 2 = 0 then _ else 0) = 0
    have hneg : ¬ (0 ≤ (N₀ + (2 * n + 1 : ℤ)) - N₀ ∧ ((N₀ + (2 * n + 1 : ℤ)) - N₀) % 2 = 0) := by omega
    simp only [hneg, ↓reduceDIte]
  have hS1_lt : ∀ m : ℤ, m < N₀ → S₁.coeff m = 0 := fun m hm => by
    change (if h : 0 ≤ m - N₀ ∧ (m - N₀) % 2 = 0 then _ else 0) = 0
    have hneg : ¬ (0 ≤ m - N₀ ∧ (m - N₀) % 2 = 0) := by omega
    simp only [hneg, ↓reduceDIte]
  obtain ⟨C_g, A_g, hCg, hAg, hGev⟩ := laplaceSector_gevrey_bound
    zero_lt_one le_rfl hρ hα hα4 hM_K hK_diff hK_poly
  let A_eff : ℝ := max A_g 1
  let C_v : ℝ := C_g * A_eff * Real.exp 2
  let A_v : ℝ := A_eff * Real.exp 1
  have hAeff_ge1 : 1 ≤ A_eff := le_max_right _ _
  have hGev2 : HasSectorGevreyAsymp 2 (2 * (d - 1)) f_germ S₁ := by
    refine ⟨1, Real.pi / 4 + α / 8, C_v, A_v, N₀, fun v => endpointAmpRep L α K (v ^ (-(2 : ℤ))),
      zero_lt_one, by linarith, by dsimp [C_v]; positivity, by dsimp [A_v]; positivity,
      hS1_lt, ?_, ?_, ?_⟩
    · intro v hv0 hvr hva
      have hvr' : ‖v‖ < min ((1 : ℝ) ^ (1 / 2 : ℝ)) 1 := by simpa using hvr
      obtain ⟨_, hu_ne, hu_arg, _⟩ := v_inv_sq_scale_props zero_lt_one hα hα4 hv0 hvr' hva
      simp only [Complex.ofReal_one, mul_one] at hu_ne hu_arg
      have hv_ne : v ≠ 0 := norm_pos_iff.mp hv0
      have hdiff_v2 : DifferentiableAt ℂ (fun z : ℂ => z ^ (-(2 : ℤ))) v :=
        differentiableAt_zpow.mpr (Or.inl hv_ne)
      have hdiff_lap := laplaceSector_differentiableAt zero_lt_one hρ hα hα4 hM_K
        hu_ne (lt_of_le_of_lt hu_arg (by linarith)) hK_diff hK_poly
      unfold endpointAmpRep
      have hcomp : DifferentiableAt ℂ (fun z : ℂ => laplaceSector K 1 α (z ^ (-(2 : ℤ)))) v :=
        DifferentiableAt.comp (f := fun z : ℂ => z ^ (-(2 : ℤ)))
          (g := laplaceSector K 1 α) v hdiff_lap hdiff_v2
      exact (hdiff_v2.pow (L + 1)).mul hcomp
    · refine Filter.Germ.coe_eq.mpr (eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun t ht => ?_)
      have hs_pos : 0 < -Real.log t := neg_pos.mpr (Real.log_neg ht.1 ht.2)
      dsimp only
      refine congrArg (endpointAmpRep L α K) ?_
      have hdm1 : (d : ℝ) - 1 ≠ 0 := by
        have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      rw [← Complex.ofReal_zpow]
      refine congrArg (fun r : ℝ => (r : ℂ)) ?_
      rw [← Real.rpow_intCast, ← Real.rpow_mul hs_pos.le]; congr 1
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_ofNat, Nat.cast_one]
      push_cast; field_simp [hdm1]
    · intro v hv0 hvr hva N
      have hv_ne : v ≠ 0 := norm_pos_iff.mp hv0
      have hvr' : ‖v‖ < min ((1 : ℝ) ^ (1 / 2 : ℝ)) 1 := by simpa using hvr
      obtain ⟨hu1, hu_ne, hu_arg, _⟩ := v_inv_sq_scale_props zero_lt_one hα hα4 hv0 hvr' hva
      simp only [Complex.ofReal_one, mul_one] at hu1 hu_ne hu_arg
      set u : ℂ := v ^ (-(2 : ℤ))
      let N' : ℕ := (N + 1) / 2
      have h2N'_ge : N ≤ 2 * N' := by dsimp [N']; omega
      have hN'_le_nat : N' ≤ N + 1 := by dsimp [N']; omega
      have hN'_le_real : (N' : ℝ) ≤ (N : ℝ) / 2 + 1 := by
        have h1 : 2 * N' ≤ N + 1 := by dsimp [N']; omega
        have h2 : (2 : ℝ) * (N' : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast h1
        linarith
      have hsum_eq : ∑ m ∈ Finset.range N, S₁.coeff (N₀ + (m : ℤ)) * v ^ m =
          ∑ n ∈ Finset.range N',
            cauchyTaylorCoeff K (ρ / 2) n * (Real.Gamma ((n : ℝ) + 1) : ℂ) * u ^ (-(n : ℤ)) := by
        have hsub : (Finset.range N').image (fun n => 2 * n) ⊆ Finset.range N := fun m hm => by
          rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
          exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hn; dsimp [N'] at this; omega)
        rw [← Finset.sum_subset hsub, Finset.sum_image (fun _ _ _ _ h => by omega)]
        · refine Finset.sum_congr rfl fun n _ => ?_
          rw [show N₀ + ((2 * n : ℕ) : ℤ) = N₀ + (2 * n : ℤ) by push_cast; rfl, hS1_coeff_even n]
          have hun : u ^ (-(n : ℤ)) = v ^ (2 * n) := by
            dsimp [u]; rw [← zpow_mul, show (-(2 : ℤ)) * (-(n : ℤ)) = ((2 * n : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
          rw [hun]
        · intro m hm hnot
          by_cases hev : m % 2 = 0
          · exfalso
            have hn_lt : m / 2 < N' := by have := Finset.mem_range.mp hm; dsimp [N']; omega
            exact hnot (Finset.mem_image.mpr ⟨m / 2, Finset.mem_range.mpr hn_lt, by omega⟩)
          · have hcast_odd : N₀ + (m : ℤ) = N₀ + (2 * ((m / 2 : ℕ) : ℤ) + 1) := by omega
            rw [hcast_odd, hS1_coeff_odd (m / 2), zero_mul]
      have hfac_lhs : v ^ (-N₀) * endpointAmpRep L α K u = u ^ ((1 : ℝ) : ℂ) * laplaceSector K 1 α u := by
        unfold endpointAmpRep
        rw [Complex.ofReal_one, Complex.cpow_one]
        have hv_pow : v ^ (-N₀) * u ^ (L + 1) = u := by
          dsimp [N₀, u]
          rw [neg_neg, ← zpow_natCast (v ^ (-(2 : ℤ))) (L + 1), ← zpow_mul, ← zpow_add₀ hv_ne]
          congr 1; push_cast; ring
        rw [← mul_assoc, hv_pow]
      rw [hfac_lhs, hsum_eq]
      have hstep := hGev u hu1 hu_arg N'
      have hu_norm_inv : ‖u‖ ^ (-(N' : ℤ)) = ‖v‖ ^ (2 * N') := by
        dsimp [u]; rw [norm_zpow, ← zpow_mul, show (-(2 : ℤ)) * (-(N' : ℤ)) = ((2 * N' : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      rw [hu_norm_inv] at hstep
      have hA_comb : A_g ^ N' ≤ A_eff * A_eff ^ N :=
        (pow_le_pow_left₀ hAg.le (le_max_left _ _) N').trans
          ((pow_le_pow_right₀ hAeff_ge1 hN'_le_nat).trans_eq (pow_succ' _ _))
      have hv_pow_le : ‖v‖ ^ (2 * N') ≤ ‖v‖ ^ N := pow_le_pow_of_le_one (norm_nonneg v) hvr.le h2N'_ge
      have hgam_le : Real.Gamma (1 + (N' : ℝ)) ≤ Real.exp 2 * (Real.exp 1) ^ N * Real.Gamma (1 + (N : ℝ) / 2) := by
        have h1 := gamma_one_add_le_exp_mul_b (Nat.cast_nonneg N') hN'_le_real
        have h2 := gamma_one_add_nat_shift_le (x := (N : ℝ) / 2) (by positivity) 1
        rw [Nat.cast_one] at h2
        have hmerge : Real.exp 1 * Real.exp (1 * ((N : ℝ) / 2 + 1)) ≤ Real.exp 2 * (Real.exp 1) ^ N := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) N])
        calc Real.Gamma (1 + (N' : ℝ))
            ≤ Real.exp 1 * Real.Gamma (1 + ((N : ℝ) / 2 + 1)) := h1
          _ = Real.exp 1 * Real.Gamma (1 + (N : ℝ) / 2 + 1) := by rw [← add_assoc]
          _ ≤ Real.exp 1 * (Real.exp (1 * ((N : ℝ) / 2 + 1)) * Real.Gamma (1 + (N : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left h2 (Real.exp_pos 1).le
          _ = (Real.exp 1 * Real.exp (1 * ((N : ℝ) / 2 + 1))) * Real.Gamma (1 + (N : ℝ) / 2) := by ring
          _ ≤ (Real.exp 2 * (Real.exp 1) ^ N) * Real.Gamma (1 + (N : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right hmerge (Real.Gamma_pos_of_pos (by positivity)).le
      have hcast2 : ((2 : ℕ) : ℝ) = 2 := Nat.cast_ofNat
      rw [hcast2]
      calc ‖u ^ ((1 : ℝ) : ℂ) * laplaceSector K 1 α u - _‖
          ≤ C_g * A_g ^ N' * Real.Gamma (1 + (N' : ℝ)) * ‖v‖ ^ (2 * N') := hstep
        _ ≤ C_g * (A_eff * A_eff ^ N) * (Real.exp 2 * (Real.exp 1) ^ N * Real.Gamma (1 + (N : ℝ) / 2)) * ‖v‖ ^ N := by gcongr
        _ = C_v * A_v ^ N * Real.Gamma (1 + (N : ℝ) / 2) * ‖v‖ ^ N := by dsimp [C_v, A_v]; rw [mul_pow]; ring
  let K₀ : ℕ := intrinsicHalfLevel d
  have hK₀ : 0 < K₀ := intrinsicHalfLevel_pos hd
  have hpb := hasSectorGevreyAsymp_pullback_pow (k₀ := 2) (M₀ := 2 * (d - 1)) (q := K₀)
    (by omega) (by omega) hK₀ hGev2
  have hk_eq : K₀ * 2 = intrinsicLevel d := by rw [mul_comm, intrinsicLevel_eq_two_mul_half hd]
  have hM_eq : K₀ * (2 * (d - 1)) = intrinsicRamif d :=
    Nat.div_mul_cancel (Nat.dvd_lcm_right d (2 * (d - 1)))
  rw [hk_eq, hM_eq] at hpb
  exact ⟨_, hpb⟩

/-- Zero-mode germ `-(δ_{j,0}/2) + (1/d) Γ(j + 1/d) (-log t)^{-(j + 1/d)}` lies in `GevreySubring d hd`. -/
theorem zeroMode_mem_gevreySubring {d j : ℕ} (hd : 3 ≤ d) :
    (↑(fun t : ℝ =>
      (-(if j = 0 then (1 / 2 : ℂ) else 0)) +
        (((1 / (d : ℝ)) * Real.Gamma ((j : ℝ) + 1 / (d : ℝ)) : ℝ) : ℂ) *
          ((((-Real.log t) ^ (-((j : ℝ) + 1 / (d : ℝ))) : ℝ) : ℂ))) : GermOneMinus) ∈
      GevreySubring d hd := by
  let c0 : ℂ := -(if j = 0 then (1 / 2 : ℂ) else 0)
  let c1 : ℂ := (((1 / (d : ℝ)) * Real.Gamma ((j : ℝ) + 1 / (d : ℝ)) : ℝ) : ℂ)
  let m : ℤ := -((intrinsicRamif d * j + intrinsicRamif d / d : ℕ) : ℤ)
  have hconst : (↑(fun _ : ℝ => c0) : GermOneMinus) ∈ GevreySubring d hd :=
    ⟨HahnSeries.C c0, hasSectorGevreyAsymp_const_b (intrinsicLevel_pos hd) c0⟩
  have hpow : (↑(fun t : ℝ => c1 * ((((-Real.log t) ^ ((1 : ℝ) / (intrinsicRamif d : ℝ))) : ℝ) : ℂ) ^ m) : GermOneMinus) ∈
      GevreySubring d hd :=
    ⟨HahnSeries.single m c1, hasSectorGevreyAsymp_single_b (intrinsicLevel_pos hd) m c1⟩
  have hsum := (GevreySubring d hd).add_mem hconst hpow
  have heq : (↑(fun _ : ℝ => c0) : GermOneMinus) +
      (↑(fun t : ℝ => c1 * ((((-Real.log t) ^ ((1 : ℝ) / (intrinsicRamif d : ℝ))) : ℝ) : ℂ) ^ m) : GermOneMinus) =
      (↑(fun t : ℝ => c0 + c1 * ((((-Real.log t) ^ (-((j : ℝ) + 1 / (d : ℝ))) : ℝ) : ℂ))) : GermOneMinus) := by
    refine Filter.Germ.coe_eq.mpr (eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun t ht => ?_)
    have hs_pos : 0 < -Real.log t := neg_pos.mpr (Real.log_neg ht.1 ht.2)
    dsimp only
    congr 2
    rw [← Complex.ofReal_zpow]
    congr 1
    rw [← Real.rpow_intCast, ← Real.rpow_mul hs_pos.le]
    congr 1
    have hM0_pos : (0 : ℝ) < (intrinsicRamif d : ℝ) := by exact_mod_cast intrinsicRamif_pos hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hdvd : d ∣ intrinsicRamif d := Nat.dvd_lcm_left d (2 * (d - 1))
    have hdiv_cast : ((intrinsicRamif d / d : ℕ) : ℝ) = (intrinsicRamif d : ℝ) / (d : ℝ) :=
      Nat.cast_div hdvd hd_pos.ne'
    have hm_cast : (m : ℝ) = -((intrinsicRamif d : ℝ) * (j : ℝ) + (intrinsicRamif d : ℝ) / (d : ℝ)) := by
      have h1 : m = -((intrinsicRamif d * j + intrinsicRamif d / d : ℕ) : ℤ) := rfl
      rw [h1, Int.cast_neg, Int.cast_natCast, Nat.cast_add, Nat.cast_mul, hdiv_cast]
    rw [hm_cast]
    calc (1 : ℝ) / (intrinsicRamif d : ℝ) * -((intrinsicRamif d : ℝ) * (j : ℝ) + (intrinsicRamif d : ℝ) / (d : ℝ))
        = -(((intrinsicRamif d : ℝ) / (intrinsicRamif d : ℝ)) * (j : ℝ) +
            ((intrinsicRamif d : ℝ) / (intrinsicRamif d : ℝ)) * (1 / (d : ℝ))) := by ring
      _ = -((j : ℝ) + 1 / (d : ℝ)) := by rw [div_self hM0_pos.ne', one_mul, one_mul]
  rwa [← heq]

end ChowlaChowla

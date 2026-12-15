/-
  ChowlaMultisummation.lean — Lean 4.36.0 + Mathlib v4.36.0
  Unconditional Formalization of the Acceleration Kernel, Stage-Sum
  Holomorphy & Growth, Taylor Resummation, and Borel–Laplace Multisummation
  Uniqueness (paper Section 3.3).

  Target toolchain: Lean 4.36.0 + Mathlib v4.36.0 (`autoImplicit = false`,
  `relaxedAutoImplicit = false`). Every public declaration depends on no axioms outside
  the standard three `[propext, Classical.choice, Quot.sound]`.
-/

import ChowlaHankelBorel

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Classical Polynomial Topology
open MeasureTheory

noncomputable section

namespace ChowlaChowla

/-!
## Section 3: Acceleration Kernel, Stage Induction, & `multisummation_uniqueness`
-/

private lemma intervalIntegrable_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) : IntervalIntegrable (fun y : ℝ => ∑ i ∈ s, f i y) volume a b := by
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact intervalIntegrable_const
  | insert c s hc ih =>
    simp_rw [Finset.sum_insert hc]; exact (hf c (Finset.mem_insert_self c s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integrableOn_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {E : Set ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) E) : IntegrableOn (fun x : ℝ => ∑ i ∈ s, f i x) E := by
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact integrableOn_zero
  | insert c s hc ih =>
    simp_rw [Finset.sum_insert hc]; exact (hf c (Finset.mem_insert_self c s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {E : Set ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) E) : ∫ x in E, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in E, f i x := by
  induction s using Finset.induction with
  | empty => simp
  | insert c s hc ih =>
    simp_rw [Finset.sum_insert hc]
    rw [integral_add (hf c (Finset.mem_insert_self c s))
      (integrableOn_finset_sum_aux s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma differentiableWithinAt_finset_prod_aux {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    {E : Set ℂ} {z : ℂ} (hf : ∀ i ∈ s, DifferentiableWithinAt ℂ (f i) E z) :
    DifferentiableWithinAt ℂ (fun w => ∏ i ∈ s, f i w) E z := by
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty]; exact differentiableWithinAt_const 1
  | insert c s hc ih =>
    simp_rw [Finset.prod_insert hc]; exact (hf c (Finset.mem_insert_self c s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction with
  | empty => simp
  | insert c s hc ih =>
    rw [Finset.prod_insert hc, Finset.prod_insert hc]
    exact mul_le_mul (h1 c (Finset.mem_insert_self c s))
      (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (le_trans (h0 c (Finset.mem_insert_self c s)) (h1 c (Finset.mem_insert_self c s)))

lemma hankelIntegral_sub {L β : ℝ} {f₁ f₂ : ℂ → ℂ}
    (hv₁ : IntervalIntegrable (fun y : ℝ => f₁ ((L : ℂ) + (y : ℂ) * Complex.I)) volume (-β) β)
    (hv₂ : IntervalIntegrable (fun y : ℝ => f₂ ((L : ℂ) + (y : ℂ) * Complex.I)) volume (-β) β)
    (ht₁ : IntegrableOn (fun x : ℝ => f₁ ((x : ℂ) + (β : ℂ) * Complex.I)) (Set.Ioi L))
    (ht₂ : IntegrableOn (fun x : ℝ => f₂ ((x : ℂ) + (β : ℂ) * Complex.I)) (Set.Ioi L))
    (hb₁ : IntegrableOn (fun x : ℝ => f₁ ((x : ℂ) + ((-β : ℝ) : ℂ) * Complex.I)) (Set.Ioi L))
    (hb₂ : IntegrableOn (fun x : ℝ => f₂ ((x : ℂ) + ((-β : ℝ) : ℂ) * Complex.I)) (Set.Ioi L)) :
    hankelIntegral L β (fun ζ => f₁ ζ - f₂ ζ) = hankelIntegral L β f₁ - hankelIntegral L β f₂ := by
  simp only [hankelIntegral]; rw [intervalIntegral.integral_sub hv₁ hv₂, integral_sub ht₁ ht₂, integral_sub hb₁ hb₂]; ring

lemma hankelIntegral_finset_sum {ι : Type*} {L β : ℝ} (s : Finset ι) (F : ι → ℂ → ℂ)
    (hv : ∀ i ∈ s, IntervalIntegrable (fun y : ℝ => F i ((L : ℂ) + (y : ℂ) * Complex.I)) volume (-β) β)
    (ht : ∀ i ∈ s, IntegrableOn (fun x : ℝ => F i ((x : ℂ) + (β : ℂ) * Complex.I)) (Set.Ioi L))
    (hb : ∀ i ∈ s, IntegrableOn (fun x : ℝ => F i ((x : ℂ) + ((-β : ℝ) : ℂ) * Complex.I)) (Set.Ioi L)) :
    hankelIntegral L β (fun ζ => ∑ i ∈ s, F i ζ) = ∑ i ∈ s, hankelIntegral L β (F i) := by
  induction s using Finset.induction with
  | empty => simp [hankelIntegral]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [hankelIntegral_add (f₁ := F a) (f₂ := fun ζ => ∑ i ∈ s, F i ζ)
      (hv a (Finset.mem_insert_self a s)) (intervalIntegrable_finset_sum_aux s fun i hi => hv i (Finset.mem_insert_of_mem hi))
      (ht a (Finset.mem_insert_self a s)) (integrableOn_finset_sum_aux s fun i hi => ht i (Finset.mem_insert_of_mem hi))
      (hb a (Finset.mem_insert_self a s)) (integrableOn_finset_sum_aux s fun i hi => hb i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hv i (Finset.mem_insert_of_mem hi)) (fun i hi => ht i (Finset.mem_insert_of_mem hi))
        (fun i hi => hb i (Finset.mem_insert_of_mem hi))]

/-- Log-polar acceleration kernel `K_α(s, t)` (paper Section 3.3). -/
def accelKernel (α L β s t : ℝ) : ℂ :=
  hankelIntegral L β (fun ζ =>
    Complex.exp ((s : ℂ) * Complex.exp ζ - (t : ℂ) * Complex.exp ((α : ℂ) * ζ) + (α : ℂ) * ζ))

private lemma accelKernel_re_exp_ray {α β s t : ℝ} (x r_sign : ℝ) (hrs : r_sign = β ∨ r_sign = -β) :
    ((s : ℂ) * Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I) -
      (t : ℂ) * Complex.exp ((α : ℂ) * ((x : ℂ) + (r_sign : ℂ) * Complex.I)) +
      (α : ℂ) * ((x : ℂ) + (r_sign : ℂ) * Complex.I)).re =
      s * Real.cos β * Real.exp x - t * Real.cos (α * β) * Real.exp (α * x) + α * x := by
  have h1 : (Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I)).re = Real.cos β * Real.exp x := by
    rw [Complex.exp_add, Complex.mul_re, Complex.exp_ofReal_re, Complex.exp_ofReal_im, Complex.exp_mul_I]
    simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
      Complex.I_re, Complex.sin_ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul]
    rcases hrs with rfl | rfl
    · ring
    · rw [Real.cos_neg]; ring
  have h2 : (Complex.exp ((α : ℂ) * ((x : ℂ) + (r_sign : ℂ) * Complex.I))).re = Real.cos (α * β) * Real.exp (α * x) := by
    have hmul : (α : ℂ) * ((x : ℂ) + (r_sign : ℂ) * Complex.I) =
        ((α * x : ℝ) : ℂ) + ((α * r_sign : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hmul, Complex.exp_add, Complex.mul_re, Complex.exp_ofReal_re, Complex.exp_ofReal_im, Complex.exp_mul_I]
    simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
      Complex.I_re, Complex.sin_ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul]
    rcases hrs with rfl | rfl
    · ring
    · rw [mul_neg, Real.cos_neg]; ring
  rw [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, h1, h2]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]; ring

private lemma accelKernel_integrable_rays {α L β s t : ℝ} (hα0 : 0 < α)
    (hβ1 : Real.pi / 2 < β) (hβ2 : β < Real.pi) (hαβ : α * β < Real.pi / 2)
    (hs : 0 < s) (ht : 0 < t) (r_sign : ℝ) (hrs : r_sign = β ∨ r_sign = -β) :
    IntegrableOn (fun x : ℝ =>
      Complex.exp ((s : ℂ) * Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I) -
        (t : ℂ) * Complex.exp ((α : ℂ) * ((x : ℂ) + (r_sign : ℂ) * Complex.I)) +
        (α : ℂ) * ((x : ℂ) + (r_sign : ℂ) * Complex.I))) (Set.Ioi L) := by
  have hc2 : 0 < (-Real.cos β) * s := mul_pos (neg_pos.mpr (Real.cos_neg_of_pi_div_two_lt_of_lt hβ1 (by linarith))) hs
  have hcos1 : 0 < Real.cos (α * β) := Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], hαβ⟩
  have hdom : IntegrableOn (fun x : ℝ => Real.exp (α * x - ((-Real.cos β) * s) * Real.exp (1 * x))) (Set.Ioi L) :=
    integrableOn_exp_linear_sub_exp (L := L) zero_lt_one hc2 α
  refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
  rw [Complex.norm_exp, accelKernel_re_exp_ray x r_sign hrs, one_mul]
  exact Real.exp_le_exp.mpr (by linarith [mul_nonneg (mul_nonneg ht.le hcos1.le) (Real.exp_pos (α * x)).le])

/-- Contour-shift invariance of `accelKernel` for ANY `L₁, L₂ : ℝ` (integrand is entire!). -/
theorem accelKernel_eq_of_L {α L₁ L₂ β s t : ℝ} (hα0 : 0 < α)
    (hβ1 : Real.pi / 2 < β) (hβ2 : β < Real.pi) (hαβ : α * β < Real.pi / 2)
    (hs : 0 < s) (ht : 0 < t) : accelKernel α L₁ β s t = accelKernel α L₂ β s t := by
  have hβ_pos : 0 < β := lt_trans (by positivity) hβ1
  have hent : Differentiable ℂ (fun ζ : ℂ =>
      Complex.exp ((s : ℂ) * Complex.exp ζ - (t : ℂ) * Complex.exp ((α : ℂ) * ζ) + (α : ℂ) * ζ)) := by fun_prop
  rcases le_total L₁ L₂ with hle | hle
  · exact hankelIntegral_shift_L hle hβ_pos hent.differentiableOn
      (accelKernel_integrable_rays hα0 hβ1 hβ2 hαβ hs ht β (Or.inl rfl))
      (accelKernel_integrable_rays hα0 hβ1 hβ2 hαβ hs ht (-β) (Or.inr rfl))
  · exact (hankelIntegral_shift_L hle hβ_pos hent.differentiableOn
      (accelKernel_integrable_rays hα0 hβ1 hβ2 hαβ hs ht β (Or.inl rfl))
      (accelKernel_integrable_rays hα0 hβ1 hβ2 hαβ hs ht (-β) (Or.inr rfl))).symm

/-- Ray bound helper for `accelKernel_norm_le`. -/
private lemma accelKernel_norm_ray_bound {α β s t r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ1 : Real.pi / 2 < β) (hβ2 : β < Real.pi) (hαβ : α * β < Real.pi / 2)
    (hs : 0 < s) (ht : 0 < t) (hr1 : 1 ≤ r) (r_sign : ℝ) (hrs : r_sign = β ∨ r_sign = -β) :
    let c0 : ℝ := min (1 / 2) (-Real.cos β)
    let L_opt : ℝ := Real.log (s⁻¹ * r)
    ‖∫ x in Set.Ioi L_opt,
        Complex.exp ((s : ℂ) * Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I) -
          (t : ℂ) * Complex.exp ((α : ℂ) * ((x : ℂ) + (r_sign : ℂ) * Complex.I)) +
          (α : ℂ) * ((x : ℂ) + (r_sign : ℂ) * Complex.I))‖ ≤
      (1 / (-Real.cos β)) * s ^ (-α) * Real.exp (-c0 * r) := by
  intro c0 L_opt
  have hc1 : 0 < Real.cos (α * β) := Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], hαβ⟩
  have hc2 : 0 < -Real.cos β := neg_pos.mpr (Real.cos_neg_of_pi_div_two_lt_of_lt hβ1 (by linarith))
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  let R : ℝ := s⁻¹ * r
  have hR_pos : 0 < R := mul_pos (inv_pos.mpr hs) hr_pos
  have hsR : s * R = r := by dsimp [R]; rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  have hdom_int : IntegrableOn (fun x : ℝ =>
      (s ^ (-α) * s) * (Real.exp x * Real.exp (-((-Real.cos β) * s) * Real.exp x))) (Set.Ioi L_opt) := by
    have h := (integrableOn_exp_linear_sub_exp (L := L_opt) zero_lt_one (mul_pos hc2 hs) 1).const_mul (s ^ (-α) * s)
    refine IntegrableOn.congr_fun h (fun x _ => ?_) measurableSet_Ioi
    rw [one_mul, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, ← neg_mul]
  have h1 : ‖∫ x in Set.Ioi L_opt,
        Complex.exp ((s : ℂ) * Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I) -
          (t : ℂ) * Complex.exp ((α : ℂ) * ((x : ℂ) + (r_sign : ℂ) * Complex.I)) +
          (α : ℂ) * ((x : ℂ) + (r_sign : ℂ) * Complex.I))‖ ≤
      ∫ x in Set.Ioi L_opt,
        (s ^ (-α) * s) * (Real.exp x * Real.exp (-((-Real.cos β) * s) * Real.exp x)) := by
    refine le_trans (norm_integral_le_integral_norm _) ?_
    refine setIntegral_mono_on (accelKernel_integrable_rays hα0 hβ1 hβ2 hαβ hs ht r_sign hrs).norm
      hdom_int measurableSet_Ioi fun x hx => ?_
    rw [Complex.norm_exp, accelKernel_re_exp_ray x r_sign hrs]
    have hsx_ge1 : 1 ≤ s * Real.exp x := by
      have hxR : R ≤ Real.exp x := by
        rw [show R = Real.exp L_opt from (Real.exp_log hR_pos).symm]
        exact Real.exp_le_exp.mpr (le_of_lt hx)
      nlinarith [mul_le_mul_of_nonneg_left hxR hs.le]
    have hαx_le : Real.exp (α * x) ≤ s ^ (-α) * (s * Real.exp x) := by
      have hpow_le : (s * Real.exp x) ^ α ≤ s * Real.exp x := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hsx_ge1 hα1.le
      have heq : Real.exp (α * x) = s ^ (-α) * (s * Real.exp x) ^ α := by
        rw [Real.mul_rpow hs.le (Real.exp_pos x).le, ← mul_assoc, ← Real.rpow_add hs, neg_add_cancel,
          Real.rpow_zero, one_mul, ← Real.exp_mul, mul_comm]
      rw [heq]; exact mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg hs.le _)
    have hterm_nn : 0 ≤ t * Real.cos (α * β) * Real.exp (α * x) := by positivity
    have hexp_le : Real.exp (s * Real.cos β * Real.exp x - t * Real.cos (α * β) * Real.exp (α * x) + α * x) ≤
        Real.exp (-((-Real.cos β) * s) * Real.exp x) * Real.exp (α * x) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have h2 := mul_le_mul_of_nonneg_left hαx_le (Real.exp_pos (-((-Real.cos β) * s) * Real.exp x)).le
    linarith [le_trans hexp_le h2]
  have h2 : ∫ x in Set.Ioi L_opt,
        (s ^ (-α) * s) * (Real.exp x * Real.exp (-((-Real.cos β) * s) * Real.exp x)) =
      (1 / (-Real.cos β)) * s ^ (-α) * Real.exp (-((-Real.cos β) * r)) := by
    rw [integral_const_mul, integral_Ioi_exp_mul_exp_neg_exp (L := L_opt) (mul_pos hc2 hs),
      Real.exp_log hR_pos]
    have hmul : -((-Real.cos β) * s) * R = -((-Real.cos β) * r) := by
      rw [← hsR]; ring
    rw [hmul, div_eq_mul_inv, mul_inv, one_div]
    calc s ^ (-α) * s * (Real.exp (-((-Real.cos β) * r)) * ((-Real.cos β)⁻¹ * s⁻¹))
        = (-Real.cos β)⁻¹ * s ^ (-α) * Real.exp (-((-Real.cos β) * r)) * (s * s⁻¹) := by ring
      _ = (-Real.cos β)⁻¹ * s ^ (-α) * Real.exp (-((-Real.cos β) * r)) := by rw [mul_inv_cancel₀ hs.ne', mul_one]
  have hexp_c0 : Real.exp (-((-Real.cos β) * r)) ≤ Real.exp (-c0 * r) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_right (1 / 2 : ℝ) (-Real.cos β)])
  rw [h2] at h1
  exact le_trans h1 (mul_le_mul_of_nonneg_left hexp_c0 (by positivity))

/-- Vertical-segment bound helper for `accelKernel_norm_le`. -/
private lemma accelKernel_norm_arc_bound {α β s t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ1 : Real.pi / 2 < β) (hβ2 : β < Real.pi) (hαβ : α * β < Real.pi / 2)
    (hs : 0 < s) (ht : 0 < t) :
    let ε : ℝ := Real.cos (α * β) / 2
    let c0 : ℝ := min (1 / 2) (-Real.cos β)
    let T : ℝ := t / s ^ α
    let r : ℝ := max 1 ((ε * T) ^ (1 / (1 - α)))
    let L_opt : ℝ := Real.log (s⁻¹ * r)
    ‖Complex.I * ∫ y in (-β)..β,
      Complex.exp ((s : ℂ) * Complex.exp ((L_opt : ℂ) + (y : ℂ) * Complex.I) -
        (t : ℂ) * Complex.exp ((α : ℂ) * ((L_opt : ℂ) + (y : ℂ) * Complex.I)) +
        (α : ℂ) * ((L_opt : ℂ) + (y : ℂ) * Complex.I))‖ ≤
      4 * β * Real.exp 1 * Real.exp c0 * s ^ (-α) * Real.exp (-c0 * r) := by
  intro ε c0 T r L_opt
  have hβ_pos : 0 < β := lt_trans (half_pos Real.pi_pos) hβ1
  have h1α : 0 < 1 - α := by linarith
  have hc1 : 0 < Real.cos (α * β) := Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], hαβ⟩
  have hc2 : 0 < -Real.cos β := neg_pos.mpr (Real.cos_neg_of_pi_div_two_lt_of_lt hβ1 (by linarith))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hc0 : 0 < c0 := lt_min (by norm_num) hc2
  have hT_pos : 0 < T := div_pos ht (Real.rpow_pos_of_pos hs α)
  have hr1 : 1 ≤ r := le_max_left _ _
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  let R : ℝ := s⁻¹ * r
  have hR_pos : 0 < R := mul_pos (inv_pos.mpr hs) hr_pos
  have hsR : s * R = r := by dsimp [R]; rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  have htRα : t * R ^ α = T * r ^ α := by
    dsimp [R, T]
    rw [Real.mul_rpow (inv_pos.mpr hs).le hr_pos.le, Real.inv_rpow hs.le, div_eq_mul_inv]
    ring
  have hRα_eq : R ^ α = s ^ (-α) * r ^ α := by
    dsimp [R]; rw [Real.mul_rpow (inv_pos.mpr hs).le hr_pos.le, Real.inv_rpow hs.le, Real.rpow_neg hs.le]
  rw [norm_mul, Complex.norm_I, one_mul]
  have hre_y : ∀ y ∈ Set.uIoc (-β) β,
      ((s : ℂ) * Complex.exp ((L_opt : ℂ) + (y : ℂ) * Complex.I) -
        (t : ℂ) * Complex.exp ((α : ℂ) * ((L_opt : ℂ) + (y : ℂ) * Complex.I)) +
        (α : ℂ) * ((L_opt : ℂ) + (y : ℂ) * Complex.I)).re ≤
        r - T * r ^ α * Real.cos (α * β) + α * L_opt := fun y hy => by
    rw [Set.uIoc_of_le (by linarith)] at hy
    have hcos_y : Real.cos y ≤ 1 := Real.cos_le_one y
    have hcos_αy : Real.cos (α * β) ≤ Real.cos (α * y) := by
      have habs : |α * y| ≤ α * β := by
        rw [abs_mul, abs_of_pos hα0]
        exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨le_of_lt hy.1, hy.2⟩) hα0.le
      rw [← Real.cos_abs (α * y)]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg _, by linarith⟩ ⟨by positivity, by linarith⟩ habs
    have h1 : (Complex.exp ((L_opt : ℂ) + (y : ℂ) * Complex.I)).re = Real.cos y * R := by
      rw [Complex.exp_add, Complex.mul_re, Complex.exp_ofReal_re, Complex.exp_ofReal_im, Complex.exp_mul_I,
        Real.exp_log hR_pos]
      simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
        Complex.I_re, Complex.sin_ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul]
      ring
    have h2 : (Complex.exp ((α : ℂ) * ((L_opt : ℂ) + (y : ℂ) * Complex.I))).re = Real.cos (α * y) * R ^ α := by
      have hmul : (α : ℂ) * ((L_opt : ℂ) + (y : ℂ) * Complex.I) =
          ((α * L_opt : ℝ) : ℂ) + ((α * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hmul, Complex.exp_add, Complex.mul_re, Complex.exp_ofReal_re, Complex.exp_ofReal_im, Complex.exp_mul_I]
      simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
        Complex.I_re, Complex.sin_ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul]
      have hRα : Real.exp (α * L_opt) = R ^ α := by
        dsimp [L_opt]; rw [mul_comm, Real.rpow_def_of_pos hR_pos]
      rw [hRα]; ring
    rw [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      h1, h2]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
    have hterm1 : s * (Real.cos y * R) ≤ r := by nlinarith [hsR, hR_pos]
    have hterm2 : T * r ^ α * Real.cos (α * β) ≤ t * (Real.cos (α * y) * R ^ α) := by
      have := mul_le_mul_of_nonneg_left hcos_αy (mul_pos ht (Real.rpow_pos_of_pos hR_pos α)).le
      nlinarith [htRα]
    linarith
  have hinner : r ^ α * Real.exp (r - T * r ^ α * Real.cos (α * β)) ≤
      2 * Real.exp 1 * Real.exp c0 * Real.exp (-c0 * r) := by
    by_cases hcase : (ε * T) ^ (1 / (1 - α)) ≤ 1
    · have hr_eq1 : r = 1 := max_eq_left hcase
      rw [hr_eq1, Real.one_rpow, one_mul, mul_one]
      have h1 : Real.exp (1 - T * Real.cos (α * β)) ≤ Real.exp 1 :=
        Real.exp_le_exp.mpr (by nlinarith [hT_pos, hc1])
      have h2 : Real.exp c0 * Real.exp (-c0 * 1) = 1 := by
        rw [mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [mul_assoc (2 * Real.exp 1), h2, mul_one]
      linarith [Real.exp_pos 1]
    · have hgt : 1 < (ε * T) ^ (1 / (1 - α)) := lt_of_not_ge hcase
      have hr_eq : r = (ε * T) ^ (1 / (1 - α)) := max_eq_right hgt.le
      have hr_pow : r ^ (1 - α) = ε * T := by
        rw [hr_eq, ← Real.rpow_mul (by positivity), one_div_mul_cancel h1α.ne', Real.rpow_one]
      have hTrα : T * r ^ α * Real.cos (α * β) = 2 * r := by
        have h1 : ε * T * r ^ α = r := by
          rw [← hr_pow, ← Real.rpow_add hr_pos, sub_add_cancel, Real.rpow_one]
        dsimp [ε] at h1; linarith
      rw [hTrα, show r - 2 * r = -r by ring]
      have hrα_le : r ^ α ≤ r := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hr1 hα1.le
      have hrexp : r * Real.exp (-r) ≤ 2 * Real.exp (-(r / 2)) := by
        have hadd := Real.add_one_le_exp (r / 2)
        have h1 : r ≤ 2 * Real.exp (r / 2) := by linarith
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-r)).le
        have h3 : 2 * Real.exp (r / 2) * Real.exp (-r) = 2 * Real.exp (-(r / 2)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        linarith
      have hc0_le : Real.exp (-(r / 2)) ≤ Real.exp (-c0 * r) :=
        Real.exp_le_exp.mpr (by nlinarith [min_le_left (1 / 2 : ℝ) (-Real.cos β)])
      have he1 : 1 ≤ Real.exp 1 * Real.exp c0 := by
        nlinarith [Real.one_le_exp zero_le_one, Real.one_le_exp hc0.le]
      have hcomb : r ^ α * Real.exp (-r) ≤ 2 * Real.exp (-c0 * r) :=
        le_trans (mul_le_mul_of_nonneg_right hrα_le (Real.exp_pos (-r)).le)
          (le_trans hrexp (mul_le_mul_of_nonneg_left hc0_le zero_le_two))
      nlinarith [Real.exp_pos (-c0 * r)]
  have hpt_bd : ∀ y ∈ Set.uIoc (-β) β,
      ‖Complex.exp ((s : ℂ) * Complex.exp ((L_opt : ℂ) + (y : ℂ) * Complex.I) -
        (t : ℂ) * Complex.exp ((α : ℂ) * ((L_opt : ℂ) + (y : ℂ) * Complex.I)) +
        (α : ℂ) * ((L_opt : ℂ) + (y : ℂ) * Complex.I))‖ ≤
        2 * Real.exp 1 * Real.exp c0 * s ^ (-α) * Real.exp (-c0 * r) := fun y hy => by
    rw [Complex.norm_exp]
    have hre := hre_y y hy
    have hRα_exp : Real.exp (α * L_opt) = s ^ (-α) * r ^ α := by
      rw [show Real.exp (α * L_opt) = R ^ α by dsimp [L_opt]; rw [mul_comm, Real.rpow_def_of_pos hR_pos], hRα_eq]
    have hstep : Real.exp ((s : ℂ) * Complex.exp ((L_opt : ℂ) + (y : ℂ) * Complex.I) -
        (t : ℂ) * Complex.exp ((α : ℂ) * ((L_opt : ℂ) + (y : ℂ) * Complex.I)) +
        (α : ℂ) * ((L_opt : ℂ) + (y : ℂ) * Complex.I)).re ≤
        s ^ (-α) * (r ^ α * Real.exp (r - T * r ^ α * Real.cos (α * β))) := by
      calc _ ≤ Real.exp (r - T * r ^ α * Real.cos (α * β) + α * L_opt) := Real.exp_le_exp.mpr hre
        _ = Real.exp (r - T * r ^ α * Real.cos (α * β)) * Real.exp (α * L_opt) := Real.exp_add _ _
        _ = s ^ (-α) * (r ^ α * Real.exp (r - T * r ^ α * Real.cos (α * β))) := by rw [hRα_exp]; ring
    have hmul := mul_le_mul_of_nonneg_left hinner (Real.rpow_nonneg hs.le (-α))
    linarith
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt_bd
  rw [show |β - -β| = 2 * β by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by linarith)]] at hint
  linarith

/-- Uniform exponential decay of the acceleration kernel (paper Section 3.3). -/
theorem accelKernel_norm_le {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ1 : Real.pi / 2 < β) (hβ2 : β < Real.pi) (hαβ : α * β < Real.pi / 2) :
    ∃ (C_K c_K : ℝ), 0 < C_K ∧ 0 < c_K ∧ ∀ (L s t : ℝ), 0 < s → 0 < t →
      ‖accelKernel α L β s t‖ ≤ C_K * s ^ (-α) * Real.exp (-c_K * (t / s ^ α) ^ (1 / (1 - α))) := by
  have hβ_pos : 0 < β := lt_trans (half_pos Real.pi_pos) hβ1
  have h1α : 0 < 1 - α := by linarith
  have hc1 : 0 < Real.cos (α * β) := Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], hαβ⟩
  have hc2 : 0 < -Real.cos β := neg_pos.mpr (Real.cos_neg_of_pi_div_two_lt_of_lt hβ1 (by linarith))
  let ε : ℝ := Real.cos (α * β) / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  let c0 : ℝ := min (1 / 2) (-Real.cos β)
  have hc0 : 0 < c0 := lt_min (by norm_num) hc2
  let c_K : ℝ := c0 * ε ^ (1 / (1 - α))
  have hc_K : 0 < c_K := mul_pos hc0 (Real.rpow_pos_of_pos hε _)
  let C_base : ℝ := (4 * β * Real.exp 1 + 2 / (-Real.cos β)) / (2 * Real.pi)
  have hC_base : 0 < C_base := by dsimp [C_base]; positivity
  let C_K : ℝ := C_base * Real.exp c0
  refine ⟨C_K, c_K, mul_pos hC_base (Real.exp_pos c0), hc_K, fun L s t hs ht => ?_⟩
  let T : ℝ := t / s ^ α
  have hT_pos : 0 < T := div_pos ht (Real.rpow_pos_of_pos hs α)
  let r : ℝ := max 1 ((ε * T) ^ (1 / (1 - α)))
  have hr1 : 1 ≤ r := le_max_left _ _
  let L_opt : ℝ := Real.log (s⁻¹ * r)
  rw [accelKernel_eq_of_L (L₂ := L_opt) hα0 hβ1 hβ2 hαβ hs ht]
  have htri : ‖accelKernel α L_opt β s t‖ ≤
      (2 * Real.pi)⁻¹ *
        (‖Complex.I * ∫ y in (-β)..β,
            Complex.exp ((s : ℂ) * Complex.exp ((L_opt : ℂ) + (y : ℂ) * Complex.I) -
              (t : ℂ) * Complex.exp ((α : ℂ) * ((L_opt : ℂ) + (y : ℂ) * Complex.I)) +
              (α : ℂ) * ((L_opt : ℂ) + (y : ℂ) * Complex.I))‖ +
         ‖∫ x in Set.Ioi L_opt,
            Complex.exp ((s : ℂ) * Complex.exp ((x : ℂ) + (β : ℂ) * Complex.I) -
              (t : ℂ) * Complex.exp ((α : ℂ) * ((x : ℂ) + (β : ℂ) * Complex.I)) +
              (α : ℂ) * ((x : ℂ) + (β : ℂ) * Complex.I))‖ +
         ‖∫ x in Set.Ioi L_opt,
            Complex.exp ((s : ℂ) * Complex.exp ((x : ℂ) + ((-β : ℝ) : ℂ) * Complex.I) -
              (t : ℂ) * Complex.exp ((α : ℂ) * ((x : ℂ) + ((-β : ℝ) : ℂ) * Complex.I)) +
              (α : ℂ) * ((x : ℂ) + ((-β : ℝ) : ℂ) * Complex.I))‖) := by
    simp only [accelKernel, hankelIntegral]
    rw [norm_mul, norm_inv]
    have hnorm_2pi : ‖(2 : ℂ) * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_I, mul_one]
    rw [hnorm_2pi]
    exact mul_le_mul_of_nonneg_left (le_trans (norm_sub_le _ _) (add_le_add (norm_add_le _ _) le_rfl))
      (inv_nonneg.mpr (by positivity))
  have harc_bd : ‖Complex.I * ∫ y in (-β)..β,
      Complex.exp ((s : ℂ) * Complex.exp ((L_opt : ℂ) + (y : ℂ) * Complex.I) -
        (t : ℂ) * Complex.exp ((α : ℂ) * ((L_opt : ℂ) + (y : ℂ) * Complex.I)) +
        (α : ℂ) * ((L_opt : ℂ) + (y : ℂ) * Complex.I))‖ ≤
      4 * β * Real.exp 1 * Real.exp c0 * s ^ (-α) * Real.exp (-c0 * r) :=
    accelKernel_norm_arc_bound hα0 hα1 hβ1 hβ2 hαβ hs ht
  have hr1_bd : ‖∫ x in Set.Ioi L_opt,
      Complex.exp ((s : ℂ) * Complex.exp ((x : ℂ) + (β : ℂ) * Complex.I) -
        (t : ℂ) * Complex.exp ((α : ℂ) * ((x : ℂ) + (β : ℂ) * Complex.I)) +
        (α : ℂ) * ((x : ℂ) + (β : ℂ) * Complex.I))‖ ≤
      (1 / (-Real.cos β)) * s ^ (-α) * Real.exp (-c0 * r) :=
    accelKernel_norm_ray_bound hα0 hα1 hβ1 hβ2 hαβ hs ht hr1 β (Or.inl rfl)
  have hr2_bd : ‖∫ x in Set.Ioi L_opt,
      Complex.exp ((s : ℂ) * Complex.exp ((x : ℂ) + ((-β : ℝ) : ℂ) * Complex.I) -
        (t : ℂ) * Complex.exp ((α : ℂ) * ((x : ℂ) + ((-β : ℝ) : ℂ) * Complex.I)) +
        (α : ℂ) * ((x : ℂ) + ((-β : ℝ) : ℂ) * Complex.I))‖ ≤
      (1 / (-Real.cos β)) * s ^ (-α) * Real.exp (-c0 * r) :=
    accelKernel_norm_ray_bound hα0 hα1 hβ1 hβ2 hαβ hs ht hr1 (-β) (Or.inr rfl)
  have hsum_le : ‖Complex.I * ∫ y in (-β)..β,
      Complex.exp ((s : ℂ) * Complex.exp ((L_opt : ℂ) + (y : ℂ) * Complex.I) -
        (t : ℂ) * Complex.exp ((α : ℂ) * ((L_opt : ℂ) + (y : ℂ) * Complex.I)) +
        (α : ℂ) * ((L_opt : ℂ) + (y : ℂ) * Complex.I))‖ +
      ‖∫ x in Set.Ioi L_opt,
        Complex.exp ((s : ℂ) * Complex.exp ((x : ℂ) + (β : ℂ) * Complex.I) -
          (t : ℂ) * Complex.exp ((α : ℂ) * ((x : ℂ) + (β : ℂ) * Complex.I)) +
          (α : ℂ) * ((x : ℂ) + (β : ℂ) * Complex.I))‖ +
      ‖∫ x in Set.Ioi L_opt,
        Complex.exp ((s : ℂ) * Complex.exp ((x : ℂ) + ((-β : ℝ) : ℂ) * Complex.I) -
          (t : ℂ) * Complex.exp ((α : ℂ) * ((x : ℂ) + ((-β : ℝ) : ℂ) * Complex.I)) +
          (α : ℂ) * ((x : ℂ) + ((-β : ℝ) : ℂ) * Complex.I))‖ ≤
      (4 * β * Real.exp 1 + 2 / (-Real.cos β)) * Real.exp c0 * s ^ (-α) * Real.exp (-c0 * r) := by
    have hec0 : 1 ≤ Real.exp c0 := Real.one_le_exp hc0.le
    have hnn : 0 ≤ (1 / (-Real.cos β)) * s ^ (-α) * Real.exp (-c0 * r) := by positivity
    have h1le : (1 / (-Real.cos β)) * s ^ (-α) * Real.exp (-c0 * r) ≤
        Real.exp c0 * ((1 / (-Real.cos β)) * s ^ (-α) * Real.exp (-c0 * r)) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hec0 hnn
    have h2eq : (4 * β * Real.exp 1 + 2 / (-Real.cos β)) * Real.exp c0 * s ^ (-α) * Real.exp (-c0 * r) =
        4 * β * Real.exp 1 * Real.exp c0 * s ^ (-α) * Real.exp (-c0 * r) +
        2 * (Real.exp c0 * ((1 / (-Real.cos β)) * s ^ (-α) * Real.exp (-c0 * r))) := by ring
    linarith [harc_bd, hr1_bd, hr2_bd, h1le, h2eq]
  have hfin := le_trans htri (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (by positivity)))
  have hc0r_ge : c_K * T ^ (1 / (1 - α)) ≤ c0 * r := by
    have hpow : (ε * T) ^ (1 / (1 - α)) = ε ^ (1 / (1 - α)) * T ^ (1 / (1 - α)) :=
      Real.mul_rpow hε.le hT_pos.le
    have hle_r : (ε * T) ^ (1 / (1 - α)) ≤ r := le_max_right _ _
    dsimp [c_K]
    rw [mul_assoc, ← hpow]
    exact mul_le_mul_of_nonneg_left hle_r hc0.le
  have hexp_fin : Real.exp (-c0 * r) ≤ Real.exp (-c_K * T ^ (1 / (1 - α))) :=
    Real.exp_le_exp.mpr (by linarith)
  have hrew : (2 * Real.pi)⁻¹ * ((4 * β * Real.exp 1 + 2 / (-Real.cos β)) * Real.exp c0 *
      s ^ (-α) * Real.exp (-c0 * r)) = C_K * s ^ (-α) * Real.exp (-c0 * r) := by
    dsimp [C_K, C_base]; ring
  rw [hrew] at hfin
  exact le_trans hfin (mul_le_mul_of_nonneg_left hexp_fin (by positivity))

private lemma accelKernel_continuousOn_t {α L β s : ℝ} (hα0 : 0 < α)
    (hβ1 : Real.pi / 2 < β) (hβ2 : β < Real.pi) (hαβ : α * β < Real.pi / 2) (hs0 : 0 < s) :
    ContinuousOn (fun t : ℝ => accelKernel α L β s t) (Set.Ioi 0) := by
  have hcos_αβ : 0 < Real.cos (α * β) := Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], hαβ⟩
  intro t₀ ht₀
  have hball_cont : ∀ r_sign : ℝ, (r_sign = β ∨ r_sign = -β) →
      ContinuousAt (fun t : ℝ => ∫ x in Set.Ioi L,
        Complex.exp ((s : ℂ) * Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I) -
          (t : ℂ) * Complex.exp ((α : ℂ) * ((x : ℂ) + (r_sign : ℂ) * Complex.I)) +
          (α : ℂ) * ((x : ℂ) + (r_sign : ℂ) * Complex.I))) t₀ := fun r_sign hrs => by
    have hc2 : 0 < (-Real.cos β) * s :=
      mul_pos (neg_pos.mpr (Real.cos_neg_of_pi_div_two_lt_of_lt hβ1 (by linarith))) hs0
    have hdom := integrableOn_exp_linear_sub_exp (L := L) zero_lt_one hc2 α
    refine continuousAt_of_dominated (F := fun (t : ℝ) (x : ℝ) =>
      Complex.exp ((s : ℂ) * Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I) -
        (t : ℂ) * Complex.exp ((α : ℂ) * ((x : ℂ) + (r_sign : ℂ) * Complex.I)) +
        (α : ℂ) * ((x : ℂ) + (r_sign : ℂ) * Complex.I)))
      (bound := fun x : ℝ => Real.exp (α * x - ((-Real.cos β) * s) * Real.exp (1 * x)))
      (Filter.Eventually.of_forall fun t => Continuous.aestronglyMeasurable (by fun_prop)) ?_ hdom
      (Filter.Eventually.of_forall fun x => Continuous.continuousAt (by fun_prop))
    filter_upwards [Ioi_mem_nhds (Set.mem_Ioi.mp ht₀)] with t ht
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    rw [Complex.norm_exp, accelKernel_re_exp_ray x r_sign hrs, one_mul]
    exact Real.exp_le_exp.mpr (by linarith [mul_nonneg (mul_nonneg (Set.mem_Ioi.mp ht).le hcos_αβ.le) (Real.exp_pos (α * x)).le])
  have hv_cont : ContinuousAt (fun t : ℝ => ∫ y in (-β)..β,
      Complex.exp ((s : ℂ) * Complex.exp ((L : ℂ) + (y : ℂ) * Complex.I) -
        (t : ℂ) * Complex.exp ((α : ℂ) * ((L : ℂ) + (y : ℂ) * Complex.I)) +
        (α : ℂ) * ((L : ℂ) + (y : ℂ) * Complex.I))) t₀ := by
    simp_rw [intervalIntegral.integral_of_le (by linarith : -β ≤ β)]
    refine continuousAt_of_dominated
      (bound := fun _ => Real.exp (s * Real.exp L + (t₀ + 1) * Real.exp (α * L) + α * L))
      (Filter.Eventually.of_forall fun t => Continuous.aestronglyMeasurable (by fun_prop)) ?_
      (integrableOn_const (by simp))
      (Filter.Eventually.of_forall fun y => Continuous.continuousAt (by fun_prop))
    have ht₀_pos : 0 < t₀ := Set.mem_Ioi.mp ht₀
    filter_upwards [Ioo_mem_nhds ht₀_pos (lt_add_one t₀)] with t ht
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y _
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have h1 : ((s : ℂ) * Complex.exp ((L : ℂ) + (y : ℂ) * Complex.I)).re ≤ s * Real.exp L :=
      le_trans (Complex.re_le_norm _) (by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le, Complex.norm_exp]; simp)
    have h2 : (-((t : ℂ) * Complex.exp ((α : ℂ) * ((L : ℂ) + (y : ℂ) * Complex.I)))).re ≤
        (t₀ + 1) * Real.exp (α * L) := by
      calc _ ≤ ‖-((t : ℂ) * Complex.exp ((α : ℂ) * ((L : ℂ) + (y : ℂ) * Complex.I)))‖ := Complex.re_le_norm _
        _ = t * Real.exp (α * L) := by
          rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le, Complex.norm_exp]
          simp [mul_comm]
        _ ≤ (t₀ + 1) * Real.exp (α * L) := mul_le_mul_of_nonneg_right ht.2.le (Real.exp_pos (α * L)).le
    have h3 : ((α : ℂ) * ((L : ℂ) + (y : ℂ) * Complex.I)).re = α * L := by
      rw [Complex.re_ofReal_mul]; simp
    rw [Complex.add_re, sub_eq_add_neg, Complex.add_re, h3]
    linarith
  exact ((((hv_cont.const_mul Complex.I).add (hball_cont β (Or.inl rfl))).sub
    (hball_cont (-β) (Or.inr rfl))).const_mul _).continuousWithinAt

/-- Acceleration identity (paper Section 3.3):
`∫_0^∞ K_α(s, t) B_k g(t) dt = B_K g(s)` for `α = k / K ∈ (0, 1)`. -/
theorem integral_accelKernel_mul_hankelBorel {k K : ℕ} (hk : 0 < k) (hkK : k < K)
    {r₀ δ L_k β_k L_K β_K C_g s : ℝ} {g : ℂ → ℂ}
    (hLk : Real.exp (-L_k / (k : ℝ)) < r₀) (_hLK : Real.exp (-L_K / (K : ℝ)) < r₀)
    (hβk1 : Real.pi / 2 < β_k) (hβk2 : β_k < Real.pi) (hβk_kδ : β_k < (k : ℝ) * δ)
    (hβK1 : Real.pi / 2 < β_K) (hβK2 : β_K < Real.pi) (_hβK_Kδ : β_K < (K : ℝ) * δ)
    (hαβ : ((k : ℝ) / (K : ℝ)) * β_K < Real.pi / 2)
    (hLK_dom : Real.exp L_k + 1 ≤ Real.exp (((k : ℝ) / (K : ℝ)) * L_K) * Real.cos (((k : ℝ) / (K : ℝ)) * β_K))
    (hC_g : 0 ≤ C_g) (hg_diff : DifferentiableOn ℂ g (openSector 0 r₀ δ))
    (hg_bd : ∀ z ∈ openSector 0 r₀ δ, ‖g z‖ ≤ C_g) (hs : 0 < s) :
    ∫ t : ℝ in Set.Ioi (0 : ℝ),
        accelKernel ((k : ℝ) / (K : ℝ)) L_K β_K s t * hankelBorel k L_k β_k g (t : ℂ) =
      hankelBorel K L_K β_K g (s : ℂ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (lt_trans hk hkK)
  let α : ℝ := (k : ℝ) / (K : ℝ)
  have hα0 : 0 < α := div_pos hk_pos hK_pos
  have hβK_pos : 0 < β_K := lt_trans (by positivity) hβK1
  have hc1 : 0 < Real.cos (α * β_K) := Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], hαβ⟩
  have hc2 : 0 < -Real.cos β_K := neg_pos.mpr (Real.cos_neg_of_pi_div_two_lt_of_lt hβK1 (by linarith))
  let η_k : ℝ := min ((β_k - Real.pi / 2) / 2) ((Real.pi - β_k) / 2)
  have hηk_pos : 0 < η_k := lt_min (by linarith) (by linarith)
  let M_B : ℝ := ((2 * β_k * Real.exp 1 + 2 / (-Real.cos (β_k - η_k))) / (2 * Real.pi)) * C_g
  have hM_B_nn : 0 ≤ M_B := by
    have hβk_pos : 0 < β_k := lt_trans (half_pos Real.pi_pos) hβk1
    have : 0 < -Real.cos (β_k - η_k) :=
      neg_pos.mpr (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [min_le_left ((β_k - Real.pi / 2) / 2) ((Real.pi - β_k) / 2)])
        (by linarith [min_le_right ((β_k - Real.pi / 2) / 2) ((Real.pi - β_k) / 2)]))
    dsimp only [M_B]; positivity
  have hB_bd : ∀ t : ℝ, 0 < t → ‖hankelBorel k L_k β_k g (t : ℂ)‖ ≤ M_B * Real.exp (Real.exp L_k * t) := fun t ht => by
    have ht_mem : (t : ℂ) ∈ openOuterSector 0 η_k :=
      ⟨by rw [Complex.norm_real, Real.norm_of_nonneg ht.le]; exact ht,
       by rw [Complex.arg_ofReal_of_nonneg ht.le, abs_zero]; exact hηk_pos⟩
    have h0 := hankelBorel_pow_norm_le hk hLk hβk1 hβk2 hβk_kδ hC_g hg_diff hg_bd
      hηk_pos (min_le_left _ _) (min_le_right _ _) 0 ht_mem
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_div, add_zero, Real.Gamma_one, Real.rpow_zero,
      mul_one, div_one, Complex.norm_real, Real.norm_of_nonneg ht.le] at h0
    exact h0
  have hB_cont : ContinuousOn (fun t : ℝ => hankelBorel k L_k β_k g (t : ℂ)) (Set.Ioi 0) := fun t ht => by
    have ht_mem : (t : ℂ) ∈ openOuterSector 0 η_k :=
      ⟨by rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht)]; exact ht,
       by rw [Complex.arg_ofReal_of_nonneg (le_of_lt ht), abs_zero]; exact hηk_pos⟩
    obtain ⟨_, hD, _⟩ := hankelBorel_hasDerivAt_and_bound hk hLk hβk1 hβk2 hβk_kδ hC_g hg_diff hg_bd
      hηk_pos (min_le_left _ _) (min_le_right _ _) 0 ht_mem
    exact ((by simpa using hD.continuousAt : ContinuousAt (hankelBorel k L_k β_k g) (t : ℂ)).comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  let F : ℂ → ℝ → ℂ := fun ζ t =>
    Complex.exp ((s : ℂ) * Complex.exp ζ - (t : ℂ) * Complex.exp ((α : ℂ) * ζ) + (α : ℂ) * ζ) *
      hankelBorel k L_k β_k g (t : ℂ)
  have hre_α_ge : ∀ ζ : ℂ, L_K ≤ ζ.re → |ζ.im| ≤ β_K → Real.exp L_k + 1 ≤ (Complex.exp ((α : ℂ) * ζ)).re :=
      fun ζ hre him => by
    have hmul : (α : ℂ) * ζ = ((α * ζ.re : ℝ) : ℂ) + ((α * ζ.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [hmul, Complex.exp_add, Complex.mul_re, Complex.exp_ofReal_re, Complex.exp_ofReal_im, Complex.exp_mul_I]
    simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
      Complex.I_re, Complex.sin_ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul]
    have hcos_ge : Real.cos (α * β_K) ≤ Real.cos (α * ζ.im) := by
      rw [← Real.cos_abs (α * ζ.im)]
      have habs : |α * ζ.im| ≤ α * β_K := by
        rw [abs_mul, abs_of_pos hα0]; exact mul_le_mul_of_nonneg_left him hα0.le
      exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, by linarith⟩ ⟨by positivity, by linarith⟩ habs
    have hexp_ge : Real.exp (α * L_K) ≤ Real.exp (α * ζ.re) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hre hα0.le)
    exact le_trans hLK_dom (mul_le_mul hexp_ge hcos_ge hc1.le (Real.exp_pos _).le)
  have hF_eval : ∀ ζ : ℂ, L_K ≤ ζ.re → |ζ.im| ≤ β_K →
      ∫ t : ℝ in Set.Ioi (0 : ℝ), F ζ t =
        g (Complex.exp (-ζ / (K : ℂ))) * Complex.exp (Complex.exp ζ * (s : ℂ)) := fun ζ hre him => by
    let u : ℂ := Complex.exp ((α : ℂ) * ζ)
    have hu_re : Real.exp L_k < u.re := by linarith [hre_α_ge ζ hre him]
    have hrew : ∀ t : ℝ, F ζ t = Complex.exp (Complex.exp ζ * (s : ℂ)) *
        (u * (Complex.exp (-u * (t : ℂ)) * hankelBorel k L_k β_k g (t : ℂ))) := fun t => by
      dsimp [F, u]
      have hexp : Complex.exp ((s : ℂ) * Complex.exp ζ - (t : ℂ) * Complex.exp ((α : ℂ) * ζ) + (α : ℂ) * ζ) =
          Complex.exp (Complex.exp ζ * (s : ℂ)) * (Complex.exp ((α : ℂ) * ζ) * Complex.exp (-Complex.exp ((α : ℂ) * ζ) * (t : ℂ))) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      rw [hexp]; ring
    simp_rw [hrew]
    rw [integral_const_mul, integral_const_mul,
      hankelBorel_laplace_inversion hk hLk hβk1 hβk2 hβk_kδ hC_g hg_diff hg_bd hu_re]
    have hlog_u : Complex.log u = (α : ℂ) * ζ := by
      have him_u : ((α : ℂ) * ζ).im = α * ζ.im := by simp
      have habs : |α * ζ.im| ≤ α * β_K := by
        rw [abs_mul, abs_of_pos hα0]; exact mul_le_mul_of_nonneg_left him hα0.le
      exact Complex.log_exp (by rw [him_u]; linarith [(abs_le.mp habs).1])
        (by rw [him_u]; linarith [(abs_le.mp habs).2])
    rw [hlog_u]
    have hdiv_eq : -((α : ℂ) * ζ) / (k : ℂ) = -ζ / (K : ℂ) := by
      dsimp [α]; push_cast
      have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      have hK_ne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_trans hk hkK).ne'
      rw [neg_div, neg_div]; congr 1
      rw [div_mul_eq_mul_div, div_div, mul_comm (K : ℂ), ← div_div, mul_div_cancel_left₀ _ hk_ne]
    rw [hdiv_eq, mul_comm]
  have hprod_restrict : ∀ {s₁ s₂ : Set ℝ}, MeasurableSet s₁ → MeasurableSet s₂ →
      (volume.restrict s₁).prod (volume.restrict s₂) = (volume.prod volume).restrict (s₁ ×ˢ s₂) :=
      fun {s₁ s₂} hs₁ hs₂ => by
    ext A hA
    rw [Measure.prod_apply hA, Measure.restrict_apply hA, Measure.prod_apply (hA.inter (hs₁.prod hs₂))]
    rw [← MeasureTheory.lintegral_indicator (f := fun x => (volume.restrict s₂) (Prod.mk x ⁻¹' A)) hs₁]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ s₁
    · have hpre : MeasurableSet (Prod.mk x ⁻¹' A) :=
        hA.preimage (by fun_prop : Continuous (fun y : ℝ => (x, y))).measurable
      rw [Set.indicator_of_mem hx, Measure.restrict_apply hpre]
      congr 1; ext y; simp [hx]
    · rw [Set.indicator_of_notMem hx]
      have hempty : Prod.mk x ⁻¹' (A ∩ s₁ ×ˢ s₂) = ∅ := by ext y; simp [hx]
      rw [hempty]; simp
  have hprod_vert : Integrable (Function.uncurry fun (y : ℝ) (t : ℝ) => F ((L_K : ℂ) + (y : ℂ) * Complex.I) t)
      ((volume.restrict (Set.Ioc (-β_K) β_K)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    have hcont : ContinuousOn (Function.uncurry fun (y : ℝ) (t : ℝ) => F ((L_K : ℂ) + (y : ℂ) * Complex.I) t)
        (Set.Ioc (-β_K) β_K ×ˢ Set.Ioi (0 : ℝ)) :=
      ContinuousOn.mul (by fun_prop) (hB_cont.comp continuousOn_snd fun p hp => hp.2)
    have hmeas : AEStronglyMeasurable (Function.uncurry fun (y : ℝ) (t : ℝ) => F ((L_K : ℂ) + (y : ℂ) * Complex.I) t)
        ((volume.restrict (Set.Ioc (-β_K) β_K)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
      rw [hprod_restrict measurableSet_Ioc measurableSet_Ioi]
      exact hcont.aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioi)
    rw [integrable_prod_iff hmeas]
    let C_v : ℝ := Real.exp (s * Real.exp L_K + α * L_K) * M_B
    have hint_y : ∀ y ∈ Set.Ioc (-β_K) β_K, IntegrableOn (fun t : ℝ => F ((L_K : ℂ) + (y : ℂ) * Complex.I) t) (Set.Ioi 0) :=
        fun y hy => by
      refine ((integrableOn_exp_neg_Ioi 0).const_mul C_v).mono'
        ((ContinuousOn.mul (by fun_prop) hB_cont).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := Set.mem_Ioi.mp ht
      dsimp [F]; rw [norm_mul, Complex.norm_exp]
      have hre_α := hre_α_ge ((L_K : ℂ) + (y : ℂ) * Complex.I) (by simp) (by simp; exact abs_le.mpr ⟨le_of_lt hy.1, hy.2⟩)
      have hre_s : ((s : ℂ) * Complex.exp ((L_K : ℂ) + (y : ℂ) * Complex.I)).re ≤ s * Real.exp L_K := by
        calc _ ≤ ‖(s : ℂ) * Complex.exp ((L_K : ℂ) + (y : ℂ) * Complex.I)‖ := Complex.re_le_norm _
          _ = s * Real.exp L_K := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le, Complex.norm_exp]; simp
      have hre_tot : ((s : ℂ) * Complex.exp ((L_K : ℂ) + (y : ℂ) * Complex.I) -
          (t : ℂ) * Complex.exp ((α : ℂ) * ((L_K : ℂ) + (y : ℂ) * Complex.I)) +
          (α : ℂ) * ((L_K : ℂ) + (y : ℂ) * Complex.I)).re ≤
          s * Real.exp L_K + α * L_K - (Real.exp L_k + 1) * t := by
        have hre_αz : ((α : ℂ) * ((L_K : ℂ) + (y : ℂ) * Complex.I)).re = α * L_K := by
          rw [Complex.re_ofReal_mul]; simp
        rw [Complex.add_re, Complex.sub_re, hre_αz, Complex.re_ofReal_mul (r := t)]
        nlinarith [ht_pos, hre_α, hre_s]
      have h1 := mul_le_mul (Real.exp_le_exp.mpr hre_tot) (hB_bd t ht_pos) (norm_nonneg _) (Real.exp_pos _).le
      have h2 : Real.exp (s * Real.exp L_K + α * L_K - (Real.exp L_k + 1) * t) * (M_B * Real.exp (Real.exp L_k * t)) =
          C_v * Real.exp (-t) := by
        calc Real.exp (s * Real.exp L_K + α * L_K - (Real.exp L_k + 1) * t) * (M_B * Real.exp (Real.exp L_k * t))
            = M_B * (Real.exp (s * Real.exp L_K + α * L_K - (Real.exp L_k + 1) * t) * Real.exp (Real.exp L_k * t)) := by ring
          _ = M_B * Real.exp ((s * Real.exp L_K + α * L_K) + (-t)) := by rw [← Real.exp_add]; congr 2; ring
          _ = C_v * Real.exp (-t) := by rw [Real.exp_add]; dsimp only [C_v]; ring
      linarith [h1, h2]
    refine ⟨ae_restrict_of_forall_mem measurableSet_Ioc hint_y, ?_⟩
    refine (integrableOn_const (C := C_v) (by simp)).mono' hmeas.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hle := setIntegral_mono_on (hint_y y hy).norm ((integrableOn_exp_neg_Ioi 0).const_mul C_v)
      measurableSet_Ioi fun t ht => by
        have ht_pos : 0 < t := Set.mem_Ioi.mp ht
        dsimp [F]; rw [norm_mul, Complex.norm_exp]
        have hre_α := hre_α_ge ((L_K : ℂ) + (y : ℂ) * Complex.I) (by simp) (by simp; exact abs_le.mpr ⟨le_of_lt hy.1, hy.2⟩)
        have hre_s : ((s : ℂ) * Complex.exp ((L_K : ℂ) + (y : ℂ) * Complex.I)).re ≤ s * Real.exp L_K :=
          le_trans (Complex.re_le_norm _) (by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le, Complex.norm_exp]; simp)
        have hre_tot : ((s : ℂ) * Complex.exp ((L_K : ℂ) + (y : ℂ) * Complex.I) -
            (t : ℂ) * Complex.exp ((α : ℂ) * ((L_K : ℂ) + (y : ℂ) * Complex.I)) +
            (α : ℂ) * ((L_K : ℂ) + (y : ℂ) * Complex.I)).re ≤
            s * Real.exp L_K + α * L_K - (Real.exp L_k + 1) * t := by
          have hre_αz : ((α : ℂ) * ((L_K : ℂ) + (y : ℂ) * Complex.I)).re = α * L_K := by
            rw [Complex.re_ofReal_mul]; simp
          rw [Complex.add_re, Complex.sub_re, hre_αz, Complex.re_ofReal_mul (r := t)]
          nlinarith [ht_pos, hre_α, hre_s]
        have h1 := mul_le_mul (Real.exp_le_exp.mpr hre_tot) (hB_bd t ht_pos) (norm_nonneg _) (Real.exp_pos _).le
        have h2 : Real.exp (s * Real.exp L_K + α * L_K - (Real.exp L_k + 1) * t) * (M_B * Real.exp (Real.exp L_k * t)) =
            C_v * Real.exp (-t) := by
          calc Real.exp (s * Real.exp L_K + α * L_K - (Real.exp L_k + 1) * t) * (M_B * Real.exp (Real.exp L_k * t))
              = M_B * (Real.exp (s * Real.exp L_K + α * L_K - (Real.exp L_k + 1) * t) * Real.exp (Real.exp L_k * t)) := by ring
            _ = M_B * Real.exp ((s * Real.exp L_K + α * L_K) + (-t)) := by rw [← Real.exp_add]; congr 2; ring
            _ = C_v * Real.exp (-t) := by rw [Real.exp_add]; dsimp only [C_v]; ring
        linarith [h1, h2]
    rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one] at hle; exact hle
  have hprod_ray : ∀ r_sign : ℝ, (r_sign = β_K ∨ r_sign = -β_K) →
      Integrable (Function.uncurry fun (x : ℝ) (t : ℝ) => F ((x : ℂ) + (r_sign : ℂ) * Complex.I) t)
        ((volume.restrict (Set.Ioi L_K)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := fun r_sign hrs => by
    have hcont : ContinuousOn (Function.uncurry fun (x : ℝ) (t : ℝ) => F ((x : ℂ) + (r_sign : ℂ) * Complex.I) t)
        (Set.Ioi L_K ×ˢ Set.Ioi (0 : ℝ)) :=
      ContinuousOn.mul (by fun_prop) (hB_cont.comp continuousOn_snd fun p hp => hp.2)
    have hmeas : AEStronglyMeasurable (Function.uncurry fun (x : ℝ) (t : ℝ) => F ((x : ℂ) + (r_sign : ℂ) * Complex.I) t)
        ((volume.restrict (Set.Ioi L_K)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
      rw [hprod_restrict measurableSet_Ioi measurableSet_Ioi]
      exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
    rw [integrable_prod_iff hmeas]
    have hpt_r : ∀ x : ℝ, L_K < x → ∀ t : ℝ, 0 < t →
        ‖F ((x : ℂ) + (r_sign : ℂ) * Complex.I) t‖ ≤
          (M_B * Real.exp (α * x - ((-Real.cos β_K) * s) * Real.exp (1 * x))) * Real.exp (-t) := fun x hx t ht => by
      dsimp [F]; rw [norm_mul, Complex.norm_exp, accelKernel_re_exp_ray x r_sign hrs, one_mul]
      have hre_α : Real.exp L_k + 1 ≤ Real.cos (α * β_K) * Real.exp (α * x) := by
        have := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hx) hα0.le)
        nlinarith [mul_le_mul_of_nonneg_right this hc1.le]
      have hre_le : s * Real.cos β_K * Real.exp x - t * Real.cos (α * β_K) * Real.exp (α * x) + α * x ≤
          (α * x - ((-Real.cos β_K) * s) * Real.exp x) - (Real.exp L_k + 1) * t := by nlinarith [ht, hre_α]
      have h1 := mul_le_mul (Real.exp_le_exp.mpr hre_le) (hB_bd t ht) (norm_nonneg _) (Real.exp_pos _).le
      have h2 : Real.exp ((α * x - ((-Real.cos β_K) * s) * Real.exp x) - (Real.exp L_k + 1) * t) *
            (M_B * Real.exp (Real.exp L_k * t)) =
          (M_B * Real.exp (α * x - ((-Real.cos β_K) * s) * Real.exp x)) * Real.exp (-t) := by
        calc _ = M_B * (Real.exp ((α * x - ((-Real.cos β_K) * s) * Real.exp x) - (Real.exp L_k + 1) * t) *
              Real.exp (Real.exp L_k * t)) := by ring
          _ = M_B * Real.exp ((α * x - ((-Real.cos β_K) * s) * Real.exp x) + (-t)) := by
              rw [← Real.exp_add]; congr 2; ring
          _ = (M_B * Real.exp (α * x - ((-Real.cos β_K) * s) * Real.exp x)) * Real.exp (-t) := by
              rw [Real.exp_add]; ring
      linarith [h1, h2]
    have hint_x : ∀ x ∈ Set.Ioi L_K, IntegrableOn (fun t : ℝ => F ((x : ℂ) + (r_sign : ℂ) * Complex.I) t) (Set.Ioi 0) :=
        fun x hx => by
      refine ((integrableOn_exp_neg_Ioi 0).const_mul (M_B * Real.exp (α * x - ((-Real.cos β_K) * s) * Real.exp (1 * x)))).mono'
        ((ContinuousOn.mul (by fun_prop) hB_cont).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hpt_r x (Set.mem_Ioi.mp hx) t (Set.mem_Ioi.mp ht)
    refine ⟨ae_restrict_of_forall_mem measurableSet_Ioi hint_x, ?_⟩
    have hdom_x : IntegrableOn (fun x : ℝ => M_B * Real.exp (α * x - ((-Real.cos β_K) * s) * Real.exp (1 * x))) (Set.Ioi L_K) :=
      (integrableOn_exp_linear_sub_exp (L := L_K) zero_lt_one (mul_pos hc2 hs) α).const_mul M_B
    refine hdom_x.mono' hmeas.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hle := setIntegral_mono_on (hint_x x hx).norm ((integrableOn_exp_neg_Ioi 0).const_mul _)
      measurableSet_Ioi fun t ht => hpt_r x (Set.mem_Ioi.mp hx) t (Set.mem_Ioi.mp ht)
    rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one] at hle; exact hle
  have hrew_t : ∀ t : ℝ, accelKernel α L_K β_K s t * hankelBorel k L_k β_k g (t : ℂ) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (Complex.I * (∫ y in (-β_K)..β_K, F ((L_K : ℂ) + (y : ℂ) * Complex.I) t) +
          (∫ x in Set.Ioi L_K, F ((x : ℂ) + (β_K : ℂ) * Complex.I) t) -
          (∫ x in Set.Ioi L_K, F ((x : ℂ) + ((-β_K : ℝ) : ℂ) * Complex.I) t)) := fun t => by
    simp only [accelKernel, hankelIntegral, F, intervalIntegral.integral_mul_const, integral_mul_const]
    ring
  change ∫ t : ℝ in Set.Ioi (0 : ℝ), accelKernel α L_K β_K s t * hankelBorel k L_k β_k g (t : ℂ) = _
  simp_rw [hrew_t]
  have hint_t_v : IntegrableOn (fun t : ℝ =>
      Complex.I * ∫ y in (-β_K)..β_K, F ((L_K : ℂ) + (y : ℂ) * Complex.I) t) (Set.Ioi 0) := by
    simp_rw [intervalIntegral.integral_of_le (by linarith : -β_K ≤ β_K)]
    exact hprod_vert.integral_prod_right.const_mul Complex.I
  have hint_t_r : ∀ r_sign : ℝ, (r_sign = β_K ∨ r_sign = -β_K) →
      IntegrableOn (fun t : ℝ => ∫ x in Set.Ioi L_K, F ((x : ℂ) + (r_sign : ℂ) * Complex.I) t) (Set.Ioi 0) :=
    fun r_sign hrs => (hprod_ray r_sign hrs).integral_prod_right
  have hint_t_v_add : IntegrableOn (fun t : ℝ =>
      Complex.I * (∫ y in (-β_K)..β_K, F ((L_K : ℂ) + (y : ℂ) * Complex.I) t) +
        ∫ x in Set.Ioi L_K, F ((x : ℂ) + (β_K : ℂ) * Complex.I) t) (Set.Ioi 0) :=
    hint_t_v.add (hint_t_r β_K (Or.inl rfl))
  rw [integral_const_mul, integral_sub hint_t_v_add (hint_t_r (-β_K) (Or.inr rfl)),
    integral_add hint_t_v (hint_t_r β_K (Or.inl rfl)), integral_const_mul]
  simp_rw [intervalIntegral.integral_of_le (by linarith : -β_K ≤ β_K)]
  rw [← integral_integral_swap hprod_vert,
    ← integral_integral_swap (hprod_ray β_K (Or.inl rfl)),
    ← integral_integral_swap (hprod_ray (-β_K) (Or.inr rfl))]
  simp only [hankelBorel, hankelIntegral]
  simp_rw [intervalIntegral.integral_of_le (by linarith : -β_K ≤ β_K)]
  congr 1; congr 1
  · congr 1
    · congr 1
      refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
      exact hF_eval _ (by simp) (by simp; exact abs_le.mpr ⟨le_of_lt hy.1, hy.2⟩)
    · refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      exact hF_eval _ (by simp; exact le_of_lt (Set.mem_Ioi.mp hx)) (by simp [abs_of_pos hβK_pos])
  · refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    exact hF_eval _ (by simp; exact le_of_lt (Set.mem_Ioi.mp hx)) (by simp [abs_of_pos hβK_pos])

private lemma div_rpow_le_exp {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    (a / u) ^ u ≤ Real.exp a := by
  rw [Real.rpow_def_of_pos (div_pos ha hu)]
  refine Real.exp_le_exp.mpr ?_
  have hlog : Real.log (a / u) ≤ a / u := by linarith [Real.log_le_sub_one_of_pos (div_pos ha hu)]
  have hmul := mul_le_mul_of_nonneg_right hlog hu.le
  rwa [div_mul_cancel₀ _ hu.ne'] at hmul

/-- Master Stirling ratio inequality for Mittag-Leffler growth between levels `0 < k < K`. -/
private lemma gevrey_borel_term_master {k K : ℕ} (hk : 0 < k) (hkK : k < K)
    {B X : ℝ} (hB : 0 < B) (hX : 0 < X) (n : ℕ) :
    let β_exp : ℝ := 1 / (k : ℝ) - 1 / (K : ℝ)
    X ^ n * (Real.Gamma (1 + (n : ℝ) / (K : ℝ)) / Real.Gamma (1 + (n : ℝ) / (k : ℝ))) ≤
      Real.exp 1 * Real.exp (2 * Real.exp 1 * (B * X) ^ (1 / β_exp)) * B⁻¹ ^ n := by
  intro β_exp
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (lt_trans hk hkK)
  have hk_lt_K : (k : ℝ) < (K : ℝ) := by exact_mod_cast hkK
  have hβ_exp : 0 < β_exp := by
    dsimp [β_exp]; rw [sub_pos, one_div_lt_one_div hK_pos hk_pos]; exact hk_lt_K
  have hgam_ratio : Real.Gamma (1 + (n : ℝ) / (K : ℝ)) / Real.Gamma (1 + (n : ℝ) / (k : ℝ)) ≤
      Real.exp 1 * ((2 * Real.exp 1) / (1 + (n : ℝ) * β_exp)) ^ ((n : ℝ) * β_exp) := by
    have hsplit : (n : ℝ) / (k : ℝ) = (n : ℝ) / (K : ℝ) + (n : ℝ) * β_exp := by
      dsimp [β_exp]; ring
    have hmul := gamma_one_add_mul_le (div_nonneg (Nat.cast_nonneg n) hK_pos.le)
      (mul_nonneg (Nat.cast_nonneg n) hβ_exp.le)
    rw [← hsplit] at hmul
    have hdiv1 : Real.Gamma (1 + (n : ℝ) / (K : ℝ)) / Real.Gamma (1 + (n : ℝ) / (k : ℝ)) ≤
        (Real.Gamma (1 + (n : ℝ) * β_exp))⁻¹ := by
      rw [div_le_iff₀ (Real.Gamma_pos_of_pos (by positivity)), inv_mul_eq_div,
        le_div_iff₀ (Real.Gamma_pos_of_pos (by positivity))]
      linarith
    have hst := gamma_one_add_ge_stirling (mul_nonneg (Nat.cast_nonneg n) hβ_exp.le)
    have hpos_st : 0 < Real.exp (-1) * ((1 + (n : ℝ) * β_exp) / (2 * Real.exp 1)) ^ ((n : ℝ) * β_exp) := by
      positivity
    have hinv := inv_anti₀ hpos_st hst
    have hrew : (Real.exp (-1) * ((1 + (n : ℝ) * β_exp) / (2 * Real.exp 1)) ^ ((n : ℝ) * β_exp))⁻¹ =
        Real.exp 1 * ((2 * Real.exp 1) / (1 + (n : ℝ) * β_exp)) ^ ((n : ℝ) * β_exp) := by
      rw [mul_inv, ← Real.exp_neg, neg_neg, ← Real.inv_rpow (by positivity), inv_div]
    linarith [hdiv1, hinv, hrew]
  have hBX_pos : 0 < B * X := mul_pos hB hX
  have hbase : (B * X) ^ n * ((2 * Real.exp 1) / (1 + (n : ℝ) * β_exp)) ^ ((n : ℝ) * β_exp) ≤
      Real.exp (2 * Real.exp 1 * (B * X) ^ (1 / β_exp)) := by
    cases n with
    | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_mul, Real.rpow_zero, mul_one]
      exact Real.one_le_exp (by positivity)
    | succ n =>
      have hu_pos : 0 < ((n + 1 : ℕ) : ℝ) * β_exp := by positivity
      have ha_pos : 0 < 2 * Real.exp 1 * (B * X) ^ (1 / β_exp) := by positivity
      have h1 : (B * X) ^ (n + 1) = ((B * X) ^ (1 / β_exp)) ^ (((n + 1 : ℕ) : ℝ) * β_exp) := by
        rw [← Real.rpow_mul hBX_pos.le,
          show (1 / β_exp) * (((n + 1 : ℕ) : ℝ) * β_exp) = ((n + 1 : ℕ) : ℝ) by
            rw [one_div, mul_comm (((n + 1 : ℕ) : ℝ)), ← mul_assoc, inv_mul_cancel₀ hβ_exp.ne', one_mul],
          Real.rpow_natCast]
      have h2 : ((2 * Real.exp 1) / (1 + ((n + 1 : ℕ) : ℝ) * β_exp)) ^ (((n + 1 : ℕ) : ℝ) * β_exp) ≤
          ((2 * Real.exp 1) / (((n + 1 : ℕ) : ℝ) * β_exp)) ^ (((n + 1 : ℕ) : ℝ) * β_exp) :=
        Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left (by positivity) hu_pos (by linarith)) hu_pos.le
      calc (B * X) ^ (n + 1) * ((2 * Real.exp 1) / (1 + ((n + 1 : ℕ) : ℝ) * β_exp)) ^ (((n + 1 : ℕ) : ℝ) * β_exp)
          ≤ ((B * X) ^ (1 / β_exp)) ^ (((n + 1 : ℕ) : ℝ) * β_exp) *
            ((2 * Real.exp 1) / (((n + 1 : ℕ) : ℝ) * β_exp)) ^ (((n + 1 : ℕ) : ℝ) * β_exp) := by
              rw [h1]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = ((2 * Real.exp 1 * (B * X) ^ (1 / β_exp)) / (((n + 1 : ℕ) : ℝ) * β_exp)) ^
              (((n + 1 : ℕ) : ℝ) * β_exp) := by
              rw [← Real.mul_rpow (by positivity) (by positivity), mul_div_assoc', mul_comm ((B * X) ^ (1 / β_exp))]
        _ ≤ Real.exp (2 * Real.exp 1 * (B * X) ^ (1 / β_exp)) := div_rpow_le_exp ha_pos hu_pos
  have hsplit_X : X ^ n = (B * X) ^ n * B⁻¹ ^ n := by
    rw [← mul_pow, mul_comm B X, mul_assoc, mul_inv_cancel₀ hB.ne', mul_one]
  have h1 := mul_le_mul_of_nonneg_left hgam_ratio (pow_nonneg hX.le n)
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbase (Real.exp_pos 1).le) (pow_nonneg (inv_pos.mpr hB).le n)
  calc X ^ n * (Real.Gamma (1 + (n : ℝ) / (K : ℝ)) / Real.Gamma (1 + (n : ℝ) / (k : ℝ)))
      ≤ X ^ n * (Real.exp 1 * ((2 * Real.exp 1) / (1 + (n : ℝ) * β_exp)) ^ ((n : ℝ) * β_exp)) := h1
    _ = Real.exp 1 * ((B * X) ^ n * ((2 * Real.exp 1) / (1 + (n : ℝ) * β_exp)) ^ ((n : ℝ) * β_exp)) * B⁻¹ ^ n := by
        rw [hsplit_X]; ring
    _ ≤ Real.exp 1 * Real.exp (2 * Real.exp 1 * (B * X) ^ (1 / β_exp)) * B⁻¹ ^ n := h2

/-- Pointwise Mittag-Leffler term bound for `gevrey_borel_series_bound_and_diff`. -/
private lemma gevrey_borel_term_bound {k K : ℕ} (hk : 0 < k) (hkK : k < K)
    {r₀ δ L β C_g C_c A_c : ℝ} {g : ℂ → ℂ} {c : ℕ → ℂ}
    (hL : Real.exp (-L / (k : ℝ)) < r₀) (hβ1 : Real.pi / 2 < β) (hβ2 : β < Real.pi)
    (hβ_kδ : β < (k : ℝ) * δ) (hC_g : 0 ≤ C_g) (hC_c : 0 ≤ C_c) (hA_c : 0 < A_c)
    (hg_diff : DifferentiableOn ℂ g (openSector 0 r₀ δ))
    (hg_bd : ∀ z ∈ openSector 0 r₀ δ, ‖g z‖ ≤ C_g)
    (hc_bd : ∀ n : ℕ, ‖c n‖ ≤ C_c * A_c ^ n * Real.Gamma (1 + (n : ℝ) / (K : ℝ)))
    {η : ℝ} (hη_pos : 0 < η) (hη1 : η ≤ (β - Real.pi / 2) / 2) (hη2 : η ≤ (Real.pi - β) / 2) :
    let α : ℝ := (k : ℝ) / (K : ℝ)
    let β_exp : ℝ := 1 / (k : ℝ) - 1 / (K : ℝ)
    let C_B : ℝ := (2 * β * Real.exp 1 + 2 / (-Real.cos (β - η))) / (2 * Real.pi)
    let M_7 : ℝ := (C_c * C_B * C_g + 1) * Real.exp 1
    let C_7 : ℝ := Real.exp L + 2 * Real.exp 1 * (2 * A_c) ^ (1 / β_exp) * (Real.exp 1) ^ (1 / (1 - α)) + 1
    0 < M_7 ∧ 0 < C_7 ∧ ∀ t ∈ openOuterSector 0 η, ∀ n : ℕ,
      ‖c n * hankelBorel k L β (fun w => w ^ n * g w) t‖ ≤
        M_7 * Real.exp (C_7 * (1 + ‖t‖ ^ (1 / (1 - α)))) * (1 / 2 : ℝ) ^ n := by
  intro α β_exp C_B M_7 C_7
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (lt_trans hk hkK)
  have hk_lt_K : (k : ℝ) < (K : ℝ) := by exact_mod_cast hkK
  have hβ_pos : 0 < β := lt_trans (half_pos Real.pi_pos) hβ1
  have hα_lt1 : α < 1 := (div_lt_one hK_pos).mpr hk_lt_K
  have h1α : 0 < 1 - α := by linarith
  have hβ_exp : 0 < β_exp := by
    dsimp [β_exp]; rw [sub_pos, one_div_lt_one_div hK_pos hk_pos]; exact hk_lt_K
  have hβ_rel : 1 / ((k : ℝ) * β_exp) = 1 / (1 - α) := by
    dsimp [β_exp, α]; congr 1; rw [mul_sub, mul_one_div_cancel hk_pos.ne', mul_one_div]
  have hc_η : 0 < -Real.cos (β - η) :=
    neg_pos.mpr (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith))
  have hC_B : 0 < C_B := by dsimp [C_B]; positivity
  have hnorm_le_rpow : ∀ r : ℝ, 0 < r → r ≤ 1 + r ^ (1 / (1 - α)) := fun r hr => by
    by_cases hr1 : r ≤ 1
    · linarith [Real.rpow_nonneg hr.le (1 / (1 - α))]
    · have h1 : 1 ≤ r := le_of_not_ge hr1
      have hexp : 1 ≤ 1 / (1 - α) := (one_le_div h1α).mpr (by linarith [div_pos hk_pos hK_pos])
      have := Real.rpow_le_rpow_of_exponent_le h1 hexp
      rw [Real.rpow_one] at this; linarith
  refine ⟨by dsimp [M_7]; positivity, by dsimp [C_7]; positivity, fun t ht n => ?_⟩
  have ht_pos : 0 < ‖t‖ := ht.1
  rw [norm_mul]
  have h1 := hc_bd n
  have h2 := hankelBorel_pow_norm_le hk hL hβ1 hβ2 hβ_kδ hC_g hg_diff hg_bd hη_pos hη1 hη2 n ht
  let X : ℝ := A_c * (Real.exp 1 * ‖t‖) ^ (1 / (k : ℝ))
  have hX_pos : 0 < X := by positivity
  have hX_pow : A_c ^ n * (Real.exp 1 * ‖t‖) ^ ((n : ℝ) / (k : ℝ)) = X ^ n := by
    dsimp [X]
    rw [mul_pow, ← Real.rpow_natCast ((Real.exp 1 * ‖t‖) ^ (1 / (k : ℝ))) n,
      ← Real.rpow_mul (by positivity), one_div_mul_eq_div]
  have hX_rpow : (2 * X) ^ (1 / β_exp) =
      (2 * A_c) ^ (1 / β_exp) * (Real.exp 1) ^ (1 / (1 - α)) * ‖t‖ ^ (1 / (1 - α)) := by
    dsimp [X]
    rw [← mul_assoc, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), show (1 / (k : ℝ)) * (1 / β_exp) = 1 / (1 - α) by rw [← hβ_rel]; ring_nf,
      Real.mul_rpow (Real.exp_pos 1).le ht_pos.le, mul_assoc]
  have hmaster : X ^ n * (Real.Gamma (1 + (n : ℝ) / (K : ℝ)) / Real.Gamma (1 + (n : ℝ) / (k : ℝ))) ≤
      Real.exp 1 * Real.exp (2 * Real.exp 1 * (2 * X) ^ (1 / β_exp)) * (2 : ℝ)⁻¹ ^ n :=
    gevrey_borel_term_master hk hkK (B := 2) (X := X) two_pos hX_pos n
  rw [hX_rpow, show (2 : ℝ)⁻¹ = (1 / 2 : ℝ) by norm_num] at hmaster
  have hmul := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  have hrearr : C_c * A_c ^ n * Real.Gamma (1 + (n : ℝ) / (K : ℝ)) *
      (C_B * C_g * Real.exp (Real.exp L * ‖t‖) * (Real.exp 1 * ‖t‖) ^ ((n : ℝ) / (k : ℝ)) /
        Real.Gamma (1 + (n : ℝ) / (k : ℝ))) =
      (C_c * C_B * C_g) * Real.exp (Real.exp L * ‖t‖) *
        (X ^ n * (Real.Gamma (1 + (n : ℝ) / (K : ℝ)) / Real.Gamma (1 + (n : ℝ) / (k : ℝ)))) := by
    rw [← hX_pow]; ring
  have hcomb1 : ‖c n‖ * ‖hankelBorel k L β (fun w => w ^ n * g w) t‖ ≤
      (C_c * C_B * C_g) * Real.exp 1 *
        Real.exp (Real.exp L * ‖t‖ + 2 * Real.exp 1 * (2 * A_c) ^ (1 / β_exp) *
          (Real.exp 1) ^ (1 / (1 - α)) * ‖t‖ ^ (1 / (1 - α))) * (1 / 2 : ℝ) ^ n := by
    rw [hrearr] at hmul
    have h3 := mul_le_mul_of_nonneg_left hmaster (by positivity : 0 ≤ (C_c * C_B * C_g) * Real.exp (Real.exp L * ‖t‖))
    have h4 : (C_c * C_B * C_g) * Real.exp (Real.exp L * ‖t‖) *
        (Real.exp 1 * Real.exp (2 * Real.exp 1 * ((2 * A_c) ^ (1 / β_exp) *
          (Real.exp 1) ^ (1 / (1 - α)) * ‖t‖ ^ (1 / (1 - α)))) * (1 / 2 : ℝ) ^ n) =
        (C_c * C_B * C_g) * Real.exp 1 *
          Real.exp (Real.exp L * ‖t‖ + 2 * Real.exp 1 * (2 * A_c) ^ (1 / β_exp) *
            (Real.exp 1) ^ (1 / (1 - α)) * ‖t‖ ^ (1 / (1 - α))) * (1 / 2 : ℝ) ^ n := by
      rw [Real.exp_add]; ring_nf
    linarith [hmul, h3, h4]
  have hexp_le : Real.exp (Real.exp L * ‖t‖ + 2 * Real.exp 1 * (2 * A_c) ^ (1 / β_exp) *
      (Real.exp 1) ^ (1 / (1 - α)) * ‖t‖ ^ (1 / (1 - α))) ≤
      Real.exp (C_7 * (1 + ‖t‖ ^ (1 / (1 - α)))) := by
    refine Real.exp_le_exp.mpr ?_
    have hr := hnorm_le_rpow ‖t‖ ht_pos
    have hnonneg : 0 ≤ 2 * Real.exp 1 * (2 * A_c) ^ (1 / β_exp) * (Real.exp 1) ^ (1 / (1 - α)) := by positivity
    dsimp [C_7]
    nlinarith [Real.exp_pos L, Real.rpow_nonneg ht_pos.le (1 / (1 - α))]
  have hcoeff_le : (C_c * C_B * C_g) * Real.exp 1 ≤ M_7 := by dsimp [M_7]; nlinarith [Real.exp_pos 1]
  exact le_trans hcomb1 (mul_le_mul_of_nonneg_right
    (mul_le_mul hcoeff_le hexp_le (Real.exp_pos _).le (by dsimp [M_7]; positivity)) (by positivity))

/-- Mittag-Leffler stage-sum growth and holomorphy on `openOuterSector 0 η`
(paper Section 3.3). -/
theorem gevrey_borel_series_bound_and_diff {k K : ℕ} (hk : 0 < k) (hkK : k < K)
    {r₀ δ L β C_g C_c A_c : ℝ} {g : ℂ → ℂ} {c : ℕ → ℂ}
    (hL : Real.exp (-L / (k : ℝ)) < r₀) (hβ1 : Real.pi / 2 < β) (hβ2 : β < Real.pi)
    (hβ_kδ : β < (k : ℝ) * δ) (hC_g : 0 ≤ C_g) (hC_c : 0 ≤ C_c) (hA_c : 0 < A_c)
    (hg_diff : DifferentiableOn ℂ g (openSector 0 r₀ δ))
    (hg_bd : ∀ z ∈ openSector 0 r₀ δ, ‖g z‖ ≤ C_g)
    (hc_bd : ∀ n : ℕ, ‖c n‖ ≤ C_c * A_c ^ n * Real.Gamma (1 + (n : ℝ) / (K : ℝ)))
    {η : ℝ} (hη_pos : 0 < η) (hη1 : η ≤ (β - Real.pi / 2) / 2) (hη2 : η ≤ (Real.pi - β) / 2) :
    ∃ (M_7 C_7 : ℝ), 0 < M_7 ∧ 0 < C_7 ∧
      (∀ t ∈ openOuterSector 0 η, ∀ n : ℕ,
        ‖c n * hankelBorel k L β (fun w => w ^ n * g w) t‖ ≤
          M_7 * Real.exp (C_7 * (1 + ‖t‖ ^ (1 / (1 - (k : ℝ) / (K : ℝ))))) * (1 / 2 : ℝ) ^ n) ∧
      DifferentiableOn ℂ (fun t => ∑' n : ℕ, c n * hankelBorel k L β (fun w => w ^ n * g w) t)
        (openOuterSector 0 η) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hβ_pos : 0 < β := lt_trans (half_pos Real.pi_pos) hβ1
  let β_exp : ℝ := 1 / (k : ℝ) - 1 / (K : ℝ)
  have hc_η : 0 < -Real.cos (β - η) :=
    neg_pos.mpr (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith))
  let C_B : ℝ := (2 * β * Real.exp 1 + 2 / (-Real.cos (β - η))) / (2 * Real.pi)
  have hC_B : 0 < C_B := by dsimp [C_B]; positivity
  obtain ⟨hM7, hC7, hterm_bd⟩ := gevrey_borel_term_bound hk hkK hL hβ1 hβ2 hβ_kδ hC_g hC_c hA_c
    hg_diff hg_bd hc_bd hη_pos hη1 hη2
  refine ⟨_, _, hM7, hC7, hterm_bd, fun t₀ ht₀ => ?_⟩
  have hopen : IsOpen (openOuterSector 0 η) := isOpen_openOuterSector le_rfl (by linarith)
  obtain ⟨ρ, hρ_pos, hball⟩ := Metric.isOpen_iff.mp hopen t₀ ht₀
  let ρ₁ : ℝ := min ρ (‖t₀‖ / 2)
  have hρ₁_pos : 0 < ρ₁ := lt_min hρ_pos (by linarith [ht₀.1])
  have hball₁ : Metric.ball t₀ ρ₁ ⊆ openOuterSector 0 η :=
    Set.Subset.trans (Metric.ball_subset_ball (min_le_left _ _)) hball
  have hball_lo : ∀ t ∈ Metric.ball t₀ ρ₁, ‖t₀‖ / 2 ≤ ‖t‖ := fun t ht => by
    have hmt : ‖t - t₀‖ < ρ₁ := by rw [← Complex.dist_eq]; exact Metric.mem_ball.mp ht
    have hd : ‖t - t₀‖ < ‖t₀‖ / 2 := lt_of_lt_of_le hmt (min_le_right _ _)
    have hsub := norm_sub_norm_le t₀ t; rw [norm_sub_rev] at hsub; linarith
  have hball_hi : ∀ t ∈ Metric.ball t₀ ρ₁, ‖t‖ ≤ 3 * ‖t₀‖ / 2 := fun t ht => by
    have hmt : ‖t - t₀‖ < ρ₁ := by rw [← Complex.dist_eq]; exact Metric.mem_ball.mp ht
    have hd : ‖t - t₀‖ < ‖t₀‖ / 2 := lt_of_lt_of_le hmt (min_le_right _ _)
    have hadd := norm_add_le (t - t₀) t₀; rw [sub_add_cancel] at hadd; linarith
  let R_hi : ℝ := 3 * ‖t₀‖ / 2
  have hRhi_pos : 0 < R_hi := by dsimp [R_hi]; linarith [ht₀.1]
  let X_hi : ℝ := A_c * (Real.exp 1 * R_hi) ^ (1 / (k : ℝ))
  have hXhi_pos : 0 < X_hi := by positivity
  let K_fac : ℝ := Real.exp L + (1 + 1 / (k : ℝ)) / (‖t₀‖ / 2)
  have hKfac_pos : 0 < K_fac := by
    have ht₀_pos : 0 < ‖t₀‖ := ht₀.1
    dsimp [K_fac]; positivity
  let u_bd : ℕ → ℝ := fun n =>
    (C_c * C_B * K_fac * C_g * Real.exp (Real.exp L * R_hi) * Real.exp 1 *
      Real.exp (2 * Real.exp 1 * (3 * X_hi) ^ (1 / β_exp))) * (2 / 3 : ℝ) ^ n
  have hu_sum : Summable u_bd :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  let D_fn : ℕ → ℂ → ℂ := fun n t =>
    if ht : t ∈ openOuterSector 0 η then
      c n * (hankelBorel_hasDerivAt_and_bound hk hL hβ1 hβ2 hβ_kδ hC_g hg_diff hg_bd
        hη_pos hη1 hη2 n ht).choose
    else 0
  have hD_deriv : ∀ n : ℕ, ∀ t ∈ Metric.ball t₀ ρ₁,
      HasDerivAt (fun z => c n * hankelBorel k L β (fun w => w ^ n * g w) z) (D_fn n t) t := fun n t ht => by
    have hmem := hball₁ ht
    dsimp [D_fn]; rw [dite_eq_left hmem]
    exact ((hankelBorel_hasDerivAt_and_bound hk hL hβ1 hβ2 hβ_kδ hC_g hg_diff hg_bd
      hη_pos hη1 hη2 n hmem).choose_spec.1).const_mul (c n)
  have hD_bd : ∀ n : ℕ, ∀ t ∈ Metric.ball t₀ ρ₁, ‖D_fn n t‖ ≤ u_bd n := fun n t ht => by
    have hmem := hball₁ ht
    dsimp [D_fn]; rw [dite_eq_left hmem, norm_mul]
    have hbd := (hankelBorel_hasDerivAt_and_bound hk hL hβ1 hβ2 hβ_kδ hC_g hg_diff hg_bd
      hη_pos hη1 hη2 n hmem).choose_spec.2
    have hlo := hball_lo t ht
    have hhi := hball_hi t ht
    have hpref : Real.exp L + (1 + (n : ℝ) / (k : ℝ)) / ‖t‖ ≤ ((n + 1 : ℕ) : ℝ) * K_fac := by
      have h1 : (1 + (n : ℝ) / (k : ℝ)) / ‖t‖ ≤ ((n + 1 : ℕ) : ℝ) * ((1 + 1 / (k : ℝ)) / (‖t₀‖ / 2)) := by
        have hnum : 1 + (n : ℝ) / (k : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (1 + 1 / (k : ℝ)) := by
          push_cast; rw [div_eq_mul_inv (n : ℝ), one_div]
          nlinarith [inv_pos.mpr hk_pos, Nat.cast_nonneg (α := ℝ) n]
        have hdiv := div_le_div₀ (by positivity) hnum (by linarith [ht₀.1]) hlo
        simpa [mul_div_assoc] using hdiv
      have h2 : Real.exp L ≤ ((n + 1 : ℕ) : ℝ) * Real.exp L := by
        have h1n : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        nlinarith [Real.exp_pos L]
      dsimp [K_fac]; linarith
    have hexp_t : Real.exp (Real.exp L * ‖t‖) ≤ Real.exp (Real.exp L * R_hi) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hhi (Real.exp_pos L).le)
    have hpow_t : (Real.exp 1 * ‖t‖) ^ ((n : ℝ) / (k : ℝ)) ≤ (Real.exp 1 * R_hi) ^ ((n : ℝ) / (k : ℝ)) :=
      Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hhi (Real.exp_pos 1).le) (by positivity)
    have hbd2 : ‖(hankelBorel_hasDerivAt_and_bound hk hL hβ1 hβ2 hβ_kδ hC_g hg_diff hg_bd
        hη_pos hη1 hη2 n hmem).choose‖ ≤
        C_B * (((n + 1 : ℕ) : ℝ) * K_fac) * C_g * Real.exp (Real.exp L * R_hi) *
          (Real.exp 1 * R_hi) ^ ((n : ℝ) / (k : ℝ)) / Real.Gamma (1 + (n : ℝ) / (k : ℝ)) := by
      refine le_trans hbd ?_
      refine div_le_div_of_nonneg_right ?_ (Real.Gamma_pos_of_pos (by positivity)).le
      have ha := mul_le_mul_of_nonneg_left hpref hC_B.le
      have hb := mul_le_mul_of_nonneg_right ha hC_g
      have hc := mul_le_mul hb hexp_t (Real.exp_pos (Real.exp L * ‖t‖)).le (by positivity)
      exact mul_le_mul hc hpow_t (Real.rpow_nonneg (by positivity) _) (by positivity)
    have hmul := mul_le_mul (hc_bd n) hbd2 (norm_nonneg _) (by positivity)
    have hXhi_pow : A_c ^ n * (Real.exp 1 * R_hi) ^ ((n : ℝ) / (k : ℝ)) = X_hi ^ n := by
      dsimp [X_hi]
      rw [mul_pow, ← Real.rpow_natCast ((Real.exp 1 * R_hi) ^ (1 / (k : ℝ))) n,
        ← Real.rpow_mul (by positivity), one_div_mul_eq_div]
    have hmaster := gevrey_borel_term_master hk hkK (B := 3) (X := X_hi) (by norm_num) hXhi_pos n
    have hn1_le : ((n + 1 : ℕ) : ℝ) * (3 : ℝ)⁻¹ ^ n ≤ (2 / 3 : ℝ) ^ n := by
      have h2n : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.succ_le_of_lt Nat.lt_two_pow_self
      rw [div_eq_mul_inv, mul_pow]
      exact mul_le_mul_of_nonneg_right h2n (pow_nonneg (by norm_num) n)
    have hrearr : C_c * A_c ^ n * Real.Gamma (1 + (n : ℝ) / (K : ℝ)) *
        (C_B * (((n + 1 : ℕ) : ℝ) * K_fac) * C_g * Real.exp (Real.exp L * R_hi) *
          (Real.exp 1 * R_hi) ^ ((n : ℝ) / (k : ℝ)) / Real.Gamma (1 + (n : ℝ) / (k : ℝ))) =
        (C_c * C_B * K_fac * C_g * Real.exp (Real.exp L * R_hi)) * ((n + 1 : ℕ) : ℝ) *
          (X_hi ^ n * (Real.Gamma (1 + (n : ℝ) / (K : ℝ)) / Real.Gamma (1 + (n : ℝ) / (k : ℝ)))) := by
      rw [← hXhi_pow]; ring
    rw [hrearr] at hmul
    have hstep := le_trans hmul (mul_le_mul_of_nonneg_left hmaster (by positivity))
    have hstep2 : (C_c * C_B * K_fac * C_g * Real.exp (Real.exp L * R_hi)) * ((n + 1 : ℕ) : ℝ) *
        (Real.exp 1 * Real.exp (2 * Real.exp 1 * (3 * X_hi) ^ (1 / β_exp)) * (3 : ℝ)⁻¹ ^ n) ≤ u_bd n := by
      dsimp [u_bd]
      have hfact : (C_c * C_B * K_fac * C_g * Real.exp (Real.exp L * R_hi)) * ((n + 1 : ℕ) : ℝ) *
          (Real.exp 1 * Real.exp (2 * Real.exp 1 * (3 * X_hi) ^ (1 / β_exp)) * (3 : ℝ)⁻¹ ^ n) =
          (C_c * C_B * K_fac * C_g * Real.exp (Real.exp L * R_hi) * Real.exp 1 *
            Real.exp (2 * Real.exp 1 * (3 * X_hi) ^ (1 / β_exp))) * (((n + 1 : ℕ) : ℝ) * (3 : ℝ)⁻¹ ^ n) := by ring
      rw [hfact]
      exact mul_le_mul_of_nonneg_left hn1_le (by positivity)
    exact le_trans hstep hstep2
  have hsum_t₀ : Summable (fun n : ℕ => c n * hankelBorel k L β (fun w => w ^ n * g w) t₀) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left _) (hterm_bd t₀ ht₀)
  exact (hasDerivAt_tsum_of_isPreconnected hu_sum Metric.isOpen_ball (convex_ball t₀ ρ₁).isPreconnected
    hD_deriv hD_bd (Metric.mem_ball_self hρ₁_pos) hsum_t₀ (Metric.mem_ball_self hρ₁_pos)).differentiableAt.differentiableWithinAt

private lemma hankelBorel_vert_integrable {K : ℕ} (hK : 0 < K) {r₀ δ L β s : ℝ} {h : ℂ → ℂ}
    (hL : Real.exp (-L / (K : ℝ)) < r₀) (hβ1 : Real.pi / 2 < β) (hβ2 : β < Real.pi)
    (hβ_Kδ : β < (K : ℝ) * δ) (hh : DifferentiableOn ℂ h (openSector 0 r₀ δ)) :
    IntervalIntegrable (fun y : ℝ =>
      h (Complex.exp (-((L : ℂ) + (y : ℂ) * Complex.I) / (K : ℂ))) *
        Complex.exp (Complex.exp ((L : ℂ) + (y : ℂ) * Complex.I) * (s : ℂ))) volume (-β) β :=
  ContinuousOn.intervalIntegrable (ContinuousOn.mul
    (hh.continuousOn.comp (by fun_prop) fun y hy =>
      exp_neg_div_mem_openSector hK hL (lt_trans (half_pos Real.pi_pos) hβ1) hβ_Kδ hβ2 (by simp)
        (by rw [Set.uIcc_of_le (by linarith)] at hy; simp; exact abs_le.mpr hy)) (by fun_prop))

private lemma hankelBorel_smul_gen (K : ℕ) (L β : ℝ) (c : ℂ) (H : ℂ → ℂ) (s : ℂ) :
    hankelBorel K L β (fun w => c * H w) s = c * hankelBorel K L β H s := by
  simp only [hankelBorel]
  rw [← hankelIntegral_smul L β c (fun ζ => H (Complex.exp (-ζ / (K : ℂ))) * Complex.exp (Complex.exp ζ * s))]
  exact congrArg (hankelIntegral L β) (funext fun ζ => by ring)

private lemma hankelBorel_finset_sum_gen {ι : Type*} {K : ℕ} (hK : 0 < K) {r₀ δ L β s : ℝ}
    (I : Finset ι) (H : ι → ℂ → ℂ) (C_H : ι → ℝ)
    (hL : Real.exp (-L / (K : ℝ)) < r₀) (hβ1 : Real.pi / 2 < β) (hβ2 : β < Real.pi)
    (hβ_Kδ : β < (K : ℝ) * δ) (hC_H : ∀ i ∈ I, 0 ≤ C_H i)
    (hH_diff : ∀ i ∈ I, DifferentiableOn ℂ (H i) (openSector 0 r₀ δ))
    (hH_bd : ∀ i ∈ I, ∀ w ∈ openSector 0 r₀ δ, ‖H i w‖ ≤ C_H i) (hs_pos : 0 < s) :
    hankelBorel K L β (fun w => ∑ i ∈ I, H i w) (s : ℂ) = ∑ i ∈ I, hankelBorel K L β (H i) (s : ℂ) := by
  let η : ℝ := min ((β - Real.pi / 2) / 2) ((Real.pi - β) / 2)
  have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
  have hs_mem : (s : ℂ) ∈ openOuterSector 0 η :=
    ⟨by rw [Complex.norm_real, Real.norm_of_nonneg hs_pos.le]; exact hs_pos,
     by rw [Complex.arg_ofReal_of_nonneg hs_pos.le, abs_zero]; exact hη_pos⟩
  simp only [hankelBorel]
  rw [show (fun ζ => (∑ i ∈ I, H i (Complex.exp (-ζ / (K : ℂ)))) * Complex.exp (Complex.exp ζ * (s : ℂ))) =
      (fun ζ => ∑ i ∈ I, H i (Complex.exp (-ζ / (K : ℂ))) * Complex.exp (Complex.exp ζ * (s : ℂ))) from
    funext fun ζ => Finset.sum_mul _ _ _]
  exact hankelIntegral_finset_sum I
    (fun i ζ => H i (Complex.exp (-ζ / (K : ℂ))) * Complex.exp (Complex.exp ζ * (s : ℂ)))
    (fun i hi => hankelBorel_vert_integrable hK hL hβ1 hβ2 hβ_Kδ (hH_diff i hi))
    (fun i hi => hankelBorel_integrable_rays hK hL hβ1 hβ2 hβ_Kδ (hC_H i hi) (hH_diff i hi) (hH_bd i hi)
      hη_pos (min_le_left _ _) (min_le_right _ _) hs_mem β (Or.inl rfl))
    (fun i hi => hankelBorel_integrable_rays hK hL hβ1 hβ2 hβ_Kδ (hC_H i hi) (hH_diff i hi) (hH_bd i hi)
      hη_pos (min_le_left _ _) (min_le_right _ _) hs_mem (-β) (Or.inr rfl))

private lemma hankelBorel_sub_gen {K : ℕ} (hK : 0 < K) {r₀ δ L β C₁ C₂ s : ℝ} {H₁ H₂ : ℂ → ℂ}
    (hL : Real.exp (-L / (K : ℝ)) < r₀) (hβ1 : Real.pi / 2 < β) (hβ2 : β < Real.pi)
    (hβ_Kδ : β < (K : ℝ) * δ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hH₁_diff : DifferentiableOn ℂ H₁ (openSector 0 r₀ δ)) (hH₁_bd : ∀ w ∈ openSector 0 r₀ δ, ‖H₁ w‖ ≤ C₁)
    (hH₂_diff : DifferentiableOn ℂ H₂ (openSector 0 r₀ δ)) (hH₂_bd : ∀ w ∈ openSector 0 r₀ δ, ‖H₂ w‖ ≤ C₂)
    (hs_pos : 0 < s) :
    hankelBorel K L β (fun w => H₁ w - H₂ w) (s : ℂ) =
      hankelBorel K L β H₁ (s : ℂ) - hankelBorel K L β H₂ (s : ℂ) := by
  let η : ℝ := min ((β - Real.pi / 2) / 2) ((Real.pi - β) / 2)
  have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
  have hs_mem : (s : ℂ) ∈ openOuterSector 0 η :=
    ⟨by rw [Complex.norm_real, Real.norm_of_nonneg hs_pos.le]; exact hs_pos,
     by rw [Complex.arg_ofReal_of_nonneg hs_pos.le, abs_zero]; exact hη_pos⟩
  simp only [hankelBorel]
  rw [show (fun ζ => (H₁ (Complex.exp (-ζ / (K : ℂ))) - H₂ (Complex.exp (-ζ / (K : ℂ)))) *
        Complex.exp (Complex.exp ζ * (s : ℂ))) =
      (fun ζ => H₁ (Complex.exp (-ζ / (K : ℂ))) * Complex.exp (Complex.exp ζ * (s : ℂ)) -
        H₂ (Complex.exp (-ζ / (K : ℂ))) * Complex.exp (Complex.exp ζ * (s : ℂ))) from
    funext fun ζ => sub_mul _ _ _]
  exact hankelIntegral_sub
    (f₁ := fun ζ => H₁ (Complex.exp (-ζ / (K : ℂ))) * Complex.exp (Complex.exp ζ * (s : ℂ)))
    (f₂ := fun ζ => H₂ (Complex.exp (-ζ / (K : ℂ))) * Complex.exp (Complex.exp ζ * (s : ℂ)))
    (hankelBorel_vert_integrable hK hL hβ1 hβ2 hβ_Kδ hH₁_diff)
    (hankelBorel_vert_integrable hK hL hβ1 hβ2 hβ_Kδ hH₂_diff)
    (hankelBorel_integrable_rays hK hL hβ1 hβ2 hβ_Kδ hC₁ hH₁_diff hH₁_bd
      hη_pos (min_le_left _ _) (min_le_right _ _) hs_mem β (Or.inl rfl))
    (hankelBorel_integrable_rays hK hL hβ1 hβ2 hβ_Kδ hC₂ hH₂_diff hH₂_bd
      hη_pos (min_le_left _ _) (min_le_right _ _) hs_mem β (Or.inl rfl))
    (hankelBorel_integrable_rays hK hL hβ1 hβ2 hβ_Kδ hC₁ hH₁_diff hH₁_bd
      hη_pos (min_le_left _ _) (min_le_right _ _) hs_mem (-β) (Or.inr rfl))
    (hankelBorel_integrable_rays hK hL hβ1 hβ2 hβ_Kδ hC₂ hH₂_diff hH₂_bd
      hη_pos (min_le_left _ _) (min_le_right _ _) hs_mem (-β) (Or.inr rfl))

/-- Linearity remainder identity helper for `hankelBorel_taylor_sum`. -/
private lemma hankelBorel_taylor_rem_eq {K : ℕ} (hK : 0 < K) {r₀ δ L β C_g C_f A_f : ℝ}
    {g f : ℂ → ℂ} {f_coeff : ℕ → ℂ}
    (hL : Real.exp (-L / (K : ℝ)) < r₀) (hβ1 : Real.pi / 2 < β) (hβ2 : β < Real.pi)
    (hβ_Kδ : β < (K : ℝ) * δ) (hC_g : 0 ≤ C_g) (hC_f : 0 < C_f)
    (hg_diff : DifferentiableOn ℂ g (openSector 0 r₀ δ)) (hg_bd : ∀ z ∈ openSector 0 r₀ δ, ‖g z‖ ≤ C_g)
    (hf_diff : DifferentiableOn ℂ f (openSector 0 r₀ δ))
    (hf_gev : ∀ z ∈ openSector 0 r₀ δ, ∀ N : ℕ,
      ‖f z - ∑ a ∈ Finset.range N, f_coeff a * z ^ a‖ ≤ C_f * A_f ^ N * Real.Gamma (1 + (N : ℝ) / (K : ℝ)) * ‖z‖ ^ N)
    (m N : ℕ) {s : ℝ} (hs_pos : 0 < s) :
    let r_N : ℂ → ℂ := fun w => w ^ (-(N : ℤ)) * (f w - ∑ a ∈ Finset.range N, f_coeff a * w ^ a)
    hankelBorel K L β (fun w => w ^ m * g w * f w) (s : ℂ) -
      ∑ a ∈ Finset.range N, f_coeff a * hankelBorel K L β (fun w => w ^ (m + a) * g w) (s : ℂ) =
      hankelBorel K L β (fun w => w ^ (m + N) * (g w * r_N w)) (s : ℂ) := by
  intro r_N
  have hr₀_pos : 0 < r₀ := lt_trans (Real.exp_pos _) hL
  have hfn_eq : ∀ w : ℂ, w ≠ 0 →
      w ^ m * g w * f w - ∑ a ∈ Finset.range N, f_coeff a * (w ^ (m + a) * g w) = w ^ (m + N) * (g w * r_N w) := fun w hw => by
    dsimp [r_N]
    rw [show w ^ (m + N) * (g w * (w ^ (-(N : ℤ)) * (f w - ∑ a ∈ Finset.range N, f_coeff a * w ^ a))) =
        (w ^ m * (w ^ N * w ^ (-(N : ℤ)))) * g w * (f w - ∑ a ∈ Finset.range N, f_coeff a * w ^ a) by rw [pow_add]; ring,
      ← zpow_natCast w N, ← zpow_add₀ hw, add_neg_cancel, zpow_zero, mul_one, mul_sub, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun a _ => by rw [pow_add]; ring
  have hf_bd : ∀ w ∈ openSector 0 r₀ δ, ‖f w‖ ≤ C_f := fun w hw => by simpa using hf_gev w hw 0
  have hterm_diff : ∀ a : ℕ, DifferentiableOn ℂ (fun w => f_coeff a * (w ^ (m + a) * g w)) (openSector 0 r₀ δ) :=
    fun a => (differentiableOn_const (f_coeff a)).mul ((differentiable_pow (m + a)).differentiableOn.mul hg_diff)
  have hterm_bd : ∀ a : ℕ, ∀ w ∈ openSector 0 r₀ δ, ‖f_coeff a * (w ^ (m + a) * g w)‖ ≤ ‖f_coeff a‖ * (r₀ ^ (m + a) * C_g) :=
    fun a w hw => by
      rw [norm_mul, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (norm_nonneg w) hw.2.1.le _)
        (hg_bd w hw) (norm_nonneg _) (pow_nonneg hr₀_pos.le _)) (norm_nonneg _)
  have hC_term_nn : ∀ a : ℕ, 0 ≤ ‖f_coeff a‖ * (r₀ ^ (m + a) * C_g) :=
    fun a => mul_nonneg (norm_nonneg _) (mul_nonneg (pow_nonneg hr₀_pos.le _) hC_g)
  have hmgf_diff : DifferentiableOn ℂ (fun w => w ^ m * g w * f w) (openSector 0 r₀ δ) :=
    ((differentiable_pow m).differentiableOn.mul hg_diff).mul hf_diff
  have hmgf_bd : ∀ w ∈ openSector 0 r₀ δ, ‖w ^ m * g w * f w‖ ≤ r₀ ^ m * C_g * C_f := fun w hw => by
    rw [norm_mul, norm_mul, norm_pow]
    exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg w) hw.2.1.le m) (hg_bd w hw)
      (norm_nonneg _) (pow_nonneg hr₀_pos.le m)) (hf_bd w hw) (norm_nonneg _) (mul_nonneg (pow_nonneg hr₀_pos.le m) hC_g)
  have hsum_diff : DifferentiableOn ℂ (fun w => ∑ a ∈ Finset.range N, f_coeff a * (w ^ (m + a) * g w))
      (openSector 0 r₀ δ) := fun w hw => DifferentiableWithinAt.fun_sum fun a _ => hterm_diff a w hw
  have hsum_bd : ∀ w ∈ openSector 0 r₀ δ, ‖∑ a ∈ Finset.range N, f_coeff a * (w ^ (m + a) * g w)‖ ≤
      ∑ a ∈ Finset.range N, ‖f_coeff a‖ * (r₀ ^ (m + a) * C_g) := fun w hw =>
    le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun a _ => hterm_bd a w hw)
  have hsum_eq : ∑ a ∈ Finset.range N, f_coeff a * hankelBorel K L β (fun w => w ^ (m + a) * g w) (s : ℂ) =
      hankelBorel K L β (fun w => ∑ a ∈ Finset.range N, f_coeff a * (w ^ (m + a) * g w)) (s : ℂ) := by
    simp_rw [← hankelBorel_smul_gen]
    exact (hankelBorel_finset_sum_gen hK (Finset.range N) (fun a w => f_coeff a * (w ^ (m + a) * g w))
      (fun a => ‖f_coeff a‖ * (r₀ ^ (m + a) * C_g)) hL hβ1 hβ2 hβ_Kδ
      (fun a _ => hC_term_nn a) (fun a _ => hterm_diff a) (fun a _ => hterm_bd a) hs_pos).symm
  rw [hsum_eq, ← hankelBorel_sub_gen hK hL hβ1 hβ2 hβ_Kδ
    (mul_nonneg (mul_nonneg (pow_nonneg hr₀_pos.le m) hC_g) hC_f.le)
    (Finset.sum_nonneg fun a _ => hC_term_nn a) hmgf_diff hmgf_bd hsum_diff hsum_bd hs_pos]
  simp only [hankelBorel]
  exact congrArg (hankelIntegral L β) (funext fun ζ => by rw [hfn_eq _ (Complex.exp_ne_zero _)])

private lemma taylor_gamma_pow_bound {K : ℕ} (hK : 0 < K) {C_B C_g C_f A_f L s : ℝ}
    (hCB : 0 < C_B) (hCg : 0 ≤ C_g) (hCf : 0 < C_f) (hAf : 0 < A_f)
    (hs_pos : 0 < s) (hs_small : A_f * (Real.exp 1 * s) ^ (1 / (K : ℝ)) < 1 / 2) (m n : ℕ) :
    (C_f * A_f ^ n * Real.Gamma (1 + (n : ℝ) / (K : ℝ))) *
      (C_B * C_g * Real.exp (Real.exp L * s) * (Real.exp 1 * s) ^ (((m + n : ℕ) : ℝ) / (K : ℝ)) /
        Real.Gamma (1 + ((m + n : ℕ) : ℝ) / (K : ℝ))) ≤
      (C_B * C_g * C_f * Real.exp (Real.exp L * s) * (Real.exp 1 * s) ^ ((m : ℝ) / (K : ℝ)) /
        Real.Gamma (1 + (m : ℝ) / (K : ℝ))) * (1 / 2 : ℝ) ^ n := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hgam_mul := gamma_one_add_mul_le (div_nonneg (Nat.cast_nonneg m) hK_pos.le) (div_nonneg (Nat.cast_nonneg n) hK_pos.le)
  rw [← add_div, ← Nat.cast_add] at hgam_mul
  have hgam_div : Real.Gamma (1 + (n : ℝ) / (K : ℝ)) / Real.Gamma (1 + ((m + n : ℕ) : ℝ) / (K : ℝ)) ≤
      (Real.Gamma (1 + (m : ℝ) / (K : ℝ)))⁻¹ := by
    rw [div_le_iff₀ (Real.Gamma_pos_of_pos (by positivity)), inv_mul_eq_div,
      le_div_iff₀ (Real.Gamma_pos_of_pos (by positivity))]; linarith
  have hpow_split : (Real.exp 1 * s) ^ (((m + n : ℕ) : ℝ) / (K : ℝ)) =
      (Real.exp 1 * s) ^ ((m : ℝ) / (K : ℝ)) * ((Real.exp 1 * s) ^ (1 / (K : ℝ))) ^ n := by
    rw [Nat.cast_add, add_div, Real.rpow_add (by positivity),
      ← Real.rpow_natCast ((Real.exp 1 * s) ^ (1 / (K : ℝ))) n, ← Real.rpow_mul (by positivity), one_div_mul_eq_div]
  have hrearr : (C_f * A_f ^ n * Real.Gamma (1 + (n : ℝ) / (K : ℝ))) *
      (C_B * C_g * Real.exp (Real.exp L * s) * (Real.exp 1 * s) ^ (((m + n : ℕ) : ℝ) / (K : ℝ)) /
        Real.Gamma (1 + ((m + n : ℕ) : ℝ) / (K : ℝ))) =
      (C_B * C_g * C_f * Real.exp (Real.exp L * s) * (Real.exp 1 * s) ^ ((m : ℝ) / (K : ℝ))) *
        (Real.Gamma (1 + (n : ℝ) / (K : ℝ)) / Real.Gamma (1 + ((m + n : ℕ) : ℝ) / (K : ℝ))) *
        (A_f * (Real.exp 1 * s) ^ (1 / (K : ℝ))) ^ n := by rw [hpow_split, mul_pow]; ring
  have hpref_nn : 0 ≤ C_B * C_g * C_f * Real.exp (Real.exp L * s) * (Real.exp 1 * s) ^ ((m : ℝ) / (K : ℝ)) := by positivity
  rw [hrearr]
  exact le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hgam_div hpref_nn)
    (pow_le_pow_left₀ (by positivity) hs_small.le n) (by positivity)
    (mul_nonneg hpref_nn (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by positivity)).le))) (le_of_eq (by ring))

private lemma hankelBorel_taylor_summable {K : ℕ} (hK : 0 < K) {r₀ δ L β C_g C_f A_f : ℝ}
    {g f : ℂ → ℂ} {f_coeff : ℕ → ℂ}
    (hL : Real.exp (-L / (K : ℝ)) < r₀) (hβ1 : Real.pi / 2 < β) (hβ2 : β < Real.pi)
    (hβ_Kδ : β < (K : ℝ) * δ) (hC_g : 0 ≤ C_g) (hC_f : 0 < C_f) (hA_f : 0 < A_f)
    (hg_diff : DifferentiableOn ℂ g (openSector 0 r₀ δ)) (hg_bd : ∀ z ∈ openSector 0 r₀ δ, ‖g z‖ ≤ C_g)
    (hf_gev : ∀ z ∈ openSector 0 r₀ δ, ∀ N : ℕ,
      ‖f z - ∑ a ∈ Finset.range N, f_coeff a * z ^ a‖ ≤ C_f * A_f ^ N * Real.Gamma (1 + (N : ℝ) / (K : ℝ)) * ‖z‖ ^ N)
    (m : ℕ) {s : ℝ} (hs_pos : 0 < s) (hs_small : A_f * (Real.exp 1 * s) ^ (1 / (K : ℝ)) < 1 / 2) :
    Summable (fun a : ℕ => f_coeff a * hankelBorel K L β (fun w => w ^ (m + a) * g w) (s : ℂ)) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hβ_pos : 0 < β := lt_trans (half_pos Real.pi_pos) hβ1
  let η : ℝ := min ((β - Real.pi / 2) / 2) ((Real.pi - β) / 2)
  have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
  have hs_mem : (s : ℂ) ∈ openOuterSector 0 η :=
    ⟨by rw [Complex.norm_real, Real.norm_of_nonneg hs_pos.le]; exact hs_pos,
     by rw [Complex.arg_ofReal_of_nonneg hs_pos.le, abs_zero]; exact hη_pos⟩
  let C_B : ℝ := (2 * β * Real.exp 1 + 2 / (-Real.cos (β - η))) / (2 * Real.pi)
  have hC_B : 0 < C_B := by
    have : 0 < -Real.cos (β - η) :=
      neg_pos.mpr (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [min_le_left ((β - Real.pi / 2) / 2) ((Real.pi - β) / 2)])
        (by linarith [min_le_right ((β - Real.pi / 2) / 2) ((Real.pi - β) / 2)]))
    dsimp [C_B]; positivity
  have hf_cb : ∀ a : ℕ, ‖f_coeff a‖ ≤ C_f * A_f ^ a * Real.Gamma (1 + (a : ℝ) / (K : ℝ)) := fun a => by
    have hB : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r₀ → |Complex.arg z| < δ → ∀ N : ℕ,
        ‖z ^ (-(0 : ℤ)) * f z - ∑ n ∈ Finset.range N,
          (HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mk f_coeff)).coeff (0 + (n : ℤ)) * z ^ n‖ ≤
        C_f * A_f ^ N * Real.Gamma (1 + (N : ℝ) / (K : ℝ)) * ‖z‖ ^ N := fun z hz0 hzr hza N => by
      simp only [neg_zero, zpow_zero, one_mul, zero_add, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
      exact hf_gev z ⟨hz0, hzr, hza⟩ N
    have hδ_gt : Real.pi / (2 * (K : ℝ)) < δ := by rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (K : ℝ))]; linarith
    simpa [zero_add, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk] using
      hasSectorGevreyAsymp_coeff_bound hK (lt_trans (Real.exp_pos _) hL) hδ_gt hC_f hA_f hB a
  let M_a : ℝ := C_B * C_g * C_f * Real.exp (Real.exp L * s) *
    (Real.exp 1 * s) ^ ((m : ℝ) / (K : ℝ)) / Real.Gamma (1 + (m : ℝ) / (K : ℝ))
  refine Summable.of_norm_bounded (g := fun a => M_a * (1 / 2 : ℝ) ^ a)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M_a) fun a => ?_
  rw [norm_mul]
  have h2 := hankelBorel_pow_norm_le hK hL hβ1 hβ2 hβ_Kδ hC_g hg_diff hg_bd
    hη_pos (min_le_left _ _) (min_le_right _ _) (m + a) hs_mem
  simp only [Complex.norm_real, Real.norm_of_nonneg hs_pos.le] at h2
  exact le_trans (mul_le_mul (hf_cb a) h2 (norm_nonneg _) (by positivity))
    (taylor_gamma_pow_bound hK hC_B hC_g hC_f hA_f hs_pos hs_small m a)

/-- Taylor resummation identity (paper Section 3.3):
`∑' a, f_a * B_K(w^{m+a} g)(s) = B_K(w^m g f)(s)` for sufficiently small `s > 0`. -/
theorem hankelBorel_taylor_sum {K : ℕ} (hK : 0 < K) {r₀ δ L β C_g C_f A_f : ℝ}
    {g f : ℂ → ℂ} {f_coeff : ℕ → ℂ}
    (hL : Real.exp (-L / (K : ℝ)) < r₀) (hβ1 : Real.pi / 2 < β) (hβ2 : β < Real.pi)
    (hβ_Kδ : β < (K : ℝ) * δ) (hC_g : 0 ≤ C_g) (hC_f : 0 < C_f) (hA_f : 0 < A_f)
    (hg_diff : DifferentiableOn ℂ g (openSector 0 r₀ δ))
    (hg_bd : ∀ z ∈ openSector 0 r₀ δ, ‖g z‖ ≤ C_g)
    (hf_diff : DifferentiableOn ℂ f (openSector 0 r₀ δ))
    (hf_gev : ∀ z ∈ openSector 0 r₀ δ, ∀ N : ℕ,
      ‖f z - ∑ a ∈ Finset.range N, f_coeff a * z ^ a‖ ≤
        C_f * A_f ^ N * Real.Gamma (1 + (N : ℝ) / (K : ℝ)) * ‖z‖ ^ N)
    (m : ℕ) {s : ℝ} (hs_pos : 0 < s) (hs_small : A_f * (Real.exp 1 * s) ^ (1 / (K : ℝ)) < 1 / 2) :
    ∑' a : ℕ, f_coeff a * hankelBorel K L β (fun w => w ^ (m + a) * g w) (s : ℂ) =
      hankelBorel K L β (fun w => w ^ m * g w * f w) (s : ℂ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hβ_pos : 0 < β := lt_trans (half_pos Real.pi_pos) hβ1
  let η : ℝ := min ((β - Real.pi / 2) / 2) ((Real.pi - β) / 2)
  have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
  have hs_mem : (s : ℂ) ∈ openOuterSector 0 η :=
    ⟨by rw [Complex.norm_real, Real.norm_of_nonneg hs_pos.le]; exact hs_pos,
     by rw [Complex.arg_ofReal_of_nonneg hs_pos.le, abs_zero]; exact hη_pos⟩
  let C_B : ℝ := (2 * β * Real.exp 1 + 2 / (-Real.cos (β - η))) / (2 * Real.pi)
  have hC_B : 0 < C_B := by
    have : 0 < -Real.cos (β - η) :=
      neg_pos.mpr (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [min_le_left ((β - Real.pi / 2) / 2) ((Real.pi - β) / 2)])
        (by linarith [min_le_right ((β - Real.pi / 2) / 2) ((Real.pi - β) / 2)]))
    dsimp [C_B]; positivity
  have hrem_tend : Filter.Tendsto (fun N : ℕ =>
      hankelBorel K L β (fun w => w ^ m * g w * f w) (s : ℂ) -
        ∑ a ∈ Finset.range N, f_coeff a * hankelBorel K L β (fun w => w ^ (m + a) * g w) (s : ℂ))
      Filter.atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let M_rem : ℝ := C_B * C_g * C_f * Real.exp (Real.exp L * s) *
      (Real.exp 1 * s) ^ ((m : ℝ) / (K : ℝ)) / Real.Gamma (1 + (m : ℝ) / (K : ℝ))
    have htend_rhs : Filter.Tendsto (fun N : ℕ => M_rem * (1 / 2 : ℝ) ^ N) Filter.atTop (𝓝 0) := by
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul M_rem
      rwa [mul_zero] at h
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) htend_rhs
    let r_N : ℂ → ℂ := fun w => w ^ (-(N : ℤ)) * (f w - ∑ a ∈ Finset.range N, f_coeff a * w ^ a)
    have hrN_diff : DifferentiableOn ℂ r_N (openSector 0 r₀ δ) := fun w hw => by
      have hw_ne : w ≠ 0 := norm_pos_iff.mp hw.1
      have h1 : DifferentiableAt ℂ (fun z : ℂ => z ^ (-(N : ℤ))) w := differentiableAt_zpow.mpr (Or.inl hw_ne)
      have h2 : DifferentiableWithinAt ℂ (fun z => f z - ∑ a ∈ Finset.range N, f_coeff a * z ^ a)
          (openSector 0 r₀ δ) w :=
        (hf_diff w hw).sub (Differentiable.differentiableOn (by fun_prop) w hw)
      exact h1.differentiableWithinAt.mul h2
    have hrN_bd : ∀ w ∈ openSector 0 r₀ δ, ‖r_N w‖ ≤ C_f * A_f ^ N * Real.Gamma (1 + (N : ℝ) / (K : ℝ)) := fun w hw => by
      have hw_pos : 0 < ‖w‖ := hw.1
      dsimp [r_N]
      rw [norm_mul, norm_zpow, zpow_neg, zpow_natCast, inv_mul_le_iff₀ (pow_pos hw_pos N)]
      linarith [hf_gev w hw N]
    have hgr_diff : DifferentiableOn ℂ (fun w => g w * r_N w) (openSector 0 r₀ δ) := hg_diff.mul hrN_diff
    have hgr_bd : ∀ w ∈ openSector 0 r₀ δ,
        ‖g w * r_N w‖ ≤ C_g * (C_f * A_f ^ N * Real.Gamma (1 + (N : ℝ) / (K : ℝ))) := fun w hw => by
      rw [norm_mul]
      exact mul_le_mul (hg_bd w hw) (hrN_bd w hw) (norm_nonneg _) hC_g
    rw [hankelBorel_taylor_rem_eq hK hL hβ1 hβ2 hβ_Kδ hC_g hC_f hg_diff hg_bd hf_diff hf_gev m N hs_pos]
    have hbd := hankelBorel_pow_norm_le hK hL hβ1 hβ2 hβ_Kδ (by positivity) hgr_diff hgr_bd
      hη_pos (min_le_left _ _) (min_le_right _ _) (m + N) hs_mem
    simp only [Complex.norm_real, Real.norm_of_nonneg hs_pos.le] at hbd
    have hrew : C_B * (C_g * (C_f * A_f ^ N * Real.Gamma (1 + (N : ℝ) / (K : ℝ)))) *
        Real.exp (Real.exp L * s) * (Real.exp 1 * s) ^ (((m + N : ℕ) : ℝ) / (K : ℝ)) /
          Real.Gamma (1 + ((m + N : ℕ) : ℝ) / (K : ℝ)) =
        (C_f * A_f ^ N * Real.Gamma (1 + (N : ℝ) / (K : ℝ))) *
          (C_B * C_g * Real.exp (Real.exp L * s) * (Real.exp 1 * s) ^ (((m + N : ℕ) : ℝ) / (K : ℝ)) /
            Real.Gamma (1 + ((m + N : ℕ) : ℝ) / (K : ℝ))) := by ring
    rw [hrew] at hbd
    exact le_trans hbd (taylor_gamma_pow_bound hK hC_B hC_g hC_f hA_f hs_pos hs_small m N)
  have hpart_tend : Filter.Tendsto (fun N : ℕ =>
      ∑ a ∈ Finset.range N, f_coeff a * hankelBorel K L β (fun w => w ^ (m + a) * g w) (s : ℂ))
      Filter.atTop (𝓝 (hankelBorel K L β (fun w => w ^ m * g w * f w) (s : ℂ))) := by
    have hsub := (tendsto_const_nhds (x := hankelBorel K L β (fun w => w ^ m * g w * f w) (s : ℂ))).sub hrem_tend
    simpa using hsub
  have hsum_a := hankelBorel_taylor_summable hK hL hβ1 hβ2 hβ_Kδ hC_g hC_f hA_f hg_diff hg_bd hf_gev m hs_pos hs_small
  exact tendsto_nhds_unique hsum_a.hasSum.tendsto_sum_nat hpart_tend

private lemma tsum_antidiagonal_eq_tsum_tsum {F : ℕ → ℕ → ℂ}
    (hsum : Summable (fun p : ℕ × ℕ => ‖F p.1 p.2‖)) :
    (∑' n : ℕ, (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, F p.1 p.2) = ∑' m : ℕ, ∑' a : ℕ, F a m) ∧
    Summable (fun n : ℕ => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, F p.1 p.2) := by
  have hsum_F : Summable (fun p : ℕ × ℕ => F p.1 p.2) := hsum.of_norm
  let e : (Σ n : ℕ, {p : ℕ × ℕ // p ∈ Finset.HasAntidiagonal.antidiagonal n}) ≃ ℕ × ℕ :=
    { toFun := fun s => s.2.1
      invFun := fun p => ⟨p.1 + p.2, ⟨p, Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl⟩⟩
      left_inv := fun ⟨n, ⟨⟨a, b⟩, hab⟩⟩ => by
        have h : a + b = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        subst h; rfl
      right_inv := fun _ => rfl }
  have hsum_sig : Summable (fun s : Σ n : ℕ, {p : ℕ × ℕ // p ∈ Finset.HasAntidiagonal.antidiagonal n} => F s.2.1.1 s.2.1.2) :=
    (e.summable_iff (f := fun p : ℕ × ℕ => F p.1 p.2)).mpr hsum_F
  have h1 : ∑' p : ℕ × ℕ, F p.1 p.2 = ∑' n : ℕ, (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, F p.1 p.2) := by
    rw [← e.tsum_eq (fun p : ℕ × ℕ => F p.1 p.2)]
    change ∑' s : (n : ℕ) × {p : ℕ × ℕ // p ∈ Finset.HasAntidiagonal.antidiagonal n}, F s.2.1.1 s.2.1.2 = _
    rw [Summable.tsum_sigma' (fun n => (hasSum_fintype _).summable) hsum_sig]
    refine tsum_congr fun n => ?_
    rw [tsum_fintype, Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal n) (fun p => F p.1 p.2)]
  have hsum_swap : Summable (fun p : ℕ × ℕ => F p.2 p.1) :=
    ((Equiv.prodComm ℕ ℕ).summable_iff (f := fun p : ℕ × ℕ => F p.1 p.2)).mpr hsum_F
  have h2 : ∑' p : ℕ × ℕ, F p.1 p.2 = ∑' m : ℕ, ∑' a : ℕ, F a m := by
    rw [← (Equiv.prodComm ℕ ℕ).tsum_eq (fun p : ℕ × ℕ => F p.1 p.2)]
    exact hsum_swap.tsum_prod' fun m =>
      (hsum.comp_injective (show Function.Injective (fun a : ℕ => (a, m)) from fun _ _ h => congrArg Prod.fst h)).of_norm
  have hhas := hsum_sig.hasSum.sigma fun n => (hasSum_fintype _ : HasSum
    (fun p : {p : ℕ × ℕ // p ∈ Finset.HasAntidiagonal.antidiagonal n} => F p.1.1 p.1.2) _)
  exact ⟨h1.symm.trans h2, hhas.summable.congr fun n =>
    Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal n) (fun p => F p.1 p.2)⟩

private lemma gevrey_powerSeries_mul_bound {K : ℕ} (hK : 0 < K) {C₁ A₁ C₂ A₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hA₁ : 0 < A₁) (hC₂ : 0 ≤ C₂) (hA₂ : 0 < A₂) {p q : PowerSeries ℂ}
    (hp : ∀ n : ℕ, ‖PowerSeries.coeff n p‖ ≤ C₁ * A₁ ^ n * Real.Gamma (1 + (n : ℝ) / (K : ℝ)))
    (hq : ∀ n : ℕ, ‖PowerSeries.coeff n q‖ ≤ C₂ * A₂ ^ n * Real.Gamma (1 + (n : ℝ) / (K : ℝ)))
    (n : ℕ) :
    ‖PowerSeries.coeff n (p * q)‖ ≤
      (C₁ * C₂) * (2 * max A₁ A₂) ^ n * Real.Gamma (1 + (n : ℝ) / (K : ℝ)) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  rw [PowerSeries.coeff_mul]
  refine le_trans (norm_sum_le _ _) ?_
  have hterm : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal n,
      ‖PowerSeries.coeff x.1 p * PowerSeries.coeff x.2 q‖ ≤
        C₁ * C₂ * (max A₁ A₂) ^ n * Real.Gamma (1 + (n : ℝ) / (K : ℝ)) := fun x hx => by
    have hsum : x.1 + x.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [norm_mul]
    have hmul := mul_le_mul (hp x.1) (hq x.2) (norm_nonneg _) (by positivity)
    have hgam := gamma_one_add_mul_le (div_nonneg (Nat.cast_nonneg x.1) hK_pos.le)
      (div_nonneg (Nat.cast_nonneg x.2) hK_pos.le)
    rw [← add_div, ← Nat.cast_add, hsum] at hgam
    have hApow : A₁ ^ x.1 * A₂ ^ x.2 ≤ (max A₁ A₂) ^ n := by
      calc A₁ ^ x.1 * A₂ ^ x.2 ≤ (max A₁ A₂) ^ x.1 * (max A₁ A₂) ^ x.2 :=
            mul_le_mul (pow_le_pow_left₀ hA₁.le (le_max_left _ _) _) (pow_le_pow_left₀ hA₂.le (le_max_right _ _) _)
              (by positivity) (by positivity)
        _ = (max A₁ A₂) ^ n := by rw [← pow_add, hsum]
    have hcomb := mul_le_mul hApow hgam (by positivity) (by positivity)
    have hcomb2 := mul_le_mul_of_nonneg_left hcomb (mul_nonneg hC₁ hC₂)
    linarith [hmul, hcomb2]
  have hsum_le := Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
  have hcard_le : (Finset.HasAntidiagonal.antidiagonal n).card ≤ n + 1 := by
    have hle := Finset.card_le_card_of_injOn (f := Prod.fst) (s := Finset.HasAntidiagonal.antidiagonal n)
      (t := Finset.range (n + 1))
      (fun x hx => Finset.mem_range.mpr (by have := (Finset.HasAntidiagonal.mem_antidiagonal (n := n)).mp hx; omega))
      (fun x hx y hy hxy => Prod.ext hxy (by
        have h1 := (Finset.HasAntidiagonal.mem_antidiagonal (n := n)).mp hx
        have h2 := (Finset.HasAntidiagonal.mem_antidiagonal (n := n)).mp hy; omega))
    rw [Finset.card_range] at hle; exact hle
  have hcard_nat : (Finset.HasAntidiagonal.antidiagonal n).card ≤ 2 ^ n :=
    le_trans hcard_le (Nat.succ_le_of_lt Nat.lt_two_pow_self)
  have hcard_r : ((Finset.HasAntidiagonal.antidiagonal n).card : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast hcard_nat
  have hstep := mul_le_mul_of_nonneg_right hcard_r
    (show 0 ≤ C₁ * C₂ * (max A₁ A₂) ^ n * Real.Gamma (1 + (n : ℝ) / (K : ℝ)) by positivity)
  rw [mul_pow]; linarith

private lemma gevrey_powerSeries_finset_prod_bound {ι : Type*} {K : ℕ} (hK : 0 < K) (s : Finset ι)
    (P : ι → PowerSeries ℂ)
    (hP : ∀ i ∈ s, ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ n : ℕ,
      ‖PowerSeries.coeff n (P i)‖ ≤ C * A ^ n * Real.Gamma (1 + (n : ℝ) / (K : ℝ))) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ n : ℕ,
      ‖PowerSeries.coeff n (∏ i ∈ s, P i)‖ ≤ C * A ^ n * Real.Gamma (1 + (n : ℝ) / (K : ℝ)) := by
  induction s using Finset.induction with
  | empty =>
    refine ⟨1, 1, zero_lt_one, zero_lt_one, fun n => ?_⟩
    cases n with
    | zero => simp
    | succ n =>
      simp only [Finset.prod_empty, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte, norm_zero]
      exact mul_nonneg (by positivity) (Real.Gamma_pos_of_pos (by positivity)).le
  | insert a s ha ih =>
    obtain ⟨C₁, A₁, hC₁, hA₁, h1⟩ := hP a (Finset.mem_insert_self a s)
    obtain ⟨C₂, A₂, hC₂, hA₂, h2⟩ := ih fun i hi => hP i (Finset.mem_insert_of_mem hi)
    refine ⟨C₁ * C₂, 2 * max A₁ A₂, mul_pos hC₁ hC₂, by positivity, fun n => ?_⟩
    rw [Finset.prod_insert ha]
    exact gevrey_powerSeries_mul_bound hK hC₁.le hA₁ hC₂.le hA₂ h1 h2 n

/-- Double-sum absolute summability for Taylor resummation at level `K`. -/
private lemma multisummation_double_summable {K : ℕ} (hK : 0 < K)
    {r₀ δ L β C_G C_a A_a C_b A_b t : ℝ} {G_fn : ℂ → ℂ} {a_c b_c : ℕ → ℂ}
    (hL : Real.exp (-L / (K : ℝ)) < r₀) (hβ1 : Real.pi / 2 < β) (hβ2 : β < Real.pi)
    (hβ_Kδ : β < (K : ℝ) * δ) (hCG : 0 ≤ C_G) (hCa : 0 ≤ C_a) (hAa : 0 < A_a)
    (hCb : 0 ≤ C_b) (hAb : 0 < A_b)
    (hG_diff : DifferentiableOn ℂ G_fn (openSector 0 r₀ δ))
    (hG_bd : ∀ w ∈ openSector 0 r₀ δ, ‖G_fn w‖ ≤ C_G)
    (ha_bd : ∀ n : ℕ, ‖a_c n‖ ≤ C_a * A_a ^ n * Real.Gamma (1 + (n : ℝ) / (K : ℝ)))
    (hb_bd : ∀ n : ℕ, ‖b_c n‖ ≤ C_b * A_b ^ n * Real.Gamma (1 + (n : ℝ) / (K : ℝ)))
    (ht0 : 0 < t)
    (ht_a : A_a * (Real.exp 1 * t) ^ (1 / (K : ℝ)) < 1 / 2)
    (ht_b : A_b * (Real.exp 1 * t) ^ (1 / (K : ℝ)) < 1 / 2) :
    Summable (fun p : ℕ × ℕ =>
      ‖(a_c p.1 * b_c p.2) * hankelBorel K L β (fun w => w ^ (p.2 + p.1) * G_fn w) (t : ℂ)‖) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hβ_pos : 0 < β := lt_trans (half_pos Real.pi_pos) hβ1
  let η : ℝ := min ((β - Real.pi / 2) / 2) ((Real.pi - β) / 2)
  have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
  have ht_mem : (t : ℂ) ∈ openOuterSector 0 η :=
    ⟨by rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]; exact ht0,
     by rw [Complex.arg_ofReal_of_nonneg ht0.le, abs_zero]; exact hη_pos⟩
  let C_B : ℝ := (2 * β * Real.exp 1 + 2 / (-Real.cos (β - η))) / (2 * Real.pi)
  have hC_B : 0 < C_B := by
    have : 0 < -Real.cos (β - η) :=
      neg_pos.mpr (Real.cos_neg_of_pi_div_two_lt_of_lt
        (by linarith [min_le_left ((β - Real.pi / 2) / 2) ((Real.pi - β) / 2)])
        (by linarith [hβ2, hη_pos, Real.pi_pos]))
    dsimp [C_B]; positivity
  let M_dbl : ℝ := C_a * C_b * C_B * C_G * Real.exp (Real.exp L * t)
  have hsum_geom : Summable (fun p : ℕ × ℕ => M_dbl * ((1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2)) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_of_nonneg
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
      (fun _ => by positivity) (fun _ => by positivity)).mul_left M_dbl
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hsum_geom
  rw [norm_mul, norm_mul]
  have h1 := ha_bd p.1
  have h2 := hb_bd p.2
  have h3 := hankelBorel_pow_norm_le hK hL hβ1 hβ2 hβ_Kδ hCG hG_diff hG_bd
    hη_pos (min_le_left _ _) (min_le_right _ _) (p.2 + p.1) ht_mem
  simp only [Complex.norm_real, Real.norm_of_nonneg ht0.le] at h3
  have hgam := gamma_one_add_mul_le (div_nonneg (Nat.cast_nonneg p.2) hK_pos.le)
    (div_nonneg (Nat.cast_nonneg p.1) hK_pos.le)
  rw [← add_div, ← Nat.cast_add] at hgam
  have hgam_div : Real.Gamma (1 + (p.1 : ℝ) / (K : ℝ)) * Real.Gamma (1 + (p.2 : ℝ) / (K : ℝ)) /
      Real.Gamma (1 + ((p.2 + p.1 : ℕ) : ℝ) / (K : ℝ)) ≤ 1 := by
    rw [div_le_one (Real.Gamma_pos_of_pos (by positivity))]; linarith
  have hpow : (Real.exp 1 * t) ^ (((p.2 + p.1 : ℕ) : ℝ) / (K : ℝ)) =
      ((Real.exp 1 * t) ^ (1 / (K : ℝ))) ^ p.1 * ((Real.exp 1 * t) ^ (1 / (K : ℝ))) ^ p.2 := by
    rw [Nat.cast_add, add_div, Real.rpow_add (by positivity),
      ← Real.rpow_natCast ((Real.exp 1 * t) ^ (1 / (K : ℝ))) p.1,
      ← Real.rpow_natCast ((Real.exp 1 * t) ^ (1 / (K : ℝ))) p.2,
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
      one_div_mul_eq_div, one_div_mul_eq_div, mul_comm]
  have hmul := mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) h3 (norm_nonneg _) (by positivity)
  have hrearr : C_a * A_a ^ p.1 * Real.Gamma (1 + (p.1 : ℝ) / (K : ℝ)) *
      (C_b * A_b ^ p.2 * Real.Gamma (1 + (p.2 : ℝ) / (K : ℝ))) *
      (C_B * C_G * Real.exp (Real.exp L * t) * (Real.exp 1 * t) ^ (((p.2 + p.1 : ℕ) : ℝ) / (K : ℝ)) /
        Real.Gamma (1 + ((p.2 + p.1 : ℕ) : ℝ) / (K : ℝ))) =
      M_dbl * (Real.Gamma (1 + (p.1 : ℝ) / (K : ℝ)) * Real.Gamma (1 + (p.2 : ℝ) / (K : ℝ)) /
        Real.Gamma (1 + ((p.2 + p.1 : ℕ) : ℝ) / (K : ℝ))) *
        ((A_a * (Real.exp 1 * t) ^ (1 / (K : ℝ))) ^ p.1 *
         (A_b * (Real.exp 1 * t) ^ (1 / (K : ℝ))) ^ p.2) := by
    dsimp [M_dbl]; rw [hpow, mul_pow, mul_pow]; ring
  rw [hrearr] at hmul
  have hprod_half := mul_le_mul (pow_le_pow_left₀ (by positivity) ht_a.le p.1)
    (pow_le_pow_left₀ (by positivity) ht_b.le p.2) (by positivity) (by positivity)
  have hM_nn : 0 ≤ M_dbl := by dsimp [M_dbl]; positivity
  have hstep := mul_le_mul (mul_le_mul_of_nonneg_left hgam_div hM_nn)
    hprod_half (by positivity) (mul_nonneg hM_nn zero_le_one)
  rw [mul_one] at hstep
  exact le_trans hmul hstep

/-- Taylor recombination helper unifying both the base stage (`j = 0`) and induction step (`j → j + 1`). -/
private lemma multisummation_taylor_recombine {K : ℕ} (hK : 0 < K)
    {r₀ δ L β C_G C_f A_f C_c A_c t : ℝ} {G_fn f_fn : ℂ → ℂ} {f_c : ℕ → ℂ} {Q : PowerSeries ℂ}
    (hL : Real.exp (-L / (K : ℝ)) < r₀) (hβ1 : Real.pi / 2 < β) (hβ2 : β < Real.pi)
    (hβ_Kδ : β < (K : ℝ) * δ) (hCG : 0 ≤ C_G) (hCf : 0 < C_f) (hAf : 0 < A_f)
    (hCc : 0 ≤ C_c) (hAc : 0 < A_c)
    (hG_diff : DifferentiableOn ℂ G_fn (openSector 0 r₀ δ))
    (hG_bd : ∀ w ∈ openSector 0 r₀ δ, ‖G_fn w‖ ≤ C_G)
    (hf_diff : DifferentiableOn ℂ f_fn (openSector 0 r₀ δ))
    (hf_gev : ∀ z ∈ openSector 0 r₀ δ, ∀ N : ℕ,
      ‖f_fn z - ∑ a ∈ Finset.range N, f_c a * z ^ a‖ ≤
        C_f * A_f ^ N * Real.Gamma (1 + (N : ℝ) / (K : ℝ)) * ‖z‖ ^ N)
    (hf_cb : ∀ n : ℕ, ‖f_c n‖ ≤ C_f * A_f ^ n * Real.Gamma (1 + (n : ℝ) / (K : ℝ)))
    (hQ_bd : ∀ n : ℕ, ‖PowerSeries.coeff n Q‖ ≤ C_c * A_c ^ n * Real.Gamma (1 + (n : ℝ) / (K : ℝ)))
    (ht0 : 0 < t)
    (ht_f : A_f * (Real.exp 1 * t) ^ (1 / (K : ℝ)) < 1 / 2)
    (ht_Q : A_c * (Real.exp 1 * t) ^ (1 / (K : ℝ)) < 1 / 2) :
    (∑' n : ℕ, PowerSeries.coeff n Q * hankelBorel K L β (fun w => w ^ n * (G_fn w * f_fn w)) (t : ℂ) =
      ∑' n : ℕ, PowerSeries.coeff n (PowerSeries.mk f_c * Q) *
        hankelBorel K L β (fun w => w ^ n * G_fn w) (t : ℂ)) ∧
    Summable (fun n : ℕ => PowerSeries.coeff n (PowerSeries.mk f_c * Q) *
      hankelBorel K L β (fun w => w ^ n * G_fn w) (t : ℂ)) := by
  have hdouble : Summable (fun p : ℕ × ℕ =>
      ‖(f_c p.1 * PowerSeries.coeff p.2 Q) * hankelBorel K L β (fun w => w ^ (p.2 + p.1) * G_fn w) (t : ℂ)‖) :=
    multisummation_double_summable hK hL hβ1 hβ2 hβ_Kδ hCG hCf.le hAf hCc hAc
      hG_diff hG_bd hf_cb (b_c := fun n => PowerSeries.coeff n Q) hQ_bd ht0 ht_f ht_Q
  have hinner : ∀ n : ℕ,
      PowerSeries.coeff n Q * hankelBorel K L β (fun w => w ^ n * (G_fn w * f_fn w)) (t : ℂ) =
        ∑' a_idx : ℕ, (f_c a_idx * PowerSeries.coeff n Q) *
          hankelBorel K L β (fun w => w ^ (n + a_idx) * G_fn w) (t : ℂ) := fun n => by
    have htay := hankelBorel_taylor_sum hK hL hβ1 hβ2 hβ_Kδ hCG hCf hAf hG_diff hG_bd hf_diff hf_gev n ht0 ht_f
    have hmul_eq : (fun w => w ^ n * (G_fn w * f_fn w)) = (fun w => w ^ n * G_fn w * f_fn w) :=
      funext fun w => by ring
    rw [hmul_eq, ← htay, ← tsum_mul_left]
    exact tsum_congr fun a_idx => by ring
  have hanti_eq : ∀ n : ℕ,
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (f_c p.1 * PowerSeries.coeff p.2 Q) *
        hankelBorel K L β (fun w => w ^ (p.2 + p.1) * G_fn w) (t : ℂ)) =
        PowerSeries.coeff n (PowerSeries.mk f_c * Q) * hankelBorel K L β (fun w => w ^ n * G_fn w) (t : ℂ) := fun n => by
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpn : p.2 + p.1 = n := by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp; omega
    rw [PowerSeries.coeff_mk, hpn]
  have hanti_res := tsum_antidiagonal_eq_tsum_tsum
    (F := fun a_idx n => (f_c a_idx * PowerSeries.coeff n Q) *
      hankelBorel K L β (fun w => w ^ (n + a_idx) * G_fn w) (t : ℂ)) hdouble
  refine ⟨?_, hanti_res.2.congr hanti_eq⟩
  calc ∑' n : ℕ, PowerSeries.coeff n Q * hankelBorel K L β (fun w => w ^ n * (G_fn w * f_fn w)) (t : ℂ)
      = ∑' n : ℕ, ∑' a_idx : ℕ, (f_c a_idx * PowerSeries.coeff n Q) *
          hankelBorel K L β (fun w => w ^ (n + a_idx) * G_fn w) (t : ℂ) := tsum_congr hinner
    _ = ∑' n : ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (f_c p.1 * PowerSeries.coeff p.2 Q) *
          hankelBorel K L β (fun w => w ^ (p.2 + p.1) * G_fn w) (t : ℂ) := hanti_res.1.symm
    _ = ∑' n : ℕ, PowerSeries.coeff n (PowerSeries.mk f_c * Q) * hankelBorel K L β (fun w => w ^ n * G_fn w) (t : ℂ) :=
        tsum_congr hanti_eq

/-- Acceleration-step integral swap helper for `multisummation_uniqueness_zero_order`. -/
private lemma multisummation_stage_step_accel {m k_j k_j1 : ℕ} (hkj : 0 < k_j) (hk_lt : k_j < k_j1)
    {r₀ δ_j L₀ β_j β_j1 C_G M_7 C_7 C_K c_K s : ℝ}
    {G_j : Fin m → ℂ → ℂ} {c_j : Fin m → ℕ → ℂ}
    (hL0_j : Real.exp (-L₀ / (k_j : ℝ)) < r₀) (hL0_j1 : Real.exp (-L₀ / (k_j1 : ℝ)) < r₀)
    (hβj1 : Real.pi / 2 < β_j) (hβj2 : β_j < Real.pi) (hβj_δ : β_j < (k_j : ℝ) * δ_j)
    (hβ11 : Real.pi / 2 < β_j1) (hβ12 : β_j1 < Real.pi) (hβ1_δ : β_j1 < (k_j1 : ℝ) * δ_j)
    (hαβ : ((k_j : ℝ) / (k_j1 : ℝ)) * β_j1 < Real.pi / 2)
    (hCG : 0 ≤ C_G) (hM7 : 0 < M_7) (hC7 : 0 < C_7) (hCK : 0 < C_K) (hcK : 0 < c_K)
    (hGj_diff : ∀ i : Fin m, DifferentiableOn ℂ (G_j i) (openSector 0 r₀ δ_j))
    (hGj_bd : ∀ i : Fin m, ∀ w ∈ openSector 0 r₀ δ_j, ‖G_j i w‖ ≤ C_G)
    (hPhi_diff : ∀ i : Fin m, DifferentiableOn ℂ (fun t => ∑' n : ℕ, c_j i n *
      hankelBorel k_j L₀ β_j (fun w => w ^ n * G_j i w) t)
      (openOuterSector 0 (min ((β_j - Real.pi / 2) / 2) ((Real.pi - β_j) / 2))))
    (hbd7 : ∀ i : Fin m, ∀ t : ℝ, 0 < t → ∀ n : ℕ,
      ‖c_j i n * hankelBorel k_j L₀ β_j (fun w => w ^ n * G_j i w) (t : ℂ)‖ ≤
        M_7 * Real.exp (C_7 * (1 + t ^ (1 / (1 - (k_j : ℝ) / (k_j1 : ℝ))))) * (1 / 2 : ℝ) ^ n)
    (hK_bd : ∀ (L s' t : ℝ), 0 < s' → 0 < t →
      ‖accelKernel ((k_j : ℝ) / (k_j1 : ℝ)) L β_j1 s' t‖ ≤
        C_K * s' ^ (-((k_j : ℝ) / (k_j1 : ℝ))) *
          Real.exp (-c_K * (t / s' ^ ((k_j : ℝ) / (k_j1 : ℝ))) ^ (1 / (1 - (k_j : ℝ) / (k_j1 : ℝ)))))
    (hzero_j : ∀ t : ℝ, 0 < t →
      ∑ i : Fin m, ∑' n : ℕ, c_j i n * hankelBorel k_j L₀ β_j (fun w => w ^ n * G_j i w) (t : ℂ) = 0)
    (hs0 : 0 < s) (hs_c1 : s < (c_K / (C_7 + 1)) ^ ((1 - (k_j : ℝ) / (k_j1 : ℝ)) / ((k_j : ℝ) / (k_j1 : ℝ)))) :
    ∑ i : Fin m, ∑' n : ℕ, c_j i n * hankelBorel k_j1 L₀ β_j1 (fun w => w ^ n * G_j i w) (s : ℂ) = 0 := by
  have hkj_pos : (0 : ℝ) < (k_j : ℝ) := by exact_mod_cast hkj
  have hkj1_pos : (0 : ℝ) < (k_j1 : ℝ) := by exact_mod_cast (lt_trans hkj hk_lt)
  let α : ℝ := (k_j : ℝ) / (k_j1 : ℝ)
  have hα0 : 0 < α := div_pos hkj_pos hkj1_pos
  have hα1 : α < 1 := (div_lt_one hkj1_pos).mpr (by exact_mod_cast hk_lt)
  have h1α : 0 < 1 - α := by linarith
  let η_j : ℝ := min ((β_j - Real.pi / 2) / 2) ((Real.pi - β_j) / 2)
  have hηj_pos : 0 < η_j := lt_min (by linarith) (by linarith)
  let η1 : ℝ := min ((β_j1 - Real.pi / 2) / 2) ((Real.pi - β_j1) / 2)
  have hη1_pos : 0 < η1 := lt_min (by linarith) (by linarith)
  have hcos_αβ : 0 < Real.cos (α * β_j1) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, hα0, hβ11], hαβ⟩
  let L_K : ℝ := max L₀ (Real.log ((Real.exp L₀ + 1) / Real.cos (α * β_j1)) / α)
  have hLK_ge : L₀ ≤ L_K := le_max_left _ _
  have hLK_r₀ : Real.exp (-L_K / (k_j1 : ℝ)) < r₀ :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hLK_ge) hkj1_pos.le)) hL0_j1
  have hLK_dom : Real.exp L₀ + 1 ≤ Real.exp (α * L_K) * Real.cos (α * β_j1) := by
    have h1 : Real.log ((Real.exp L₀ + 1) / Real.cos (α * β_j1)) / α ≤ L_K := le_max_right _ _
    have h2 : Real.log ((Real.exp L₀ + 1) / Real.cos (α * β_j1)) ≤ α * L_K := by
      have := mul_le_mul_of_nonneg_left h1 hα0.le
      rwa [mul_div_cancel₀ _ hα0.ne'] at this
    have h3 := Real.exp_le_exp.mpr h2
    rw [Real.exp_log (div_pos (by positivity) hcos_αβ)] at h3
    exact (div_le_iff₀ hcos_αβ).mp h3
  have hcK_dom : C_7 + 1 ≤ c_K * s ^ (-(α / (1 - α))) := by
    have h1 : s ^ (α / (1 - α)) < c_K / (C_7 + 1) := by
      have := Real.rpow_lt_rpow hs0.le hs_c1 (div_pos hα0 h1α)
      rwa [← Real.rpow_mul (div_pos hcK (by linarith)).le,
        show ((1 - α) / α) * (α / (1 - α)) = 1 by
          rw [div_mul_div_comm, mul_comm (1 - α), div_self (mul_ne_zero hα0.ne' h1α.ne')], Real.rpow_one] at this
    rw [Real.rpow_neg hs0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hs0 _)]
    have := (lt_div_iff₀ (by linarith : 0 < C_7 + 1)).mp h1
    linarith
  have hK_exp_dom : ∀ t : ℝ, 0 < t →
      ‖accelKernel α L_K β_j1 s t‖ * Real.exp (C_7 * (1 + t ^ (1 / (1 - α)))) ≤
        (C_K * s ^ (-α) * Real.exp (C_7 + 1)) * Real.exp (-t) := fun t ht => by
    have hk_t := hK_bd L_K s t hs0 ht
    have hpow_t : (t / s ^ α) ^ (1 / (1 - α)) = s ^ (-(α / (1 - α))) * t ^ (1 / (1 - α)) := by
      rw [Real.div_rpow ht.le (Real.rpow_pos_of_pos hs0 α).le, ← Real.rpow_mul hs0.le,
        div_eq_mul_inv, ← Real.rpow_neg hs0.le, mul_comm, mul_one_div]
    have h1 : -c_K * (t / s ^ α) ^ (1 / (1 - α)) + C_7 * (1 + t ^ (1 / (1 - α))) ≤ (C_7 + 1) - t := by
      rw [hpow_t]
      have hge_t : t ≤ 1 + t ^ (1 / (1 - α)) := by
        by_cases ht1 : t ≤ 1
        · linarith [Real.rpow_nonneg ht.le (1 / (1 - α))]
        · have h1le : 1 ≤ t := le_of_not_ge ht1
          have hexp : 1 ≤ 1 / (1 - α) := (one_le_div h1α).mpr (by linarith)
          have := Real.rpow_le_rpow_of_exponent_le h1le hexp
          rw [Real.rpow_one] at this; linarith
      have hmul_c := mul_le_mul_of_nonneg_right hcK_dom (Real.rpow_nonneg ht.le (1 / (1 - α)))
      linarith
    have h2 := mul_le_mul_of_nonneg_right hk_t (Real.exp_pos (C_7 * (1 + t ^ (1 / (1 - α))))).le
    have h3 : C_K * s ^ (-α) * Real.exp (-c_K * (t / s ^ α) ^ (1 / (1 - α))) *
        Real.exp (C_7 * (1 + t ^ (1 / (1 - α)))) ≤ (C_K * s ^ (-α) * Real.exp (C_7 + 1)) * Real.exp (-t) := by
      rw [mul_assoc (C_K * s ^ (-α)), ← Real.exp_add]
      calc C_K * s ^ (-α) * Real.exp (-c_K * (t / s ^ α) ^ (1 / (1 - α)) + C_7 * (1 + t ^ (1 / (1 - α))))
          ≤ C_K * s ^ (-α) * Real.exp ((C_7 + 1) - t) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) (by positivity)
        _ = (C_K * s ^ (-α) * Real.exp (C_7 + 1)) * Real.exp (-t) := by rw [sub_eq_add_neg, Real.exp_add]; ring
    exact le_trans h2 h3
  have hK_cont : ContinuousOn (fun t : ℝ => accelKernel α L_K β_j1 s t) (Set.Ioi 0) :=
    accelKernel_continuousOn_t hα0 hβ11 hβ12 hαβ hs0
  have hterm_pt_bd : ∀ (i : Fin m) (n : ℕ) (t : ℝ), 0 < t →
      ‖accelKernel α L_K β_j1 s t * (c_j i n * hankelBorel k_j L₀ β_j (fun w => w ^ n * G_j i w) (t : ℂ))‖ ≤
        (M_7 * (C_K * s ^ (-α) * Real.exp (C_7 + 1)) * (1 / 2 : ℝ) ^ n) * Real.exp (-t) := fun i n t ht => by
    rw [norm_mul]
    have h1 := mul_le_mul_of_nonneg_left (hbd7 i t ht n) (norm_nonneg (accelKernel α L_K β_j1 s t))
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hK_exp_dom t ht) hM7.le)
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n)
    calc ‖accelKernel α L_K β_j1 s t‖ * ‖c_j i n * hankelBorel k_j L₀ β_j (fun w => w ^ n * G_j i w) (t : ℂ)‖
        ≤ ‖accelKernel α L_K β_j1 s t‖ * (M_7 * Real.exp (C_7 * (1 + t ^ (1 / (1 - α)))) * (1 / 2 : ℝ) ^ n) := h1
      _ = M_7 * (‖accelKernel α L_K β_j1 s t‖ * Real.exp (C_7 * (1 + t ^ (1 / (1 - α))))) * (1 / 2 : ℝ) ^ n := by ring
      _ ≤ M_7 * ((C_K * s ^ (-α) * Real.exp (C_7 + 1)) * Real.exp (-t)) * (1 / 2 : ℝ) ^ n := h2
      _ = (M_7 * (C_K * s ^ (-α) * Real.exp (C_7 + 1)) * (1 / 2 : ℝ) ^ n) * Real.exp (-t) := by ring
  have hterm_int : ∀ (i : Fin m) (n : ℕ),
      IntegrableOn (fun t : ℝ => accelKernel α L_K β_j1 s t *
        (c_j i n * hankelBorel k_j L₀ β_j (fun w => w ^ n * G_j i w) (t : ℂ))) (Set.Ioi 0) := fun i n => by
    have hB_cont_n : ContinuousOn (fun t : ℝ => hankelBorel k_j L₀ β_j (fun w => w ^ n * G_j i w) (t : ℂ)) (Set.Ioi 0) :=
      fun t ht => by
        have ht_mem : (t : ℂ) ∈ openOuterSector 0 η_j :=
          ⟨by rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht)]; exact ht,
           by rw [Complex.arg_ofReal_of_nonneg (le_of_lt ht), abs_zero]; exact hηj_pos⟩
        obtain ⟨_, hD, _⟩ := hankelBorel_hasDerivAt_and_bound hkj hL0_j hβj1 hβj2 hβj_δ hCG
          (hGj_diff i) (hGj_bd i) hηj_pos (min_le_left _ _) (min_le_right _ _) n ht_mem
        exact (hD.continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
    have hdom : IntegrableOn (fun t : ℝ =>
        (M_7 * (C_K * s ^ (-α) * Real.exp (C_7 + 1)) * (1 / 2 : ℝ) ^ n) * Real.exp (-t)) (Set.Ioi 0) :=
      (integrableOn_exp_neg_Ioi 0).const_mul _
    refine hdom.mono' ((hK_cont.mul (continuousOn_const.mul hB_cont_n)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hterm_pt_bd i n t ht
  have hsum_int_norm : ∀ i : Fin m, Summable (fun n : ℕ => ∫ t : ℝ in Set.Ioi (0 : ℝ),
      ‖accelKernel α L_K β_j1 s t * (c_j i n * hankelBorel k_j L₀ β_j (fun w => w ^ n * G_j i w) (t : ℂ))‖) := fun i => by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
        (M_7 * (C_K * s ^ (-α) * Real.exp (C_7 + 1))))
    have hdom : IntegrableOn (fun t : ℝ =>
        (M_7 * (C_K * s ^ (-α) * Real.exp (C_7 + 1)) * (1 / 2 : ℝ) ^ n) * Real.exp (-t)) (Set.Ioi 0) :=
      (integrableOn_exp_neg_Ioi 0).const_mul _
    have hle := setIntegral_mono_on (hterm_int i n).norm hdom measurableSet_Ioi fun t ht => hterm_pt_bd i n t ht
    rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one] at hle; exact hle
  have h0 : ∫ t : ℝ in Set.Ioi (0 : ℝ), accelKernel α L_K β_j1 s t *
      (∑ i : Fin m, ∑' n : ℕ, c_j i n * hankelBorel k_j L₀ β_j (fun w => w ^ n * G_j i w) (t : ℂ)) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun t ht => by rw [hzero_j t ht, mul_zero]
  have hswap_i : ∫ t : ℝ in Set.Ioi (0 : ℝ), accelKernel α L_K β_j1 s t *
      (∑ i : Fin m, ∑' n : ℕ, c_j i n * hankelBorel k_j L₀ β_j (fun w => w ^ n * G_j i w) (t : ℂ)) =
      ∑ i : Fin m, ∫ t : ℝ in Set.Ioi (0 : ℝ), ∑' n : ℕ, accelKernel α L_K β_j1 s t *
        (c_j i n * hankelBorel k_j L₀ β_j (fun w => w ^ n * G_j i w) (t : ℂ)) := by
    have hrew : ∀ t : ℝ, accelKernel α L_K β_j1 s t *
        (∑ i : Fin m, ∑' n : ℕ, c_j i n * hankelBorel k_j L₀ β_j (fun w => w ^ n * G_j i w) (t : ℂ)) =
        ∑ i : Fin m, ∑' n : ℕ, accelKernel α L_K β_j1 s t *
          (c_j i n * hankelBorel k_j L₀ β_j (fun w => w ^ n * G_j i w) (t : ℂ)) := fun t => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => (tsum_mul_left).symm
    simp_rw [hrew]
    refine integral_finset_sum_aux Finset.univ fun i _ => ?_
    have hdom_i : IntegrableOn (fun t : ℝ =>
        (2 * M_7 * (C_K * s ^ (-α) * Real.exp (C_7 + 1))) * Real.exp (-t)) (Set.Ioi 0) :=
      (integrableOn_exp_neg_Ioi 0).const_mul _
    have hmeas_i : AEStronglyMeasurable (fun t : ℝ => ∑' n : ℕ, accelKernel α L_K β_j1 s t *
        (c_j i n * hankelBorel k_j L₀ β_j (fun w => w ^ n * G_j i w) (t : ℂ))) (volume.restrict (Set.Ioi 0)) := by
      have hcont_i : ContinuousOn (fun t : ℝ => accelKernel α L_K β_j1 s t *
          ∑' n : ℕ, c_j i n * hankelBorel k_j L₀ β_j (fun w => w ^ n * G_j i w) (t : ℂ)) (Set.Ioi 0) :=
        hK_cont.mul ((hPhi_diff i).continuousOn.comp Complex.continuous_ofReal.continuousOn fun t ht =>
          ⟨by rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht)]; exact ht,
           by rw [Complex.arg_ofReal_of_nonneg (le_of_lt ht), abs_zero]; exact hηj_pos⟩)
      have hfun_eq : (fun t : ℝ => ∑' n : ℕ, accelKernel α L_K β_j1 s t *
          (c_j i n * hankelBorel k_j L₀ β_j (fun w => w ^ n * G_j i w) (t : ℂ))) =
          (fun t : ℝ => accelKernel α L_K β_j1 s t *
            ∑' n : ℕ, c_j i n * hankelBorel k_j L₀ β_j (fun w => w ^ n * G_j i w) (t : ℂ)) := by
        ext t; exact tsum_mul_left
      rw [hfun_eq]
      exact hcont_i.aestronglyMeasurable measurableSet_Ioi
    refine hdom_i.mono' hmeas_i ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hsum_t : Summable (fun n : ℕ => M_7 * Real.exp (C_7 * (1 + t ^ (1 / (1 - α)))) * (1 / 2 : ℝ) ^ n) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have h1 : ‖∑' n : ℕ, accelKernel α L_K β_j1 s t *
        (c_j i n * hankelBorel k_j L₀ β_j (fun w => w ^ n * G_j i w) (t : ℂ))‖ ≤
        ‖accelKernel α L_K β_j1 s t‖ * (M_7 * Real.exp (C_7 * (1 + t ^ (1 / (1 - α)))) * 2) := by
      rw [tsum_mul_left, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hsum_norm : Summable (fun n : ℕ =>
          ‖c_j i n * hankelBorel k_j L₀ β_j (fun w => w ^ n * G_j i w) (t : ℂ)‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hbd7 i t ht n) hsum_t
      have htsum_le := norm_tsum_le_tsum_norm hsum_norm
      have htsum_bound := Summable.tsum_le_tsum (fun n => hbd7 i t ht n) hsum_norm hsum_t
      rw [tsum_mul_left, tsum_geometric_two] at htsum_bound
      exact le_trans htsum_le htsum_bound
    have h2 := mul_le_mul_of_nonneg_left (hK_exp_dom t ht) (by positivity : (0 : ℝ) ≤ 2 * M_7)
    calc ‖∑' n : ℕ, accelKernel α L_K β_j1 s t *
            (c_j i n * hankelBorel k_j L₀ β_j (fun w => w ^ n * G_j i w) (t : ℂ))‖
        ≤ ‖accelKernel α L_K β_j1 s t‖ * (M_7 * Real.exp (C_7 * (1 + t ^ (1 / (1 - α)))) * 2) := h1
      _ = 2 * M_7 * (‖accelKernel α L_K β_j1 s t‖ * Real.exp (C_7 * (1 + t ^ (1 / (1 - α))))) := by ring
      _ ≤ 2 * M_7 * ((C_K * s ^ (-α) * Real.exp (C_7 + 1)) * Real.exp (-t)) := h2
      _ = (2 * M_7 * (C_K * s ^ (-α) * Real.exp (C_7 + 1))) * Real.exp (-t) := by ring
  rw [hswap_i] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_tsum_of_summable_integral_norm (fun n => hterm_int i n) (hsum_int_norm i)]
  refine tsum_congr fun n => ?_
  have hpull : (∫ t : ℝ in Set.Ioi (0 : ℝ), accelKernel α L_K β_j1 s t *
      (c_j i n * hankelBorel k_j L₀ β_j (fun w => w ^ n * G_j i w) (t : ℂ))) =
      c_j i n * ∫ t : ℝ in Set.Ioi (0 : ℝ), accelKernel α L_K β_j1 s t *
        hankelBorel k_j L₀ β_j (fun w => w ^ n * G_j i w) (t : ℂ) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
  rw [hpull]
  congr 1
  have hr₀_pos : 0 < r₀ := lt_trans (Real.exp_pos _) hL0_j
  have hwn_diff : DifferentiableOn ℂ (fun w => w ^ n * G_j i w) (openSector 0 r₀ δ_j) :=
    (differentiable_pow n).differentiableOn.mul (hGj_diff i)
  have hwn_bd : ∀ w ∈ openSector 0 r₀ δ_j, ‖w ^ n * G_j i w‖ ≤ r₀ ^ n * C_G := fun w hw => by
    rw [norm_mul, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg w) hw.2.1.le n) (hGj_bd i w hw) (norm_nonneg _) (by positivity)
  have heq4 := integral_accelKernel_mul_hankelBorel hkj hk_lt hL0_j hLK_r₀ hβj1 hβj2 hβj_δ
    hβ11 hβ12 hβ1_δ hαβ hLK_dom (by positivity) hwn_diff hwn_bd hs0
  have hs_mem1 : (s : ℂ) ∈ openOuterSector 0 η1 :=
    ⟨by rw [Complex.norm_real, Real.norm_of_nonneg hs0.le]; exact hs0,
     by rw [Complex.arg_ofReal_of_nonneg hs0.le, abs_zero]; exact hη1_pos⟩
  have hshift := hankelBorel_shift_L (lt_trans hkj hk_lt) hLK_ge hL0_j1 hβ11 hβ12 hβ1_δ (by positivity)
    hwn_diff hwn_bd hη1_pos (min_le_left _ _) (min_le_right _ _) hs_mem1
  rw [heq4, ← hshift]

/-- Stage-induction step helper (`j → j + 1`) for `multisummation_uniqueness_zero_order`. -/
private lemma multisummation_stage_step {m k_j k_j1 : ℕ} (hkj : 0 < k_j) (hk_lt : k_j < k_j1)
    {r₀ δ_j δ_j1 L₀ β_j β_j1 C_G C A C_s1 A_s1 : ℝ}
    {G_j G_j1 h_j1 : Fin m → ℂ → ℂ} {a_j1 : Fin m → ℕ → ℂ} {Q_j Q_j1 : Fin m → PowerSeries ℂ}
    (hδ_le : δ_j1 ≤ δ_j) (hL0_j : Real.exp (-L₀ / (k_j : ℝ)) < r₀) (hL0_j1 : Real.exp (-L₀ / (k_j1 : ℝ)) < r₀)
    (hβj1 : Real.pi / 2 < β_j) (hβj2 : β_j < Real.pi) (hβj_δ : β_j < (k_j : ℝ) * δ_j)
    (hβ11 : Real.pi / 2 < β_j1) (hβ12 : β_j1 < Real.pi) (hβ1_δ : β_j1 < (k_j1 : ℝ) * δ_j1)
    (hαβ : ((k_j : ℝ) / (k_j1 : ℝ)) * β_j1 < Real.pi / 2)
    (hCG : 0 ≤ C_G) (hC : 0 < C) (hA : 0 < A) (hCs1 : 0 < C_s1) (hAs1 : 0 < A_s1)
    (hGj_diff : ∀ i : Fin m, DifferentiableOn ℂ (G_j i) (openSector 0 r₀ δ_j))
    (hGj_bd : ∀ i : Fin m, ∀ w ∈ openSector 0 r₀ δ_j, ‖G_j i w‖ ≤ C_G)
    (hh1_diff : ∀ i : Fin m, DifferentiableOn ℂ (h_j1 i) (openSector 0 r₀ δ_j1))
    (hh1_gev : ∀ i : Fin m, ∀ z ∈ openSector 0 r₀ δ_j1, ∀ N : ℕ,
      ‖h_j1 i z - ∑ n ∈ Finset.range N, a_j1 i n * z ^ n‖ ≤
        C * A ^ N * Real.Gamma (1 + (N : ℝ) / (k_j1 : ℝ)) * ‖z‖ ^ N)
    (ha1_cb : ∀ i : Fin m, ∀ n : ℕ, ‖a_j1 i n‖ ≤ C * A ^ n * Real.Gamma (1 + (n : ℝ) / (k_j1 : ℝ)))
    (hQj_bd : ∀ i : Fin m, ∃ Cs As : ℝ, 0 < Cs ∧ 0 < As ∧ ∀ n : ℕ,
      ‖PowerSeries.coeff n (Q_j i)‖ ≤ Cs * As ^ n * Real.Gamma (1 + (n : ℝ) / (k_j1 : ℝ)))
    (hQj1_bd : ∀ i : Fin m, ∀ n : ℕ, ‖PowerSeries.coeff n (Q_j1 i)‖ ≤ C_s1 * A_s1 ^ n * Real.Gamma (1 + (n : ℝ) / (k_j1 : ℝ)))
    (hG1_eq : ∀ i : Fin m, ∀ w : ℂ, G_j1 i w = G_j i w * h_j1 i w)
    (hQ_eq : ∀ i : Fin m, Q_j i = PowerSeries.mk (a_j1 i) * Q_j1 i)
    (hPhi_diff : ∀ i : Fin m, DifferentiableOn ℂ (fun t => ∑' n : ℕ, PowerSeries.coeff n (Q_j i) *
      hankelBorel k_j L₀ β_j (fun w => w ^ n * G_j i w) t)
      (openOuterSector 0 (min ((β_j - Real.pi / 2) / 2) ((Real.pi - β_j) / 2))))
    (hPhi1_diff : ∀ i : Fin m, DifferentiableOn ℂ (fun s => ∑' n : ℕ, PowerSeries.coeff n (Q_j1 i) *
      hankelBorel k_j1 L₀ β_j1 (fun w => w ^ n * G_j1 i w) s)
      (openOuterSector 0 (min ((β_j1 - Real.pi / 2) / 2) ((Real.pi - β_j1) / 2))))
    (hzero_j : ∀ t : ℝ, 0 < t →
      ∑ i : Fin m, ∑' n : ℕ, PowerSeries.coeff n (Q_j i) *
        hankelBorel k_j L₀ β_j (fun w => w ^ n * G_j i w) (t : ℂ) = 0) :
    ∀ s : ℝ, 0 < s →
      ∑ i : Fin m, ∑' n : ℕ, PowerSeries.coeff n (Q_j1 i) *
        hankelBorel k_j1 L₀ β_j1 (fun w => w ^ n * G_j1 i w) (s : ℂ) = 0 := by
  have hk_pos_j : (0 : ℝ) < (k_j : ℝ) := by exact_mod_cast hkj
  have hk_pos_j1 : (0 : ℝ) < (k_j1 : ℝ) := by exact_mod_cast (lt_trans hkj hk_lt)
  let α : ℝ := (k_j : ℝ) / (k_j1 : ℝ)
  have hα0 : 0 < α := div_pos hk_pos_j hk_pos_j1
  have hα1 : α < 1 := (div_lt_one hk_pos_j1).mpr (by exact_mod_cast hk_lt)
  let η_j : ℝ := min ((β_j - Real.pi / 2) / 2) ((Real.pi - β_j) / 2)
  have hηj_pos : 0 < η_j := lt_min (by linarith) (by linarith)
  let η1 : ℝ := min ((β_j1 - Real.pi / 2) / 2) ((Real.pi - β_j1) / 2)
  have hη1_pos : 0 < η1 := lt_min (by linarith) (by linarith)
  have hPhi1_sum_diff : DifferentiableOn ℂ (fun s =>
      ∑ i : Fin m, ∑' n : ℕ, PowerSeries.coeff n (Q_j1 i) * hankelBorel k_j1 L₀ β_j1
        (fun w => w ^ n * G_j1 i w) s) (openOuterSector 0 η1) := fun s hs =>
    DifferentiableWithinAt.fun_sum fun i _ => hPhi1_diff i s hs
  have hstage_j_bd : ∃ M_7 C_7 : ℝ, 0 < M_7 ∧ 0 < C_7 ∧ ∀ i : Fin m, ∀ t : ℝ, 0 < t → ∀ n : ℕ,
      ‖PowerSeries.coeff n (Q_j i) * hankelBorel k_j L₀ β_j (fun w => w ^ n * G_j i w) (t : ℂ)‖ ≤
        M_7 * Real.exp (C_7 * (1 + t ^ (1 / (1 - α)))) * (1 / 2 : ℝ) ^ n := by
    have hper : ∀ i : Fin m, ∃ Mi Ci : ℝ, 0 < Mi ∧ 0 < Ci ∧ ∀ t : ℝ, 0 < t → ∀ n : ℕ,
        ‖PowerSeries.coeff n (Q_j i) * hankelBorel k_j L₀ β_j (fun w => w ^ n * G_j i w) (t : ℂ)‖ ≤
          Mi * Real.exp (Ci * (1 + t ^ (1 / (1 - α)))) * (1 / 2 : ℝ) ^ n := fun i => by
      obtain ⟨Cs, As, hCs, hAs, hcs⟩ := hQj_bd i
      obtain ⟨Mi, Ci, hMi, hCi, hbd, _⟩ := gevrey_borel_series_bound_and_diff hkj hk_lt
        hL0_j hβj1 hβj2 hβj_δ hCG hCs.le hAs (hGj_diff i) (hGj_bd i) hcs
        hηj_pos (min_le_left _ _) (min_le_right _ _)
      refine ⟨Mi, Ci, hMi, hCi, fun t ht n => ?_⟩
      have ht_mem : (t : ℂ) ∈ openOuterSector 0 η_j :=
        ⟨by rw [Complex.norm_real, Real.norm_of_nonneg ht.le]; exact ht,
         by rw [Complex.arg_ofReal_of_nonneg ht.le, abs_zero]; exact hηj_pos⟩
      simpa [Complex.norm_real, Real.norm_of_nonneg ht.le] using hbd (t : ℂ) ht_mem n
    choose Mi Ci hMi hCi hbd using hper
    have hM_sum_pos : 0 < 1 + ∑ i : Fin m, Mi i := by
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (hMi i).le]
    have hC_sum_pos : 0 < 1 + ∑ i : Fin m, Ci i := by
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (hCi i).le]
    refine ⟨1 + ∑ i : Fin m, Mi i, 1 + ∑ i : Fin m, Ci i, hM_sum_pos, hC_sum_pos, fun i t ht n => ?_⟩
    have hM_le : Mi i ≤ 1 + ∑ l : Fin m, Mi l := by
      have := Finset.single_le_sum (f := Mi) (fun l _ => (hMi l).le) (Finset.mem_univ i); linarith
    have hC_le : Ci i ≤ 1 + ∑ l : Fin m, Ci l := by
      have := Finset.single_le_sum (f := Ci) (fun l _ => (hCi l).le) (Finset.mem_univ i); linarith
    have hexp_le : Real.exp (Ci i * (1 + t ^ (1 / (1 - α)))) ≤
        Real.exp ((1 + ∑ l : Fin m, Ci l) * (1 + t ^ (1 / (1 - α)))) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC_le (by positivity))
    exact le_trans (hbd i t ht n) (mul_le_mul_of_nonneg_right
      (mul_le_mul hM_le hexp_le (Real.exp_pos _).le hM_sum_pos.le) (by positivity))
  obtain ⟨M_7, C_7, hM7_pos, hC7_pos, hbd7⟩ := hstage_j_bd
  obtain ⟨C_K, c_K, hCK_pos, hcK_pos, hK_bd⟩ := accelKernel_norm_le hα0 hα1 hβ11 hβ12 hαβ
  let A_big : ℝ := max A A_s1
  have hAbig_pos : 0 < A_big := lt_of_lt_of_le hA (le_max_left _ _)
  let s_cap1 : ℝ := (c_K / (C_7 + 1)) ^ ((1 - α) / α)
  let s_cap2 : ℝ := (Real.exp 1)⁻¹ * (1 / (3 * A_big)) ^ k_j1
  let ε_s : ℝ := min s_cap1 s_cap2
  have hεs_pos : 0 < ε_s := lt_min (Real.rpow_pos_of_pos (div_pos hcK_pos (by linarith)) _) (by positivity)
  have hβj1_δj : β_j1 < (k_j1 : ℝ) * δ_j :=
    lt_of_lt_of_le hβ1_δ (mul_le_mul_of_nonneg_left hδ_le hk_pos_j1.le)
  have hzero_small : ∀ s : ℝ, 0 < s → s < ε_s →
      ∑ i : Fin m, ∑' n : ℕ, PowerSeries.coeff n (Q_j1 i) * hankelBorel k_j1 L₀ β_j1
        (fun w => w ^ n * G_j1 i w) (s : ℂ) = 0 := fun s hs0 hs_lt => by
    have hs_c1 : s < s_cap1 := lt_of_lt_of_le hs_lt (min_le_left _ _)
    have hs_c2 : s < s_cap2 := lt_of_lt_of_le hs_lt (min_le_right _ _)
    have hzero_accel := multisummation_stage_step_accel hkj hk_lt hL0_j hL0_j1
      hβj1 hβj2 hβj_δ hβ11 hβ12 hβj1_δj hαβ hCG hM7_pos hC7_pos hCK_pos hcK_pos
      hGj_diff hGj_bd hPhi_diff hbd7 hK_bd hzero_j hs0 hs_c1
    have hs_small_big : A_big * (Real.exp 1 * s) ^ (1 / (k_j1 : ℝ)) < 1 / 2 := by
      have h1 : Real.exp 1 * s < (1 / (3 * A_big)) ^ k_j1 := by
        have := mul_lt_mul_of_pos_left hs_c2 (Real.exp_pos 1)
        rwa [← mul_assoc, mul_inv_cancel₀ (Real.exp_ne_zero 1), one_mul] at this
      have h2 : (Real.exp 1 * s) ^ (1 / (k_j1 : ℝ)) < 1 / (3 * A_big) := by
        have := Real.rpow_lt_rpow (by positivity) h1 (div_pos zero_lt_one hk_pos_j1)
        rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel hk_pos_j1.ne', Real.rpow_one] at this
      have h3 := mul_lt_mul_of_pos_left h2 hAbig_pos
      rw [show A_big * (1 / (3 * A_big)) = 1 / 3 by
        rw [one_div, one_div, mul_inv, mul_comm (3 : ℝ)⁻¹, ← mul_assoc, mul_inv_cancel₀ hAbig_pos.ne', one_mul]] at h3
      linarith
    have hs_small_A : A * (Real.exp 1 * s) ^ (1 / (k_j1 : ℝ)) < 1 / 2 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left A A_s1) (by positivity)) hs_small_big
    have hs_small_As1 : A_s1 * (Real.exp 1 * s) ^ (1 / (k_j1 : ℝ)) < 1 / 2 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right A A_s1) (by positivity)) hs_small_big
    rw [← hzero_accel]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hrec := (multisummation_taylor_recombine (lt_trans hkj hk_lt) hL0_j1
      hβ11 hβ12 hβ1_δ hCG hC hA hCs1.le hAs1
      ((hGj_diff i).mono fun z hz => ⟨hz.1, hz.2.1, lt_of_lt_of_le hz.2.2 hδ_le⟩)
      (fun z hz => hGj_bd i z ⟨hz.1, hz.2.1, lt_of_lt_of_le hz.2.2 hδ_le⟩)
      (hh1_diff i) (hh1_gev i) (ha1_cb i) (hQj1_bd i) hs0 hs_small_A hs_small_As1).1
    have hGeq : ∀ n : ℕ, (fun w : ℂ => w ^ n * G_j1 i w) = (fun w : ℂ => w ^ n * (G_j i w * h_j1 i w)) := fun n => by
      ext w; rw [hG1_eq i w]
    simp_rw [hGeq]
    rw [hrec]
    refine tsum_congr fun n => by rw [hQ_eq i]
  intro s hs
  have hsec := eqOn_zero_openSector_of_Ioo (r₂ := s + 1) (δ := η1) (ε := ε_s)
    (by linarith) hη1_pos
    (by linarith [min_le_right ((β_j1 - Real.pi / 2) / 2) ((Real.pi - β_j1) / 2), hβ11, Real.pi_pos])
    hεs_pos (hPhi1_sum_diff.mono fun z hz => ⟨hz.1, hz.2.2⟩) hzero_small
  exact hsec ⟨by rw [Complex.norm_real, Real.norm_of_nonneg hs.le]; exact hs,
    by rw [Complex.norm_real, Real.norm_of_nonneg hs.le]; linarith,
    by rw [Complex.arg_ofReal_of_nonneg hs.le, abs_zero]; exact hη1_pos⟩

/-- Final-stage Laplace inversion helper for `multisummation_uniqueness_zero_order`. -/
private lemma multisummation_final_inversion {m K : ℕ} (hK : 0 < K)
    {r₀ δ L₀ β C_G : ℝ} {G_last : Fin m → ℂ → ℂ} (hL0 : Real.exp (-L₀ / (K : ℝ)) < r₀)
    (hβ1 : Real.pi / 2 < β) (hβ2 : β < Real.pi) (hβ_δ : β < (K : ℝ) * δ) (hCG : 0 ≤ C_G)
    (hG_diff : ∀ i : Fin m, DifferentiableOn ℂ (G_last i) (openSector 0 r₀ δ))
    (hG_bd : ∀ i : Fin m, ∀ w ∈ openSector 0 r₀ δ, ‖G_last i w‖ ≤ C_G)
    (hB_sum_zero : ∀ t : ℝ, 0 < t → ∑ i : Fin m, hankelBorel K L₀ β (G_last i) (t : ℂ) = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℝ, 0 < w → w < ε → ∑ i : Fin m, G_last i (w : ℂ) = 0 := by
  let F_tot : ℂ → ℂ := fun w => ∑ i : Fin m, G_last i w
  have hF_diff : DifferentiableOn ℂ F_tot (openSector 0 r₀ δ) := fun w hw =>
    DifferentiableWithinAt.fun_sum fun i _ => hG_diff i w hw
  have hF_bd : ∀ w ∈ openSector 0 r₀ δ, ‖F_tot w‖ ≤ (m : ℝ) * C_G := fun w hw => by
    dsimp [F_tot]; refine le_trans (norm_sum_le _ _) ?_
    simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hG_bd i w hw
  have hB_tot_zero : ∀ t : ℝ, 0 < t → hankelBorel K L₀ β F_tot (t : ℂ) = 0 := fun t ht => by
    rw [← hB_sum_zero t ht]
    exact hankelBorel_finset_sum_gen hK Finset.univ G_last (fun _ => C_G) hL0 hβ1 hβ2 hβ_δ
      (fun _ _ => hCG) (fun i _ => hG_diff i) (fun i _ => hG_bd i) ht
  refine ⟨Real.exp (-L₀ / (K : ℝ)), Real.exp_pos _, fun w hw0 hw_lt => ?_⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  let u : ℝ := w ^ (-(K : ℝ))
  have hu_gt : Real.exp L₀ < u := by
    dsimp [u]
    have hlog_w : Real.log w < -L₀ / (K : ℝ) := (Real.log_lt_iff_lt_exp hw0).mpr hw_lt
    have hlog_u : L₀ < Real.log (w ^ (-(K : ℝ))) := by
      rw [Real.log_rpow hw0]; have := (lt_div_iff₀ hK_pos).mp hlog_w; linarith
    exact lt_of_lt_of_eq (Real.exp_lt_exp.mpr hlog_u) (Real.exp_log (Real.rpow_pos_of_pos hw0 _))
  have hinv := hankelBorel_laplace_inversion hK hL0 hβ1 hβ2 hβ_δ (by positivity)
    hF_diff hF_bd (u := (u : ℂ)) (by simpa using hu_gt)
  have hzero_lhs : (u : ℂ) * ∫ t : ℝ in Set.Ioi (0 : ℝ),
      Complex.exp (-(u : ℂ) * (t : ℂ)) * hankelBorel K L₀ β F_tot (t : ℂ) = 0 := by
    rw [setIntegral_eq_zero_of_forall_eq_zero fun t ht => by rw [hB_tot_zero t ht, mul_zero], mul_zero]
  have hw_eq : Complex.exp (-Complex.log (u : ℂ) / (K : ℂ)) = (w : ℂ) := by
    have hu_pos : 0 < u := lt_trans (Real.exp_pos L₀) hu_gt
    rw [← Complex.ofReal_log hu_pos.le, ← Complex.ofReal_neg, ← Complex.ofReal_natCast,
      ← Complex.ofReal_div, ← Complex.ofReal_exp]
    congr 1; dsimp [u]
    rw [Real.log_rpow hw0, neg_mul, neg_neg, mul_div_cancel_left₀ _ hK_pos.ne', Real.exp_log hw0]
  rw [hzero_lhs, hw_eq] at hinv; exact hinv.symm

/-- Core stage-induction proof of Borel–Laplace multisummation uniqueness (paper Section 3.3)
for `N₀ = 0` power-series factors at strictly increasing levels `0 < k 0 < ... < k (J - 1)`. -/
theorem multisummation_uniqueness_zero_order {m J : ℕ} (hJ : 0 < J)
    {k : Fin J → ℕ} (hk_pos : ∀ j, 0 < k j) (hk_mono : StrictMono k)
    {r₀ C A : ℝ} (hr₀ : 0 < r₀) (hC : 0 < C) (hA : 0 < A)
    {δ : Fin J → ℝ} (hδ : ∀ j, Real.pi / (2 * (k j : ℝ)) < δ j)
    {h : Fin m → Fin J → ℂ → ℂ} {a : Fin m → Fin J → ℕ → ℂ}
    (hdiff : ∀ i j, DifferentiableOn ℂ (h i j) (openSector 0 r₀ (δ j)))
    (hgev : ∀ i j, ∀ z ∈ openSector 0 r₀ (δ j), ∀ N : ℕ,
      ‖h i j z - ∑ n ∈ Finset.range N, a i j n * z ^ n‖ ≤
        C * A ^ N * Real.Gamma (1 + (N : ℝ) / (k j : ℝ)) * ‖z‖ ^ N)
    (hformal : ∑ i : Fin m, ∏ j : Fin J, PowerSeries.mk (a i j) = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℝ, 0 < w → w < ε → ∑ i : Fin m, ∏ j : Fin J, h i j (w : ℂ) = 0 := by
  have hC1 : 1 ≤ max C 1 := le_max_right C 1
  have hδ_pos : ∀ j, 0 < δ j := fun j => by
    have hkj : (0 : ℝ) < (k j : ℝ) := by exact_mod_cast hk_pos j
    exact lt_trans (div_pos Real.pi_pos (by positivity)) (hδ j)
  have hle_ne : ∀ j : Fin J, (Finset.univ.filter fun l : Fin J => l ≤ j).Nonempty :=
    fun j => ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_rfl⟩⟩
  let δ_min : ∀ j : Fin J, ℝ := fun j =>
    (Finset.univ.filter fun l : Fin J => l ≤ j).inf' (hle_ne j) δ
  have hδ_min_le : ∀ j l : Fin J, l ≤ j → δ_min j ≤ δ l := fun j l hlj =>
    Finset.inf'_le δ (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlj⟩)
  have hδ_min_gt : ∀ j : Fin J, Real.pi / (2 * (k j : ℝ)) < δ_min j := fun j => by
    refine (Finset.lt_inf'_iff (hle_ne j)).mpr fun l hl => ?_
    have hlj : l ≤ j := (Finset.mem_filter.mp hl).2
    have hkl : (k l : ℝ) ≤ (k j : ℝ) := by exact_mod_cast hk_mono.monotone hlj
    have hkl_pos : (0 : ℝ) < (k l : ℝ) := by exact_mod_cast hk_pos l
    have hdiv : Real.pi / (2 * (k j : ℝ)) ≤ Real.pi / (2 * (k l : ℝ)) :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
    exact lt_of_le_of_lt hdiv (hδ l)
  have hδ_min_anti : ∀ {j₁ j₂ : Fin J}, j₁ ≤ j₂ → δ_min j₂ ≤ δ_min j₁ := fun h12 => by
    refine Finset.le_inf' _ _ fun l hl => ?_
    exact hδ_min_le _ l (le_trans (Finset.mem_filter.mp hl).2 h12)
  let β_seq : Fin J → ℝ := fun j =>
    if h0 : j.val = 0 then
      (Real.pi / 2 + min Real.pi ((k j : ℝ) * δ_min j)) / 2
    else
      let j_prev : Fin J := ⟨j.val - 1, by omega⟩
      let α_j : ℝ := (k j_prev : ℝ) / (k j : ℝ)
      (Real.pi / 2 + min (min Real.pi (Real.pi / (2 * α_j))) ((k j : ℝ) * δ_min j)) / 2
  have hβ_bounds : ∀ j : Fin J,
      Real.pi / 2 < β_seq j ∧ β_seq j < Real.pi ∧ β_seq j < (k j : ℝ) * δ_min j := fun j => by
    have hkd : Real.pi / 2 < (k j : ℝ) * δ_min j := by
      have hk_p : (0 : ℝ) < (k j : ℝ) := by exact_mod_cast hk_pos j
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (k j : ℝ))).mp (hδ_min_gt j)
      linarith
    dsimp [β_seq]
    split_ifs with h0
    · have hm : Real.pi / 2 < min Real.pi ((k j : ℝ) * δ_min j) := lt_min (by linarith [Real.pi_pos]) hkd
      exact ⟨by linarith, by linarith [min_le_left Real.pi ((k j : ℝ) * δ_min j)],
        by linarith [min_le_right Real.pi ((k j : ℝ) * δ_min j)]⟩
    · let j_prev : Fin J := ⟨j.val - 1, by omega⟩
      have hlt : j_prev < j := by show j.val - 1 < j.val; omega
      have hkl : (k j_prev : ℝ) < (k j : ℝ) := by exact_mod_cast hk_mono hlt
      have hkp : (0 : ℝ) < (k j_prev : ℝ) := by exact_mod_cast hk_pos j_prev
      have hkj : (0 : ℝ) < (k j : ℝ) := by exact_mod_cast hk_pos j
      have hα_lt1 : (k j_prev : ℝ) / (k j : ℝ) < 1 := (div_lt_one hkj).mpr hkl
      have hα_pos : 0 < (k j_prev : ℝ) / (k j : ℝ) := div_pos hkp hkj
      have hpi_α : Real.pi / 2 < Real.pi / (2 * ((k j_prev : ℝ) / (k j : ℝ))) := by
        rw [div_lt_div_iff₀ two_pos (by positivity)]; nlinarith [Real.pi_pos]
      have hm1 : Real.pi / 2 < min Real.pi (Real.pi / (2 * ((k j_prev : ℝ) / (k j : ℝ)))) :=
        lt_min (by linarith [Real.pi_pos]) hpi_α
      have hm2 : Real.pi / 2 < min (min Real.pi (Real.pi / (2 * ((k j_prev : ℝ) / (k j : ℝ))))) ((k j : ℝ) * δ_min j) :=
        lt_min hm1 hkd
      have hle_pi : min (min Real.pi (Real.pi / (2 * ((k j_prev : ℝ) / (k j : ℝ))))) ((k j : ℝ) * δ_min j) ≤ Real.pi :=
        le_trans (min_le_left _ _) (min_le_left _ _)
      exact ⟨by linarith,
        by linarith,
        by linarith [min_le_right (min Real.pi (Real.pi / (2 * ((k j_prev : ℝ) / (k j : ℝ))))) ((k j : ℝ) * δ_min j)]⟩
  have hβ_α_lt : ∀ (j : Fin J) (hj : j.val + 1 < J),
      ((k j : ℝ) / (k ⟨j.val + 1, hj⟩ : ℝ)) * β_seq ⟨j.val + 1, hj⟩ < Real.pi / 2 := fun j hj => by
    let j1 : Fin J := ⟨j.val + 1, hj⟩
    have hprev : (⟨j1.val - 1, by omega⟩ : Fin J) = j := by ext; simp [j1]
    have hkp : (0 : ℝ) < (k j : ℝ) := by exact_mod_cast hk_pos j
    have hkj : (0 : ℝ) < (k j1 : ℝ) := by exact_mod_cast hk_pos j1
    have hkl : (k j : ℝ) < (k j1 : ℝ) := by
      exact_mod_cast hk_mono (show j < j1 by change j.val < j1.val; dsimp [j1]; omega)
    have hα_pos : 0 < (k j : ℝ) / (k j1 : ℝ) := div_pos hkp hkj
    have hα_lt1 : (k j : ℝ) / (k j1 : ℝ) < 1 := (div_lt_one hkj).mpr hkl
    have hpi_α : Real.pi / 2 < Real.pi / (2 * ((k j : ℝ) / (k j1 : ℝ))) := by
      rw [div_lt_div_iff₀ two_pos (by positivity)]; nlinarith [Real.pi_pos]
    have hkd : Real.pi / 2 < (k j1 : ℝ) * δ_min j1 := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (k j1 : ℝ))).mp (hδ_min_gt j1)
      linarith
    have hβ_lt : β_seq j1 < Real.pi / (2 * ((k j : ℝ) / (k j1 : ℝ))) := by
      dsimp [β_seq]
      simp only [hprev]
      have hm1 := min_le_right Real.pi (Real.pi / (2 * ((k j : ℝ) / (k j1 : ℝ))))
      have hm2 := min_le_left (min Real.pi (Real.pi / (2 * ((k j : ℝ) / (k j1 : ℝ))))) ((k j1 : ℝ) * δ_min j1)
      linarith [lt_min (lt_min (by linarith [Real.pi_pos] : Real.pi / 2 < Real.pi) hpi_α) hkd]
    have hmul := mul_lt_mul_of_pos_left hβ_lt hα_pos
    rw [show ((k j : ℝ) / (k j1 : ℝ)) * (Real.pi / (2 * ((k j : ℝ) / (k j1 : ℝ)))) = Real.pi / 2 by
      rw [div_eq_mul_inv Real.pi, div_eq_mul_inv Real.pi, mul_inv]
      calc ((k j : ℝ) / (k j1 : ℝ)) * (Real.pi * (2⁻¹ * ((k j : ℝ) / (k j1 : ℝ))⁻¹))
          = (Real.pi * 2⁻¹) * (((k j : ℝ) / (k j1 : ℝ)) * ((k j : ℝ) / (k j1 : ℝ))⁻¹) := by ring
        _ = Real.pi * 2⁻¹ := by rw [mul_inv_cancel₀ hα_pos.ne', mul_one]] at hmul
    exact hmul
  let L₀ : ℝ := max 1 ((k ⟨J - 1, by omega⟩ : ℝ) * |Real.log r₀| + 1)
  have hL₀_r₀ : ∀ j : Fin J, Real.exp (-L₀ / (k j : ℝ)) < r₀ := fun j => by
    have hk_p : (0 : ℝ) < (k j : ℝ) := by exact_mod_cast hk_pos j
    have hk_le : (k j : ℝ) ≤ (k ⟨J - 1, by omega⟩ : ℝ) := by
      exact_mod_cast hk_mono.monotone (show j ≤ (⟨J - 1, by omega⟩ : Fin J) by change j.val ≤ J - 1; omega)
    rw [← Real.exp_log hr₀, Real.exp_lt_exp]
    have hL_ge : (k j : ℝ) * |Real.log r₀| + 1 ≤ L₀ := by
      have h1 : (k j : ℝ) * |Real.log r₀| ≤ (k ⟨J - 1, by omega⟩ : ℝ) * |Real.log r₀| :=
        mul_le_mul_of_nonneg_right hk_le (abs_nonneg _)
      linarith [le_max_right (1 : ℝ) ((k ⟨J - 1, by omega⟩ : ℝ) * |Real.log r₀| + 1)]
    have hneg : -(Real.log r₀) ≤ |Real.log r₀| := neg_le_abs _
    rw [div_lt_iff₀ hk_p]; nlinarith
  let G : Fin m → Fin J → ℂ → ℂ := fun i j w => ∏ l ∈ Finset.univ.filter (fun l : Fin J => l ≤ j), h i l w
  have hG_diff : ∀ i j, DifferentiableOn ℂ (G i j) (openSector 0 r₀ (δ_min j)) := fun i j w hw =>
    differentiableWithinAt_finset_prod_aux _ fun l hl =>
      (hdiff i l w ⟨hw.1, hw.2.1, lt_of_lt_of_le hw.2.2 (hδ_min_le j l (Finset.mem_filter.mp hl).2)⟩).mono
        fun z hz => ⟨hz.1, hz.2.1, lt_of_lt_of_le hz.2.2 (hδ_min_le j l (Finset.mem_filter.mp hl).2)⟩
  have hG_bd : ∀ i j, ∀ w ∈ openSector 0 r₀ (δ_min j), ‖G i j w‖ ≤ (max C 1) ^ J := fun i j w hw => by
    dsimp [G]; rw [norm_prod]
    have hprod_le : ∏ l ∈ Finset.univ.filter (fun l : Fin J => l ≤ j), ‖h i l w‖ ≤
        ∏ _l ∈ Finset.univ.filter (fun l : Fin J => l ≤ j), max C 1 := by
      refine finset_prod_le_prod_nonneg _ (fun _ _ => norm_nonneg _) fun l hl => ?_
      have h0 := hgev i l w ⟨hw.1, hw.2.1, lt_of_lt_of_le hw.2.2 (hδ_min_le j l (Finset.mem_filter.mp hl).2)⟩ 0
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one, Nat.cast_zero,
        zero_div, add_zero, Real.Gamma_one] at h0
      exact le_trans h0 (le_max_left C 1)
    rw [Finset.prod_const] at hprod_le
    refine le_trans hprod_le (pow_le_pow_right₀ hC1 ?_)
    exact le_trans (Finset.card_le_univ _) (by simp)
  let P_ps : Fin m → Fin J → PowerSeries ℂ := fun i j => PowerSeries.mk (a i j)
  let Q_suf : Fin m → Fin J → PowerSeries ℂ := fun i j =>
    ∏ l ∈ Finset.univ.filter (fun l : Fin J => j < l), P_ps i l
  let c_suf : Fin m → Fin J → ℕ → ℂ := fun i j n => PowerSeries.coeff n (Q_suf i j)
  have ha_coeff_bd : ∀ i j n, ‖a i j n‖ ≤ C * A ^ n * Real.Gamma (1 + (n : ℝ) / (k j : ℝ)) := fun i j n => by
    have hB : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r₀ → |Complex.arg z| < δ j → ∀ N : ℕ,
        ‖z ^ (-(0 : ℤ)) * h i j z - ∑ r ∈ Finset.range N,
          (HahnSeries.ofPowerSeries ℤ ℂ (P_ps i j)).coeff (0 + (r : ℤ)) * z ^ r‖ ≤
        C * A ^ N * Real.Gamma (1 + (N : ℝ) / (k j : ℝ)) * ‖z‖ ^ N := fun z hz0 hzr hza N => by
      simp only [neg_zero, zpow_zero, one_mul, zero_add, P_ps, HahnSeries.ofPowerSeries_apply_coeff,
        PowerSeries.coeff_mk]
      exact hgev i j z ⟨hz0, hzr, hza⟩ N
    simpa [zero_add, P_ps, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk] using
      hasSectorGevreyAsymp_coeff_bound (hk_pos j) hr₀ (hδ j) hC hA hB n
  have hc_suf_bd : ∀ (i : Fin m) (j : Fin J) (K_bd : ℕ), 0 < K_bd →
      (∀ l : Fin J, j < l → K_bd ≤ k l) →
      ∃ C_s A_s : ℝ, 0 < C_s ∧ 0 < A_s ∧ ∀ n : ℕ,
        ‖c_suf i j n‖ ≤ C_s * A_s ^ n * Real.Gamma (1 + (n : ℝ) / (K_bd : ℝ)) := fun i j K_bd hKbd hKle => by
    refine gevrey_powerSeries_finset_prod_bound hKbd (Finset.univ.filter fun l : Fin J => j < l) (P_ps i) fun l hl => ?_
    have hjl : j < l := (Finset.mem_filter.mp hl).2
    have hKl : (K_bd : ℝ) ≤ (k l : ℝ) := by exact_mod_cast hKle l hjl
    have hK_pos : (0 : ℝ) < (K_bd : ℝ) := by exact_mod_cast hKbd
    have hkl_pos : (0 : ℝ) < (k l : ℝ) := by exact_mod_cast hk_pos l
    refine ⟨C * Real.exp 1, A, mul_pos hC (Real.exp_pos 1), hA, fun n => ?_⟩
    simp only [P_ps, PowerSeries.coeff_mk]
    have hgam := gamma_one_add_le_exp_mul (div_nonneg (Nat.cast_nonneg n) hkl_pos.le)
      (div_le_div_of_nonneg_left (Nat.cast_nonneg n) hK_pos hKl)
    have h1 := ha_coeff_bd i l n
    have h2 := mul_le_mul_of_nonneg_left hgam (mul_nonneg hC.le (pow_nonneg hA.le n))
    linarith
  have hPhi_diff_i : ∀ (j : Fin J) (i : Fin m),
      DifferentiableOn ℂ (fun t => ∑' n : ℕ, c_suf i j n * hankelBorel (k j) L₀ (β_seq j)
        (fun w => w ^ n * G i j w) t)
        (openOuterSector 0 (min ((β_seq j - Real.pi / 2) / 2) ((Real.pi - β_seq j) / 2))) := fun j i t ht => by
    let ηj : ℝ := min ((β_seq j - Real.pi / 2) / 2) ((Real.pi - β_seq j) / 2)
    have hηj_pos : 0 < ηj := lt_min (by linarith [(hβ_bounds j).1]) (by linarith [(hβ_bounds j).2.1])
    by_cases hJnext : j.val + 1 < J
    · let jnext : Fin J := ⟨j.val + 1, hJnext⟩
      have hk_lt : k j < k jnext := hk_mono (show j < jnext by change j.val < jnext.val; dsimp [jnext]; omega)
      obtain ⟨Cs, As, hCs, hAs, hcs⟩ := hc_suf_bd i j (k jnext) (hk_pos jnext) fun l hl =>
        hk_mono.monotone (show jnext ≤ l by change j.val + 1 ≤ l.val; change j.val < l.val at hl; omega)
      obtain ⟨_, _, _, _, _, hdiff_phi⟩ := gevrey_borel_series_bound_and_diff (hk_pos j) hk_lt (hL₀_r₀ j)
        (hβ_bounds j).1 (hβ_bounds j).2.1 (hβ_bounds j).2.2 (by positivity) hCs.le hAs
        (hG_diff i j) (hG_bd i j) hcs hηj_pos (min_le_left _ _) (min_le_right _ _)
      exact hdiff_phi t ht
    · have hQ1 : Q_suf i j = 1 := by
        dsimp [Q_suf]
        have hemp : Finset.univ.filter (fun l : Fin J => j < l) = ∅ := by
          ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro hlt; change j.val < l.val at hlt; omega
        rw [hemp, Finset.prod_empty]
      have hrew : (fun z => ∑' n : ℕ, c_suf i j n * hankelBorel (k j) L₀ (β_seq j)
          (fun w => w ^ n * G i j w) z) =
          (fun z => hankelBorel (k j) L₀ (β_seq j) (fun w => w ^ 0 * G i j w) z) := by
        ext z
        rw [tsum_eq_single 0]
        · simp [c_suf, hQ1]
        · intro n hn; simp [c_suf, hQ1, PowerSeries.coeff_one, hn]
      rw [hrew]
      exact (hankelBorel_hasDerivAt_and_bound (hk_pos j) (hL₀_r₀ j)
        (hβ_bounds j).1 (hβ_bounds j).2.1 (hβ_bounds j).2.2 (by positivity)
        (hG_diff i j) (hG_bd i j) hηj_pos (min_le_left _ _) (min_le_right _ _) 0 ht).choose_spec.1.differentiableAt.differentiableWithinAt
  have hC_s_uniform : ∀ j : Fin J, ∃ C_s A_s : ℝ, 0 < C_s ∧ 0 < A_s ∧ ∀ i : Fin m, ∀ n : ℕ,
      ‖c_suf i j n‖ ≤ C_s * A_s ^ n * Real.Gamma (1 + (n : ℝ) / (k j : ℝ)) := fun j => by
    have hper : ∀ i : Fin m, ∃ Cs As : ℝ, 0 < Cs ∧ 0 < As ∧ ∀ n : ℕ,
        ‖c_suf i j n‖ ≤ Cs * As ^ n * Real.Gamma (1 + (n : ℝ) / (k j : ℝ)) := fun i =>
      hc_suf_bd i j (k j) (hk_pos j) fun l hl => hk_mono.monotone (le_of_lt hl)
    choose Cs As hCs hAs hbd using hper
    have hCs_sum_pos : 0 < 1 + ∑ i : Fin m, Cs i := by
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (hCs i).le]
    have hAs_sum_pos : 0 < 1 + ∑ i : Fin m, As i := by
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (hAs i).le]
    refine ⟨1 + ∑ i : Fin m, Cs i, 1 + ∑ i : Fin m, As i, hCs_sum_pos, hAs_sum_pos, fun i n => ?_⟩
    have hC_le : Cs i ≤ 1 + ∑ l : Fin m, Cs l := by
      have := Finset.single_le_sum (f := Cs) (fun l _ => (hCs l).le) (Finset.mem_univ i); linarith
    have hA_le : As i ≤ 1 + ∑ l : Fin m, As l := by
      have := Finset.single_le_sum (f := As) (fun l _ => (hAs l).le) (Finset.mem_univ i); linarith
    exact le_trans (hbd i n) (mul_le_mul_of_nonneg_right
      (mul_le_mul hC_le (pow_le_pow_left₀ (hAs i).le hA_le n) (pow_nonneg (hAs i).le n) hCs_sum_pos.le)
      (Real.Gamma_pos_of_pos (by positivity)).le)
  have hsmall_bound : ∀ (j : Fin J) (A_big : ℝ), 0 < A_big → ∀ t : ℝ, 0 < t →
      t < (Real.exp 1)⁻¹ * (1 / (3 * A_big)) ^ (k j) →
      A_big * (Real.exp 1 * t) ^ (1 / (k j : ℝ)) < 1 / 2 := fun j A_big hAbig t ht0 ht_lt => by
    have hkj_p : (0 : ℝ) < (k j : ℝ) := by exact_mod_cast hk_pos j
    have h1 : Real.exp 1 * t < (1 / (3 * A_big)) ^ (k j) := by
      have := mul_lt_mul_of_pos_left ht_lt (Real.exp_pos 1)
      rwa [← mul_assoc, mul_inv_cancel₀ (Real.exp_ne_zero 1), one_mul] at this
    have h2 : (Real.exp 1 * t) ^ (1 / (k j : ℝ)) < 1 / (3 * A_big) := by
      have := Real.rpow_lt_rpow (by positivity) h1 (div_pos zero_lt_one hkj_p)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel hkj_p.ne', Real.rpow_one] at this
    have h3 := mul_lt_mul_of_pos_left h2 hAbig
    rw [show A_big * (1 / (3 * A_big)) = 1 / 3 by
      rw [one_div, one_div, mul_inv, mul_comm (3 : ℝ)⁻¹, ← mul_assoc, mul_inv_cancel₀ hAbig.ne', one_mul]] at h3
    linarith
  have hstage : ∀ (j_nat : ℕ) (hj : j_nat < J), ∀ t : ℝ, 0 < t →
      ∑ i : Fin m, ∑' n : ℕ,
        c_suf i ⟨j_nat, hj⟩ n * hankelBorel (k ⟨j_nat, hj⟩) L₀ (β_seq ⟨j_nat, hj⟩)
          (fun w => w ^ n * G i ⟨j_nat, hj⟩ w) (t : ℂ) = 0 := by
    intro j_nat
    induction j_nat with
    | zero =>
      intro hj0
      let j0 : Fin J := ⟨0, hj0⟩
      let η0 : ℝ := min ((β_seq j0 - Real.pi / 2) / 2) ((Real.pi - β_seq j0) / 2)
      have hη0_pos : 0 < η0 := lt_min (by linarith [(hβ_bounds j0).1]) (by linarith [(hβ_bounds j0).2.1])
      have hPhi_diff : DifferentiableOn ℂ (fun t =>
          ∑ i : Fin m, ∑' n : ℕ, c_suf i j0 n * hankelBorel (k j0) L₀ (β_seq j0)
            (fun w => w ^ n * G i j0 w) t) (openOuterSector 0 η0) := fun t ht =>
        DifferentiableWithinAt.fun_sum fun i _ => hPhi_diff_i j0 i t ht
      obtain ⟨C_s, A_s, hCs_pos, hAs_pos, hcs_all⟩ := hC_s_uniform j0
      let A_big : ℝ := max A A_s
      have hAbig_pos : 0 < A_big := lt_of_lt_of_le hA (le_max_left _ _)
      let ε_t : ℝ := (Real.exp 1)⁻¹ * (1 / (3 * A_big)) ^ (k j0)
      have hεt_pos : 0 < ε_t := by positivity
      have hzero_small : ∀ t : ℝ, 0 < t → t < ε_t →
          ∑ i : Fin m, ∑' n : ℕ, c_suf i j0 n * hankelBorel (k j0) L₀ (β_seq j0)
            (fun w => w ^ n * G i j0 w) (t : ℂ) = 0 := fun t ht0 ht_lt => by
        have ht_small_big := hsmall_bound j0 A_big hAbig_pos t ht0 ht_lt
        have ht_small_A : A * (Real.exp 1 * t) ^ (1 / (k j0 : ℝ)) < 1 / 2 :=
          lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left A A_s) (by positivity)) ht_small_big
        have ht_small_As : A_s * (Real.exp 1 * t) ^ (1 / (k j0 : ℝ)) < 1 / 2 :=
          lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right A A_s) (by positivity)) ht_small_big
        have hG0_eq : ∀ i : Fin m, ∀ w : ℂ, G i j0 w = h i j0 w := fun i w => by
          dsimp [G]
          have hsing : Finset.univ.filter (fun l : Fin J => l ≤ j0) = {j0} := by
            ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · intro hle; ext; exact Nat.le_zero.mp hle
            · rintro rfl; exact le_rfl
          rw [hsing, Finset.prod_singleton]
        have hrec_all : ∀ i : Fin m,
            (∑' n : ℕ, c_suf i j0 n * hankelBorel (k j0) L₀ (β_seq j0) (fun w => w ^ n * G i j0 w) (t : ℂ) =
              ∑' n : ℕ, (PowerSeries.coeff n (P_ps i j0 * Q_suf i j0)) *
                hankelBorel (k j0) L₀ (β_seq j0) (fun w => w ^ n * 1) (t : ℂ)) ∧
            Summable (fun n : ℕ => (PowerSeries.coeff n (P_ps i j0 * Q_suf i j0)) *
              hankelBorel (k j0) L₀ (β_seq j0) (fun w => w ^ n * 1) (t : ℂ)) := fun i => by
          have hrec := multisummation_taylor_recombine (hk_pos j0) (hL₀_r₀ j0)
            (hβ_bounds j0).1 (hβ_bounds j0).2.1 (hβ_bounds j0).2.2 zero_le_one hC hA hCs_pos.le hAs_pos
            (differentiableOn_const (1 : ℂ)) (fun _ _ => le_of_eq norm_one)
            ((hdiff i j0).mono fun z hz => ⟨hz.1, hz.2.1, lt_of_lt_of_le hz.2.2 (hδ_min_le j0 j0 le_rfl)⟩)
            (fun z hz N => hgev i j0 z ⟨hz.1, hz.2.1, lt_of_lt_of_le hz.2.2 (hδ_min_le j0 j0 le_rfl)⟩ N)
            (ha_coeff_bd i j0) (hcs_all i) ht0 ht_small_A ht_small_As
          have hGeq : ∀ n : ℕ, (fun w : ℂ => w ^ n * G i j0 w) = (fun w : ℂ => w ^ n * (1 * h i j0 w)) := fun n => by
            ext w; rw [hG0_eq i w, one_mul]
          refine ⟨?_, hrec.2⟩
          simp_rw [hGeq]
          exact hrec.1
        simp_rw [fun i => (hrec_all i).1]
        rw [← Summable.tsum_finsetSum (fun i _ => (hrec_all i).2)]
        rw [tsum_congr (g := fun _ => (0 : ℂ)) (fun n => ?_), tsum_zero]
        rw [← Finset.sum_mul]
        have hcoeff_zero : ∑ i : Fin m, PowerSeries.coeff n (P_ps i j0 * Q_suf i j0) = 0 := by
          have hprod_eq : ∀ i : Fin m, P_ps i j0 * Q_suf i j0 = ∏ l : Fin J, P_ps i l := fun i => by
            dsimp [Q_suf]
            have hpart : insert j0 (Finset.univ.filter fun l : Fin J => j0 < l) = Finset.univ := by
              ext l; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
              rcases Nat.eq_zero_or_pos l.val with hl0 | hlpos
              · left; ext; exact hl0
              · right; exact hlpos
            have hnot : j0 ∉ Finset.univ.filter (fun l : Fin J => j0 < l) := by simp
            rw [← Finset.prod_insert hnot, hpart]
          simp_rw [hprod_eq]; rw [← map_sum]; dsimp only [P_ps]; rw [hformal, map_zero]
        rw [hcoeff_zero, zero_mul]
      intro t ht
      have hsec := eqOn_zero_openSector_of_Ioo (r₂ := t + 1) (δ := η0) (ε := ε_t)
        (by linarith) hη0_pos
        (by linarith [min_le_right ((β_seq j0 - Real.pi / 2) / 2) ((Real.pi - β_seq j0) / 2), (hβ_bounds j0).1, Real.pi_pos])
        hεt_pos (hPhi_diff.mono fun z hz => ⟨hz.1, hz.2.2⟩) hzero_small
      exact hsec ⟨by rw [Complex.norm_real, Real.norm_of_nonneg ht.le]; exact ht,
        by rw [Complex.norm_real, Real.norm_of_nonneg ht.le]; linarith,
        by rw [Complex.arg_ofReal_of_nonneg ht.le, abs_zero]; exact hη0_pos⟩
    | succ j_nat ih =>
      intro hj1
      have hj0 : j_nat < J := Nat.lt_of_succ_lt hj1
      let j : Fin J := ⟨j_nat, hj0⟩
      let j1 : Fin J := ⟨j_nat + 1, hj1⟩
      have hkj_lt : k j < k j1 := hk_mono (show j < j1 by change j.val < j1.val; dsimp [j, j1]; omega)
      obtain ⟨C_s1, A_s1, hCs1_pos, hAs1_pos, hcs1_all⟩ := hC_s_uniform j1
      have hG1_eq : ∀ i : Fin m, ∀ w : ℂ, G i j1 w = G i j w * h i j1 w := fun i w => by
        dsimp [G]
        have hpart : insert j1 (Finset.univ.filter fun l : Fin J => l ≤ j) =
            Finset.univ.filter (fun l : Fin J => l ≤ j1) := by
          ext l; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (rfl | hle)
            · exact le_rfl
            · exact le_trans hle (show j ≤ j1 by change j.val ≤ j1.val; dsimp [j, j1]; omega)
          · intro hle
            by_cases hl : l = j1
            · exact Or.inl hl
            · right; change l.val ≤ j_nat; change l.val ≤ j_nat + 1 at hle
              have hne : l.val ≠ j_nat + 1 := fun h => hl (Fin.ext h); omega
        have hnot : j1 ∉ Finset.univ.filter (fun l : Fin J => l ≤ j) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; intro hle
          change j_nat + 1 ≤ j_nat at hle; omega
        rw [← hpart, Finset.prod_insert hnot, mul_comm]
      have hQ_eq : ∀ i : Fin m, Q_suf i j = P_ps i j1 * Q_suf i j1 := fun i => by
        dsimp [Q_suf]
        have hpart : insert j1 (Finset.univ.filter fun l : Fin J => j1 < l) =
            Finset.univ.filter (fun l : Fin J => j < l) := by
          ext l; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (rfl | hlt)
            · show j_nat < j_nat + 1; omega
            · exact lt_trans (show j < j1 by change j.val < j1.val; dsimp [j, j1]; omega) hlt
          · intro hlt
            by_cases hl : l = j1
            · exact Or.inl hl
            · right; change j_nat + 1 < l.val; change j_nat < l.val at hlt
              have hne : l.val ≠ j_nat + 1 := fun h => hl (Fin.ext h); omega
        have hnot : j1 ∉ Finset.univ.filter (fun l : Fin J => j1 < l) := by simp
        rw [← hpart, Finset.prod_insert hnot]
      exact multisummation_stage_step (hk_pos j) hkj_lt
        (hδ_min_anti (show j ≤ j1 by change j.val ≤ j1.val; dsimp [j, j1]; omega))
        (hL₀_r₀ j) (hL₀_r₀ j1)
        (hβ_bounds j).1 (hβ_bounds j).2.1 (hβ_bounds j).2.2
        (hβ_bounds j1).1 (hβ_bounds j1).2.1 (hβ_bounds j1).2.2
        (hβ_α_lt j hj1) (by positivity) hC hA hCs1_pos hAs1_pos
        (fun i => hG_diff i j) (fun i => hG_bd i j)
        (fun i => (hdiff i j1).mono fun z hz => ⟨hz.1, hz.2.1, lt_of_lt_of_le hz.2.2 (hδ_min_le j1 j1 le_rfl)⟩)
        (fun i z hz N => hgev i j1 z ⟨hz.1, hz.2.1, lt_of_lt_of_le hz.2.2 (hδ_min_le j1 j1 le_rfl)⟩ N)
        (fun i => ha_coeff_bd i j1)
        (fun i => hc_suf_bd i j (k j1) (hk_pos j1) fun l hl =>
          hk_mono.monotone (show j1 ≤ l by change j_nat + 1 ≤ l.val; change j_nat < l.val at hl; omega))
        hcs1_all hG1_eq hQ_eq (fun i => hPhi_diff_i j i) (fun i => hPhi_diff_i j1 i) (ih hj0)
  -- Final stage `j_last = J - 1`: invert via `hankelBorel_laplace_inversion`.
  let j_last : Fin J := ⟨J - 1, by omega⟩
  have hQ_last : ∀ i : Fin m, Q_suf i j_last = 1 := fun i => by
    dsimp [Q_suf]
    have hemp : Finset.univ.filter (fun l : Fin J => j_last < l) = ∅ := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hlt; change J - 1 < l.val at hlt; omega
    rw [hemp, Finset.prod_empty]
  have hG_last : ∀ i : Fin m, ∀ w : ℂ, G i j_last w = ∏ l : Fin J, h i l w := fun i w => by
    dsimp [G]
    have hall : Finset.univ.filter (fun l : Fin J => l ≤ j_last) = Finset.univ := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      change l.val ≤ J - 1; omega
    rw [hall]
  have hB_sum_zero : ∀ t : ℝ, 0 < t →
      ∑ i : Fin m, hankelBorel (k j_last) L₀ (β_seq j_last) (G i j_last) (t : ℂ) = 0 := fun t ht => by
    have hstage_last : ∑ i : Fin m, ∑' n : ℕ, c_suf i j_last n * hankelBorel (k j_last) L₀ (β_seq j_last)
        (fun w => w ^ n * G i j_last w) (t : ℂ) = 0 := hstage (J - 1) (by omega) t ht
    have hterm_eq : ∀ i : Fin m,
        ∑' n : ℕ, c_suf i j_last n * hankelBorel (k j_last) L₀ (β_seq j_last)
          (fun w => w ^ n * G i j_last w) (t : ℂ) =
        hankelBorel (k j_last) L₀ (β_seq j_last) (G i j_last) (t : ℂ) := fun i => by
      rw [tsum_eq_single 0]
      · simp [c_suf, hQ_last i]
      · intro n hn; simp [c_suf, hQ_last i, PowerSeries.coeff_one, hn]
    simp_rw [hterm_eq] at hstage_last
    exact hstage_last
  obtain ⟨ε, hε, hzero⟩ := multisummation_final_inversion (hk_pos j_last) (hL₀_r₀ j_last)
    (hβ_bounds j_last).1 (hβ_bounds j_last).2.1 (hβ_bounds j_last).2.2 (by positivity)
    (fun i => hG_diff i j_last) (fun i => hG_bd i j_last) hB_sum_zero
  exact ⟨ε, hε, fun w hw0 hw_lt => by simpa [hG_last] using hzero w hw0 hw_lt⟩

private lemma hahn_single_one_mul_coeff (a : ℤ) (x : HahnSeries ℤ ℂ) (b : ℤ) :
    (HahnSeries.single a (1 : ℂ) * x).coeff (a + b) = x.coeff b := by
  rw [HahnSeries.coeff_mul]
  by_cases hbx : x.coeff b = 0
  · rw [hbx]; refine Finset.sum_eq_zero fun ij hij => ?_
    have hpair := Finset.mem_antidiagonal.mp hij
    by_cases hia : ij.1 = a
    · rw [show ij.2 = b by omega, hbx, mul_zero]
    · rw [HahnSeries.coeff_single_of_ne hia, zero_mul]
  · have ha_mem : a ∈ (HahnSeries.single a (1 : ℂ)).support := by
      show (HahnSeries.single a (1 : ℂ)).coeff a ≠ 0; rw [HahnSeries.coeff_single_same]; exact one_ne_zero
    have hmem : (a, b) ∈ Finset.antidiagonal (HahnSeries.single a (1 : ℂ)).isPWO_support x.isPWO_support (a + b) :=
      Finset.mem_antidiagonal.mpr ⟨ha_mem, hbx, rfl⟩
    rw [Finset.sum_eq_single (a, b)]
    · rw [HahnSeries.coeff_single_same, one_mul]
    · intro ij hij hne; have hpair := Finset.mem_antidiagonal.mp hij
      rw [HahnSeries.coeff_single_of_ne (show ij.1 ≠ a from fun h => hne (Prod.ext h (by omega))), zero_mul]
    · exact fun hnot => absurd hmem hnot

/-- **Main Borel–Laplace Multisummation Uniqueness Theorem (paper Section 3.3):**
If a finite sum of products of germs `f i j : GermOneMinus` at strictly increasing Gevrey levels
`0 < k 0 < ... < k (J - 1)` has zero formal Laurent expansion `∑ i, ∏ j, S i j = 0`, then the actual
germ sum vanishes: `∑ i, ∏ j, f i j = 0`. -/
theorem multisummation_uniqueness {M m J : ℕ} (hM : 0 < M)
    {k : Fin J → ℕ} (hk_pos : ∀ j, 0 < k j) (hk_mono : StrictMono k)
    {f : Fin m → Fin J → GermOneMinus} {S : Fin m → Fin J → HahnSeries ℤ ℂ}
    (hGev : ∀ i j, HasSectorGevreyAsymp (k j) M (f i j) (S i j))
    (hformal : ∑ i : Fin m, ∏ j : Fin J, S i j = 0) :
    ∑ i : Fin m, ∏ j : Fin J, f i j = 0 := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  by_cases hJ0 : J = 0
  · subst hJ0
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at hformal ⊢
    have hcoeff0 := congrArg (fun x : HahnSeries ℤ ℂ => x.coeff 0) hformal
    have hnat : (m : HahnSeries ℤ ℂ) = HahnSeries.C (m : ℂ) := by rw [← map_natCast HahnSeries.C m]
    rw [hnat, HahnSeries.C_apply, HahnSeries.coeff_single_same, HahnSeries.coeff_zero] at hcoeff0
    have hm_zero : m = 0 := Nat.cast_eq_zero.mp hcoeff0
    exact absurd hm_zero hm0
  have hJ_pos : 0 < J := Nat.pos_of_ne_zero hJ0
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  -- Extract witnesses for each `(i, j)` and shift to one uniform lower order `N_min ≤ 0`.
  have hwit : ∀ p : Fin m × Fin J, ∃ r₀ δ C A : ℝ, ∃ N₀ : ℤ, ∃ g : ℂ → ℂ,
      0 < r₀ ∧ Real.pi / (2 * (k p.2 : ℝ)) < δ ∧ 0 < C ∧ 0 < A ∧
      (∀ n : ℤ, n < N₀ → (S p.1 p.2).coeff n = 0) ∧
      (∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r₀ → |Complex.arg z| < δ → DifferentiableAt ℂ g z) ∧
      f p.1 p.2 = (↑(fun t : ℝ => g ((((-Real.log t) ^ ((1 : ℝ) / (M : ℝ))) : ℝ) : ℂ)) : GermOneMinus) ∧
      (∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r₀ → |Complex.arg z| < δ → ∀ N : ℕ,
        ‖z ^ (-N₀) * g z - ∑ n ∈ Finset.range N, (S p.1 p.2).coeff (N₀ + (n : ℤ)) * z ^ n‖ ≤
          C * A ^ N * Real.Gamma (1 + (N : ℝ) / (k p.2 : ℝ)) * ‖z‖ ^ N) :=
    fun p => hGev p.1 p.2
  choose r_w δ_w C_w A_w N_w g_w hr_w hδ_w hC_w hA_w hSlow_w hdiff_w hf_w hB_w using hwit
  let p₀ : Fin m × Fin J := (⟨0, hm_pos⟩, ⟨0, hJ_pos⟩)
  let N_min : ℤ := min 0 (Finset.univ.inf' ⟨p₀, Finset.mem_univ p₀⟩ N_w)
  have hN_le : ∀ p : Fin m × Fin J, N_min ≤ N_w p := fun p =>
    le_trans (min_le_right _ _) (Finset.inf'_le N_w (Finset.mem_univ p))
  have hshift : ∀ p : Fin m × Fin J, ∃ r' C' A' : ℝ,
      0 < r' ∧ 0 < C' ∧ 0 < A' ∧
      (∀ n : ℤ, n < N_min → (S p.1 p.2).coeff n = 0) ∧
      (∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r' → |Complex.arg z| < δ_w p → DifferentiableAt ℂ (g_w p) z) ∧
      (∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r' → |Complex.arg z| < δ_w p → ∀ N : ℕ,
        ‖z ^ (-N_min) * g_w p z - ∑ n ∈ Finset.range N, (S p.1 p.2).coeff (N_min + (n : ℤ)) * z ^ n‖ ≤
          C' * A' ^ N * Real.Gamma (1 + (N : ℝ) / (k p.2 : ℝ)) * ‖z‖ ^ N) := fun p => by
    obtain ⟨r', C', A', hr', _, hC', hA', hSl', hd', hB'⟩ :=
      hasSectorGevreyAsymp_shift_N₀ (hk_pos p.2) (hr_w p) (hC_w p) (hA_w p) (hN_le p) (hSlow_w p) (hdiff_w p) (hB_w p)
    exact ⟨r', C', A', hr', hC', hA', hSl', hd', hB'⟩
  choose r' C' A' hr' hC' hA' hSl' hd' hB' using hshift
  let r₀ : ℝ := Finset.univ.inf' ⟨p₀, Finset.mem_univ p₀⟩ r'
  have hr₀ : 0 < r₀ := (Finset.lt_inf'_iff _).mpr fun p _ => hr' p
  let C₀ : ℝ := Finset.univ.sup' ⟨p₀, Finset.mem_univ p₀⟩ C'
  have hC₀ : 0 < C₀ := lt_of_lt_of_le (hC' p₀) (Finset.le_sup' C' (Finset.mem_univ p₀))
  let A₀ : ℝ := Finset.univ.sup' ⟨p₀, Finset.mem_univ p₀⟩ A'
  have hA₀ : 0 < A₀ := lt_of_lt_of_le (hA' p₀) (Finset.le_sup' A' (Finset.mem_univ p₀))
  let δ₀ : Fin J → ℝ := fun j =>
    Finset.univ.inf' ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ fun i : Fin m => δ_w (i, j)
  have hδ₀ : ∀ j : Fin J, Real.pi / (2 * (k j : ℝ)) < δ₀ j := fun j =>
    (Finset.lt_inf'_iff _).mpr fun i _ => hδ_w (i, j)
  let h_fn : Fin m → Fin J → ℂ → ℂ := fun i j z => z ^ (-N_min) * g_w (i, j) z
  let a_fn : Fin m → Fin J → ℕ → ℂ := fun i j n => (S i j).coeff (N_min + (n : ℤ))
  have hh_diff : ∀ i j, DifferentiableOn ℂ (h_fn i j) (openSector 0 r₀ (δ₀ j)) := fun i j z hz => by
    have hzr : ‖z‖ < r' (i, j) := lt_of_lt_of_le hz.2.1 (Finset.inf'_le r' (Finset.mem_univ (i, j)))
    have hza : |Complex.arg z| < δ_w (i, j) := lt_of_lt_of_le hz.2.2 (Finset.inf'_le (fun l : Fin m => δ_w (l, j)) (Finset.mem_univ i))
    exact ((differentiableAt_zpow.mpr (Or.inl (norm_pos_iff.mp hz.1))).mul (hd' (i, j) z hz.1 hzr hza)).differentiableWithinAt
  have hh_gev : ∀ i j, ∀ z ∈ openSector 0 r₀ (δ₀ j), ∀ N : ℕ,
      ‖h_fn i j z - ∑ n ∈ Finset.range N, a_fn i j n * z ^ n‖ ≤
        C₀ * A₀ ^ N * Real.Gamma (1 + (N : ℝ) / (k j : ℝ)) * ‖z‖ ^ N := fun i j z hz N => by
    have hzr : ‖z‖ < r' (i, j) := lt_of_lt_of_le hz.2.1 (Finset.inf'_le r' (Finset.mem_univ (i, j)))
    have hza : |Complex.arg z| < δ_w (i, j) := lt_of_lt_of_le hz.2.2 (Finset.inf'_le (fun l : Fin m => δ_w (l, j)) (Finset.mem_univ i))
    have h1 := hB' (i, j) z hz.1 hzr hza N
    have hCle : C' (i, j) ≤ C₀ := Finset.le_sup' C' (Finset.mem_univ (i, j))
    have hAle : A' (i, j) ^ N ≤ A₀ ^ N := pow_le_pow_left₀ (hA' (i, j)).le (Finset.le_sup' A' (Finset.mem_univ (i, j))) N
    exact le_trans h1 (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul hCle hAle (pow_nonneg (hA' (i, j)).le N) hC₀.le)
        (Real.Gamma_pos_of_pos (by positivity)).le) (pow_nonneg (norm_nonneg z) N))
  have hformal_ps : ∑ i : Fin m, ∏ j : Fin J, PowerSeries.mk (a_fn i j) = 0 := by
    have hof : ∀ i j, HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mk (a_fn i j)) =
        HahnSeries.single (-N_min) 1 * S i j := fun i j => by
      ext n
      by_cases hn : n < 0
      · rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range
          (by rintro ⟨r, hr⟩; change (r : ℤ) = n at hr; omega)]
        conv_rhs => rw [show n = -N_min + (n + N_min) by ring]
        rw [hahn_single_one_mul_coeff, hSl' (i, j) (n + N_min) (by omega)]
      · let r : ℕ := Int.toNat n
        have hr : (r : ℤ) = n := by dsimp [r]; omega
        rw [← hr, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
        conv_rhs => rw [show (r : ℤ) = -N_min + (N_min + (r : ℤ)) by ring]
        rw [hahn_single_one_mul_coeff]
    have hmap : HahnSeries.ofPowerSeries ℤ ℂ (∑ i : Fin m, ∏ j : Fin J, PowerSeries.mk (a_fn i j)) = 0 := by
      rw [map_sum]
      have hprod_eq : ∀ i : Fin m,
          HahnSeries.ofPowerSeries ℤ ℂ (∏ j : Fin J, PowerSeries.mk (a_fn i j)) =
            (∏ _j : Fin J, HahnSeries.single (-N_min) (1 : ℂ)) * ∏ j : Fin J, S i j := fun i => by
        rw [map_prod]
        simp_rw [hof i]
        rw [Finset.prod_mul_distrib]
      simp_rw [hprod_eq, ← Finset.mul_sum, hformal, mul_zero]
    exact HahnSeries.ofPowerSeries_injective (hmap.trans (map_zero (HahnSeries.ofPowerSeries ℤ ℂ)).symm)
  obtain ⟨ε, hε, hzero_w⟩ := multisummation_uniqueness_zero_order hJ_pos hk_pos hk_mono
    hr₀ hC₀ hA₀ hδ₀ hh_diff hh_gev hformal_ps
  have hgerm_eq : ∑ i : Fin m, ∏ j : Fin J, f i j =
      (↑(fun t : ℝ => ∑ i : Fin m, ∏ j : Fin J,
        g_w (i, j) ((((-Real.log t) ^ ((1 : ℝ) / (M : ℝ))) : ℝ) : ℂ)) : GermOneMinus) := by
    have hfn : ∀ i : Fin m, ∏ j : Fin J, f i j =
        (↑(fun t : ℝ => ∏ j : Fin J, g_w (i, j) ((((-Real.log t) ^ ((1 : ℝ) / (M : ℝ))) : ℝ) : ℂ)) : GermOneMinus) :=
      fun i => by
        have hfi : ∀ j : Fin J, f i j =
            (↑(fun t : ℝ => g_w (i, j) ((((-Real.log t) ^ ((1 : ℝ) / (M : ℝ))) : ℝ) : ℂ)) : GermOneMinus) :=
          fun j => hf_w (i, j)
        simp_rw [hfi]
        induction (Finset.univ : Finset (Fin J)) using Finset.induction with
        | empty => rfl
        | insert a s ha ih => rw [Finset.prod_insert ha, ih]; simp_rw [Finset.prod_insert ha]; rfl
    simp_rw [hfn]
    induction (Finset.univ : Finset (Fin m)) using Finset.induction with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, ih]; simp_rw [Finset.sum_insert ha]; rfl
  rw [hgerm_eq]
  have h0 : (0 : GermOneMinus) = (↑(fun _ : ℝ => (0 : ℂ)) : GermOneMinus) := rfl
  rw [h0]
  refine (germ_eq_iff_small_w hM
    (g₁ := fun z : ℂ => ∑ i : Fin m, ∏ j : Fin J, g_w (i, j) z)
    (g₂ := fun _ : ℂ => (0 : ℂ))).mpr ?_
  refine ⟨ε, hε, fun w hw0 hw_lt => ?_⟩
  have hsum0 := hzero_w w hw0 hw_lt
  have hpull : ∑ i : Fin m, ∏ j : Fin J, h_fn i j (w : ℂ) =
      ((w : ℂ) ^ (-N_min)) ^ J * ∑ i : Fin m, ∏ j : Fin J, g_w (i, j) (w : ℂ) := by
    dsimp [h_fn]
    simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Finset.mul_sum]
  rw [hpull] at hsum0
  have hpow_ne : ((w : ℂ) ^ (-N_min)) ^ J ≠ 0 :=
    pow_ne_zero J (zpow_ne_zero (-N_min) (Complex.ofReal_ne_zero.mpr hw0.ne'))
  exact (mul_eq_zero.mp hsum0).resolve_left hpow_ne

end ChowlaChowla

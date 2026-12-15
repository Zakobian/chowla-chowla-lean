/-
  ChowlaHankelBorel.lean — Lean 4.36.0 + Mathlib v4.36.0
  Unconditional Formalization of the Log-Polar Hankel–Borel Transform `hankelBorel`,
  Contour Shift Invariance, Complex Laplace Inversion, and Contour Estimate
  (paper Section 3.2).

  Target toolchain: Lean 4.36.0 + Mathlib v4.36.0 (`autoImplicit = false`,
  `relaxedAutoImplicit = false`). Every public declaration depends on no axioms outside
  the standard three `[propext, Classical.choice, Quot.sound]`.
-/

import ChowlaSectorGevrey

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Classical Polynomial Topology
open MeasureTheory

noncomputable section

namespace ChowlaChowla

/-!
## Section 2: Log-Polar Hankel–Borel Transform `hankelBorel`, Contour Shift, & Laplace Inversion
-/

lemma exp_linear_sub_exp_le {α c L : ℝ} (hα : 0 < α) (hc : 0 < c) (p : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, L ≤ x →
      Real.exp (p * x - c * Real.exp (α * x)) ≤ C * Real.exp (-x) := by
  let M : ℝ := (max p 0 + 1) / α
  have hM_pos : 0 < M := div_pos (by linarith [le_max_right p 0]) hα
  let L₀ : ℝ := Real.log (M / c) / α
  have hcexp : c * Real.exp (α * L₀) = M := by
    dsimp [L₀]
    rw [mul_div_cancel₀ _ hα.ne', Real.exp_log (div_pos hM_pos hc), mul_div_cancel₀ _ hc.ne']
  refine ⟨Real.exp ((p - max p 0) * L + (max p 0 + 1) * L₀ - M), Real.exp_pos _, fun x hx => ?_⟩
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hpx : p * x ≤ p * L + max p 0 * (x - L) := by
    have h1 : p * (x - L) ≤ max p 0 * (x - L) :=
      mul_le_mul_of_nonneg_right (le_max_left p 0) (by linarith)
    linarith
  have hexp_ge : M * (α * (x - L₀) + 1) ≤ c * Real.exp (α * x) := by
    have hadd := Real.add_one_le_exp (α * (x - L₀))
    have hmul := mul_le_mul_of_nonneg_left hadd hM_pos.le
    calc
      M * (α * (x - L₀) + 1) ≤ M * Real.exp (α * (x - L₀)) := hmul
      _ = c * Real.exp (α * L₀) * Real.exp (α * (x - L₀)) := by rw [hcexp]
      _ = c * Real.exp (α * x) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hMα : M * α = max p 0 + 1 := div_mul_cancel₀ _ hα.ne'
  have hexp_ge' : (max p 0 + 1) * (x - L₀) + M ≤ c * Real.exp (α * x) := by
    have hrew : M * (α * (x - L₀) + 1) = (M * α) * (x - L₀) + M := by ring
    rw [hrew, hMα] at hexp_ge; exact hexp_ge
  linarith

lemma integrableOn_exp_linear_sub_exp {α c L : ℝ} (hα : 0 < α) (hc : 0 < c) (p : ℝ) :
    IntegrableOn (fun x : ℝ => Real.exp (p * x - c * Real.exp (α * x))) (Set.Ioi L) := by
  obtain ⟨C, _, hC⟩ := exp_linear_sub_exp_le (L := L) hα hc p
  have hdom : IntegrableOn (fun x : ℝ => C * Real.exp (-x)) (Set.Ioi L) :=
    (integrableOn_exp_neg_Ioi L).const_mul C
  refine hdom.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact hC x (le_of_lt hx)

lemma integral_Ioi_exp_neg_exp_le {c L : ℝ} (hc : 0 < c) :
    ∫ x in Set.Ioi L, Real.exp (-c * Real.exp x) ≤ Real.exp (-c * Real.exp L) / (c * Real.exp L) := by
  let R : ℝ := Real.exp L
  have hR_pos : 0 < R := Real.exp_pos L
  have hcR : 0 < c * R := mul_pos hc hR_pos
  have hint_lhs : IntegrableOn (fun x : ℝ => Real.exp (-c * Real.exp x)) (Set.Ioi L) := by
    simpa using integrableOn_exp_linear_sub_exp (L := L) zero_lt_one hc 0
  have hint_rhs : IntegrableOn (fun x : ℝ =>
      Real.exp (-c * R + c * R * L) * Real.exp (-(c * R) * x)) (Set.Ioi L) :=
    (integrableOn_exp_mul_Ioi (show -(c * R) < 0 by linarith) L).const_mul _
  have hle : ∫ x in Set.Ioi L, Real.exp (-c * Real.exp x) ≤
      ∫ x in Set.Ioi L, Real.exp (-c * R + c * R * L) * Real.exp (-(c * R) * x) := by
    refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi fun x hx => ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : R * (x - L + 1) ≤ Real.exp x := by
      calc
        R * (x - L + 1) ≤ R * Real.exp (x - L) :=
          mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x - L)) hR_pos.le
        _ = Real.exp x := by dsimp [R]; rw [← Real.exp_add]; congr 1; ring
    nlinarith
  have heval : ∫ x in Set.Ioi L, Real.exp (-c * R + c * R * L) * Real.exp (-(c * R) * x) =
      Real.exp (-c * R) / (c * R) := by
    rw [integral_const_mul, integral_exp_mul_Ioi (show -(c * R) < 0 by linarith) L]
    rw [mul_div_assoc', mul_neg, ← Real.exp_add,
      show (-c * R + c * R * L) + -(c * R) * L = -c * R by ring, neg_div_neg_eq]
  exact le_trans hle heval.le

lemma integral_Ioi_exp_mul_exp_neg_exp {c L : ℝ} (hc : 0 < c) :
    ∫ x in Set.Ioi L, Real.exp x * Real.exp (-c * Real.exp x) = Real.exp (-c * Real.exp L) / c := by
  let F : ℝ → ℝ := fun x => -Real.exp (-c * Real.exp x) / c
  have hderiv : ∀ x ∈ Set.Ici L, HasDerivAt F (Real.exp x * Real.exp (-c * Real.exp x)) x := fun x _ => by
    have h1 : HasDerivAt (fun t : ℝ => -c * Real.exp t) (-c * Real.exp x) x :=
      (Real.hasDerivAt_exp x).const_mul (-c)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-c * Real.exp t))
        (Real.exp (-c * Real.exp x) * (-c * Real.exp x)) x := h1.exp
    have h3 : HasDerivAt F (-(Real.exp (-c * Real.exp x) * (-c * Real.exp x)) / c) x :=
      h2.neg.div_const c
    convert h3 using 1; field_simp [hc.ne']
  have hint : IntegrableOn (fun x : ℝ => Real.exp x * Real.exp (-c * Real.exp x)) (Set.Ioi L) := by
    have h := integrableOn_exp_linear_sub_exp (L := L) zero_lt_one hc 1
    refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
    dsimp only; rw [one_mul, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, ← neg_mul]
  have htend : Filter.Tendsto F Filter.atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun x : ℝ => -c * Real.exp x) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Real.tendsto_exp_atTop
    have h2 : Filter.Tendsto (fun x : ℝ => Real.exp (-c * Real.exp x)) Filter.atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa [F] using (h2.neg.div_const c)
  have heq := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  dsimp [F] at heq; rw [heq, zero_sub, neg_div, neg_neg]

lemma integral_Ioi_cexp_neg_mul {z : ℂ} (hz : 0 < z.re) :
    ∫ t : ℝ in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) = z⁻¹ := by
  have ha : (-z).re < 0 := by simp [hz]
  have h := integral_exp_mul_complex_Ioi ha 0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq] at h
  rw [h, inv_eq_one_div]

/-- Log-polar Hankel contour integral (`v = exp ζ`, `dv/v = dζ`) along the boundary of
`{ζ | L ≤ ζ.re ∧ |ζ.im| ≤ β}`. -/
def hankelIntegral (L β : ℝ) (f : ℂ → ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    (Complex.I * (∫ y in (-β)..β, f ((L : ℂ) + (y : ℂ) * Complex.I)) +
      (∫ x in Set.Ioi L, f ((x : ℂ) + (β : ℂ) * Complex.I)) -
      (∫ x in Set.Ioi L, f ((x : ℂ) + ((-β : ℝ) : ℂ) * Complex.I)))

lemma hankelIntegral_smul (L β : ℝ) (c : ℂ) (f : ℂ → ℂ) :
    hankelIntegral L β (fun ζ => c * f ζ) = c * hankelIntegral L β f := by
  simp only [hankelIntegral, intervalIntegral.integral_const_mul, integral_const_mul]
  ring

lemma hankelIntegral_add {L β : ℝ} {f₁ f₂ : ℂ → ℂ}
    (hv₁ : IntervalIntegrable (fun y : ℝ => f₁ ((L : ℂ) + (y : ℂ) * Complex.I)) volume (-β) β)
    (hv₂ : IntervalIntegrable (fun y : ℝ => f₂ ((L : ℂ) + (y : ℂ) * Complex.I)) volume (-β) β)
    (ht₁ : IntegrableOn (fun x : ℝ => f₁ ((x : ℂ) + (β : ℂ) * Complex.I)) (Set.Ioi L))
    (ht₂ : IntegrableOn (fun x : ℝ => f₂ ((x : ℂ) + (β : ℂ) * Complex.I)) (Set.Ioi L))
    (hb₁ : IntegrableOn (fun x : ℝ => f₁ ((x : ℂ) + ((-β : ℝ) : ℂ) * Complex.I)) (Set.Ioi L))
    (hb₂ : IntegrableOn (fun x : ℝ => f₂ ((x : ℂ) + ((-β : ℝ) : ℂ) * Complex.I)) (Set.Ioi L)) :
    hankelIntegral L β (fun ζ => f₁ ζ + f₂ ζ) = hankelIntegral L β f₁ + hankelIntegral L β f₂ := by
  simp only [hankelIntegral]
  rw [intervalIntegral.integral_add hv₁ hv₂, integral_add ht₁ ht₂, integral_add hb₁ hb₂]
  ring

/-- Contour-shift invariance of `hankelIntegral` when increasing `L₁ ≤ L₂` (paper Section 3). -/
theorem hankelIntegral_shift_L {L₁ L₂ β : ℝ} (hL : L₁ ≤ L₂) (hβ : 0 < β) {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f {ζ : ℂ | L₁ ≤ ζ.re ∧ |ζ.im| ≤ β})
    (hf_top : IntegrableOn (fun x : ℝ => f ((x : ℂ) + (β : ℂ) * Complex.I)) (Set.Ioi L₁))
    (hf_bot : IntegrableOn (fun x : ℝ => f ((x : ℂ) + ((-β : ℝ) : ℂ) * Complex.I)) (Set.Ioi L₁)) :
    hankelIntegral L₁ β f = hankelIntegral L₂ β f := by
  let z₀ : ℂ := (L₁ : ℂ) + ((-β : ℝ) : ℂ) * Complex.I
  let w₀ : ℂ := (L₂ : ℂ) + (β : ℂ) * Complex.I
  have hz_re : z₀.re = L₁ := by simp [z₀]
  have hz_im : z₀.im = -β := by simp [z₀]
  have hw_re : w₀.re = L₂ := by simp [w₀]
  have hw_im : w₀.im = β := by simp [w₀]
  have hrect_sub : Set.uIcc z₀.re w₀.re ×ℂ Set.uIcc z₀.im w₀.im ⊆ {ζ : ℂ | L₁ ≤ ζ.re ∧ |ζ.im| ≤ β} := by
    intro ζ hζ
    rw [hz_re, hw_re, hz_im, hw_im, Set.uIcc_of_le hL, Set.uIcc_of_le (by linarith)] at hζ
    exact ⟨hζ.1.1, abs_le.mpr ⟨hζ.2.1, hζ.2.2⟩⟩
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z₀ w₀
    (hf_diff.mono hrect_sub)
  rw [hz_re, hw_re, hz_im, hw_im] at hcauchy
  simp only [smul_eq_mul] at hcauchy
  have hsplit : ∀ (g : ℝ → ℂ), IntegrableOn g (Set.Ioi L₁) →
      ∫ x in Set.Ioi L₁, g x = (∫ x in L₁..L₂, g x) + ∫ x in Set.Ioi L₂, g x := fun g hg => by
    rw [intervalIntegral.integral_of_le hL]
    have hunion : Set.Ioc L₁ L₂ ∪ Set.Ioi L₂ = Set.Ioi L₁ := Set.Ioc_union_Ioi_eq_Ioi hL
    have hdisj : Disjoint (Set.Ioc L₁ L₂) (Set.Ioi L₂) :=
      Set.disjoint_left.mpr fun x hx1 hx2 => not_lt_of_ge hx1.2 hx2
    rw [← setIntegral_union hdisj measurableSet_Ioi
      (hg.mono_set (fun x hx => hx.1)) (hg.mono_set (fun x hx => lt_of_le_of_lt hL hx)), hunion]
  have htop_eq := hsplit (fun x : ℝ => f ((x : ℂ) + (β : ℂ) * Complex.I)) hf_top
  have hbot_eq := hsplit (fun x : ℝ => f ((x : ℂ) + ((-β : ℝ) : ℂ) * Complex.I)) hf_bot
  simp only [hankelIntegral]
  congr 1
  rw [htop_eq, hbot_eq]
  linear_combination -hcauchy

/-- Log-polar Borel transform `B_k g(t)` (paper Section 3.2). -/
def hankelBorel (k : ℕ) (L β : ℝ) (g : ℂ → ℂ) (t : ℂ) : ℂ :=
  hankelIntegral L β (fun ζ => g (Complex.exp (-ζ / (k : ℂ))) * Complex.exp (Complex.exp ζ * t))

private lemma neg_div_nat_re (ζ : ℂ) (k : ℕ) : (-ζ / (k : ℂ)).re = -ζ.re / (k : ℝ) := by
  rw [div_eq_mul_inv, show (k : ℂ)⁻¹ = (((k : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    div_eq_mul_inv]

private lemma neg_div_nat_im (ζ : ℂ) (k : ℕ) : (-ζ / (k : ℂ)).im = -ζ.im / (k : ℝ) := by
  rw [div_eq_mul_inv, show (k : ℂ)⁻¹ = (((k : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.mul_im, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
    div_eq_mul_inv]

lemma exp_neg_div_mem_openSector {k : ℕ} (hk : 0 < k) {r₀ δ L β : ℝ}
    (hL : Real.exp (-L / (k : ℝ)) < r₀) (hβ_pos : 0 < β) (hβ_kδ : β < (k : ℝ) * δ)
    (hβ_pi : β < Real.pi) {ζ : ℂ} (hre : L ≤ ζ.re) (him : |ζ.im| ≤ β) :
    Complex.exp (-ζ / (k : ℂ)) ∈ openSector 0 r₀ δ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hre_div : (-ζ / (k : ℂ)).re = -ζ.re / (k : ℝ) := neg_div_nat_re ζ k
  have him_div : (-ζ / (k : ℂ)).im = -ζ.im / (k : ℝ) := neg_div_nat_im ζ k
  refine ⟨by rw [Complex.norm_exp]; exact Real.exp_pos _, ?_, ?_⟩
  · rw [Complex.norm_exp, hre_div]
    have hle : -ζ.re / (k : ℝ) ≤ -L / (k : ℝ) :=
      div_le_div_of_nonneg_right (neg_le_neg hre) hk_pos.le
    exact lt_of_le_of_lt (Real.exp_le_exp.mpr hle) hL
  · have him_lt : |(-ζ / (k : ℂ)).im| < Real.pi := by
      rw [him_div, abs_div, abs_neg, abs_of_pos hk_pos]
      have h1 : |ζ.im| / (k : ℝ) ≤ β / 1 := by
        calc |ζ.im| / (k : ℝ) ≤ β / (k : ℝ) := div_le_div_of_nonneg_right him hk_pos.le
          _ ≤ β / 1 := div_le_div_of_nonneg_left hβ_pos.le zero_lt_one hk1
      linarith
    have harg : Complex.arg (Complex.exp (-ζ / (k : ℂ))) = (-ζ / (k : ℂ)).im := by
      rw [Complex.arg_exp, toIocMod_eq_self]
      exact ⟨by linarith [(abs_lt.mp him_lt).1], by linarith [(abs_lt.mp him_lt).2]⟩
    rw [harg, him_div, abs_div, abs_neg, abs_of_pos hk_pos, div_lt_iff₀ hk_pos]
    linarith

lemma re_exp_mul_le_on_ray {β η : ℝ} (hβ1 : Real.pi / 2 < β) (hβ2 : β < Real.pi)
    (hη_pos : 0 < η) (hη1 : η ≤ (β - Real.pi / 2) / 2) (hη2 : η ≤ (Real.pi - β) / 2)
    {t : ℂ} (ht : t ∈ openOuterSector 0 η) (x : ℝ) (s : ℝ) (hs : s = β ∨ s = -β) :
    (Complex.exp ((x : ℂ) + (s : ℂ) * Complex.I) * t).re ≤
      -(-Real.cos (β - η)) * ‖t‖ * Real.exp x := by
  have ht_pos : 0 < ‖t‖ := ht.1
  have hcos_neg : Real.cos (β - η) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
  have ht_eq : t = (‖t‖ : ℂ) * Complex.exp ((Complex.arg t : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I]
    exact (Complex.norm_mul_cos_add_sin_mul_I t).symm
  have hprod : Complex.exp ((x : ℂ) + (s : ℂ) * Complex.I) * t =
      ((Real.exp x * ‖t‖ : ℝ) : ℂ) * Complex.exp (((s + Complex.arg t : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [ht_eq]
    rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_add, add_mul, Complex.exp_add,
      Complex.exp_add]
    ring
  rw [hprod, Complex.re_ofReal_mul, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
    Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, Complex.sin_ofReal_im, Complex.I_im]
  simp only [mul_zero, mul_one, sub_zero, add_zero]
  have harg_abs := abs_lt.mp ht.2
  have hcos_le : Real.cos (s + Complex.arg t) ≤ Real.cos (β - η) := by
    rcases hs with rfl | rfl
    · exact Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    · rw [← Real.cos_neg, show -(-β + Complex.arg t) = β - Complex.arg t by ring]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hcos_le (mul_pos (Real.exp_pos x) ht_pos).le
  linarith

lemma hankelBorel_integrable_rays {k : ℕ} (hk : 0 < k) {r₀ δ L β C_g : ℝ} {g : ℂ → ℂ}
    (hL : Real.exp (-L / (k : ℝ)) < r₀) (hβ1 : Real.pi / 2 < β) (hβ2 : β < Real.pi)
    (hβ_kδ : β < (k : ℝ) * δ) (hC_g : 0 ≤ C_g)
    (hg_diff : DifferentiableOn ℂ g (openSector 0 r₀ δ))
    (hg_bd : ∀ z ∈ openSector 0 r₀ δ, ‖g z‖ ≤ C_g)
    {η : ℝ} (hη_pos : 0 < η) (hη1 : η ≤ (β - Real.pi / 2) / 2) (hη2 : η ≤ (Real.pi - β) / 2)
    {t : ℂ} (ht : t ∈ openOuterSector 0 η) (s : ℝ) (hs : s = β ∨ s = -β) :
    IntegrableOn (fun x : ℝ =>
      g (Complex.exp (-((x : ℂ) + (s : ℂ) * Complex.I) / (k : ℂ))) *
        Complex.exp (Complex.exp ((x : ℂ) + (s : ℂ) * Complex.I) * t)) (Set.Ioi L) := by
  have hβ_pos : 0 < β := lt_trans (by positivity) hβ1
  have hc_pos : 0 < (-Real.cos (β - η)) * ‖t‖ :=
    mul_pos (neg_pos.mpr (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith))) ht.1
  have hdom : IntegrableOn (fun x : ℝ => C_g * Real.exp (-((-Real.cos (β - η)) * ‖t‖) * Real.exp x))
      (Set.Ioi L) := by
    have h := (integrableOn_exp_linear_sub_exp (L := L) zero_lt_one hc_pos 0).const_mul C_g
    exact IntegrableOn.congr_fun h (fun x _ => by rw [zero_mul, zero_sub, one_mul, ← neg_mul]) measurableSet_Ioi
  have hcont : ContinuousOn (fun x : ℝ =>
      g (Complex.exp (-((x : ℂ) + (s : ℂ) * Complex.I) / (k : ℂ))) *
        Complex.exp (Complex.exp ((x : ℂ) + (s : ℂ) * Complex.I) * t)) (Set.Ioi L) := by
    refine ContinuousOn.mul ?_ (by fun_prop)
    refine hg_diff.continuousOn.comp (by fun_prop) fun x hx => ?_
    refine exp_neg_div_mem_openSector hk hL hβ_pos hβ_kδ hβ2 ?_ ?_
    · simp; exact le_of_lt hx
    · simp; rcases hs with rfl | rfl <;> simp [abs_of_pos hβ_pos]
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [norm_mul, Complex.norm_exp]
  have hmem : Complex.exp (-((x : ℂ) + (s : ℂ) * Complex.I) / (k : ℂ)) ∈ openSector 0 r₀ δ := by
    refine exp_neg_div_mem_openSector hk hL hβ_pos hβ_kδ hβ2 (by simp; exact le_of_lt hx) ?_
    simp; rcases hs with rfl | rfl <;> simp [abs_of_pos hβ_pos]
  have hre := re_exp_mul_le_on_ray hβ1 hβ2 hη_pos hη1 hη2 ht x s hs
  refine mul_le_mul (hg_bd _ hmem) (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le hC_g

private lemma exp_neg_div_diffAt {k : ℕ} (hk : 0 < k) {r₀ δ L β : ℝ} {g : ℂ → ℂ}
    (hL : Real.exp (-L / (k : ℝ)) < r₀) (hβ_pos : 0 < β) (hβ_kδ : β < (k : ℝ) * δ)
    (hβ_pi : β < Real.pi) (hg_diff : DifferentiableOn ℂ g (openSector 0 r₀ δ))
    {ζ : ℂ} (hre : L ≤ ζ.re) (him : |ζ.im| ≤ β) :
    DifferentiableAt ℂ g (Complex.exp (-ζ / (k : ℂ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hmem := exp_neg_div_mem_openSector hk hL hβ_pos hβ_kδ hβ_pi hre him
  have hopen : IsOpen (openSector 0 r₀ (min δ Real.pi)) := isOpen_openSector le_rfl (min_le_right _ _)
  have hmem' : Complex.exp (-ζ / (k : ℂ)) ∈ openSector 0 r₀ (min δ Real.pi) := by
    refine ⟨hmem.1, hmem.2.1, lt_min hmem.2.2 ?_⟩
    have hlt : |(-ζ / (k : ℂ)).im| < Real.pi := by
      rw [neg_div_nat_im, abs_div, abs_neg, abs_of_pos hk_pos]
      have : |ζ.im| / (k : ℝ) ≤ β / 1 := le_trans (div_le_div_of_nonneg_right him hk_pos.le)
        (div_le_div_of_nonneg_left hβ_pos.le zero_lt_one hk1)
      linarith
    rw [Complex.arg_exp, (toIocMod_eq_self (by positivity : (0 : ℝ) < 2 * Real.pi)).mpr
      ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩]
    exact hlt
  have hsub : openSector 0 r₀ (min δ Real.pi) ⊆ openSector 0 r₀ δ :=
    fun z hz => ⟨hz.1, hz.2.1, lt_of_lt_of_le hz.2.2 (min_le_left _ _)⟩
  exact (hg_diff.mono hsub).differentiableAt (hopen.mem_nhds hmem')

/-- Contour-shift invariance of `hankelBorel` when increasing `L₁ ≤ L₂`. -/
theorem hankelBorel_shift_L {k : ℕ} (hk : 0 < k) {r₀ δ L₁ L₂ β C_g : ℝ} {g : ℂ → ℂ}
    (hL₁₂ : L₁ ≤ L₂) (hL₁ : Real.exp (-L₁ / (k : ℝ)) < r₀)
    (hβ1 : Real.pi / 2 < β) (hβ2 : β < Real.pi) (hβ_kδ : β < (k : ℝ) * δ) (hC_g : 0 ≤ C_g)
    (hg_diff : DifferentiableOn ℂ g (openSector 0 r₀ δ))
    (hg_bd : ∀ z ∈ openSector 0 r₀ δ, ‖g z‖ ≤ C_g)
    {η : ℝ} (hη_pos : 0 < η) (hη1 : η ≤ (β - Real.pi / 2) / 2) (hη2 : η ≤ (Real.pi - β) / 2)
    {t : ℂ} (ht : t ∈ openOuterSector 0 η) :
    hankelBorel k L₁ β g t = hankelBorel k L₂ β g t := by
  have hβ_pos : 0 < β := lt_trans (by positivity) hβ1
  have hdiff : DifferentiableOn ℂ
      (fun ζ => g (Complex.exp (-ζ / (k : ℂ))) * Complex.exp (Complex.exp ζ * t))
      {ζ : ℂ | L₁ ≤ ζ.re ∧ |ζ.im| ≤ β} := fun ζ hζ => by
    have hg_at : DifferentiableAt ℂ g (Complex.exp (-ζ / (k : ℂ))) :=
      exp_neg_div_diffAt hk hL₁ hβ_pos hβ_kδ hβ2 hg_diff hζ.1 hζ.2
    have hcomp : DifferentiableAt ℂ (fun ξ : ℂ => g (Complex.exp (-ξ / (k : ℂ)))) ζ :=
      hg_at.comp ζ (((differentiableAt_id.neg.div_const (k : ℂ))).cexp)
    exact (hcomp.mul ((Complex.differentiableAt_exp.mul_const t).cexp)).differentiableWithinAt
  exact hankelIntegral_shift_L hL₁₂ hβ_pos hdiff
    (hankelBorel_integrable_rays hk hL₁ hβ1 hβ2 hβ_kδ hC_g hg_diff hg_bd hη_pos hη1 hη2 ht β (Or.inl rfl))
    (hankelBorel_integrable_rays hk hL₁ hβ1 hβ2 hβ_kδ hC_g hg_diff hg_bd hη_pos hη1 hη2 ht (-β) (Or.inr rfl))

/-- Fundamental Hankel–Borel contour estimate (paper Section 3.2) on `openOuterSector 0 η`. -/
theorem hankelBorel_pow_norm_le {k : ℕ} (hk : 0 < k) {r₀ δ L β C_g : ℝ} {g : ℂ → ℂ}
    (hL : Real.exp (-L / (k : ℝ)) < r₀) (hβ1 : Real.pi / 2 < β) (hβ2 : β < Real.pi)
    (hβ_kδ : β < (k : ℝ) * δ) (hC_g : 0 ≤ C_g)
    (hg_diff : DifferentiableOn ℂ g (openSector 0 r₀ δ))
    (hg_bd : ∀ z ∈ openSector 0 r₀ δ, ‖g z‖ ≤ C_g)
    {η : ℝ} (hη_pos : 0 < η) (hη1 : η ≤ (β - Real.pi / 2) / 2) (hη2 : η ≤ (Real.pi - β) / 2)
    (n : ℕ) {t : ℂ} (ht : t ∈ openOuterSector 0 η) :
    ‖hankelBorel k L β (fun w => w ^ n * g w) t‖ ≤
      ((2 * β * Real.exp 1 + 2 / (-Real.cos (β - η))) / (2 * Real.pi)) * C_g *
        Real.exp (Real.exp L * ‖t‖) *
        (Real.exp 1 * ‖t‖) ^ ((n : ℝ) / (k : ℝ)) / Real.Gamma (1 + (n : ℝ) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hβ_pos : 0 < β := lt_trans (by positivity) hβ1
  have ht_pos : 0 < ‖t‖ := ht.1
  have hc_pos : 0 < -Real.cos (β - η) :=
    neg_pos.mpr (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith))
  let s : ℝ := (n : ℝ) / (k : ℝ)
  have hs_nn : 0 ≤ s := div_nonneg (Nat.cast_nonneg n) hk_pos.le
  let L_t : ℝ := max L (Real.log ((1 + s) / ‖t‖))
  have hL_le : L ≤ L_t := le_max_left _ _
  have hLt_r₀ : Real.exp (-L_t / (k : ℝ)) < r₀ :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hL_le) hk_pos.le)) hL
  let R_t : ℝ := Real.exp L_t
  have hRt_pos : 0 < R_t := Real.exp_pos L_t
  have hRt_eq : R_t = max (Real.exp L) ((1 + s) / ‖t‖) := by
    dsimp [R_t, L_t]
    rw [Real.exp_strictMono.monotone.map_max, Real.exp_log (div_pos (by linarith) ht_pos)]
  have hRt_ge : (1 + s) / ‖t‖ ≤ R_t := by rw [hRt_eq]; exact le_max_right _ _
  have hRt_t_ge : 1 ≤ R_t * ‖t‖ := by
    have h1 := (div_le_iff₀ ht_pos).mp hRt_ge
    linarith
  have hRt_t_le : R_t * ‖t‖ ≤ Real.exp L * ‖t‖ + (1 + s) := by
    rw [hRt_eq]
    rcases le_total (Real.exp L) ((1 + s) / ‖t‖) with h | h
    · rw [max_eq_right h, div_mul_cancel₀ _ ht_pos.ne']
      linarith [mul_pos (Real.exp_pos L) ht_pos]
    · rw [max_eq_left h]; linarith
  have hr₀_pos : 0 < r₀ := lt_trans (Real.exp_pos _) hL
  have hr₀C_nn : 0 ≤ r₀ ^ n * C_g := mul_nonneg (pow_nonneg hr₀_pos.le n) hC_g
  have hwn_diff : DifferentiableOn ℂ (fun w => w ^ n * g w) (openSector 0 r₀ δ) :=
    (differentiable_pow n).differentiableOn.mul hg_diff
  have hwn_bd : ∀ w ∈ openSector 0 r₀ δ, ‖w ^ n * g w‖ ≤ r₀ ^ n * C_g := fun w hw => by
    rw [norm_mul, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg w) hw.2.1.le n) (hg_bd w hw) (norm_nonneg _)
      (pow_nonneg hr₀_pos.le n)
  rw [hankelBorel_shift_L hk hL_le hL hβ1 hβ2 hβ_kδ hr₀C_nn hwn_diff hwn_bd hη_pos hη1 hη2 ht]
  have hpow_norm : ∀ ζ : ℂ, ‖Complex.exp (-ζ / (k : ℂ)) ^ n‖ = Real.exp (-s * ζ.re) := fun ζ => by
    rw [norm_pow, Complex.norm_exp, ← Real.exp_nat_mul, neg_div_nat_re]; congr 1; dsimp [s]; ring
  have hR_pow : Real.exp (-s * L_t) ≤ ‖t‖ ^ s / Real.Gamma (1 + s) := by
    have h1 : Real.exp (-s * L_t) = R_t ^ (-s) := by
      rw [show R_t = Real.exp L_t from rfl, ← Real.exp_mul]; congr 1; ring
    have h2 : R_t ^ (-s) ≤ ((1 + s) / ‖t‖) ^ (-s) := by
      rw [Real.rpow_neg hRt_pos.le, Real.rpow_neg (div_pos (by linarith) ht_pos).le]
      exact inv_anti₀ (Real.rpow_pos_of_pos (div_pos (by linarith) ht_pos) _)
        (Real.rpow_le_rpow (div_pos (by linarith) ht_pos).le hRt_ge hs_nn)
    have h3 : ((1 + s) / ‖t‖) ^ (-s) = ‖t‖ ^ s / (1 + s) ^ s := by
      rw [Real.rpow_neg (div_pos (by linarith) ht_pos).le,
        Real.div_rpow (by linarith) ht_pos.le, inv_div]
    have h4 : ‖t‖ ^ s / (1 + s) ^ s ≤ ‖t‖ ^ s / Real.Gamma (1 + s) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg ht_pos.le s)
        (Real.Gamma_pos_of_pos (by linarith)) (gamma_one_add_le_pow hs_nn)
    linarith [h1, h2, h3, h4]
  have harc : ‖Complex.I * ∫ y in (-β)..β,
      (Complex.exp (-((L_t : ℂ) + (y : ℂ) * Complex.I) / (k : ℂ)) ^ n *
        g (Complex.exp (-((L_t : ℂ) + (y : ℂ) * Complex.I) / (k : ℂ)))) *
        Complex.exp (Complex.exp ((L_t : ℂ) + (y : ℂ) * Complex.I) * t)‖ ≤
      2 * β * Real.exp 1 * C_g * Real.exp (Real.exp L * ‖t‖) *
        (Real.exp 1 * ‖t‖) ^ s / Real.Gamma (1 + s) := by
    rw [norm_mul, Complex.norm_I, one_mul]
    have hbd_y : ∀ y ∈ Set.uIoc (-β) β,
        ‖(Complex.exp (-((L_t : ℂ) + (y : ℂ) * Complex.I) / (k : ℂ)) ^ n *
          g (Complex.exp (-((L_t : ℂ) + (y : ℂ) * Complex.I) / (k : ℂ)))) *
          Complex.exp (Complex.exp ((L_t : ℂ) + (y : ℂ) * Complex.I) * t)‖ ≤
        Real.exp (-s * L_t) * C_g * Real.exp (R_t * ‖t‖) := fun y hy => by
      rw [Set.uIoc_of_le (by linarith)] at hy
      have hmem : Complex.exp (-((L_t : ℂ) + (y : ℂ) * Complex.I) / (k : ℂ)) ∈ openSector 0 r₀ δ :=
        exp_neg_div_mem_openSector hk hLt_r₀ hβ_pos hβ_kδ hβ2 (by simp)
          (by simp; exact abs_le.mpr ⟨le_of_lt hy.1, hy.2⟩)
      rw [norm_mul, norm_mul, hpow_norm, Complex.norm_exp]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
        Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
      have hre_le : (Complex.exp ((L_t : ℂ) + (y : ℂ) * Complex.I) * t).re ≤ R_t * ‖t‖ := by
        calc (Complex.exp ((L_t : ℂ) + (y : ℂ) * Complex.I) * t).re
            ≤ ‖Complex.exp ((L_t : ℂ) + (y : ℂ) * Complex.I) * t‖ := Complex.re_le_norm _
          _ = R_t * ‖t‖ := by rw [norm_mul, Complex.norm_exp]; simp [R_t]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hg_bd _ hmem) (Real.exp_pos _).le)
        (Real.exp_le_exp.mpr hre_le) (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le hC_g)
    have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hbd_y
    rw [show |β - -β| = 2 * β by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by linarith)]] at hint_bd
    have hexp_t : Real.exp (R_t * ‖t‖) ≤ Real.exp (Real.exp L * ‖t‖) * Real.exp 1 * Real.exp s := by
      calc Real.exp (R_t * ‖t‖) ≤ Real.exp (Real.exp L * ‖t‖ + (1 + s)) := Real.exp_le_exp.mpr hRt_t_le
        _ = Real.exp (Real.exp L * ‖t‖) * Real.exp 1 * Real.exp s := by
          rw [Real.exp_add, Real.exp_add, mul_assoc]
    have hmul_pow : Real.exp s * ‖t‖ ^ s = (Real.exp 1 * ‖t‖) ^ s := by
      rw [Real.mul_rpow (Real.exp_pos 1).le ht_pos.le, ← Real.exp_mul, one_mul]
    have hcomb : Real.exp (-s * L_t) * Real.exp (R_t * ‖t‖) ≤
        Real.exp 1 * Real.exp (Real.exp L * ‖t‖) * (Real.exp 1 * ‖t‖) ^ s / Real.Gamma (1 + s) := by
      calc Real.exp (-s * L_t) * Real.exp (R_t * ‖t‖)
          ≤ (‖t‖ ^ s / Real.Gamma (1 + s)) * (Real.exp (Real.exp L * ‖t‖) * Real.exp 1 * Real.exp s) :=
            mul_le_mul hR_pow hexp_t (Real.exp_pos _).le
              (div_nonneg (Real.rpow_nonneg ht_pos.le s) (Real.Gamma_pos_of_pos (by linarith)).le)
        _ = Real.exp 1 * Real.exp (Real.exp L * ‖t‖) * (Real.exp s * ‖t‖ ^ s) / Real.Gamma (1 + s) := by ring
        _ = Real.exp 1 * Real.exp (Real.exp L * ‖t‖) * (Real.exp 1 * ‖t‖) ^ s / Real.Gamma (1 + s) := by
            rw [hmul_pow]
    have hmul_c := mul_le_mul_of_nonneg_left hcomb (mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * β) hC_g)
    calc _ ≤ Real.exp (-s * L_t) * C_g * Real.exp (R_t * ‖t‖) * (2 * β) := hint_bd
      _ = 2 * β * C_g * (Real.exp (-s * L_t) * Real.exp (R_t * ‖t‖)) := by ring
      _ ≤ 2 * β * C_g * (Real.exp 1 * Real.exp (Real.exp L * ‖t‖) * (Real.exp 1 * ‖t‖) ^ s / Real.Gamma (1 + s)) := hmul_c
      _ = 2 * β * Real.exp 1 * C_g * Real.exp (Real.exp L * ‖t‖) * (Real.exp 1 * ‖t‖) ^ s / Real.Gamma (1 + s) := by ring
  have hray : ∀ r_sign : ℝ, (r_sign = β ∨ r_sign = -β) →
      ‖∫ x in Set.Ioi L_t,
        (Complex.exp (-((x : ℂ) + (r_sign : ℂ) * Complex.I) / (k : ℂ)) ^ n *
          g (Complex.exp (-((x : ℂ) + (r_sign : ℂ) * Complex.I) / (k : ℂ)))) *
          Complex.exp (Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I) * t)‖ ≤
      (1 / (-Real.cos (β - η))) * C_g * Real.exp (Real.exp L * ‖t‖) *
        (Real.exp 1 * ‖t‖) ^ s / Real.Gamma (1 + s) := fun r_sign hrs => by
    have hdom_int : IntegrableOn (fun x : ℝ =>
        (Real.exp (-s * L_t) * C_g) * Real.exp (-((-Real.cos (β - η)) * ‖t‖) * Real.exp x)) (Set.Ioi L_t) := by
      have h := (integrableOn_exp_linear_sub_exp (L := L_t) zero_lt_one (mul_pos hc_pos ht_pos) 0).const_mul
        (Real.exp (-s * L_t) * C_g)
      exact IntegrableOn.congr_fun h (fun x _ => by rw [zero_mul, zero_sub, one_mul, ← neg_mul]) measurableSet_Ioi
    have h1 : ‖∫ x in Set.Ioi L_t,
        (Complex.exp (-((x : ℂ) + (r_sign : ℂ) * Complex.I) / (k : ℂ)) ^ n *
          g (Complex.exp (-((x : ℂ) + (r_sign : ℂ) * Complex.I) / (k : ℂ)))) *
          Complex.exp (Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I) * t)‖ ≤
        ∫ x in Set.Ioi L_t,
          (Real.exp (-s * L_t) * C_g) * Real.exp (-((-Real.cos (β - η)) * ‖t‖) * Real.exp x) := by
      refine le_trans (norm_integral_le_integral_norm _) ?_
      refine setIntegral_mono_on (hankelBorel_integrable_rays hk hLt_r₀ hβ1 hβ2 hβ_kδ hr₀C_nn
        hwn_diff hwn_bd hη_pos hη1 hη2 ht r_sign hrs).norm hdom_int measurableSet_Ioi fun x hx => ?_
      have hmem : Complex.exp (-((x : ℂ) + (r_sign : ℂ) * Complex.I) / (k : ℂ)) ∈ openSector 0 r₀ δ :=
        exp_neg_div_mem_openSector hk hLt_r₀ hβ_pos hβ_kδ hβ2 (by simp; exact le_of_lt (Set.mem_Ioi.mp hx))
          (by simp; rcases hrs with rfl | rfl <;> simp [abs_of_pos hβ_pos])
      rw [norm_mul, norm_mul, hpow_norm, Complex.norm_exp]
      have hxre : ((x : ℂ) + (r_sign : ℂ) * Complex.I).re = x := by simp
      rw [hxre]
      have hpow_le : Real.exp (-s * x) ≤ Real.exp (-s * L_t) :=
        Real.exp_le_exp.mpr (by nlinarith [le_of_lt (Set.mem_Ioi.mp hx)])
      have hre := re_exp_mul_le_on_ray hβ1 hβ2 hη_pos hη1 hη2 ht x r_sign hrs
      exact mul_le_mul (mul_le_mul hpow_le (hg_bd _ hmem) (norm_nonneg _) (Real.exp_pos _).le)
        (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le hC_g)
    have h2 : ∫ x in Set.Ioi L_t,
        (Real.exp (-s * L_t) * C_g) * Real.exp (-((-Real.cos (β - η)) * ‖t‖) * Real.exp x) ≤
        Real.exp (-s * L_t) * C_g / (-Real.cos (β - η)) := by
      rw [integral_const_mul]
      have hint_le := integral_Ioi_exp_neg_exp_le (L := L_t) (mul_pos hc_pos ht_pos)
      have hfrac : Real.exp (-((-Real.cos (β - η)) * ‖t‖) * R_t) / (((-Real.cos (β - η)) * ‖t‖) * R_t) ≤
          1 / (-Real.cos (β - η)) := by
        have hnum : Real.exp (-((-Real.cos (β - η)) * ‖t‖) * R_t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [mul_pos hc_pos ht_pos, hRt_pos])
        have hden : -Real.cos (β - η) ≤ ((-Real.cos (β - η)) * ‖t‖) * R_t := by
          have : -Real.cos (β - η) * 1 ≤ -Real.cos (β - η) * (R_t * ‖t‖) :=
            mul_le_mul_of_nonneg_left hRt_t_ge hc_pos.le
          linarith
        exact le_trans (div_le_div_of_nonneg_right hnum (by positivity))
          (div_le_div_of_nonneg_left zero_le_one hc_pos hden)
      have hmul := mul_le_mul_of_nonneg_left (le_trans hint_le hfrac) (mul_nonneg (Real.exp_pos (-s * L_t)).le hC_g)
      calc Real.exp (-s * L_t) * C_g * ∫ x in Set.Ioi L_t, Real.exp (-((-Real.cos (β - η)) * ‖t‖) * Real.exp x)
          ≤ (Real.exp (-s * L_t) * C_g) * (1 / (-Real.cos (β - η))) := hmul
        _ = Real.exp (-s * L_t) * C_g / (-Real.cos (β - η)) := by ring
    have h3 : Real.exp (-s * L_t) ≤ Real.exp (Real.exp L * ‖t‖) * (Real.exp 1 * ‖t‖) ^ s / Real.Gamma (1 + s) := by
      have hexp1 : (1 : ℝ) ≤ Real.exp (Real.exp L * ‖t‖) := Real.one_le_exp (by positivity)
      have he1s : (1 : ℝ) ≤ (Real.exp 1) ^ s := Real.one_le_rpow (Real.one_le_exp zero_le_one) hs_nn
      rw [Real.mul_rpow (Real.exp_pos 1).le ht_pos.le]
      have hmul_ge : ‖t‖ ^ s ≤ Real.exp (Real.exp L * ‖t‖) * ((Real.exp 1) ^ s * ‖t‖ ^ s) := by
        nlinarith [Real.rpow_nonneg ht_pos.le s,
          mul_le_mul_of_nonneg_right he1s (Real.rpow_nonneg ht_pos.le s)]
      exact le_trans hR_pow (div_le_div_of_nonneg_right hmul_ge (Real.Gamma_pos_of_pos (by linarith)).le)
    have h4 := mul_le_mul_of_nonneg_right h3 (div_nonneg hC_g hc_pos.le)
    calc _ ≤ _ := h1
      _ ≤ _ := h2
      _ = Real.exp (-s * L_t) * (C_g / (-Real.cos (β - η))) := by ring
      _ ≤ _ := h4
      _ = 1 / (-Real.cos (β - η)) * C_g * Real.exp (Real.exp L * ‖t‖) *
            (Real.exp 1 * ‖t‖) ^ s / Real.Gamma (1 + s) := by ring
  have htri : ‖hankelBorel k L_t β (fun w => w ^ n * g w) t‖ ≤
      (2 * Real.pi)⁻¹ * (
        ‖Complex.I * ∫ y in (-β)..β,
          (Complex.exp (-((L_t : ℂ) + (y : ℂ) * Complex.I) / (k : ℂ)) ^ n *
            g (Complex.exp (-((L_t : ℂ) + (y : ℂ) * Complex.I) / (k : ℂ)))) *
            Complex.exp (Complex.exp ((L_t : ℂ) + (y : ℂ) * Complex.I) * t)‖ +
        ‖∫ x in Set.Ioi L_t,
          (Complex.exp (-((x : ℂ) + (β : ℂ) * Complex.I) / (k : ℂ)) ^ n *
            g (Complex.exp (-((x : ℂ) + (β : ℂ) * Complex.I) / (k : ℂ)))) *
            Complex.exp (Complex.exp ((x : ℂ) + (β : ℂ) * Complex.I) * t)‖ +
        ‖∫ x in Set.Ioi L_t,
          (Complex.exp (-((x : ℂ) + ((-β : ℝ) : ℂ) * Complex.I) / (k : ℂ)) ^ n *
            g (Complex.exp (-((x : ℂ) + ((-β : ℝ) : ℂ) * Complex.I) / (k : ℂ)))) *
            Complex.exp (Complex.exp ((x : ℂ) + ((-β : ℝ) : ℂ) * Complex.I) * t)‖) := by
    simp only [hankelBorel, hankelIntegral]
    rw [norm_mul, norm_inv]
    have hnorm_2pi : ‖(2 : ℂ) * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_I, mul_one]
    rw [hnorm_2pi]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by positivity))
    exact le_trans (norm_sub_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
  have hsum_le := add_le_add (add_le_add harc (hray β (Or.inl rfl))) (hray (-β) (Or.inr rfl))
  have hfin := le_trans htri (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (by positivity)))
  have heq : (2 * Real.pi)⁻¹ *
      (2 * β * Real.exp 1 * C_g * Real.exp (Real.exp L * ‖t‖) * (Real.exp 1 * ‖t‖) ^ s / Real.Gamma (1 + s) +
       1 / -Real.cos (β - η) * C_g * Real.exp (Real.exp L * ‖t‖) * (Real.exp 1 * ‖t‖) ^ s / Real.Gamma (1 + s) +
       1 / -Real.cos (β - η) * C_g * Real.exp (Real.exp L * ‖t‖) * (Real.exp 1 * ‖t‖) ^ s / Real.Gamma (1 + s)) =
      ((2 * β * Real.exp 1 + 2 / (-Real.cos (β - η))) / (2 * Real.pi)) * C_g *
        Real.exp (Real.exp L * ‖t‖) * (Real.exp 1 * ‖t‖) ^ s / Real.Gamma (1 + s) := by ring
  rw [heq] at hfin; exact hfin

private lemma hankelBorel_hasDerivAt_aux {k : ℕ} (hk : 0 < k) {r₀ δ L β C_g : ℝ} {g : ℂ → ℂ}
    (hL : Real.exp (-L / (k : ℝ)) < r₀) (hβ1 : Real.pi / 2 < β) (hβ2 : β < Real.pi)
    (hβ_kδ : β < (k : ℝ) * δ) (hC_g : 0 ≤ C_g)
    (hg_diff : DifferentiableOn ℂ g (openSector 0 r₀ δ))
    (hg_bd : ∀ z ∈ openSector 0 r₀ δ, ‖g z‖ ≤ C_g)
    {η : ℝ} (hη_pos : 0 < η) (hη1 : η ≤ (β - Real.pi / 2) / 2) (hη2 : η ≤ (Real.pi - β) / 2)
    (n : ℕ) {t₀ : ℂ} (ht₀ : t₀ ∈ openOuterSector 0 η) {L_t : ℝ} (hL_le : L ≤ L_t) :
    HasDerivAt (hankelBorel k L β (fun w => w ^ n * g w))
      (hankelIntegral L_t β (fun ζ =>
        Complex.exp ζ * (Complex.exp (-ζ / (k : ℂ)) ^ n * g (Complex.exp (-ζ / (k : ℂ)))) *
          Complex.exp (Complex.exp ζ * t₀))) t₀ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hβ_pos : 0 < β := lt_trans (by positivity) hβ1
  have ht₀_pos : 0 < ‖t₀‖ := ht₀.1
  have hc_pos : 0 < -Real.cos (β - η) :=
    neg_pos.mpr (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith))
  have hr₀_pos : 0 < r₀ := lt_trans (Real.exp_pos _) hL
  have hr₀C_nn : 0 ≤ r₀ ^ n * C_g := mul_nonneg (pow_nonneg hr₀_pos.le n) hC_g
  have hLt_r₀ : Real.exp (-L_t / (k : ℝ)) < r₀ :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hL_le) hk_pos.le)) hL
  let R_t : ℝ := Real.exp L_t
  have hRt_pos : 0 < R_t := Real.exp_pos L_t
  have hwn_diff : DifferentiableOn ℂ (fun w => w ^ n * g w) (openSector 0 r₀ δ) :=
    (differentiable_pow n).differentiableOn.mul hg_diff
  have hwn_bd : ∀ w ∈ openSector 0 r₀ δ, ‖w ^ n * g w‖ ≤ r₀ ^ n * C_g := fun w hw => by
    rw [norm_mul, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg w) hw.2.1.le n) (hg_bd w hw) (norm_nonneg _)
      (pow_nonneg hr₀_pos.le n)
  have hopen : IsOpen (openOuterSector 0 η) := isOpen_openOuterSector le_rfl (by linarith)
  obtain ⟨ρ, hρ_pos, hball⟩ := Metric.isOpen_iff.mp hopen t₀ ht₀
  let ρ₁ : ℝ := min ρ (‖t₀‖ / 2)
  have hρ₁_pos : 0 < ρ₁ := lt_min hρ_pos (by linarith)
  have hball₁ : Metric.ball t₀ ρ₁ ⊆ openOuterSector 0 η :=
    Set.Subset.trans (Metric.ball_subset_ball (min_le_left _ _)) hball
  have hball_norm_lo : ∀ t ∈ Metric.ball t₀ ρ₁, ‖t₀‖ / 2 ≤ ‖t‖ := fun t ht => by
    have hmt : ‖t - t₀‖ < ρ₁ := by rw [← Complex.dist_eq]; exact Metric.mem_ball.mp ht
    have hd : ‖t - t₀‖ < ‖t₀‖ / 2 := lt_of_lt_of_le hmt (min_le_right _ _)
    have hsub := norm_sub_norm_le t₀ t
    rw [norm_sub_rev] at hsub; linarith
  have hball_norm_hi : ∀ t ∈ Metric.ball t₀ ρ₁, ‖t‖ ≤ 3 * ‖t₀‖ / 2 := fun t ht => by
    have hmt : ‖t - t₀‖ < ρ₁ := by rw [← Complex.dist_eq]; exact Metric.mem_ball.mp ht
    have hd : ‖t - t₀‖ < ‖t₀‖ / 2 := lt_of_lt_of_le hmt (min_le_right _ _)
    have hadd := norm_add_le (t - t₀) t₀
    rw [sub_add_cancel] at hadd; linarith
  let hfun : ℂ → ℂ := fun ζ =>
    Complex.exp (-ζ / (k : ℂ)) ^ n * g (Complex.exp (-ζ / (k : ℂ)))
  let F : ℂ → ℂ → ℂ := fun t ζ => hfun ζ * Complex.exp (Complex.exp ζ * t)
  let F' : ℂ → ℂ → ℂ := fun t ζ => Complex.exp ζ * hfun ζ * Complex.exp (Complex.exp ζ * t)
  have hderiv_pt : ∀ ζ t : ℂ, HasDerivAt (fun u => F u ζ) (F' t ζ) t := fun ζ t => by
    have h1 : HasDerivAt (fun u => Complex.exp ζ * u) (Complex.exp ζ) t := by
      simpa using (hasDerivAt_id t).const_mul (Complex.exp ζ)
    have h2 := (h1.cexp).const_mul (hfun ζ)
    convert h2 using 1; dsimp [F']; ring
  have hv_deriv : HasDerivAt (fun t => ∫ y in (-β)..β, F t ((L_t : ℂ) + (y : ℂ) * Complex.I))
      (∫ y in (-β)..β, F' t₀ ((L_t : ℂ) + (y : ℂ) * Complex.I)) t₀ := by
    simp_rw [intervalIntegral.integral_of_le (by linarith : -β ≤ β)]
    have hmeas : ∀ t : ℂ, AEStronglyMeasurable (fun y : ℝ => F t ((L_t : ℂ) + (y : ℂ) * Complex.I))
        (volume.restrict (Set.Ioc (-β) β)) := fun t => by
      have hcont : ContinuousOn (fun y : ℝ => F t ((L_t : ℂ) + (y : ℂ) * Complex.I)) (Set.Icc (-β) β) := by
        refine ContinuousOn.mul (ContinuousOn.mul (by fun_prop) ?_) (by fun_prop)
        exact hg_diff.continuousOn.comp (by fun_prop) fun y hy =>
          exp_neg_div_mem_openSector (ζ := (L_t : ℂ) + (y : ℂ) * Complex.I) hk hLt_r₀ hβ_pos hβ_kδ hβ2
            (by simp) (by simp; exact abs_le.mpr ⟨hy.1, hy.2⟩)
      exact (hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hmeas' : AEStronglyMeasurable (fun y : ℝ => F' t₀ ((L_t : ℂ) + (y : ℂ) * Complex.I))
        (volume.restrict (Set.Ioc (-β) β)) := by
      have hrew : (fun y : ℝ => F' t₀ ((L_t : ℂ) + (y : ℂ) * Complex.I)) =
          fun y : ℝ => Complex.exp ((L_t : ℂ) + (y : ℂ) * Complex.I) * F t₀ ((L_t : ℂ) + (y : ℂ) * Complex.I) :=
        funext fun _ => mul_assoc _ _ _
      rw [hrew]
      exact (Continuous.aestronglyMeasurable (by fun_prop)).mul (hmeas t₀)
    have hbound_val : ∀ t ∈ Metric.ball t₀ ρ₁, ∀ y ∈ Set.Ioc (-β) β,
        ‖F' t ((L_t : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          R_t * r₀ ^ n * C_g * Real.exp (R_t * (3 * ‖t₀‖ / 2)) := fun t ht y hy => by
      have hmem := exp_neg_div_mem_openSector (ζ := (L_t : ℂ) + (y : ℂ) * Complex.I) hk hLt_r₀ hβ_pos hβ_kδ hβ2
        (by simp) (by simp; exact abs_le.mpr ⟨le_of_lt hy.1, hy.2⟩)
      dsimp [F', hfun]
      rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
      have hLre : ((L_t : ℂ) + (y : ℂ) * Complex.I).re = L_t := by simp
      rw [hLre]
      have hre_le : (Complex.exp ((L_t : ℂ) + (y : ℂ) * Complex.I) * t).re ≤ R_t * (3 * ‖t₀‖ / 2) := by
        calc (Complex.exp ((L_t : ℂ) + (y : ℂ) * Complex.I) * t).re
            ≤ ‖Complex.exp ((L_t : ℂ) + (y : ℂ) * Complex.I) * t‖ := Complex.re_le_norm _
          _ = R_t * ‖t‖ := by rw [norm_mul, Complex.norm_exp]; simp [R_t]
          _ ≤ R_t * (3 * ‖t₀‖ / 2) := mul_le_mul_of_nonneg_left (hball_norm_hi t ht) hRt_pos.le
      have hmul1 : R_t * ‖Complex.exp (-((L_t : ℂ) + (y : ℂ) * Complex.I) / (k : ℂ)) ^ n *
          g (Complex.exp (-((L_t : ℂ) + (y : ℂ) * Complex.I) / (k : ℂ)))‖ ≤ R_t * (r₀ ^ n * C_g) :=
        mul_le_mul_of_nonneg_left (hwn_bd _ hmem) hRt_pos.le
      have hmul2 := mul_le_mul hmul1 (Real.exp_le_exp.mpr hre_le) (Real.exp_pos _).le
        (mul_nonneg hRt_pos.le hr₀C_nn)
      calc _ = (R_t * ‖Complex.exp (-((L_t : ℂ) + (y : ℂ) * Complex.I) / (k : ℂ)) ^ n *
            g (Complex.exp (-((L_t : ℂ) + (y : ℂ) * Complex.I) / (k : ℂ)))‖) *
            Real.exp (Complex.exp ((L_t : ℂ) + (y : ℂ) * Complex.I) * t).re := by rfl
        _ ≤ (R_t * (r₀ ^ n * C_g)) * Real.exp (R_t * (3 * ‖t₀‖ / 2)) := hmul2
        _ = R_t * r₀ ^ n * C_g * Real.exp (R_t * (3 * ‖t₀‖ / 2)) := by ring
    have hint_t₀ : Integrable (fun y : ℝ => F t₀ ((L_t : ℂ) + (y : ℂ) * Complex.I))
        (volume.restrict (Set.Ioc (-β) β)) := by
      have hconst : IntegrableOn (fun _ : ℝ => (r₀ ^ n * C_g) * Real.exp (R_t * ‖t₀‖)) (Set.Ioc (-β) β) :=
        integrableOn_const (by simp)
      refine hconst.mono' (hmeas t₀) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have hmem := exp_neg_div_mem_openSector (ζ := (L_t : ℂ) + (y : ℂ) * Complex.I) hk hLt_r₀ hβ_pos hβ_kδ hβ2
        (by simp) (by simp; exact abs_le.mpr ⟨le_of_lt hy.1, hy.2⟩)
      dsimp [F, hfun]
      rw [norm_mul, Complex.norm_exp]
      have hre_le : (Complex.exp ((L_t : ℂ) + (y : ℂ) * Complex.I) * t₀).re ≤ R_t * ‖t₀‖ :=
        le_trans (Complex.re_le_norm _) (by rw [norm_mul, Complex.norm_exp]; simp [R_t])
      exact mul_le_mul (hwn_bd _ hmem) (Real.exp_le_exp.mpr hre_le) (Real.exp_pos _).le hr₀C_nn
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := fun t y => F' t ((L_t : ℂ) + (y : ℂ) * Complex.I))
      (Metric.ball_mem_nhds t₀ hρ₁_pos)
      (Filter.Eventually.of_forall hmeas) hint_t₀ hmeas'
      (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy t ht => hbound_val t ht y hy)
      (integrableOn_const (by simp))
      (Filter.Eventually.of_forall fun y t _ => hderiv_pt _ t)).2
  have hray_deriv : ∀ r_sign : ℝ, (r_sign = β ∨ r_sign = -β) →
      HasDerivAt (fun t => ∫ x in Set.Ioi L_t, F t ((x : ℂ) + (r_sign : ℂ) * Complex.I))
        (∫ x in Set.Ioi L_t, F' t₀ ((x : ℂ) + (r_sign : ℂ) * Complex.I)) t₀ := fun r_sign hrs => by
    have hmeas : ∀ t : ℂ, AEStronglyMeasurable (fun x : ℝ => F t ((x : ℂ) + (r_sign : ℂ) * Complex.I))
        (volume.restrict (Set.Ioi L_t)) := fun t => by
      have hcont : ContinuousOn (fun x : ℝ => F t ((x : ℂ) + (r_sign : ℂ) * Complex.I)) (Set.Ioi L_t) := by
        refine ContinuousOn.mul (ContinuousOn.mul (by fun_prop) ?_) (by fun_prop)
        exact hg_diff.continuousOn.comp (by fun_prop) fun x hx =>
          exp_neg_div_mem_openSector (ζ := (x : ℂ) + (r_sign : ℂ) * Complex.I) hk hLt_r₀ hβ_pos hβ_kδ hβ2
            (by simp; exact le_of_lt (Set.mem_Ioi.mp hx))
            (by simp; rcases hrs with rfl | rfl <;> simp [abs_of_pos hβ_pos])
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    have hmeas' : AEStronglyMeasurable (fun x : ℝ => F' t₀ ((x : ℂ) + (r_sign : ℂ) * Complex.I))
        (volume.restrict (Set.Ioi L_t)) := by
      have hrew : (fun x : ℝ => F' t₀ ((x : ℂ) + (r_sign : ℂ) * Complex.I)) =
          fun x : ℝ => Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I) * F t₀ ((x : ℂ) + (r_sign : ℂ) * Complex.I) :=
        funext fun _ => mul_assoc _ _ _
      rw [hrew]
      exact (Continuous.aestronglyMeasurable (by fun_prop)).mul (hmeas t₀)
    have hc_lo : 0 < (-Real.cos (β - η)) * (‖t₀‖ / 2) := mul_pos hc_pos (by linarith)
    have hbound_int : IntegrableOn (fun x : ℝ =>
        (r₀ ^ n * C_g) * Real.exp (1 * x - ((-Real.cos (β - η)) * (‖t₀‖ / 2)) * Real.exp (1 * x)))
        (Set.Ioi L_t) :=
      (integrableOn_exp_linear_sub_exp (L := L_t) zero_lt_one hc_lo 1).const_mul _
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := fun t x => F' t ((x : ℂ) + (r_sign : ℂ) * Complex.I))
      (Metric.ball_mem_nhds t₀ hρ₁_pos)
      (Filter.Eventually.of_forall hmeas)
      (hankelBorel_integrable_rays hk hLt_r₀ hβ1 hβ2 hβ_kδ hr₀C_nn hwn_diff hwn_bd
        hη_pos hη1 hη2 ht₀ r_sign hrs)
      hmeas' ?_ hbound_int (Filter.Eventually.of_forall fun x t _ => hderiv_pt _ t)).2
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx t ht => ?_
    have hmem := exp_neg_div_mem_openSector (ζ := (x : ℂ) + (r_sign : ℂ) * Complex.I) hk hLt_r₀ hβ_pos hβ_kδ hβ2
      (by simp; exact le_of_lt (Set.mem_Ioi.mp hx))
      (by simp; rcases hrs with rfl | rfl <;> simp [abs_of_pos hβ_pos])
    dsimp [F', hfun]
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
    have hxre : ((x : ℂ) + (r_sign : ℂ) * Complex.I).re = x := by simp
    rw [hxre]
    have hre := re_exp_mul_le_on_ray hβ1 hβ2 hη_pos hη1 hη2 (hball₁ ht) x r_sign hrs
    have hre2 : (Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I) * t).re ≤
        -((-Real.cos (β - η)) * (‖t₀‖ / 2)) * Real.exp x := by
      have hlo := hball_norm_lo t ht
      nlinarith [mul_le_mul_of_nonneg_left hlo hc_pos.le, Real.exp_pos x]
    have hrhs : Real.exp (1 * x - ((-Real.cos (β - η)) * (‖t₀‖ / 2)) * Real.exp (1 * x)) =
        Real.exp x * Real.exp (-((-Real.cos (β - η)) * (‖t₀‖ / 2) * Real.exp x)) := by
      rw [one_mul, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
    rw [hrhs]
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (hwn_bd _ hmem) (Real.exp_pos x).le)
      (Real.exp_le_exp.mpr hre2) (Real.exp_pos _).le (mul_nonneg (Real.exp_pos x).le hr₀C_nn)
    calc _ ≤ (Real.exp x * (r₀ ^ n * C_g)) * Real.exp (-((-Real.cos (β - η)) * (‖t₀‖ / 2)) * Real.exp x) := h1
      _ = r₀ ^ n * C_g * (Real.exp x * Real.exp (-((-Real.cos (β - η)) * (‖t₀‖ / 2) * Real.exp x))) := by
          rw [neg_mul]; ring
  have hD_deriv_Lt : HasDerivAt (hankelBorel k L_t β (fun w => w ^ n * g w))
      (hankelIntegral L_t β (F' t₀)) t₀ :=
    ((((hv_deriv.const_mul Complex.I).add (hray_deriv β (Or.inl rfl))).sub
      (hray_deriv (-β) (Or.inr rfl))).const_mul (2 * (Real.pi : ℂ) * Complex.I)⁻¹).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
  refine hD_deriv_Lt.congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds ht₀] with t ht
  exact hankelBorel_shift_L hk hL_le hL hβ1 hβ2 hβ_kδ hr₀C_nn hwn_diff hwn_bd hη_pos hη1 hη2 ht

private lemma hankelBorel_deriv_arc_bound {k : ℕ} (hk : 0 < k) {r₀ δ L β C_g : ℝ} {g : ℂ → ℂ}
    (hL : Real.exp (-L / (k : ℝ)) < r₀) (hβ1 : Real.pi / 2 < β) (hβ2 : β < Real.pi)
    (hβ_kδ : β < (k : ℝ) * δ) (hC_g : 0 ≤ C_g)
    (hg_bd : ∀ z ∈ openSector 0 r₀ δ, ‖g z‖ ≤ C_g)
    {η : ℝ} (n : ℕ) {t₀ : ℂ} (ht₀ : t₀ ∈ openOuterSector 0 η) :
    let s : ℝ := (n : ℝ) / (k : ℝ)
    let L_t : ℝ := max L (Real.log ((1 + s) / ‖t₀‖))
    ‖Complex.I * ∫ y in (-β)..β,
      Complex.exp ((L_t : ℂ) + (y : ℂ) * Complex.I) *
        (Complex.exp (-((L_t : ℂ) + (y : ℂ) * Complex.I) / (k : ℂ)) ^ n *
          g (Complex.exp (-((L_t : ℂ) + (y : ℂ) * Complex.I) / (k : ℂ)))) *
        Complex.exp (Complex.exp ((L_t : ℂ) + (y : ℂ) * Complex.I) * t₀)‖ ≤
      2 * β * Real.exp 1 * (Real.exp L + (1 + s) / ‖t₀‖) * C_g *
        Real.exp (Real.exp L * ‖t₀‖) * (Real.exp 1 * ‖t₀‖) ^ s / Real.Gamma (1 + s) := by
  intro s L_t
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hβ_pos : 0 < β := lt_trans (by positivity) hβ1
  have ht₀_pos : 0 < ‖t₀‖ := ht₀.1
  have hs_nn : 0 ≤ s := div_nonneg (Nat.cast_nonneg n) hk_pos.le
  have hL_le : L ≤ L_t := le_max_left _ _
  have hLt_r₀ : Real.exp (-L_t / (k : ℝ)) < r₀ :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hL_le) hk_pos.le)) hL
  let R_t : ℝ := Real.exp L_t
  have hRt_pos : 0 < R_t := Real.exp_pos L_t
  have hRt_eq : R_t = max (Real.exp L) ((1 + s) / ‖t₀‖) := by
    dsimp [R_t, L_t, s]; rw [Real.exp_strictMono.monotone.map_max, Real.exp_log (div_pos (by linarith) ht₀_pos)]
  have hRt_ge : (1 + s) / ‖t₀‖ ≤ R_t := by rw [hRt_eq]; exact le_max_right _ _
  have hRt_le_sum : R_t ≤ Real.exp L + (1 + s) / ‖t₀‖ := by
    rw [hRt_eq]
    exact max_le (by linarith [div_pos (by linarith : (0 : ℝ) < 1 + s) ht₀_pos])
      (by linarith [Real.exp_pos L])
  have hRt_t_le : R_t * ‖t₀‖ ≤ Real.exp L * ‖t₀‖ + (1 + s) := by
    rw [hRt_eq]
    rcases le_total (Real.exp L) ((1 + s) / ‖t₀‖) with h | h
    · rw [max_eq_right h, div_mul_cancel₀ _ ht₀_pos.ne']
      linarith [mul_pos (Real.exp_pos L) ht₀_pos]
    · rw [max_eq_left h]; linarith
  have hpow_norm : ∀ ζ : ℂ, ‖Complex.exp (-ζ / (k : ℂ)) ^ n‖ = Real.exp (-s * ζ.re) := fun ζ => by
    rw [norm_pow, Complex.norm_exp, ← Real.exp_nat_mul, neg_div_nat_re]; congr 1; dsimp [s]; ring
  have hR_pow : Real.exp (-s * L_t) ≤ ‖t₀‖ ^ s / Real.Gamma (1 + s) := by
    have h1 : Real.exp (-s * L_t) = R_t ^ (-s) := by
      rw [show R_t = Real.exp L_t from rfl, ← Real.exp_mul]; congr 1; ring
    have h2 : R_t ^ (-s) ≤ ((1 + s) / ‖t₀‖) ^ (-s) := by
      rw [Real.rpow_neg hRt_pos.le, Real.rpow_neg (div_pos (by linarith) ht₀_pos).le]
      exact inv_anti₀ (Real.rpow_pos_of_pos (div_pos (by linarith) ht₀_pos) _)
        (Real.rpow_le_rpow (div_pos (by linarith) ht₀_pos).le hRt_ge hs_nn)
    have h3 : ((1 + s) / ‖t₀‖) ^ (-s) = ‖t₀‖ ^ s / (1 + s) ^ s := by
      rw [Real.rpow_neg (div_pos (by linarith) ht₀_pos).le,
        Real.div_rpow (by linarith) ht₀_pos.le, inv_div]
    have h4 : ‖t₀‖ ^ s / (1 + s) ^ s ≤ ‖t₀‖ ^ s / Real.Gamma (1 + s) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg ht₀_pos.le s)
        (Real.Gamma_pos_of_pos (by linarith)) (gamma_one_add_le_pow hs_nn)
    linarith [h1, h2, h3, h4]
  have hfac_pos : 0 < Real.exp L + (1 + s) / ‖t₀‖ := by positivity
  rw [norm_mul, Complex.norm_I, one_mul]
  have hbd_y : ∀ y ∈ Set.uIoc (-β) β,
      ‖Complex.exp ((L_t : ℂ) + (y : ℂ) * Complex.I) *
        (Complex.exp (-((L_t : ℂ) + (y : ℂ) * Complex.I) / (k : ℂ)) ^ n *
          g (Complex.exp (-((L_t : ℂ) + (y : ℂ) * Complex.I) / (k : ℂ)))) *
        Complex.exp (Complex.exp ((L_t : ℂ) + (y : ℂ) * Complex.I) * t₀)‖ ≤
        R_t * Real.exp (-s * L_t) * C_g * Real.exp (R_t * ‖t₀‖) := fun y hy => by
    rw [Set.uIoc_of_le (by linarith)] at hy
    have hmem := exp_neg_div_mem_openSector (ζ := (L_t : ℂ) + (y : ℂ) * Complex.I) hk hLt_r₀ hβ_pos hβ_kδ hβ2
      (by simp) (by simp; exact abs_le.mpr ⟨le_of_lt hy.1, hy.2⟩)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp, hpow_norm, Complex.norm_exp]
    have hLre : ((L_t : ℂ) + (y : ℂ) * Complex.I).re = L_t := by simp
    rw [hLre]
    have hre_le : (Complex.exp ((L_t : ℂ) + (y : ℂ) * Complex.I) * t₀).re ≤ R_t * ‖t₀‖ :=
      le_trans (Complex.re_le_norm _) (by rw [norm_mul, Complex.norm_exp]; simp [R_t])
    have h1 : R_t * (Real.exp (-s * L_t) * ‖g (Complex.exp (-((L_t : ℂ) + (y : ℂ) * Complex.I) / (k : ℂ)))‖) ≤
        R_t * (Real.exp (-s * L_t) * C_g) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hg_bd _ hmem) (Real.exp_pos _).le) hRt_pos.le
    have h2 := mul_le_mul h1 (Real.exp_le_exp.mpr hre_le) (Real.exp_pos _).le
      (mul_nonneg hRt_pos.le (mul_nonneg (Real.exp_pos _).le hC_g))
    simpa [R_t, mul_assoc] using h2
  have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hbd_y
  rw [show |β - -β| = 2 * β by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by linarith)]] at hint_bd
  have hexp_t : Real.exp (R_t * ‖t₀‖) ≤ Real.exp (Real.exp L * ‖t₀‖) * Real.exp 1 * Real.exp s := by
    calc Real.exp (R_t * ‖t₀‖) ≤ Real.exp (Real.exp L * ‖t₀‖ + (1 + s)) := Real.exp_le_exp.mpr hRt_t_le
      _ = Real.exp (Real.exp L * ‖t₀‖) * Real.exp 1 * Real.exp s := by
        rw [Real.exp_add, Real.exp_add, mul_assoc]
  have hmul_pow : Real.exp s * ‖t₀‖ ^ s = (Real.exp 1 * ‖t₀‖) ^ s := by
    rw [Real.mul_rpow (Real.exp_pos 1).le ht₀_pos.le, ← Real.exp_mul, one_mul]
  have hcomb : R_t * Real.exp (-s * L_t) * Real.exp (R_t * ‖t₀‖) ≤
      (Real.exp L + (1 + s) / ‖t₀‖) * Real.exp 1 * Real.exp (Real.exp L * ‖t₀‖) *
        (Real.exp 1 * ‖t₀‖) ^ s / Real.Gamma (1 + s) := by
    have hmid : Real.exp (-s * L_t) * Real.exp (R_t * ‖t₀‖) ≤
        Real.exp 1 * Real.exp (Real.exp L * ‖t₀‖) * (Real.exp 1 * ‖t₀‖) ^ s / Real.Gamma (1 + s) := by
      calc Real.exp (-s * L_t) * Real.exp (R_t * ‖t₀‖)
          ≤ (‖t₀‖ ^ s / Real.Gamma (1 + s)) * (Real.exp (Real.exp L * ‖t₀‖) * Real.exp 1 * Real.exp s) :=
            mul_le_mul hR_pow hexp_t (Real.exp_pos _).le
              (div_nonneg (Real.rpow_nonneg ht₀_pos.le s) (Real.Gamma_pos_of_pos (by linarith)).le)
        _ = Real.exp 1 * Real.exp (Real.exp L * ‖t₀‖) * (Real.exp s * ‖t₀‖ ^ s) / Real.Gamma (1 + s) := by ring
        _ = _ := by rw [hmul_pow]
    have hmul := mul_le_mul hRt_le_sum hmid (by positivity) hfac_pos.le
    calc R_t * Real.exp (-s * L_t) * Real.exp (R_t * ‖t₀‖)
        = R_t * (Real.exp (-s * L_t) * Real.exp (R_t * ‖t₀‖)) := by ring
      _ ≤ _ := hmul
      _ = (Real.exp L + (1 + s) / ‖t₀‖) * Real.exp 1 * Real.exp (Real.exp L * ‖t₀‖) *
            (Real.exp 1 * ‖t₀‖) ^ s / Real.Gamma (1 + s) := by ring
  have hmul_c := mul_le_mul_of_nonneg_left hcomb (mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * β) hC_g)
  calc _ ≤ R_t * Real.exp (-s * L_t) * C_g * Real.exp (R_t * ‖t₀‖) * (2 * β) := hint_bd
    _ = (2 * β * C_g) * (R_t * Real.exp (-s * L_t) * Real.exp (R_t * ‖t₀‖)) := by ring
    _ ≤ _ := hmul_c
    _ = 2 * β * Real.exp 1 * (Real.exp L + (1 + s) / ‖t₀‖) * C_g *
          Real.exp (Real.exp L * ‖t₀‖) * (Real.exp 1 * ‖t₀‖) ^ s / Real.Gamma (1 + s) := by ring

private lemma hankelBorel_deriv_ray_integrable {k : ℕ} (hk : 0 < k) {r₀ δ L_t β : ℝ} {g : ℂ → ℂ}
    (hLt_r₀ : Real.exp (-L_t / (k : ℝ)) < r₀) (hβ_pos : 0 < β) (hβ2 : β < Real.pi)
    (hβ_kδ : β < (k : ℝ) * δ) (hg_diff : DifferentiableOn ℂ g (openSector 0 r₀ δ))
    (n : ℕ) (t₀ : ℂ) (r_sign : ℝ) (hrs : r_sign = β ∨ r_sign = -β)
    {bound : ℝ → ℝ} (hdom_int : IntegrableOn bound (Set.Ioi L_t))
    (hpt_bd : ∀ x ∈ Set.Ioi L_t,
      ‖Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I) *
        (Complex.exp (-((x : ℂ) + (r_sign : ℂ) * Complex.I) / (k : ℂ)) ^ n *
          g (Complex.exp (-((x : ℂ) + (r_sign : ℂ) * Complex.I) / (k : ℂ)))) *
        Complex.exp (Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I) * t₀)‖ ≤ bound x) :
    IntegrableOn (fun x : ℝ =>
      Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I) *
        (Complex.exp (-((x : ℂ) + (r_sign : ℂ) * Complex.I) / (k : ℂ)) ^ n *
          g (Complex.exp (-((x : ℂ) + (r_sign : ℂ) * Complex.I) / (k : ℂ)))) *
        Complex.exp (Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I) * t₀)) (Set.Ioi L_t) := by
  have hlin : Continuous (fun x : ℝ => (x : ℂ) + (r_sign : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  have hexp_neg_div : Continuous (fun x : ℝ => Complex.exp (-((x : ℂ) + (r_sign : ℂ) * Complex.I) / (k : ℂ))) :=
    Complex.continuous_exp.comp (hlin.neg.div_const (k : ℂ))
  have hcont_g : ContinuousOn (fun x : ℝ => g (Complex.exp (-((x : ℂ) + (r_sign : ℂ) * Complex.I) / (k : ℂ))))
      (Set.Ioi L_t) :=
    hg_diff.continuousOn.comp hexp_neg_div.continuousOn fun x hx =>
      exp_neg_div_mem_openSector (ζ := (x : ℂ) + (r_sign : ℂ) * Complex.I) hk hLt_r₀ hβ_pos hβ_kδ hβ2
        (by simp; exact le_of_lt (Set.mem_Ioi.mp hx))
        (by simp; rcases hrs with rfl | rfl <;> simp [abs_of_pos hβ_pos])
  have hcont : ContinuousOn (fun x : ℝ =>
      Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I) *
        (Complex.exp (-((x : ℂ) + (r_sign : ℂ) * Complex.I) / (k : ℂ)) ^ n *
          g (Complex.exp (-((x : ℂ) + (r_sign : ℂ) * Complex.I) / (k : ℂ)))) *
        Complex.exp (Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I) * t₀)) (Set.Ioi L_t) :=
    ((Complex.continuous_exp.comp hlin).continuousOn.mul ((hexp_neg_div.pow n).continuousOn.mul hcont_g)).mul
      (Complex.continuous_exp.comp ((Complex.continuous_exp.comp hlin).mul continuous_const)).continuousOn
  refine hdom_int.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact hpt_bd x hx

private lemma hankelBorel_deriv_ray_bound {k : ℕ} (hk : 0 < k) {r₀ δ L β C_g : ℝ} {g : ℂ → ℂ}
    (hL : Real.exp (-L / (k : ℝ)) < r₀) (hβ1 : Real.pi / 2 < β) (hβ2 : β < Real.pi)
    (hβ_kδ : β < (k : ℝ) * δ) (hC_g : 0 ≤ C_g)
    (hg_diff : DifferentiableOn ℂ g (openSector 0 r₀ δ))
    (hg_bd : ∀ z ∈ openSector 0 r₀ δ, ‖g z‖ ≤ C_g)
    {η : ℝ} (hη_pos : 0 < η) (hη1 : η ≤ (β - Real.pi / 2) / 2) (hη2 : η ≤ (Real.pi - β) / 2)
    (n : ℕ) {t₀ : ℂ} (ht₀ : t₀ ∈ openOuterSector 0 η) (r_sign : ℝ) (hrs : r_sign = β ∨ r_sign = -β) :
    let s : ℝ := (n : ℝ) / (k : ℝ)
    let L_t : ℝ := max L (Real.log ((1 + s) / ‖t₀‖))
    ‖∫ x in Set.Ioi L_t,
      Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I) *
        (Complex.exp (-((x : ℂ) + (r_sign : ℂ) * Complex.I) / (k : ℂ)) ^ n *
          g (Complex.exp (-((x : ℂ) + (r_sign : ℂ) * Complex.I) / (k : ℂ)))) *
        Complex.exp (Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I) * t₀)‖ ≤
      (1 / (-Real.cos (β - η))) * (Real.exp L + (1 + s) / ‖t₀‖) * C_g *
        Real.exp (Real.exp L * ‖t₀‖) * (Real.exp 1 * ‖t₀‖) ^ s / Real.Gamma (1 + s) := by
  intro s L_t
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hβ_pos : 0 < β := lt_trans (by positivity) hβ1
  have ht₀_pos : 0 < ‖t₀‖ := ht₀.1
  have hc_pos : 0 < -Real.cos (β - η) :=
    neg_pos.mpr (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith))
  have hs_nn : 0 ≤ s := div_nonneg (Nat.cast_nonneg n) hk_pos.le
  have hL_le : L ≤ L_t := le_max_left _ _
  have hLt_r₀ : Real.exp (-L_t / (k : ℝ)) < r₀ :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hL_le) hk_pos.le)) hL
  let R_t : ℝ := Real.exp L_t
  have hRt_pos : 0 < R_t := Real.exp_pos L_t
  have hRt_ge : (1 + s) / ‖t₀‖ ≤ R_t := by
    have hRt_eq : R_t = max (Real.exp L) ((1 + s) / ‖t₀‖) := by
      dsimp [R_t, L_t, s]; rw [Real.exp_strictMono.monotone.map_max, Real.exp_log (div_pos (by linarith) ht₀_pos)]
    rw [hRt_eq]; exact le_max_right _ _
  have hpow_norm : ∀ ζ : ℂ, ‖Complex.exp (-ζ / (k : ℂ)) ^ n‖ = Real.exp (-s * ζ.re) := fun ζ => by
    rw [norm_pow, Complex.norm_exp, ← Real.exp_nat_mul, neg_div_nat_re]; congr 1; dsimp [s]; ring
  have hR_pow : Real.exp (-s * L_t) ≤ ‖t₀‖ ^ s / Real.Gamma (1 + s) := by
    have h1 : Real.exp (-s * L_t) = R_t ^ (-s) := by
      rw [show R_t = Real.exp L_t from rfl, ← Real.exp_mul]; congr 1; ring
    have h2 : R_t ^ (-s) ≤ ((1 + s) / ‖t₀‖) ^ (-s) := by
      rw [Real.rpow_neg hRt_pos.le, Real.rpow_neg (div_pos (by linarith) ht₀_pos).le]
      exact inv_anti₀ (Real.rpow_pos_of_pos (div_pos (by linarith) ht₀_pos) _)
        (Real.rpow_le_rpow (div_pos (by linarith) ht₀_pos).le hRt_ge hs_nn)
    have h3 : ((1 + s) / ‖t₀‖) ^ (-s) = ‖t₀‖ ^ s / (1 + s) ^ s := by
      rw [Real.rpow_neg (div_pos (by linarith) ht₀_pos).le,
        Real.div_rpow (by linarith) ht₀_pos.le, inv_div]
    have h4 : ‖t₀‖ ^ s / (1 + s) ^ s ≤ ‖t₀‖ ^ s / Real.Gamma (1 + s) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg ht₀_pos.le s)
        (Real.Gamma_pos_of_pos (by linarith)) (gamma_one_add_le_pow hs_nn)
    linarith [h1, h2, h3, h4]
  have hfac_pos : 0 < Real.exp L + (1 + s) / ‖t₀‖ := by positivity
  let F' : ℂ → ℂ := fun ζ =>
    Complex.exp ζ * (Complex.exp (-ζ / (k : ℂ)) ^ n * g (Complex.exp (-ζ / (k : ℂ)))) *
      Complex.exp (Complex.exp ζ * t₀)
  have hdom_int : IntegrableOn (fun x : ℝ =>
      (Real.exp (-s * L_t) * C_g) * (Real.exp x * Real.exp (-((-Real.cos (β - η)) * ‖t₀‖) * Real.exp x)))
      (Set.Ioi L_t) := by
    have h := (integrableOn_exp_linear_sub_exp (L := L_t) zero_lt_one (mul_pos hc_pos ht₀_pos) 1).const_mul
      (Real.exp (-s * L_t) * C_g)
    refine IntegrableOn.congr_fun h (fun x _ => ?_) measurableSet_Ioi
    rw [one_mul, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, ← neg_mul]
  have hpt_bd : ∀ x ∈ Set.Ioi L_t, ‖F' ((x : ℂ) + (r_sign : ℂ) * Complex.I)‖ ≤
      (Real.exp (-s * L_t) * C_g) * (Real.exp x * Real.exp (-((-Real.cos (β - η)) * ‖t₀‖) * Real.exp x)) := fun x hx => by
    have hmem := exp_neg_div_mem_openSector (ζ := (x : ℂ) + (r_sign : ℂ) * Complex.I) hk hLt_r₀ hβ_pos hβ_kδ hβ2
      (by simp; exact le_of_lt (Set.mem_Ioi.mp hx))
      (by simp; rcases hrs with rfl | rfl <;> simp [abs_of_pos hβ_pos])
    dsimp [F']
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp, hpow_norm, Complex.norm_exp]
    have hxre : ((x : ℂ) + (r_sign : ℂ) * Complex.I).re = x := by simp
    rw [hxre]
    have hpow_le : Real.exp (-s * x) ≤ Real.exp (-s * L_t) :=
      Real.exp_le_exp.mpr (by nlinarith [le_of_lt (Set.mem_Ioi.mp hx)])
    have hre := re_exp_mul_le_on_ray hβ1 hβ2 hη_pos hη1 hη2 ht₀ x r_sign hrs
    have hexp_re : Real.exp ((Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I) * t₀).re) ≤
        Real.exp (-((-Real.cos (β - η)) * ‖t₀‖) * Real.exp x) :=
      Real.exp_le_exp.mpr (by linarith)
    have h1 : Real.exp x * (Real.exp (-s * x) * ‖g (Complex.exp (-((x : ℂ) + (r_sign : ℂ) * Complex.I) / (k : ℂ)))‖) *
        Real.exp ((Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I) * t₀).re) ≤
        (Real.exp x * (Real.exp (-s * L_t) * C_g)) * Real.exp (-((-Real.cos (β - η)) * ‖t₀‖) * Real.exp x) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul hpow_le (hg_bd _ hmem) (norm_nonneg _)
        (Real.exp_pos (-s * L_t)).le) (Real.exp_pos x).le) hexp_re
        (Real.exp_pos ((Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I) * t₀).re)).le
        (mul_nonneg (Real.exp_pos x).le (mul_nonneg (Real.exp_pos (-s * L_t)).le hC_g))
    calc _ ≤ (Real.exp x * (Real.exp (-s * L_t) * C_g)) * Real.exp (-((-Real.cos (β - η)) * ‖t₀‖) * Real.exp x) := h1
      _ = (Real.exp (-s * L_t) * C_g) * (Real.exp x * Real.exp (-((-Real.cos (β - η)) * ‖t₀‖) * Real.exp x)) := by ring
  have hF'_int : IntegrableOn (fun x : ℝ => F' ((x : ℂ) + (r_sign : ℂ) * Complex.I)) (Set.Ioi L_t) :=
    hankelBorel_deriv_ray_integrable hk hLt_r₀ hβ_pos hβ2 hβ_kδ hg_diff n t₀ r_sign hrs hdom_int hpt_bd
  have h1 : ‖∫ x in Set.Ioi L_t, F' ((x : ℂ) + (r_sign : ℂ) * Complex.I)‖ ≤
      ∫ x in Set.Ioi L_t,
        (Real.exp (-s * L_t) * C_g) * (Real.exp x * Real.exp (-((-Real.cos (β - η)) * ‖t₀‖) * Real.exp x)) :=
    le_trans (norm_integral_le_integral_norm _)
      (setIntegral_mono_on hF'_int.norm hdom_int measurableSet_Ioi hpt_bd)
  have h2 : ∫ x in Set.Ioi L_t,
      (Real.exp (-s * L_t) * C_g) * (Real.exp x * Real.exp (-((-Real.cos (β - η)) * ‖t₀‖) * Real.exp x)) ≤
      (1 / (-Real.cos (β - η))) * (1 / ‖t₀‖) * Real.exp (-s * L_t) * C_g := by
    rw [integral_const_mul, integral_Ioi_exp_mul_exp_neg_exp (L := L_t) (mul_pos hc_pos ht₀_pos)]
    have hnum : Real.exp (-((-Real.cos (β - η)) * ‖t₀‖) * R_t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [mul_pos hc_pos ht₀_pos, hRt_pos])
    have hfrac : Real.exp (-((-Real.cos (β - η)) * ‖t₀‖) * R_t) / ((-Real.cos (β - η)) * ‖t₀‖) ≤
        (1 / (-Real.cos (β - η))) * (1 / ‖t₀‖) := by
      rw [show (1 / (-Real.cos (β - η))) * (1 / ‖t₀‖) = 1 / ((-Real.cos (β - η)) * ‖t₀‖) by ring]
      exact div_le_div_of_nonneg_right hnum (mul_pos hc_pos ht₀_pos).le
    have hmul := mul_le_mul_of_nonneg_left hfrac (mul_nonneg (Real.exp_pos (-s * L_t)).le hC_g)
    calc _ ≤ (Real.exp (-s * L_t) * C_g) * ((1 / (-Real.cos (β - η))) * (1 / ‖t₀‖)) := hmul
      _ = (1 / (-Real.cos (β - η))) * (1 / ‖t₀‖) * Real.exp (-s * L_t) * C_g := by ring
  have hinv_le : 1 / ‖t₀‖ ≤ Real.exp L + (1 + s) / ‖t₀‖ := by
    have : 1 / ‖t₀‖ ≤ (1 + s) / ‖t₀‖ := div_le_div_of_nonneg_right (by linarith) ht₀_pos.le
    linarith [Real.exp_pos L]
  have h3 : Real.exp (-s * L_t) ≤ Real.exp (Real.exp L * ‖t₀‖) * (Real.exp 1 * ‖t₀‖) ^ s / Real.Gamma (1 + s) := by
    have hexp1 : (1 : ℝ) ≤ Real.exp (Real.exp L * ‖t₀‖) := Real.one_le_exp (by positivity)
    have he1s : (1 : ℝ) ≤ (Real.exp 1) ^ s := Real.one_le_rpow (Real.one_le_exp zero_le_one) hs_nn
    rw [Real.mul_rpow (Real.exp_pos 1).le ht₀_pos.le]
    have hmul_ge : ‖t₀‖ ^ s ≤ Real.exp (Real.exp L * ‖t₀‖) * ((Real.exp 1) ^ s * ‖t₀‖ ^ s) := by
      nlinarith [Real.rpow_nonneg ht₀_pos.le s,
        mul_le_mul_of_nonneg_right he1s (Real.rpow_nonneg ht₀_pos.le s)]
    exact le_trans hR_pow (div_le_div_of_nonneg_right hmul_ge (Real.Gamma_pos_of_pos (by linarith)).le)
  have h4 : (1 / ‖t₀‖) * Real.exp (-s * L_t) ≤
      (Real.exp L + (1 + s) / ‖t₀‖) * (Real.exp (Real.exp L * ‖t₀‖) * (Real.exp 1 * ‖t₀‖) ^ s / Real.Gamma (1 + s)) :=
    mul_le_mul hinv_le h3 (Real.exp_pos (-s * L_t)).le hfac_pos.le
  have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg (div_nonneg zero_le_one hc_pos.le) hC_g)
  calc _ ≤ _ := h1
    _ ≤ _ := h2
    _ = (1 / (-Real.cos (β - η)) * C_g) * ((1 / ‖t₀‖) * Real.exp (-s * L_t)) := by ring
    _ ≤ _ := h5
    _ = (1 / (-Real.cos (β - η))) * (Real.exp L + (1 + s) / ‖t₀‖) * C_g *
          Real.exp (Real.exp L * ‖t₀‖) * (Real.exp 1 * ‖t₀‖) ^ s / Real.Gamma (1 + s) := by ring

private lemma hankelBorel_deriv_bound_aux {k : ℕ} (hk : 0 < k) {r₀ δ L β C_g : ℝ} {g : ℂ → ℂ}
    (hL : Real.exp (-L / (k : ℝ)) < r₀) (hβ1 : Real.pi / 2 < β) (hβ2 : β < Real.pi)
    (hβ_kδ : β < (k : ℝ) * δ) (hC_g : 0 ≤ C_g)
    (hg_diff : DifferentiableOn ℂ g (openSector 0 r₀ δ))
    (hg_bd : ∀ z ∈ openSector 0 r₀ δ, ‖g z‖ ≤ C_g)
    {η : ℝ} (hη_pos : 0 < η) (hη1 : η ≤ (β - Real.pi / 2) / 2) (hη2 : η ≤ (Real.pi - β) / 2)
    (n : ℕ) {t₀ : ℂ} (ht₀ : t₀ ∈ openOuterSector 0 η) :
    let L_t : ℝ := max L (Real.log ((1 + (n : ℝ) / (k : ℝ)) / ‖t₀‖))
    ‖hankelIntegral L_t β (fun ζ =>
      Complex.exp ζ * (Complex.exp (-ζ / (k : ℂ)) ^ n * g (Complex.exp (-ζ / (k : ℂ)))) *
        Complex.exp (Complex.exp ζ * t₀))‖ ≤
      ((2 * β * Real.exp 1 + 2 / (-Real.cos (β - η))) / (2 * Real.pi)) *
        (Real.exp L + (1 + (n : ℝ) / (k : ℝ)) / ‖t₀‖) * C_g *
        Real.exp (Real.exp L * ‖t₀‖) *
        (Real.exp 1 * ‖t₀‖) ^ ((n : ℝ) / (k : ℝ)) / Real.Gamma (1 + (n : ℝ) / (k : ℝ)) := by
  intro L_t
  let s : ℝ := (n : ℝ) / (k : ℝ)
  let F' : ℂ → ℂ := fun ζ =>
    Complex.exp ζ * (Complex.exp (-ζ / (k : ℂ)) ^ n * g (Complex.exp (-ζ / (k : ℂ)))) *
      Complex.exp (Complex.exp ζ * t₀)
  have harc := hankelBorel_deriv_arc_bound hk hL hβ1 hβ2 hβ_kδ hC_g hg_bd n ht₀
  have hray_pos := hankelBorel_deriv_ray_bound hk hL hβ1 hβ2 hβ_kδ hC_g hg_diff hg_bd
    hη_pos hη1 hη2 n ht₀ β (Or.inl rfl)
  have hray_neg := hankelBorel_deriv_ray_bound hk hL hβ1 hβ2 hβ_kδ hC_g hg_diff hg_bd
    hη_pos hη1 hη2 n ht₀ (-β) (Or.inr rfl)
  have htri : ‖hankelIntegral L_t β F'‖ ≤ (2 * Real.pi)⁻¹ *
      (‖Complex.I * ∫ y in (-β)..β, F' ((L_t : ℂ) + (y : ℂ) * Complex.I)‖ +
       ‖∫ x in Set.Ioi L_t, F' ((x : ℂ) + (β : ℂ) * Complex.I)‖ +
       ‖∫ x in Set.Ioi L_t, F' ((x : ℂ) + ((-β : ℝ) : ℂ) * Complex.I)‖) := by
    simp only [hankelIntegral]
    rw [norm_mul, norm_inv]
    have hnorm_2pi : ‖(2 : ℂ) * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_I, mul_one]
    rw [hnorm_2pi]
    exact mul_le_mul_of_nonneg_left (le_trans (norm_sub_le _ _) (add_le_add (norm_add_le _ _) le_rfl))
      (inv_nonneg.mpr (by positivity))
  have hsum_le := add_le_add (add_le_add harc hray_pos) hray_neg
  have hfin := le_trans htri (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (by positivity)))
  have heq : (2 * Real.pi)⁻¹ *
      (2 * β * Real.exp 1 * (Real.exp L + (1 + s) / ‖t₀‖) * C_g * Real.exp (Real.exp L * ‖t₀‖) *
        (Real.exp 1 * ‖t₀‖) ^ s / Real.Gamma (1 + s) +
       1 / -Real.cos (β - η) * (Real.exp L + (1 + s) / ‖t₀‖) * C_g * Real.exp (Real.exp L * ‖t₀‖) *
        (Real.exp 1 * ‖t₀‖) ^ s / Real.Gamma (1 + s) +
       1 / -Real.cos (β - η) * (Real.exp L + (1 + s) / ‖t₀‖) * C_g * Real.exp (Real.exp L * ‖t₀‖) *
        (Real.exp 1 * ‖t₀‖) ^ s / Real.Gamma (1 + s)) =
      ((2 * β * Real.exp 1 + 2 / (-Real.cos (β - η))) / (2 * Real.pi)) *
        (Real.exp L + (1 + s) / ‖t₀‖) * C_g * Real.exp (Real.exp L * ‖t₀‖) *
        (Real.exp 1 * ‖t₀‖) ^ s / Real.Gamma (1 + s) := by ring
  rw [heq] at hfin; exact hfin

/-- Holomorphy and explicit derivative bound for `hankelBorel k L β (fun w => w^n * g w)` on
`openOuterSector 0 η`, enabling Weierstrass M-test via `hasDerivAt_tsum_of_isPreconnected`. -/
theorem hankelBorel_hasDerivAt_and_bound {k : ℕ} (hk : 0 < k) {r₀ δ L β C_g : ℝ} {g : ℂ → ℂ}
    (hL : Real.exp (-L / (k : ℝ)) < r₀) (hβ1 : Real.pi / 2 < β) (hβ2 : β < Real.pi)
    (hβ_kδ : β < (k : ℝ) * δ) (hC_g : 0 ≤ C_g)
    (hg_diff : DifferentiableOn ℂ g (openSector 0 r₀ δ))
    (hg_bd : ∀ z ∈ openSector 0 r₀ δ, ‖g z‖ ≤ C_g)
    {η : ℝ} (hη_pos : 0 < η) (hη1 : η ≤ (β - Real.pi / 2) / 2) (hη2 : η ≤ (Real.pi - β) / 2)
    (n : ℕ) {t₀ : ℂ} (ht₀ : t₀ ∈ openOuterSector 0 η) :
    ∃ D : ℂ, HasDerivAt (hankelBorel k L β (fun w => w ^ n * g w)) D t₀ ∧
      ‖D‖ ≤ ((2 * β * Real.exp 1 + 2 / (-Real.cos (β - η))) / (2 * Real.pi)) *
        (Real.exp L + (1 + (n : ℝ) / (k : ℝ)) / ‖t₀‖) * C_g *
        Real.exp (Real.exp L * ‖t₀‖) *
        (Real.exp 1 * ‖t₀‖) ^ ((n : ℝ) / (k : ℝ)) / Real.Gamma (1 + (n : ℝ) / (k : ℝ)) :=
  ⟨_, hankelBorel_hasDerivAt_aux hk hL hβ1 hβ2 hβ_kδ hC_g hg_diff hg_bd hη_pos hη1 hη2 n ht₀ (le_max_left _ _),
    hankelBorel_deriv_bound_aux hk hL hβ1 hβ2 hβ_kδ hC_g hg_diff hg_bd hη_pos hη1 hη2 n ht₀⟩

/-- Limit of the antiderivative difference `H(X + iβ) - H(X - iβ) → 2πi` as `X → +∞`. -/
private lemma hankelIntegral_one_div_sub_exp_tendsto_rhs {β u : ℝ} (hβ1 : Real.pi / 2 < β)
    (hβ2 : β < Real.pi) (hu_pos : 0 < u) :
    let H : ℂ → ℂ := fun ζ => ζ - Complex.log ((u : ℂ) - Complex.exp ζ)
    Filter.Tendsto (fun X : ℝ =>
      H ((X : ℂ) + (β : ℂ) * Complex.I) - H ((X : ℂ) + ((-β : ℝ) : ℂ) * Complex.I))
      Filter.atTop (𝓝 (2 * (Real.pi : ℂ) * Complex.I)) := by
  intro H
  have hcos_neg : Real.cos β < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hβ1 (by linarith [Real.pi_pos])
  have hre_pos_ray : ∀ X : ℝ,
      (-Real.cos β) * Real.exp X ≤ ((u : ℂ) - Complex.exp ((X : ℂ) + (β : ℂ) * Complex.I)).re := fun X => by
    rw [Complex.sub_re, Complex.ofReal_re, Complex.exp_add, Complex.mul_re,
      Complex.exp_ofReal_re, Complex.exp_ofReal_im, Complex.exp_mul_I]
    simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
      Complex.I_re, Complex.sin_ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul]
    linarith
  have hconj : ∀ X : ℝ,
      starRingEnd ℂ ((u : ℂ) - Complex.exp ((X : ℂ) + (β : ℂ) * Complex.I)) =
        (u : ℂ) - Complex.exp ((X : ℂ) + ((-β : ℝ) : ℂ) * Complex.I) := fun X => by
    rw [map_sub, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
    ring
  have hdiff_eq : ∀ X : ℝ,
      H ((X : ℂ) + (β : ℂ) * Complex.I) - H ((X : ℂ) + ((-β : ℝ) : ℂ) * Complex.I) =
        2 * (β : ℂ) * Complex.I -
          (2 * (Complex.arg ((u : ℂ) - Complex.exp ((X : ℂ) + (β : ℂ) * Complex.I)) : ℂ)) * Complex.I := fun X => by
    let w : ℂ := (u : ℂ) - Complex.exp ((X : ℂ) + (β : ℂ) * Complex.I)
    have hre_w : 0 < w.re := lt_of_lt_of_le (mul_pos (neg_pos.mpr hcos_neg) (Real.exp_pos X))
      (hre_pos_ray X)
    have harg_ne_pi : Complex.arg w ≠ Real.pi := by
      intro hpi; have := (Complex.arg_eq_pi_iff.mp hpi).1; linarith
    have harg_c : Complex.arg (starRingEnd ℂ w) = -Complex.arg w := by
      rw [Complex.arg_conj]; simp [harg_ne_pi]
    have hlog_sub : Complex.log w - Complex.log (starRingEnd ℂ w) =
        (2 * (Complex.arg w : ℂ)) * Complex.I := by
      apply Complex.ext
      · simp [Complex.log_re]
      · simp [Complex.log_im, harg_c]; ring
    dsimp only [H]
    rw [← hconj X, Complex.ofReal_neg]
    linear_combination -hlog_sub
  have harg_tend : Filter.Tendsto (fun X : ℝ =>
      Complex.arg ((u : ℂ) - Complex.exp ((X : ℂ) + (β : ℂ) * Complex.I)))
      Filter.atTop (𝓝 (β - Real.pi)) := by
    have hscaled : Filter.Tendsto (fun X : ℝ =>
        ((Real.exp (-X) : ℝ) : ℂ) * ((u : ℂ) - Complex.exp ((X : ℂ) + (β : ℂ) * Complex.I)))
        Filter.atTop (𝓝 (-Complex.exp ((β : ℂ) * Complex.I))) := by
      have hrew : ∀ X : ℝ,
          ((Real.exp (-X) : ℝ) : ℂ) * ((u : ℂ) - Complex.exp ((X : ℂ) + (β : ℂ) * Complex.I)) =
            ((u * Real.exp (-X) : ℝ) : ℂ) - Complex.exp ((β : ℂ) * Complex.I) := fun X => by
        rw [mul_sub, Complex.ofReal_mul]
        congr 1
        · ring
        · rw [Complex.ofReal_exp, Complex.ofReal_neg, Complex.exp_add, ← mul_assoc, ← Complex.exp_add,
            neg_add_cancel, Complex.exp_zero, one_mul]
      simp_rw [hrew]
      have h0 : Filter.Tendsto (fun X : ℝ => u * Real.exp (-X)) Filter.atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot).const_mul u
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp h0).sub tendsto_const_nhds
    have hlim_re : 0 < (-Complex.exp ((β : ℂ) * Complex.I)).re := by
      rw [Complex.neg_re, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
        Complex.sin_ofReal_re, Complex.I_re, Complex.sin_ofReal_im, Complex.I_im]
      simp only [mul_zero, mul_one, sub_zero, add_zero]; linarith
    have harg_lim : Complex.arg (-Complex.exp ((β : ℂ) * Complex.I)) = β - Real.pi := by
      have heq : -Complex.exp ((β : ℂ) * Complex.I) = Complex.exp (((β - Real.pi : ℝ) : ℂ) * Complex.I) := by
        rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
      rw [heq, Complex.arg_exp]
      have him : (((β - Real.pi : ℝ) : ℂ) * Complex.I).im = β - Real.pi := by simp
      rw [him, toIocMod_eq_self]
      exact ⟨by linarith, by linarith⟩
    have hcomp := (Complex.continuousAt_arg (Or.inl hlim_re)).tendsto.comp hscaled
    rw [harg_lim] at hcomp
    exact hcomp.congr fun X => Complex.arg_real_mul _ (Real.exp_pos (-X))
  have hlim_eq : 2 * (β : ℂ) * Complex.I - (2 * ((β - Real.pi : ℝ) : ℂ)) * Complex.I =
      2 * (Real.pi : ℂ) * Complex.I := by push_cast; ring
  have hlim2 : Filter.Tendsto (fun X : ℝ =>
      2 * (β : ℂ) * Complex.I -
        (2 * (Complex.arg ((u : ℂ) - Complex.exp ((X : ℂ) + (β : ℂ) * Complex.I)) : ℂ)) * Complex.I)
      Filter.atTop (𝓝 (2 * (Real.pi : ℂ) * Complex.I)) := by
    rw [← hlim_eq]
    exact tendsto_const_nhds.sub
      (((Complex.continuous_ofReal.continuousAt.tendsto.comp harg_tend).const_mul (2 : ℂ)).mul_const Complex.I)
  exact hlim2.congr fun X => (hdiff_eq X).symm

/-- Derivative of the antiderivative `H(ζ) = ζ - log(u - exp ζ)` where `Re(u - exp ζ) > 0`. -/
private lemma hankelIntegral_one_div_sub_exp_deriv_H {u : ℝ} {ζ : ℂ}
    (hre : 0 < ((u : ℂ) - Complex.exp ζ).re) :
    HasDerivAt (fun ξ : ℂ => ξ - Complex.log ((u : ℂ) - Complex.exp ξ))
      ((u : ℂ) / ((u : ℂ) - Complex.exp ζ)) ζ := by
  have hne : (u : ℂ) - Complex.exp ζ ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hre; linarith
  have hslit : (u : ℂ) - Complex.exp ζ ∈ Complex.slitPlane := Or.inl hre
  have h1 : HasDerivAt (fun ξ : ℂ => (u : ℂ) - Complex.exp ξ) (-Complex.exp ζ) ζ := by
    have hrew : (fun ξ : ℂ => (u : ℂ) - Complex.exp ξ) = (fun ξ : ℂ => (u : ℂ) + (-1 : ℂ) * Complex.exp ξ) := by
      funext ξ; ring
    rw [hrew, hasDerivAt_const_add_iff]
    simpa using (Complex.hasDerivAt_exp ζ).const_mul (-1 : ℂ)
  have h2 := (Complex.hasDerivAt_log hslit).comp ζ h1
  have h3 : HasDerivAt (fun ξ : ℂ => ξ - Complex.log ((u : ℂ) - Complex.exp ξ))
      (1 - ((u : ℂ) - Complex.exp ζ)⁻¹ * (-Complex.exp ζ)) ζ :=
    ((hasDerivAt_id ζ).sub h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hval : 1 - ((u : ℂ) - Complex.exp ζ)⁻¹ * (-Complex.exp ζ) = (u : ℂ) / ((u : ℂ) - Complex.exp ζ) := by
    rw [eq_div_iff hne]
    linear_combination (Complex.exp ζ) * (inv_mul_cancel₀ hne)
  rwa [hval] at h3

/-- Ray integrability of `u / (u - exp(x ± iβ))` on `(L, ∞)`. -/
private lemma hankelIntegral_one_div_sub_exp_ray_int {L β u : ℝ} (hβ1 : Real.pi / 2 < β) (hβ2 : β < Real.pi)
    (hu : Real.exp L < u) (r_sign : ℝ) (hrs : r_sign = β ∨ r_sign = -β) :
    IntegrableOn (fun x : ℝ => (u : ℂ) / ((u : ℂ) - Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I)))
      (Set.Ioi L) := by
  have hu_pos : 0 < u := lt_trans (Real.exp_pos L) hu
  have hcos_neg : Real.cos β < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hβ1 (by linarith [Real.pi_pos])
  have hc_pos : 0 < -Real.cos β := neg_pos.mpr hcos_neg
  have hre_pos_ray : ∀ x : ℝ,
      (-Real.cos β) * Real.exp x ≤ ((u : ℂ) - Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I)).re := fun x => by
    rw [Complex.sub_re, Complex.ofReal_re, Complex.exp_add, Complex.mul_re,
      Complex.exp_ofReal_re, Complex.exp_ofReal_im, Complex.exp_mul_I]
    simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
      Complex.I_re, Complex.sin_ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul]
    rcases hrs with rfl | rfl
    · linarith
    · rw [Real.cos_neg]; linarith
  have hdom : IntegrableOn (fun x : ℝ => (u / (-Real.cos β)) * Real.exp (-x)) (Set.Ioi L) :=
    (integrableOn_exp_neg_Ioi L).const_mul _
  have hden_cont : ContinuousOn (fun x : ℝ => (u : ℂ) - Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I))
      (Set.Ioi L) :=
    continuousOn_const.sub (Complex.continuous_exp.comp (Complex.continuous_ofReal.add continuous_const)).continuousOn
  have hinv_cont : ContinuousOn (fun x : ℝ => ((u : ℂ) - Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I))⁻¹)
      (Set.Ioi L) :=
    hden_cont.inv₀ fun x _ h0 => by
      have := hre_pos_ray x; rw [h0, Complex.zero_re] at this; nlinarith [Real.exp_pos x, hc_pos]
  have hcont : ContinuousOn (fun x : ℝ =>
      (u : ℂ) / ((u : ℂ) - Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I))) (Set.Ioi L) := by
    simp_rw [div_eq_mul_inv]
    exact continuousOn_const.mul hinv_cont
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hu_pos.le]
  have hlo : (-Real.cos β) * Real.exp x ≤ ‖(u : ℂ) - Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I)‖ :=
    le_trans (hre_pos_ray x) (Complex.re_le_norm _)
  have h1 := div_le_div_of_nonneg_left hu_pos.le (mul_pos (neg_pos.mpr hcos_neg) (Real.exp_pos x)) hlo
  calc u / ‖(u : ℂ) - Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I)‖
      ≤ u / ((-Real.cos β) * Real.exp x) := h1
    _ = (u / (-Real.cos β)) * Real.exp (-x) := by
        rw [Real.exp_neg, div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring

/-- Exact contour integral `hankelIntegral L β (fun ζ => u / (u - exp ζ)) = 1` for real `u > e^L`
via exact antiderivative `H(ζ) = ζ - log(u - exp ζ)` on the right half-plane `Re(u - exp ζ) > 0`. -/
private lemma hankelIntegral_one_div_sub_exp {L β u : ℝ} (hβ1 : Real.pi / 2 < β) (hβ2 : β < Real.pi)
    (hu : Real.exp L < u) :
    hankelIntegral L β (fun ζ => (u : ℂ) / ((u : ℂ) - Complex.exp ζ)) = 1 := by
  have hu_pos : 0 < u := lt_trans (Real.exp_pos L) hu
  have hcos_neg : Real.cos β < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hβ1 (by linarith [Real.pi_pos])
  let H : ℂ → ℂ := fun ζ => ζ - Complex.log ((u : ℂ) - Complex.exp ζ)
  have hre_pos_vert : ∀ y : ℝ, 0 < ((u : ℂ) - Complex.exp ((L : ℂ) + (y : ℂ) * Complex.I)).re := fun y => by
    rw [Complex.sub_re, Complex.ofReal_re, Complex.exp_add, Complex.mul_re,
      Complex.exp_ofReal_re, Complex.exp_ofReal_im, Complex.exp_mul_I]
    simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
      Complex.I_re, Complex.sin_ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul]
    nlinarith [Real.cos_le_one y, Real.exp_pos L]
  have hre_pos_ray : ∀ (x r_sign : ℝ), (r_sign = β ∨ r_sign = -β) →
      (-Real.cos β) * Real.exp x ≤ ((u : ℂ) - Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I)).re := fun x r_sign hrs => by
    rw [Complex.sub_re, Complex.ofReal_re, Complex.exp_add, Complex.mul_re,
      Complex.exp_ofReal_re, Complex.exp_ofReal_im, Complex.exp_mul_I]
    simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
      Complex.I_re, Complex.sin_ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul]
    rcases hrs with rfl | rfl
    · linarith
    · rw [Real.cos_neg]; linarith
  have hv_eq : Complex.I * (∫ y in (-β)..β, (u : ℂ) / ((u : ℂ) - Complex.exp ((L : ℂ) + (y : ℂ) * Complex.I))) =
      H ((L : ℂ) + (β : ℂ) * Complex.I) - H ((L : ℂ) + ((-β : ℝ) : ℂ) * Complex.I) := by
    rw [← intervalIntegral.integral_const_mul]
    have hdy : ∀ y ∈ Set.uIcc (-β) β, HasDerivAt (fun s : ℝ => H ((L : ℂ) + (s : ℂ) * Complex.I))
        (Complex.I * ((u : ℂ) / ((u : ℂ) - Complex.exp ((L : ℂ) + (y : ℂ) * Complex.I)))) y := fun y _ => by
      have hlin : HasDerivAt (fun z : ℂ => (L : ℂ) + z * Complex.I) Complex.I (y : ℂ) := by
        rw [hasDerivAt_const_add_iff]
        simpa using (hasDerivAt_id (y : ℂ)).mul_const Complex.I
      have hcomp := ((hankelIntegral_one_div_sub_exp_deriv_H (hre_pos_vert y)).comp (y : ℂ) hlin).comp_ofReal
      rwa [mul_comm] at hcomp
    have hden_v : ContinuousOn (fun y : ℝ => (u : ℂ) - Complex.exp ((L : ℂ) + (y : ℂ) * Complex.I)) (Set.uIcc (-β) β) :=
      continuousOn_const.sub (Complex.continuous_exp.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).continuousOn
    have hinv_v : ContinuousOn (fun y : ℝ => ((u : ℂ) - Complex.exp ((L : ℂ) + (y : ℂ) * Complex.I))⁻¹)
        (Set.uIcc (-β) β) :=
      hden_v.inv₀ fun y _ h0 => by have := hre_pos_vert y; rw [h0, Complex.zero_re] at this; linarith
    have hfrac_v : ContinuousOn (fun y : ℝ => (u : ℂ) * ((u : ℂ) - Complex.exp ((L : ℂ) + (y : ℂ) * Complex.I))⁻¹)
        (Set.uIcc (-β) β) := continuousOn_const.mul hinv_v
    have hcont : ContinuousOn (fun y : ℝ =>
        Complex.I * ((u : ℂ) / ((u : ℂ) - Complex.exp ((L : ℂ) + (y : ℂ) * Complex.I)))) (Set.uIcc (-β) β) := by
      simp_rw [div_eq_mul_inv]
      exact continuousOn_const.mul hfrac_v
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hdy hcont.intervalIntegrable
  have hray_trunc : ∀ (X : ℝ) (r_sign : ℝ), (r_sign = β ∨ r_sign = -β) →
      ∫ x in L..X, (u : ℂ) / ((u : ℂ) - Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I)) =
        H ((X : ℂ) + (r_sign : ℂ) * Complex.I) - H ((L : ℂ) + (r_sign : ℂ) * Complex.I) := fun X r_sign hrs => by
    have hdx : ∀ x ∈ Set.uIcc L X, HasDerivAt (fun s : ℝ => H ((s : ℂ) + (r_sign : ℂ) * Complex.I))
        ((u : ℂ) / ((u : ℂ) - Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I))) x := fun x _ => by
      have hlin : HasDerivAt (fun z : ℂ => z + (r_sign : ℂ) * Complex.I) 1 (x : ℂ) := by
        have hrew : (fun z : ℂ => z + (r_sign : ℂ) * Complex.I) = (fun z : ℂ => (r_sign : ℂ) * Complex.I + z) := by
          funext z; ring
        rw [hrew, hasDerivAt_const_add_iff]
        exact hasDerivAt_id (x : ℂ)
      have hre : 0 < ((u : ℂ) - Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I)).re :=
        lt_of_lt_of_le (mul_pos (neg_pos.mpr hcos_neg) (Real.exp_pos x)) (hre_pos_ray x r_sign hrs)
      have hcomp := ((hankelIntegral_one_div_sub_exp_deriv_H hre).comp (x : ℂ) hlin).comp_ofReal
      rwa [mul_one] at hcomp
    have hden_r : ContinuousOn (fun x : ℝ => (u : ℂ) - Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I)) (Set.uIcc L X) :=
      continuousOn_const.sub (Complex.continuous_exp.comp (Complex.continuous_ofReal.add continuous_const)).continuousOn
    have hinv_r : ContinuousOn (fun x : ℝ => ((u : ℂ) - Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I))⁻¹)
        (Set.uIcc L X) :=
      hden_r.inv₀ fun x _ h0 => by
        have := hre_pos_ray x r_sign hrs; rw [h0, Complex.zero_re] at this; nlinarith [Real.exp_pos x]
    have hcont : ContinuousOn (fun x : ℝ =>
        (u : ℂ) / ((u : ℂ) - Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I))) (Set.uIcc L X) := by
      simp_rw [div_eq_mul_inv]
      exact continuousOn_const.mul hinv_r
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hdx hcont.intervalIntegrable
  have htend_lhs : Filter.Tendsto (fun X : ℝ =>
      H ((X : ℂ) + (β : ℂ) * Complex.I) - H ((X : ℂ) + ((-β : ℝ) : ℂ) * Complex.I))
      Filter.atTop (𝓝 (Complex.I * (∫ y in (-β)..β, (u : ℂ) / ((u : ℂ) - Complex.exp ((L : ℂ) + (y : ℂ) * Complex.I))) +
        (∫ x in Set.Ioi L, (u : ℂ) / ((u : ℂ) - Complex.exp ((x : ℂ) + (β : ℂ) * Complex.I))) -
        (∫ x in Set.Ioi L, (u : ℂ) / ((u : ℂ) - Complex.exp ((x : ℂ) + ((-β : ℝ) : ℂ) * Complex.I))))) := by
    have ht := intervalIntegral_tendsto_integral_Ioi L
      (hankelIntegral_one_div_sub_exp_ray_int hβ1 hβ2 hu β (Or.inl rfl)) Filter.tendsto_id
    have hb := intervalIntegral_tendsto_integral_Ioi L
      (hankelIntegral_one_div_sub_exp_ray_int hβ1 hβ2 hu (-β) (Or.inr rfl)) Filter.tendsto_id
    have hc : Filter.Tendsto (fun _ : ℝ =>
        Complex.I * (∫ y in (-β)..β, (u : ℂ) / ((u : ℂ) - Complex.exp ((L : ℂ) + (y : ℂ) * Complex.I))))
        Filter.atTop (𝓝 (Complex.I * (∫ y in (-β)..β, (u : ℂ) / ((u : ℂ) - Complex.exp ((L : ℂ) + (y : ℂ) * Complex.I))))) :=
      tendsto_const_nhds
    refine ((hc.add ht).sub hb).congr fun X => ?_
    dsimp only [id_eq]
    rw [hv_eq, hray_trunc X β (Or.inl rfl), hray_trunc X (-β) (Or.inr rfl)]
    ring
  have htend_rhs := hankelIntegral_one_div_sub_exp_tendsto_rhs hβ1 hβ2 hu_pos
  have heq := tendsto_nhds_unique htend_lhs htend_rhs
  simp only [hankelIntegral, heq]
  have h2pi_ne : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  exact inv_mul_cancel₀ h2pi_ne

/-- Cauchy-Goursat rectangle vanishing around the removable singularity `ζ₀ = log u`. -/
private lemma hankelIntegral_removable_rect_zero {k : ℕ} (hk : 0 < k) {r₀ δ L β u X : ℝ} {g : ℂ → ℂ}
    (hL : Real.exp (-L / (k : ℝ)) < r₀) (hβ1 : Real.pi / 2 < β) (hβ2 : β < Real.pi)
    (hβ_kδ : β < (k : ℝ) * δ) (hg_diff : DifferentiableOn ℂ g (openSector 0 r₀ δ))
    (hu : Real.exp L < u) (hX : Real.log u < X) :
    let F : ℂ → ℂ := fun ζ =>
      ((u : ℂ) / ((u : ℂ) - Complex.exp ζ)) *
        (g (Complex.exp (-ζ / (k : ℂ))) - g (Complex.exp (-(Real.log u : ℂ) / (k : ℂ))))
    (∫ x in L..X, F ((x : ℂ) + ((-β : ℝ) : ℂ) * Complex.I)) -
      (∫ x in L..X, F ((x : ℂ) + (β : ℂ) * Complex.I)) +
      Complex.I * (∫ y in (-β)..β, F ((X : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y in (-β)..β, F ((L : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
  intro F
  have hβ_pos : 0 < β := lt_trans (by positivity) hβ1
  have hu_pos : 0 < u := lt_trans (Real.exp_pos L) hu
  let ζ₀ : ℂ := (Real.log u : ℂ)
  have hL_lt_log : L < Real.log u := by rw [← Real.exp_lt_exp, Real.exp_log hu_pos]; exact hu
  have hexp_ζ₀ : Complex.exp ζ₀ = (u : ℂ) := by
    dsimp [ζ₀]; rw [← Complex.ofReal_exp, Real.exp_log hu_pos]
  let h : ℂ → ℂ := fun ζ => g (Complex.exp (-ζ / (k : ℂ)))
  have h_diff_strip : ∀ ζ : ℂ, L ≤ ζ.re → |ζ.im| ≤ β → DifferentiableAt ℂ h ζ := fun ζ hre him =>
    (exp_neg_div_diffAt hk hL hβ_pos hβ_kδ hβ2 hg_diff hre him).comp ζ
      ((differentiableAt_id.neg.div_const (k : ℂ)).cexp)
  have hζ₀_diff : DifferentiableAt ℂ h ζ₀ := h_diff_strip ζ₀ (by simp [ζ₀]; exact le_of_lt hL_lt_log)
    (by simp [ζ₀]; exact hβ_pos.le)
  let F_ext : ℂ → ℂ := fun ζ => if ζ = ζ₀ then -(deriv h ζ₀) else F ζ
  have hF_ext_cont_ζ₀ : ContinuousAt F_ext ζ₀ := by
    have h_sl1 : Filter.Tendsto (fun ζ => (h ζ - h ζ₀) / (ζ - ζ₀)) (𝓝[≠] ζ₀) (𝓝 (deriv h ζ₀)) :=
      hζ₀_diff.hasDerivAt.tendsto_slope.congr fun ζ => slope_def_field h ζ₀ ζ
    have h_sl2 : Filter.Tendsto (fun ζ => (Complex.exp ζ - (u : ℂ)) / (ζ - ζ₀)) (𝓝[≠] ζ₀) (𝓝 (u : ℂ)) := by
      have hd : HasDerivAt Complex.exp (u : ℂ) ζ₀ := by rw [← hexp_ζ₀]; exact Complex.hasDerivAt_exp ζ₀
      exact hd.tendsto_slope.congr fun ζ => by rw [slope_def_field, hexp_ζ₀]
    have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
    have hquot_val : -((u : ℂ) * deriv h ζ₀ / (u : ℂ)) = -(deriv h ζ₀) := by
      rw [mul_div_cancel_left₀ _ hu_ne]
    have hquot : Filter.Tendsto (fun ζ =>
        -((u : ℂ) * ((h ζ - h ζ₀) / (ζ - ζ₀)) / ((Complex.exp ζ - (u : ℂ)) / (ζ - ζ₀))))
        (𝓝[≠] ζ₀) (𝓝 (-(deriv h ζ₀))) := by
      rw [← hquot_val]
      exact ((h_sl1.const_mul (u : ℂ)).div h_sl2 hu_ne).neg
    refine continuousAt_iff_punctured_nhds.mpr ?_
    have hev : ∀ᶠ ζ in 𝓝[≠] ζ₀, F_ext ζ =
        -((u : ℂ) * ((h ζ - h ζ₀) / (ζ - ζ₀)) / ((Complex.exp ζ - (u : ℂ)) / (ζ - ζ₀))) := by
      filter_upwards [self_mem_nhdsWithin] with ζ hne
      have hne' : ζ ≠ ζ₀ := hne
      have hsub : ζ - ζ₀ ≠ 0 := sub_ne_zero.mpr hne'
      dsimp only [F_ext]
      simp only [hne', ↓reduceIte]
      dsimp only [F, h, ζ₀] at hsub ⊢
      rw [← mul_div_assoc, div_div_div_cancel_right₀ hsub, ← div_neg, neg_sub, div_mul_eq_mul_div]
    have hlim := hquot.congr' (hev.mono fun _ h => h.symm)
    simpa [F_ext] using hlim
  let z₀ : ℂ := (L : ℂ) + ((-β : ℝ) : ℂ) * Complex.I
  let w₀ : ℂ := (X : ℂ) + (β : ℂ) * Complex.I
  have hz_re : z₀.re = L := by simp [z₀]
  have hz_im : z₀.im = -β := by simp [z₀]
  have hw_re : w₀.re = X := by simp [w₀]
  have hw_im : w₀.im = β := by simp [w₀]
  have hLX : L ≤ X := le_of_lt (lt_trans hL_lt_log hX)
  have hne_exp : ∀ ζ : ℂ, L ≤ ζ.re → |ζ.im| ≤ β → ζ ≠ ζ₀ → (u : ℂ) - Complex.exp ζ ≠ 0 :=
      fun ζ _ him hne h0 => by
    have hexp_eq : Complex.exp ζ = (u : ℂ) := (sub_eq_zero.mp h0).symm
    have hre_eq : Real.exp ζ.re = u := by
      have := congrArg norm hexp_eq
      rw [Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hu_pos.le] at this; exact this
    have hre_ζ : ζ.re = Real.log u := by rw [← hre_eq, Real.log_exp]
    have him_ζ : ζ.im = 0 := by
      have harg := congrArg Complex.arg hexp_eq
      rw [Complex.arg_ofReal_of_nonneg hu_pos.le, Complex.arg_exp,
        (toIocMod_eq_self (by positivity : (0 : ℝ) < 2 * Real.pi)).mpr ⟨by linarith [(abs_le.mp him).1], by linarith [(abs_le.mp him).2]⟩] at harg
      exact harg
    exact hne (Complex.ext (by simp [ζ₀, hre_ζ]) (by simp [ζ₀, him_ζ]))
  have hF_ext_diff : ∀ ζ : ℂ, L ≤ ζ.re → |ζ.im| ≤ β → ζ ≠ ζ₀ → DifferentiableAt ℂ F_ext ζ :=
      fun ζ hre him hne => by
    have hdF : DifferentiableAt ℂ F ζ :=
      ((differentiableAt_const (u : ℂ)).div ((differentiableAt_const (u : ℂ)).sub Complex.differentiableAt_exp)
        (hne_exp ζ hre him hne)).mul ((h_diff_strip ζ hre him).sub (differentiableAt_const _))
    refine hdF.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hne] with ξ hξ
    dsimp only [F_ext]; simp only [hξ, ↓reduceIte]
  have hF_ext_cont : ContinuousOn F_ext (Set.uIcc z₀.re w₀.re ×ℂ Set.uIcc z₀.im w₀.im) := fun ζ hζ => by
    rw [hz_re, hw_re, hz_im, hw_im, Set.uIcc_of_le hLX, Set.uIcc_of_le (by linarith : -β ≤ β)] at hζ
    have hre : L ≤ ζ.re := hζ.1.1
    have him : |ζ.im| ≤ β := abs_le.mpr ⟨hζ.2.1, hζ.2.2⟩
    by_cases hEq : ζ = ζ₀
    · subst hEq; exact hF_ext_cont_ζ₀.continuousWithinAt
    · exact (hF_ext_diff ζ hre him hEq).continuousAt.continuousWithinAt
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    F_ext z₀ w₀ {ζ₀} (Set.countable_singleton ζ₀) hF_ext_cont fun ζ hζ => by
      have hre : L ≤ ζ.re := by
        have := hζ.1.1; rw [hz_re, hw_re, min_eq_left hLX] at this; exact le_of_lt this.1
      have him : |ζ.im| ≤ β := by
        have := hζ.1.2
        rw [hz_im, hw_im, min_eq_left (by linarith : -β ≤ β), max_eq_right (by linarith : -β ≤ β)] at this
        exact abs_le.mpr ⟨le_of_lt this.1, le_of_lt this.2⟩
      exact hF_ext_diff ζ hre him (by simpa using hζ.2)
  have hne_top : ∀ x : ℝ, (x : ℂ) + (β : ℂ) * Complex.I ≠ ζ₀ := fun x h => by
    have := congrArg Complex.im h; simp [ζ₀] at this; linarith
  have hne_bot : ∀ x : ℝ, (x : ℂ) + ((-β : ℝ) : ℂ) * Complex.I ≠ ζ₀ := fun x h => by
    have := congrArg Complex.im h; simp [ζ₀] at this; linarith
  have hne_left : ∀ y : ℝ, (L : ℂ) + (y : ℂ) * Complex.I ≠ ζ₀ := fun y h => by
    have := congrArg Complex.re h; simp [ζ₀] at this; linarith
  have hne_right : ∀ y : ℝ, (X : ℂ) + (y : ℂ) * Complex.I ≠ ζ₀ := fun y h => by
    have := congrArg Complex.re h; simp [ζ₀] at this; linarith
  rw [hz_re, hw_re, hz_im, hw_im] at hcauchy
  simp only [smul_eq_mul] at hcauchy
  have h1 : ∀ x : ℝ, F_ext ((x : ℂ) + ((-β : ℝ) : ℂ) * Complex.I) = F ((x : ℂ) + ((-β : ℝ) : ℂ) * Complex.I) :=
    fun x => by dsimp only [F_ext]; simp only [hne_bot x, ↓reduceIte]
  have h2 : ∀ x : ℝ, F_ext ((x : ℂ) + (β : ℂ) * Complex.I) = F ((x : ℂ) + (β : ℂ) * Complex.I) :=
    fun x => by dsimp only [F_ext]; simp only [hne_top x, ↓reduceIte]
  have h3 : ∀ y : ℝ, F_ext ((X : ℂ) + (y : ℂ) * Complex.I) = F ((X : ℂ) + (y : ℂ) * Complex.I) :=
    fun y => by dsimp only [F_ext]; simp only [hne_right y, ↓reduceIte]
  have h4 : ∀ y : ℝ, F_ext ((L : ℂ) + (y : ℂ) * Complex.I) = F ((L : ℂ) + (y : ℂ) * Complex.I) :=
    fun y => by dsimp only [F_ext]; simp only [hne_left y, ↓reduceIte]
  simp_rw [h1, h2, h3, h4] at hcauchy
  exact hcauchy

/-- Ray integrability of the removable-singularity Hankel integrand. -/
private lemma hankelIntegral_removable_ray_int {k : ℕ} (hk : 0 < k) {r₀ δ L β C_g u : ℝ} {g : ℂ → ℂ}
    (hL : Real.exp (-L / (k : ℝ)) < r₀) (hβ1 : Real.pi / 2 < β) (hβ2 : β < Real.pi)
    (hβ_kδ : β < (k : ℝ) * δ)
    (hg_diff : DifferentiableOn ℂ g (openSector 0 r₀ δ))
    (hg_bd : ∀ z ∈ openSector 0 r₀ δ, ‖g z‖ ≤ C_g) (hu : Real.exp L < u)
    (r_sign : ℝ) (hrs : r_sign = β ∨ r_sign = -β) :
    IntegrableOn (fun x : ℝ =>
      ((u : ℂ) / ((u : ℂ) - Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I))) *
        (g (Complex.exp (-((x : ℂ) + (r_sign : ℂ) * Complex.I) / (k : ℂ))) -
          g (Complex.exp (-(Real.log u : ℂ) / (k : ℂ))))) (Set.Ioi L) := by
  have hβ_pos : 0 < β := lt_trans (by positivity) hβ1
  have hu_pos : 0 < u := lt_trans (Real.exp_pos L) hu
  have hcos_neg : Real.cos β < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hβ1 (by linarith [Real.pi_pos])
  have hc_pos : 0 < -Real.cos β := neg_pos.mpr hcos_neg
  have hL_lt_log : L < Real.log u := by rw [← Real.exp_lt_exp, Real.exp_log hu_pos]; exact hu
  have hdom : IntegrableOn (fun x : ℝ => (u / (-Real.cos β) * (2 * C_g)) * Real.exp (-x)) (Set.Ioi L) :=
    (integrableOn_exp_neg_Ioi L).const_mul _
  have hre_ge : ∀ x : ℝ, (-Real.cos β) * Real.exp x ≤
      ((u : ℂ) - Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I)).re := fun x => by
    rw [Complex.sub_re, Complex.ofReal_re, Complex.exp_add, Complex.mul_re,
      Complex.exp_ofReal_re, Complex.exp_ofReal_im, Complex.exp_mul_I]
    simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
      Complex.I_re, Complex.sin_ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul]
    rcases hrs with rfl | rfl
    · linarith
    · rw [Real.cos_neg]; linarith
  have hlin : Continuous (fun x : ℝ => (x : ℂ) + (r_sign : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  have hcont_g : ContinuousOn (fun x : ℝ =>
      g (Complex.exp (-((x : ℂ) + (r_sign : ℂ) * Complex.I) / (k : ℂ)))) (Set.Ioi L) :=
    hg_diff.continuousOn.comp (Complex.continuous_exp.comp (hlin.neg.div_const (k : ℂ))).continuousOn fun x hx =>
      exp_neg_div_mem_openSector (ζ := (x : ℂ) + (r_sign : ℂ) * Complex.I) hk hL hβ_pos hβ_kδ hβ2
        (by simp; exact le_of_lt (Set.mem_Ioi.mp hx))
        (by simp; rcases hrs with rfl | rfl <;> simp [abs_of_pos hβ_pos])
  have hden_cont : ContinuousOn (fun x : ℝ => (u : ℂ) - Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I))
      (Set.Ioi L) :=
    continuousOn_const.sub (Complex.continuous_exp.comp hlin).continuousOn
  have hinv_cont : ContinuousOn (fun x : ℝ => ((u : ℂ) - Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I))⁻¹)
      (Set.Ioi L) :=
    hden_cont.inv₀ fun x _ h0 => by
      have := hre_ge x; rw [h0, Complex.zero_re] at this; nlinarith [Real.exp_pos x, hc_pos]
  have hfrac_cont : ContinuousOn (fun x : ℝ =>
      (u : ℂ) / ((u : ℂ) - Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I))) (Set.Ioi L) := by
    simp_rw [div_eq_mul_inv]
    exact continuousOn_const.mul hinv_cont
  have hcont : ContinuousOn (fun x : ℝ =>
      ((u : ℂ) / ((u : ℂ) - Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I))) *
        (g (Complex.exp (-((x : ℂ) + (r_sign : ℂ) * Complex.I) / (k : ℂ))) -
          g (Complex.exp (-(Real.log u : ℂ) / (k : ℂ))))) (Set.Ioi L) :=
    hfrac_cont.mul (hcont_g.sub continuousOn_const)
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hu_pos.le]
  have hmem_x := exp_neg_div_mem_openSector (ζ := (x : ℂ) + (r_sign : ℂ) * Complex.I) hk hL hβ_pos hβ_kδ hβ2
    (by simp; exact le_of_lt (Set.mem_Ioi.mp hx))
    (by simp; rcases hrs with rfl | rfl <;> simp [abs_of_pos hβ_pos])
  have hmem_0 := exp_neg_div_mem_openSector (ζ := (Real.log u : ℂ)) hk hL hβ_pos hβ_kδ hβ2
    (by simp; exact le_of_lt hL_lt_log) (by simp; exact hβ_pos.le)
  have hdiff_bd : ‖g (Complex.exp (-((x : ℂ) + (r_sign : ℂ) * Complex.I) / (k : ℂ))) -
      g (Complex.exp (-(Real.log u : ℂ) / (k : ℂ)))‖ ≤ 2 * C_g := by
    linarith [norm_sub_le (g (Complex.exp (-((x : ℂ) + (r_sign : ℂ) * Complex.I) / (k : ℂ))))
      (g (Complex.exp (-(Real.log u : ℂ) / (k : ℂ)))), hg_bd _ hmem_x, hg_bd _ hmem_0]
  have hfrac := div_le_div_of_nonneg_left hu_pos.le (mul_pos hc_pos (Real.exp_pos x))
    (le_trans (hre_ge x) (Complex.re_le_norm _))
  have hmul := mul_le_mul hfrac hdiff_bd (norm_nonneg _) (by positivity)
  calc _ ≤ (u / ((-Real.cos β) * Real.exp x)) * (2 * C_g) := hmul
    _ = (u / (-Real.cos β) * (2 * C_g)) * Real.exp (-x) := by
        rw [Real.exp_neg, div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring

/-- Right-edge vanishing of the removable-singularity Cauchy rectangle as `X → +∞`. -/
private lemma hankelIntegral_removable_right_tend {k : ℕ} (hk : 0 < k) {r₀ δ L β C_g u : ℝ} {g : ℂ → ℂ}
    (hL : Real.exp (-L / (k : ℝ)) < r₀) (hβ1 : Real.pi / 2 < β) (hβ2 : β < Real.pi)
    (hβ_kδ : β < (k : ℝ) * δ)
    (hg_bd : ∀ z ∈ openSector 0 r₀ δ, ‖g z‖ ≤ C_g) (hu : Real.exp L < u) :
    let F : ℂ → ℂ := fun ζ =>
      ((u : ℂ) / ((u : ℂ) - Complex.exp ζ)) *
        (g (Complex.exp (-ζ / (k : ℂ))) - g (Complex.exp (-(Real.log u : ℂ) / (k : ℂ))))
    Filter.Tendsto (fun X : ℝ => Complex.I * ∫ y in (-β)..β, F ((X : ℂ) + (y : ℂ) * Complex.I))
      Filter.atTop (𝓝 0) := by
  intro F
  have hβ_pos : 0 < β := lt_trans (by positivity) hβ1
  have hu_pos : 0 < u := lt_trans (Real.exp_pos L) hu
  have hL_lt_log : L < Real.log u := by rw [← Real.exp_lt_exp, Real.exp_log hu_pos]; exact hu
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero_norm' ?_ (by
    simpa using (Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot).const_mul (2 * β * (2 * u * (2 * C_g))))
  filter_upwards [Filter.eventually_ge_atTop (max L (Real.log (2 * u)) + 1)] with X hX
  have hXL : L ≤ X := by linarith [le_max_left L (Real.log (2 * u))]
  have hexp_ge : 2 * u ≤ Real.exp X := by
    have hlog_lt : Real.log (2 * u) < X := by linarith [le_max_right L (Real.log (2 * u))]
    exact le_of_lt (lt_of_eq_of_lt (Real.exp_log (by linarith)).symm (Real.exp_lt_exp.mpr hlog_lt))
  rw [norm_norm, norm_mul, Complex.norm_I, one_mul]
  have hbd_y : ∀ y ∈ Set.uIoc (-β) β, ‖F ((X : ℂ) + (y : ℂ) * Complex.I)‖ ≤ (2 * u * (2 * C_g)) * Real.exp (-X) :=
      fun y hy => by
    rw [Set.uIoc_of_le (by linarith)] at hy
    have hmem_X := exp_neg_div_mem_openSector (ζ := (X : ℂ) + (y : ℂ) * Complex.I) hk hL hβ_pos hβ_kδ hβ2
      (by simp; exact hXL) (by simp; exact abs_le.mpr ⟨le_of_lt hy.1, hy.2⟩)
    have hmem_0 := exp_neg_div_mem_openSector (ζ := (Real.log u : ℂ)) hk hL hβ_pos hβ_kδ hβ2
      (by simp; exact le_of_lt hL_lt_log) (by simp; exact hβ_pos.le)
    dsimp [F]
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hu_pos.le]
    have hden_ge : Real.exp X / 2 ≤ ‖(u : ℂ) - Complex.exp ((X : ℂ) + (y : ℂ) * Complex.I)‖ := by
      have h1 := norm_sub_norm_le (Complex.exp ((X : ℂ) + (y : ℂ) * Complex.I)) (u : ℂ)
      rw [norm_sub_rev, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hu_pos.le] at h1
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
        Complex.I_im, mul_zero, mul_one, sub_zero, add_zero] at h1
      linarith
    have hfrac : u / ‖(u : ℂ) - Complex.exp ((X : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 2 * u * Real.exp (-X) := by
      have h1 := div_le_div_of_nonneg_left hu_pos.le (div_pos (Real.exp_pos X) two_pos) hden_ge
      calc u / ‖(u : ℂ) - Complex.exp ((X : ℂ) + (y : ℂ) * Complex.I)‖
          ≤ u / (Real.exp X / 2) := h1
        _ = 2 * u * Real.exp (-X) := by rw [Real.exp_neg, div_div_eq_mul_div, div_eq_mul_inv]; ring
    have hdiff_bd : ‖g (Complex.exp (-((X : ℂ) + (y : ℂ) * Complex.I) / (k : ℂ))) -
        g (Complex.exp (-(Real.log u : ℂ) / (k : ℂ)))‖ ≤ 2 * C_g := by
      linarith [norm_sub_le (g (Complex.exp (-((X : ℂ) + (y : ℂ) * Complex.I) / (k : ℂ))))
        (g (Complex.exp (-(Real.log u : ℂ) / (k : ℂ)))), hg_bd _ hmem_X, hg_bd _ hmem_0]
    have hmul := mul_le_mul hfrac hdiff_bd (norm_nonneg _) (by positivity)
    calc _ ≤ (2 * u * Real.exp (-X)) * (2 * C_g) := hmul
      _ = (2 * u * (2 * C_g)) * Real.exp (-X) := by ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd_y
  rw [show |β - -β| = 2 * β by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by linarith)]] at hint
  calc _ ≤ (2 * u * (2 * C_g)) * Real.exp (-X) * (2 * β) := hint
    _ = 2 * β * (2 * u * (2 * C_g)) * Real.exp (-X) := by ring

/-- Vanishing of the removable-singularity Hankel integral for real `u > e^L`. -/
private lemma hankelIntegral_removable_eq_zero {k : ℕ} (hk : 0 < k) {r₀ δ L β C_g u : ℝ} {g : ℂ → ℂ}
    (hL : Real.exp (-L / (k : ℝ)) < r₀) (hβ1 : Real.pi / 2 < β) (hβ2 : β < Real.pi)
    (hβ_kδ : β < (k : ℝ) * δ)
    (hg_diff : DifferentiableOn ℂ g (openSector 0 r₀ δ))
    (hg_bd : ∀ z ∈ openSector 0 r₀ δ, ‖g z‖ ≤ C_g) (hu : Real.exp L < u) :
    hankelIntegral L β (fun ζ =>
      ((u : ℂ) / ((u : ℂ) - Complex.exp ζ)) *
        (g (Complex.exp (-ζ / (k : ℂ))) - g (Complex.exp (-(Real.log u : ℂ) / (k : ℂ))))) = 0 := by
  let F : ℂ → ℂ := fun ζ =>
    ((u : ℂ) / ((u : ℂ) - Complex.exp ζ)) *
      (g (Complex.exp (-ζ / (k : ℂ))) - g (Complex.exp (-(Real.log u : ℂ) / (k : ℂ))))
  have hlim_sum : Filter.Tendsto (fun X : ℝ =>
      Complex.I * (∫ y in (-β)..β, F ((L : ℂ) + (y : ℂ) * Complex.I)) +
        (∫ x in L..X, F ((x : ℂ) + (β : ℂ) * Complex.I)) -
        (∫ x in L..X, F ((x : ℂ) + ((-β : ℝ) : ℂ) * Complex.I)))
      Filter.atTop (𝓝 (Complex.I * (∫ y in (-β)..β, F ((L : ℂ) + (y : ℂ) * Complex.I)) +
        (∫ x in Set.Ioi L, F ((x : ℂ) + (β : ℂ) * Complex.I)) -
        (∫ x in Set.Ioi L, F ((x : ℂ) + ((-β : ℝ) : ℂ) * Complex.I)))) :=
    (tendsto_const_nhds.add (intervalIntegral_tendsto_integral_Ioi L
      (hankelIntegral_removable_ray_int hk hL hβ1 hβ2 hβ_kδ hg_diff hg_bd hu β (Or.inl rfl))
      Filter.tendsto_id)).sub
      (intervalIntegral_tendsto_integral_Ioi L
        (hankelIntegral_removable_ray_int hk hL hβ1 hβ2 hβ_kδ hg_diff hg_bd hu (-β) (Or.inr rfl))
        Filter.tendsto_id)
  have hlim_eq : Filter.Tendsto (fun X : ℝ =>
      Complex.I * (∫ y in (-β)..β, F ((L : ℂ) + (y : ℂ) * Complex.I)) +
        (∫ x in L..X, F ((x : ℂ) + (β : ℂ) * Complex.I)) -
        (∫ x in L..X, F ((x : ℂ) + ((-β : ℝ) : ℂ) * Complex.I))) Filter.atTop (𝓝 0) := by
    refine (hankelIntegral_removable_right_tend hk hL hβ1 hβ2 hβ_kδ hg_bd hu).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (Real.log u)] with X hX
    linear_combination hankelIntegral_removable_rect_zero hk hL hβ1 hβ2 hβ_kδ hg_diff hu hX
  have hzero := tendsto_nhds_unique hlim_sum hlim_eq
  simp only [hankelIntegral]
  change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    (Complex.I * (∫ y in (-β)..β, F ((L : ℂ) + (y : ℂ) * Complex.I)) +
      (∫ x in Set.Ioi L, F ((x : ℂ) + (β : ℂ) * Complex.I)) -
      (∫ x in Set.Ioi L, F ((x : ℂ) + ((-β : ℝ) : ℂ) * Complex.I))) = 0
  rw [hzero, mul_zero]

private lemma restrict_prod_restrict_eq {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (volume.restrict s).prod (volume.restrict t) = (volume.prod volume).restrict (s ×ˢ t) := by
  ext A hA
  rw [Measure.prod_apply hA, Measure.restrict_apply hA, Measure.prod_apply (hA.inter (hs.prod ht))]
  rw [← MeasureTheory.lintegral_indicator (f := fun x => (volume.restrict t) (Prod.mk x ⁻¹' A)) hs]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ s
  · have hpre : MeasurableSet (Prod.mk x ⁻¹' A) :=
      hA.preimage (by fun_prop : Continuous (fun y : ℝ => (x, y))).measurable
    rw [Set.indicator_of_mem hx, Measure.restrict_apply hpre]
    congr 1; ext y; simp [hx]
  · rw [Set.indicator_of_notMem hx]
    have hempty : Prod.mk x ⁻¹' (A ∩ s ×ˢ t) = ∅ := by ext y; simp [hx]
    rw [hempty]; simp

/-- Fubini product integrability along the vertical Hankel segment for real `u > e^L`. -/
private lemma hankelBorel_laplace_fubini_vert {k : ℕ} (hk : 0 < k) {r₀ δ L β C_g u : ℝ} {g : ℂ → ℂ}
    (hL : Real.exp (-L / (k : ℝ)) < r₀) (hβ1 : Real.pi / 2 < β) (hβ2 : β < Real.pi)
    (hβ_kδ : β < (k : ℝ) * δ) (hC_g : 0 ≤ C_g)
    (hg_diff : DifferentiableOn ℂ g (openSector 0 r₀ δ))
    (hg_bd : ∀ z ∈ openSector 0 r₀ δ, ‖g z‖ ≤ C_g) (hu : Real.exp L < u) :
    Integrable (Function.uncurry fun (y : ℝ) (t : ℝ) =>
      Complex.exp (-(u : ℂ) * (t : ℂ)) *
        (g (Complex.exp (-((L : ℂ) + (y : ℂ) * Complex.I) / (k : ℂ))) *
          Complex.exp (Complex.exp ((L : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ))))
      ((volume.restrict (Set.Ioc (-β) β)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
  have hβ_pos : 0 < β := lt_trans (by positivity) hβ1
  let K : ℂ → ℝ → ℂ := fun ζ t =>
    Complex.exp (-(u : ℂ) * (t : ℂ)) *
      (g (Complex.exp (-ζ / (k : ℂ))) * Complex.exp (Complex.exp ζ * (t : ℂ)))
  have hcont : ContinuousOn (Function.uncurry fun (y : ℝ) (t : ℝ) => K ((L : ℂ) + (y : ℂ) * Complex.I) t)
      (Set.Icc (-β) β ×ˢ Set.Ici (0 : ℝ)) := by
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.mul ?_ (by fun_prop))
    exact hg_diff.continuousOn.comp (by fun_prop) fun p hp =>
      exp_neg_div_mem_openSector (ζ := (L : ℂ) + (p.1 : ℂ) * Complex.I) hk hL hβ_pos hβ_kδ hβ2
        (by simp) (by simp; exact abs_le.mpr hp.1)
  have hmeas : AEStronglyMeasurable (Function.uncurry fun (y : ℝ) (t : ℝ) => K ((L : ℂ) + (y : ℂ) * Complex.I) t)
      ((volume.restrict (Set.Ioc (-β) β)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    rw [restrict_prod_restrict_eq measurableSet_Ioc measurableSet_Ioi]
    exact (hcont.mono (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioi_subset_Ici_self)).aestronglyMeasurable
      (measurableSet_Ioc.prod measurableSet_Ioi)
  rw [integrable_prod_iff hmeas]
  have hint_y : ∀ y ∈ Set.Ioc (-β) β,
      IntegrableOn (fun t : ℝ => K ((L : ℂ) + (y : ℂ) * Complex.I) t) (Set.Ioi 0) := fun y hy => by
    have hdom : IntegrableOn (fun t : ℝ => C_g * Real.exp (-(u - Real.exp L) * t)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul C_g
    have hmem := exp_neg_div_mem_openSector (ζ := (L : ℂ) + (y : ℂ) * Complex.I) hk hL hβ_pos hβ_kδ hβ2
      (by simp) (by simp; exact abs_le.mpr ⟨le_of_lt hy.1, hy.2⟩)
    refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    dsimp [K]
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, mul_left_comm, ← Real.exp_add]
    have hexp_le : (-(u : ℂ) * (t : ℂ)).re + (Complex.exp ((L : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)).re ≤
        -(u - Real.exp L) * t := by
      have h1 : (-(u : ℂ) * (t : ℂ)).re = -u * t := by simp
      have h2 : (Complex.exp ((L : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)).re ≤ Real.exp L * t := by
        calc _ ≤ ‖Complex.exp ((L : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)‖ := Complex.re_le_norm _
          _ = Real.exp L * t := by
            rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]; simp
      linarith
    exact mul_le_mul (hg_bd _ hmem) (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le hC_g
  refine ⟨ae_restrict_of_forall_mem measurableSet_Ioc hint_y, ?_⟩
  refine (integrableOn_const (C := C_g / (u - Real.exp L)) (by simp)).mono'
    (hmeas.norm.integral_prod_right') ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have hmem := exp_neg_div_mem_openSector (ζ := (L : ℂ) + (y : ℂ) * Complex.I) hk hL hβ_pos hβ_kδ hβ2
    (by simp) (by simp; exact abs_le.mpr ⟨le_of_lt hy.1, hy.2⟩)
  have hdom : IntegrableOn (fun t : ℝ => C_g * Real.exp (-(u - Real.exp L) * t)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul C_g
  have hle := setIntegral_mono_on (hint_y y hy).norm hdom measurableSet_Ioi fun t ht => by
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    dsimp [K]
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, mul_left_comm, ← Real.exp_add]
    have hexp_le : (-(u : ℂ) * (t : ℂ)).re + (Complex.exp ((L : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)).re ≤
        -(u - Real.exp L) * t := by
      have h1 : (-(u : ℂ) * (t : ℂ)).re = -u * t := by simp
      have h2 : (Complex.exp ((L : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)).re ≤ Real.exp L * t :=
        le_trans (Complex.re_le_norm _) (by
          rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]; simp)
      linarith
    exact mul_le_mul (hg_bd _ hmem) (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le hC_g
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -(u - Real.exp L) < 0) 0] at hle
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq] at hle
  rwa [mul_one_div] at hle

/-- Fubini product integrability along the horizontal Hankel rays for real `u > e^L`. -/
private lemma hankelBorel_laplace_fubini_ray {k : ℕ} (hk : 0 < k) {r₀ δ L β C_g u : ℝ} {g : ℂ → ℂ}
    (hL : Real.exp (-L / (k : ℝ)) < r₀) (hβ1 : Real.pi / 2 < β) (hβ2 : β < Real.pi)
    (hβ_kδ : β < (k : ℝ) * δ) (hC_g : 0 ≤ C_g)
    (hg_diff : DifferentiableOn ℂ g (openSector 0 r₀ δ))
    (hg_bd : ∀ z ∈ openSector 0 r₀ δ, ‖g z‖ ≤ C_g) (hu : Real.exp L < u)
    (r_sign : ℝ) (hrs : r_sign = β ∨ r_sign = -β) :
    Integrable (Function.uncurry fun (x : ℝ) (t : ℝ) =>
      Complex.exp (-(u : ℂ) * (t : ℂ)) *
        (g (Complex.exp (-((x : ℂ) + (r_sign : ℂ) * Complex.I) / (k : ℂ))) *
          Complex.exp (Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I) * (t : ℂ))))
      ((volume.restrict (Set.Ioi L)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
  have hβ_pos : 0 < β := lt_trans (by positivity) hβ1
  have hu_pos : 0 < u := lt_trans (Real.exp_pos L) hu
  have hcos_neg : Real.cos β < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hβ1 (by linarith [Real.pi_pos])
  have hc_pos : 0 < -Real.cos β := neg_pos.mpr hcos_neg
  let K : ℂ → ℝ → ℂ := fun ζ t =>
    Complex.exp (-(u : ℂ) * (t : ℂ)) *
      (g (Complex.exp (-ζ / (k : ℂ))) * Complex.exp (Complex.exp ζ * (t : ℂ)))
  have hcont : ContinuousOn (Function.uncurry fun (x : ℝ) (t : ℝ) => K ((x : ℂ) + (r_sign : ℂ) * Complex.I) t)
      (Set.Ioi L ×ˢ Set.Ioi (0 : ℝ)) := by
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.mul ?_ (by fun_prop))
    exact hg_diff.continuousOn.comp (by fun_prop) fun p hp =>
      exp_neg_div_mem_openSector (ζ := (p.1 : ℂ) + (r_sign : ℂ) * Complex.I) hk hL hβ_pos hβ_kδ hβ2
        (by simp; exact le_of_lt (Set.mem_Ioi.mp hp.1))
        (by simp; rcases hrs with rfl | rfl <;> simp [abs_of_pos hβ_pos])
  have hmeas : AEStronglyMeasurable (Function.uncurry fun (x : ℝ) (t : ℝ) => K ((x : ℂ) + (r_sign : ℂ) * Complex.I) t)
      ((volume.restrict (Set.Ioi L)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    rw [restrict_prod_restrict_eq measurableSet_Ioi measurableSet_Ioi]
    exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
  rw [integrable_prod_iff hmeas]
  have hre_r : ∀ x : ℝ, (Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I)).re = Real.cos β * Real.exp x := fun x => by
    rw [Complex.exp_add, Complex.mul_re, Complex.exp_ofReal_re, Complex.exp_ofReal_im, Complex.exp_mul_I]
    simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
      Complex.I_re, Complex.sin_ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul]
    rcases hrs with rfl | rfl
    · ring
    · rw [Real.cos_neg]; ring
  have hint_x : ∀ x ∈ Set.Ioi L,
      IntegrableOn (fun t : ℝ => K ((x : ℂ) + (r_sign : ℂ) * Complex.I) t) (Set.Ioi 0) := fun x hx => by
    have ha : -(u + (-Real.cos β) * Real.exp x) < 0 := by nlinarith [Real.exp_pos x]
    have hdom : IntegrableOn (fun t : ℝ => C_g * Real.exp (-(u + (-Real.cos β) * Real.exp x) * t)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi ha 0).const_mul C_g
    have hmem := exp_neg_div_mem_openSector (ζ := (x : ℂ) + (r_sign : ℂ) * Complex.I) hk hL hβ_pos hβ_kδ hβ2
      (by simp; exact le_of_lt (Set.mem_Ioi.mp hx))
      (by simp; rcases hrs with rfl | rfl <;> simp [abs_of_pos hβ_pos])
    refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    dsimp [K]
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, mul_left_comm, ← Real.exp_add]
    have hexp : (-(u : ℂ) * (t : ℂ)).re + (Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I) * (t : ℂ)).re =
        -(u + (-Real.cos β) * Real.exp x) * t := by
      rw [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, hre_r x]; ring
    rw [hexp]
    exact mul_le_mul_of_nonneg_right (hg_bd _ hmem) (Real.exp_pos _).le
  refine ⟨ae_restrict_of_forall_mem measurableSet_Ioi hint_x, ?_⟩
  have hdom_x : IntegrableOn (fun x : ℝ => (C_g / (-Real.cos β)) * Real.exp (-x)) (Set.Ioi L) :=
    (integrableOn_exp_neg_Ioi L).const_mul _
  refine hdom_x.mono' (hmeas.norm.integral_prod_right') ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have ha : -(u + (-Real.cos β) * Real.exp x) < 0 := by nlinarith [Real.exp_pos x]
  have hdom : IntegrableOn (fun t : ℝ => C_g * Real.exp (-(u + (-Real.cos β) * Real.exp x) * t)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi ha 0).const_mul C_g
  have hmem := exp_neg_div_mem_openSector (ζ := (x : ℂ) + (r_sign : ℂ) * Complex.I) hk hL hβ_pos hβ_kδ hβ2
    (by simp; exact le_of_lt (Set.mem_Ioi.mp hx))
    (by simp; rcases hrs with rfl | rfl <;> simp [abs_of_pos hβ_pos])
  have hle := setIntegral_mono_on (hint_x x hx).norm hdom measurableSet_Ioi fun t _ => by
    dsimp [K]
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, mul_left_comm, ← Real.exp_add]
    have hexp : (-(u : ℂ) * (t : ℂ)).re + (Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I) * (t : ℂ)).re =
        -(u + (-Real.cos β) * Real.exp x) * t := by
      rw [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, hre_r x]; ring
    rw [hexp]
    exact mul_le_mul_of_nonneg_right (hg_bd _ hmem) (Real.exp_pos _).le
  rw [integral_const_mul, integral_exp_mul_Ioi ha 0] at hle
  have hstep : C_g * (-Real.exp (-(u + (-Real.cos β) * Real.exp x) * 0) / -(u + (-Real.cos β) * Real.exp x)) ≤
      (C_g / (-Real.cos β)) * Real.exp (-x) := by
    simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
    have hden : (-Real.cos β) * Real.exp x ≤ u + (-Real.cos β) * Real.exp x := by linarith
    have h1 := div_le_div_of_nonneg_left zero_le_one (mul_pos hc_pos (Real.exp_pos x)) hden
    have h2 := mul_le_mul_of_nonneg_left h1 hC_g
    calc C_g * (1 / (u + (-Real.cos β) * Real.exp x))
        ≤ C_g * (1 / ((-Real.cos β) * Real.exp x)) := h2
      _ = (C_g / (-Real.cos β)) * Real.exp (-x) := by
          rw [Real.exp_neg, one_div, mul_inv, div_eq_mul_inv]; ring
  exact le_trans hle hstep

/-- Ray integrability of the two split terms in `hankelBorel_laplace_inversion_real`. -/
private lemma hankelBorel_laplace_real_ray_ints {k : ℕ} (hk : 0 < k) {r₀ δ L β C_g u : ℝ} {g : ℂ → ℂ}
    (hL : Real.exp (-L / (k : ℝ)) < r₀) (hβ1 : Real.pi / 2 < β) (hβ2 : β < Real.pi)
    (hβ_kδ : β < (k : ℝ) * δ)
    (hg_diff : DifferentiableOn ℂ g (openSector 0 r₀ δ))
    (hg_bd : ∀ z ∈ openSector 0 r₀ δ, ‖g z‖ ≤ C_g) (hu : Real.exp L < u)
    (r_sign : ℝ) (hrs : r_sign = β ∨ r_sign = -β) :
    let g₀ : ℂ := g (Complex.exp (-(Real.log u : ℂ) / (k : ℂ)))
    IntegrableOn (fun x : ℝ =>
      ((u : ℂ) / ((u : ℂ) - Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I))) *
        (g (Complex.exp (-((x : ℂ) + (r_sign : ℂ) * Complex.I) / (k : ℂ))) - g₀)) (Set.Ioi L) ∧
    IntegrableOn (fun x : ℝ =>
      g₀ * ((u : ℂ) / ((u : ℂ) - Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I)))) (Set.Ioi L) := by
  intro g₀
  have h2 : IntegrableOn (fun x : ℝ =>
      g₀ * ((u : ℂ) / ((u : ℂ) - Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I)))) (Set.Ioi L) :=
    (hankelIntegral_one_div_sub_exp_ray_int hβ1 hβ2 hu r_sign hrs).const_mul g₀
  exact ⟨hankelIntegral_removable_ray_int hk hL hβ1 hβ2 hβ_kδ hg_diff hg_bd hu r_sign hrs, h2⟩

/-- Fubini swap turning the real Laplace transform of `hankelBorel` into a single `hankelIntegral`. -/
private lemma hankelBorel_laplace_fubini_eq {k : ℕ} (hk : 0 < k) {r₀ δ L β C_g u : ℝ}
    {g : ℂ → ℂ} (hL : Real.exp (-L / (k : ℝ)) < r₀) (hβ1 : Real.pi / 2 < β) (hβ2 : β < Real.pi)
    (hβ_kδ : β < (k : ℝ) * δ) (hC_g : 0 ≤ C_g)
    (hg_diff : DifferentiableOn ℂ g (openSector 0 r₀ δ))
    (hg_bd : ∀ z ∈ openSector 0 r₀ δ, ‖g z‖ ≤ C_g) (hu : Real.exp L < u) :
    (u : ℂ) * ∫ t : ℝ in Set.Ioi (0 : ℝ),
        Complex.exp (-(u : ℂ) * (t : ℂ)) * hankelBorel k L β g (t : ℂ) =
      hankelIntegral L β (fun ζ => ((u : ℂ) / ((u : ℂ) - Complex.exp ζ)) * g (Complex.exp (-ζ / (k : ℂ)))) := by
  have hu_pos : 0 < u := lt_trans (Real.exp_pos L) hu
  have hcos_neg : Real.cos β < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hβ1 (by linarith [Real.pi_pos])
  let K : ℂ → ℝ → ℂ := fun ζ t =>
    Complex.exp (-(u : ℂ) * (t : ℂ)) *
      (g (Complex.exp (-ζ / (k : ℂ))) * Complex.exp (Complex.exp ζ * (t : ℂ)))
  have hK_eval : ∀ ζ : ℂ, 0 < ((u : ℂ) - Complex.exp ζ).re →
      ∫ t : ℝ in Set.Ioi (0 : ℝ), K ζ t =
        g (Complex.exp (-ζ / (k : ℂ))) * ((u : ℂ) - Complex.exp ζ)⁻¹ := fun ζ hre => by
    have hrew : ∀ t : ℝ, K ζ t =
        g (Complex.exp (-ζ / (k : ℂ))) * Complex.exp (-((u : ℂ) - Complex.exp ζ) * (t : ℂ)) := fun t => by
      dsimp [K]
      rw [← mul_left_comm, ← Complex.exp_add]; congr 2; ring
    simp_rw [hrew]
    rw [integral_const_mul, integral_Ioi_cexp_neg_mul hre]
  have hprod_vert := hankelBorel_laplace_fubini_vert hk hL hβ1 hβ2 hβ_kδ hC_g hg_diff hg_bd hu
  have hprod_ray := hankelBorel_laplace_fubini_ray hk hL hβ1 hβ2 hβ_kδ hC_g hg_diff hg_bd hu
  have hswap_v : ∫ t : ℝ in Set.Ioi (0 : ℝ), (∫ y in (-β)..β, K ((L : ℂ) + (y : ℂ) * Complex.I) t) =
      ∫ y in (-β)..β, g (Complex.exp (-((L : ℂ) + (y : ℂ) * Complex.I) / (k : ℂ))) *
        ((u : ℂ) - Complex.exp ((L : ℂ) + (y : ℂ) * Complex.I))⁻¹ := by
    simp_rw [intervalIntegral.integral_of_le (by linarith : -β ≤ β)]
    rw [← integral_integral_swap hprod_vert]
    refine setIntegral_congr_fun measurableSet_Ioc fun y _ => hK_eval _ ?_
    rw [Complex.sub_re, Complex.ofReal_re, Complex.exp_add, Complex.mul_re,
      Complex.exp_ofReal_re, Complex.exp_ofReal_im, Complex.exp_mul_I]
    simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
      Complex.I_re, Complex.sin_ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul]
    nlinarith [Real.cos_le_one y, Real.exp_pos L]
  have hswap_r : ∀ r_sign : ℝ, (r_sign = β ∨ r_sign = -β) →
      ∫ t : ℝ in Set.Ioi (0 : ℝ), (∫ x in Set.Ioi L, K ((x : ℂ) + (r_sign : ℂ) * Complex.I) t) =
        ∫ x in Set.Ioi L, g (Complex.exp (-((x : ℂ) + (r_sign : ℂ) * Complex.I) / (k : ℂ))) *
          ((u : ℂ) - Complex.exp ((x : ℂ) + (r_sign : ℂ) * Complex.I))⁻¹ := fun r_sign hrs => by
    rw [← integral_integral_swap (hprod_ray r_sign hrs)]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => hK_eval _ ?_
    rw [Complex.sub_re, Complex.ofReal_re, Complex.exp_add, Complex.mul_re,
      Complex.exp_ofReal_re, Complex.exp_ofReal_im, Complex.exp_mul_I]
    simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
      Complex.I_re, Complex.sin_ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul]
    rcases hrs with rfl | rfl
    · nlinarith [Real.exp_pos x, hcos_neg, hu_pos]
    · rw [Real.cos_neg]; nlinarith [Real.exp_pos x, hcos_neg, hu_pos]
  have hint_t_v : IntegrableOn (fun t : ℝ =>
      Complex.I * ∫ y in (-β)..β, K ((L : ℂ) + (y : ℂ) * Complex.I) t) (Set.Ioi 0) := by
    simp_rw [intervalIntegral.integral_of_le (by linarith : -β ≤ β)]
    exact hprod_vert.integral_prod_right.const_mul Complex.I
  have hint_t_r : ∀ r_sign : ℝ, (r_sign = β ∨ r_sign = -β) →
      IntegrableOn (fun t : ℝ => ∫ x in Set.Ioi L, K ((x : ℂ) + (r_sign : ℂ) * Complex.I) t) (Set.Ioi 0) :=
    fun r_sign hrs => (hprod_ray r_sign hrs).integral_prod_right
  have hrew_t : ∀ t : ℝ, Complex.exp (-(u : ℂ) * (t : ℂ)) * hankelBorel k L β g (t : ℂ) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (Complex.I * (∫ y in (-β)..β, K ((L : ℂ) + (y : ℂ) * Complex.I) t) +
          (∫ x in Set.Ioi L, K ((x : ℂ) + (β : ℂ) * Complex.I) t) -
          (∫ x in Set.Ioi L, K ((x : ℂ) + ((-β : ℝ) : ℂ) * Complex.I) t)) := fun t => by
    simp only [hankelBorel, hankelIntegral, K, intervalIntegral.integral_const_mul, integral_const_mul]
    ring
  have hint_t_v_add : IntegrableOn (fun t : ℝ =>
      Complex.I * (∫ y in (-β)..β, K ((L : ℂ) + (y : ℂ) * Complex.I) t) +
        ∫ x in Set.Ioi L, K ((x : ℂ) + (β : ℂ) * Complex.I) t) (Set.Ioi 0) :=
    hint_t_v.add (hint_t_r β (Or.inl rfl))
  simp_rw [hrew_t]
  rw [integral_const_mul, integral_sub hint_t_v_add (hint_t_r (-β) (Or.inr rfl)),
    integral_add hint_t_v (hint_t_r β (Or.inl rfl)), integral_const_mul,
    hswap_v, hswap_r β (Or.inl rfl), hswap_r (-β) (Or.inr rfl)]
  have hfn : (fun ζ => ((u : ℂ) / ((u : ℂ) - Complex.exp ζ)) * g (Complex.exp (-ζ / (k : ℂ)))) =
      (fun ζ => (u : ℂ) * (g (Complex.exp (-ζ / (k : ℂ))) * ((u : ℂ) - Complex.exp ζ)⁻¹)) := by
    ext ζ; rw [div_eq_mul_inv]; ring
  rw [hfn, hankelIntegral_smul]
  rfl

/-- Vertical-segment integrability for the two split terms in `hankelBorel_laplace_contour_eval`. -/
private lemma hankelBorel_laplace_vert_ints {k : ℕ} (hk : 0 < k) {r₀ δ L β u : ℝ} {g : ℂ → ℂ}
    (hL : Real.exp (-L / (k : ℝ)) < r₀) (hβ1 : Real.pi / 2 < β) (hβ2 : β < Real.pi)
    (hβ_kδ : β < (k : ℝ) * δ) (hg_diff : DifferentiableOn ℂ g (openSector 0 r₀ δ))
    (hu : Real.exp L < u) :
    let g₀ : ℂ := g (Complex.exp (-(Real.log u : ℂ) / (k : ℂ)))
    IntervalIntegrable (fun y : ℝ =>
      ((u : ℂ) / ((u : ℂ) - Complex.exp ((L : ℂ) + (y : ℂ) * Complex.I))) *
        (g (Complex.exp (-((L : ℂ) + (y : ℂ) * Complex.I) / (k : ℂ))) - g₀)) volume (-β) β ∧
    IntervalIntegrable (fun y : ℝ =>
      g₀ * ((u : ℂ) / ((u : ℂ) - Complex.exp ((L : ℂ) + (y : ℂ) * Complex.I)))) volume (-β) β := by
  intro g₀
  have hβ_pos : 0 < β := lt_trans (half_pos Real.pi_pos) hβ1
  have hre_pos_v : ∀ y : ℝ, 0 < ((u : ℂ) - Complex.exp ((L : ℂ) + (y : ℂ) * Complex.I)).re := fun y => by
    rw [Complex.sub_re, Complex.ofReal_re, Complex.exp_add, Complex.mul_re,
      Complex.exp_ofReal_re, Complex.exp_ofReal_im, Complex.exp_mul_I]
    simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
      Complex.I_re, Complex.sin_ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul]
    nlinarith [Real.cos_le_one y, Real.exp_pos L]
  have hlin_v : Continuous (fun y : ℝ => (L : ℂ) + (y : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hden_v : ContinuousOn (fun y : ℝ => (u : ℂ) - Complex.exp ((L : ℂ) + (y : ℂ) * Complex.I)) (Set.uIcc (-β) β) :=
    continuousOn_const.sub (Complex.continuous_exp.comp hlin_v).continuousOn
  have hinv_v : ContinuousOn (fun y : ℝ => ((u : ℂ) - Complex.exp ((L : ℂ) + (y : ℂ) * Complex.I))⁻¹)
      (Set.uIcc (-β) β) :=
    hden_v.inv₀ fun y _ h0 => by have := hre_pos_v y; rw [h0, Complex.zero_re] at this; linarith
  have hfrac_v_cont : ContinuousOn (fun y : ℝ =>
      (u : ℂ) / ((u : ℂ) - Complex.exp ((L : ℂ) + (y : ℂ) * Complex.I))) (Set.uIcc (-β) β) := by
    simp_rw [div_eq_mul_inv]
    exact continuousOn_const.mul hinv_v
  have hv_int_1 : IntervalIntegrable (fun y : ℝ =>
      ((u : ℂ) / ((u : ℂ) - Complex.exp ((L : ℂ) + (y : ℂ) * Complex.I))) *
        (g (Complex.exp (-((L : ℂ) + (y : ℂ) * Complex.I) / (k : ℂ))) - g₀)) volume (-β) β := by
    refine ContinuousOn.intervalIntegrable (hfrac_v_cont.mul ?_)
    exact (hg_diff.continuousOn.comp (Complex.continuous_exp.comp (hlin_v.neg.div_const (k : ℂ))).continuousOn fun y hy =>
      exp_neg_div_mem_openSector (ζ := (L : ℂ) + (y : ℂ) * Complex.I) hk hL hβ_pos hβ_kδ hβ2 (by simp)
        (by rw [Set.uIcc_of_le (by linarith)] at hy; simp; exact abs_le.mpr hy)).sub continuousOn_const
  have hv_int_2 : IntervalIntegrable (fun y : ℝ =>
      g₀ * ((u : ℂ) / ((u : ℂ) - Complex.exp ((L : ℂ) + (y : ℂ) * Complex.I)))) volume (-β) β :=
    (continuousOn_const.mul hfrac_v_cont).intervalIntegrable
  exact ⟨hv_int_1, hv_int_2⟩

/-- Contour decomposition evaluating the swapped Hankel integral to `g(exp(-log u / k))`. -/
private lemma hankelBorel_laplace_contour_eval {k : ℕ} (hk : 0 < k) {r₀ δ L β C_g u : ℝ}
    {g : ℂ → ℂ} (hL : Real.exp (-L / (k : ℝ)) < r₀) (hβ1 : Real.pi / 2 < β) (hβ2 : β < Real.pi)
    (hβ_kδ : β < (k : ℝ) * δ)
    (hg_diff : DifferentiableOn ℂ g (openSector 0 r₀ δ))
    (hg_bd : ∀ z ∈ openSector 0 r₀ δ, ‖g z‖ ≤ C_g) (hu : Real.exp L < u) :
    hankelIntegral L β (fun ζ => ((u : ℂ) / ((u : ℂ) - Complex.exp ζ)) * g (Complex.exp (-ζ / (k : ℂ)))) =
      g (Complex.exp (-(Real.log u : ℂ) / (k : ℂ))) := by
  let g₀ : ℂ := g (Complex.exp (-(Real.log u : ℂ) / (k : ℂ)))
  let f₁ : ℂ → ℂ := fun ζ => ((u : ℂ) / ((u : ℂ) - Complex.exp ζ)) * (g (Complex.exp (-ζ / (k : ℂ))) - g₀)
  let f₂ : ℂ → ℂ := fun ζ => g₀ * ((u : ℂ) / ((u : ℂ) - Complex.exp ζ))
  have hsplit_fn : (fun ζ => ((u : ℂ) / ((u : ℂ) - Complex.exp ζ)) * g (Complex.exp (-ζ / (k : ℂ)))) =
      (fun ζ => f₁ ζ + f₂ ζ) := by
    ext ζ; dsimp [f₁, f₂]; ring
  rw [hsplit_fn]
  have hv := hankelBorel_laplace_vert_ints hk hL hβ1 hβ2 hβ_kδ hg_diff hu
  have hr_pos := hankelBorel_laplace_real_ray_ints hk hL hβ1 hβ2 hβ_kδ hg_diff hg_bd hu β (Or.inl rfl)
  have hr_neg := hankelBorel_laplace_real_ray_ints hk hL hβ1 hβ2 hβ_kδ hg_diff hg_bd hu (-β) (Or.inr rfl)
  rw [hankelIntegral_add (f₁ := f₁) (f₂ := f₂) hv.1 hv.2 hr_pos.1 hr_pos.2 hr_neg.1 hr_neg.2]
  dsimp only [f₁, f₂]
  rw [hankelIntegral_removable_eq_zero hk hL hβ1 hβ2 hβ_kδ hg_diff hg_bd hu, zero_add,
    hankelIntegral_smul, hankelIntegral_one_div_sub_exp hβ1 hβ2 hu, mul_one]

/-- Laplace inversion for real `u > e^L` via Fubini and the two contour integrals above. -/
private lemma hankelBorel_laplace_inversion_real {k : ℕ} (hk : 0 < k) {r₀ δ L β C_g u : ℝ}
    {g : ℂ → ℂ} (hL : Real.exp (-L / (k : ℝ)) < r₀) (hβ1 : Real.pi / 2 < β) (hβ2 : β < Real.pi)
    (hβ_kδ : β < (k : ℝ) * δ) (hC_g : 0 ≤ C_g)
    (hg_diff : DifferentiableOn ℂ g (openSector 0 r₀ δ))
    (hg_bd : ∀ z ∈ openSector 0 r₀ δ, ‖g z‖ ≤ C_g) (hu : Real.exp L < u) :
    (u : ℂ) * ∫ t : ℝ in Set.Ioi (0 : ℝ),
        Complex.exp (-(u : ℂ) * (t : ℂ)) * hankelBorel k L β g (t : ℂ) =
      g (Complex.exp (-(Real.log u : ℂ) / (k : ℂ))) :=
  (hankelBorel_laplace_fubini_eq hk hL hβ1 hβ2 hβ_kδ hC_g hg_diff hg_bd hu).trans
    (hankelBorel_laplace_contour_eval hk hL hβ1 hβ2 hβ_kδ hg_diff hg_bd hu)

/-- Holomorphy of the Laplace transform on `{z | e^L < z.re}` by dominated differentiation. -/
private lemma hankelBorel_laplace_LHS_diff {L M_B : ℝ} (hM_B_nn : 0 ≤ M_B) {B : ℂ → ℂ}
    (hB_bd : ∀ t : ℝ, 0 < t → ‖B (t : ℂ)‖ ≤ M_B * Real.exp (Real.exp L * t))
    (hB_cont : ContinuousOn (fun t : ℝ => B (t : ℂ)) (Set.Ioi 0)) :
    DifferentiableOn ℂ (fun z => z * ∫ t : ℝ in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * B (t : ℂ))
      {z : ℂ | Real.exp L < z.re} := fun z₀ hz₀ => by
  change Real.exp L < z₀.re at hz₀
  let ε : ℝ := (z₀.re - Real.exp L) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hball_re : ∀ z ∈ Metric.ball z₀ ε, Real.exp L + ε ≤ z.re := fun z hz => by
    have hd : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)
    have hlt : ‖z - z₀‖ < ε := by rw [← Complex.dist_eq]; exact Metric.mem_ball.mp hz
    have hε_def : Real.exp L + ε = z₀.re - ε := by dsimp [ε]; ring
    linarith [(abs_lt.mp (lt_of_le_of_lt hd hlt)).1, hε_def]
  have hB_meas : AEStronglyMeasurable (fun t : ℝ => B (t : ℂ)) (volume.restrict (Set.Ioi 0)) :=
    hB_cont.aestronglyMeasurable measurableSet_Ioi
  have hmeas : ∀ z : ℂ, AEStronglyMeasurable
      (fun t : ℝ => Complex.exp (-z * (t : ℂ)) * B (t : ℂ))
      (volume.restrict (Set.Ioi 0)) := fun z =>
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable.mul hB_meas
  have hmeas' : AEStronglyMeasurable
      (fun t : ℝ => (-(t : ℂ)) * Complex.exp (-z₀ * (t : ℂ)) * B (t : ℂ))
      (volume.restrict (Set.Ioi 0)) :=
    ((Complex.continuous_ofReal.neg.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable).mul hB_meas
  have hint_z₀ : IntegrableOn (fun t : ℝ => Complex.exp (-z₀ * (t : ℂ)) * B (t : ℂ)) (Set.Ioi 0) := by
    have hdom : IntegrableOn (fun t : ℝ => M_B * Real.exp (-ε * t)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul M_B
    refine hdom.mono' (hmeas z₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    rw [norm_mul, Complex.norm_exp]
    have hre : (-z₀ * (t : ℂ)).re = -z₀.re * t := by simp
    rw [hre]
    have h1 := mul_le_mul_of_nonneg_left (hB_bd t ht_pos) (Real.exp_pos (-z₀.re * t)).le
    have h2 : Real.exp (-z₀.re * t) * Real.exp (Real.exp L * t) ≤ Real.exp (-ε * t) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      nlinarith [ht_pos, hball_re z₀ (Metric.mem_ball_self hε_pos)]
    calc Real.exp (-z₀.re * t) * ‖B (t : ℂ)‖
        ≤ Real.exp (-z₀.re * t) * (M_B * Real.exp (Real.exp L * t)) := h1
      _ = M_B * (Real.exp (-z₀.re * t) * Real.exp (Real.exp L * t)) := by ring
      _ ≤ M_B * Real.exp (-ε * t) := mul_le_mul_of_nonneg_left h2 hM_B_nn
  have hbound_int : IntegrableOn (fun t : ℝ => (M_B * (2 / ε)) * Real.exp (-(ε / 2) * t)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _
  have hderiv_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun z t => (-(t : ℂ)) * Complex.exp (-z * (t : ℂ)) * B (t : ℂ))
    (Metric.ball_mem_nhds z₀ hε_pos)
    (Filter.Eventually.of_forall hmeas) hint_z₀ hmeas' ?_ hbound_int ?_).2
  · exact (differentiableAt_id.mul hderiv_int.differentiableAt).differentiableWithinAt
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht z hz => ?_
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, Complex.norm_exp]
    have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
    rw [hre]
    have htre : t ≤ (2 / ε) * Real.exp ((ε / 2) * t) := by
      have := Real.add_one_le_exp ((ε / 2) * t)
      have h1 : (ε / 2) * t ≤ Real.exp ((ε / 2) * t) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (div_pos two_pos hε_pos).le
      rw [← mul_assoc, show (2 / ε) * (ε / 2) = 1 by field_simp [hε_pos.ne'], one_mul] at h2
      exact h2
    have hre_z := hball_re z hz
    have hexp_le : t * Real.exp (-z.re * t) * Real.exp (Real.exp L * t) ≤
        (2 / ε) * Real.exp (-(ε / 2) * t) := by
      have h1 : Real.exp (-z.re * t) * Real.exp (Real.exp L * t) ≤ Real.exp (-ε * t) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [ht_pos])
      calc t * Real.exp (-z.re * t) * Real.exp (Real.exp L * t)
          = t * (Real.exp (-z.re * t) * Real.exp (Real.exp L * t)) := by ring
        _ ≤ ((2 / ε) * Real.exp ((ε / 2) * t)) * Real.exp (-ε * t) :=
            mul_le_mul htre h1 (by positivity) (by positivity)
        _ = (2 / ε) * Real.exp (-(ε / 2) * t) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    calc t * Real.exp (-z.re * t) * ‖B (t : ℂ)‖
        ≤ t * Real.exp (-z.re * t) * (M_B * Real.exp (Real.exp L * t)) :=
          mul_le_mul_of_nonneg_left (hB_bd t ht_pos) (mul_nonneg ht_pos.le (Real.exp_pos _).le)
      _ = M_B * (t * Real.exp (-z.re * t) * Real.exp (Real.exp L * t)) := by ring
      _ ≤ M_B * ((2 / ε) * Real.exp (-(ε / 2) * t)) := mul_le_mul_of_nonneg_left hexp_le hM_B_nn
      _ = (M_B * (2 / ε)) * Real.exp (-(ε / 2) * t) := by ring
  · refine Filter.Eventually.of_forall fun t z _ => ?_
    have h1 : HasDerivAt (fun w : ℂ => -w * (t : ℂ)) (-(t : ℂ)) z := by
      simpa using (hasDerivAt_id z).neg.mul_const (t : ℂ)
    have h2 := (h1.cexp).mul_const (B (t : ℂ))
    convert h2 using 1; ring

/-- Real and imaginary bounds on `Complex.log z` for `e^L < z.re`. -/
private lemma complex_log_re_im_of_exp_lt {L : ℝ} {z : ℂ} (hz : Real.exp L < z.re) :
    0 < z.re ∧ L < (Complex.log z).re ∧ |(Complex.log z).im| < Real.pi / 2 := by
  have hre_pos : 0 < z.re := lt_trans (Real.exp_pos L) hz
  have hz_ne : z ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hre_pos; exact lt_irrefl 0 hre_pos
  have hlog_re : L < (Complex.log z).re := by
    rw [Complex.log_re, ← Real.exp_lt_exp, Real.exp_log (norm_pos_iff.mpr hz_ne)]
    exact lt_of_lt_of_le hz (Complex.re_le_norm z)
  have hlog_im : |(Complex.log z).im| < Real.pi / 2 := by
    rw [Complex.log_im]; exact Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos)
  exact ⟨hre_pos, hlog_re, hlog_im⟩

/-- Holomorphy of `g(exp(-log z / k))` on `{z | e^L < z.re}`. -/
private lemma hankelBorel_laplace_RHS_diff {k : ℕ} (hk : 0 < k) {r₀ δ L β : ℝ} {g : ℂ → ℂ}
    (hL : Real.exp (-L / (k : ℝ)) < r₀) (hβ1 : Real.pi / 2 < β) (hβ2 : β < Real.pi)
    (hβ_kδ : β < (k : ℝ) * δ) (hg_diff : DifferentiableOn ℂ g (openSector 0 r₀ δ)) :
    DifferentiableOn ℂ (fun z => g (Complex.exp (-Complex.log z / (k : ℂ))))
      {z : ℂ | Real.exp L < z.re} := by
  have hβ_pos : 0 < β := lt_trans (half_pos Real.pi_pos) hβ1
  intro z hz
  change Real.exp L < z.re at hz
  obtain ⟨hre_pos, hlog_re, hlog_im⟩ := complex_log_re_im_of_exp_lt hz
  have hslit : z ∈ Complex.slitPlane := Or.inl hre_pos
  let φ : ℂ → ℂ := fun w => Complex.exp (-(k : ℂ)⁻¹ * Complex.log w)
  have hφ_eq : ∀ w : ℂ, Complex.exp (-Complex.log w / (k : ℂ)) = φ w := fun w => by
    dsimp [φ]; congr 1; rw [div_eq_mul_inv]; ring
  have hφ_diff : DifferentiableAt ℂ φ z :=
    ((Complex.differentiableAt_log hslit).const_mul (-(k : ℂ)⁻¹)).cexp
  have hg_at : DifferentiableAt ℂ g (φ z) := by
    rw [← hφ_eq z]
    exact exp_neg_div_diffAt hk hL hβ_pos hβ_kδ hβ2 hg_diff (le_of_lt hlog_re) (le_of_lt (lt_trans hlog_im hβ1))
  have hcomp : DifferentiableAt ℂ (fun w => g (φ w)) z := hg_at.comp z hφ_diff
  have hfn : (fun w => g (Complex.exp (-Complex.log w / (k : ℂ)))) = (fun w => g (φ w)) :=
    funext fun w => by rw [hφ_eq w]
  rw [hfn]
  exact hcomp.differentiableWithinAt

/-- Complex Laplace inversion (paper Section 3.2) for all `u : ℂ` with `e^L < u.re`. -/
theorem hankelBorel_laplace_inversion {k : ℕ} (hk : 0 < k) {r₀ δ L β C_g : ℝ} {g : ℂ → ℂ}
    (hL : Real.exp (-L / (k : ℝ)) < r₀) (hβ1 : Real.pi / 2 < β) (hβ2 : β < Real.pi)
    (hβ_kδ : β < (k : ℝ) * δ) (hC_g : 0 ≤ C_g)
    (hg_diff : DifferentiableOn ℂ g (openSector 0 r₀ δ))
    (hg_bd : ∀ z ∈ openSector 0 r₀ δ, ‖g z‖ ≤ C_g) {u : ℂ} (hu : Real.exp L < u.re) :
    u * ∫ t : ℝ in Set.Ioi (0 : ℝ), Complex.exp (-u * (t : ℂ)) * hankelBorel k L β g (t : ℂ) =
      g (Complex.exp (-Complex.log u / (k : ℂ))) := by
  have hβ_pos : 0 < β := lt_trans (by positivity) hβ1
  let η : ℝ := min ((β - Real.pi / 2) / 2) ((Real.pi - β) / 2)
  have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
  have hη1 : η ≤ (β - Real.pi / 2) / 2 := min_le_left _ _
  have hη2 : η ≤ (Real.pi - β) / 2 := min_le_right _ _
  let M_B : ℝ := ((2 * β * Real.exp 1 + 2 / (-Real.cos (β - η))) / (2 * Real.pi)) * C_g
  have hM_B_nn : 0 ≤ M_B := by
    have hc : 0 < -Real.cos (β - η) :=
      neg_pos.mpr (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith))
    dsimp only [M_B]
    positivity
  have hB_bd : ∀ t : ℝ, 0 < t → ‖hankelBorel k L β g (t : ℂ)‖ ≤ M_B * Real.exp (Real.exp L * t) := fun t ht => by
    have ht_mem : (t : ℂ) ∈ openOuterSector 0 η :=
      ⟨by rw [Complex.norm_real, Real.norm_of_nonneg ht.le]; exact ht,
       by rw [Complex.arg_ofReal_of_nonneg ht.le, abs_zero]; exact hη_pos⟩
    have h0 := hankelBorel_pow_norm_le hk hL hβ1 hβ2 hβ_kδ hC_g hg_diff hg_bd hη_pos hη1 hη2 0 ht_mem
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_div, add_zero, Real.Gamma_one, Real.rpow_zero,
      mul_one, div_one, Complex.norm_real, Real.norm_of_nonneg ht.le] at h0
    exact h0
  have hB_cont : ContinuousOn (fun t : ℝ => hankelBorel k L β g (t : ℂ)) (Set.Ioi 0) := fun t ht => by
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    have ht_mem : (t : ℂ) ∈ openOuterSector 0 η :=
      ⟨by rw [Complex.norm_real, Real.norm_of_nonneg ht_pos.le]; exact ht_pos,
       by rw [Complex.arg_ofReal_of_nonneg ht_pos.le, abs_zero]; exact hη_pos⟩
    obtain ⟨_, hD, _⟩ := hankelBorel_hasDerivAt_and_bound hk hL hβ1 hβ2 hβ_kδ hC_g hg_diff hg_bd
      hη_pos hη1 hη2 0 ht_mem
    have hD' : ContinuousAt (fun z => hankelBorel k L β g z) (t : ℂ) := by
      simpa using hD.continuousAt
    exact (hD'.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  let H_L : Set ℂ := {z : ℂ | Real.exp L < z.re}
  have hH_open : IsOpen H_L := isOpen_lt continuous_const Complex.continuous_re
  have hH_pre : IsPreconnected H_L := by
    refine Convex.isPreconnected fun z hz w hw a b ha hb hab => ?_
    change Real.exp L < z.re at hz
    change Real.exp L < w.re at hw
    change Real.exp L < (a • z + b • w).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · have h1 : a * Real.exp L < a * z.re := mul_lt_mul_of_pos_left hz ha_pos
      have h2 : b * Real.exp L ≤ b * w.re := mul_le_mul_of_nonneg_left hw.le hb
      have h3 : a * Real.exp L + b * Real.exp L = Real.exp L := by rw [← add_mul, hab, one_mul]
      linarith
  let LHS : ℂ → ℂ := fun z => z * ∫ t : ℝ in Set.Ioi (0 : ℝ),
    Complex.exp (-z * (t : ℂ)) * hankelBorel k L β g (t : ℂ)
  let RHS : ℂ → ℂ := fun z => g (Complex.exp (-Complex.log z / (k : ℂ)))
  have hLHS_diff : DifferentiableOn ℂ LHS H_L := hankelBorel_laplace_LHS_diff hM_B_nn hB_bd hB_cont
  have hRHS_diff : DifferentiableOn ℂ RHS H_L := hankelBorel_laplace_RHS_diff hk hL hβ1 hβ2 hβ_kδ hg_diff
  have hana : AnalyticOnNhd ℂ (fun z => LHS z - RHS z) H_L :=
    (Complex.analyticOnNhd_iff_differentiableOn hH_open).mpr (hLHS_diff.sub hRHS_diff)
  let x₀ : ℝ := Real.exp L + 1
  have hx₀_mem : (x₀ : ℂ) ∈ H_L := by
    change Real.exp L < ((x₀ : ℂ)).re
    rw [Complex.ofReal_re]
    dsimp [x₀]; linarith
  have hzero_on := hana.eqOn_zero_of_preconnected_of_mem_closure hH_pre hx₀_mem (by
    rw [Metric.mem_closure_iff]
    intro ρ hρ
    let x : ℝ := x₀ + ρ / 2
    have hx_gt : Real.exp L < x := by dsimp [x, x₀]; linarith
    have hx_pos : 0 < x := lt_trans (Real.exp_pos L) hx_gt
    refine ⟨(x : ℂ), ⟨?_, fun h => by have := Complex.ofReal_injective h; dsimp [x] at this; linarith⟩, ?_⟩
    · show LHS (x : ℂ) - RHS (x : ℂ) = 0
      dsimp [LHS, RHS]
      rw [← Complex.ofReal_log hx_pos.le,
        hankelBorel_laplace_inversion_real hk hL hβ1 hβ2 hβ_kδ hC_g hg_diff hg_bd hx_gt, sub_self]
    · rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      dsimp [x]; rw [show x₀ - (x₀ + ρ / 2) = -(ρ / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith)
  exact sub_eq_zero.mp (hzero_on hu)

end ChowlaChowla

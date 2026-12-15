/-
  ChowlaMorseCharts.lean — Lean 4.36.0 + Mathlib v4.36.0
  Holomorphic Even Descent, Polynomial-Quotient Local Morse Chart `Ψ_ν`, Convex-Cone Ray
  Continuation `starLift`, Active/Inactive Cut-Jump Dichotomy (`ν = 0` Nonzero Lead),
  and Odd-`d` Endpoint Kernel `e_{d, L}` with Exact `O(‖t‖^{d-1})` / `O(‖t‖^L)` Vanishing.

  Target toolchain: Lean 4.36.0 + Mathlib v4.36.0 (`autoImplicit = false`,
  `relaxedAutoImplicit = false`). Every public declaration depends on no axioms outside
  the standard three `[propext, Classical.choice, Quot.sound]`.
-/

import ChowlaSaddleGeometry

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Classical Topology Real NNReal
open MeasureTheory Filter Set

noncomputable section

namespace ChowlaChowla

/-!
## Section 1: Schwarz Reflection, Holomorphic Even Descent, & Local Morse Chart `Ψ_ν`
-/

/-- Schwarz-reflected kernel `b*(t) = conj(b(conj(t)))`. -/
def conjKernel (b : ℂ → ℂ) (t : ℂ) : ℂ := starRingEnd ℂ (b (starRingEnd ℂ t))

/-- Holomorphy of Schwarz reflection `z ↦ conj(f(conj z))`. -/
theorem hasDerivAt_conjKernel {f : ℂ → ℂ} {f' z : ℂ}
    (hf : HasDerivAt f f' (starRingEnd ℂ z)) :
    HasDerivAt (conjKernel f) (starRingEnd ℂ f') z := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hf ε hε)
  refine Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ, fun t ⟨ht, ht0⟩ => ?_⟩
  have ht_conj : starRingEnd ℂ t ∈ Metric.ball (0 : ℂ) δ := by
    simpa [Metric.mem_ball, dist_zero_right, Complex.norm_conj] using ht
  have ht_conj0 : starRingEnd ℂ t ∈ ({(0 : ℂ)}ᶜ : Set ℂ) :=
    fun h => ht0 (by simpa using congrArg (starRingEnd ℂ) h)
  have hstep := hball ⟨ht_conj, ht_conj0⟩
  have hrew : t⁻¹ • (conjKernel f (z + t) - conjKernel f z) - starRingEnd ℂ f' =
      starRingEnd ℂ ((starRingEnd ℂ t)⁻¹ • (f (starRingEnd ℂ z + starRingEnd ℂ t) - f (starRingEnd ℂ z)) - f') := by
    unfold conjKernel
    simp [smul_eq_mul, map_sub, map_mul, map_inv₀, map_add]
  change dist (t⁻¹ • (conjKernel f (z + t) - conjKernel f z)) (starRingEnd ℂ f') < ε
  rw [dist_eq_norm, hrew, Complex.norm_conj]
  simpa [dist_eq_norm] using hstep

/-- Exact conjugation of `laplaceRay` along `ψ = 0` for real `u > 0`. -/
theorem conj_laplaceRay_zero (b : ℂ → ℂ) (κ : ℝ) {u : ℝ} (_hu : 0 < u) :
    starRingEnd ℂ (laplaceRay b κ 0 (u : ℂ)) = laplaceRay (conjKernel b) κ 0 (u : ℂ) := by
  unfold laplaceRay conjKernel
  rw [← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr_pos : (0 : ℝ) < r := hr
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, mul_one, map_mul,
    ← Complex.exp_conj, map_neg, Complex.conj_ofReal]
  congr 1
  rw [← Complex.ofReal_cpow hr_pos.le, Complex.conj_ofReal]

/-- Holomorphic descent of an even holomorphic function `g(ζ)` on `closedBall 0 r` to `ball 0 (r^2)` via
`evenDescend g r t := (2πi)⁻¹ ∮_{C(0, r)} (ζ g(ζ)) / (ζ^2 - t) dζ`. -/
def evenDescend (g : ℂ → ℂ) (r : ℝ) (t : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    circleIntegral (fun ζ : ℂ => ζ * g ζ / (ζ ^ 2 - t)) 0 r

theorem evenDescend_differentiableOn {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hg : ContinuousOn g (Metric.sphere (0 : ℂ) r)) :
    DifferentiableOn ℂ (evenDescend g r) (Metric.ball 0 (r ^ 2)) := by
  intro t₀ ht₀
  have ht₀_norm : ‖t₀‖ < r ^ 2 := by simpa [Metric.mem_ball, dist_zero_right] using ht₀
  let δ : ℝ := (r ^ 2 - ‖t₀‖) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr ht₀_norm)
  have hg_bdd : ∃ M : ℝ, 0 < M ∧ ∀ ζ ∈ Metric.sphere (0 : ℂ) r, ‖g ζ‖ ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn hg
    exact ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      fun ζ hζ => (hM ζ hζ).trans (le_max_left _ _)⟩
  obtain ⟨M, hM, hM_bd⟩ := hg_bdd
  -- Rewrite `circleIntegral` explicitly as `∫ θ in Ioc 0 (2π), deriv (circleMap 0 r) θ • (...)`!
  let F : ℂ → ℝ → ℂ := fun t θ =>
    deriv (circleMap 0 r) θ * (circleMap 0 r θ * g (circleMap 0 r θ) / ((circleMap 0 r θ) ^ 2 - t))
  let F' : ℂ → ℝ → ℂ := fun t θ =>
    deriv (circleMap 0 r) θ * (circleMap 0 r θ * g (circleMap 0 r θ) / ((circleMap 0 r θ) ^ 2 - t) ^ 2)
  have hrew : ∀ t, evenDescend g r t = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), F t θ := by
    intro t; unfold evenDescend circleIntegral
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    rfl
  have hlow : ∀ (t : ℂ) (θ : ℝ), t ∈ Metric.ball t₀ δ → δ ≤ ‖(circleMap 0 r θ) ^ 2 - t‖ := fun t θ ht => by
    have hcm : ‖circleMap 0 r θ‖ = r := by simp [circleMap, abs_of_pos hr]
    have ht_lt : ‖t‖ < r ^ 2 - δ := by
      have h1 : ‖t - t₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using ht
      have h2 : ‖t‖ - ‖t₀‖ ≤ ‖t - t₀‖ := norm_sub_norm_le t t₀
      dsimp [δ] at h1 ⊢; linarith
    have hsub := norm_sub_norm_le ((circleMap 0 r θ) ^ 2) t
    rw [norm_pow, hcm] at hsub
    linarith
  have hcont_F : ∀ t ∈ Metric.ball t₀ δ, Continuous (F t) := fun t ht => by
    have hcm_cont : Continuous (circleMap 0 r) := continuous_circleMap 0 r
    have hderiv_eq : deriv (circleMap 0 r) = fun θ => circleMap 0 r θ * Complex.I :=
      funext fun θ => deriv_circleMap 0 r θ
    have hg_comp : Continuous (fun θ => g (circleMap 0 r θ)) :=
      hg.comp_continuous hcm_cont (fun θ => by simp [circleMap, abs_of_pos hr])
    dsimp [F]; rw [hderiv_eq]
    exact (hcm_cont.mul continuous_const).mul
      ((hcm_cont.mul hg_comp).div ((hcm_cont.pow 2).sub continuous_const) fun θ =>
        norm_pos_iff.mp (lt_of_lt_of_le hδ (hlow t θ ht)))
  have hcont_F' : Continuous (F' t₀) := by
    have hcm_cont : Continuous (circleMap 0 r) := continuous_circleMap 0 r
    have hderiv_eq : deriv (circleMap 0 r) = fun θ => circleMap 0 r θ * Complex.I :=
      funext fun θ => deriv_circleMap 0 r θ
    have hg_comp : Continuous (fun θ => g (circleMap 0 r θ)) :=
      hg.comp_continuous hcm_cont (fun θ => by simp [circleMap, abs_of_pos hr])
    dsimp [F']; rw [hderiv_eq]
    exact (hcm_cont.mul continuous_const).mul
      ((hcm_cont.mul hg_comp).div (((hcm_cont.pow 2).sub continuous_const).pow 2) fun θ =>
        pow_ne_zero 2 (norm_pos_iff.mp (lt_of_lt_of_le hδ (hlow t₀ θ (Metric.mem_ball_self hδ)))))
  have hstep := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t₀ hδ)
    (Filter.mem_of_superset (Metric.ball_mem_nhds t₀ hδ) fun t ht => (hcont_F t ht).aestronglyMeasurable)
    ((hcont_F t₀ (Metric.mem_ball_self hδ)).integrableOn_Ioc)
    hcont_F'.aestronglyMeasurable
    (ae_of_all _ fun θ t ht => by
      have hcm : ‖circleMap 0 r θ‖ = r := by simp [circleMap, abs_of_pos hr]
      have hd_cm : ‖deriv (circleMap 0 r) θ‖ = r := by
        rw [deriv_circleMap, norm_mul, hcm, Complex.norm_I, mul_one]
      have hg_le : ‖g (circleMap 0 r θ)‖ ≤ M := hM_bd _ (by simp [hcm])
      have hden : δ ^ 2 ≤ ‖(circleMap 0 r θ) ^ 2 - t‖ ^ 2 :=
        pow_le_pow_left₀ hδ.le (hlow t θ ht) 2
      dsimp [F']
      rw [norm_mul, norm_div, norm_mul, norm_pow, hd_cm, hcm]
      calc r * (r * ‖g (circleMap 0 r θ)‖ / ‖(circleMap 0 r θ) ^ 2 - t‖ ^ 2)
          ≤ r * (r * M / δ ^ 2) := by gcongr
        _ = r ^ 2 * M / δ ^ 2 := by ring)
    ((integrableOn_const (hs := measure_Ioc_lt_top.ne)) :
      IntegrableOn (fun _ : ℝ => r ^ 2 * M / δ ^ 2) (Ioc 0 (2 * Real.pi)) volume)
    (ae_of_all _ fun θ t ht => by
      have hne : (circleMap 0 r θ) ^ 2 - t ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hδ (hlow t θ ht))
      have hsub : HasDerivAt (fun w : ℂ => (circleMap 0 r θ) ^ 2 - w) (-1) t :=
        (hasDerivAt_id' t).const_sub ((circleMap 0 r θ) ^ 2)
      have hinv := hsub.inv hne
      have hdiv := hinv.const_mul (circleMap 0 r θ * g (circleMap 0 r θ))
      have hmul := hdiv.const_mul (deriv (circleMap 0 r) θ)
      refine hmul.congr_deriv ?_
      dsimp [F']; ring)
  have hdiff : DifferentiableAt ℂ (evenDescend g r) t₀ := by
    rw [show evenDescend g r = fun t => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), F t θ from funext hrew]
    exact hstep.2.differentiableAt.const_mul _
  exact hdiff.differentiableWithinAt

theorem evenDescend_sq {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (Metric.closedBall 0 r))
    (_heven : ∀ ζ ∈ Metric.sphere (0 : ℂ) r, g (-ζ) = g ζ)
    {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ Metric.ball (0 : ℂ) r) :
    evenDescend g r (ζ₀ ^ 2) = (g ζ₀ + g (-ζ₀)) / 2 := by
  have h2piI : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
  have hneg_mem : -ζ₀ ∈ Metric.ball (0 : ℂ) r := by
    simpa [Metric.mem_ball, dist_zero_right] using hζ₀
  have h1 := Complex.circleIntegral_div_sub_of_differentiable_on_off_countable
    (c := (0 : ℂ)) (w := ζ₀) (R := r) Set.countable_empty hζ₀ hg.continuousOn
    (fun z hz => (hg z (Metric.ball_subset_closedBall hz.1)).differentiableAt
      (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz.1) Metric.ball_subset_closedBall))
  have h2 := Complex.circleIntegral_div_sub_of_differentiable_on_off_countable
    (c := (0 : ℂ)) (w := -ζ₀) (R := r) Set.countable_empty hneg_mem hg.continuousOn
    (fun z hz => (hg z (Metric.ball_subset_closedBall hz.1)).differentiableAt
      (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz.1) Metric.ball_subset_closedBall))
  have hint1 : CircleIntegrable (fun ζ : ℂ => g ζ / (ζ - ζ₀)) 0 r :=
    ContinuousOn.circleIntegrable hr.le ((hg.continuousOn.mono Metric.sphere_subset_closedBall).div
      (continuousOn_id.sub continuousOn_const) fun ζ hζ h0 => by
        have hζr : ‖ζ‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
        have hlt : ‖ζ₀‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hζ₀
        rw [sub_eq_zero.mp h0] at hζr; linarith)
  have hint2 : CircleIntegrable (fun ζ : ℂ => g ζ / (ζ - -ζ₀)) 0 r :=
    ContinuousOn.circleIntegrable hr.le ((hg.continuousOn.mono Metric.sphere_subset_closedBall).div
      (continuousOn_id.sub continuousOn_const) fun ζ hζ h0 => by
        have hζr : ‖ζ‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
        have hlt : ‖-ζ₀‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hneg_mem
        rw [sub_eq_zero.mp h0] at hζr; linarith)
  unfold evenDescend
  have hcongr : circleIntegral (fun ζ : ℂ => ζ * g ζ / (ζ ^ 2 - ζ₀ ^ 2)) 0 r =
      (1 / 2 : ℂ) * circleIntegral (fun ζ : ℂ => g ζ / (ζ - ζ₀) + g ζ / (ζ - -ζ₀)) 0 r := by
    rw [← circleIntegral.integral_const_mul]
    refine circleIntegral.integral_congr hr.le fun ζ hζ => ?_
    have hζr : ‖ζ‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
    have hlt : ‖ζ₀‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hζ₀
    have hne1 : ζ - ζ₀ ≠ 0 := fun h0 => by rw [sub_eq_zero.mp h0] at hζr; linarith
    have hne2 : ζ + ζ₀ ≠ 0 := fun h0 => by
      have : ζ = -ζ₀ := eq_neg_of_add_eq_zero_left h0
      rw [this, norm_neg] at hζr; linarith
    have hfac : ζ ^ 2 - ζ₀ ^ 2 = (ζ - ζ₀) * (ζ + ζ₀) := by ring
    rw [sub_neg_eq_add, hfac]
    field_simp [hne1, hne2]; ring
  rw [hcongr, circleIntegral.integral_add hint1 hint2, h1, h2]
  field_simp [h2piI]

/-- Explicit binomial quotient polynomial `Q_ν(z) = (P_+(y_ν + z) - σ_ν) / z^2` at `y_ν = saddlePoint d 1 ν`. -/
def morseQuotPoly (d ν : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (d - 1),
    ((Nat.choose d (k + 2) : ℕ) : ℂ) * (saddlePoint d 1 ν) ^ (d - (k + 2)) * z ^ k

theorem phasePoly_sub_saddleValue_eq_sq_mul {d : ℕ} (hd : 3 ≤ d) (ν : ℕ) (z : ℂ) :
    phasePoly d (saddlePoint d 1 ν + z) - saddleValue d 1 ν = z ^ 2 * morseQuotPoly d ν z := by
  rw [← phasePoly_saddlePoint (by omega) ν]
  unfold phasePoly morseQuotPoly
  rw [add_comm (saddlePoint d 1 ν) z, add_pow]
  have hsplit : ∑ m ∈ Finset.range (d + 1), (saddlePoint d 1 ν) ^ (d - m) * z ^ m * (Nat.choose d m : ℂ) =
      (saddlePoint d 1 ν) ^ d + (d : ℂ) * (saddlePoint d 1 ν) ^ (d - 1) * z +
        z ^ 2 * ∑ k ∈ Finset.range (d - 1), ((Nat.choose d (k + 2) : ℕ) : ℂ) * (saddlePoint d 1 ν) ^ (d - (k + 2)) * z ^ k := by
    rw [show d + 1 = 2 + (d - 1) by omega, Finset.sum_range_add]
    have h01 : ∑ m ∈ Finset.range 2, (saddlePoint d 1 ν) ^ (d - m) * z ^ m * (Nat.choose d m : ℂ) =
        (saddlePoint d 1 ν) ^ d + (d : ℂ) * (saddlePoint d 1 ν) ^ (d - 1) * z := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [Nat.choose_zero_right, Nat.choose_one_right]; ring
    rw [h01, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show 2 + k = k + 2 by omega, pow_add]; ring
  have hsum_comm : ∑ m ∈ Finset.range (d + 1), z ^ m * (saddlePoint d 1 ν) ^ (d - m) * (Nat.choose d m : ℂ) =
      ∑ m ∈ Finset.range (d + 1), (saddlePoint d 1 ν) ^ (d - m) * z ^ m * (Nat.choose d m : ℂ) :=
    Finset.sum_congr rfl fun m _ => by ring
  rw [hsum_comm, hsplit]
  have hcrit := saddlePoint_pow_eq d (by omega) 1 (Or.inl rfl) ν
  simp only [Int.cast_one, one_mul] at hcrit
  linear_combination z * hcrit

theorem morseQuotPoly_zero {d : ℕ} (hd : 3 ≤ d) (ν : ℕ) :
    morseQuotPoly d ν 0 = phasePolyDeriv2 d (saddlePoint d 1 ν) / 2 := by
  unfold morseQuotPoly phasePolyDeriv2
  rw [Finset.sum_eq_single 0]
  · simp only [zero_add, pow_zero, mul_one, Nat.choose_two_right]
    have hd_sub : d * (d - 1) / 2 * 2 = d * (d - 1) := Nat.div_mul_cancel (Nat.even_mul_pred_self d).two_dvd
    have hcast : (((d * (d - 1) / 2 : ℕ) : ℂ)) * 2 = (d : ℂ) * ((d - 1 : ℕ) : ℂ) := by exact_mod_cast hd_sub
    field_simp [(two_ne_zero : (2 : ℂ) ≠ 0)]
    linear_combination hcast * (saddlePoint d 1 ν) ^ (d - 2)
  · intro k _ hk0; rw [zero_pow hk0, mul_zero]
  · intro h0; exact (h0 (Finset.mem_range.mpr (by omega))).elim

/-- **Local Morse Lemma:** at every critical point `y_ν = saddlePoint d 1 ν`, there exist `ρ_ν > 0`
and a biholomorphic chart `Ψ` on `closedBall 0 ρ_ν` with `Ψ 0 = y_ν`, `deriv Ψ 0 ≠ 0`,
`P_+(Ψ ζ) = σ_ν + ζ^2`, and an open neighborhood `U_ν ∋ y_ν` on which every root of
`P_+(y) = σ_ν + ζ^2` satisfies `y = Ψ ζ ∨ y = Ψ (-ζ)`. -/
theorem exists_morse_chart {d : ℕ} (hd : 3 ≤ d) (ν : ℕ) :
    ∃ (ρ r_U : ℝ) (Ψ : ℂ → ℂ) (c₀ : ℂ), 0 < ρ ∧ 0 < r_U ∧ c₀ ≠ 0 ∧
      Ψ 0 = saddlePoint d 1 ν ∧
      HasStrictDerivAt Ψ c₀⁻¹ 0 ∧
      DifferentiableOn ℂ Ψ (Metric.closedBall 0 ρ) ∧
      (∀ ζ ∈ Metric.closedBall (0 : ℂ) ρ, phasePoly d (Ψ ζ) = saddleValue d 1 ν + ζ ^ 2) ∧
      Set.InjOn Ψ (Metric.closedBall 0 ρ) ∧
      (∀ y ∈ Metric.ball (saddlePoint d 1 ν) r_U,
        ∃ ζ ∈ Metric.ball (0 : ℂ) ρ, Ψ ζ = y) := by
  let y_ν := saddlePoint d 1 ν
  let Q := morseQuotPoly d ν
  have hQ0_ne : Q 0 ≠ 0 := by
    dsimp [Q]; rw [morseQuotPoly_zero hd ν]
    exact div_ne_zero (phasePolyDeriv2_saddlePoint_ne_zero hd ν) two_ne_zero
  let c₀ : ℂ := Complex.exp ((1 / 2 : ℂ) * Complex.log (Q 0))
  have hc₀_ne : c₀ ≠ 0 := Complex.exp_ne_zero _
  have hc₀_sq : c₀ ^ 2 = Q 0 := by
    dsimp [c₀]; rw [sq, ← Complex.exp_add, show (1 / 2 : ℂ) * Complex.log (Q 0) + (1 / 2 : ℂ) * Complex.log (Q 0) =
      Complex.log (Q 0) by ring, Complex.exp_log hQ0_ne]
  have hQ_diff : Differentiable ℂ Q := by
    unfold Q morseQuotPoly
    exact Differentiable.fun_sum fun k _ => (differentiable_pow k).const_mul _
  have hQ_cont : Continuous Q := hQ_diff.continuous
  -- On `Metric.ball 0 r₁`, `‖Q z / Q 0 - 1‖ < 1/2` so `Q z / Q 0 ∈ slitPlane` (`Re > 1/2`)!
  have hdiv_cont : ContinuousAt (fun z => Q z / Q 0) 0 := (hQ_cont.div_const (Q 0)).continuousAt
  have hdiv_ball : ∀ᶠ z in 𝓝 (0 : ℂ), Q z / Q 0 ∈ Metric.ball (1 : ℂ) (1 / 2) := by
    have h1 : Metric.ball (1 : ℂ) (1 / 2) ∈ 𝓝 (Q 0 / Q 0) := by
      rw [div_self hQ0_ne]; exact Metric.ball_mem_nhds 1 (by norm_num)
    exact hdiv_cont.eventually h1
  obtain ⟨r₁, hr₁, hr₁_bd⟩ := Metric.eventually_nhds_iff.mp hdiv_ball
  let h : ℂ → ℂ := fun z => z * c₀ * Complex.exp ((1 / 2 : ℂ) * Complex.log (Q z / Q 0))
  have hh0 : h 0 = 0 := by dsimp [h]; simp
  have hh_sq : ∀ z ∈ Metric.ball (0 : ℂ) r₁, (h z) ^ 2 = phasePoly d (y_ν + z) - saddleValue d 1 ν := fun z hz => by
    have hQz_ne : Q z / Q 0 ≠ 0 := fun h0 => by
      have h1 : dist (Q z / Q 0) 1 < 1 / 2 := Metric.mem_ball.mp (hr₁_bd (Metric.mem_ball.mp hz))
      rw [h0, dist_eq_norm, zero_sub, norm_neg, norm_one] at h1; norm_num at h1
    dsimp [h]
    rw [mul_pow, mul_pow, hc₀_sq,
      show Complex.exp ((1 / 2 : ℂ) * Complex.log (Q z / Q 0)) ^ 2 = Q z / Q 0 by
        rw [sq, ← Complex.exp_add, show (1 / 2 : ℂ) * Complex.log (Q z / Q 0) +
          (1 / 2 : ℂ) * Complex.log (Q z / Q 0) = Complex.log (Q z / Q 0) by ring, Complex.exp_log hQz_ne],
      mul_assoc, mul_div_cancel₀ _ hQ0_ne]
    exact (phasePoly_sub_saddleValue_eq_sq_mul hd ν z).symm
  have hh_slit : ∀ z ∈ Metric.ball (0 : ℂ) r₁, Q z / Q 0 ∈ Complex.slitPlane := fun z hz => Or.inl (by
    have h1 : dist (Q z / Q 0) 1 < 1 / 2 := Metric.mem_ball.mp (hr₁_bd (Metric.mem_ball.mp hz))
    rw [dist_eq_norm] at h1
    have hre := (abs_le.mp ((Complex.abs_re_le_norm _).trans h1.le)).1
    simp only [Complex.sub_re, Complex.one_re] at hre
    linarith)
  have hh_sd : HasStrictDerivAt h c₀ 0 := by
    have hs_diff : HasStrictDerivAt (fun z => c₀ * Complex.exp ((1 / 2 : ℂ) * Complex.log (Q z / Q 0)))
        (deriv (fun z => c₀ * Complex.exp ((1 / 2 : ℂ) * Complex.log (Q z / Q 0))) 0) 0 := by
      have hd_on : DifferentiableOn ℂ (fun z => c₀ * Complex.exp ((1 / 2 : ℂ) * Complex.log (Q z / Q 0)))
          (Metric.ball 0 r₁) := fun z hz =>
        ((((((hQ_diff z).div_const (Q 0)).clog (hh_slit z hz)).const_mul (1 / 2 : ℂ)).cexp).const_mul c₀).differentiableWithinAt
      exact ((Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball).mpr hd_on 0
        (Metric.mem_ball_self hr₁)).hasStrictDerivAt
    have hmul : HasStrictDerivAt (fun z : ℂ => z * (c₀ * Complex.exp ((1 / 2 : ℂ) * Complex.log (Q z / Q 0))))
        (1 * (c₀ * Complex.exp ((1 / 2 : ℂ) * Complex.log (Q 0 / Q 0))) +
          0 * deriv (fun z => c₀ * Complex.exp ((1 / 2 : ℂ) * Complex.log (Q z / Q 0))) 0) 0 :=
      (hasStrictDerivAt_id (0 : ℂ)).mul hs_diff
    have hs0 : c₀ * Complex.exp ((1 / 2 : ℂ) * Complex.log (Q 0 / Q 0)) = c₀ := by
      rw [div_self hQ0_ne, Complex.log_one, mul_zero, Complex.exp_zero, mul_one]
    have hrew : h = fun z => z * (c₀ * Complex.exp ((1 / 2 : ℂ) * Complex.log (Q z / Q 0))) :=
      funext fun z => by dsimp [h]; ring
    rw [hrew]
    rw [hs0, one_mul, zero_mul, add_zero] at hmul
    exact hmul
  let φ := hh_sd.localInverse h c₀ 0 hc₀_ne
  have hφ_sd : HasStrictDerivAt φ c₀⁻¹ 0 := by rw [← hh0]; exact hh_sd.to_localInverse hc₀_ne
  have hleft := hh_sd.eventually_left_inverse hc₀_ne
  have hright := hh_sd.eventually_right_inverse hc₀_ne
  rw [hh0] at hright
  have hh_diff_ev : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ Metric.ball (0 : ℂ) r₁ := Metric.ball_mem_nhds 0 hr₁
  have hh_deriv_ne : ∀ᶠ z in 𝓝 (0 : ℂ), deriv h z ≠ 0 := by
    have hd_on : DifferentiableOn ℂ h (Metric.ball 0 r₁) := fun z hz =>
      ((differentiableAt_id.mul_const c₀).mul
        (((((hQ_diff z).div_const (Q 0)).clog (hh_slit z hz)).const_mul (1 / 2 : ℂ)).cexp)).differentiableWithinAt
    have ha := ((Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball).mpr hd_on 0
      (Metric.mem_ball_self hr₁)).deriv
    exact ha.continuousAt.eventually_ne (by rw [hh_sd.hasDerivAt.deriv]; exact hc₀_ne)
  obtain ⟨r₂, hr₂, hr₂_prop⟩ := Metric.eventually_nhds_iff.mp ((hleft.and hh_diff_ev).and hh_deriv_ne)
  have hφ0 : φ 0 = 0 := by
    have h0 := (hr₂_prop (y := (0 : ℂ)) (by simpa using hr₂)).1.1
    rwa [hh0] at h0
  have hφ_in : ∀ᶠ ζ in 𝓝 (0 : ℂ), φ ζ ∈ Metric.ball (0 : ℂ) r₂ := by
    have hbm : Metric.ball (0 : ℂ) r₂ ∈ 𝓝 (φ 0) := by rw [hφ0]; exact Metric.ball_mem_nhds 0 hr₂
    exact hφ_sd.hasDerivAt.continuousAt.eventually hbm
  obtain ⟨ρ₂, hρ₂, hρ₂_prop⟩ := Metric.eventually_nhds_iff.mp (hφ_in.and hright)
  let ρ : ℝ := ρ₂ / 2
  have hρ : 0 < ρ := half_pos hρ₂
  -- Pick `r_U ≤ r₂` so `h` maps `ball 0 r_U` into `ball 0 ρ`!
  have hh_cont : ContinuousAt h 0 := hh_sd.hasDerivAt.continuousAt
  obtain ⟨r_U0, hr_U0, hr_U0_prop⟩ := Metric.eventually_nhds_iff.mp
    (hh_cont.eventually (by rw [hh0]; exact Metric.ball_mem_nhds 0 hρ))
  let r_U : ℝ := min r₂ r_U0
  let Ψ : ℂ → ℂ := fun ζ => y_ν + φ ζ
  refine ⟨ρ, r_U, Ψ, c₀, hρ, lt_min hr₂ hr_U0, hc₀_ne, by simp [Ψ, hφ0, y_ν],
    by simpa [Ψ] using hφ_sd.const_add y_ν, ?_, ?_, ?_, ?_⟩
  · intro ζ hζ
    have hζ2 : dist ζ 0 < ρ₂ := lt_of_le_of_lt (Metric.mem_closedBall.mp hζ) (half_lt_self hρ₂)
    obtain ⟨hmem_r2, hright_ζ⟩ := hρ₂_prop hζ2
    have hφ_in_r1 : φ ζ ∈ Metric.ball (0 : ℂ) r₁ := (hr₂_prop (Metric.mem_ball.mp hmem_r2)).1.2
    have hhd_on : DifferentiableOn ℂ h (Metric.ball 0 r₁) := fun z hz =>
      ((differentiableAt_id.mul_const c₀).mul
        (((((hQ_diff z).div_const (Q 0)).clog (hh_slit z hz)).const_mul (1 / 2 : ℂ)).cexp)).differentiableWithinAt
    have hsd_h := ((Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball).mpr hhd_on
      (φ ζ) hφ_in_r1).hasStrictDerivAt
    have hne_dh : deriv h (φ ζ) ≠ 0 := (hr₂_prop (Metric.mem_ball.mp hmem_r2)).2
    have hleft_loc : ∀ᶠ z in 𝓝 (φ ζ), φ (h z) = z :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hmem_r2) fun z hz => (hr₂_prop hz).1.1
    have hsd_φ := hsd_h.to_local_left_inverse hne_dh hleft_loc
    rw [hright_ζ] at hsd_φ
    exact (hsd_φ.hasDerivAt.differentiableAt.const_add y_ν).differentiableWithinAt
  · intro ζ hζ
    have hζ2 : dist ζ 0 < ρ₂ := lt_of_le_of_lt (Metric.mem_closedBall.mp hζ) (half_lt_self hρ₂)
    obtain ⟨hmem_r2, hright_ζ⟩ := hρ₂_prop hζ2
    have h1 := hh_sq (φ ζ) (hr₂_prop (Metric.mem_ball.mp hmem_r2)).1.2
    rw [hright_ζ] at h1
    dsimp [Ψ]; linear_combination -h1
  · intro ζ₁ hζ₁ ζ₂ hζ₂ hEq
    have h1 : φ ζ₁ = φ ζ₂ := add_left_cancel hEq
    dsimp only [φ] at h1
    have hζ₁2 : dist ζ₁ 0 < ρ₂ := lt_of_le_of_lt (Metric.mem_closedBall.mp hζ₁) (half_lt_self hρ₂)
    have hζ₂2 : dist ζ₂ 0 < ρ₂ := lt_of_le_of_lt (Metric.mem_closedBall.mp hζ₂) (half_lt_self hρ₂)
    rw [← (hρ₂_prop hζ₁2).2, ← (hρ₂_prop hζ₂2).2, h1]
  · intro y hy
    have hz_r2 : dist (y - y_ν) 0 < r₂ := by
      have : dist y y_ν < r_U := Metric.mem_ball.mp hy
      rw [dist_zero_right, ← dist_eq_norm]; exact lt_of_lt_of_le this (min_le_left _ _)
    have hz_rU0 : dist (y - y_ν) 0 < r_U0 := by
      have : dist y y_ν < r_U := Metric.mem_ball.mp hy
      rw [dist_zero_right, ← dist_eq_norm]; exact lt_of_lt_of_le this (min_le_right _ _)
    refine ⟨h (y - y_ν), hr_U0_prop hz_rU0, ?_⟩
    dsimp only [Ψ, φ]; rw [(hr₂_prop hz_r2).1.1]; ring

/-!
## Section 2: Convex Open Cone `openCone α` & Star-Shaped Analytic Continuation `starLift`
-/

/-- The symmetric open sector `openCone α = {t ≠ 0 | |arg t| < α}`. -/
def openCone (α : ℝ) : Set ℂ := {t : ℂ | t ≠ 0 ∧ |Complex.arg t| < α}

private lemma real_sin_abs_of_lt_pi {θ : ℝ} (h : |θ| < Real.pi) : Real.sin |θ| = |Real.sin θ| := by
  rcases le_total 0 θ with h0 | h0
  · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [abs_of_nonneg h0]))]
  · rw [abs_of_nonpos h0, Real.sin_neg, abs_of_nonpos]
    have h1 : 0 ≤ Real.sin (-θ) := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h0) (by linarith [abs_of_nonpos h0])
    rw [Real.sin_neg] at h1; linarith

theorem isOpen_openCone {α : ℝ} (_hα : 0 < α) (hα_lt : α < Real.pi) : IsOpen (openCone α) := by
  rw [isOpen_iff_mem_nhds]
  intro t ht
  have hslit : t ∈ Complex.slitPlane := by
    by_contra hnot
    simp only [Complex.slitPlane, mem_ofPred_eq, not_or, not_lt, not_ne_iff] at hnot
    have hpi : Complex.arg t = Real.pi :=
      Complex.arg_eq_pi_iff.mpr ⟨lt_of_le_of_ne hnot.1 (fun h0 => ht.1 (Complex.ext h0 hnot.2)), hnot.2⟩
    have harg := ht.2
    rw [hpi, abs_of_pos Real.pi_pos] at harg; linarith
  exact Filter.inter_mem (isOpen_ne.mem_nhds ht.1)
    ((Complex.continuousAt_arg hslit).preimage_mem_nhds
      ((isOpen_lt continuous_abs continuous_const).mem_nhds ht.2))

theorem openCone_iff_re_im {α : ℝ} (hα : 0 < α) (hα2 : α < Real.pi / 2) (t : ℂ) :
    t ∈ openCone α ↔ 0 < t.re ∧ |t.im| < t.re * Real.tan α := by
  have hcosα : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα2⟩
  constructor
  · rintro ⟨ht, harg⟩
    have hre_eq : t.re = ‖t‖ * Real.cos (Complex.arg t) := by
      rw [Complex.cos_arg ht, mul_div_cancel₀ _ (norm_pos_iff.mpr ht).ne']
    have him_eq : t.im = ‖t‖ * Real.sin (Complex.arg t) := by
      rw [Complex.sin_arg, mul_div_cancel₀ _ (norm_pos_iff.mpr ht).ne']
    have hre : 0 < t.re := by
      rw [hre_eq]
      exact mul_pos (norm_pos_iff.mpr ht)
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp harg).1], by linarith [(abs_lt.mp harg).2]⟩)
    refine ⟨hre, ?_⟩
    rw [him_eq, hre_eq, abs_mul,
      abs_of_nonneg (norm_nonneg t), mul_assoc, Real.tan_eq_sin_div_cos]
    have hcos_t : 0 < Real.cos (Complex.arg t) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp harg).1], by linarith [(abs_lt.mp harg).2]⟩
    refine mul_lt_mul_of_pos_left ?_ (norm_pos_iff.mpr ht)
    rw [← real_sin_abs_of_lt_pi (by linarith [Real.pi_pos]), ← Real.cos_abs (Complex.arg t)]
    have htan_lt : Real.tan |Complex.arg t| < Real.tan α :=
      Real.strictMonoOn_tan ⟨by linarith [abs_nonneg (Complex.arg t), Real.pi_pos], by linarith⟩
        ⟨by linarith [Real.pi_pos], hα2⟩ harg
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos,
      div_lt_div_iff₀ (by rwa [Real.cos_abs]) hcosα] at htan_lt
    rw [mul_div_assoc', lt_div_iff₀ hcosα, mul_comm (Real.cos |Complex.arg t|)]
    exact htan_lt
  · rintro ⟨hre, him⟩
    have ht_ne : t ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hre; linarith
    refine ⟨ht_ne, ?_⟩
    have habs_lt_pi2 : |Complex.arg t| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
    have hcos_t : 0 < Real.cos |Complex.arg t| :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg (Complex.arg t), Real.pi_pos], habs_lt_pi2⟩
    have htan_lt : Real.tan |Complex.arg t| < Real.tan α := by
      have hre_eq : t.re = ‖t‖ * Real.cos (Complex.arg t) := by
        rw [Complex.cos_arg ht_ne, mul_div_cancel₀ _ (norm_pos_iff.mpr ht_ne).ne']
      have him_eq : t.im = ‖t‖ * Real.sin (Complex.arg t) := by
        rw [Complex.sin_arg, mul_div_cancel₀ _ (norm_pos_iff.mpr ht_ne).ne']
      rw [him_eq, hre_eq, abs_mul,
        abs_of_nonneg (norm_nonneg t), mul_assoc] at him
      have h1 := lt_of_mul_lt_mul_left him (norm_nonneg t)
      rw [Real.tan_eq_sin_div_cos, real_sin_abs_of_lt_pi (by linarith [Real.pi_pos]), Real.cos_abs,
        div_lt_iff₀ (by rwa [← Real.cos_abs])]
      rwa [mul_comm]
    by_contra hge; push Not at hge
    have hle := Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith [Real.pi_pos], hα2⟩
      ⟨by linarith [abs_nonneg (Complex.arg t), Real.pi_pos], habs_lt_pi2⟩ hge
    linarith

theorem convex_openCone {α : ℝ} (hα : 0 < α) (hα2 : α < Real.pi / 2) : Convex ℝ (openCone α) := by
  intro x hx y hy a b ha hb hab
  rw [openCone_iff_re_im hα hα2] at hx hy ⊢
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  have hre_pos : 0 < a * x.re + b * y.re := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith [hy.1]
    · nlinarith [hx.1, hy.1]
  refine ⟨hre_pos, ?_⟩
  calc |a * x.im + b * y.im| ≤ |a * x.im| + |b * y.im| := abs_add_le _ _
    _ = a * |x.im| + b * |y.im| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ < a * (x.re * Real.tan α) + b * (y.re * Real.tan α) := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith
          subst hb1; linarith [hy.2]
        · rcases eq_or_lt_of_le hb with rfl | hb'
          · have ha1 : a = 1 := by linarith
            subst ha1; linarith [hx.2]
          · exact add_lt_add (mul_lt_mul_of_pos_left hx.2 ha') (mul_lt_mul_of_pos_left hy.2 hb')
    _ = (a * x.re + b * y.re) * Real.tan α := by ring

/-- **Universal Star-Shaped Analytic Continuation `starLift`:**
Given an open set `U ⊆ ℂ` star-shaped around `w_base ∈ U` that avoids ALL critical values
`saddleValue d 1 ν`, and an initial root `y_base` with `P_+(y_base) = w_base`, the straight-segment
ODE lift from `w_base` to `w` defines a HOLOMORPHIC function `starLift d w_base y_base : ℂ → ℂ` on
all of `U` satisfying `P_+(starLift w) = w` and `HasStrictDerivAt starLift (P'_+(starLift w))⁻¹ w`. -/
def starLift (d : ℕ) (w_base y_base w : ℂ) : ℂ :=
  if h : 3 ≤ d ∧ phasePoly d y_base = w_base ∧
      (∀ r ∈ Icc (0 : ℝ) 1, ∀ ν : Fin (d - 1), w_base + (r : ℂ) * (w - w_base) ≠ saddleValue d 1 ν.val) then
    (rayLift_exists h.1 w_base (w - w_base) y_base zero_le_one h.2.1 h.2.2).choose 1
  else 0

theorem starLift_eq_of_lift {d : ℕ} (hd : 3 ≤ d) {w_base y_base w : ℂ}
    (hinit : phasePoly d y_base = w_base)
    (havoid : ∀ r ∈ Icc (0 : ℝ) 1, ∀ ν : Fin (d - 1), w_base + (r : ℂ) * (w - w_base) ≠ saddleValue d 1 ν.val)
    {β : ℝ → ℂ} (hβ0 : β 0 = y_base) (hβc : ContinuousOn β (Icc 0 1))
    (hβP : ∀ r ∈ Icc (0 : ℝ) 1, phasePoly d (β r) = w_base + (r : ℂ) * (w - w_base)) :
    starLift d w_base y_base w = β 1 := by
  unfold starLift
  split_ifs with hcond
  swap
  · exact (hcond ⟨hd, hinit, havoid⟩).elim
  set ex := rayLift_exists hcond.1 w_base (w - w_base) y_base zero_le_one hcond.2.1 hcond.2.2
  have hspec := ex.choose_spec
  have hP'_ne : ∀ r ∈ Icc (0 : ℝ) 1, phasePolyDeriv d (ex.choose r) ≠ 0 := fun r hr h0 => by
    obtain ⟨ν, hν⟩ := (phasePolyDeriv_eq_zero_iff hd _).mp h0
    have h1 := hspec.2.1 r hr
    rw [hν, phasePoly_saddlePoint (by omega) ν.val] at h1
    exact havoid r hr ν h1.symm
  exact phasePoly_lift_unique_on_Icc hd zero_le_one
    (fun r hr => (hspec.2.2 r hr).continuousWithinAt) hβc (hspec.1.trans hβ0.symm)
    hspec.2.1 hβP hP'_ne 1 (right_mem_Icc.mpr zero_le_one)

theorem starLift_phasePoly {d : ℕ} (hd : 3 ≤ d) {w_base y_base w : ℂ}
    (hinit : phasePoly d y_base = w_base)
    (havoid : ∀ r ∈ Icc (0 : ℝ) 1, ∀ ν : Fin (d - 1), w_base + (r : ℂ) * (w - w_base) ≠ saddleValue d 1 ν.val) :
    phasePoly d (starLift d w_base y_base w) = w := by
  unfold starLift
  split_ifs with hcond
  swap
  · exact (hcond ⟨hd, hinit, havoid⟩).elim
  have h1 := (rayLift_exists hcond.1 w_base (w - w_base) y_base zero_le_one hcond.2.1 hcond.2.2).choose_spec.2.1
    1 (right_mem_Icc.mpr zero_le_one)
  simpa using h1

theorem starLift_hasStrictDerivAt {d : ℕ} (hd : 3 ≤ d) {U : Set ℂ} (hU_open : IsOpen U)
    {w_base y_base : ℂ} (hinit : phasePoly d y_base = w_base)
    (hstar : ∀ w ∈ U, ∀ r ∈ Icc (0 : ℝ) 1, ∀ ν : Fin (d - 1),
      w_base + (r : ℂ) * (w - w_base) ≠ saddleValue d 1 ν.val)
    {w : ℂ} (hw : w ∈ U) :
    HasStrictDerivAt (starLift d w_base y_base) (phasePolyDeriv d (starLift d w_base y_base w))⁻¹ w := by
  obtain ⟨α, hα0, hαP, hαd⟩ := rayLift_exists hd w_base (w - w_base) y_base zero_le_one hinit (hstar w hw)
  have hαc : ContinuousOn α (Icc 0 1) := fun r hr => (hαd r hr).continuousWithinAt
  have hα1 : starLift d w_base y_base w = α 1 := starLift_eq_of_lift hd hinit (hstar w hw) hα0 hαc hαP
  obtain ⟨δ₁, _, ψ, hδ₁, _, hψ_sd, _, hψ_match⟩ :=
    rayLift_holomorphic_end hd w_base (w - w_base) y_base zero_le_one hinit (hstar w hw) hα0 hαP hαc
  have hsd' : HasStrictDerivAt ψ (phasePolyDeriv d (starLift d w_base y_base w))⁻¹ w := by
    rw [hα1]; simpa using hψ_sd
  refine hsd'.congr_of_eventuallyEq ?_
  filter_upwards [hU_open.mem_nhds hw, Metric.ball_mem_nhds w hδ₁] with z hzU hzB
  obtain ⟨β, hβ0, hβP, hβd⟩ := rayLift_exists hd w_base (z - w_base) y_base zero_le_one hinit (hstar z hzU)
  have hβc : ContinuousOn β (Icc 0 1) := fun r hr => (hβd r hr).continuousWithinAt
  have hz_eq := starLift_eq_of_lift hd hinit (hstar z hzU) hβ0 hβc hβP
  have hmatch := hψ_match w_base (z - w_base) y_base β (by simpa using hδ₁)
    (by
      rw [show (z - w_base) - (w - w_base) = z - w by ring, ← dist_eq_norm]
      exact Metric.mem_ball.mp hzB)
    (by simpa using hδ₁) hβ0 hβc hβP
  rw [hz_eq, hmatch]; simp

/-!
## Section 3: Uniform Lower Bound on `‖P'_+(y)‖` on Closed Sets Avoiding Critical Values
-/

/-- On ANY closed set `K ⊆ ℂ` avoiding all critical values `saddleValue d 1 ν`, `‖P'_+(y)‖` is
uniformly bounded below by a positive constant `c_K > 0` for every `y` with `P_+(y) ∈ K`. -/
theorem phasePolyDeriv_uniform_lower_of_isClosed {d : ℕ} (hd : 3 ≤ d) {K : Set ℂ}
    (hK_closed : IsClosed K)
    (hK_avoid : ∀ ν : Fin (d - 1), saddleValue d 1 ν.val ∉ K) :
    ∃ c_K : ℝ, 0 < c_K ∧ ∀ y : ℂ, phasePoly d y ∈ K → c_K ≤ ‖phasePolyDeriv d y‖ := by
  have hP_cont : Continuous (phasePoly d) := (continuous_pow d).sub (continuous_const.mul continuous_id)
  have hP'_cont : Continuous (phasePolyDeriv d) :=
    (continuous_const.mul (continuous_pow (d - 1))).sub continuous_const
  let C_loc : Set ℂ := Metric.closedBall (0 : ℂ) 2 ∩ (phasePoly d) ⁻¹' K
  have hC_comp : IsCompact C_loc := (isCompact_closedBall (0 : ℂ) 2).inter_right (hK_closed.preimage hP_cont)
  have hbig : ∀ y : ℂ, 2 ≤ ‖y‖ → (1 : ℝ) ≤ ‖phasePolyDeriv d y‖ := fun y hy => by
    unfold phasePolyDeriv
    have h1 := norm_sub_norm_le ((d : ℂ) * y ^ (d - 1)) Complex.I
    rw [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_I] at h1
    have hpow : (4 : ℝ) ≤ ‖y‖ ^ (d - 1) := calc
      (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ (d - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ ‖y‖ ^ (d - 1) := pow_le_pow_left₀ (by norm_num) hy (d - 1)
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  by_cases hne : C_loc.Nonempty
  · obtain ⟨y_m, hy_m, hmin⟩ := hC_comp.exists_isMinOn hne hP'_cont.norm.continuousOn
    have hpos : 0 < ‖phasePolyDeriv d y_m‖ := by
      rw [norm_pos_iff]
      intro h0
      obtain ⟨ν, rfl⟩ := (phasePolyDeriv_eq_zero_iff hd y_m).mp h0
      exact hK_avoid ν (by rw [← phasePoly_saddlePoint (d := d) (by omega) ν.val]; exact hy_m.2)
    refine ⟨min 1 ‖phasePolyDeriv d y_m‖, lt_min zero_lt_one hpos, fun y hy => ?_⟩
    by_cases hy2 : ‖y‖ ≤ 2
    · exact le_trans (min_le_right _ _) (hmin ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hy2, hy⟩)
    · exact le_trans (min_le_left _ _) (hbig y (le_of_not_ge hy2))
  · refine ⟨1, zero_lt_one, fun y hy => ?_⟩
    by_cases hy2 : ‖y‖ ≤ 2
    · exfalso; exact hne ⟨y, by simpa [Metric.mem_closedBall, dist_zero_right] using hy2, hy⟩
    · exact hbig y (le_of_not_ge hy2)

/-!
## Section 4: Active/Inactive Dichotomy & Complete Saddle Borel Kernels (`exists_saddle_kernel`)
-/

private lemma horizSheet_continuousOn_crit {d : ℕ} (hd : 3 ≤ d) {ν : Fin (d - 1)}
    (hy_ok : Even d ∨ (saddleValue d 1 ν.val).im ≤ 0) :
    ContinuousOn (fun x : ℝ => horizSheet d ((x : ℂ) + ((saddleValue d 1 ν.val).im : ℂ) * Complex.I))
      (Ico (|(saddleValue d 1 ν.val).im| ^ d) (saddleValue d 1 ν.val).re) := by
  let c_ν : ℝ := (saddleValue d 1 ν.val).im
  let σ_re : ℝ := (saddleValue d 1 ν.val).re
  have havoid : ∀ R < σ_re, ∀ μ : Fin (d - 1), 0 < (saddleValue d 1 μ.val).re →
      c_ν = (saddleValue d 1 μ.val).im → R < (saddleValue d 1 μ.val).re := fun R hR μ _ him => by
    have hμ : μ = ν := (saddleValue_im_inj hd him).symm
    subst hμ; exact hR
  let γ : ℝ → ℂ := fun x => horizSheet d ((x : ℂ) + (c_ν : ℂ) * Complex.I)
  intro x hx
  let R := (x + σ_re) / 2
  have hR_lt : R < σ_re := by dsimp [R]; linarith [hx.2]
  have hx_lt_R : x < R := by dsimp [R]; linarith [hx.2]
  obtain ⟨α, hα0, hαP, hαd⟩ := rayLift_exists hd (((|c_ν| ^ d : ℝ) : ℂ) + (c_ν : ℂ) * Complex.I) 1
    ((-c_ν : ℝ) : ℂ) (by linarith [hx.1, hx_lt_R]) (phasePoly_neg_real hd hy_ok)
    (horizRay_avoids_saddles hd (havoid R hR_lt))
  have hαc : ContinuousOn α (Icc 0 (R - |c_ν| ^ d)) := fun r hr => (hαd r hr).continuousWithinAt
  have heq_on : Set.EqOn γ (fun t => α (t - |c_ν| ^ d)) (Icc (|c_ν| ^ d) R) := fun t ht =>
    horizSheet_eq_of_lift hd hy_ok (by linarith [hx.1, hx_lt_R]) (havoid R hR_lt)
      hα0 (fun r hr => by simpa using hαP r hr) hαc ht
  have hsub_c : ContinuousWithinAt (fun t : ℝ => t - |c_ν| ^ d) (Icc (|c_ν| ^ d) R) x :=
    (continuous_id.sub continuous_const).continuousWithinAt
  have hmaps : Set.MapsTo (fun t : ℝ => t - |c_ν| ^ d) (Icc (|c_ν| ^ d) R) (Icc 0 (R - |c_ν| ^ d)) :=
    fun t ht => ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 _⟩
  have hc : ContinuousWithinAt γ (Icc (|c_ν| ^ d) R) x :=
    (ContinuousWithinAt.comp (g := α) (f := fun t : ℝ => t - |c_ν| ^ d)
      (hαc (x - |c_ν| ^ d) ⟨sub_nonneg.mpr hx.1, by linarith⟩) hsub_c hmaps).congr
      heq_on (heq_on ⟨hx.1, hx_lt_R.le⟩)
  exact hc.mono_of_mem_nhdsWithin (Filter.mem_of_superset
    (Filter.inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds hx_lt_R)) self_mem_nhdsWithin)
    fun t ht => ⟨ht.2.1, ht.1.le⟩)

/-- Finite-root convergence: along any critical height `c_ν = Im σ_ν` (`Re σ_ν > 0`),
`horizSheet d (x + i c_ν)` converges as `x → (Re σ_ν)⁻` to a UNIQUE root `y_*` of `P_+(y_*) = σ_ν`. -/
theorem horizSheet_tendsto_root_at_crit {d : ℕ} (hd : 3 ≤ d) {ν : Fin (d - 1)}
    (hre : 0 < (saddleValue d 1 ν.val).re) (hy_ok : Even d ∨ (saddleValue d 1 ν.val).im ≤ 0) :
    ∃ y_star : ℂ, phasePoly d y_star = saddleValue d 1 ν.val ∧
      Tendsto (fun x : ℝ => horizSheet d ((x : ℂ) + ((saddleValue d 1 ν.val).im : ℂ) * Complex.I))
        (𝓝[<] (saddleValue d 1 ν.val).re) (𝓝 y_star) := by
  let c_ν : ℝ := (saddleValue d 1 ν.val).im
  let σ_re : ℝ := (saddleValue d 1 ν.val).re
  have hx0_lt : |c_ν| ^ d < σ_re := by
    have := real_curve_left_of_pos_re_saddles hd hre
    dsimp [c_ν, σ_re]; linarith
  have havoid : ∀ R < σ_re, ∀ μ : Fin (d - 1), 0 < (saddleValue d 1 μ.val).re →
      c_ν = (saddleValue d 1 μ.val).im → R < (saddleValue d 1 μ.val).re := fun R hR μ _ him => by
    have hμ : μ = ν := (saddleValue_im_inj hd him).symm
    subst hμ; exact hR
  let γ : ℝ → ℂ := fun x => horizSheet d ((x : ℂ) + (c_ν : ℂ) * Complex.I)
  have hγ_P : ∀ x ∈ Ico (|c_ν| ^ d) σ_re, phasePoly d (γ x) = (x : ℂ) + (c_ν : ℂ) * Complex.I := fun x hx =>
    horizSheet_phasePoly hd (hy_ok.imp id fun h => by simpa [c_ν] using h) (by simpa using hx.1)
      (by simpa using havoid x hx.2)
  have hγ_cont : ContinuousOn γ (Ico (|c_ν| ^ d) σ_re) := horizSheet_continuousOn_crit hd hy_ok
  -- The root set `Z := {y : ℂ | P_+(y) = σ_ν}` is FINITE (roots of a nonzero degree-`d` polynomial)!
  let poly : Polynomial ℂ := Polynomial.X ^ d - Polynomial.C Complex.I * Polynomial.X - Polynomial.C (saddleValue d 1 ν.val)
  have hpoly_ne : poly ≠ 0 := by
    intro h0
    have hcd := congrArg (fun p : Polynomial ℂ => p.coeff d) h0
    have h1 : (Polynomial.C Complex.I * Polynomial.X : Polynomial ℂ).coeff d = 0 := by
      rw [Polynomial.coeff_C_mul_X]; simp [show d ≠ 1 by omega]
    have h2 : (Polynomial.C (saddleValue d 1 ν.val) : Polynomial ℂ).coeff d = 0 :=
      Polynomial.coeff_C_of_ne_zero (by omega)
    simp [poly, h1, h2] at hcd
  let Z : Finset ℂ := poly.roots.toFinset
  have hZ_iff : ∀ y : ℂ, y ∈ Z ↔ phasePoly d y = saddleValue d 1 ν.val := fun y => by
    simp only [Z, Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot.def,
      poly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, phasePoly, sub_eq_zero]
  -- Pick `B` so `γ x ∈ closedBall 0 B` for all `x ∈ Ico (|c_ν|^d) σ_re`:
  let B : ℝ := 2 * (1 + σ_re + |c_ν|) + 1
  have hγ_bdd : ∀ x ∈ Ico (|c_ν| ^ d) σ_re, γ x ∈ Metric.closedBall (0 : ℂ) B := fun x hx => by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := phasePoly_root_norm_le_linear hd (hγ_P x hx)
    have hw : ‖(x : ℂ) + (c_ν : ℂ) * Complex.I‖ ≤ σ_re + |c_ν| := by
      calc ‖(x : ℂ) + (c_ν : ℂ) * Complex.I‖ ≤ ‖(x : ℂ)‖ + ‖(c_ν : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |x| + |c_ν| := by rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ σ_re + |c_ν| := by
            have hx_nn : 0 ≤ x := le_trans (pow_nonneg (abs_nonneg c_ν) d) hx.1
            rw [abs_of_nonneg hx_nn]; linarith [hx.2]
    dsimp [B]; linarith
  -- Extract ONE cluster point `y_star` of `γ x` as `x → σ_re⁻` in compact `closedBall 0 B`!
  have : (𝓝[<] σ_re).NeBot := nhdsLT_neBot σ_re
  have hfreq_B : ∃ᶠ x in 𝓝[<] σ_re, γ x ∈ Metric.closedBall (0 : ℂ) B :=
    Filter.Eventually.frequently (Filter.Eventually.mono (Ioo_mem_nhdsLT hx0_lt) fun x hx => hγ_bdd x ⟨hx.1.le, hx.2⟩)
  obtain ⟨y_star, _, hclust⟩ := (isCompact_closedBall (0 : ℂ) B).exists_mapClusterPt_of_frequently hfreq_B
  have hP_cont : Continuous (phasePoly d) := (continuous_pow d).sub (continuous_const.mul continuous_id)
  have hP_tend : Tendsto (fun x : ℝ => phasePoly d (γ x)) (𝓝[<] σ_re) (𝓝 (saddleValue d 1 ν.val)) := by
    have h1 : Tendsto (fun x : ℝ => (x : ℂ) + (c_ν : ℂ) * Complex.I) (𝓝[<] σ_re)
        (𝓝 ((σ_re : ℂ) + (c_ν : ℂ) * Complex.I)) :=
      ((Complex.continuous_ofReal.add continuous_const).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have hσ_eq : (σ_re : ℂ) + (c_ν : ℂ) * Complex.I = saddleValue d 1 ν.val := Complex.re_add_im _
    rw [hσ_eq] at h1
    exact h1.congr' (Filter.Eventually.mono (Ioo_mem_nhdsLT hx0_lt) fun x hx => (hγ_P x ⟨hx.1.le, hx.2⟩).symm)
  obtain ⟨seq, hseq_y, hseq_f⟩ := hclust.exists_seq_tendsto
  have hy_star_P : phasePoly d y_star = saddleValue d 1 ν.val :=
    tendsto_nhds_unique (hP_cont.continuousAt.tendsto.comp hseq_y) (hP_tend.comp hseq_f)
  refine ⟨y_star, hy_star_P, ?_⟩
  -- Because `Z` is FINITE, `y_star` is isolated from `Z \ {y_star}`! Connectedness forces `γ x → y_star`!
  let Z_other : Finset ℂ := Z.erase y_star
  let r_sep : ℝ := if h : Z_other.Nonempty then
    (Z_other.inf' h fun z => ‖z - y_star‖) / 3 else 1
  have hr_sep : 0 < r_sep := by
    dsimp [r_sep]; split_ifs with h
    · refine div_pos ?_ (by norm_num)
      rw [Finset.lt_inf'_iff]; intro z hz
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hz))
    · exact zero_lt_one
  rw [Metric.tendsto_nhds]
  intro ε hε
  let r_t : ℝ := min ε r_sep
  have hr_t : 0 < r_t := lt_min hε hr_sep
  -- On the compact set `K_out := closedBall 0 B ∩ (⋃ z ∈ Z, ball z r_t)ᶜ`, `‖P_+(y) - σ_ν‖ ≥ δ_out > 0`!
  let U_roots : Set ℂ := ⋃ z ∈ Z, Metric.ball z r_t
  have hU_open : IsOpen U_roots := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  let K_out : Set ℂ := Metric.closedBall (0 : ℂ) B ∩ U_rootsᶜ
  have hK_comp : IsCompact K_out := (isCompact_closedBall (0 : ℂ) B).inter_right hU_open.isClosed_compl
  have hP_pos_out : ∀ y ∈ K_out, 0 < ‖phasePoly d y - saddleValue d 1 ν.val‖ := fun y hy => by
    rw [norm_pos_iff, sub_ne_zero]
    intro h0
    have hyZ : y ∈ Z := (hZ_iff y).mpr h0
    exact hy.2 (Set.mem_biUnion hyZ (Metric.mem_ball_self hr_t))
  have hev_in_U : ∀ᶠ x in 𝓝[<] σ_re, γ x ∈ U_roots := by
    by_cases hKne : K_out.Nonempty
    · obtain ⟨y_m, hy_m, hmin⟩ := hK_comp.exists_isMinOn hKne
        (f := fun y : ℂ => ‖phasePoly d y - saddleValue d 1 ν.val‖) (hP_cont.sub continuous_const).norm.continuousOn
      have hδm : 0 < ‖phasePoly d y_m - saddleValue d 1 ν.val‖ := hP_pos_out y_m hy_m
      have hev1 : ∀ᶠ x in 𝓝[<] σ_re, ‖phasePoly d (γ x) - saddleValue d 1 ν.val‖ <
          ‖phasePoly d y_m - saddleValue d 1 ν.val‖ :=
        Filter.Eventually.mono (Metric.tendsto_nhds.mp hP_tend _ hδm) fun x hx => by simpa [dist_eq_norm] using hx
      filter_upwards [hev1, Ioo_mem_nhdsLT hx0_lt] with x hx1 hx2
      by_contra hnot
      have hle : ‖phasePoly d y_m - saddleValue d 1 ν.val‖ ≤ ‖phasePoly d (γ x) - saddleValue d 1 ν.val‖ :=
        hmin ⟨hγ_bdd x ⟨hx2.1.le, hx2.2⟩, hnot⟩
      linarith
    · filter_upwards [Ioo_mem_nhdsLT hx0_lt] with x hx2
      by_contra hnot; exact hKne ⟨γ x, hγ_bdd x ⟨hx2.1.le, hx2.2⟩, hnot⟩
  -- Pick `a ∈ (|c_ν|^d, σ_re)` so for ALL `x ∈ Ioo a σ_re`, `γ x ∈ U_roots`!
  obtain ⟨δ_a, hδ_a, hδ_a_prop⟩ := Metric.mem_nhdsWithin_iff.mp
    (Filter.Eventually.and hev_in_U (Ioo_mem_nhdsLT hx0_lt))
  let a : ℝ := σ_re - δ_a
  have ha_lt : a < σ_re := sub_lt_self σ_re hδ_a
  have ha_prop : ∀ x : ℝ, a < x → x < σ_re → γ x ∈ U_roots ∧ x ∈ Ioo (|c_ν| ^ d) σ_re := fun x hax hxσ =>
    hδ_a_prop ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hxσ)]; dsimp [a] at hax; linarith, hxσ⟩
  let a₁ : ℝ := max a (|c_ν| ^ d)
  have ha₁_lt : a₁ < σ_re := max_lt ha_lt hx0_lt
  -- Since `y_star` is a cluster point, `∃ x₁ ∈ Ioo a₁ σ_re` with `γ x₁ ∈ Metric.ball y_star r_t`!
  have hfreq_ball : ∃ᶠ x in 𝓝[<] σ_re, γ x ∈ Metric.ball y_star r_t :=
    hclust.frequently (Metric.ball_mem_nhds y_star hr_t)
  obtain ⟨x₁, hx₁_ball, hx₁_ioo⟩ := (Filter.Frequently.and_eventually hfreq_ball (Ioo_mem_nhdsLT ha₁_lt)).exists
  -- On `Ioo a₁ σ_re` (connected!), `Metric.ball y_star r_t` is CLOPEN inside `U_roots` (disjoint from all other balls)!
  have hdisj : ∀ z ∈ Z_other, Disjoint (Metric.ball y_star r_t) (Metric.ball z r_t) := fun z hz => by
    rw [Set.disjoint_left]
    intro w hw1 hw2
    have hdist_yz : 3 * r_sep ≤ ‖z - y_star‖ := by
      have hne_z : Z_other.Nonempty := ⟨z, hz⟩
      have hr_eq : r_sep = (Z_other.inf' hne_z fun u => ‖u - y_star‖) / 3 := by dsimp [r_sep]; split_ifs; rfl
      have hle : Z_other.inf' hne_z (fun u => ‖u - y_star‖) ≤ ‖z - y_star‖ :=
        Finset.inf'_le (fun u => ‖u - y_star‖) hz
      linarith
    have hw1' : ‖w - y_star‖ < r_sep := lt_of_lt_of_le (dist_eq_norm w y_star ▸ Metric.mem_ball.mp hw1) (min_le_right _ _)
    have hw2' : ‖w - z‖ < r_sep := lt_of_lt_of_le (dist_eq_norm w z ▸ Metric.mem_ball.mp hw2) (min_le_right _ _)
    have htri : ‖z - y_star‖ ≤ ‖w - y_star‖ + ‖w - z‖ := by
      calc ‖z - y_star‖ = ‖(w - y_star) - (w - z)‖ := by ring_nf
        _ ≤ ‖w - y_star‖ + ‖w - z‖ := norm_sub_le _ _
    linarith
  let E : Set (Ioo a₁ σ_re) := {x | γ x.val ∈ Metric.ball y_star r_t}
  have hsub_ioo : Ioo a₁ σ_re ⊆ Ico (|c_ν| ^ d) σ_re := fun x hx =>
    ⟨le_trans (le_max_right a _) hx.1.le, hx.2⟩
  have hγ_sub : Continuous (fun x : Ioo a₁ σ_re => γ x.val) :=
    (hγ_cont.mono hsub_ioo).domRestrict
  have hE_open : IsOpen E := Metric.isOpen_ball.preimage hγ_sub
  have hE_closed : IsClosed E := by
    rw [← isOpen_compl_iff]
    have hcompl : Eᶜ = (fun x : Ioo a₁ σ_re => γ x.val) ⁻¹' (⋃ z ∈ Z_other, Metric.ball z r_t) := by
      ext x; simp only [mem_compl_iff, E, mem_ofPred_eq, mem_preimage, mem_iUnion]
      constructor
      · intro hnot
        have hxU : γ x.val ∈ U_roots := (ha_prop x.val (lt_of_le_of_lt (le_max_left a _) x.property.1) x.property.2).1
        rcases Set.mem_iUnion₂.mp hxU with ⟨z, hzZ, hxz⟩
        refine ⟨z, Finset.mem_erase.mpr ⟨fun hEq => hnot (hEq ▸ hxz), hzZ⟩, hxz⟩
      · rintro ⟨z, hzO, hxz⟩ hy_in
        exact Set.disjoint_left.mp (hdisj z hzO) hy_in hxz
    rw [hcompl]
    exact (isOpen_biUnion fun _ _ => Metric.isOpen_ball).preimage hγ_sub
  have : ConnectedSpace (Ioo a₁ σ_re) :=
    isConnected_iff_connectedSpace.mp ⟨⟨(a₁ + σ_re) / 2, by linarith, by linarith⟩, isPreconnected_Ioo⟩
  have hE_univ : E = Set.univ := IsClopen.eq_univ ⟨hE_closed, hE_open⟩ ⟨⟨x₁, hx₁_ioo⟩, hx₁_ball⟩
  filter_upwards [Ioo_mem_nhdsLT ha₁_lt] with x hx
  have hxE : (⟨x, hx⟩ : Ioo a₁ σ_re) ∈ E := by rw [hE_univ]; trivial
  exact lt_of_lt_of_le (Metric.mem_ball.mp hxE) (min_le_left _ _)

/-- Principal complex square root `csqrt t := exp((1/2) * log t)` on `Complex.slitPlane`. -/
def csqrt (t : ℂ) : ℂ := Complex.exp ((1 / 2 : ℂ) * Complex.log t)

lemma csqrt_sq {t : ℂ} (ht : t ≠ 0) : (csqrt t) ^ 2 = t := by
  unfold csqrt
  rw [sq, ← Complex.exp_add, show (1 / 2 : ℂ) * Complex.log t + (1 / 2 : ℂ) * Complex.log t =
    Complex.log t by ring, Complex.exp_log ht]

lemma csqrt_norm {t : ℂ} (ht : t ≠ 0) : ‖csqrt t‖ = Real.sqrt ‖t‖ := by
  have hsq : ‖csqrt t‖ ^ 2 = ‖t‖ := by rw [← norm_pow, csqrt_sq ht]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

lemma csqrt_hasDerivAt {t : ℂ} (ht : t ∈ Complex.slitPlane) :
    HasDerivAt csqrt (1 / (2 * csqrt t)) t := by
  unfold csqrt
  have ht_ne : t ≠ 0 := Complex.slitPlane_ne_zero ht
  have h1 := ((Complex.hasDerivAt_log ht).const_mul (1 / 2 : ℂ)).cexp
  refine h1.congr_deriv ?_
  set w : ℂ := Complex.exp ((1 / 2 : ℂ) * Complex.log t)
  have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
  have hsq : w * w = t := by rw [← sq]; exact csqrt_sq ht_ne
  rw [← hsq, mul_inv]
  have hrew : w * ((1 / 2 : ℂ) * (w⁻¹ * w⁻¹)) = (w * w⁻¹) * ((1 / 2 : ℂ) * w⁻¹) := by ring
  rw [hrew, mul_inv_cancel₀ hw_ne, one_mul, one_div, one_div, mul_inv]

lemma csqrt_ofReal_pos {r : ℝ} (hr : 0 < r) : csqrt (r : ℂ) = ((Real.sqrt r : ℝ) : ℂ) := by
  unfold csqrt
  rw [← Complex.ofReal_log hr.le, show (1 / 2 : ℂ) * (Real.log r : ℂ) = ((1 / 2 * Real.log r : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr, mul_comm]

lemma csqrt_neg_real_upper {s : ℝ} (hs : 0 < s) :
    Tendsto csqrt (𝓝[ {t : ℂ | 0 < t.im} ] (-(s : ℂ))) (𝓝 (Complex.I * ((Real.sqrt s : ℝ) : ℂ))) := by
  have hlog_tend : Tendsto Complex.log (𝓝[ {t : ℂ | 0 < t.im} ] (-(s : ℂ)))
      (𝓝 ((Real.log s : ℂ) + (Real.pi : ℂ) * Complex.I)) := by
    have hre : Tendsto (fun t : ℂ => (Complex.log t).re) (𝓝[ {t : ℂ | 0 < t.im} ] (-(s : ℂ)))
        (𝓝 (Real.log s)) := by
      have h1 : Tendsto (fun t : ℂ => Real.log ‖t‖) (𝓝 (-(s : ℂ))) (𝓝 (Real.log s)) := by
        have hcont_log : ContinuousAt (fun t : ℂ => Real.log ‖t‖) (-(s : ℂ)) :=
          ContinuousAt.comp (g := Real.log) (f := fun t : ℂ => ‖t‖)
            (Real.continuousAt_log (by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hs.le]; exact hs.ne'))
            continuous_norm.continuousAt
        simpa [Complex.norm_real, Real.norm_of_nonneg hs.le] using hcont_log.tendsto
      exact (h1.mono_left nhdsWithin_le_nhds).congr fun t => (Complex.log_re t).symm
    have him : Tendsto (fun t : ℂ => (Complex.log t).im) (𝓝[ {t : ℂ | 0 < t.im} ] (-(s : ℂ)))
        (𝓝 Real.pi) := by
      -- For `t` near `-s` with `t.im > 0`, `t.re < 0`, so `arg t = arcsin((-t).im / ‖t‖) + π → π`!
      have hre_neg : ∀ᶠ t : ℂ in 𝓝[ {t : ℂ | 0 < t.im} ] (-(s : ℂ)), t.re < 0 :=
        nhdsWithin_le_nhds ((isOpen_lt Complex.continuous_re (continuous_const : Continuous (fun _ : ℂ => (0 : ℝ)))).mem_nhds (by simpa using hs))
      have heq_arg : ∀ᶠ t : ℂ in 𝓝[ {t : ℂ | 0 < t.im} ] (-(s : ℂ)),
          (Complex.log t).im = Real.arcsin ((-t).im / ‖t‖) + Real.pi := by
        filter_upwards [hre_neg, self_mem_nhdsWithin] with t htre htim
        rw [Complex.log_im, Complex.arg_of_re_neg_of_im_nonneg htre (le_of_lt htim)]
      have hlim : Tendsto (fun t : ℂ => Real.arcsin ((-t).im / ‖t‖) + Real.pi)
          (𝓝 (-(s : ℂ))) (𝓝 (Real.arcsin ((-(-(s : ℂ))).im / ‖-(s : ℂ)‖) + Real.pi)) :=
        ((ContinuousAt.comp (g := Real.arcsin) (f := fun t : ℂ => (-t).im / ‖t‖)
          Real.continuous_arcsin.continuousAt
          ((Complex.continuous_im.comp continuous_neg).continuousAt.div continuous_norm.continuousAt
            (by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hs.le]; exact hs.ne'))).add
          continuousAt_const).tendsto
      rw [neg_neg, Complex.ofReal_im, zero_div, Real.arcsin_zero, zero_add] at hlim
      exact (hlim.mono_left nhdsWithin_le_nhds).congr' (Filter.Eventually.mono heq_arg fun _ h => h.symm)
    have hcomb : Tendsto (fun t : ℂ => ((Complex.log t).re : ℂ) + ((Complex.log t).im : ℂ) * Complex.I)
        (𝓝[ {t : ℂ | 0 < t.im} ] (-(s : ℂ))) (𝓝 ((Real.log s : ℂ) + (Real.pi : ℂ) * Complex.I)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hre).add
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp him).mul (tendsto_const_nhds (x := Complex.I)))
    exact hcomb.congr fun t => Complex.re_add_im (Complex.log t)
  have hexp := (Complex.continuous_exp.continuousAt.tendsto.comp (hlog_tend.const_mul (1 / 2 : ℂ)))
  have hval : Complex.exp ((1 / 2 : ℂ) * ((Real.log s : ℂ) + (Real.pi : ℂ) * Complex.I)) =
      Complex.I * ((Real.sqrt s : ℝ) : ℂ) := by
    rw [mul_add, Complex.exp_add, show (1 / 2 : ℂ) * ((Real.pi : ℂ) * Complex.I) = (Real.pi / 2 : ℂ) * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I, show (1 / 2 : ℂ) * (Real.log s : ℂ) = ((1 / 2 * Real.log s : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hs, mul_comm (Real.log s), mul_comm]
  rwa [hval] at hexp

lemma csqrt_neg_real_lower {s : ℝ} (hs : 0 < s) :
    Tendsto csqrt (𝓝[ {t : ℂ | t.im < 0} ] (-(s : ℂ))) (𝓝 (-Complex.I * ((Real.sqrt s : ℝ) : ℂ))) := by
  have hlog_tend : Tendsto Complex.log (𝓝[ {t : ℂ | t.im < 0} ] (-(s : ℂ)))
      (𝓝 ((Real.log s : ℂ) - (Real.pi : ℂ) * Complex.I)) := by
    have hre : Tendsto (fun t : ℂ => (Complex.log t).re) (𝓝[ {t : ℂ | t.im < 0} ] (-(s : ℂ)))
        (𝓝 (Real.log s)) := by
      have h1 : Tendsto (fun t : ℂ => Real.log ‖t‖) (𝓝 (-(s : ℂ))) (𝓝 (Real.log s)) := by
        have hcont_log : ContinuousAt (fun t : ℂ => Real.log ‖t‖) (-(s : ℂ)) :=
          ContinuousAt.comp (g := Real.log) (f := fun t : ℂ => ‖t‖)
            (Real.continuousAt_log (by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hs.le]; exact hs.ne'))
            continuous_norm.continuousAt
        simpa [Complex.norm_real, Real.norm_of_nonneg hs.le] using hcont_log.tendsto
      exact (h1.mono_left nhdsWithin_le_nhds).congr fun t => (Complex.log_re t).symm
    have him : Tendsto (fun t : ℂ => (Complex.log t).im) (𝓝[ {t : ℂ | t.im < 0} ] (-(s : ℂ)))
        (𝓝 (-Real.pi)) := by
      have hre_neg : ∀ᶠ t : ℂ in 𝓝[ {t : ℂ | t.im < 0} ] (-(s : ℂ)), t.re < 0 :=
        nhdsWithin_le_nhds ((isOpen_lt Complex.continuous_re (continuous_const : Continuous (fun _ : ℂ => (0 : ℝ)))).mem_nhds (by simpa using hs))
      have heq_arg : ∀ᶠ t : ℂ in 𝓝[ {t : ℂ | t.im < 0} ] (-(s : ℂ)),
          (Complex.log t).im = Real.arcsin ((-t).im / ‖t‖) - Real.pi := by
        filter_upwards [hre_neg, self_mem_nhdsWithin] with t htre htim
        rw [Complex.log_im, Complex.arg_of_re_neg_of_im_neg htre htim]
      have hlim : Tendsto (fun t : ℂ => Real.arcsin ((-t).im / ‖t‖) - Real.pi)
          (𝓝 (-(s : ℂ))) (𝓝 (Real.arcsin ((-(-(s : ℂ))).im / ‖-(s : ℂ)‖) - Real.pi)) :=
        ((ContinuousAt.comp (g := Real.arcsin) (f := fun t : ℂ => (-t).im / ‖t‖)
          Real.continuous_arcsin.continuousAt
          ((Complex.continuous_im.comp continuous_neg).continuousAt.div continuous_norm.continuousAt
            (by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hs.le]; exact hs.ne'))).sub
          continuousAt_const).tendsto
      rw [neg_neg, Complex.ofReal_im, zero_div, Real.arcsin_zero, zero_sub] at hlim
      exact (hlim.mono_left nhdsWithin_le_nhds).congr' (Filter.Eventually.mono heq_arg fun _ h => h.symm)
    have hcomb : Tendsto (fun t : ℂ => ((Complex.log t).re : ℂ) + ((Complex.log t).im : ℂ) * Complex.I)
        (𝓝[ {t : ℂ | t.im < 0} ] (-(s : ℂ))) (𝓝 ((Real.log s : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hre).add
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp him).mul (tendsto_const_nhds (x := Complex.I)))
    have hlim_eq : (Real.log s : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I = (Real.log s : ℂ) - (Real.pi : ℂ) * Complex.I := by
      push_cast; ring
    rw [hlim_eq] at hcomb
    exact hcomb.congr fun t => Complex.re_add_im (Complex.log t)
  have hexp := (Complex.continuous_exp.continuousAt.tendsto.comp (hlog_tend.const_mul (1 / 2 : ℂ)))
  have hval : Complex.exp ((1 / 2 : ℂ) * ((Real.log s : ℂ) - (Real.pi : ℂ) * Complex.I)) =
      -Complex.I * ((Real.sqrt s : ℝ) : ℂ) := by
    rw [mul_sub, Complex.exp_sub, show (1 / 2 : ℂ) * ((Real.pi : ℂ) * Complex.I) = (Real.pi / 2 : ℂ) * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I, show (1 / 2 : ℂ) * (Real.log s : ℂ) = ((1 / 2 * Real.log s : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hs, mul_comm (Real.log s),
      div_eq_mul_inv, show (Complex.I)⁻¹ = -Complex.I from inv_eq_of_mul_eq_one_right (by simp), mul_comm]
  rwa [hval] at hexp


/-!
## Section 5: Odd-`d` Endpoint Borel Kernel (`exists_endpoint_kernel`) with Exact Cancellation
-/

/-- **Odd-`d` Endpoint Kernel Package:** for every ODD `d ≥ 3`, builds the paired endpoint Borel
kernel `e_{d, L}(t) = Y_ep(t)^L Y_ep'(t) + conj(Y_ep(conj t)^L Y_ep'(conj t))`, holomorphic and
polynomially bounded on `ball 0 ρ₀ ∪ openCone α₀`, with EXACT cancellation `O(‖t‖^{d-1})` at `L = 0`
and `O(‖t‖^L)` at `L ≥ 1`, and matching `horizSheet d r` on ALL `r > 0`! -/
theorem exists_endpoint_kernel {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) :
    ∃ (ρ₀ α₀ : ℝ) (e_ker : ℕ → ℂ → ℂ),
      0 < ρ₀ ∧ 0 < α₀ ∧ α₀ ≤ Real.pi / 4 ∧
      (∀ L : ℕ, DifferentiableOn ℂ (e_ker L) (Metric.ball 0 ρ₀ ∪ openCone α₀)) ∧
      (∀ L : ℕ, ∃ M_ep C_ep : ℝ, 0 < M_ep ∧ 0 < C_ep ∧
        (∀ t ∈ Metric.ball (0 : ℂ) ρ₀ ∪ openCone α₀, ‖e_ker L t‖ ≤ M_ep * (1 + ‖t‖) ^ (L + 2)) ∧
        (L = 0 → ∀ t ∈ Metric.ball (0 : ℂ) ρ₀, ‖e_ker 0 t‖ ≤ C_ep * ‖t‖ ^ (d - 1)) ∧
        (1 ≤ L → ∀ t ∈ Metric.ball (0 : ℂ) ρ₀, ‖e_ker L t‖ ≤ C_ep * ‖t‖ ^ L)) ∧
      (∀ (L : ℕ) (r : ℝ), 0 < r →
        e_ker L (r : ℂ) =
          (horizSheet d (r : ℂ)) ^ L * (phasePolyDeriv d (horizSheet d (r : ℂ)))⁻¹ +
          starRingEnd ℂ ((horizSheet d (r : ℂ)) ^ L * (phasePolyDeriv d (horizSheet d (r : ℂ)))⁻¹)) := by
  obtain ⟨α_d, hα_d, hα_d4, _, hodd_avoid⟩ := exists_saddleSepAngle hd
  let α₀ : ℝ := α_d / 2
  have hα₀ : 0 < α₀ := half_pos hα_d
  have hα₀4 : α₀ ≤ Real.pi / 4 := by dsimp [α₀]; linarith
  -- Minimum modulus of all critical values `σ_μ`:
  have hne_fin : (Finset.univ : Finset (Fin (d - 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let r_min : ℝ := (Finset.univ : Finset (Fin (d - 1))).inf' hne_fin (fun μ => ‖saddleValue d 1 μ.val‖)
  have hr_min : 0 < r_min := by
    dsimp [r_min]; rw [Finset.lt_inf'_iff]; intro μ _
    exact norm_pos_iff.mpr (saddleValue_ne_zero d (by omega) 1 (Or.inl rfl) μ.val)
  let ρ₀ : ℝ := r_min / 2
  have hρ₀ : 0 < ρ₀ := half_pos hr_min
  let U : Set ℂ := Metric.ball 0 ρ₀ ∪ openCone α₀
  have hU_open : IsOpen U := Metric.isOpen_ball.union (isOpen_openCone hα₀ (by linarith [Real.pi_pos]))
  have hU_star : ∀ w ∈ U, ∀ r ∈ Icc (0 : ℝ) 1, ∀ μ : Fin (d - 1),
      (0 : ℂ) + (r : ℂ) * (w - 0) ≠ saddleValue d 1 μ.val := fun w hw r hr μ => by
    rw [zero_add, sub_zero]
    by_cases hr0 : r = 0
    · subst hr0; simp [saddleValue_ne_zero d (by omega) 1 (Or.inl rfl) μ.val |>.symm]
    have hr_pos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
    rcases hw with hwb | hwc
    · intro hEq
      have hle : r_min ≤ ‖saddleValue d 1 μ.val‖ := Finset.inf'_le _ (Finset.mem_univ μ)
      have hlt : ‖(r : ℂ) * w‖ < r_min := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1]
        have hw_lt : ‖w‖ < r_min / 2 := by simpa [Metric.mem_ball, dist_zero_right, ρ₀] using hwb
        calc r * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hr.2 (norm_nonneg w)
          _ = ‖w‖ := one_mul _
          _ < r_min / 2 := hw_lt
          _ < r_min := half_lt_self hr_min
      rw [hEq] at hlt; linarith
    · have hmem : (r : ℂ) * w ∈ openCone α₀ := by
        refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne') hwc.1, ?_⟩
        rw [Complex.arg_real_mul w hr_pos]; exact hwc.2
      exact hodd_avoid hodd μ _ hmem.1 (le_of_lt (lt_trans hmem.2 (half_lt_self hα_d)))
  have hP0 : phasePoly d 0 = 0 := by unfold phasePoly; rw [zero_pow (by omega)]; simp
  let Y_ep : ℂ → ℂ := fun t => starLift d 0 0 t
  have hYep_0 : Y_ep 0 = 0 := by
    have h1 := starLift_eq_of_lift hd hP0 (hU_star 0 (Or.inl (Metric.mem_ball_self hρ₀)))
      (β := fun _ => 0) rfl continuousOn_const (fun _ _ => by simp [hP0])
    exact h1
  have hYep_sd : ∀ t ∈ U, HasStrictDerivAt Y_ep (phasePolyDeriv d (Y_ep t))⁻¹ t := fun t ht =>
    starLift_hasStrictDerivAt hd hU_open hP0 hU_star ht
  have hYep_P : ∀ t ∈ U, phasePoly d (Y_ep t) = t := fun t ht => starLift_phasePoly hd hP0 (hU_star t ht)
  -- Closed domain `K_ep := closedBall 0 (ρ₀) ∪ {t | 0 ≤ t.re ∧ |t.im| ≤ t.re * tan α₀}` avoids ALL `σ_μ`!
  let K_ep : Set ℂ := Metric.closedBall 0 ρ₀ ∪ {t : ℂ | 0 ≤ t.re ∧ |t.im| ≤ t.re * Real.tan α₀}
  have hK_ep_cl : IsClosed K_ep :=
    Metric.isClosed_closedBall.union ((isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le (continuous_abs.comp Complex.continuous_im) (Complex.continuous_re.mul continuous_const)))
  have hK_ep_avoid : ∀ μ : Fin (d - 1), saddleValue d 1 μ.val ∉ K_ep := fun μ hmem => by
    rcases hmem with hb | hc
    · have hle : r_min ≤ ‖saddleValue d 1 μ.val‖ := Finset.inf'_le _ (Finset.mem_univ μ)
      have h1 : ‖saddleValue d 1 μ.val‖ ≤ r_min / 2 := by simpa [Metric.mem_closedBall, dist_zero_right, ρ₀] using hb
      linarith
    · have hne : saddleValue d 1 μ.val ≠ 0 := saddleValue_ne_zero d (by omega) 1 (Or.inl rfl) μ.val
      have hre_pos : 0 < (saddleValue d 1 μ.val).re :=
        lt_of_le_of_ne hc.1 (Ne.symm (saddleValue_re_ne_zero d (by omega) 1 (Or.inl rfl) μ.val))
      have habs_lt : |Complex.arg (saddleValue d 1 μ.val)| < Real.pi / 2 :=
        Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos)
      have hcos_pos : 0 < Real.cos |Complex.arg (saddleValue d 1 μ.val)| :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg (Complex.arg (saddleValue d 1 μ.val)), Real.pi_pos], habs_lt⟩
      have htan_le : Real.tan |Complex.arg (saddleValue d 1 μ.val)| ≤ Real.tan α₀ := by
        have him := hc.2
        have hre_eq : (saddleValue d 1 μ.val).re = ‖saddleValue d 1 μ.val‖ * Real.cos (Complex.arg (saddleValue d 1 μ.val)) := by
          rw [Complex.cos_arg hne, mul_div_cancel₀ _ (norm_pos_iff.mpr hne).ne']
        have him_eq : (saddleValue d 1 μ.val).im = ‖saddleValue d 1 μ.val‖ * Real.sin (Complex.arg (saddleValue d 1 μ.val)) := by
          rw [Complex.sin_arg, mul_div_cancel₀ _ (norm_pos_iff.mpr hne).ne']
        rw [him_eq, hre_eq, abs_mul,
          abs_of_nonneg (norm_nonneg _), mul_assoc] at him
        have h1 := le_of_mul_le_mul_left him (norm_pos_iff.mpr hne)
        rw [Real.tan_eq_sin_div_cos, real_sin_abs_of_lt_pi (by linarith [Real.pi_pos]), Real.cos_abs,
          div_le_iff₀ (by rwa [← Real.cos_abs])]
        rwa [mul_comm]
      have harg_le : |Complex.arg (saddleValue d 1 μ.val)| ≤ α₀ := by
        by_contra hgt; push Not at hgt
        have := Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [abs_nonneg (Complex.arg (saddleValue d 1 μ.val)), Real.pi_pos], habs_lt⟩ hgt
        linarith
      exact hodd_avoid hodd μ _ hne (harg_le.trans (half_le_self hα_d.le)) rfl
  obtain ⟨c_ep, hc_ep, hc_ep_bd⟩ := phasePolyDeriv_uniform_lower_of_isClosed hd hK_ep_cl hK_ep_avoid
  have hU_sub_K : U ⊆ K_ep := fun t ht => by
    rcases ht with htb | htc
    · exact Or.inl (Metric.ball_subset_closedBall htb)
    · have h1 := (openCone_iff_re_im hα₀ (by linarith [Real.pi_pos]) t).mp htc
      exact Or.inr ⟨h1.1.le, h1.2.le⟩
  have hU_sym : ∀ t ∈ U, starRingEnd ℂ t ∈ U := fun t ht => by
    rcases ht with htb | htc
    · exact Or.inl (by simpa [Metric.mem_ball, dist_zero_right, Complex.norm_conj] using htb)
    · have h1 := (openCone_iff_re_im hα₀ (by linarith [Real.pi_pos]) t).mp htc
      exact Or.inr ((openCone_iff_re_im hα₀ (by linarith [Real.pi_pos]) (starRingEnd ℂ t)).mpr
        (by simpa [abs_neg] using h1))
  let e_plus : ℕ → ℂ → ℂ := fun L t => (Y_ep t) ^ L * (phasePolyDeriv d (Y_ep t))⁻¹
  let e_ker : ℕ → ℂ → ℂ := fun L t => e_plus L t + conjKernel (e_plus L) t
  -- Bound `‖Y_ep t‖ ≤ c_ep⁻¹ * ‖t‖` on `ball 0 ρ₀` via mean-value theorem!
  have hYep_lin : ∀ t ∈ Metric.ball (0 : ℂ) ρ₀, ‖Y_ep t‖ ≤ c_ep⁻¹ * ‖t‖ := fun t ht => by
    have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Y_ep)
      (f' := fun z => (phasePolyDeriv d (Y_ep z))⁻¹) (s := Metric.ball (0 : ℂ) ρ₀) (C := c_ep⁻¹)
      (fun z hz => (hYep_sd z (Or.inl hz)).hasDerivAt.hasDerivWithinAt)
      (fun z hz => by
        rw [norm_inv]; exact inv_anti₀ hc_ep (hc_ep_bd (Y_ep z) ((hYep_P z (Or.inl hz)).symm ▸ hU_sub_K (Or.inl hz))))
      (convex_ball 0 ρ₀) (Metric.mem_ball_self hρ₀) ht
    simpa [hYep_0] using hlip
  refine ⟨ρ₀, α₀, e_ker, hρ₀, hα₀, hα₀4, ?_, ?_, ?_⟩
  · intro L t ht
    have hdiff_plus : ∀ z ∈ U, DifferentiableAt ℂ (e_plus L) z := fun z hz => by
      have hP'ne : phasePolyDeriv d (Y_ep z) ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le hc_ep (hc_ep_bd (Y_ep z) ((hYep_P z hz).symm ▸ hU_sub_K hz)))
      exact ((hYep_sd z hz).hasDerivAt.differentiableAt.pow L).mul
        (((hasDerivAt_phasePolyDeriv (d := d) (by omega) (Y_ep z)).differentiableAt.comp z
          (hYep_sd z hz).hasDerivAt.differentiableAt).inv hP'ne)
    have hd1 := hdiff_plus t ht
    have hd2 := (hasDerivAt_conjKernel (hdiff_plus (starRingEnd ℂ t) (hU_sym t ht)).hasDerivAt).differentiableAt
    exact (hd1.add hd2).differentiableWithinAt
  · intro L
    let M_ep : ℝ := 2 * (2 : ℝ) ^ L / c_ep + 1
    let C_ep : ℝ := max (2 * (d : ℝ) * (c_ep⁻¹) ^ (d - 1) / c_ep) (2 * (c_ep⁻¹) ^ L / c_ep) + 1
    refine ⟨M_ep, C_ep, by dsimp [M_ep]; positivity, by dsimp [C_ep]; positivity, ?_, ?_, ?_⟩
    · intro t ht
      have hbd1 : ∀ z ∈ U, ‖e_plus L z‖ ≤ (2 : ℝ) ^ L / c_ep * (1 + ‖z‖) ^ L := fun z hz => by
        have hY := phasePoly_root_norm_le_linear hd (hYep_P z hz)
        have hP' := hc_ep_bd (Y_ep z) ((hYep_P z hz).symm ▸ hU_sub_K hz)
        dsimp [e_plus]; rw [norm_mul, norm_pow, norm_inv]
        calc ‖Y_ep z‖ ^ L * ‖phasePolyDeriv d (Y_ep z)‖⁻¹
            ≤ (2 * (1 + ‖z‖)) ^ L * c_ep⁻¹ :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hY L) (inv_anti₀ hc_ep hP')
                (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
          _ = (2 : ℝ) ^ L / c_ep * (1 + ‖z‖) ^ L := by rw [mul_pow, div_eq_mul_inv]; ring
      dsimp [e_ker, conjKernel]
      calc ‖e_plus L t + starRingEnd ℂ (e_plus L (starRingEnd ℂ t))‖
          ≤ ‖e_plus L t‖ + ‖e_plus L (starRingEnd ℂ t)‖ :=
            (norm_add_le (e_plus L t) (starRingEnd ℂ (e_plus L (starRingEnd ℂ t)))).trans_eq (by rw [Complex.norm_conj])
        _ ≤ (2 : ℝ) ^ L / c_ep * (1 + ‖t‖) ^ L + (2 : ℝ) ^ L / c_ep * (1 + ‖t‖) ^ L := by
            have h2 := hbd1 (starRingEnd ℂ t) (hU_sym t ht); rw [Complex.norm_conj] at h2
            exact add_le_add (hbd1 t ht) h2
        _ = (2 * (2 : ℝ) ^ L / c_ep) * (1 + ‖t‖) ^ L := by ring
        _ ≤ M_ep * (1 + ‖t‖) ^ (L + 2) := by
            refine mul_le_mul (by dsimp [M_ep]; linarith)
              (pow_le_pow_right₀ (by linarith [norm_nonneg t]) (by omega)) (by positivity) (by dsimp [M_ep]; positivity)
    · -- Exact `L = 0` cancellation: `e_+(t) - i = -i d Y_ep(t)^{d-1} / (d Y_ep(t)^{d-1} - i)` -> `‖e_+(t) + e_-(t)‖ ≤ C_ep ‖t‖^{d-1}`!
      intro _ t ht
      have hsub_id : ∀ z ∈ Metric.ball (0 : ℂ) ρ₀,
          ‖e_plus 0 z - Complex.I‖ ≤ (d : ℝ) * (c_ep⁻¹) ^ (d - 1) / c_ep * ‖z‖ ^ (d - 1) := fun z hz => by
        dsimp [e_plus]; rw [pow_zero, one_mul]
        have hP'ge := hc_ep_bd (Y_ep z) ((hYep_P z (Or.inl hz)).symm ▸ hU_sub_K (Or.inl hz))
        have hP'ne : phasePolyDeriv d (Y_ep z) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hc_ep hP'ge)
        have halg : (phasePolyDeriv d (Y_ep z))⁻¹ - Complex.I =
            -(Complex.I * (d : ℂ) * (Y_ep z) ^ (d - 1)) / phasePolyDeriv d (Y_ep z) := by
          unfold phasePolyDeriv at hP'ne ⊢
          field_simp [hP'ne]; linear_combination Complex.I_sq
        rw [halg, norm_div, norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast, norm_pow]
        have hY := hYep_lin z hz
        calc (d : ℝ) * ‖Y_ep z‖ ^ (d - 1) / ‖phasePolyDeriv d (Y_ep z)‖
            ≤ (d : ℝ) * (c_ep⁻¹ * ‖z‖) ^ (d - 1) / c_ep := by gcongr
          _ = (d : ℝ) * (c_ep⁻¹) ^ (d - 1) / c_ep * ‖z‖ ^ (d - 1) := by rw [mul_pow]; ring
      have hrew : e_ker 0 t = (e_plus 0 t - Complex.I) + starRingEnd ℂ (e_plus 0 (starRingEnd ℂ t) - Complex.I) := by
        dsimp [e_ker, conjKernel]; simp only [map_sub, Complex.conj_I]; ring
      rw [hrew]
      have ht_c : starRingEnd ℂ t ∈ Metric.ball (0 : ℂ) ρ₀ := by
        simpa [Metric.mem_ball, dist_zero_right, Complex.norm_conj] using ht
      have h1 := hsub_id t ht
      have h2 := hsub_id (starRingEnd ℂ t) ht_c; rw [Complex.norm_conj] at h2
      calc ‖(e_plus 0 t - Complex.I) + starRingEnd ℂ (e_plus 0 (starRingEnd ℂ t) - Complex.I)‖
          ≤ ‖e_plus 0 t - Complex.I‖ + ‖e_plus 0 (starRingEnd ℂ t) - Complex.I‖ :=
            (norm_add_le (e_plus 0 t - Complex.I) (starRingEnd ℂ (e_plus 0 (starRingEnd ℂ t) - Complex.I))).trans_eq
              (by rw [Complex.norm_conj])
        _ ≤ (d : ℝ) * (c_ep⁻¹) ^ (d - 1) / c_ep * ‖t‖ ^ (d - 1) +
            (d : ℝ) * (c_ep⁻¹) ^ (d - 1) / c_ep * ‖t‖ ^ (d - 1) := add_le_add h1 h2
        _ = (2 * (d : ℝ) * (c_ep⁻¹) ^ (d - 1) / c_ep) * ‖t‖ ^ (d - 1) := by ring
        _ ≤ C_ep * ‖t‖ ^ (d - 1) := by
            gcongr; exact le_trans (le_max_left _ _) (by dsimp [C_ep]; linarith)
    · -- Exact `L ≥ 1` vanishing `O(‖t‖^L)`!
      intro _ t ht
      have hbd_loc : ∀ z ∈ Metric.ball (0 : ℂ) ρ₀, ‖e_plus L z‖ ≤ (c_ep⁻¹) ^ L / c_ep * ‖z‖ ^ L := fun z hz => by
        have hY := hYep_lin z hz
        have hP' := hc_ep_bd (Y_ep z) ((hYep_P z (Or.inl hz)).symm ▸ hU_sub_K (Or.inl hz))
        dsimp [e_plus]; rw [norm_mul, norm_pow, norm_inv]
        calc ‖Y_ep z‖ ^ L * ‖phasePolyDeriv d (Y_ep z)‖⁻¹
            ≤ (c_ep⁻¹ * ‖z‖) ^ L * c_ep⁻¹ :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hY L) (inv_anti₀ hc_ep hP')
                (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
          _ = (c_ep⁻¹) ^ L / c_ep * ‖z‖ ^ L := by rw [mul_pow, div_eq_mul_inv]; ring
      have ht_c : starRingEnd ℂ t ∈ Metric.ball (0 : ℂ) ρ₀ := by
        simpa [Metric.mem_ball, dist_zero_right, Complex.norm_conj] using ht
      have h1 := hbd_loc t ht
      have h2 := hbd_loc (starRingEnd ℂ t) ht_c; rw [Complex.norm_conj] at h2
      dsimp [e_ker, conjKernel]
      calc ‖e_plus L t + starRingEnd ℂ (e_plus L (starRingEnd ℂ t))‖
          ≤ ‖e_plus L t‖ + ‖e_plus L (starRingEnd ℂ t)‖ :=
            (norm_add_le (e_plus L t) (starRingEnd ℂ (e_plus L (starRingEnd ℂ t)))).trans_eq (by rw [Complex.norm_conj])
        _ ≤ (c_ep⁻¹) ^ L / c_ep * ‖t‖ ^ L + (c_ep⁻¹) ^ L / c_ep * ‖t‖ ^ L := add_le_add h1 h2
        _ = (2 * (c_ep⁻¹) ^ L / c_ep) * ‖t‖ ^ L := by ring
        _ ≤ C_ep * ‖t‖ ^ L := by
            gcongr; exact le_trans (le_max_right _ _) (by dsimp [C_ep]; linarith)
  · -- Match `Y_ep (r : ℂ) = horizSheet d (r : ℂ)` for ALL `r > 0`!
    intro L r hr
    have hYep_eq_hs : Y_ep (r : ℂ) = horizSheet d (r : ℂ) := by
      have hnc0 : IsNonCritHeight d 0 := fun μ _ him => saddleValue_im_ne_zero_of_odd hd hodd μ.val him.symm
      obtain ⟨α, hα0, hαP, hαd⟩ := rayLift_exists hd 0 1 0 hr.le hP0
        (by
          have h := horizRay_avoids_saddles hd (y := 0) (R := r) (fun μ hre_μ him_μ => (hnc0 μ hre_μ him_μ).elim)
          simpa [zero_pow (by omega : d ≠ 0)] using h)
      have hαc : ContinuousOn α (Icc 0 r) := fun s hs => (hαd s hs).continuousWithinAt
      have hhs_eq : horizSheet d (r : ℂ) = α r := by
        have h0pow : |(0 : ℝ)| ^ d = 0 := by rw [abs_zero, zero_pow (by omega : d ≠ 0)]
        have h := horizSheet_eq_of_lift hd (y := (0 : ℝ)) (R := r) (x := r) (Or.inr le_rfl)
          (by rw [h0pow]; exact hr.le)
          (fun μ hre_μ him_μ => (hnc0 μ hre_μ him_μ).elim) (by simpa using hα0)
          (fun s hs => by rw [h0pow, sub_zero] at hs; rw [h0pow]; simpa using hαP s hs)
          (by rw [h0pow, sub_zero]; exact hαc)
          ⟨by rw [h0pow]; exact hr.le, le_rfl⟩
        rw [h0pow, sub_zero] at h
        simpa using h
      have hrc : (r : ℂ) ∈ U := Or.inr ⟨Complex.ofReal_ne_zero.mpr hr.ne',
        by rw [Complex.arg_ofReal_of_nonneg hr.le, abs_zero]; exact hα₀⟩
      have hstar_eq := starLift_eq_of_lift hd hP0 (hU_star (r : ℂ) hrc) (β := fun s => α (s * r))
        (by simpa using hα0)
        (hαc.comp (continuous_id.mul continuous_const).continuousOn fun s hs => ⟨mul_nonneg hs.1 hr.le, by nlinarith [hs.2]⟩)
        (fun s hs => by
          have h1 := hαP (s * r) ⟨mul_nonneg hs.1 hr.le, by nlinarith [hs.2]⟩
          simpa using h1)
      rw [hhs_eq]; simpa [Y_ep] using hstar_eq
    dsimp [e_ker, conjKernel, e_plus]
    rw [Complex.conj_ofReal, hYep_eq_hs]

end ChowlaChowla

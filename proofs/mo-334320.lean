import OMAStatements.S_mo_334320

namespace OMA.S_mo_334320.Sol

open scoped Topology

private lemma part1 :
    ∀ (E2 E4 E6 y y' : ℝ → ℝ) (t : ℝ),
      (∀ τ, HasDerivAt E2 ((E2 τ ^ 2 - E4 τ) / 12) τ) →
      (∀ τ, HasDerivAt E4 ((E2 τ * E4 τ - E6 τ) / 3) τ) →
      (∀ τ, HasDerivAt E6 ((E2 τ * E6 τ - E4 τ ^ 2) / 2) τ) →
      (∀ τ, HasDerivAt y (y' τ) τ) →
      (∀ τ, y τ ^ 4 = E4 τ) →
      E4 t ≠ 0 → E6 t ≠ 0 → E4 t ^ 3 - E6 t ^ 2 ≠ 0 →
      let x : ℝ → ℝ := fun τ => 1 - E6 τ ^ 2 / E4 τ ^ 3
      let y1 : ℝ → ℝ := fun τ => y' τ / ((E6 τ / E4 τ) * x τ)
      HasDerivAt x ((E6 t / E4 t) * x t) t ∧
      ∃ y1' : ℝ, HasDerivAt y1 y1' t ∧
        hypODE (1 / 12) (5 / 12) 1 (x t) (y t) (y1 t) (y1' / ((E6 t / E4 t) * x t)) = 0 := by
  intro E2 E4 E6 y y' t hE2 hE4 hE6 hy hy4 h4 h6 hΔ x y1
  have hyt : y t ≠ 0 := by
    intro h
    apply h4
    rw [← hy4 t, h]
    norm_num
  have h_pow_eq : ∀ τ, 4 * y τ ^ 3 * y' τ = (E2 τ * E4 τ - E6 τ) / 3 := by
    intro τ
    have h1 : HasDerivAt (fun s => y s ^ 4) (4 * y τ ^ 3 * y' τ) τ := by
      have h0 := (hy τ).fun_pow 4
      exact h0.congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun s => y s ^ 4) ((E2 τ * E4 τ - E6 τ) / 3) τ := by
      simpa only [hy4] using hE4 τ
    exact h1.unique h2
  have hx_deriv : HasDerivAt x ((E6 t / E4 t) * x t) t := by
    have hdiv := (((hE6 t).fun_pow 2).fun_div ((hE4 t).fun_pow 3) (pow_ne_zero 3 h4)).const_sub 1
    refine hdiv.congr_deriv ?_
    dsimp only [x]
    field_simp
    ring
  refine ⟨hx_deriv, ?_⟩
  have h_y_ev : ∀ᶠ τ in 𝓝 t, y τ ≠ 0 := (hy t).continuousAt.eventually_ne hyt
  have h_4_ev : ∀ᶠ τ in 𝓝 t, E4 τ ≠ 0 := (hE4 t).continuousAt.eventually_ne h4
  have h_6_ev : ∀ᶠ τ in 𝓝 t, E6 τ ≠ 0 := (hE6 t).continuousAt.eventually_ne h6
  have h_Δ_ev : ∀ᶠ τ in 𝓝 t, E4 τ ^ 3 - E6 τ ^ 2 ≠ 0 :=
    (((hE4 t).continuousAt.pow 3).sub ((hE6 t).continuousAt.pow 2)).eventually_ne hΔ
  have h_y1_ev : y1 =ᶠ[𝓝 t] fun τ =>
      y τ * (E2 τ * E4 τ - E6 τ) * E4 τ ^ 3 / (12 * E6 τ * (E4 τ ^ 3 - E6 τ ^ 2)) := by
    filter_upwards [h_y_ev, h_4_ev, h_6_ev, h_Δ_ev] with τ hyτ h4τ h6τ hΔτ
    have hy'τ : y' τ = (E2 τ * E4 τ - E6 τ) / (12 * y τ ^ 3) := by
      have := h_pow_eq τ
      field_simp
      linarith
    dsimp only [y1, x]
    rw [hy'τ]
    have hy4τ := hy4 τ
    field_simp
    rw [← hy4τ]
    ring
  have h_num1 : HasDerivAt (fun τ => E2 τ * E4 τ - E6 τ) _ t :=
    ((hE2 t).fun_mul (hE4 t)).fun_sub (hE6 t)
  have h_num : HasDerivAt (fun τ => y τ * (E2 τ * E4 τ - E6 τ) * E4 τ ^ 3) _ t :=
    (((hy t).fun_mul h_num1).fun_mul ((hE4 t).fun_pow 3))
  have h_den1 : HasDerivAt (fun τ => E4 τ ^ 3 - E6 τ ^ 2) _ t :=
    ((hE4 t).fun_pow 3).fun_sub ((hE6 t).fun_pow 2)
  have h_den : HasDerivAt (fun τ => 12 * E6 τ * (E4 τ ^ 3 - E6 τ ^ 2)) _ t :=
    (((hE6 t).const_mul 12).fun_mul h_den1)
  refine ⟨_, (h_num.fun_div h_den (mul_ne_zero (mul_ne_zero (by norm_num) h6) hΔ)).congr_of_eventuallyEq h_y1_ev, ?_⟩
  have hy1t : y1 t = y t * (E2 t * E4 t - E6 t) * E4 t ^ 3 / (12 * E6 t * (E4 t ^ 3 - E6 t ^ 2)) :=
    h_y1_ev.eq_of_nhds
  have hy't : y' t = (E2 t * E4 t - E6 t) / (12 * y t ^ 3) := by
    have := h_pow_eq t
    field_simp
    linarith
  dsimp only [hypODE, x]
  rw [hy1t, hy't]
  have h_e4_y : E4 t = y t ^ 4 := (hy4 t).symm
  have hxt_ne : 1 - E6 t ^ 2 / E4 t ^ 3 ≠ 0 := by
    rw [one_sub_div (pow_ne_zero 3 h4)]
    exact div_ne_zero hΔ (pow_ne_zero 3 h4)
  field_simp
  rw [h_e4_y]
  ring

private lemma part2 :
    ∀ (E2 E4 E6 w w' : ℝ → ℝ) (t : ℝ),
      (∀ τ, HasDerivAt E2 ((E2 τ ^ 2 - E4 τ) / 12) τ) →
      (∀ τ, HasDerivAt E4 ((E2 τ * E4 τ - E6 τ) / 3) τ) →
      (∀ τ, HasDerivAt E6 ((E2 τ * E6 τ - E4 τ ^ 2) / 2) τ) →
      (∀ τ, HasDerivAt w (w' τ) τ) →
      (∀ τ, w τ ^ 6 = E6 τ) →
      E4 t ≠ 0 → E6 t ≠ 0 → E4 t ^ 3 - E6 t ^ 2 ≠ 0 →
      let x : ℝ → ℝ := fun τ => 1 - E6 τ ^ 2 / E4 τ ^ 3
      let z : ℝ → ℝ := fun τ => 1 - E4 τ ^ 3 / E6 τ ^ 2
      let w1 : ℝ → ℝ := fun τ => w' τ / ((E4 τ ^ 2 / E6 τ) * z τ)
      z t = x t / (x t - 1) ∧
      HasDerivAt z ((E4 t ^ 2 / E6 t) * z t) t ∧
      ∃ w1' : ℝ, HasDerivAt w1 w1' t ∧
        hypODE (1 / 12) (7 / 12) 1 (z t) (w t) (w1 t) (w1' / ((E4 t ^ 2 / E6 t) * z t)) = 0 := by
  intro E2 E4 E6 w w' t hE2 hE4 hE6 hw hw6 h4 h6 hΔ x z w1
  have hwt : w t ≠ 0 := by
    intro h
    apply h6
    rw [← hw6 t, h]
    norm_num
  have h_pow_eq : ∀ τ, 6 * w τ ^ 5 * w' τ = (E2 τ * E6 τ - E4 τ ^ 2) / 2 := by
    intro τ
    have h1 : HasDerivAt (fun s => w s ^ 6) (6 * w τ ^ 5 * w' τ) τ := by
      have h0 := (hw τ).fun_pow 6
      exact h0.congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun s => w s ^ 6) ((E2 τ * E6 τ - E4 τ ^ 2) / 2) τ := by
      simpa only [hw6] using hE6 τ
    exact h1.unique h2
  have hz_eq : z t = x t / (x t - 1) := by
    dsimp only [x, z]
    field_simp
    ring
  have hz_deriv : HasDerivAt z ((E4 t ^ 2 / E6 t) * z t) t := by
    have hdiv := (((hE4 t).fun_pow 3).fun_div ((hE6 t).fun_pow 2) (pow_ne_zero 2 h6)).const_sub 1
    refine hdiv.congr_deriv ?_
    dsimp only [z]
    field_simp
    ring
  refine ⟨hz_eq, hz_deriv, ?_⟩
  have h_w_ev : ∀ᶠ τ in 𝓝 t, w τ ≠ 0 := (hw t).continuousAt.eventually_ne hwt
  have h_4_ev : ∀ᶠ τ in 𝓝 t, E4 τ ≠ 0 := (hE4 t).continuousAt.eventually_ne h4
  have h_6_ev : ∀ᶠ τ in 𝓝 t, E6 τ ≠ 0 := (hE6 t).continuousAt.eventually_ne h6
  have h_Δ_ev : ∀ᶠ τ in 𝓝 t, E4 τ ^ 3 - E6 τ ^ 2 ≠ 0 :=
    (((hE4 t).continuousAt.pow 3).sub ((hE6 t).continuousAt.pow 2)).eventually_ne hΔ
  have h_w1_ev : w1 =ᶠ[𝓝 t] fun τ =>
      w τ * (E2 τ * E6 τ - E4 τ ^ 2) * E6 τ ^ 2 / (12 * E4 τ ^ 2 * (E6 τ ^ 2 - E4 τ ^ 3)) := by
    filter_upwards [h_w_ev, h_4_ev, h_6_ev, h_Δ_ev] with τ hwτ h4τ h6τ hΔτ
    have hw'τ : w' τ = (E2 τ * E6 τ - E4 τ ^ 2) / (12 * w τ ^ 5) := by
      have := h_pow_eq τ
      field_simp
      linarith
    dsimp only [w1, z]
    rw [hw'τ]
    have hw6τ := hw6 τ
    have hΔ'τ : E6 τ ^ 2 - E4 τ ^ 3 ≠ 0 := by
      intro h
      apply hΔτ
      linarith
    field_simp
    rw [← hw6τ]
    ring
  have h_num1 : HasDerivAt (fun τ => E2 τ * E6 τ - E4 τ ^ 2) _ t :=
    ((hE2 t).fun_mul (hE6 t)).fun_sub ((hE4 t).fun_pow 2)
  have h_num : HasDerivAt (fun τ => w τ * (E2 τ * E6 τ - E4 τ ^ 2) * E6 τ ^ 2) _ t :=
    (((hw t).fun_mul h_num1).fun_mul ((hE6 t).fun_pow 2))
  have h_den1 : HasDerivAt (fun τ => E6 τ ^ 2 - E4 τ ^ 3) _ t :=
    ((hE6 t).fun_pow 2).fun_sub ((hE4 t).fun_pow 3)
  have h_den : HasDerivAt (fun τ => 12 * E4 τ ^ 2 * (E6 τ ^ 2 - E4 τ ^ 3)) _ t :=
    ((((hE4 t).fun_pow 2).const_mul 12).fun_mul h_den1)
  have hΔ' : E6 t ^ 2 - E4 t ^ 3 ≠ 0 := by
    intro h
    apply hΔ
    linarith
  refine ⟨_, (h_num.fun_div h_den (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 h4)) hΔ')).congr_of_eventuallyEq h_w1_ev, ?_⟩
  have hw1t : w1 t = w t * (E2 t * E6 t - E4 t ^ 2) * E6 t ^ 2 / (12 * E4 t ^ 2 * (E6 t ^ 2 - E4 t ^ 3)) :=
    h_w1_ev.eq_of_nhds
  have hw't : w' t = (E2 t * E6 t - E4 t ^ 2) / (12 * w t ^ 5) := by
    have := h_pow_eq t
    field_simp
    linarith
  dsimp only [hypODE, z]
  rw [hw1t, hw't]
  have h_e6_w : E6 t = w t ^ 6 := (hw6 t).symm
  have hzt_ne : 1 - E4 t ^ 3 / E6 t ^ 2 ≠ 0 := by
    rw [one_sub_div (pow_ne_zero 2 h6)]
    exact div_ne_zero hΔ' (pow_ne_zero 2 h6)
  field_simp
  rw [h_e6_w]
  ring

private lemma hasDerivAt_pfaffTransform (a : ℝ) {F F' : ℝ → ℝ}
    (hF : ∀ x, HasDerivAt F (F' x) x) {ζ : ℝ} (hζ : ζ < 1) :
    HasDerivAt (pfaffTransform a F)
      (Real.exp (-a * Real.log (1 - ζ)) *
        ((a / (1 - ζ)) * F (ζ / (ζ - 1)) - F' (ζ / (ζ - 1)) / (1 - ζ) ^ 2)) ζ := by
  have h1ζ : 1 - ζ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hζ)
  have hζ1 : ζ - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hζ)
  have hsub : HasDerivAt (fun ξ : ℝ => 1 - ξ) (-1) ζ := (hasDerivAt_id' ζ).const_sub 1
  have hexp : HasDerivAt (fun ξ => Real.exp (-a * Real.log (1 - ξ))) _ ζ :=
    (((hsub.log h1ζ).const_mul (-a)).exp)
  have hw : HasDerivAt (fun ξ : ℝ => ξ / (ξ - 1)) _ ζ :=
    (hasDerivAt_id' ζ).fun_div ((hasDerivAt_id' ζ).sub_const 1) hζ1
  have hFw : HasDerivAt (fun ξ => F (ξ / (ξ - 1))) _ ζ :=
    (hF (ζ / (ζ - 1))).comp ζ hw
  have hprod := hexp.fun_mul hFw
  refine hprod.congr_deriv ?_
  field_simp
  ring

private lemma part3 :
    ∀ (a b c : ℝ) (F F' F'' : ℝ → ℝ) (z : ℝ),
      (∀ x, HasDerivAt F (F' x) x) →
      (∀ x, HasDerivAt F' (F'' x) x) →
      z < 1 →
      hypODE a b c (z / (z - 1)) (F (z / (z - 1))) (F' (z / (z - 1))) (F'' (z / (z - 1))) = 0 →
      hypODE a (c - b) c z (pfaffTransform a F z)
        (deriv (pfaffTransform a F) z) (deriv (deriv (pfaffTransform a F)) z) = 0 := by
  intro a b c F F' F'' z hF hF' hz hODE
  let G' : ℝ → ℝ := fun ζ =>
    Real.exp (-a * Real.log (1 - ζ)) *
      ((a / (1 - ζ)) * F (ζ / (ζ - 1)) - F' (ζ / (ζ - 1)) / (1 - ζ) ^ 2)
  have hG'_ev : deriv (pfaffTransform a F) =ᶠ[𝓝 z] G' := by
    filter_upwards [Iio_mem_nhds hz] with ζ hζ
    exact (hasDerivAt_pfaffTransform a hF hζ).deriv
  have h_deriv1 : deriv (pfaffTransform a F) z = G' z := (hasDerivAt_pfaffTransform a hF hz).deriv
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr (ne_of_gt hz)
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hz)
  have hsub : HasDerivAt (fun ξ : ℝ => 1 - ξ) (-1) z := (hasDerivAt_id' z).const_sub 1
  have hexp : HasDerivAt (fun ξ => Real.exp (-a * Real.log (1 - ξ))) _ z :=
    ((hsub.log h1z).const_mul (-a)).exp
  have ha_div : HasDerivAt (fun ξ => a / (1 - ξ)) _ z :=
    (hasDerivAt_const z a).fun_div hsub h1z
  have hw : HasDerivAt (fun ξ : ℝ => ξ / (ξ - 1)) _ z :=
    (hasDerivAt_id' z).fun_div ((hasDerivAt_id' z).sub_const 1) hz1
  have hFw : HasDerivAt (fun ξ => F (ξ / (ξ - 1))) _ z :=
    (hF (z / (z - 1))).comp z hw
  have hF'w : HasDerivAt (fun ξ => F' (ξ / (ξ - 1))) _ z :=
    (hF' (z / (z - 1))).comp z hw
  have hsq : HasDerivAt (fun ξ => (1 - ξ) ^ 2) _ z := hsub.fun_pow 2
  have hG' : HasDerivAt G' _ z :=
    hexp.fun_mul ((ha_div.fun_mul hFw).fun_sub (hF'w.fun_div hsq (pow_ne_zero 2 h1z)))
  have h_deriv2 : deriv (deriv (pfaffTransform a F)) z = _ :=
    (hG'.congr_of_eventuallyEq hG'_ev).deriv
  rw [h_deriv1, h_deriv2]
  dsimp only [hypODE, pfaffTransform, G'] at hODE ⊢
  calc _ = Real.exp (-a * Real.log (1 - z)) / (z - 1) *
        (z / (z - 1) * (1 - z / (z - 1)) * F'' (z / (z - 1)) +
          (c - (a + b + 1) * (z / (z - 1))) * F' (z / (z - 1)) -
          a * b * F (z / (z - 1))) := by
        simp only [Nat.cast_ofNat]
        field_simp
        ring
    _ = 0 := by rw [hODE, mul_zero]

private lemma poch_zero (a : ℝ) : poch a 0 = 1 := by
  simp [poch]

private lemma poch_succ (a : ℝ) (n : Nat) : poch a (n + 1) = poch a n * (a + (n : ℝ)) := by
  simp [poch, Finset.prod_range_succ]

private lemma poch_ne_zero {c : ℝ} (hc : ∀ n : Nat, c + (n : ℝ) ≠ 0) (n : Nat) : poch c n ≠ 0 := by
  induction n with
  | zero => simp [poch]
  | succ n ih =>
    rw [poch_succ]
    exact mul_ne_zero ih (hc n)

private lemma hypCoeff_zero (a b c : ℝ) : hypCoeff a b c 0 = 1 := by
  simp [hypCoeff, poch_zero]

private lemma hypCoeff_succ {a b c : ℝ} (hc : ∀ n : Nat, c + (n : ℝ) ≠ 0) (n : Nat) :
    ((n : ℝ) + 1) * (c + (n : ℝ)) * hypCoeff a b c (n + 1) =
      (a + (n : ℝ)) * (b + (n : ℝ)) * hypCoeff a b c n := by
  have hpc : poch c n ≠ 0 := poch_ne_zero hc n
  have hcn : c + (n : ℝ) ≠ 0 := hc n
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hfac : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  simp only [hypCoeff, poch_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

private lemma part4 :
    ((∀ (a b c : ℝ) (u : Nat → ℝ),
      (∀ n : Nat, c + (n : ℝ) ≠ 0) →
      ((u 0 = 1 ∧
        ∀ n : Nat, ((n : ℝ) + 1) * (c + (n : ℝ)) * u (n + 1) =
          (a + (n : ℝ)) * (b + (n : ℝ)) * u n) ↔
        ∀ n : Nat, u n = hypCoeff a b c n)) ∧
     hypCoeff (1 / 12) (5 / 12) 1 0 = 1 ∧
     hypCoeff (1 / 12) (5 / 12) 1 1 = 5 / 144 ∧
     hypCoeff (1 / 12) (7 / 12) 1 0 = 1 ∧
     hypCoeff (1 / 12) (7 / 12) 1 1 = 7 / 144) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b c u hc
    constructor
    · rintro ⟨hu0, hrec⟩ n
      induction n with
      | zero => rw [hu0, hypCoeff_zero]
      | succ n ih =>
        have h1 : ((n : ℝ) + 1) * (c + (n : ℝ)) ≠ 0 := mul_ne_zero (by positivity) (hc n)
        apply mul_left_cancel₀ h1
        rw [hrec n, ih, hypCoeff_succ hc n]
    · intro hu
      refine ⟨?_, ?_⟩
      · rw [hu 0, hypCoeff_zero]
      · intro n
        rw [hu (n + 1), hu n, hypCoeff_succ hc n]
  · simp [hypCoeff, poch]
  · simp [hypCoeff, poch, Nat.factorial]; norm_num
  · simp [hypCoeff, poch]
  · simp [hypCoeff, poch, Nat.factorial]; norm_num

end OMA.S_mo_334320.Sol

theorem OMA.solution : type_of% @OMA.S_mo_334320.main :=
  ⟨OMA.S_mo_334320.Sol.part1,
   OMA.S_mo_334320.Sol.part2,
   OMA.S_mo_334320.Sol.part3,
   OMA.S_mo_334320.Sol.part4⟩

import OMAReductions.R_oeis_a047802_R1_H2_R1

/-! Derive the square-cutoff bounds from the two explicit Mertens product estimates in
P. Dusart, *Estimates of some functions over primes without R.H.* (arXiv:1002.0442),
Theorem 6.12, using its estimates for the product of `1 - 1/p`. -/

namespace OMA.R_oeis_a047802_R1_H2_R1_H2_R1

open Finset

private theorem prime_cast_ge_two {p : ℕ} (hp : p.Prime) : (2 : ℝ) ≤ p := by
  exact_mod_cast hp.two_le

private theorem prefix_mul_window {y x : ℕ} (hy : 1 ≤ y) (hxy : y ≤ x) :
    let M := fun n : ℕ => ∏ p ∈ (Icc 1 n).filter Nat.Prime, (1 - (p : ℝ)⁻¹)
    M x * (∏ p ∈ (Icc y x).filter Nat.Prime, (p : ℝ) / ((p : ℝ) - 1)) = M (y - 1) := by
  have hunion : (Icc 1 x).filter Nat.Prime =
      (Icc 1 (y - 1)).filter Nat.Prime ∪ (Icc y x).filter Nat.Prime := by
    ext p
    simp only [mem_union, mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨hp₁, hpx⟩, hp⟩
      by_cases hpy : p < y
      · exact Or.inl ⟨⟨hp₁, by omega⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, hpx⟩, hp⟩
    · rintro (⟨⟨hp₁, hpy⟩, hp⟩ | ⟨⟨hpy, hpx⟩, hp⟩)
      · exact ⟨⟨hp₁, by omega⟩, hp⟩
      · exact ⟨⟨by omega, hpx⟩, hp⟩
  have hdisjoint : Disjoint ((Icc 1 (y - 1)).filter Nat.Prime)
      ((Icc y x).filter Nat.Prime) := by
    apply disjoint_left.mpr
    intro p hp hq
    simp only [mem_filter, mem_Icc] at hp hq
    omega
  dsimp only
  rw [hunion, prod_union hdisjoint, mul_assoc, ← prod_mul_distrib]
  have hone : (∏ p ∈ (Icc y x).filter Nat.Prime,
      (1 - (p : ℝ)⁻¹) * ((p : ℝ) / ((p : ℝ) - 1))) = 1 := by
    apply prod_eq_one
    intro p hp
    have hp₂ := prime_cast_ge_two (mem_filter.mp hp).2
    have hp₀ : (p : ℝ) ≠ 0 := by linarith
    have hp₁ : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp <;> ring
  rw [hone, mul_one]

private theorem integer_telescope {y x : ℕ} (hy : 2 ≤ y) (hxy : y ≤ x) :
    (∏ k ∈ Icc y x, (1 - (k : ℝ)⁻¹ ^ 2)) =
      ((y : ℝ) - 1) / y * (((x : ℝ) + 1) / x) := by
  have hy' : (2 : ℝ) ≤ y := by exact_mod_cast hy
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hxy
  clear hxy
  induction a with
  | zero =>
      rw [Nat.add_zero, Icc_self, prod_singleton]
      have hy₀ : (y : ℝ) ≠ 0 := by linarith
      field_simp
      ring
  | succ a ih =>
      rw [Nat.add_succ, prod_Icc_succ_top (by omega), ih, Nat.cast_add_one]
      have hz : (y : ℝ) ≤ ((y + a : ℕ) : ℝ) := by exact_mod_cast (show y ≤ y + a by omega)
      have hy₀ : (y : ℝ) ≠ 0 := by linarith
      have hz₀ : ((y + a : ℕ) : ℝ) ≠ 0 := by linarith
      have hz₁ : ((y + a : ℕ) : ℝ) + 1 ≠ 0 := by linarith
      field_simp
      ring

private theorem square_correction {y x : ℕ} (hy : 2 ≤ y) (hxy : y ≤ x) :
    1 - (y : ℝ)⁻¹ ≤ ∏ p ∈ (Icc y x).filter Nat.Prime, (1 - (p : ℝ)⁻¹ ^ 2) := by
  have hy' : (2 : ℝ) ≤ y := by exact_mod_cast hy
  have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hy.trans hxy
  have hy₀ : (0 : ℝ) < y := by linarith
  have hx₀ : (0 : ℝ) < x := by linarith
  have hfactor : 1 - (y : ℝ)⁻¹ = ((y : ℝ) - 1) / y := by field_simp
  calc
    1 - (y : ℝ)⁻¹ ≤ ∏ k ∈ Icc y x, (1 - (k : ℝ)⁻¹ ^ 2) := by
      rw [hfactor, integer_telescope hy hxy]
      exact le_mul_of_one_le_right (div_nonneg (by linarith) hy₀.le)
        ((le_div_iff₀ hx₀).mpr (by linarith))
    _ ≤ _ := by
      apply prod_le_prod_of_subset_of_le_one (filter_subset _ _)
      · intro k hk
        have hk₂ : (2 : ℝ) ≤ k := by exact_mod_cast hy.trans (mem_Icc.mp hk).1
        have hk₀ : (0 : ℝ) < k := by linarith
        have hi : (k : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ hk₀).mpr (by linarith)
        nlinarith only [mul_self_le_mul_self (inv_nonneg.mpr hk₀.le) hi]
      · intro k _ _
        nlinarith only [sq_nonneg ((k : ℝ)⁻¹)]

private theorem plus_window {y x : ℕ} (hy : 1 ≤ y) (hxy : y ≤ x) :
    let M := fun n : ℕ => ∏ p ∈ (Icc 1 n).filter Nat.Prime, (1 - (p : ℝ)⁻¹)
    M x * (∏ p ∈ (Icc y x).filter Nat.Prime, (1 + (p : ℝ)⁻¹)) =
      M (y - 1) * (∏ p ∈ (Icc y x).filter Nat.Prime, (1 - (p : ℝ)⁻¹ ^ 2)) := by
  have hprefix := prefix_mul_window hy hxy
  dsimp only at hprefix ⊢
  rw [← hprefix, mul_assoc, ← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro p hp
  have hp₂ := prime_cast_ge_two (mem_filter.mp hp).2
  have hp₀ : (p : ℝ) ≠ 0 := by linarith
  have hp₁ : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

private theorem prefix_pos (n : ℕ) :
    0 < ∏ p ∈ (Icc 1 n).filter Nat.Prime, (1 - (p : ℝ)⁻¹) := by
  apply prod_pos
  intro p hp
  have hp₂ := prime_cast_ge_two (mem_filter.mp hp).2
  have hp₀ : (0 : ℝ) < p := by linarith
  exact sub_pos.mpr ((inv_lt_one₀ hp₀).mpr (by linarith))

private theorem log_base_bounds {y : ℕ} (hy : 3000 ≤ y) :
    (7 : ℝ) ≤ Real.log ((y - 1 : ℕ) : ℝ) ∧
      Real.log ((y - 1 : ℕ) : ℝ) ≤ (y : ℝ) / 250 := by
  let t : ℝ := ((y - 1 : ℕ) : ℝ)
  have ht : (2999 : ℝ) ≤ t := by
    dsimp only [t]
    exact_mod_cast (show 2999 ≤ y - 1 by omega)
  have ht₀ : 0 < t := by linarith
  have hty : t ≤ (y : ℝ) := by
    dsimp only [t]
    exact_mod_cast Nat.sub_le y 1
  have hy' : (3000 : ℝ) ≤ y := by exact_mod_cast hy
  constructor
  · rw [← Real.exp_le_exp, Real.exp_log ht₀]
    have he : Real.exp 7 = (Real.exp 1)^7 := by norm_num
    rw [he]
    calc
      _ ≤ (3 : ℝ)^7 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
      _ ≤ t := by linarith
  · have h1024 : Real.log 1024 ≤ 10 := by
      rw [show (1024 : ℝ) = 2^10 by norm_num, Real.log_pow]
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      norm_num at h ⊢
      linarith
    have hdiv := Real.log_le_sub_one_of_pos (show 0 < t / 1024 by positivity)
    rw [Real.log_div ht₀.ne' (by norm_num)] at hdiv
    change Real.log t ≤ (y : ℝ) / 250
    linarith

private theorem cutoff_bounds {y : ℕ} (hy : 3000 ≤ y) :
    let x0 := 85 * (y * y) / 100
    let x1 := (116 * (y * y) + 99) / 100
    y ≤ x0 ∧ y ≤ x1 ∧
      Real.log (x0 : ℝ) ≤ 2 * Real.log ((y - 1 : ℕ) : ℝ) - 14/100 ∧
      2 * Real.log ((y - 1 : ℕ) : ℝ) + 13/100 ≤ Real.log (x1 : ℝ) := by
  dsimp only
  let x0 := 85 * (y * y) / 100
  let x1 := (116 * (y * y) + 99) / 100
  let t : ℝ := ((y - 1 : ℕ) : ℝ)
  change y ≤ x0 ∧ y ≤ x1 ∧ Real.log (x0 : ℝ) ≤ 2 * Real.log t - 14/100 ∧
    2 * Real.log t + 13/100 ≤ Real.log (x1 : ℝ)
  have hyy : 3000 * y ≤ y * y := Nat.mul_le_mul_right y hy
  have hx0 : y ≤ x0 := by dsimp [x0]; omega
  have hx1 : y ≤ x1 := by dsimp [x1]; omega
  have hy' : (3000 : ℝ) ≤ y := by exact_mod_cast hy
  have hyy' : (3000 : ℝ) * y ≤ (y : ℝ) * y := by exact_mod_cast hyy
  have ht : t = (y : ℝ) - 1 := by
    dsimp only [t]
    rw [Nat.cast_sub (show 1 ≤ y by omega), Nat.cast_one]
  have ht₀ : 0 < t := by rw [ht]; linarith
  have hx0₀ : (0 : ℝ) < x0 := by exact_mod_cast (show 0 < x0 by omega)
  have hx1₀ : (0 : ℝ) < x1 := by exact_mod_cast (show 0 < x1 by omega)
  have h0 : 100 * x0 ≤ 85 * (y * y) := by dsimp [x0]; omega
  have h1 : 116 * (y * y) ≤ 100 * x1 := by dsimp [x1]; omega
  have h0' : (100 : ℝ) * x0 ≤ 85 * ((y : ℝ) * y) := by exact_mod_cast h0
  have h1' : (116 : ℝ) * ((y : ℝ) * y) ≤ 100 * x1 := by exact_mod_cast h1
  have h0b : (x0 : ℝ) ≤ (86/100 : ℝ) * t^2 := by rw [ht]; nlinarith only [h0', hyy', hy']
  have h1b : (116/100 : ℝ) * t^2 ≤ (x1 : ℝ) := by rw [ht]; nlinarith only [h1', hy']
  have h0log := Real.log_le_log hx0₀ h0b
  have h1log := Real.log_le_log (show 0 < (116/100 : ℝ) * t^2 by positivity) h1b
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ ht₀.ne'), Real.log_pow] at h0log h1log
  have h0c := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 86/100 by norm_num)
  have h1c := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 116/100 by norm_num)
  norm_num at h0log h1log h0c h1c
  exact ⟨hx0, hx1, by linarith, by linarith⟩

private theorem upper_margin {L U : ℝ} (hL : 7 ≤ L) (hLU : L ≤ U)
    (hU : U ≤ 2 * L - 14/100) :
    (1 + 1/(5*L^2))/L ≤ 2*(1 - 1/(5*U^2))/U := by
  have hLp : 0 < L := by linarith
  have hUp : 0 < U := by linarith
  let e := 1 / (5*L^2)
  have he : 0 ≤ e := by positivity
  have hLe : L * e ≤ 1/35 := by
    dsimp [e]
    field_simp [hLp.ne']
    linarith only [hL]
  have hUe : 1 / (5*U^2) ≤ e :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith only [mul_self_le_mul_self hLp.le hLU])
  have hm : U * (1 + e) ≤ 2 * L * (1 - e) := by
    calc
      _ ≤ (2 * L - 14/100) * (1 + e) := mul_le_mul_of_nonneg_right hU (by positivity)
      _ ≤ _ := by nlinarith only [hLe, he]
  apply (div_le_div_iff₀ hLp hUp).2
  calc
    (1 + e) * U ≤ 2 * (1 - e) * L := by linarith only [hm]
    _ ≤ _ := by gcongr

private theorem lower_margin {L V Y : ℝ} (hL : 7 ≤ L) (hY : 3000 ≤ Y)
    (hLY : L ≤ Y / 250) (hV : 2 * L + 13/100 ≤ V) :
    2*(1 + 1/(5*V^2))/V < (1 - 1/(5*L^2))*(1 - Y⁻¹)/L := by
  have hLp : 0 < L := by linarith
  have hVp : 0 < V := by linarith
  have hYp : 0 < Y := by linarith
  let e := 1 / (5*L^2)
  let f := Y⁻¹
  have he : 0 ≤ e := by positivity
  have hf : 0 ≤ f := by positivity
  have hLe : L * e ≤ 1/35 := by
    dsimp [e]
    field_simp [hLp.ne']
    linarith only [hL]
  have hLf : L * f ≤ 1/250 := by
    dsimp [f]
    rw [← div_eq_mul_inv, div_le_iff₀ hYp]
    linarith
  have he' : e ≤ 1/245 := by
    dsimp [e]
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith only [mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 7) hL]
  have hf' : f ≤ 1/3000 := by
    simpa [f, one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3000) hY
  have hVe : 1 / (5*V^2) ≤ e :=
    one_div_le_one_div_of_le (by positivity)
      (by nlinarith only [mul_self_le_mul_self hLp.le (show L ≤ V by linarith)])
  apply (div_lt_div_iff₀ hVp hLp).2
  calc
    2*(1 + 1/(5*V^2))*L ≤ 2*(1 + e)*L := by gcongr
    _ < (1 - e - f)*(2*L + 13/100) := by nlinarith only [hLe, hLf, he', hf']
    _ ≤ (1 - e)*(1 - f)*V := by
      apply mul_le_mul
      · nlinarith only [mul_nonneg he hf]
      · exact hV
      · linarith
      · nlinarith only [mul_nonneg he hf, he', hf']

/-- The lower Mertens product estimate from Dusart, Theorem 6.12. -/
def H1 : Prop := ∀ n : ℕ, 2973 ≤ n →
  Real.exp (-Real.eulerMascheroniConstant) / Real.log (n : ℝ) *
    (1 - 1/(5 * Real.log (n : ℝ)^2)) < ∏ p ∈ (Icc 1 n).filter Nat.Prime, (1 - (p : ℝ)⁻¹)

/-- The upper Mertens product estimate from Dusart, Theorem 6.12. -/
def H2 : Prop := ∀ n : ℕ, 2973 ≤ n →
  (∏ p ∈ (Icc 1 n).filter Nat.Prime, (1 - (p : ℝ)⁻¹)) <
    Real.exp (-Real.eulerMascheroniConstant) / Real.log (n : ℝ) *
      (1 + 1/(5 * Real.log (n : ℝ)^2))

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_oeis_a047802_R1_H2_R1.H2 := by
  intro lower upper y hy
  let M := fun n : ℕ => ∏ p ∈ (Icc 1 n).filter Nat.Prime, (1 - (p : ℝ)⁻¹)
  let C := Real.exp (-Real.eulerMascheroniConstant)
  let x0 := 85 * (y * y) / 100
  let x1 := (116 * (y * y) + 99) / 100
  let L := Real.log ((y - 1 : ℕ) : ℝ)
  let U := Real.log (x0 : ℝ)
  let V := Real.log (x1 : ℝ)
  obtain ⟨hx0, hx1, hU, hV⟩ := cutoff_bounds hy
  obtain ⟨hL, hLY⟩ := log_base_bounds hy
  have hLU : L ≤ U := by
    exact Real.log_le_log (by exact_mod_cast (show 0 < y - 1 by omega)) (by exact_mod_cast (show y - 1 ≤ x0 by omega))
  have hC : 0 < C := Real.exp_pos _
  have hY : (3000 : ℝ) ≤ y := by exact_mod_cast hy
  have hYpos : (0 : ℝ) < y := by linarith
  have hcorrpos : 0 < 1 - (y : ℝ)⁻¹ := sub_pos.mpr ((inv_lt_one₀ hYpos).mpr (by linarith))
  change (∏ p ∈ (Icc y x0).filter Nat.Prime, (p : ℚ) / ((p : ℚ) - 1)) ≤ 2 ∧
    2 < (∏ p ∈ (Icc y x1).filter Nat.Prime, (1 + 1/(p : ℚ)))
  constructor
  · have hscaled : C/L * (1 + 1/(5*L^2)) ≤ 2*(C/U * (1 - 1/(5*U^2))) := by
      have h := mul_le_mul_of_nonneg_left (upper_margin hL hLU hU) hC.le
      simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h
    have hbound : M (y-1) ≤ 2 * M x0 := by
      exact (upper (y-1) (by omega)).le.trans (hscaled.trans (by gcongr; exact (lower x0 (by omega)).le))
    have hreal : (∏ p ∈ (Icc y x0).filter Nat.Prime, (p : ℝ) / ((p : ℝ) - 1)) ≤ 2 :=
      (mul_le_mul_iff_right₀ (prefix_pos x0)).mp (calc
        _ = M (y-1) := prefix_mul_window (by omega) hx0
        _ ≤ 2 * M x0 := hbound
        _ = _ := mul_comm _ _)
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact hreal
  · have hscaled : 2*(C/V * (1 + 1/(5*V^2))) <
        (C/L * (1 - 1/(5*L^2)))*(1 - (y : ℝ)⁻¹) := by
      have h := mul_lt_mul_of_pos_left (lower_margin (L := L) (V := V) hL hY hLY hV) hC
      simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h
    have hbound : 2 * M x1 < M (y-1) *
        (∏ p ∈ (Icc y x1).filter Nat.Prime, (1 - (p : ℝ)⁻¹ ^ 2)) := by
      calc
        _ ≤ 2*(C/V * (1 + 1/(5*V^2))) := by gcongr; exact (upper x1 (by omega)).le
        _ < _ := hscaled.trans_le (mul_le_mul (lower (y-1) (by omega)).le
          (square_correction (by omega) hx1) hcorrpos.le (prefix_pos _).le)
    have hreal : (2 : ℝ) < ∏ p ∈ (Icc y x1).filter Nat.Prime, (1 + (p : ℝ)⁻¹) :=
      (mul_lt_mul_iff_right₀ (prefix_pos x1)).mp (calc
        _ = 2 * M x1 := mul_comm _ _
        _ < M (y-1) * (∏ p ∈ (Icc y x1).filter Nat.Prime, (1 - (p : ℝ)⁻¹ ^ 2)) := hbound
        _ = _ := (plus_window (by omega) hx1).symm)
    rw [show (∏ p ∈ (Icc y x1).filter Nat.Prime, (1 + (p : ℝ)⁻¹)) =
      (∏ p ∈ (Icc y x1).filter Nat.Prime, (1 + 1/(p : ℝ))) by simp only [one_div]] at hreal
    apply (Rat.cast_lt (K := ℝ)).mp
    push_cast
    exact hreal

end OMA.R_oeis_a047802_R1_H2_R1_H2_R1

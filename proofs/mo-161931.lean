import OMAStatements.S_mo_161931
open OMA.S_mo_161931
namespace OMAAux_S_mo_161931

theorem main_aux : ∀ (q : ℕ) [Fact q.Prime], 5 ≤ q →
    let base := Finset.univ.filter (fun x : ZMod q => x ≠ 0)
    let twins := base.filter (fun x => x + 2 ≠ 0)
    let germain := base.filter (fun x => 2 * x + 1 ≠ 0)
    let both := twins.filter (fun x => 2 * x + 1 ≠ 0)
    let twinFraction := (both.card : ℝ) / twins.card
    let baseFraction := (germain.card : ℝ) / base.card
    twinFraction / baseFraction = 1 - 1 / ((q : ℝ) - 2) ^ 2 ∧
      twinFraction < baseFraction  := by
  intro q _ hq base twins germain both twinFraction baseFraction
  have hne : ∀ n : ℕ, 0 < n → n < q → (n : ZMod q) ≠ 0 := by
    intro n h0 h1 h
    rw [ZMod.natCast_eq_zero_iff] at h
    have := Nat.le_of_dvd h0 h
    omega
  have h2 : (2 : ZMod q) ≠ 0 := by exact_mod_cast hne 2 (by norm_num) (by omega)
  have h3 : (3 : ZMod q) ≠ 0 := by exact_mod_cast hne 3 (by norm_num) (by omega)
  set r : ZMod q := -(2 : ZMod q)⁻¹ with hr
  have h2r : 2 * r = -1 := by rw [hr, mul_neg, mul_inv_cancel₀ h2]
  have hiff : ∀ x : ZMod q, 2 * x + 1 ≠ 0 ↔ x ≠ r := by
    intro x
    apply not_congr
    constructor
    · intro h
      apply mul_left_cancel₀ h2
      rw [h2r]
      linear_combination h
    · rintro rfl
      rw [h2r]
      ring
  have hiff2 : ∀ x : ZMod q, x + 2 ≠ 0 ↔ x ≠ -2 := by
    intro x
    apply not_congr
    exact add_eq_zero_iff_eq_neg
  have hr0 : r ≠ 0 := by
    intro h
    rw [h, mul_zero] at h2r
    exact one_ne_zero (neg_eq_zero.mp h2r.symm)
  have h20 : (-2 : ZMod q) ≠ 0 := neg_ne_zero.mpr h2
  have hr2 : r ≠ -2 := by
    intro h
    rw [h] at h2r
    apply h3
    linear_combination -h2r
  have hbase : base = Finset.univ.erase 0 := by
    ext x; simp [base]
  have htw : twins = (Finset.univ.erase 0).erase (-2) := by
    ext x; simp only [twins, hbase, Finset.mem_filter, Finset.mem_erase, hiff2]; tauto
  have hge : germain = (Finset.univ.erase 0).erase r := by
    ext x; simp only [germain, hbase, Finset.mem_filter, Finset.mem_erase, hiff]; tauto
  have hbo : both = ((Finset.univ.erase 0).erase (-2)).erase r := by
    ext x; simp only [both, htw, Finset.mem_filter, Finset.mem_erase, hiff]; tauto
  have c1 : base.card = q - 1 := by
    rw [hbase, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have c2 : twins.card = q - 2 := by
    rw [htw, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h20, Finset.mem_univ _⟩), ← hbase, c1]
    omega
  have c3 : germain.card = q - 2 := by
    rw [hge, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hr0, Finset.mem_univ _⟩), ← hbase, c1]
    omega
  have c4 : both.card = q - 3 := by
    rw [hbo, Finset.card_erase_of_mem
      (Finset.mem_erase.mpr ⟨hr2, Finset.mem_erase.mpr ⟨hr0, Finset.mem_univ _⟩⟩), ← htw, c2]
    omega
  have hq' : (5 : ℝ) ≤ q := by exact_mod_cast hq
  have e1 : ((q - 1 : ℕ) : ℝ) = q - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have e2 : ((q - 2 : ℕ) : ℝ) = q - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have e3 : ((q - 3 : ℕ) : ℝ) = q - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
  have n1 : (q : ℝ) - 1 ≠ 0 := by intro h; linarith
  have n2 : (q : ℝ) - 2 ≠ 0 := by intro h; linarith
  have key : twinFraction / baseFraction = 1 - 1 / ((q : ℝ) - 2) ^ 2 := by
    simp only [twinFraction, baseFraction, c1, c2, c3, c4, e1, e2, e3]
    field_simp
    ring
  refine ⟨key, ?_⟩
  have hpos : 0 < baseFraction := by
    simp only [baseFraction, c1, c3, e1, e2]
    apply div_pos <;> linarith
  have hlt : twinFraction / baseFraction < 1 := by
    rw [key]
    have : 0 < 1 / ((q : ℝ) - 2) ^ 2 := by
      have : 0 < (q : ℝ) - 2 := by linarith
      positivity
    linarith
  rwa [div_lt_one hpos] at hlt
end OMAAux_S_mo_161931

theorem OMA.solution : type_of% @OMA.S_mo_161931.main := by exact @OMAAux_S_mo_161931.main_aux

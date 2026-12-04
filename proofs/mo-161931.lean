import OMAStatements.S_mo_161931
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_161931.main := by
  intro q hqp hq
  have hp : q.Prime := hqp.out
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have h3 : (3 : ZMod q) ≠ 0 := by
    intro h
    have h' : ((3 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  obtain ⟨c, hc⟩ : ∃ c : ZMod q, 2 * c + 1 = 0 := ⟨-(2⁻¹), by field_simp; ring⟩
  have e1 : ∀ x : ZMod q, x + 2 ≠ 0 ↔ x ≠ -2 := fun x => by
    rw [Ne, add_eq_zero_iff_eq_neg]
  have e2 : ∀ x : ZMod q, 2 * x + 1 ≠ 0 ↔ x ≠ c := by
    intro x
    rw [Ne, Ne, not_iff_not]
    constructor
    · intro hx
      apply mul_left_cancel₀ h2
      linear_combination hx - hc
    · intro hx
      rw [hx]; exact hc
  have c0 : c ≠ 0 := by
    intro h
    rw [h] at hc
    simp at hc
  have c2 : c ≠ -2 := by
    intro h
    rw [h] at hc
    apply h3
    linear_combination -hc
  have m2 : (-2 : ZMod q) ≠ 0 := neg_ne_zero.mpr h2
  have hbase : (Finset.univ.filter (fun x : ZMod q => x ≠ 0)) = Finset.univ.erase 0 := by
    ext x; simp
  have htw : ((Finset.univ.filter (fun x : ZMod q => x ≠ 0)).filter (fun x => x + 2 ≠ 0))
      = (Finset.univ.erase 0).erase (-2) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_erase, e1, Finset.mem_univ, true_and]; tauto
  have hge : ((Finset.univ.filter (fun x : ZMod q => x ≠ 0)).filter (fun x => 2 * x + 1 ≠ 0))
      = (Finset.univ.erase 0).erase c := by
    ext x; simp only [Finset.mem_filter, Finset.mem_erase, e2, Finset.mem_univ, true_and]; tauto
  have hbo : (((Finset.univ.filter (fun x : ZMod q => x ≠ 0)).filter (fun x => x + 2 ≠ 0)).filter
      (fun x => 2 * x + 1 ≠ 0)) = ((Finset.univ.erase 0).erase (-2)).erase c := by
    ext x; simp only [Finset.mem_filter, Finset.mem_erase, e1, e2, Finset.mem_univ, true_and]; tauto
  have k1 : (Finset.univ.erase (0 : ZMod q)).card = q - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have k2 : ((Finset.univ.erase (0 : ZMod q)).erase (-2)).card = q - 2 := by
    rw [Finset.card_erase_of_mem (by simp [m2]), k1]; omega
  have k3 : ((Finset.univ.erase (0 : ZMod q)).erase c).card = q - 2 := by
    rw [Finset.card_erase_of_mem (by simp [c0]), k1]; omega
  have k4 : (((Finset.univ.erase (0 : ZMod q)).erase (-2)).erase c).card = q - 3 := by
    rw [Finset.card_erase_of_mem (by simp [c0, c2]), k2]; omega
  intro base twins germain both twinFraction baseFraction
  have b1 : (base.card : ℝ) = (q : ℝ) - 1 := by
    show ((Finset.card (Finset.univ.filter (fun x : ZMod q => x ≠ 0)) : ℕ) : ℝ) = _
    rw [hbase, k1, Nat.cast_sub (by omega)]; simp
  have b2 : (twins.card : ℝ) = (q : ℝ) - 2 := by
    show ((Finset.card ((Finset.univ.filter (fun x : ZMod q => x ≠ 0)).filter
      (fun x => x + 2 ≠ 0)) : ℕ) : ℝ) = _
    rw [htw, k2, Nat.cast_sub (by omega)]; simp
  have b3 : (germain.card : ℝ) = (q : ℝ) - 2 := by
    show ((Finset.card ((Finset.univ.filter (fun x : ZMod q => x ≠ 0)).filter
      (fun x => 2 * x + 1 ≠ 0)) : ℕ) : ℝ) = _
    rw [hge, k3, Nat.cast_sub (by omega)]; simp
  have b4 : (both.card : ℝ) = (q : ℝ) - 3 := by
    show ((Finset.card (((Finset.univ.filter (fun x : ZMod q => x ≠ 0)).filter
      (fun x => x + 2 ≠ 0)).filter (fun x => 2 * x + 1 ≠ 0)) : ℕ) : ℝ) = _
    rw [hbo, k4, Nat.cast_sub (by omega)]; simp
  have hq' : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have d1 : (q : ℝ) - 1 ≠ 0 := by linarith
  have d2 : (q : ℝ) - 2 ≠ 0 := by linarith
  have p1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have p2 : (0 : ℝ) < (q : ℝ) - 2 := by linarith
  show (both.card : ℝ) / twins.card / ((germain.card : ℝ) / base.card) = 1 - 1 / ((q : ℝ) - 2) ^ 2 ∧
    (both.card : ℝ) / twins.card < (germain.card : ℝ) / base.card
  rw [b1, b2, b3, b4]
  refine ⟨?_, ?_⟩
  · have d3 : (q : ℝ) - 3 ≠ 0 := by linarith
    field_simp
    ring
  · rw [div_lt_div_iff₀ p2 p1]
    nlinarith

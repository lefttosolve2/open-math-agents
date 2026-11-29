import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R2.H1 := by
  intro S h
  have hnum : 0 < ∏ z ∈ S, (z + 1) :=
    Finset.prod_pos fun z _ => Nat.succ_pos z
  have hden : 0 < ∏ z ∈ S, (z - (S.card + 2)) := by
    by_contra! hn
    have he := Nat.eq_zero_of_le_zero hn
    rw [he, Nat.mul_zero] at h
    omega
  have hgap : ∀ z ∈ S, S.card + 3 ≤ z := by
    intro z hz
    by_contra! hn
    have he : z - (S.card + 2) = 0 := by omega
    have hp : (∏ t ∈ S, (t - (S.card + 2))) = 0 := Finset.prod_eq_zero hz he
    omega
  refine ⟨hgap, ?_⟩
  have castDen (z : ℕ) (hz : z ∈ S) :
      ((z - (S.card + 2) : ℕ) : ℚ) = (z : ℚ) - 2 - S.card := by
    have := hgap z hz
    rw [Nat.cast_sub (by omega : S.card + 2 ≤ z)]
    push_cast
    ring
  have hD : 0 < ∏ z ∈ S, ((z : ℚ) - 2 - S.card) := by
    apply Finset.prod_pos
    intro z hz
    rw [← castDen z hz]
    exact_mod_cast Nat.sub_pos_of_lt (by have := hgap z hz; omega)
  rw [Finset.prod_div_distrib, div_le_div_iff₀ hD (by norm_num)]
  have hc : (2097 : ℚ) * (∏ z ∈ S, ((z + 1 : ℕ) : ℚ)) ≤
      2101 * (∏ z ∈ S, ((z - (S.card + 2) : ℕ) : ℚ)) := by exact_mod_cast h
  rw [Finset.prod_congr rfl castDen] at hc
  simpa [mul_comm] using hc

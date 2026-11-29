import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H2_R1.H3 := by
  intro S r p q hr hp hq hq7 hqp hpr hdvd hS hreach
  have hp2 : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hr2 : r % 2 = 1 := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
  -- every element reached from p is p itself or an odd prime z with 2 * z ≤ 1 + p
  have key : ∀ z, Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y < x ∧ y ∣ 1 + x) p z →
      z = p ∨ (z % 2 = 1 ∧ 2 * z ≤ 1 + p) := by
    intro z hz
    induction hz with
    | refl => exact Or.inl rfl
    | @tail y z' _ hyz ih =>
      obtain ⟨hzS, hzy, hzd⟩ := hyz
      have hzp := hS z' hzS
      have hzodd : z' % 2 = 1 := Nat.odd_iff.mp (hzp.1.odd_of_ne_two (by have := hzp.2; omega))
      have hyodd : y % 2 = 1 ∧ y ≤ p := by
        rcases ih with h | h
        · subst h; exact ⟨hp2, le_refl _⟩
        · exact ⟨h.1, by omega⟩
      have h2 : 2 ∣ 1 + y := by omega
      have hcop : Nat.Coprime 2 z' := by
        rw [Nat.coprime_two_left]
        exact Nat.odd_iff.mpr hzodd
      have hd2 : 2 * z' ∣ 1 + y := hcop.mul_dvd_of_dvd_of_dvd h2 hzd
      have := Nat.le_of_dvd (by omega) hd2
      exact Or.inr ⟨hzodd, by omega⟩
  have hq2 : 2 * q ≤ 1 + p := by
    rcases key q hreach with h | h
    · omega
    · exact h.2
  have hp13 : 13 ≤ p := by omega
  have hpr2 : 2 * p ≤ 1 + r := by
    have h2 : 2 ∣ 1 + r := by omega
    have hcop : Nat.Coprime 2 p := by
      rw [Nat.coprime_two_left]
      exact Nat.odd_iff.mpr hp2
    exact Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd h2 hdvd)
  refine ⟨hq2, hp13, hpr2, ?_⟩
  by_contra h29
  push Not at h29
  have h25 : 25 ≤ r := by omega
  interval_cases r <;> norm_num at hr <;> omega

import OMAStatements.S_oeis_a259560

open OMA.S_oeis_a259560

theorem OMA.solution : type_of% @OMA.S_oeis_a259560.main := by
  intro p q k hp hq hop hoq hk hpk hbound
  have hp3 := hp.odd_iff.mp hop
  have hq3 := hq.odd_iff.mp hoq
  have hpq : q < p := by
    have hh := Nat.mul_le_mul_right q (show 1 ≤ 2 * k by omega)
    simp only [one_mul] at hh
    omega
  have hn : p + q = (2 * k + 1) * q + 1 := by
    rw [hpk]
    ring
  have hsq : p + q < q * q := by
    have hh := Nat.mul_le_mul_right q (show 2 * k + 3 ≤ q by omega)
    nlinarith
  let right : Set ℕ := {r | r.Prime ∧ r < p + q ∧ r ≠ q ∧ r ≠ p}
  refine ⟨right, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨q, by simp⟩
  · exact ⟨2, Nat.prime_two, by omega, by omega, by omega⟩
  · rw [Set.disjoint_left]
    intro r hr hr'
    have h := (show r.Prime ∧ r < p + q ∧ r ≠ q ∧ r ≠ p from hr')
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with hq' | hp'
    · exact h.2.2.1 hq'
    · exact h.2.2.2 hp'
  · ext r
    change (r = q ∨ r = p) ∨ (r.Prime ∧ r < p + q ∧ r ≠ q ∧ r ≠ p) ↔
      r.Prime ∧ r < p + q
    constructor
    · rintro ((rfl | rfl) | h)
      · exact ⟨hq, by omega⟩
      · exact ⟨hp, by omega⟩
      · exact ⟨h.1, h.2.1⟩
    · intro h
      by_cases hrq : r = q
      · exact Or.inl (Or.inl hrq)
      by_cases hrp : r = p
      · exact Or.inl (Or.inr hrp)
      exact Or.inr ⟨h.1, h.2, hrq, hrp⟩
  · intro a b ha hb hab
    have hbl : b < p + q := by omega
    by_cases hb1 : b = 1
    · left
      refine ⟨q, by simp, 2 * k + 1, ?_⟩
      have he : a = (2 * k + 1) * q := by omega
      rw [he, Nat.mul_comm]
    obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hb1
    have hrl := Nat.le_of_dvd hb hrd
    by_cases hrp : r = p
    · subst r
      obtain ⟨c, hc⟩ := hrd
      have hc1 : c = 1 := by
        by_contra h
        have hc0 : c ≠ 0 := by
          intro hh
          simp [hh] at hc
          omega
        have hh := Nat.mul_le_mul_left p (show 2 ≤ c by omega)
        omega
      have hbp : b = p := by simpa [hc1] using hc
      left
      exact ⟨q, by simp, by rw [show a = q by omega]⟩
    by_cases hrq : r = q
    · subst r
      obtain ⟨c, hc⟩ := hrd
      have hcl : c < q := by
        by_contra! h
        have hh := Nat.mul_le_mul_left q h
        omega
      by_cases hc1 : c = 1
      · have hbq : b = q := by simpa [hc1] using hc
        left
        exact ⟨p, by simp, by rw [show a = p by omega]⟩
      · have hcp : 0 < c := by
          by_contra! h
          have hh : c = 0 := by omega
          simp [hh] at hc
          omega
        obtain ⟨s, hs, hsd⟩ := Nat.exists_prime_and_dvd hc1
        have hsl := Nat.le_of_dvd hcp hsd
        right
        refine ⟨s, ⟨hs, by omega, by omega, by omega⟩, ?_⟩
        rw [hc]
        exact dvd_mul_of_dvd_right hsd q
    · right
      exact ⟨r, ⟨hr, by omega, hrq, hrp⟩, hrd⟩

import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H2_R1_H1_R1

/-! Classify the support by descent from its largest prime outside a closed set. -/

private lemma classifySupport {a : ℕ} {S : Finset ℕ} {P : Finset ℕ → Prop}
    (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (he : (2 ^ a + 1) * (∏ p ∈ S, (p + 1)) = 2 * (2 ^ a * S.prod id))
    (T : Finset ℕ)
    (seed : ∀ p ∈ Finset.range (2 ^ a + 2), p ∣ 2 ^ a + 1 → p.Prime → p ≠ 2 → p ∈ T)
    (closed : ∀ q ∈ T, ∀ p ∈ Finset.range (q + 2), p ∣ q + 1 → p.Prime → p ≠ 2 → p ∈ T)
    (test : ∀ U ∈ T.powerset,
      (2 ^ a + 1) * (∏ p ∈ U, (p + 1)) = 2 * (2 ^ a * U.prod id) → P U) : P S := by
  apply test S
  · apply Finset.mem_powerset.mpr
    by_contra h
    obtain ⟨r, hr, hrt⟩ := Finset.not_subset.mp h
    let D := S \ T
    have hd : D.Nonempty := ⟨r, Finset.mem_sdiff.mpr ⟨hr, hrt⟩⟩
    let p := D.max' hd
    obtain ⟨hps, hpt⟩ := Finset.mem_sdiff.mp (D.max'_mem hd)
    obtain ⟨prime, oddp⟩ := hp p hps
    have div : p ∣ (2 ^ a + 1) * (∏ q ∈ S, (q + 1)) := by
      rw [he]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hps) _) _
    rcases prime.dvd_mul.mp div with hseed | hprod
    · have hle := Nat.le_of_dvd (Nat.succ_pos _) hseed
      exact hpt (seed p (Finset.mem_range.mpr (by omega)) hseed prime oddp)
    obtain ⟨q, hqs, hdiv⟩ := (prime.prime.dvd_finsetProd_iff _).mp hprod
    by_cases hqt : q ∈ T
    · have hle := Nat.le_of_dvd (Nat.succ_pos _) hdiv
      exact hpt (closed q hqt p (Finset.mem_range.mpr (by omega)) hdiv prime oddp)
    have hle : q ≤ p := Finset.le_max' D q (Finset.mem_sdiff.mpr ⟨hqs, hqt⟩)
    have hbound := Nat.le_of_dvd (Nat.succ_pos q) hdiv
    have hpo := prime.odd_of_ne_two oddp
    obtain ⟨hqprime, hqne⟩ := hp q hqs
    have hqo := hqprime.odd_of_ne_two hqne
    obtain ⟨i, hi⟩ := hpo
    obtain ⟨j, hj⟩ := hqo
    have heq : p = q := by omega
    rw [← heq] at hdiv
    have hone : p ∣ 1 := (Nat.dvd_add_iff_right (dvd_refl p)).mpr hdiv
    exact prime.not_dvd_one hone
  · exact he

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H2_R1_H1_R1.H3 := by
  intro a S ha hlt hp he
  interval_cases a
  · apply classifySupport hp he ({3} : Finset ℕ) <;> decide
  · apply classifySupport hp he ({3, 5} : Finset ℕ) <;> decide
  · apply classifySupport hp he ({3} : Finset ℕ) <;> decide
  · apply classifySupport hp he ({3, 17} : Finset ℕ) <;> decide
  · apply classifySupport hp he ({3, 11} : Finset ℕ) <;> decide
  · apply classifySupport hp he ({3, 5, 7, 13} : Finset ℕ) <;> decide
  · apply classifySupport hp he ({3, 11, 43} : Finset ℕ) <;> decide
  · apply classifySupport hp he ({3, 11, 43, 257} : Finset ℕ) <;> decide
  · apply classifySupport hp he ({3, 5, 19} : Finset ℕ) <;> decide

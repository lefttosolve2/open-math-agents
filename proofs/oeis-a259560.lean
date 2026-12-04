import OMAStatements.S_oeis_a259560

namespace OMA.S_oeis_a259560

lemma small_prime_divisor (p q y : ℕ) (hq : q ≤ p) (hy : 0 < y)
    (hsmall : y < q * q) (hy1 : y ≠ 1) (hyp : y ≠ p) (hyq : y ≠ q) :
    ∃ r : ℕ, Nat.Prime r ∧ r ∣ y ∧ r ≠ p ∧ r ≠ q := by
  by_cases h : Nat.Prime y
  · exact ⟨y, h, dvd_refl y, hyp, hyq⟩
  · have hs : y.minFac * y.minFac ≤ y := by
      simpa only [pow_two] using Nat.minFac_sq_le_self hy h
    have hr : y.minFac < q := by
      by_contra! hn
      exact (not_le_of_gt hsmall) ((Nat.mul_le_mul hn hn).trans hs)
    exact ⟨y.minFac, Nat.minFac_prime hy1, Nat.minFac_dvd y, by omega, by omega⟩

end OMA.S_oeis_a259560

open OMA.S_oeis_a259560

theorem OMA.solution : type_of% @OMA.S_oeis_a259560.main := by
  intro p q k hp hq _ hk hform hbound
  have hq5 : 5 ≤ q := by omega
  have hqp : q < p := by
    have hm := Nat.mul_le_mul_right q (show 1 ≤ 2 * k by omega)
    rw [one_mul] at hm
    omega
  have hn : p + q < q * q := by
    have hm := Nat.mul_le_mul_right q (show 2 * k + 2 ≤ q by omega)
    rw [add_mul] at hm
    omega
  let B : Set ℕ := {r : ℕ | Nat.Prime r ∧ r < p + q ∧ r ≠ p ∧ r ≠ q}
  have hpA : p ∈ ({p, q} : Set ℕ) := by simp
  have hqA : q ∈ ({p, q} : Set ℕ) := by simp
  have h2B : 2 ∈ B := ⟨Nat.prime_two, by omega, by omega, by omega⟩
  change IsPrimePartition (p + q) ({p, q} : Set ℕ) B
  refine ⟨⟨p, hpA⟩, ⟨2, h2B⟩, ?_, ?_, ?_⟩
  · apply Set.disjoint_left.mpr
    intro r hr hB
    change Nat.Prime r ∧ r < p + q ∧ r ≠ p ∧ r ≠ q at hB
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    exact hr.elim hB.2.2.1 hB.2.2.2
  · ext r
    change (r ∈ ({p, q} : Set ℕ) ∨ r ∈ B) ↔ Nat.Prime r ∧ r < p + q
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ((rfl | rfl) | hr)
      · exact ⟨hp, by omega⟩
      · exact ⟨hq, by omega⟩
      · exact ⟨hr.1, hr.2.1⟩
    · intro hr
      by_cases hpr : r = p
      · exact Or.inl (Or.inl hpr)
      by_cases hqr : r = q
      · exact Or.inl (Or.inr hqr)
      exact Or.inr ⟨hr.1, hr.2, hpr, hqr⟩
  · intro x y hx hy hxy
    by_cases h1 : y = 1
    · refine ⟨q, hqA, 2, h2B, Or.inl ?_⟩
      refine ⟨2 * k + 1, ?_⟩
      calc
        x = 2 * k * q + q := by omega
        _ = q * (2 * k + 1) := by ring
    by_cases h2 : y = p
    · have h : x = q := by omega
      exact ⟨q, hqA, 2, h2B, Or.inl (h ▸ dvd_refl q)⟩
    by_cases h3 : y = q
    · have h : x = p := by omega
      exact ⟨p, hpA, 2, h2B, Or.inl (h ▸ dvd_refl p)⟩
    obtain ⟨r, hr, hdiv, hrp, hrq⟩ :=
      small_prime_divisor p q y hqp.le hy (by omega) h1 h2 h3
    have hlt : r < p + q := lt_of_le_of_lt (Nat.le_of_dvd hy hdiv) (by omega)
    exact ⟨p, hpA, r, ⟨hr, hlt, hrp, hrq⟩, Or.inr hdiv⟩

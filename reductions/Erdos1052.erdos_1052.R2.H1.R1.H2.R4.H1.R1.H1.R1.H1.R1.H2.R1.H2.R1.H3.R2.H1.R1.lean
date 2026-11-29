import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R2_H1_R1

open OMA.R_Erdos1052_erdos_1052_R2

def H1 : Prop :=
  ∃ D : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    let k := n.factorization q
    4 ≤ S.card → R = {q} → 4 ≤ a → q.Prime → q ≠ 2 → 2 ≤ k →
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ^ 2 ∣ 1 + q ^ k) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + q ^ k → r ∈ S ∧ ¬ r ∣ 2 ^ a + 1) →
    (2 ^ a + 1).factorization q + ∑ p ∈ S, (p + 1).factorization q = k →
    D < q → ∀ m ∈ S, (∀ x ∈ S, x ≤ m) → m ∣ 2 ^ a + 1 → m + 1 ≤ q ^ D

def H2 : Prop :=
  ∃ D : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    let k := n.factorization q
    4 ≤ S.card → R = {q} → 4 ≤ a → q.Prime → q ≠ 2 → 2 ≤ k →
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ^ 2 ∣ 1 + q ^ k) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + q ^ k → r ∈ S ∧ ¬ r ∣ 2 ^ a + 1) →
    (2 ^ a + 1).factorization q + ∑ p ∈ S, (p + 1).factorization q = k →
    D < q → ∀ m ∈ S, (∀ x ∈ S, x ≤ m) → m ∣ 1 + q ^ k → m + 1 ≤ q ^ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R2.H1 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n q hn
  dsimp only
  intro hs hr ha hq ho hk hx hy hv t ht p hp hm hd u hu
  by_cases hsmall : q ≤ max A B
  · exact (min_le_left _ _).trans hsmall
  let S := n.primeFactors.filter (fun x => x ≠ 2 ∧ n.factorization x = 1)
  have hne : S.Nonempty := ⟨p, hp⟩
  let m := S.max' hne
  have hmem : m ∈ S := Finset.max'_mem _ _
  have hmax (x) (h : x ∈ S) : x ≤ m := Finset.le_max' _ _ h
  have hmn := (Finset.mem_filter.mp hmem).1
  have hprime := Nat.prime_of_mem_primeFactors hmn
  have hprod : m ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
    rw [← sum_udiv_eq_prod hn.2.ne', (sum_udiv_of_isUnitaryPerfect hn).2]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hmn) _
  obtain ⟨r, hrf, hdv⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hprod
  have hbound : m + 1 ≤ q ^ (max A B) := by
    by_cases htwo : r = 2
    · subst r
      exact (hA n q hn hs hr ha hq ho hk hx hy hv (by omega) m hmem hmax
        (by simpa [Nat.add_comm] using hdv)).trans
        (Nat.pow_le_pow_right hq.pos (le_max_left _ _))
    by_cases hone : n.factorization r = 1
    · have hrs : r ∈ S := Finset.mem_filter.mpr ⟨hrf, htwo, hone⟩
      have bad := max_not_dvd_shift hne (fun x h => ⟨Nat.prime_of_mem_primeFactors
        (Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.1⟩)
      exact False.elim (bad ((show m ∣ 1 + r by simpa [hone] using hdv).trans
        (Finset.dvd_prod_of_mem (fun x => 1 + x) hrs)))
    have hrr : r ∈ n.primeFactors.filter (fun x => x ≠ 2 ∧ n.factorization x ≠ 1) :=
      Finset.mem_filter.mpr ⟨hrf, htwo, hone⟩
    rw [hr, Finset.mem_singleton] at hrr
    subst r
    exact (hB n q hn hs hr ha hq ho hk hx hy hv (by omega) m hmem hmax hdv).trans
      (Nat.pow_le_pow_right hq.pos (le_max_right _ _))
  have hpow := Nat.le_of_dvd (Nat.succ_pos p) (Nat.ordProj_dvd (p + 1) q)
  change q ^ (p + 1).factorization q ≤ p + 1 at hpow
  exact (min_le_right _ _).trans ((Nat.pow_le_pow_iff_right hq.one_lt).mp
    (hpow.trans ((Nat.succ_le_succ (hmax p hp)).trans hbound)))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R2_H1_R1

import OMAStatements.S_mo_192274
import Mathlib

-- Problem: mo-192274
-- Upstream: https://mathoverflow.net/questions/192274
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux192274

def f (k : ℕ) : ℕ := ∑ p ∈ k.primeFactors, p ^ k.factorization p

lemma sum_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (g : ι → ℕ) (h : ∀ i ∈ s, 2 ≤ g i) :
    ∑ i ∈ s, g i ≤ ∏ i ∈ s, g i ∧ (∑ i ∈ s, g i = 0 ∨ 2 ≤ ∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    obtain ⟨h2, h4⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h3 : 1 ≤ ∏ i ∈ s, g i := Finset.one_le_prod' (fun i hi => by
      have := h i (Finset.mem_insert_of_mem hi); omega)
    refine ⟨?_, Or.inr (by nlinarith)⟩
    rcases h4 with h4 | h4
    · rw [h4]; nlinarith
    · nlinarith

lemma f_le (a : ℕ) (ha : a ≠ 0) : f a ≤ a := by
  have h := And.left <| sum_le_prod a.primeFactors (fun p => p ^ a.factorization p) (fun p hp => by
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hpos : 0 < a.factorization p := hp'.factorization_pos_of_dvd ha (Nat.dvd_of_mem_primeFactors hp)
    calc 2 ≤ p := hp'.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ _ := Nat.pow_le_pow_right hp'.pos hpos)
  have h2 : ∏ p ∈ a.primeFactors, p ^ a.factorization p = a := by
    have := Nat.prod_factorization_pow_eq_self ha
    rwa [Finsupp.prod, Nat.support_factorization] at this
  rw [h2] at h
  unfold f
  omega

lemma f_lcm (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) : f (Nat.lcm a b) ≤ f a + f b := by
  unfold f
  have hpf : (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors :=
    by rw [← Nat.support_factorization, Nat.factorization_lcm ha hb, Finsupp.support_sup,
      Nat.support_factorization, Nat.support_factorization]
  rw [hpf, Nat.factorization_lcm ha hb]
  calc ∑ p ∈ a.primeFactors ∪ b.primeFactors, p ^ (a.factorization ⊔ b.factorization) p
      ≤ ∑ p ∈ a.primeFactors ∪ b.primeFactors,
          ((if p ∈ a.primeFactors then p ^ a.factorization p else 0) +
           (if p ∈ b.primeFactors then p ^ b.factorization p else 0)) := by
        apply Finset.sum_le_sum
        intro p hp
        have hpp : p.Prime := by
          rcases Finset.mem_union.mp hp with h | h <;> exact Nat.prime_of_mem_primeFactors h
        have hsup : (a.factorization ⊔ b.factorization) p = max (a.factorization p) (b.factorization p) := rfl
        rw [hsup]
        have hA : p ∉ a.primeFactors → a.factorization p = 0 := fun h => by
          rw [← Nat.support_factorization] at h
          exact Finsupp.notMem_support_iff.mp h
        have hB : p ∉ b.primeFactors → b.factorization p = 0 := fun h => by
          rw [← Nat.support_factorization] at h
          exact Finsupp.notMem_support_iff.mp h
        by_cases h1 : p ∈ a.primeFactors <;> by_cases h2 : p ∈ b.primeFactors
        · simp only [h1, h2, if_true]
          rcases le_total (a.factorization p) (b.factorization p) with h | h
          · rw [max_eq_right h]; omega
          · rw [max_eq_left h]; omega
        · simp [h1, h2, hB h2]
        · simp [h1, h2, hA h1]
        · exact absurd hp (by simp [Finset.mem_union, h1, h2])
    _ = _ := by
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_ite_mem, Finset.union_inter_cancel_left]
        · rw [Finset.sum_ite_mem, Finset.union_inter_cancel_right]

lemma f_multiset (m : Multiset ℕ) (h : ∀ a ∈ m, a ≠ 0) : f m.lcm ≤ m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp [f]
  | cons a s ih =>
    rw [Multiset.lcm_cons, Multiset.sum_cons]
    have ha := h a (Multiset.mem_cons_self a s)
    have hs : ∀ b ∈ s, b ≠ 0 := fun b hb => h b (Multiset.mem_cons_of_mem hb)
    have hl : s.lcm ≠ 0 := by
      rw [Ne, Multiset.lcm_eq_zero_iff]
      exact fun h0 => hs 0 h0 rfl
    have := f_lcm a s.lcm ha hl
    have := f_le a ha
    have := ih hs
    change f (Nat.lcm a s.lcm) ≤ _
    omega

end OMA.Aux192274

open OMA.Aux192274 in
theorem OMA.solution : type_of% @OMA.S_mo_192274.main := by
  intro n k
  constructor
  · rintro ⟨σ, rfl⟩
    refine ⟨orderOf_pos σ, ?_⟩
    rw [← Equiv.Perm.lcm_cycleType]
    have h1 := f_multiset σ.cycleType (fun a ha => by
      have := Equiv.Perm.two_le_of_mem_cycleType ha; omega)
    have h2 := Equiv.Perm.sum_cycleType_le σ
    simp only [Fintype.card_fin] at h2
    exact h1.trans h2
  · rintro ⟨hk, hsum⟩
    have hk0 : k ≠ 0 := hk.ne'
    set m : Multiset ℕ := k.primeFactors.val.map (fun p => p ^ k.factorization p) with hm
    have hex : ∃ σ : Equiv.Perm (Fin n), σ.cycleType = m := by
      rw [Equiv.Perm.exists_with_cycleType_iff]
      refine ⟨by simpa [hm] using hsum, ?_⟩
      intro a ha
      rw [hm, Multiset.mem_map] at ha
      obtain ⟨p, hp, rfl⟩ := ha
      have hp : p ∈ k.primeFactors := hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hpos : 0 < k.factorization p :=
        hp'.factorization_pos_of_dvd hk0 (Nat.dvd_of_mem_primeFactors hp)
      calc 2 ≤ p := hp'.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ _ := Nat.pow_le_pow_right hp'.pos hpos
    obtain ⟨σ, hσ⟩ := hex
    refine ⟨σ, ?_⟩
    rw [← Equiv.Perm.lcm_cycleType, hσ]
    apply Nat.dvd_antisymm
    · apply Multiset.lcm_dvd.mpr
      intro a ha
      rw [hm, Multiset.mem_map] at ha
      obtain ⟨p, hp, rfl⟩ := ha
      exact Nat.ordProj_dvd k p
    · have h2 : ∏ p ∈ k.primeFactors, p ^ k.factorization p = k := by
        have := Nat.prod_factorization_pow_eq_self hk0
        rwa [Finsupp.prod, Nat.support_factorization] at this
      conv_lhs => rw [← h2]
      apply Finset.prod_dvd_of_isRelPrime
      · intro p hp q hq hpq
        exact Nat.coprime_iff_isRelPrime.mp <| Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hp)
          (Nat.prime_of_mem_primeFactors hq) hpq
      · intro p hp
        apply Multiset.dvd_lcm
        rw [hm, Multiset.mem_map]
        exact ⟨p, hp, rfl⟩

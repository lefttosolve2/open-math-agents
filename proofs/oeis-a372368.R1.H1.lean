import OMAReductions.R_oeis_a372368_R1

open OMA.S_oeis_a372368

namespace A9A372368

theorem len (k : ℕ) : (seqList k).length = k + 1 := by
  induction k with
  | zero => simp [seqList]
  | succ k ih => simp [seqList, ih]

theorem gpf_ge (x : ℕ) (h : ¬ IsPrimorial (rad x)) : 3 ≤ gpf x := by
  by_contra hlt
  rw [not_le] at hlt
  apply h
  by_cases he : x.primeFactors = ∅
  · refine ⟨0, ?_⟩
    simp [rad, he]
  · have hsub : x.primeFactors = {2} := by
      ext p
      simp only [Finset.mem_singleton]
      constructor
      · intro hp
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hle : p ≤ gpf x := le_csSup (Finset.bddAbove _) (Finset.mem_coe.2 hp)
        have := hpp.two_le
        omega
      · rintro rfl
        obtain ⟨q, hq⟩ := Finset.nonempty_of_ne_empty he
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
        have hle : q ≤ gpf x := le_csSup (Finset.bddAbove _) (Finset.mem_coe.2 hq)
        have := hqp.two_le
        have hq2 : q = 2 := by omega
        rw [← hq2]
        exact hq
    refine ⟨2, ?_⟩
    rw [rad, hsub]
    simp

theorem primeBelow_ge (g : ℕ) (hg : 3 ≤ g) : 2 ≤ primeBelow g := by
  unfold primeBelow
  exact le_csSup ⟨g, fun p hp => le_of_lt hp.2⟩ ⟨Nat.prime_two, by omega⟩

theorem pos : ∀ k, ∀ x ∈ seqList k, 1 ≤ x
  | 0 => by simp [seqList]
  | k + 1 => by
    have ih := pos k
    intro x hx
    simp only [seqList, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact ih x hx
    · split
      · have hne : {p : ℕ | Nat.Prime p ∧ p ∉ seqList k}.Nonempty := by
          obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes ((seqList k).sum + 1)
          refine ⟨p, hp2, fun hm => ?_⟩
          have := List.le_sum_of_mem hm
          omega
        have h2 : Nat.Prime (sInf {p : ℕ | Nat.Prime p ∧ p ∉ seqList k}) ∧
            sInf {p : ℕ | Nat.Prime p ∧ p ∉ seqList k} ∉ seqList k := Nat.sInf_mem hne
        have := h2.1.two_le
        omega
      · rename_i hprim
        have hq := primeBelow_ge _ (gpf_ge _ hprim)
        have hne : {m : ℕ | 0 < m ∧
            primeBelow (gpf ((seqList k).getD ((seqList k).length - 1) 0)) ∣ m ∧
            m ∉ seqList k}.Nonempty := by
          refine ⟨primeBelow (gpf ((seqList k).getD ((seqList k).length - 1) 0)) *
            ((seqList k).sum + 1), Nat.mul_pos (by omega) (by omega), dvd_mul_right _ _,
            fun hm => ?_⟩
          have h4 := List.le_sum_of_mem hm
          have h3 := Nat.mul_le_mul_right ((seqList k).sum + 1) hq
          have h5 := h3.trans h4
          omega
        have h2 := (Nat.sInf_mem hne).1
        omega

end A9A372368

theorem OMA.solution : OMA.R_oeis_a372368_R1.H1 := by
  intro n hn
  unfold a
  have hl := A9A372368.len n
  have hlt : n - 1 < (seqList n).length := by omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  exact A9A372368.pos n _ (List.getElem_mem hlt)

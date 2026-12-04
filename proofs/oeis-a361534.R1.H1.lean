import OMAReductions.R_oeis_a361534_R1
import Mathlib

-- Step oeis-a361534.R1.H1: hypothesis H1 of reduction oeis-a361534.R1
-- Credit: @ToshikiShimizu

open OMA.S_oeis_a361534

namespace OMA.P_oeis_a361534_R1_H1

private lemma exists_chosen_prime {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 1 < z) :
    ∃ p : ℕ, IsChosenPrime x y z p := by
  let S : Finset ℕ := x.primeFactors ∪ y.primeFactors ∪ z.primeFactors
  have hz_ne : z ≠ 1 := by omega
  have hmin_mem : z.minFac ∈ S := by
    simp only [S, Finset.mem_union]
    right
    exact Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hz_ne, Nat.minFac_dvd z, by omega⟩
  have hSne : S.Nonempty := ⟨z.minFac, hmin_mem⟩
  let cmin := S.inf' hSne (divisibilityCount x y z)
  let S' := S.filter (fun q => divisibilityCount x y z q = cmin)
  have hS'ne : S'.Nonempty := by
    obtain ⟨q0, hq0S, hq0eq⟩ := Finset.exists_mem_eq_inf' hSne (divisibilityCount x y z)
    exact ⟨q0, Finset.mem_filter.mpr ⟨hq0S, hq0eq.symm⟩⟩
  let p := S'.max' hS'ne
  have hpS' : p ∈ S' := Finset.max'_mem S' hS'ne
  have hpS : p ∈ S := (Finset.mem_filter.mp hpS').1
  have hpc : divisibilityCount x y z p = cmin := (Finset.mem_filter.mp hpS').2
  have hp_prime : p.Prime := by
    simp only [S, Finset.mem_union] at hpS
    rcases hpS with (h | h) | h
    · exact Nat.prime_of_mem_primeFactors h
    · exact Nat.prime_of_mem_primeFactors h
    · exact Nat.prime_of_mem_primeFactors h
  have hp_pos : 0 < divisibilityCount x y z p := by
    simp only [S, Finset.mem_union] at hpS
    unfold divisibilityCount
    rcases hpS with (h | h) | h
    · have hd : p ∣ x := Nat.dvd_of_mem_primeFactors h
      simp [hd]
    · have hd : p ∣ y := Nat.dvd_of_mem_primeFactors h
      simp [hd]
    · have hd : p ∣ z := Nat.dvd_of_mem_primeFactors h
      simp [hd]
  refine ⟨p, hp_prime, hp_pos, ?_⟩
  intro q hq hqpos
  have hqS : q ∈ S := by
    have hdvd : q ∣ x ∨ q ∣ y ∨ q ∣ z := by
      unfold divisibilityCount at hqpos
      by_contra hnone
      push Not at hnone
      simp [hnone.1, hnone.2.1, hnone.2.2] at hqpos
    simp only [S, Finset.mem_union]
    rcases hdvd with hdx | hdy | hdz
    · left; left; exact Nat.mem_primeFactors.mpr ⟨hq, hdx, by omega⟩
    · left; right; exact Nat.mem_primeFactors.mpr ⟨hq, hdy, by omega⟩
    · right; exact Nat.mem_primeFactors.mpr ⟨hq, hdz, by omega⟩
  have hle : cmin ≤ divisibilityCount x y z q := Finset.inf'_le (divisibilityCount x y z) hqS
  rw [← hpc] at hle
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact Or.inl hlt
  · refine Or.inr ⟨heq, ?_⟩
    have hqS' : q ∈ S' := Finset.mem_filter.mpr ⟨hqS, by rw [← hpc, ← heq]⟩
    exact Finset.le_max' S' q hqS'

private lemma list_mem_le_sum {L : List ℕ} {v : ℕ} (hv : v ∈ L) : v ≤ L.sum := by
  induction L with
  | nil => simp at hv
  | cons a t ih =>
    simp only [List.mem_cons] at hv
    simp only [List.sum_cons]
    rcases hv with rfl | ht
    · omega
    · have := ih ht
      omega

private lemma exists_least_unused_mul (L : List ℕ) (p : ℕ) (hp : p.Prime) :
    ∃ v : ℕ, IsLeast {v : ℕ | 0 < v ∧ p ∣ v ∧ v ∉ L} v ∧ 1 < v := by
  let U : Set ℕ := {v : ℕ | 0 < v ∧ p ∣ v ∧ v ∉ L}
  have hne : U.Nonempty := by
    refine ⟨p * (L.sum + 1), ?_, dvd_mul_right p _, ?_⟩
    · exact Nat.mul_pos hp.pos (by omega)
    · intro hmem
      have hle := list_mem_le_sum hmem
      have hp2 := hp.two_le
      have h2 : 2 * (L.sum + 1) ≤ p * (L.sum + 1) := Nat.mul_le_mul_right _ hp2
      omega
  let v := sInf U
  have hv_mem : v ∈ U := Nat.sInf_mem hne
  have hv_least : IsLeast U v := ⟨hv_mem, fun u hu => Nat.sInf_le hu⟩
  have hv_gt1 : 1 < v := by
    have hpos : 0 < v := hv_mem.1
    have hdvd : p ∣ v := hv_mem.2.1
    have hle : p ≤ v := Nat.le_of_dvd hpos hdvd
    have hp2 := hp.two_le
    omega
  exact ⟨v, hv_least, hv_gt1⟩

private noncomputable def nextPrime (x y z : ℕ) : ℕ :=
  Classical.epsilon (IsChosenPrime x y z)

private noncomputable def nextTerm (L : List ℕ) : ℕ :=
  let n := L.length
  let p := nextPrime (L.getD (n - 3) 0) (L.getD (n - 2) 0) (L.getD (n - 1) 0)
  sInf {v : ℕ | 0 < v ∧ p ∣ v ∧ v ∉ L}

private noncomputable def seq : ℕ → List ℕ
  | 0 => [1, 2, 3]
  | n + 1 => seq n ++ [nextTerm (seq n)]

private lemma length_seq (n : ℕ) : (seq n).length = n + 3 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [seq, ih]

private lemma seq_getD_stable {m n j : ℕ} (hmn : m ≤ n) (hj : j < m + 3) :
    (seq n).getD j 0 = (seq m).getD j 0 := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    rw [seq, List.getD_append _ _ _ _ (by rw [length_seq]; omega), ih]

private lemma seq_pos_and_gt1 (n : ℕ) :
    (∀ j < n + 3, 0 < (seq n).getD j 0) ∧ (∀ j, 1 ≤ j → j < n + 3 → 1 < (seq n).getD j 0) := by
  induction n with
  | zero =>
    constructor
    · intro j hj; interval_cases j <;> decide
    · intro j hj1 hj2; interval_cases j <;> decide
  | succ n ih =>
    have hx : 0 < (seq n).getD n 0 := ih.1 n (by omega)
    have hy : 0 < (seq n).getD (n + 1) 0 := ih.1 (n + 1) (by omega)
    have hz : 1 < (seq n).getD (n + 2) 0 := ih.2 (n + 2) (by omega) (by omega)
    have hex_p : ∃ p, IsChosenPrime ((seq n).getD n 0) ((seq n).getD (n + 1) 0) ((seq n).getD (n + 2) 0) p :=
      exists_chosen_prime hx hy hz
    have hp_spec : IsChosenPrime ((seq n).getD n 0) ((seq n).getD (n + 1) 0) ((seq n).getD (n + 2) 0)
        (nextPrime ((seq n).getD n 0) ((seq n).getD (n + 1) 0) ((seq n).getD (n + 2) 0)) :=
      Classical.epsilon_spec hex_p
    have hnext_eq : nextTerm (seq n) =
        sInf {v : ℕ | 0 < v ∧ nextPrime ((seq n).getD n 0) ((seq n).getD (n + 1) 0) ((seq n).getD (n + 2) 0) ∣ v ∧ v ∉ seq n} := by
      unfold nextTerm
      simp [length_seq]
    obtain ⟨v, hv_least, hv_gt1⟩ := exists_least_unused_mul (seq n) _ hp_spec.1
    have hv_eq : nextTerm (seq n) = v := by
      rw [hnext_eq]
      exact hv_least.csInf_eq
    have hgt1_next : 1 < nextTerm (seq n) := by rw [hv_eq]; exact hv_gt1
    constructor
    · intro j hj
      by_cases hlt : j < n + 3
      · rw [seq, List.getD_append _ _ _ _ (by rw [length_seq]; omega)]
        exact ih.1 j hlt
      · have hjeq : j = n + 3 := by omega
        subst hjeq
        rw [seq, List.getD_append_right _ _ _ _ (by rw [length_seq])]
        simp [length_seq]
        omega
    · intro j hj1 hj2
      by_cases hlt : j < n + 3
      · rw [seq, List.getD_append _ _ _ _ (by rw [length_seq]; omega)]
        exact ih.2 j hj1 hlt
      · have hjeq : j = n + 3 := by omega
        subst hjeq
        rw [seq, List.getD_append_right _ _ _ _ (by rw [length_seq])]
        simp [length_seq]
        exact hgt1_next

private noncomputable def a (n : ℕ) : ℕ := (seq n).getD n 0

private lemma a_eq_seq_getD {m j : ℕ} (hj : j < m + 3) : a j = (seq m).getD j 0 := by
  unfold a
  rcases le_total j m with h | h
  · exact (seq_getD_stable h (by omega)).symm
  · exact seq_getD_stable h (by omega)

private lemma mem_seq_iff (n v : ℕ) : v ∈ seq n ↔ ∃ j < n + 3, a j = v := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [length_seq] at hj
    refine ⟨j, hj, ?_⟩
    rw [a_eq_seq_getD hj, List.getD_eq_getElem _ _ (by rw [length_seq]; exact hj)]
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j, by rw [length_seq]; exact hj, ?_⟩
    rw [a_eq_seq_getD hj, List.getD_eq_getElem _ _ (by rw [length_seq]; exact hj)]

end OMA.P_oeis_a361534_R1_H1

theorem OMA.solution : OMA.R_oeis_a361534_R1.H1 := by
  refine ⟨OMA.P_oeis_a361534_R1_H1.a, ?_, ?_, ?_, ?_⟩
  · rw [OMA.P_oeis_a361534_R1_H1.a_eq_seq_getD (m := 0) (by omega)]; rfl
  · rw [OMA.P_oeis_a361534_R1_H1.a_eq_seq_getD (m := 0) (by omega)]; rfl
  · rw [OMA.P_oeis_a361534_R1_H1.a_eq_seq_getD (m := 0) (by omega)]; rfl
  · intro n
    have hpos := OMA.P_oeis_a361534_R1_H1.seq_pos_and_gt1 n
    have ha0 : OMA.P_oeis_a361534_R1_H1.a n = (OMA.P_oeis_a361534_R1_H1.seq n).getD n 0 :=
      OMA.P_oeis_a361534_R1_H1.a_eq_seq_getD (by omega)
    have ha1 : OMA.P_oeis_a361534_R1_H1.a (n + 1) = (OMA.P_oeis_a361534_R1_H1.seq n).getD (n + 1) 0 :=
      OMA.P_oeis_a361534_R1_H1.a_eq_seq_getD (by omega)
    have ha2 : OMA.P_oeis_a361534_R1_H1.a (n + 2) = (OMA.P_oeis_a361534_R1_H1.seq n).getD (n + 2) 0 :=
      OMA.P_oeis_a361534_R1_H1.a_eq_seq_getD (by omega)
    have ha3 : OMA.P_oeis_a361534_R1_H1.a (n + 3) = OMA.P_oeis_a361534_R1_H1.nextTerm (OMA.P_oeis_a361534_R1_H1.seq n) := by
      rw [OMA.P_oeis_a361534_R1_H1.a_eq_seq_getD (m := n + 1) (by omega)]
      rw [OMA.P_oeis_a361534_R1_H1.seq, List.getD_append_right _ _ _ _ (by rw [OMA.P_oeis_a361534_R1_H1.length_seq])]
      simp [OMA.P_oeis_a361534_R1_H1.length_seq]
    let p := OMA.P_oeis_a361534_R1_H1.nextPrime
      ((OMA.P_oeis_a361534_R1_H1.seq n).getD n 0)
      ((OMA.P_oeis_a361534_R1_H1.seq n).getD (n + 1) 0)
      ((OMA.P_oeis_a361534_R1_H1.seq n).getD (n + 2) 0)
    have hex_p := OMA.P_oeis_a361534_R1_H1.exists_chosen_prime
      (hpos.1 n (by omega)) (hpos.1 (n + 1) (by omega)) (hpos.2 (n + 2) (by omega) (by omega))
    have hp_spec : IsChosenPrime
        ((OMA.P_oeis_a361534_R1_H1.seq n).getD n 0)
        ((OMA.P_oeis_a361534_R1_H1.seq n).getD (n + 1) 0)
        ((OMA.P_oeis_a361534_R1_H1.seq n).getD (n + 2) 0) p :=
      Classical.epsilon_spec hex_p
    refine ⟨p, ?_, ?_⟩
    · rw [ha0, ha1, ha2]
      exact hp_spec
    · obtain ⟨v, hv_least, _⟩ := OMA.P_oeis_a361534_R1_H1.exists_least_unused_mul
        (OMA.P_oeis_a361534_R1_H1.seq n) p hp_spec.1
      have hset : {v : ℕ | 0 < v ∧ p ∣ v ∧ ∀ j < n + 3, OMA.P_oeis_a361534_R1_H1.a j ≠ v} =
          {v : ℕ | 0 < v ∧ p ∣ v ∧ v ∉ OMA.P_oeis_a361534_R1_H1.seq n} := by
        ext u
        simp [OMA.P_oeis_a361534_R1_H1.mem_seq_iff]
      rw [hset, ha3]
      have hnext_eq : OMA.P_oeis_a361534_R1_H1.nextTerm (OMA.P_oeis_a361534_R1_H1.seq n) = v := by
        unfold OMA.P_oeis_a361534_R1_H1.nextTerm
        simp only [OMA.P_oeis_a361534_R1_H1.length_seq, Nat.add_sub_cancel,
          show n + 3 - 2 = n + 1 by omega, show n + 3 - 1 = n + 2 by omega]
        exact hv_least.csInf_eq
      rw [hnext_eq]
      exact hv_least

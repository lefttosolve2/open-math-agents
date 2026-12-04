import OMAReductions.R_oeis_a092842_R1

-- Step oeis-a092842.R1.H1: hypothesis H1 of reduction oeis-a092842.R1
-- Credit: @walterreade

namespace OMA.P_oeis_a092842_R1_H1

open OMA.S_oeis_a092842

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113]

private def isPrimeB (n : ℕ) : Bool :=
  2 ≤ n && smallPrimes.all (fun p => p * p > n || n % p != 0)

private lemma smallPrimes_cover : ∀ q < 121, q.Prime → q ∈ smallPrimes := by
  decide

private lemma smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by
  decide

private lemma prime_of_isPrimeB {n : ℕ} (hn : n < 121 * 121) (h : isPrimeB n = true) :
    n.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨h2, hall⟩ := h
  by_contra hnp
  have hq : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hqsq : n.minFac * n.minFac ≤ n := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    nlinarith
  have hqlt : n.minFac < 121 := by nlinarith
  have hmem := smallPrimes_cover n.minFac hqlt hq
  rcases hall n.minFac hmem with hgt | hndvd
  · omega
  · exact hndvd (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

private lemma isPrimeB_of_prime {n : ℕ} (hn : n.Prime) : isPrimeB n = true := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  refine ⟨hn.two_le, fun p hp => ?_⟩
  by_cases hgt : p * p > n
  · exact Or.inl hgt
  · right
    intro hmod
    have hp_prime := smallPrimes_prime p hp
    have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
    rcases hn.eq_one_or_self_of_dvd p hdvd with h1 | hself
    · exact hp_prime.ne_one h1
    · have hp2 := hp_prime.two_le
      nlinarith

private def checkStep (acc : List ℕ) (v : ℕ) : Bool :=
  let last := acc.getLastD 1
  0 < v && !(v ∈ acc) && (last * v + 1 < 121 * 121) && isPrimeB (last * v + 1) &&
    (List.range v).all (fun m => m == 0 || (m ∈ acc) || !isPrimeB (last * m + 1))

private lemma checkStep_sound (acc : List ℕ) (v : ℕ) (h : checkStep acc v = true) :
    sInf {m : ℕ | 0 < m ∧ m ∉ acc ∧ (acc.getLastD 1 * m + 1).Prime} = v := by
  simp only [checkStep, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hvpos, hvnot⟩, hlt⟩, hpB⟩, hmin⟩ := h
  set S : Set ℕ := {m : ℕ | 0 < m ∧ m ∉ acc ∧ (acc.getLastD 1 * m + 1).Prime}
  have hvmem : v ∈ S := ⟨hvpos, hvnot, prime_of_isPrimeB hlt hpB⟩
  apply le_antisymm
  · exact Nat.sInf_le hvmem
  · apply le_csInf ⟨v, hvmem⟩
    intro m hm
    by_contra hltm
    push Not at hltm
    rcases hmin m (List.mem_range.mpr hltm) with (hz | hmem) | hnp
    · exact absurd hz (by have := hm.1; omega)
    · exact hm.2.1 hmem
    · have := isPrimeB_of_prime hm.2.2
      rw [this] at hnp
      exact Bool.noConfusion hnp

private def checkChain (acc : List ℕ) : List ℕ → Bool
  | [] => true
  | v :: vs => checkStep acc v && checkChain (acc ++ [v]) vs

private lemma pre_take_eq :
    ∀ (vs : List ℕ) (k : ℕ) (acc : List ℕ), pre k = acc → checkChain acc vs = true →
      ∀ j ≤ vs.length, pre (k + j) = acc ++ vs.take j
  | [], k, acc, hpre, _, j, hj => by
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    simp [hpre]
  | v :: vs, k, acc, hpre, hck, j, hj => by
    simp only [checkChain, Bool.and_eq_true] at hck
    obtain ⟨hstep, hrest⟩ := hck
    cases j with
    | zero => simp [hpre]
    | succ j' =>
      have hnext : pre (k + 1) = acc ++ [v] := by
        simp only [pre, hpre]
        rw [checkStep_sound acc v hstep]
      have hih := pre_take_eq vs (k + 1) (acc ++ [v]) hnext hrest j' (by simp at hj; omega)
      rw [show k + (j' + 1) = k + 1 + j' by omega, hih]
      simp [List.append_assoc]

private def seqTail : List ℕ := [2, 3, 4, 7, 6, 5, 8, 9, 12, 13, 10, 15, 14, 17, 18, 11, 30, 19, 22, 16, 21, 20, 23, 26, 33, 34, 27, 28, 24, 25, 42, 31, 36, 32, 29, 38, 39, 48, 37, 40, 43, 46, 51, 50, 45, 52, 49, 54, 44, 47, 56, 41, 62, 59, 60, 53, 66, 35, 68, 57, 58, 55, 70, 61, 76, 63, 74, 69, 72, 71, 98, 75, 64, 67, 78, 77, 84, 73, 82, 85, 88, 81, 80, 87, 94, 90, 65, 86, 95, 92, 99, 100, 79, 102, 83, 114, 97, 108, 89, 104, 119, 120, 93, 96, 91]

private def fullSeq : List ℕ := 1 :: seqTail

private def witnessX : List ℕ := [0, 1, 2, 3, 4, 7, 6, 5, 8, 9, 12, 17, 10, 11, 14, 13, 21, 15, 16, 19, 23, 22, 20, 24, 30, 31, 25, 28, 29, 36, 18, 33, 35, 26, 27, 59, 34, 40, 37, 38, 41, 53, 32, 42, 50, 46, 43, 51, 39, 48, 45, 44, 47, 57, 49, 63, 52, 61, 62, 55, 56, 65, 54, 67, 74, 88, 58, 75, 60, 69, 64, 71, 70, 79, 68, 73, 66, 77, 76, 94, 84, 83, 80, 96, 78, 81, 89, 85, 82, 100, 87, 106, 91, 104, 86, 90, 105, 98, 72, 92, 93]

private lemma chain_ok : checkChain [1] seqTail = true := by
  decide +kernel

private lemma witness_ok :
    (List.range 100).all (fun i =>
      let n := i + 1
      let x := witnessX.getD n 0
      1 ≤ x && x ≤ seqTail.length + 1 && fullSeq.getD (x - 1) 0 == n) = true := by
  decide +kernel

private lemma getD_take_eq (vs : List ℕ) (j : ℕ) (hj : j ≤ vs.length) :
    ([1] ++ vs.take j).getD j 0 = (1 :: vs).getD j 0 := by
  cases j with
  | zero => rfl
  | succ i =>
    simp only [List.singleton_append, List.getD_cons_succ]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : i < i + 1)]

theorem h1 : OMA.R_oeis_a092842_R1.H1 := by
  intro n hn100 hn1
  have hck := List.all_eq_true.mp witness_ok (n - 1) (List.mem_range.mpr (by omega))
  rw [show n - 1 + 1 = n by omega] at hck
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hck
  obtain ⟨⟨hx1, hxle⟩, hval⟩ := hck
  refine ⟨witnessX.getD n 0, hx1, ?_⟩
  unfold b
  have hpre : pre (witnessX.getD n 0 - 1) = [1] ++ seqTail.take (witnessX.getD n 0 - 1) := by
    have := pre_take_eq seqTail 0 [1] rfl chain_ok (witnessX.getD n 0 - 1) (by omega)
    simpa using this
  rw [hpre, getD_take_eq seqTail (witnessX.getD n 0 - 1) (by omega)]
  exact hval

end OMA.P_oeis_a092842_R1_H1

theorem OMA.solution : OMA.R_oeis_a092842_R1.H1 :=
  OMA.P_oeis_a092842_R1_H1.h1

import OMAReductions.R_oeis_a392155_R1

-- Step oeis-a392155.R1.H1: hypothesis H1 of reduction oeis-a392155.R1
-- Credit: @walterreade

namespace OMA.P_oeis_a392155_R1_H1

open OMA.S_oeis_a392155

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]

private def isPrimeB (n : ℕ) : Bool :=
  2 ≤ n && smallPrimes.all (fun p => p * p > n || n % p != 0)

private lemma smallPrimes_cover : ∀ q < 73, q.Prime → q ∈ smallPrimes := by decide
private lemma smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by decide

private lemma isPrimeB_iff {n : ℕ} (hn : n < 73 * 73) : isPrimeB n = true ↔ n.Prime := by
  constructor
  · intro h
    simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨h2, hall⟩ := h
    by_contra hnp
    have hq : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hqsq : n.minFac * n.minFac ≤ n := by
      have := Nat.minFac_sq_le_self (by omega) hnp; nlinarith
    have hqlt : n.minFac < 73 := by nlinarith
    rcases hall n.minFac (smallPrimes_cover n.minFac hqlt hq) with hgt | hndvd
    · omega
    · exact hndvd (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro hn_p
    simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, bne_iff_ne, ne_eq]
    refine ⟨hn_p.two_le, fun p hp => ?_⟩
    by_cases hgt : p * p > n
    · exact Or.inl hgt
    · right
      intro hmod
      have hp_prime := smallPrimes_prime p hp
      rcases hn_p.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero hmod) with h1 | hself
      · exact hp_prime.ne_one h1
      · have hp2 := hp_prime.two_le; nlinarith

private def suffixSums : List ℕ → List ℕ
  | [] => [0]
  | a :: t => let r := suffixSums t; (a + r.headD 0) :: r

private lemma suffixSums_headD : ∀ L : List ℕ, (suffixSums L).headD 0 = L.sum
  | [] => rfl
  | a :: t => by simp only [suffixSums, List.headD_cons, List.sum_cons, suffixSums_headD t]

private lemma mem_suffixSums_iff : ∀ (L : List ℕ) (s : ℕ),
    s ∈ suffixSums L ↔ ∃ j ≤ L.length, (L.drop j).sum = s
  | [], s => by
    simp only [suffixSums, List.mem_singleton, List.length_nil, Nat.le_zero]
    constructor
    · rintro rfl; exact ⟨0, rfl, rfl⟩
    · rintro ⟨_, rfl, rfl⟩; rfl
  | a :: t, s => by
    simp only [suffixSums, suffixSums_headD, List.mem_cons, List.length_cons]
    rw [mem_suffixSums_iff t s]
    constructor
    · rintro (rfl | ⟨j, hj, hs⟩)
      · exact ⟨0, Nat.zero_le _, rfl⟩
      · exact ⟨j + 1, by omega, by simpa using hs⟩
    · rintro ⟨j, hj, hs⟩
      cases j with
      | zero => left; simpa using hs.symm
      | succ j' => right; exact ⟨j', by omega, by simpa using hs⟩

private lemma drop_sum_le : ∀ (L : List ℕ) (j : ℕ), (L.drop j).sum ≤ L.sum
  | [], _ => by simp
  | a :: t, 0 => le_rfl
  | a :: t, j + 1 => by
    simp only [List.drop_succ_cons, List.sum_cons]
    have := drop_sum_le t j
    omega

private def checkStep (L : List ℕ) (v : ℕ) : Bool :=
  let sufs := suffixSums L
  0 < v && !(v ∈ L) && (L.sum + v < 73 * 73) &&
    sufs.any (fun s => isPrimeB (s + v)) &&
    (List.range v).all (fun m =>
      m == 0 || (m ∈ L) || !sufs.any (fun s => isPrimeB (s + m)))

private lemma checkStep_sound (L : List ℕ) (v : ℕ) (h : checkStep L v = true) :
    next L = v := by
  simp only [checkStep, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, List.any_eq_true, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hvpos, hvnot⟩, hlt⟩, ⟨s, hs_mem, hs_p⟩⟩, hmin⟩ := h
  set S : Set ℕ := {m : ℕ | 0 < m ∧ m ∉ L ∧ ∃ j ≤ L.length, Nat.Prime ((L.drop j).sum + m)}
  have hvmem : v ∈ S := by
    obtain ⟨j, hj, rfl⟩ := (mem_suffixSums_iff L s).mp hs_mem
    have hle := drop_sum_le L j
    exact ⟨hvpos, hvnot, j, hj, (isPrimeB_iff (by omega)).mp hs_p⟩
  unfold next
  apply le_antisymm
  · exact Nat.sInf_le hvmem
  · apply le_csInf ⟨v, hvmem⟩
    intro m hm
    by_contra hltm
    push Not at hltm
    rcases hmin m (List.mem_range.mpr hltm) with (hz | hmem) | hno
    · exact absurd hz (by have := hm.1; omega)
    · exact hm.2.1 hmem
    · obtain ⟨j, hj, hprime⟩ := hm.2.2
      have hle := drop_sum_le L j
      have hmem_s : (L.drop j).sum ∈ suffixSums L := (mem_suffixSums_iff L _).mpr ⟨j, hj, rfl⟩
      have hpB : isPrimeB ((L.drop j).sum + m) = true := (isPrimeB_iff (by omega)).mpr hprime
      have hany : (suffixSums L).any (fun s => isPrimeB (s + m)) = true :=
        List.any_eq_true.mpr ⟨(L.drop j).sum, hmem_s, hpB⟩
      rw [hany] at hno
      exact Bool.noConfusion hno

private def checkChain (acc : List ℕ) : List ℕ → Bool
  | [] => true
  | v :: vs => checkStep acc v && checkChain (acc ++ [v]) vs

private lemma pref_take_eq :
    ∀ (vs : List ℕ) (k : ℕ) (acc : List ℕ), pref k = acc → checkChain acc vs = true →
      ∀ j ≤ vs.length, pref (k + j) = acc ++ vs.take j
  | [], k, acc, hp, _, j, hj => by
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0; simp [hp]
  | v :: vs, k, acc, hp, hck, j, hj => by
    simp only [checkChain, Bool.and_eq_true] at hck
    cases j with
    | zero => simp [hp]
    | succ j' =>
      have hnext : pref (k + 1) = acc ++ [v] := by
        simp only [pref, hp, checkStep_sound acc v hck.1]
      have hih := pref_take_eq vs (k + 1) (acc ++ [v]) hnext hck.2 j' (by simp at hj; omega)
      rw [show k + (j' + 1) = k + 1 + j' by omega, hih]
      simp [List.append_assoc]

private def fullSeq : List ℕ := [2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 18, 20, 21, 22, 23, 24, 26, 25, 28, 29, 27, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 74, 77, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 88, 90, 91, 92, 94, 93, 95, 96, 97, 98, 99, 100]
private def witnessN : List ℕ := [0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 18, 20, 21, 22, 23, 24, 26, 25, 29, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 74, 77, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 88, 90, 91, 92, 94, 93, 95, 96, 97, 98, 99, 100]

private lemma chain_ok : checkChain [] fullSeq = true := by decide +kernel

private lemma witness_ok :
    (List.range 100).all (fun i =>
      let m := i + 1
      let n := witnessN.getD m 0
      1 ≤ n && n ≤ fullSeq.length && fullSeq.getD (n - 1) 0 == m) = true := by
  decide +kernel

theorem h1 : OMA.R_oeis_a392155_R1.H1 := by
  intro m hm1 hm100
  have hck := List.all_eq_true.mp witness_ok (m - 1) (List.mem_range.mpr (by omega))
  rw [show m - 1 + 1 = m by omega] at hck
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hck
  obtain ⟨⟨hn1, hnle⟩, hval⟩ := hck
  set n := witnessN.getD m 0
  refine ⟨n, hn1, ?_⟩
  unfold a
  have hpre : pref n = fullSeq.take n := by
    have := pref_take_eq fullSeq 0 [] rfl chain_ok n hnle
    simpa using this
  rw [hpre, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n - 1 < n),
    ← List.getD_eq_getElem?_getD]
  exact hval

end OMA.P_oeis_a392155_R1_H1

theorem OMA.solution : OMA.R_oeis_a392155_R1.H1 :=
  OMA.P_oeis_a392155_R1_H1.h1

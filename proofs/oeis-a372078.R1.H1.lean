import OMAReductions.R_oeis_a372078_R1

-- Step oeis-a372078.R1.H1: hypothesis H1 of reduction oeis-a372078.R1
-- Credit: @walterreade

namespace OMA.P_oeis_a372078_R1_H1

open OMA.S_oeis_a372078

private def checkStep (prev : ℕ) (rest : List ℕ) (v : ℕ) : Bool :=
  0 < v && !(v ∈ prev :: rest) && (Nat.gcd v prev == 1) &&
    rest.any (fun x => Nat.gcd v x != 1) &&
    (List.range v).all (fun m =>
      m == 0 || (m ∈ prev :: rest) || (Nat.gcd m prev != 1) ||
        rest.all (fun x => Nat.gcd m x == 1))

private lemma checkStep_sound (prev : ℕ) (rest : List ℕ) (v : ℕ)
    (h : checkStep prev rest v = true) :
    next (prev :: rest) = v := by
  simp only [checkStep, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, beq_iff_eq, List.any_eq_true, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨hvpos, hvnot⟩, hcop⟩, ⟨x, hx_mem, hxgcd⟩⟩, hmin⟩ := h
  set S : Set ℕ := {m : ℕ | 0 < m ∧ m ∉ (prev :: rest) ∧ Nat.Coprime m prev ∧
      ∃ x ∈ rest, ¬ Nat.Coprime m x}
  have hvmem : v ∈ S := ⟨hvpos, hvnot, hcop, x, hx_mem, hxgcd⟩
  unfold next
  apply le_antisymm
  · exact Nat.sInf_le hvmem
  · apply le_csInf ⟨v, hvmem⟩
    intro m hm
    by_contra hltm
    push Not at hltm
    rcases hmin m (List.mem_range.mpr hltm) with ((hz | hmem) | hncop) | hall
    · exact absurd hz (by have := hm.1; omega)
    · exact hm.2.1 hmem
    · exact hncop hm.2.2.1
    · obtain ⟨y, hy_mem, hy_ncop⟩ := hm.2.2.2
      exact hy_ncop (hall y hy_mem)

private def checkChain : List ℕ → List ℕ → Bool
  | _, [] => true
  | [], _ => false
  | prev :: rest, v :: vs => checkStep prev rest v && checkChain (v :: prev :: rest) vs

private lemma L_chain_eq :
    ∀ (vs : List ℕ) (k : ℕ) (acc : List ℕ), L k = acc → checkChain acc vs = true →
      ∀ j ≤ vs.length, L (k + j) = (vs.take j).reverse ++ acc
  | [], k, acc, hL, _, j, hj => by
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0; simp [hL]
  | v :: vs, k, [], _, hck, _, _ => by simp [checkChain] at hck
  | v :: vs, k, prev :: rest, hL, hck, j, hj => by
    simp only [checkChain, Bool.and_eq_true] at hck
    cases j with
    | zero => simp [hL]
    | succ j' =>
      have hnext : L (k + 1) = v :: prev :: rest := by
        simp only [L, hL, checkStep_sound prev rest v hck.1]
      have hih := L_chain_eq vs (k + 1) (v :: prev :: rest) hnext hck.2 j' (by simp at hj; omega)
      rw [show k + (j' + 1) = k + 1 + j' by omega, hih]
      simp [List.append_assoc]

private def stepSeq : List ℕ := [4, 9, 8, 15, 14, 5, 6, 7, 10, 21, 16, 25, 12, 35, 18, 49, 20, 27, 22, 39, 11, 13, 24, 55, 26, 33, 28, 45, 32, 51, 38, 17, 19, 30, 77, 34, 57, 40, 63, 44, 65, 36, 85, 42, 95, 46, 75, 23, 48, 91, 50, 69, 52, 81, 56, 87, 62, 29, 31, 54, 115, 58, 93, 64, 99, 68, 105, 74, 117, 37, 60, 119, 66, 125, 72, 121, 70, 111, 76, 123, 80, 41, 78, 133, 82, 129, 88, 43, 84, 143, 86, 135, 92, 141, 98, 47, 90, 161, 94, 145, 96, 155, 102, 169, 100, 147, 104, 153, 106, 165, 53, 108, 175, 114, 185, 112, 159, 110, 171, 116, 177, 122, 59, 61, 118, 183, 124, 187, 120, 203, 128, 189, 130, 201, 136, 67, 126, 205, 132, 215, 134, 195, 142, 207, 71, 138, 209, 140, 213, 146, 217, 73, 144, 221, 148, 219, 152, 225, 154, 235, 156, 245, 158, 231, 79, 150, 247, 160, 237, 164, 243, 166, 253, 83, 162, 259, 170, 249, 172, 255, 176, 261, 178, 265, 89, 168, 275, 174, 287, 180, 289, 182, 267, 184, 273, 188, 279, 190, 291, 196, 97, 186, 295, 192, 299, 194, 285, 202, 297, 101, 198, 301, 200, 303, 206, 305, 103, 204, 319, 208, 309, 212, 315, 214, 323, 107, 210, 341, 216, 325, 218, 321, 109, 220, 327, 224, 333, 226, 329, 113, 222, 335, 228, 343, 230, 339, 232, 345, 236, 351, 238, 355, 234, 361, 240, 371, 242, 357, 244, 363, 248, 365, 246, 377, 250, 369, 254, 375, 127, 252, 391, 256, 381, 260, 387, 262, 385, 131, 258, 395, 264, 403, 266, 393, 268, 399, 272, 405, 274, 407, 137, 270, 413, 276, 415, 278, 411, 139, 280, 417, 284, 423, 286, 425, 282, 427, 288, 437, 290, 429, 292, 435, 296, 441, 298, 445, 149, 294, 451, 300, 469, 302, 447, 151, 304, 453, 308, 459, 310, 471]
private def fullSeq : List ℕ := [1, 2, 3, 4, 9, 8, 15, 14, 5, 6, 7, 10, 21, 16, 25, 12, 35, 18, 49, 20, 27, 22, 39, 11, 13, 24, 55, 26, 33, 28, 45, 32, 51, 38, 17, 19, 30, 77, 34, 57, 40, 63, 44, 65, 36, 85, 42, 95, 46, 75, 23, 48, 91, 50, 69, 52, 81, 56, 87, 62, 29, 31, 54, 115, 58, 93, 64, 99, 68, 105, 74, 117, 37, 60, 119, 66, 125, 72, 121, 70, 111, 76, 123, 80, 41, 78, 133, 82, 129, 88, 43, 84, 143, 86, 135, 92, 141, 98, 47, 90, 161, 94, 145, 96, 155, 102, 169, 100, 147, 104, 153, 106, 165, 53, 108, 175, 114, 185, 112, 159, 110, 171, 116, 177, 122, 59, 61, 118, 183, 124, 187, 120, 203, 128, 189, 130, 201, 136, 67, 126, 205, 132, 215, 134, 195, 142, 207, 71, 138, 209, 140, 213, 146, 217, 73, 144, 221, 148, 219, 152, 225, 154, 235, 156, 245, 158, 231, 79, 150, 247, 160, 237, 164, 243, 166, 253, 83, 162, 259, 170, 249, 172, 255, 176, 261, 178, 265, 89, 168, 275, 174, 287, 180, 289, 182, 267, 184, 273, 188, 279, 190, 291, 196, 97, 186, 295, 192, 299, 194, 285, 202, 297, 101, 198, 301, 200, 303, 206, 305, 103, 204, 319, 208, 309, 212, 315, 214, 323, 107, 210, 341, 216, 325, 218, 321, 109, 220, 327, 224, 333, 226, 329, 113, 222, 335, 228, 343, 230, 339, 232, 345, 236, 351, 238, 355, 234, 361, 240, 371, 242, 357, 244, 363, 248, 365, 246, 377, 250, 369, 254, 375, 127, 252, 391, 256, 381, 260, 387, 262, 385, 131, 258, 395, 264, 403, 266, 393, 268, 399, 272, 405, 274, 407, 137, 270, 413, 276, 415, 278, 411, 139, 280, 417, 284, 423, 286, 425, 282, 427, 288, 437, 290, 429, 292, 435, 296, 441, 298, 445, 149, 294, 451, 300, 469, 302, 447, 151, 304, 453, 308, 459, 310, 471]
private def firstIdx : List ℕ := [0, 0, 2, 3, 0, 7, 0, 8, 0, 0, 0, 22, 0, 23, 0, 0, 0, 33, 0, 34, 0, 0, 0, 49, 0, 0, 0, 0, 0, 59, 0, 60, 0, 0, 0, 0, 0, 71, 0, 0, 0, 83, 0, 89, 0, 0, 0, 97, 0, 0, 0, 0, 0, 112, 0, 0, 0, 0, 0, 124, 0, 125, 0, 0, 0, 0, 0, 137, 0, 0, 0, 146, 0, 153, 0, 0, 0, 0, 0, 166, 0, 0, 0, 175, 0, 0, 0, 0, 0, 186, 0, 0, 0, 0, 0, 0, 0, 202, 0, 0, 0, 211, 0, 218, 0, 0, 0, 227, 0, 234, 0, 0, 0, 241, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 270, 0, 0, 0, 279, 0, 0, 0, 0, 0, 292, 0, 299, 0, 0, 0, 0, 0, 0, 0, 0, 0, 318, 0, 325, 0, 0, 0, 0, 0, 333]

private lemma stepSeq_len : stepSeq.length = 330 := by decide +kernel
private lemma fullSeq_len : fullSeq.length = 333 := by decide +kernel

private lemma chain_ok : checkChain [3, 2, 1] stepSeq = true := by decide +kernel

private lemma a_eq_fullSeq (n : ℕ) (hn1 : 1 ≤ n) (hnle : n ≤ 333) :
    a n = fullSeq.getD (n - 1) 0 := by
  unfold a
  by_cases hn3 : n ≤ 330
  · have hL : L n = (stepSeq.take n).reverse ++ [3, 2, 1] := by
      have := L_chain_eq stepSeq 0 [3, 2, 1] rfl chain_ok n (by
        have hlen : stepSeq.length = 330 := stepSeq_len
        omega)
      simpa using this
    rw [hL, List.reverse_append, List.reverse_reverse]
    change ([1, 2, 3] ++ stepSeq.take n).getD (n - 1) 0 = ([1, 2, 3] ++ stepSeq).getD (n - 1) 0
    have htake : [1, 2, 3] ++ stepSeq.take n = ([1, 2, 3] ++ stepSeq).take (3 + n) := by
      rw [List.take_append, List.take_of_length_le (by simp : [1, 2, 3].length ≤ 3 + n)]
      simp
    rw [htake]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n - 1 < 3 + n)]
  · have hlen : stepSeq.length = 330 := stepSeq_len
    have hL : L 330 = stepSeq.reverse ++ [3, 2, 1] := by
      have h1 := L_chain_eq stepSeq 0 [3, 2, 1] rfl chain_ok 330 (by omega)
      rw [zero_add, List.take_of_length_le (by omega)] at h1
      exact h1
    have hpref : ∀ m, 330 ≤ m →
        ∃ pre : List ℕ, L m = pre ++ L 330 := by
      intro m hm
      induction m with
      | zero => omega
      | succ k ih =>
        by_cases hk : k < 330
        · have : k + 1 = 330 := by omega
          rw [this]; exact ⟨[], rfl⟩
        · obtain ⟨pre, hpre⟩ := ih (by omega)
          exact ⟨next (L k) :: pre, by rw [L, hpre]; rfl⟩
    obtain ⟨pre, hpre⟩ := hpref n (by omega)
    rw [hpre, hL, List.reverse_append, List.reverse_append, List.reverse_reverse]
    change (fullSeq ++ pre.reverse).getD (n - 1) 0 = fullSeq.getD (n - 1) 0
    have hflen : fullSeq.length = 333 := fullSeq_len
    rw [List.getD_append _ _ _ _ (by omega)]

private def repList : List ℕ := [5, 13, 17, 29, 41, 43, 47, 59, 67, 97, 157]

private lemma checkPrimes157 :
    (List.range 158).all (fun p =>
      if 3 < p && (List.range p).all (fun d => d < 2 || p % d != 0) then
        let idx := firstIdx.getD p 0
        1 < idx && idx ≤ 333 &&
          (fullSeq.getD (idx - 1) 0 % p == 0) &&
          (List.range (idx - 1)).all (fun i => fullSeq.getD i 0 % p != 0) &&
          ((fullSeq.getD (idx - 2) 0 % 2 == 0 && fullSeq.getD (idx - 2) 0 % 3 != 0) == (p ∈ repList))
      else
        !(p ∈ repList)) = true := by
  decide +kernel

private lemma isPrime157_iff (p : ℕ) (hp : 3 < p) :
    ((List.range p).all (fun d => d < 2 || p % d != 0) = true) ↔ p.Prime := by
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
    bne_iff_ne, ne_eq]
  constructor
  · intro hall
    rw [Nat.prime_def_lt]
    refine ⟨by omega, fun m hm hdvd => ?_⟩
    rcases hall m hm with hlt | hmod
    · have hm0 : m ≠ 0 := by rintro rfl; simp at hdvd; omega
      omega
    · exact absurd (Nat.mod_eq_zero_of_dvd hdvd) hmod
  · intro hprime d hd
    by_cases h2 : d < 2
    · exact Or.inl h2
    · right
      intro hmod
      rcases hprime.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | hself <;> omega

theorem h1 : OMA.R_oeis_a372078_R1.H1 := by
  intro p hp157
  change (p.Prime ∧ 3 < p ∧ ∃ n, 0 < n ∧ p ∣ a n ∧
    (∀ i, 0 < i → i < n → ¬ p ∣ a i) ∧
    2 ∣ a (n - 1) ∧ ¬ 3 ∣ a (n - 1)) ↔
    p ∈ (({5, 13, 17, 29, 41, 43, 47, 59, 67, 97, 157} : Finset ℕ) : Set ℕ)
  have hrep_iff : p ∈ (({5, 13, 17, 29, 41, 43, 47, 59, 67, 97, 157} : Finset ℕ) : Set ℕ) ↔
      p ∈ repList := by
    simp [repList]
  rw [hrep_iff]
  have hck := List.all_eq_true.mp checkPrimes157 p (List.mem_range.mpr (by omega))
  by_cases hp : p.Prime ∧ 3 < p
  · have hcond : (3 < p && (List.range p).all (fun d => d < 2 || p % d != 0)) = true := by
      rw [Bool.and_eq_true, decide_eq_true_eq, isPrime157_iff p hp.2]
      exact ⟨hp.2, hp.1⟩
    rw [if_pos hcond] at hck
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
      bne_iff_ne, ne_eq] at hck
    obtain ⟨⟨⟨⟨hidx1, hidxle⟩, hdvd_idx⟩, hprior_idx⟩, hiff_rep⟩ := hck
    set idx := firstIdx.getD p 0
    have ha_idx : p ∣ a idx := by
      rw [a_eq_fullSeq idx (by omega) hidxle]
      exact Nat.dvd_of_mod_eq_zero hdvd_idx
    have ha_prior : ∀ i, 0 < i → i < idx → ¬ p ∣ a i := by
      intro i hi0 hiidx hd
      rw [a_eq_fullSeq i (by omega) (by omega)] at hd
      have hne := hprior_idx (i - 1) (List.mem_range.mpr (by omega))
      exact hne (Nat.mod_eq_zero_of_dvd hd)
    have ha_prev : a (idx - 1) = fullSeq.getD (idx - 2) 0 := by
      have := a_eq_fullSeq (idx - 1) (by omega) (by omega)
      simpa [show idx - 1 - 1 = idx - 2 by omega] using this
    constructor
    · rintro ⟨_, _, n, hn0, hdn, hpn, h2n, h3n⟩
      have hn_eq : n = idx := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ha_prior n hn0 hlt hdn
        · exact hpn idx (by omega) hgt ha_idx
      subst hn_eq
      rw [ha_prev] at h2n h3n
      have hlhs : (fullSeq.getD (idx - 2) 0 % 2 == 0 && fullSeq.getD (idx - 2) 0 % 3 != 0) = true := by
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
        exact ⟨Nat.mod_eq_zero_of_dvd h2n, fun h => h3n (Nat.dvd_of_mod_eq_zero h)⟩
      rw [hlhs] at hiff_rep
      exact of_decide_eq_true hiff_rep.symm
    · intro hmem
      have hrhs : decide (p ∈ repList) = true := decide_eq_true hmem
      rw [hrhs] at hiff_rep
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hiff_rep
      refine ⟨hp.1, hp.2, idx, by omega, ha_idx, ha_prior, ?_, ?_⟩
      · rw [ha_prev]; exact Nat.dvd_of_mod_eq_zero hiff_rep.1
      · rw [ha_prev]; intro h3; exact hiff_rep.2 (Nat.mod_eq_zero_of_dvd h3)
  · have hcond : (3 < p && (List.range p).all (fun d => d < 2 || p % d != 0)) = false := by
      by_cases h3 : 3 < p
      · have hnp : ¬ p.Prime := fun h => hp ⟨h, h3⟩
        cases hb : (List.range p).all (fun d => d < 2 || p % d != 0)
        · rw [Bool.and_false]
        · exact absurd ((isPrime157_iff p h3).mp hb) hnp
      · rw [decide_eq_false h3, Bool.false_and]
    rw [if_neg (by rw [hcond]; decide)] at hck
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hck
    constructor
    · rintro ⟨h1, h2, _⟩; exact absurd ⟨h1, h2⟩ hp
    · intro hmem; exact absurd hmem hck

end OMA.P_oeis_a372078_R1_H1

theorem OMA.solution : OMA.R_oeis_a372078_R1.H1 :=
  OMA.P_oeis_a372078_R1_H1.h1

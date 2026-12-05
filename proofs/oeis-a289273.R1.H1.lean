import OMAReductions.R_oeis_a289273_R1
import Mathlib

open OMA.S_oeis_a289273

lemma oma_a289273_succ (n : ℕ) : ∃ s, seqList (n + 1) = seqList n ++ [s] := by
  rw [seqList.eq_2]
  split_ifs with h
  · subst h
    exact ⟨1, by simp [seqList]⟩
  · exact ⟨_, rfl⟩

lemma oma_a289273_length (n : ℕ) : (seqList n).length = n := by
  induction n with
  | zero => simp [seqList]
  | succ n ih =>
    obtain ⟨s, hs⟩ := oma_a289273_succ n
    simp [hs, ih]

lemma oma_a289273_last (L : List ℕ) (s : ℕ) : (L ++ [s]).getD L.length 0 = s := by
  rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]

lemma oma_a289273_prefix (d n : ℕ) (hd : 1 ≤ d) (hdn : d ≤ n) :
    (seqList n).getD (d - 1) 0 = a d := by
  induction n, hdn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    obtain ⟨s, hs⟩ := oma_a289273_succ n
    have hlt : d - 1 < (seqList n).length := by
      rw [oma_a289273_length]
      omega
    rw [hs, List.getD_append _ _ _ _ hlt, ih]

lemma oma_a289273_lastD (n : ℕ) (hn : 1 ≤ n) : (seqList n).getLastD 0 = a n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨s, hs⟩ := oma_a289273_succ m
  show (seqList (m + 1)).getLastD 0 = (seqList (m + 1)).getD (m + 1 - 1) 0
  rw [hs, List.getLastD_concat, Nat.add_sub_cancel]
  have h := oma_a289273_last (seqList m) s
  rw [oma_a289273_length] at h
  exact h.symm

theorem OMA.solution : OMA.R_oeis_a289273_R1.H1 := by
  classical
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih hn
  have mono : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ n → a i < a j := by
    intro i j hi hij
    induction j, hij using Nat.le_induction with
    | base =>
      intro hjn
      exact ih i (by omega) hi
    | succ j hj ihj =>
      intro hjn
      exact (ihj (by omega)).trans (ih j (by omega) (by omega))
  have ha1 : a 1 = 1 := by simp [a, seqList]
  have hn0 : ¬ (n = 0) := by omega
  obtain ⟨S, hS⟩ : ∃ S : Set ℕ, S = {m : ℕ | (seqList n).getLastD 0 < m ∧
      ∀ d ∈ Nat.divisors (n + 1), d ≠ 1 → d ≠ n + 1 →
        ¬ ((seqList n).getD (d - 1) 0 ∣ m)} := ⟨_, rfl⟩
  have hseq : seqList (n + 1) = seqList n ++ [sInf S] := by
    rw [hS, seqList.eq_2, if_neg hn0]
  have hkey : a (n + 1) = sInf S := by
    show (seqList (n + 1)).getD (n + 1 - 1) 0 = sInf S
    rw [hseq, Nat.add_sub_cancel]
    have h := oma_a289273_last (seqList n) (sInf S)
    rw [oma_a289273_length] at h
    exact h
  obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes (a n + 1)
  have hpS : p ∈ S := by
    rw [hS, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rw [oma_a289273_lastD n hn]
      omega
    · intro d hd hd1 hdn hdvd
      have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
      have hdle : d ≤ n + 1 := Nat.divisor_le hd
      rw [oma_a289273_prefix d n (by omega) (by omega)] at hdvd
      have h1 : a 1 < a d := mono 1 d le_rfl (by omega) (by omega)
      have h2 : a d ≤ a n := by
        rcases (show d < n ∨ d = n by omega) with h | h
        · exact (mono d n (by omega) h le_rfl).le
        · exact le_of_eq (congrArg a h)
      rcases hp.eq_one_or_self_of_dvd _ hdvd with h | h <;> omega
  have hmem : sInf S ∈ S := Nat.sInf_mem ⟨p, hpS⟩
  rw [hS, Set.mem_ofPred_eq] at hmem
  rw [hkey, hS, ← oma_a289273_lastD n hn]
  exact hmem.1

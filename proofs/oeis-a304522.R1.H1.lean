import OMAReductions.R_oeis_a304522_R1

namespace OeisA304522H1

open OMA.S_oeis_a304522

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private def fibPairs : List (ℕ × ℕ) :=
  [(0, 0), (1, 1), (3, 2), (4, 3), (5, 5), (6, 8), (7, 13), (8, 21),
   (9, 34), (10, 55), (11, 89), (12, 144), (13, 233), (14, 377), (15, 610), (16, 987)]

private def isSqFree1000 (s : ℕ) : Bool :=
  decide (0 < s) && smallPrimes.all (fun p => decide (¬ (p * p ∣ s)))

private def validReps (n : ℕ) : List (ℕ × ℕ) :=
  fibPairs.filter (fun p => decide (p.2 < n) && decide ((n - p.2) % 2 = 1) && isSqFree1000 (n - p.2))

private def checkOne (n : ℕ) : Bool :=
  let L := validReps n
  if n == 1 || n == 2 || n == 27 || n == 83 then 1 ≤ L.length
  else 2 ≤ L.length

private lemma fibPairs_sound : ∀ p ∈ fibPairs, Nat.fib p.1 = p.2 := by
  decide

private lemma fibPairs_nodup : (fibPairs.map Prod.snd).Nodup := by
  decide

private lemma prime_le_31_mem (p : ℕ) (hp : p.Prime) (hle : p ≤ 31) : p ∈ smallPrimes := by
  have hfin : ∀ k : Fin 32, k.val.Prime → k.val ∈ smallPrimes := by decide
  exact hfin ⟨p, by omega⟩ hp

private lemma squarefree_of_isSqFree1000 {s : ℕ} (hle : s ≤ 1000) (h : isSqFree1000 s = true) :
    Squarefree s := by
  simp only [isSqFree1000, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hs0, hndvd⟩ := h
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdvd
  have hpp_le : p * p ≤ s := Nat.le_of_dvd hs0 hdvd
  have hp31 : p ≤ 31 := by nlinarith
  exact hndvd p (prime_le_31_mem p hp hp31) hdvd

private lemma validReps_mem_reps {n : ℕ} (hn : n ≤ 1000) {p : ℕ × ℕ} (hp : p ∈ validReps n) :
    p.2 ∈ reps n := by
  simp only [validReps, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨hmem, ⟨hlt, hodd⟩, hsq⟩ := hp
  refine ⟨⟨p.1, fibPairs_sound p hmem⟩, hlt, ?_, ?_⟩
  · exact Nat.odd_iff.mpr hodd
  · exact squarefree_of_isSqFree1000 (by omega) hsq

private lemma validReps_snd_nodup (n : ℕ) : ((validReps n).map Prod.snd).Nodup := by
  have hsub : (validReps n).Sublist fibPairs := List.filter_sublist
  exact fibPairs_nodup.sublist (hsub.map Prod.snd)

private lemma reps_finite (n : ℕ) : (reps n).Finite :=
  (Set.finite_lt_nat n).subset (fun _ hf => hf.2.1)

private lemma check_all : (List.range 1000).all (fun k => checkOne (k + 1)) = true := by
  decide +kernel

end OeisA304522H1

theorem OMA.solution : OMA.R_oeis_a304522_R1.H1 := by
  intro n hn0 hn1000
  have hchk : OeisA304522H1.checkOne n = true := by
    have hall := List.all_eq_true.mp OeisA304522H1.check_all
    have hmem : n - 1 ∈ List.range 1000 := List.mem_range.mpr (by omega)
    have h1 := hall (n - 1) hmem
    rwa [show n - 1 + 1 = n by omega] at h1
  let L := OeisA304522H1.validReps n
  have hlen_card : L.length ≤ OMA.S_oeis_a304522.a n := by
    unfold OMA.S_oeis_a304522.a
    let S : Finset ℕ := (L.map Prod.snd).toFinset
    have hS_sub : (S : Set ℕ) ⊆ OMA.S_oeis_a304522.reps n := by
      intro f hf
      simp only [S, Finset.mem_coe, List.mem_toFinset, List.mem_map] at hf
      obtain ⟨p, hp, rfl⟩ := hf
      exact OeisA304522H1.validReps_mem_reps hn1000 hp
    have hcard_le : S.card ≤ (OMA.S_oeis_a304522.reps n).ncard := by
      rw [← Set.ncard_coe_finset S]
      exact Set.ncard_le_ncard hS_sub (OeisA304522H1.reps_finite n)
    have hScard : S.card = L.length := by
      dsimp only [S]
      rw [List.toFinset_card_of_nodup (OeisA304522H1.validReps_snd_nodup n), List.length_map]
    omega
  dsimp only [OeisA304522H1.checkOne] at hchk
  change (if (n == 1 || n == 2 || n == 27 || n == 83) = true then decide (1 ≤ L.length)
    else decide (2 ≤ L.length)) = true at hchk
  by_cases hex : n = 1 ∨ n = 2 ∨ n = 27 ∨ n = 83
  · have hcond : (n == 1 || n == 2 || n == 27 || n == 83) = true := by
      rcases hex with rfl | rfl | rfl | rfl <;> decide
    rw [if_pos hcond, decide_eq_true_eq] at hchk
    exact ⟨by omega, fun _ => hex⟩
  · have hcond : ¬ (n == 1 || n == 2 || n == 27 || n == 83) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq]
      tauto
    rw [if_neg hcond, decide_eq_true_eq] at hchk
    exact ⟨by omega, fun ha1 => by omega⟩

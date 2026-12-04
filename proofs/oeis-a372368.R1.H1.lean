import OMAReductions.R_oeis_a372368_R1
import Mathlib

/-!
# Step `oeis-a372368.R1.H1`: Universal Positivity (`∀ n ≥ 1, 1 ≤ a n`) of OEIS A372368
-/

private lemma le_foldr_max {L : List ℕ} {u : ℕ} (hu : u ∈ L) : u ≤ L.foldr max 0 := by
  induction L with
  | nil => cases hu
  | cons hd tl ih =>
    simp only [List.mem_cons] at hu
    simp only [List.foldr_cons]
    rcases hu with rfl | htl
    · exact le_max_left _ _
    · exact le_trans (ih htl) (le_max_right _ _)

private lemma getD_mem_of_lt {L : List ℕ} {i : ℕ} (hi : i < L.length) : L.getD i 0 ∈ L := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

private lemma exists_odd_prime_of_not_primorial_rad {x : ℕ}
    (hnp : ¬ OMA.S_oeis_a372368.IsPrimorial (OMA.S_oeis_a372368.rad x)) :
    ∃ q ∈ x.primeFactors, 3 ≤ q := by
  by_contra hall
  push_neg at hall
  have hsub : x.primeFactors ⊆ {2} := by
    intro q hq
    have hp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have h2 : 2 ≤ q := hp.two_le
    have hlt3 : q < 3 := hall q hq
    exact Finset.mem_singleton.mpr (by omega)
  rcases Finset.subset_singleton_iff.mp hsub with hemp | htwo
  · apply hnp
    refine ⟨0, ?_⟩
    unfold OMA.S_oeis_a372368.rad
    rw [hemp]
    decide
  · apply hnp
    refine ⟨2, ?_⟩
    unfold OMA.S_oeis_a372368.rad
    rw [htwo]
    decide

private lemma primeBelow_gpf_ge_two {x : ℕ}
    (hnp : ¬ OMA.S_oeis_a372368.IsPrimorial (OMA.S_oeis_a372368.rad x)) :
    2 ≤ OMA.S_oeis_a372368.primeBelow (OMA.S_oeis_a372368.gpf x) := by
  obtain ⟨q, hq_mem, hq3⟩ := exists_odd_prime_of_not_primorial_rad hnp
  have hgpf : 3 ≤ OMA.S_oeis_a372368.gpf x := by
    unfold OMA.S_oeis_a372368.gpf
    exact le_trans hq3 (le_csSup (Finset.bddAbove x.primeFactors) hq_mem)
  unfold OMA.S_oeis_a372368.primeBelow
  have hbdd : BddAbove {p : ℕ | Nat.Prime p ∧ p < OMA.S_oeis_a372368.gpf x} :=
    ⟨OMA.S_oeis_a372368.gpf x, fun p hp => le_of_lt hp.2⟩
  exact le_csSup hbdd ⟨Nat.prime_two, by omega⟩

private lemma seqList_len_and_pos (k : ℕ) :
    (OMA.S_oeis_a372368.seqList k).length = k + 1 ∧
      ∀ u ∈ OMA.S_oeis_a372368.seqList k, 1 ≤ u := by
  induction k with
  | zero =>
    simp [OMA.S_oeis_a372368.seqList]
  | succ k ih =>
    rcases ih with ⟨hlen, hpos⟩
    rw [OMA.S_oeis_a372368.seqList]
    refine ⟨by simp [hlen], ?_⟩
    intro u hu
    simp only [List.mem_append, List.mem_singleton] at hu
    rcases hu with hold | rfl
    · exact hpos u hold
    · split_ifs with hprim
      · obtain ⟨p, hge, hp⟩ :=
          Nat.exists_infinite_primes ((OMA.S_oeis_a372368.seqList k).foldr max 0 + 1)
        have hnot : p ∉ OMA.S_oeis_a372368.seqList k := by
          intro hmem
          have := le_foldr_max hmem
          omega
        have hs := Nat.sInf_mem (s := {p : ℕ | Nat.Prime p ∧ p ∉ OMA.S_oeis_a372368.seqList k})
          ⟨p, hp, hnot⟩
        exact le_trans (by decide : 1 ≤ 2) hs.1.two_le
      · set last := (OMA.S_oeis_a372368.seqList k).getD
          ((OMA.S_oeis_a372368.seqList k).length - 1) 0
        have hpb : 2 ≤ OMA.S_oeis_a372368.primeBelow (OMA.S_oeis_a372368.gpf last) :=
          primeBelow_gpf_ge_two hprim
        set d := OMA.S_oeis_a372368.primeBelow (OMA.S_oeis_a372368.gpf last)
        let M := ((OMA.S_oeis_a372368.seqList k).foldr max 0 + 1) * d
        have hM_pos : 0 < M := Nat.mul_pos (by omega) (by omega)
        have hM_dvd : d ∣ M := dvd_mul_left d _
        have hM_not : M ∉ OMA.S_oeis_a372368.seqList k := by
          intro hmem
          have hle := le_foldr_max hmem
          have hbig : (OMA.S_oeis_a372368.seqList k).foldr max 0 + 1 ≤ M :=
            Nat.le_mul_of_pos_right _ (by omega)
          omega
        have hs := Nat.sInf_mem
          (s := {m : ℕ | 0 < m ∧ d ∣ m ∧ m ∉ OMA.S_oeis_a372368.seqList k})
          ⟨M, hM_pos, hM_dvd, hM_not⟩
        exact hs.1

theorem OMA.solution : OMA.R_oeis_a372368_R1.H1 := by
  intro n hn
  unfold OMA.S_oeis_a372368.a
  rcases seqList_len_and_pos n with ⟨hlen, hpos⟩
  have hlt : n - 1 < (OMA.S_oeis_a372368.seqList n).length := by omega
  exact hpos _ (getD_mem_of_lt hlt)

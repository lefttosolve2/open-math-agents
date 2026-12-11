import OMAReductions.R_oeis_a257340_R1
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Lattice

namespace OeisA257340H1

open OMA.S_oeis_a257340

private noncomputable def greedySeq (n : ℕ) : ℕ :=
  if n = 0 then 1
  else sInf {v : ℕ | 0 < v ∧ (∀ j : Fin n, greedySeq j ≠ v) ∧
    ∀ j : Fin n, Adjacent (position j) (position n) → Nat.Coprime v (greedySeq j)}

private lemma greedySeq_zero : greedySeq 0 = 1 := by
  rw [greedySeq]
  simp

private lemma greedySeq_pos_and_least (n : ℕ) :
    0 < greedySeq n ∧ (0 < n → IsLeast {v : ℕ | Eligible greedySeq n v} (greedySeq n)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · exact ⟨by rw [greedySeq_zero]; omega, fun h => absurd h (Nat.lt_irrefl 0)⟩
    have hpos : ∀ j < n, 0 < greedySeq j := fun j hj => (ih j hj).1
    have hset :
        {v : ℕ | 0 < v ∧ (∀ j : Fin n, greedySeq j ≠ v) ∧
          ∀ j : Fin n, Adjacent (position j) (position n) → Nat.Coprime v (greedySeq j)} =
        {v : ℕ | Eligible greedySeq n v} := by
      ext v
      simp only [Set.mem_setOf_eq, Eligible]
      constructor
      · rintro ⟨hv, hne, hcop⟩
        exact ⟨hv, fun j hj => hne ⟨j, hj⟩, fun j hj hadj => hcop ⟨j, hj⟩ hadj⟩
      · rintro ⟨hv, hne, hcop⟩
        exact ⟨hv, fun j => hne j.1 j.2, fun j hadj => hcop j.1 j.2 hadj⟩
    have hdef : greedySeq n = sInf {v : ℕ | Eligible greedySeq n v} := by
      conv_lhs => rw [greedySeq]
      rw [if_neg hn, hset]
    let M : ℕ := (Finset.range n).sup greedySeq + 2
    obtain ⟨p, hpM, hpPrime⟩ := Nat.exists_infinite_primes M
    have hpMem : p ∈ {v : ℕ | Eligible greedySeq n v} := by
      refine ⟨hpPrime.pos, ?_, ?_⟩
      · intro j hj
        have hle : greedySeq j ≤ (Finset.range n).sup greedySeq :=
          Finset.le_sup (f := greedySeq) (Finset.mem_range.mpr hj)
        omega
      · intro j hj _
        have hle : greedySeq j ≤ (Finset.range n).sup greedySeq :=
          Finset.le_sup (f := greedySeq) (Finset.mem_range.mpr hj)
        have hlt : greedySeq j < p := by omega
        have hndvd : ¬ p ∣ greedySeq j := Nat.not_dvd_of_pos_of_lt (hpos j hj) hlt
        exact hpPrime.coprime_iff_not_dvd.mpr hndvd
    have hne : {v : ℕ | Eligible greedySeq n v}.Nonempty := ⟨p, hpMem⟩
    have hmem : greedySeq n ∈ {v : ℕ | Eligible greedySeq n v} := by
      rw [hdef]
      exact Nat.sInf_mem hne
    have hleast : IsLeast {v : ℕ | Eligible greedySeq n v} (greedySeq n) := by
      refine ⟨hmem, fun v hv => ?_⟩
      rw [hdef]
      exact Nat.sInf_le hv
    exact ⟨hmem.1, fun _ => hleast⟩

end OeisA257340H1

theorem OMA.solution : OMA.R_oeis_a257340_R1.H1 :=
  ⟨OeisA257340H1.greedySeq, OeisA257340H1.greedySeq_zero,
    fun n hn => (OeisA257340H1.greedySeq_pos_and_least n).2 hn⟩

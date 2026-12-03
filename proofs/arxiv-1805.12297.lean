import OMAStatements.S_arxiv_1805_12297
import Mathlib

namespace CountingProof
open OMA.S_arxiv_1805_12297

lemma step {n : ℕ} (w : Equiv.Perm (Fin n)) (i j : ℕ) :
    rankCount w i (j+1) = rankCount w i j + if permutationValue w j < i then 1 else 0 := by
  classical
  unfold rankCount
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : permutationValue w j < i <;> simp [h]

lemma bound {n : ℕ} (w : Equiv.Perm (Fin n)) (i k d : ℕ) (hk : k ≤ d) :
    rankCount w i d ≤ rankCount w i k + (d-k) := by
  induction d, hk using Nat.le_induction with
  | base => simp
  | succ d hd ih =>
    rw [step]
    split_ifs <;> omega

lemma exact_tail {n : ℕ} (w : Equiv.Perm (Fin n)) (i k d : ℕ) (hk : k ≤ d)
    (h : ∀ a, k ≤ a → a < d → permutationValue w a < i) :
    rankCount w i d = rankCount w i k + (d-k) := by
  induction d, hk using Nat.le_induction with
  | base => simp
  | succ d hd ih =>
    have he := ih (fun a ha hb => h a ha (by omega))
    rw [step, if_pos (h d hd (by omega)), he]
    omega

end CountingProof

open OMA.S_arxiv_1805_12297

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_12297.main := by
  intro K _ _ n k d hk hd w U hU
  dsimp only
  constructor
  · intro h i hi
    have hb := CountingProof.bound w i k d hk
    have hh := h i hi
    omega
  · intro ha h i hi
    by_cases hz : rankCount w i k = 0
    · rw [hz]; exact Nat.zero_le _
    · have hp : 0 < ((Finset.range k).filter (fun a => permutationValue w a < i)).card := by
        change 0 < rankCount w i k
        omega
      obtain ⟨a, ham⟩ := Finset.card_pos.mp hp
      obtain ⟨hak, hai⟩ := Finset.mem_filter.mp ham
      have hak' := Finset.mem_range.mp hak
      have he := CountingProof.exact_tail w i k d hk (by
        intro b hb hbd
        have hab : a < b := by omega
        have habv := ha (show a ∈ Set.Iio d from by simp only [Set.mem_Iio]; omega)
          (show b ∈ Set.Iio d from hbd) hab
        exact habv.trans hai)
      have hh := h i hi
      omega

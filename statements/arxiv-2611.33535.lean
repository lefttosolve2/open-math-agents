import Mathlib

/-!
# Strict decrease in the two parts of a Ferrers diagram

Source: https://arxiv.org/abs/2611.33535, Lemma 3.2, by Karen L. Collins,
Tantan Dai, and Ann N. Trenk.

For a nonincreasing list of row lengths, the nonzero row lengths on
and above the diagonal decrease strictly. So do the nonzero column
lengths strictly below the diagonal. Indices start at zero.
-/

namespace OMA.S_arxiv_2611_33535

def upperLength {n : ℕ} (d : Fin n → ℕ) (i : Fin n) : ℕ :=
  d i - i.val

def lowerRows {n : ℕ} (d : Fin n → ℕ) (j : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => j < i.val ∧ j < d i)

theorem main :
    ∀ (n : ℕ) (d : Fin n → ℕ), Antitone d →
      (∀ i j, i < j → 0 < upperLength d j → upperLength d j < upperLength d i) ∧
      ∀ j k, j < k → 0 < (lowerRows d k).card →
        (lowerRows d k).card < (lowerRows d j).card := by
  sorry

end OMA.S_arxiv_2611_33535
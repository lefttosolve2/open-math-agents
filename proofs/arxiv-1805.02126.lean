import OMAStatements.S_arxiv_1805_02126
import Mathlib

/-!
The matrix `M` of the proof of Theorem 4.6 of arXiv:1805.02126 is strictly diagonally dominant by
columns, hence invertible (Gershgorin).

Fix a column `j` and put `J = j + 1`. Off the diagonal, `|M i j| ≤ C(2J, 2(i+1)) + C(2J, N-2-2(i+1))`.
Both families of lower indices are injective in `i` and never `0`, so each of the two sums over
all `i` is at most `2^(2J) - 1` (`sum_choose_le`). Removing the terms `i = j`, which are `1` and
`c = C(2J, N-2-2J)`, the off-diagonal sum is at most `2 * 2^(2J) - 3 - c`, while
`|M j j| = 2 * 2^(2J) - 2 + c`.
-/

namespace AX180502126

/-- Binomial coefficients `C(m, f i)` with distinct nonzero lower indices sum to at most
`2 ^ m - 1`. -/
theorem sum_choose_le {ι : Type} [Fintype ι] (m : ℕ) (f : ι → ℕ) (hf : Function.Injective f)
    (h0 : ∀ i, f i ≠ 0) : ∑ i, m.choose (f i) + 1 ≤ 2 ^ m := by
  classical
  have h1 : ∑ i, m.choose (f i) = ∑ x ∈ Finset.univ.image f, m.choose x :=
    (Finset.sum_image (by intro a _ b _ h; exact hf h)).symm
  have h2 : ∑ x ∈ Finset.univ.image f, m.choose x =
      ∑ x ∈ (Finset.univ.image f).filter (fun x => x ≤ m), m.choose x := by
    refine (Finset.sum_filter_of_ne ?_).symm
    intro x _ hx
    by_contra hlt
    exact hx (Nat.choose_eq_zero_of_lt (not_le.mp hlt))
  have h3 : (Finset.univ.image f).filter (fun x => x ≤ m) ⊆ (Finset.range (m + 1)).erase 0 := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_image] at hx
    obtain ⟨⟨i, _, rfl⟩, hle⟩ := hx
    exact Finset.mem_erase.mpr ⟨h0 i, Finset.mem_range.mpr (Nat.lt_succ_of_le hle)⟩
  have h4 : ∑ x ∈ (Finset.range (m + 1)).erase 0, m.choose x + m.choose 0 = 2 ^ m := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_range.mpr (Nat.succ_pos m)), Nat.sum_range_choose]
  have h5 := Finset.sum_le_sum_of_subset (f := fun x => m.choose x) h3
  rw [Nat.choose_zero_right] at h4
  omega

theorem dominant (N : ℕ) (hE : Even N) (h6 : 6 ≤ N) (j : Fin (N / 2 - 2)) :
    ∑ i ∈ Finset.univ.erase j, |OMA.S_arxiv_1805_02126.M N i j| <
      |OMA.S_arxiv_1805_02126.M N j j| := by
  obtain ⟨h, rfl⟩ := hE
  have hf1 : Function.Injective (fun i : Fin ((h + h) / 2 - 2) => 2 * (i.val + 1)) := by
    intro a b hab
    apply Fin.ext
    simp only at hab
    omega
  have hf2 : Function.Injective
      (fun i : Fin ((h + h) / 2 - 2) => h + h - 2 - 2 * (i.val + 1)) := by
    intro a b hab
    apply Fin.ext
    have ha := a.isLt
    have hb := b.isLt
    simp only at hab
    omega
  have h01 : ∀ i : Fin ((h + h) / 2 - 2), 2 * (i.val + 1) ≠ 0 := by intro i; omega
  have h02 : ∀ i : Fin ((h + h) / 2 - 2), h + h - 2 - 2 * (i.val + 1) ≠ 0 := by
    intro i
    have hi := i.isLt
    omega
  have hS1 : ∑ i : Fin ((h + h) / 2 - 2), (2 * (j.val + 1)).choose (2 * (i.val + 1)) + 1 ≤
      2 ^ (2 * (j.val + 1)) := sum_choose_le _ _ hf1 h01
  have hS2 : ∑ i : Fin ((h + h) / 2 - 2),
      (2 * (j.val + 1)).choose (h + h - 2 - 2 * (i.val + 1)) + 1 ≤
      2 ^ (2 * (j.val + 1)) := sum_choose_le _ _ hf2 h02
  have hS1' : (∑ i : Fin ((h + h) / 2 - 2),
      ((2 * (j.val + 1)).choose (2 * (i.val + 1)) : ℝ)) + 1 ≤ (2 : ℝ) ^ (2 * (j.val + 1)) := by
    exact_mod_cast hS1
  have hS2' : (∑ i : Fin ((h + h) / 2 - 2),
      ((2 * (j.val + 1)).choose (h + h - 2 - 2 * (i.val + 1)) : ℝ)) + 1 ≤
      (2 : ℝ) ^ (2 * (j.val + 1)) := by
    exact_mod_cast hS2
  have hentry : ∀ i : Fin ((h + h) / 2 - 2), i ≠ j →
      |OMA.S_arxiv_1805_02126.M (h + h) i j| ≤
        ((2 * (j.val + 1)).choose (2 * (i.val + 1)) : ℝ) +
          ((2 * (j.val + 1)).choose (h + h - 2 - 2 * (i.val + 1)) : ℝ) := by
    intro i hij
    have hne : ¬ (2 * (i.val + 1) = 2 * (j.val + 1)) := by
      intro heq
      exact hij (Fin.ext (by omega))
    simp only [OMA.S_arxiv_1805_02126.M, Matrix.of_apply, if_neg hne, add_zero]
    have ha : (0 : ℝ) ≤ ((2 * (j.val + 1)).choose (2 * (i.val + 1)) : ℝ) := Nat.cast_nonneg _
    have hb : (0 : ℝ) ≤ ((2 * (j.val + 1)).choose (h + h - 2 - 2 * (i.val + 1)) : ℝ) :=
      Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> linarith
  have hc : (0 : ℝ) ≤ ((2 * (j.val + 1)).choose (h + h - 2 - 2 * (j.val + 1)) : ℝ) :=
    Nat.cast_nonneg _
  have hdiag : |OMA.S_arxiv_1805_02126.M (h + h) j j| =
      2 * (2 : ℝ) ^ (2 * (j.val + 1)) - 2 +
        ((2 * (j.val + 1)).choose (h + h - 2 - 2 * (j.val + 1)) : ℝ) := by
    simp only [OMA.S_arxiv_1805_02126.M, Matrix.of_apply, if_true]
    have hpow : (2 : ℝ) ^ (2 * (j.val + 1) + 1) = 2 * (2 : ℝ) ^ (2 * (j.val + 1)) := by ring
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * (j.val + 1)) := by
      have h5 : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * (j.val + 1)) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    rw [Nat.choose_self, hpow, abs_of_neg (by push_cast; linarith)]
    push_cast
    ring
  calc ∑ i ∈ Finset.univ.erase j, |OMA.S_arxiv_1805_02126.M (h + h) i j|
      ≤ ∑ i ∈ Finset.univ.erase j, (((2 * (j.val + 1)).choose (2 * (i.val + 1)) : ℝ) +
          ((2 * (j.val + 1)).choose (h + h - 2 - 2 * (i.val + 1)) : ℝ)) :=
        Finset.sum_le_sum (fun i hi => hentry i (Finset.ne_of_mem_erase hi))
    _ = (∑ i : Fin ((h + h) / 2 - 2), ((2 * (j.val + 1)).choose (2 * (i.val + 1)) : ℝ) -
          ((2 * (j.val + 1)).choose (2 * (j.val + 1)) : ℝ)) +
        (∑ i : Fin ((h + h) / 2 - 2),
          ((2 * (j.val + 1)).choose (h + h - 2 - 2 * (i.val + 1)) : ℝ) -
          ((2 * (j.val + 1)).choose (h + h - 2 - 2 * (j.val + 1)) : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_erase_eq_sub (Finset.mem_univ j),
          Finset.sum_erase_eq_sub (Finset.mem_univ j)]
    _ < |OMA.S_arxiv_1805_02126.M (h + h) j j| := by
        rw [hdiag, Nat.choose_self]
        push_cast
        linarith

end AX180502126

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_02126.main := by
  intro N hE h6
  refine ⟨fun j => AX180502126.dominant N hE h6 j, ?_⟩
  refine det_ne_zero_of_sum_col_lt_diag (fun k => ?_)
  simpa [Real.norm_eq_abs] using AX180502126.dominant N hE h6 k

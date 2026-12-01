import OMAStatements.S_arxiv_2010_13759
import Mathlib

namespace OMA.PTypical

theorem closed_range (h w : ℂ) (hh : h ≠ 0) :
    IsClosed (Set.range fun z : ℤ => h * z - w) := by
  apply Metric.isClosed_of_pairwise_le_dist (norm_pos_iff.mpr hh)
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne
  have hab : a ≠ b := by
    rintro rfl
    exact hne rfl
  rw [dist_eq_norm]
  have hsub : h * (a : ℂ) - w - (h * (b : ℂ) - w) = h * ((a - b : ℤ) : ℂ) := by
    push_cast
    ring
  rw [hsub, norm_mul, Complex.norm_intCast]
  have h1 : (1 : ℝ) ≤ |((a - b : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hab)
  calc ‖h‖ = ‖h‖ * 1 := (mul_one _).symm
    _ ≤ ‖h‖ * |((a - b : ℤ) : ℝ)| := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)

end OMA.PTypical

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_13759.main := by
  intro m n ℓ c hℓ
  have hh : ((ℓ : ℂ) / 2) ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr hℓ.ne') two_ne_zero
  constructor
  · unfold OMA.S_arxiv_2010_13759.typicalParameters
    apply isOpen_compl_iff.mpr
    apply isClosed_iUnion_of_finite
    intro ij
    exact OMA.PTypical.closed_range _ _ hh
  · unfold OMA.S_arxiv_2010_13759.typicalParameters
    apply Set.Countable.dense_compl ℂ
    apply Set.countable_iUnion
    intro ij
    exact Set.countable_range _

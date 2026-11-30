import OMAStatements.S_mo_451450
import Mathlib.Tactic

-- Problem: SU_n(ℤ) is finite (MathOverflow 451450)
-- Credit: @yhay81
-- The diagonal of A Aᵀ = 1 gives ∑_j (A i j)² = 1, so every entry lies in {-1, 0, 1}.

namespace OMA.P451450

theorem entry_bound (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (h : A * A.transpose = 1)
    (i j : Fin n) : A i j ∈ Set.Icc (-1 : ℤ) 1 := by
  have hii := congrFun (congrFun h i) i
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hii
  have hle : A i j * A i j ≤ ∑ k, A i k * A i k :=
    Finset.single_le_sum (f := fun k => A i k * A i k) (fun k _ => mul_self_nonneg _)
      (Finset.mem_univ j)
  rw [hii] at hle
  constructor <;> nlinarith

end OMA.P451450

open OMA.P451450 in
theorem OMA.solution : type_of% @OMA.S_mo_451450.main := by
  intro n
  have hfin : (Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin n => Set.Icc (-1 : ℤ) 1).Finite :=
    Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine hfin.subset ?_
  rintro A ⟨h, _⟩
  simp only [Set.mem_pi, Set.mem_univ, true_implies]
  exact fun i j => entry_bound n A h i j

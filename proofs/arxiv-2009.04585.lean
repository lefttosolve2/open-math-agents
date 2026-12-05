import OMAStatements.S_arxiv_2009_04585
import Mathlib

namespace OMA.P_arxiv_2009_04585

open OMA.S_arxiv_2009_04585
open scoped BigOperators

theorem solution : type_of% @OMA.S_arxiv_2009_04585.main := by
  intro ι N _ _ v q hq w
  let B : ℕ := (q w).toNat + 1
  have hsub : {a : ι → ℕ | ∑ i, a i • v i = w} ⊆ {a : ι → ℕ | ∀ i, a i < B} := by
    intro a ha i
    have hq_eq : ∑ j : ι, (a j : ℤ) * q (v j) = q w := by
      have h1 := congrArg q ha
      rw [map_sum] at h1
      simpa [nsmul_eq_mul] using h1
    have hterm_ge : ∀ j : ι, (0 : ℤ) ≤ (a j : ℤ) * q (v j) := fun j =>
      mul_nonneg (Int.natCast_nonneg _) (le_of_lt (hq j))
    have hle : (a i : ℤ) * q (v i) ≤ ∑ j : ι, (a j : ℤ) * q (v j) :=
      Finset.single_le_sum (fun j _ => hterm_ge j) (Finset.mem_univ i)
    have hqv : (1 : ℤ) ≤ q (v i) := hq i
    have hai : (a i : ℤ) ≤ q w := by nlinarith
    omega
  refine Set.Finite.subset ?_ hsub
  have heq : {a : ι → ℕ | ∀ i, a i < B} =
      Set.range (fun f : ι → Fin B => fun i => (f i : ℕ)) := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · intro ha
      exact ⟨fun i => ⟨a i, ha i⟩, rfl⟩
    · rintro ⟨f, rfl⟩ i
      exact (f i).isLt
  rw [heq]
  exact Set.finite_range _

end OMA.P_arxiv_2009_04585

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_04585.main :=
  OMA.P_arxiv_2009_04585.solution

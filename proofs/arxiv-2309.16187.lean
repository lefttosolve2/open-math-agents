import OMAStatements.S_arxiv_2309_16187
import Mathlib

namespace OMA.S_arxiv_2309_16187

noncomputable def kerEquiv (k : ℕ) : (augmentation (k + 1)).ker ≃ₗ[ℤ] (Fin k → ℤ) where
  toFun x := fun i => (x : Fin (k + 1) → ℤ) (Fin.castSucc i)
  invFun y := ⟨Fin.snoc y (-∑ i, y i), by
    rw [LinearMap.mem_ker]
    show ∑ i, (Fin.snoc y (-∑ i, y i) : Fin (k + 1) → ℤ) i = 0
    rw [Fin.sum_univ_castSucc]
    simp⟩
  map_add' x y := rfl
  map_smul' c x := rfl
  left_inv x := by
    apply Subtype.ext
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · have hx : ∑ i, (x : Fin (k + 1) → ℤ) i = 0 := x.2
      rw [Fin.sum_univ_castSucc] at hx
      simp only [Fin.snoc_last]
      linarith
    · simp
  right_inv y := by
    funext i
    simp

end OMA.S_arxiv_2309_16187

open OMA.S_arxiv_2309_16187 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_16187.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  let e1 : Module.Dual ℤ (augmentation (k + 1)).ker ≃ₗ[ℤ] Module.Dual ℤ (Fin k → ℤ) :=
    (kerEquiv k).symm.dualMap
  let e2 : Module.Dual ℤ (Fin k → ℤ) ≃ₗ[ℤ] (Fin k → ℤ) :=
    ((Pi.basisFun ℤ (Fin k)).toDualEquiv).symm
  refine ⟨⟨e1.trans e2⟩, ?_⟩
  rw [(e1.trans e2).finrank_eq, Module.finrank_fin_fun]

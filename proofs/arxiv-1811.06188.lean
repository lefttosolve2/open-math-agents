import OMAStatements.S_arxiv_1811_06188
import Mathlib

-- Proof against a statement another account has sent (pull request 150195); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1811_06188.main)`.

namespace OMA.S_arxiv_1811_06188

theorem rh_winding {n : ℕ} (τ : MulAut (AffineBraid n)) (i : Fin (n + 2)) :
    SemidirectProduct.rightHom (strandWinding τ i) = Multiplicative.ofAdd (1 : ℤ) := by
  unfold strandWinding
  simp only []
  rw [_root_.map_mul, _root_.map_mul, map_list_prod, map_list_prod, List.prod_eq_one,
    List.prod_eq_one]
  · simp [seam]
  · intro x hx
    simp only [List.map_map, List.mem_map] at hx
    obtain ⟨j, -, rfl⟩ := hx
    simp [crossing]
  · intro x hx
    simp only [List.map_map, List.mem_map] at hx
    obtain ⟨j, -, rfl⟩ := hx
    simp [crossing]

theorem sol : ∀ (n : ℕ) (τ : MulAut (AffineBraid n)) (weight : Fin (n + 2) → ℤ),
    translation τ weight ∈
      (SemidirectProduct.inl : AffineBraid n →* CylindricalBraid n τ).range ↔
    (∑ i, weight i) = 0 := by
  intro n τ weight
  rw [SemidirectProduct.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
  have h : SemidirectProduct.rightHom (translation τ weight) =
      Multiplicative.ofAdd (∑ i, weight i) := by
    simp only [translation, map_list_prod, List.map_ofFn, List.prod_ofFn, Function.comp_def,
      map_zpow, rh_winding]
    rw [ofAdd_sum]
    congr 1
    funext i
    rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
  rw [h, ofAdd_eq_one]

end OMA.S_arxiv_1811_06188

theorem OMA.solution : type_of% @OMA.S_arxiv_1811_06188.main := OMA.S_arxiv_1811_06188.sol

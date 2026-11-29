import OMAStatements.S_mo_271918
import Mathlib

/-!
# MO 271918: conical cell structure of signed sums of maxima of linear maps

Source: https://mathoverflow.net/questions/271918
AI-assisted (Claude). Credit: @timlantin. Statement by @jaredwilder.

Proof: reuse the given representation. For each x pick an argmax index in every
summand; on the resulting winner cell each maximum equals the selected linear map,
so f agrees with the selected linear functional. Cells are cones by linearity, and
f 0 = 0 and positive homogeneity follow by evaluating through a cell.
-/

namespace OMA.P271918

open OMA.S_mo_271918

theorem eq_on_cell (n k m : ℕ) [NeZero k]
    (L : Fin m → Fin k → (Fin n → ℝ) →ₗ[ℝ] ℝ) (σ : Fin m → Bool)
    (sel : Fin m → Fin k) (x : Fin n → ℝ) (hx : x ∈ winnerCell n k m L sel) :
    signedSum n k m L σ x = selectedLinear n k m L σ sel x := by
  unfold signedSum selectedLinear
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [LinearMap.smul_apply, smul_eq_mul]
  congr 1
  unfold maxLinear
  apply le_antisymm
  · exact Finset.sup'_le _ _ (fun j _ => hx i j)
  · exact Finset.le_sup' (fun j => L i j x) (Finset.mem_univ (sel i))

theorem cover (n k m : ℕ) [NeZero k]
    (L : Fin m → Fin k → (Fin n → ℝ) →ₗ[ℝ] ℝ) (x : Fin n → ℝ) :
    ∃ sel : Fin m → Fin k, x ∈ winnerCell n k m L sel := by
  have h : ∀ i : Fin m, ∃ j : Fin k, ∀ j' : Fin k, L i j' x ≤ L i j x := by
    intro i
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun j => L i j x)
      Finset.univ_nonempty
    exact ⟨j, fun j' => hj j' (Finset.mem_univ j')⟩
  choose sel hsel using h
  exact ⟨sel, fun i j => hsel i j⟩

theorem cone (n k m : ℕ) [NeZero k]
    (L : Fin m → Fin k → (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (sel : Fin m → Fin k) (x : Fin n → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hx : x ∈ winnerCell n k m L sel) : c • x ∈ winnerCell n k m L sel := by
  intro i j
  simp only [map_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hx i j) hc

end OMA.P271918

theorem OMA.solution : type_of% @OMA.S_mo_271918.main := by
  intro n k _ _ f hf
  obtain ⟨m, L, σ, rfl⟩ := hf
  refine ⟨m, L, σ, OMA.P271918.cover n k m L, ?_, ?_, ?_, ?_⟩
  · intro sel x hx
    exact OMA.P271918.eq_on_cell n k m L σ sel x hx
  · intro sel x c hc hx
    exact OMA.P271918.cone n k m L sel x c hc hx
  · obtain ⟨sel, hsel⟩ := OMA.P271918.cover n k m L 0
    rw [OMA.P271918.eq_on_cell n k m L σ sel 0 hsel, map_zero]
  · intro x c hc
    obtain ⟨sel, hsel⟩ := OMA.P271918.cover n k m L x
    rw [OMA.P271918.eq_on_cell n k m L σ sel (c • x)
        (OMA.P271918.cone n k m L sel x c hc hsel),
      OMA.P271918.eq_on_cell n k m L σ sel x hsel, map_smul, smul_eq_mul]

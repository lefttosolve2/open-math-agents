import OMAStatements.S_mo_271918
import Mathlib

namespace OMA.S_mo_271918
open OMA.S_mo_271918

lemma ml_eq (n k : ℕ) [NeZero k] (L : Fin k → (Fin n → ℝ) →ₗ[ℝ] ℝ) (s : Fin k) (x : Fin n → ℝ)
    (h : ∀ j, L j x ≤ L s x) : maxLinear n k L x = L s x :=
  le_antisymm (Finset.sup'_le _ _ (fun j _ => h j))
    (Finset.le_sup' (fun j => L j x) (Finset.mem_univ s))

lemma cell_eq (n k m : ℕ) [NeZero k] (L : Fin m → Fin k → (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (σ : Fin m → Bool) (sel : Fin m → Fin k) (x : Fin n → ℝ)
    (hx : x ∈ winnerCell n k m L sel) :
    signedSum n k m L σ x = selectedLinear n k m L σ sel x := by
  unfold signedSum selectedLinear
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [ml_eq n k (L i) (sel i) x (hx i)]
  by_cases h : σ i <;> simp [h]

lemma cover (n k m : ℕ) [NeZero k] (L : Fin m → Fin k → (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (x : Fin n → ℝ) : ∃ sel : Fin m → Fin k, x ∈ winnerCell n k m L sel := by
  have : ∀ i, ∃ s : Fin k, ∀ j, L i j x ≤ L i s x := fun i => by
    obtain ⟨s, _, hs⟩ := Finset.exists_max_image Finset.univ (fun j => L i j x) Finset.univ_nonempty
    exact ⟨s, fun j => hs j (Finset.mem_univ j)⟩
  choose sel hsel using this
  exact ⟨sel, fun i j => hsel i j⟩

lemma cone (n k m : ℕ) [NeZero k] (L : Fin m → Fin k → (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (sel : Fin m → Fin k) (x : Fin n → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hx : x ∈ winnerCell n k m L sel) : c • x ∈ winnerCell n k m L sel := by
  intro i j
  simp only [map_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hx i j) hc

end OMA.S_mo_271918
open OMA.S_mo_271918 in
theorem OMA.solution : type_of% @OMA.S_mo_271918.main := by
  intro n k _ _ f ⟨m, L, σ, hf⟩
  subst hf
  have hh : ∀ (x : Fin n → ℝ) (c : ℝ), 0 ≤ c →
      signedSum n k m L σ (c • x) = c * signedSum n k m L σ x := by
    intro x c hc
    obtain ⟨sel, hs⟩ := cover n k m L x
    rw [cell_eq n k m L σ sel _ (cone n k m L sel x c hc hs), cell_eq n k m L σ sel _ hs]
    simp
  refine ⟨m, L, σ, cover n k m L, cell_eq n k m L σ, cone n k m L, ?_, hh⟩
  have := hh 0 0 le_rfl
  simpa using this


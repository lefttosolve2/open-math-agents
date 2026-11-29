import OMAStatements.S_mo_244907
import Mathlib

namespace MO244907Aux

theorem part1 (n : ℕ) (ι : Type) (v : ι → (Fin n → ℝ)) (α : ι → ℝ) (hn : 0 < n)
    (h : ∀ i j, α i = α j) :
    Submodule.span ℝ (Set.range fun i => (v i, α i • v i)) ≠ ⊤ := by
  intro htop
  by_cases hι : Nonempty ι
  · obtain ⟨i0⟩ := hι
    let c := α i0
    let L : (Fin n → ℝ) × (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      LinearMap.snd ℝ _ _ - c • LinearMap.fst ℝ _ _
    have hle : Submodule.span ℝ (Set.range fun i => (v i, α i • v i)) ≤ LinearMap.ker L := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      simp [L, c, h i i0]
    have hmem : ((0 : Fin n → ℝ), Pi.single ⟨0, hn⟩ (1 : ℝ)) ∈ LinearMap.ker L := by
      apply hle
      rw [htop]; trivial
    simp [L] at hmem
  · have : Submodule.span ℝ (Set.range fun i => (v i, α i • v i)) = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro x ⟨i, _⟩
      exact absurd (Nonempty.intro i) hι
    rw [this] at htop
    have h1 : ((0 : Fin n → ℝ), (Pi.single (⟨0, hn⟩ : Fin n) (1 : ℝ) : Fin n → ℝ)) ∈ (⊥ : Submodule ℝ ((Fin n → ℝ) × (Fin n → ℝ))) := by
      rw [htop]; trivial
    rw [Submodule.mem_bot] at h1
    have := congrArg (fun p => p.2 (⟨0, hn⟩ : Fin n)) h1
    simp at this

theorem part2 (n : ℕ) (ι : Type) (v : ι → (Fin n → ℝ)) (α : ι → ℝ) (a b : ℝ) (hab : a ≠ b)
    (ha : Submodule.span ℝ (v '' {i | α i = a}) = ⊤)
    (hb : Submodule.span ℝ (v '' {i | α i = b}) = ⊤) :
    Submodule.span ℝ (Set.range fun i => (v i, α i • v i)) = ⊤ := by
  set T := Submodule.span ℝ (Set.range fun i => (v i, α i • v i)) with hT
  have key : ∀ c : ℝ, Submodule.span ℝ (v '' {i | α i = c}) = ⊤ → ∀ x : Fin n → ℝ, (x, c • x) ∈ T := by
    intro c hc x
    let f : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) × (Fin n → ℝ) :=
      LinearMap.prod LinearMap.id (c • LinearMap.id)
    have hle : Submodule.span ℝ (v '' {i | α i = c}) ≤ T.comap f := by
      rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      simp only [Set.mem_setOf_eq] at hi
      show f (v i) ∈ T
      have : f (v i) = (v i, α i • v i) := by simp [f, hi]
      rw [this]
      exact Submodule.subset_span ⟨i, rfl⟩
    have : x ∈ Submodule.span ℝ (v '' {i | α i = c}) := by rw [hc]; trivial
    exact hle this
  have h0 : ∀ y : Fin n → ℝ, ((0 : Fin n → ℝ), y) ∈ T := by
    intro y
    have e : ((0 : Fin n → ℝ), y) = (a - b)⁻¹ • ((y, a • y) - (y, b • y)) := by
      ext j
      · simp
      · simp
        field_simp [sub_ne_zero.mpr hab]
    rw [e]
    exact T.smul_mem _ (T.sub_mem (key a ha y) (key b hb y))
  rw [eq_top_iff]
  rintro ⟨x, y⟩ -
  have e : (x, y) = (x, a • x) + ((0 : Fin n → ℝ), y - a • x) := by
    ext j <;> simp
  rw [e]
  exact T.add_mem (key a ha x) (h0 _)

end MO244907Aux

open OMA.S_mo_244907 in
theorem OMA.solution : type_of% @OMA.S_mo_244907.main := by
  refine ⟨fun n ι v α hn h => MO244907Aux.part1 n ι v α hn h, fun n ι v α a b hab ha hb => MO244907Aux.part2 n ι v α a b hab ha hb⟩

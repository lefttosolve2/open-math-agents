import OMAStatements.S_arxiv_2010_13759
import Mathlib

/-!
Each exceptional set is the preimage of the closed set of integers under the continuous map
w ↦ (w + b) / (ℓ / 2), hence closed; a finite union of closed sets is closed, so its complement is
open. The union is countable, and a countable set in ℂ has dense complement.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_13759.main := by
  intro m n ℓ c hℓ
  have ha : ((ℓ : ℂ) / 2) ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr hℓ.ne') two_ne_zero
  have gen : ∀ b : ℂ, IsClosed (Set.range fun z : ℤ => ((ℓ : ℂ) / 2) * z - b) := by
    intro b
    have heq : (Set.range fun z : ℤ => ((ℓ : ℂ) / 2) * z - b) =
        (fun w => (w + b) / ((ℓ : ℂ) / 2)) ⁻¹' Set.range ((↑) : ℤ → ℂ) := by
      ext w
      simp only [Set.mem_range, Set.mem_preimage]
      constructor
      · rintro ⟨z, rfl⟩
        refine ⟨z, ?_⟩
        rw [eq_div_iff ha]
        ring
      · rintro ⟨z, hz⟩
        refine ⟨z, ?_⟩
        linear_combination ((ℓ : ℂ) / 2) * hz + (w + b) * mul_inv_cancel₀ ha
    rw [heq]
    exact Complex.isClosed_range_intCast.preimage
      ((continuous_id.add continuous_const).div_const _)
  refine ⟨?_, ?_⟩
  · show IsOpen (⋃ ij : Fin m × Fin n, OMA.S_arxiv_2010_13759.exceptional m n ℓ c ij)ᶜ
    exact (isClosed_iUnion_of_finite fun ij =>
      gen (OMA.S_arxiv_2010_13759.rootOffset m n c ij)).isOpen_compl
  · show Dense (⋃ ij : Fin m × Fin n, OMA.S_arxiv_2010_13759.exceptional m n ℓ c ij)ᶜ
    exact Set.Countable.dense_compl ℝ (Set.countable_iUnion fun _ => Set.countable_range _)

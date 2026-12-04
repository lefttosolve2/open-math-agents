import OMAReductions.R_arxiv_2309_16252_R1

-- Step arxiv-2309.16252.R1.H2: hypothesis H2 of reduction arxiv-2309.16252.R1
-- Credit: @crapimge

open OMA.R_arxiv_2309_16252_R1

/-- The image of the commutator subgroup under the quotient map of a presentation. -/
theorem map_commutator_mk {n : ℕ} (R : Set (FreeGroup (Fin n))) :
    (commutator (FreeGroup (Fin n))).map (PresentedGroup.mk R) =
      commutator (PresentedGroup R) := by
  have h1 : (commutator (FreeGroup (Fin n))).map (PresentedGroup.mk R) =
      ⁅(⊤ : Subgroup (PresentedGroup R)), ⊤⁆ := by
    rw [map_commutator_eq, MonoidHom.range_eq_top.mpr (PresentedGroup.mk_surjective R)]
  exact h1

/-- The class in the presented group of a commutator word lies in its commutator subgroup. -/
theorem key {n : ℕ} (w : Fin n → commutator (FreeGroup (Fin n))) (i : Fin n) :
    PresentedGroup.mk (Set.range fun j => FreeGroup.of j * (w j).val⁻¹) (FreeGroup.of i) ∈
      commutator (PresentedGroup (Set.range fun j => FreeGroup.of j * (w j).val⁻¹)) := by
  have hmap := map_commutator_mk (n := n) (Set.range fun j => FreeGroup.of j * (w j).val⁻¹)
  have h1 : PresentedGroup.mk (Set.range fun j => FreeGroup.of j * (w j).val⁻¹) (w i).val ∈
      (commutator (FreeGroup (Fin n))).map
        (PresentedGroup.mk (Set.range fun j => FreeGroup.of j * (w j).val⁻¹)) :=
    Subgroup.mem_map.mpr ⟨(w i).val, (w i).2, rfl⟩
  rw [hmap] at h1
  have heq : PresentedGroup.mk (Set.range fun j => FreeGroup.of j * (w j).val⁻¹) (FreeGroup.of i)
      = PresentedGroup.mk (Set.range fun j => FreeGroup.of j * (w j).val⁻¹) (w i).val :=
    PresentedGroup.mk_eq_mk_of_mul_inv_mem (show FreeGroup.of i * (w i).val⁻¹ ∈ _ from ⟨i, rfl⟩)
  rw [heq]
  exact h1

theorem OMA.solution : OMA.R_arxiv_2309_16252_R1.H2 := by
  intro n w
  dsimp only
  constructor
  · refine le_antisymm le_top ?_
    intro x _
    exact PresentedGroup.generated_by _ _ (fun i => key w i) x
  · intro H _ f hf hrel
    let g0 : Fin n → H := fun i => f (FreeGroup.of i)
    have hlift : FreeGroup.lift g0 = f := by
      refine FreeGroup.ext_hom _ _ ?_
      intro j
      simp [g0]
    have hR : ∀ r ∈ Set.range (fun i => FreeGroup.of i * (w i).val⁻¹),
        FreeGroup.lift g0 r = 1 := by
      rintro _ ⟨i, rfl⟩
      have h2 : FreeGroup.lift g0 (w i).val = f (w i).val := DFunLike.congr_fun hlift _
      rw [map_mul, map_inv, FreeGroup.lift_apply_of, h2]
      show f (FreeGroup.of i) * (f (w i).val)⁻¹ = 1
      rw [hrel i, mul_inv_cancel]
    let Φ : PresentedGroup (Set.range fun i => FreeGroup.of i * (w i).val⁻¹) →* H :=
      PresentedGroup.toGroup (f := g0) hR
    refine ⟨Φ, ?_⟩
    have hcomp : Φ.comp
        (PresentedGroup.mk (Set.range fun i => FreeGroup.of i * (w i).val⁻¹)) = f := by
      refine FreeGroup.ext_hom _ _ ?_
      intro j
      show Φ (PresentedGroup.of j) = f (FreeGroup.of j)
      exact PresentedGroup.toGroup.of hR
    intro y
    obtain ⟨x, hx⟩ := hf y
    refine ⟨PresentedGroup.mk _ x, ?_⟩
    rw [← hx]
    exact DFunLike.congr_fun hcomp x

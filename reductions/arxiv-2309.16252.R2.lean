import OMAStatements.S_arxiv_2309_16252

-- Reduction arxiv-2309.16252.R2 of On the finite images of finitely generated perfect groups
-- Credit: @pasta-paul
-- Nikolov's balanced-presentation construction: https://arxiv.org/abs/2309.16252

namespace OMA.R_arxiv_2309_16252_R2

/-- For fixed d, a finite dictionary of commutator words works in all finite targets.
The generating tuple and the word chosen for each generator may depend on the target. -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ (n : ℕ) (W : Finset (commutator (FreeGroup (Fin n)))),
    ∀ (H : Type) [Group H] [Finite H], commutator H = ⊤ →
      (∃ s : Finset H, s.card ≤ d ∧ Subgroup.closure (s : Set H) = ⊤) →
      ∃ f : FreeGroup (Fin n) →* H, Function.Surjective f ∧
        ∀ i, ∃ w ∈ W, f (FreeGroup.of i) = f w.val

/-- The quotient clause of R1's H2 alone: for every generating tuple and every choice of
commutator word per generator, the presented group maps onto every target in which the
generators satisfy the equations. The perfectness of the presented group is NOT assumed —
it is proved outright in this file (`presented_perfect`). -/
def H2 : Prop :=
  ∀ (n : ℕ) (w : Fin n → commutator (FreeGroup (Fin n))),
    ∀ (H : Type) [Group H] (f : FreeGroup (Fin n) →* H), Function.Surjective f →
      (∀ i, f (FreeGroup.of i) = f (w i).val) →
        ∃ g : PresentedGroup (Set.range fun i ↦ FreeGroup.of i * (w i).val⁻¹) →* H,
          Function.Surjective g

/-- The hard clause of R1's H2, proved outright: a presented group in which every
generator is equated to a commutator word is perfect — the generators all lie in the
derived subgroup (the relators abelianize to the generators), so they generate it. -/
theorem presented_perfect {n : ℕ} (w : Fin n → commutator (FreeGroup (Fin n))) :
    commutator (PresentedGroup (Set.range fun i ↦ FreeGroup.of i * (w i).val⁻¹)) = ⊤ := by
  set R : Set (FreeGroup (Fin n)) := Set.range fun i ↦ FreeGroup.of i * (w i).val⁻¹ with hR
  have hmap : (commutator (FreeGroup (Fin n))).map (PresentedGroup.mk R) =
      commutator (PresentedGroup R) := by
    show Subgroup.map (PresentedGroup.mk R) ⁅(⊤ : Subgroup (FreeGroup (Fin n))), ⊤⁆ =
      ⁅(⊤ : Subgroup (PresentedGroup R)), ⊤⁆
    rw [Subgroup.map_commutator,
      Subgroup.map_top_of_surjective (PresentedGroup.mk R) (PresentedGroup.mk_surjective R)]
  have hgen : ∀ i : Fin n, PresentedGroup.of i ∈ commutator (PresentedGroup R) := by
    intro i
    have hmem : PresentedGroup.mk R (w i).val ∈
        (commutator (FreeGroup (Fin n))).map (PresentedGroup.mk R) :=
      Subgroup.mem_map_of_mem (PresentedGroup.mk R) (w i).2
    rw [hmap] at hmem
    have hrel : PresentedGroup.mk R (FreeGroup.of i * (w i).val⁻¹) = 1 := by
      apply PresentedGroup.one_of_mem
      rw [hR]
      exact Set.mem_range_self i
    have h1 : PresentedGroup.mk R (FreeGroup.of i) * (PresentedGroup.mk R (w i).val)⁻¹ = 1 := by
      simpa [map_mul, map_inv] using hrel
    have heq : PresentedGroup.mk R (FreeGroup.of i) = PresentedGroup.mk R (w i).val :=
      mul_inv_eq_one.mp h1
    have hof : (PresentedGroup.of i : PresentedGroup R) =
        PresentedGroup.mk R (FreeGroup.of i) := rfl
    rw [hof, heq]
    exact hmem
  have hsub : ⊤ ≤ commutator (PresentedGroup R) := by
    rw [← PresentedGroup.closure_range_of R, Subgroup.closure_le]
    exact Set.range_subset_iff.2 hgen
  exact eq_top_iff.2 hsub

lemma product_perfect {I : Type} [Finite I] (G : I → Type) [∀ i, Group (G i)]
    (h : ∀ i, commutator (G i) = ⊤) : commutator (∀ i, G i) = ⊤ := by
  have p := Subgroup.commutator_pi_pi_of_finite (fun i ↦ (⊤ : Subgroup (G i)))
    (fun i ↦ (⊤ : Subgroup (G i)))
  simpa only [Subgroup.pi_top, ← commutator_def, h] using p

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2309_16252.main := by
  classical
  intro h₁ h₂ d hd
  obtain ⟨n, W, hW⟩ := h₁ d hd
  let G (v : Fin n → W) := PresentedGroup (Set.range fun i ↦ FreeGroup.of i * (v i).val.val⁻¹)
  let (v : Fin n → W) : Group (G v) := inferInstanceAs (Group (PresentedGroup _))
  let (v : Fin n → W) : Group.FG (G v) := Group.fg_of_surjective (PresentedGroup.mk_surjective _)
  have hp (v : Fin n → W) : commutator (G v) = ⊤ := presented_perfect (fun i ↦ (v i).val)
  refine ⟨∀ v, G v, inferInstance, inferInstance, product_perfect G hp, ?_⟩
  intro H _ _ hH hs
  obtain ⟨f, hf, h⟩ := hW H hH hs
  choose w hw heq using h
  let v : Fin n → W := fun i ↦ ⟨w i, hw i⟩
  obtain ⟨g, hg⟩ := h₂ n (fun i ↦ (v i).val) H f hf (fun i ↦ heq i)
  exact ⟨g.comp (Pi.evalMonoidHom G v), hg.comp (Function.surjective_eval v)⟩

end OMA.R_arxiv_2309_16252_R2

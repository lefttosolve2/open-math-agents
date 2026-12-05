import OMAStatements.S_mo_368429

-- Problem: When does a group and its pro-algebraic completion have equivalent categories of arbitrary representations?
-- Upstream: formal-conjectures statements/mo-368429.lean:0 (declaration OMA.S_mo_368429.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
If `G` is finite, every orbit spans a finite-dimensional subspace, so every representation is
rational and the inclusion is an equivalence. Conversely, if the inclusion is an equivalence,
the left regular representation `k[G]` is isomorphic to a rational one, hence rational itself;
the orbit of the basis vector `single 1 1` spans all of `k[G]`, so `k[G]` is finite-dimensional
and `G` is finite.
-/

open CategoryTheory OMA.S_mo_368429 in
theorem OMA.solution : type_of% @OMA.S_mo_368429.main := by
  intro k G _ _
  constructor
  · intro h
    let V : Rep k G := Rep.leftRegular k G
    let W := (rational k G).ι.objPreimage V
    let e : (rational k G).ι.obj W ≅ V := (rational k G).ι.objObjPreimageIso V
    have hW := W.property
    have hV : rational k G V := by
      intro v
      have hfin := hW (e.inv.hom v)
      have hmap : Submodule.span k (Set.range fun g : G => V.ρ g v) =
          (Submodule.span k (Set.range fun g : G => W.obj.ρ g (e.inv.hom v))).map
            e.hom.hom.toLinearMap := by
        have hfun : (fun g : G => V.ρ g v) =
            e.hom.hom.toLinearMap ∘ (fun g : G => W.obj.ρ g (e.inv.hom v)) := by
          funext g
          change V.ρ g v = e.hom.hom (W.obj.ρ g (e.inv.hom v))
          have h1 := Rep.hom_comm_apply e.hom g (e.inv.hom v)
          have h2 : e.hom.hom (e.inv.hom v) = v := e.inv_hom_id_apply v
          rw [h2] at h1
          exact h1.symm
        rw [Submodule.map_span, ← Set.range_comp, ← hfun]
      rw [hmap, Module.Finite.iff_fg]
      exact (Module.Finite.iff_fg.mp hfin).map _
    let bas : Module.Basis G k (MonoidAlgebra k G) :=
      (Finsupp.basisSingleOne : Module.Basis G k (G →₀ k)).map
        (MonoidAlgebra.coeffLinearEquiv k).symm
    have hspan : Submodule.span k (Set.range fun g : G => V.ρ g (MonoidAlgebra.single 1 1)) = ⊤ := by
      have hfun : (fun g : G => V.ρ g (MonoidAlgebra.single 1 1)) = ⇑bas := by
        funext g
        simp [V, bas]
      rw [hfun, bas.span_eq]
    have hf := hV (MonoidAlgebra.single 1 1)
    rw [hspan] at hf
    haveI : Module.Finite k (MonoidAlgebra k G) := Module.Finite.equiv (Submodule.topEquiv)
    exact Module.Finite.finite_basis bas
  · intro hG
    have hall : ∀ V : Rep k G, rational k G V := by
      intro V v
      exact Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))
    exact
      { faithful := inferInstance
        full := inferInstance
        essSurj := ⟨fun V => ⟨⟨V, hall V⟩, ⟨Iso.refl _⟩⟩⟩ }

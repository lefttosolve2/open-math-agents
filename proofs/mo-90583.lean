import OMAStatements.S_mo_90583

namespace OMA.S_mo_90583

/-- A finite-dimensional space of finitely supported functions has a common finite support. -/
private theorem vanishes_outside_finite_support {G : Type} (V : Submodule ℂ (G →₀ ℂ))
    (hV : Module.Finite ℂ V) : ∃ S : Finset G, ∀ f ∈ V, ∀ x ∉ S, f x = 0 := by
  classical
  obtain ⟨generators, hspan⟩ := Module.Finite.iff_fg.mp hV
  refine ⟨generators.biUnion Finsupp.support, ?_⟩
  intro f hf x hx
  have hVker : V ≤ LinearMap.ker (Finsupp.lapply x : (G →₀ ℂ) →ₗ[ℂ] ℂ) := by
    rw [← hspan, Submodule.span_le]
    intro u hu
    change u x = 0
    exact Finsupp.notMem_support_iff.mp fun hux => hx (Finset.mem_biUnion.mpr ⟨u, hu, hux⟩)
  exact hVker hf

/-- Already the right slices of any nonzero element rule out a finite-dimensional space. -/
private theorem no_finite_slice_space {G : Type} [Group G] [Infinite G]
    (f : G →₀ ℂ) (hf : f ≠ 0) (W : Submodule ℂ (G → ℂ))
    (hW : Module.Finite ℂ W) : ¬ ∀ g : G, (fun x => coproduct f x g) ∈ W := by
  intro hslices
  let inclusion : (G →₀ ℂ) →ₗ[ℂ] G → ℂ := Finsupp.lcoeFun
  let V := W.comap inclusion
  let inclusion' : V →ₗ[ℂ] W := inclusion.restrict fun _ h => h
  have hinj : Function.Injective inclusion' := by
    intro u v huv
    apply Subtype.ext
    exact Finsupp.ext fun x => congrArg (fun w : W => (w : G → ℂ) x) huv
  let _ : Module.Finite ℂ W := hW
  have hV : Module.Finite ℂ V := Module.Finite.of_injective inclusion' hinj
  obtain ⟨S, hS⟩ := vanishes_outside_finite_support V hV
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset S
  obtain ⟨a, ha⟩ : ∃ a, f a ≠ 0 := by
    by_contra! h
    exact hf (Finsupp.ext fun a => by simpa using h a)
  let g := x⁻¹ * a
  let translated := f.comapDomain (fun y => y * g) (Equiv.mulRight g).injective.injOn
  have ht : translated ∈ V := hslices g
  have hz := hS translated ht x hx
  change f (x * (x⁻¹ * a)) = 0 at hz
  exact ha (by simpa [← mul_assoc] using hz)

end OMA.S_mo_90583

/-- The infinite cyclic group gives an algebraic quantum group failing finite slice closure. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_90583.main) := by
  intro h
  let G := Multiplicative ℤ
  let f : G →₀ ℂ := Finsupp.single 1 1
  have hf : f ≠ 0 := by simp [f]
  obtain ⟨W, hW, hfW, hstable⟩ := h G f
  exact OMA.S_mo_90583.no_finite_slice_space f hf W hW fun g => (hstable f hfW g).1

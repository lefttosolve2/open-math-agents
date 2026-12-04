import OMAStatements.S_mo_183054
open OMA.S_mo_183054

theorem OMA.solution : type_of% @OMA.S_mo_183054.main := by
  classical
  constructor
  · intro A B C D _ _ _ _ _ _ _ _ i p
    constructor
    · intro hi hp u v h
      have hcomm (a : A) : p (u a) = v (i a) := LinearMap.congr_fun h a
      let f : B → C := fun b => u (Classical.choose (hi b))
      have hf (b : B) : p (f b) = v b := by
        change p (u (Classical.choose (hi b))) = v b
        rw [hcomm, Classical.choose_spec (hi b)]
      let d : B →ₗ[ℚ] C :=
        { toFun := f
          map_add' := fun x y => hp (by simp only [map_add, hf])
          map_smul' := fun r x => hp (by simp only [RingHom.id_apply, map_smul, hf]) }
      refine ⟨d, ?_, ?_, ?_⟩
      · apply LinearMap.ext
        intro a
        apply hp
        change p (f (i a)) = p (u a)
        exact (hf (i a)).trans (hcomm a).symm
      · apply LinearMap.ext
        intro b
        exact hf b
      · intro _ e he _
        apply LinearMap.ext
        intro b
        obtain ⟨a, rfl⟩ := hi b
        change e (i a) = f (i a)
        exact (LinearMap.congr_fun he a).trans (hp ((hf (i a)).trans (hcomm a).symm)).symm
    · intro hi hp u v h
      have hcomm (a : A) : p (u a) = v (i a) := LinearMap.congr_fun h a
      obtain ⟨q, hq⟩ := Submodule.exists_isCompl (LinearMap.range i)
      let e := LinearEquiv.ofInjective i hi
      let r : B →ₗ[ℚ] A :=
        e.symm.toLinearMap.comp ((LinearMap.range i).projectionOnto q hq)
      have hr (a : A) : r (i a) = a := by
        change e.symm ((LinearMap.range i).projectionOnto q hq (e a)) = a
        have hproj : (LinearMap.range i).projectionOnto q hq (e a) = e a := by
          first
          | apply Submodule.projectionOnto_apply_left
          | exact?
        simpa only [hproj] using e.symm_apply_apply a
      let b := Module.Free.chooseBasis ℚ D
      let s : D →ₗ[ℚ] C := b.constr ℚ (fun j => Classical.choose (hp (b j)))
      have hscomp : p.comp s = LinearMap.id := by
        apply b.ext
        intro j
        simpa [s] using Classical.choose_spec (hp (b j))
      have hs (x : D) : p (s x) = x := LinearMap.congr_fun hscomp x
      let d : B →ₗ[ℚ] C := u.comp r + s.comp (v - p.comp (u.comp r))
      refine ⟨d, ?_, ?_, ?_⟩
      · apply LinearMap.ext
        intro a
        change u (r (i a)) + s (v (i a) - p (u (r (i a)))) = u a
        simp [hr a, hcomm a]
      · apply LinearMap.ext
        intro b
        change p (u (r b) + s (v b - p (u (r b)))) = v b
        rw [map_add, hs (v b - p (u (r b)))]
        abel
      · intro hfalse
        cases hfalse
  · intro h
    obtain ⟨d, _, _, huniq⟩ := h 0 0 (by simp)
    have hzero := huniq rfl 0 (by simp) (by simp)
    have hid := huniq rfl (LinearMap.id : ℚ →ₗ[ℚ] ℚ) (by
      apply LinearMap.ext
      intro x
      have hx : (x : ℚ) ∈ (⊥ : Submodule ℚ ℚ) := x.property
      change (x : ℚ) = 0
      simpa only [Submodule.mem_bot] using hx) (by simp)
    have heq : (LinearMap.id : ℚ →ₗ[ℚ] ℚ) = 0 := hid.trans hzero.symm
    exact one_ne_zero (LinearMap.congr_fun heq 1)

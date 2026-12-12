import OMAStatements.S_mo_304746

open OMA.S_mo_304746

theorem OMA.solution : type_of% @OMA.S_mo_304746.main := by
  constructor
  · intro K A _ _ _ B E F G _ _ _ _ _ _ _ _ _ _ _ _
    refine ⟨?_, ?_, ?_⟩
    · intro f b x
      exact f.map_smul (b : A) x
    · intro b x
      rfl
    · intro f g hf hg b x
      simp only [LinearMap.comp_apply, hf b x, hg b (f x)]
  · intro K _
    let B : Subalgebra K (K × K × K) :=
      { carrier := {p : K × K × K | p.1 = p.2.1}
        mul_mem' := fun {a b} ha hb => by simp_all
        one_mem' := rfl
        add_mem' := fun {a b} ha hb => by simp_all
        zero_mem' := rfl
        algebraMap_mem' := fun r => rfl }
    refine ⟨B, ?_, ?_⟩
    · let f : (K × K × K) →ₗ[K] (K × K × K) :=
        { toFun := fun p => (p.2.1, p.1, p.2.2)
          map_add' := fun x y => rfl
          map_smul' := fun r x => rfl }
      refine ⟨f, ?_, ?_⟩
      · intro b x
        rcases b with ⟨⟨b1, b2, b3⟩, hb⟩
        rcases x with ⟨x1, x2, x3⟩
        change b1 = b2 at hb
        subst hb
        rfl
      · intro h
        have h1 := h (1, 0, 0) (0, 1, 0)
        have h2 := congr_arg Prod.fst h1
        simp [f] at h2
    · let g : (K × K × K) →ₗ[K] (K × K × K) :=
        { toFun := fun p => (p.2.2, 0, 0)
          map_add' := fun x y => by ext <;> simp
          map_smul' := fun r x => by ext <;> simp }
      refine ⟨g, ?_⟩
      intro hg
      have hb : ((1 : K), (1 : K), (0 : K)) ∈ B := rfl
      have h1 := hg ⟨(1, 1, 0), hb⟩ (0, 0, 1)
      have h2 := congr_arg Prod.fst h1
      simp [g] at h2

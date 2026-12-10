import OMAStatements.S_mo_370007
open OMA.S_mo_370007
noncomputable def F {A B} (f : Map A B) : Free A →ₗ[ℝ] Tangent B := Finsupp.linearCombination ℝ (fun t => inc (push f t.1) t.2)
lemma Q {A B} (f : Map A B) (p : Plot A) (v) : F f (gen p v) = inc (push f p) v := by simp [F,gen]
lemma Z {A} {x : Free A} (h : Rel A x) : (relations A).mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span h)
lemma S {A B} (f : Map A B) : relations A ≤ (F f).ker := by
  refine Submodule.span_le.2 fun x hx => ?_
  change F f x = 0
  cases hx with
  | add p v w => simpa [map_sub, Q, inc] using Z (Rel.add (push f p) v w)
  | scale p r v => simpa [map_sub, map_smul, Q, inc] using Z (Rel.scale (push f p) r v)
  | change p q h sm hz maps tri v => simpa [map_sub, Q, inc] using Z (Rel.change (push f p) (push f q) h sm hz maps (fun z => congrArg f.f (tri z)) v)
noncomputable def D {A B} (f : Map A B) : Tangent A →ₗ[ℝ] Tangent B := (relations A).liftQ (F f) (S f)
lemma P {A B} (f : Map A B) (p : Plot A) (v) : D f (inc p v) = inc (push f p) v := Q f p v
lemma W {A B} (l m : Tangent A →ₗ[ℝ] Tangent B) (h : ∀ p v, l (inc p v) = m (inc p v)) : l = m := by
  have he : l.comp (relations A).mkQ = m.comp (relations A).mkQ := by
    apply Finsupp.lhom_ext'
    intro t
    apply LinearMap.ext_ring
    exact h t.1 t.2
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := (relations A).mkQ_surjective x
  exact LinearMap.congr_fun he y
theorem OMA.solution : type_of% @OMA.S_mo_370007.main := by
  refine ⟨fun _ _ => D, fun _ _ => P, ?_, ?_⟩
  · intro A
    apply W
    intro p v
    rw [P]
    rfl
  · intro A B C f g
    apply W
    intro p v
    rw [P, LinearMap.comp_apply, P f, P g]
    rfl

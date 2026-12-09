import OMAStatements.S_mo_370007
open OMA.S_mo_370007
noncomputable def R {A B} (f : Map A B) : Free A →ₗ[ℝ] Tangent B := Finsupp.linearCombination ℝ fun t => inc (push f t.1) t.2
lemma G {A B} (f : Map A B) (p : Plot A) (v) : R f (gen p v) = inc (push f p) v := by simp [R,gen]
lemma Z {A} {x : Free A} (h : Rel A x) : (relations A).mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span h)
lemma S {A B} (f : Map A B) : relations A ≤ (R f).ker := by
  refine Submodule.span_le.mpr fun x hx => ?_
  change R f x = 0
  cases hx with
  | add p v w => simpa only [map_sub, G, inc] using Z (Rel.add (push f p) v w)
  | scale p r v => simpa only [map_sub, map_smul, G, inc] using Z (Rel.scale (push f p) r v)
  | change p q h sm hz maps tri v => simpa only [map_sub, G, inc] using Z (Rel.change (push f p) (push f q) h sm hz maps (fun z => congrArg f.f (tri z)) v)
noncomputable def D {A B} (f : Map A B) : Tangent A →ₗ[ℝ] Tangent B := (relations A).liftQ (R f) (S f)
lemma Y {A B} (f : Map A B) (p : Plot A) (v) : D f (inc p v) = inc (push f p) v := G f p v
lemma U {A B} (l m : Tangent A →ₗ[ℝ] Tangent B) (h : ∀ p v, l (inc p v) = m (inc p v)) : l = m := by
  rw [← LinearMap.cancel_right (relations A).mkQ_surjective]
  apply Finsupp.lhom_ext'
  intro t
  apply LinearMap.ext_ring
  exact h t.1 t.2
theorem OMA.solution : type_of% @OMA.S_mo_370007.main := by
  refine ⟨fun _ _ f => D f, fun _ _ => Y, ?_, ?_⟩
  · intro A
    apply U
    intro p v
    rw [Y]
    rfl
  · intro A B C f g
    apply U
    intro p v
    change D (comp g f) (inc p v) = D g (D f (inc p v))
    rw [Y, Y f, Y g]
    rfl

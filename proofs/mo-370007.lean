import OMAStatements.S_mo_370007
open OMA.S_mo_370007
noncomputable def raw (f : Map A B) : Free A →ₗ[ℝ] Tangent B := Finsupp.linearCombination ℝ (fun t => inc (push f t.1) t.2)
lemma rg (f : Map A B) (p : Plot A) (v) : raw f (gen p v) = inc (push f p) v := by simp [raw,gen]
lemma vn {A} {x : Free A} (h : Rel A x) : (relations A).mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span h)
lemma rs (f : Map A B) : relations A ≤ (raw f).ker := by
  refine Submodule.span_le.mpr fun x hx => ?_
  change raw f x = 0
  cases hx with
  | add p v w => simpa [rg, inc] using vn (Rel.add (push f p) v w)
  | scale p r v => simpa only [map_sub, map_smul, rg, inc] using vn (Rel.scale (push f p) r v)
  | change p q h sm hz maps tri v => simpa [rg, inc] using vn (Rel.change (push f p) (push f q) h sm hz maps (fun z => congrArg f.f (tri z)) v)
noncomputable def dr (f : Map A B) : Tangent A →ₗ[ℝ] Tangent B := (relations A).liftQ (raw f) (rs f)
lemma ac (f : Map A B) (p : Plot A) (v) : dr f (inc p v) = inc (push f p) v := rg f p v
lemma uq (l m : Tangent A →ₗ[ℝ] Tangent B) (h : ∀ p v, l (inc p v) = m (inc p v)) : l = m := by
  have he : l.comp (relations A).mkQ = m.comp (relations A).mkQ := by
    refine Finsupp.lhom_ext' fun t => LinearMap.ext_ring (h t.1 t.2)
  refine LinearMap.ext fun x => ?_
  obtain ⟨y,rfl⟩ := (relations A).mkQ_surjective x
  exact LinearMap.congr_fun he y
theorem OMA.solution : type_of% @OMA.S_mo_370007.main := by
  refine ⟨fun _ _ f => dr f, fun _ _ => ac, ?_, ?_⟩
  · intro A
    apply uq
    intro p v
    simp [ac]
    rfl
  · intro A B C f g
    apply uq
    intro p v
    simp [ac]
    rfl
-- shorter proof (prooflen 1228 vs 1325 on main, comments/whitespace removed); replacement under the 5%/20-char rule

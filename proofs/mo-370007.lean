import OMAStatements.S_mo_370007
namespace OMA.S_mo_370007
noncomputable def raw {A B} (f : Map A B) : Free A →ₗ[ℝ] Tangent B := Finsupp.linearCombination ℝ (fun t : Gen A => inc (push f t.1) t.2)
@[simp] theorem raw_gen {A B} (f : Map A B) (p : Plot A) (v) : raw f (gen p v) = inc (push f p) v := by simp [raw,gen]
theorem vanish {A} {x : Free A} (h : Rel A x) : (relations A).mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span h)
theorem respects {A B} (f : Map A B) : relations A ≤ (raw f).ker := by
  refine Submodule.span_le.2 fun x hx => ?_
  change raw f x = 0
  cases hx <;> simp only [map_sub, map_smul, raw_gen] <;> simp only [inc, ← map_sub, ← map_smul] <;> apply vanish <;> constructor <;> simp [*]
noncomputable def deriv {A B} (f : Map A B) : Tangent A →ₗ[ℝ] Tangent B := (relations A).liftQ (raw f) (respects f)
@[simp] theorem action {A B} (f : Map A B) (p : Plot A) (v) : deriv f (inc p v) = inc (push f p) v := raw_gen f p v
theorem uniq {A B} (l m : Tangent A →ₗ[ℝ] Tangent B) (h : ∀ p v, l (inc p v) = m (inc p v)) : l = m :=
  Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun t => LinearMap.ext_ring (h t.1 t.2))
end OMA.S_mo_370007
open OMA.S_mo_370007
theorem OMA.solution : type_of% @OMA.S_mo_370007.main :=
  ⟨fun _ _ f => deriv f, fun _ _ => action, fun A => uniq _ _ fun p v => by rw [action]; rfl,
    fun A B C f g => uniq _ _ fun p v => by simp; rfl⟩

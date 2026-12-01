import OMAStatements.S_mo_375150

namespace OMA.Counter375150
open S_mo_375150
noncomputable section
private abbrev B := WithTop (Bool × Bool)
private def impB (x y : B) : B := if x ≤ y then ⊤ else ↑((x.untopD ⊤) ⇨ (y.untopD ⊤))
private instance : HeytingAlgebra B := HeytingAlgebra.ofHImp impB (by decide)
private def f (x : Fin 3) : B := if x = 0 then ⊥ else if x = 1 then ↑((true,true) : Bool × Bool) else ⊤
private def emb : heytingLanguage.Embedding (Fin 3) B where
  toFun := f
  inj' := by change ∀ ⦃a b : Fin 3⦄, f a = f b → a = b; decide
  map_fun' := by
    intro n g
    cases g <;> decide
  map_rel' := by intro n r; exact Empty.elim r

private theorem big : ∃ q q' : B, f 1 = q ⊔ qᶜ ∧ f 1 = q' ⊔ q'ᶜ ∧ q ⊓ q' = ⊥ := by
  exact ⟨↑((true,false) : Bool × Bool), ↑((false,true) : Bool × Bool), by decide⟩
private theorem small : ¬ ∃ q q' : Fin 3, 1 = q ⊔ qᶜ ∧ 1 = q' ⊔ q'ᶜ ∧ q ⊓ q' = ⊥ := by decide

end
end OMA.Counter375150
open OMA.Counter375150 OMA.S_mo_375150 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_375150.main) := by
  rintro ⟨⟨φ, hq, hφ⟩, _⟩
  have hb := (hφ B (f 1) (f 1)).2 big
  apply small
  apply (hφ (Fin 3) 1 1).1
  unfold FirstOrder.Language.Formula.Realize at hb ⊢
  have hv : (emb ∘ ![(1 : Fin 3), 1]) = ![f 1, f 1] := by funext i; fin_cases i <;> rfl
  apply (hq.realize_embedding emb).mp
  rw [hv]
  convert hb using 1 <;> apply Subsingleton.elim

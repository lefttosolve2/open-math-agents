import OMAStatements.S_mo_408947

open OMA.S_mo_408947

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_408947.main) := by
  intro h
  have hV : CatRel (fun (_ : Bool) (_ : Bool) => True) :=
    ⟨fun _ => trivial, fun _ _ _ _ _ => trivial⟩
  have hH : CatRel (fun (x : Bool) (y : Bool) => x ≤ y) :=
    ⟨fun a => le_refl a, fun _ _ _ h1 h2 => le_trans h1 h2⟩
  have hF : FunOFS (fun (_ : Bool) (_ : Bool) => True) (fun _ _ => True) (fun _ _ => True)
      (fun x _ => !x) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b _
      exact iff_of_true trivial (fun _ _ _ _ _ _ => trivial)
    · intro a b _
      exact iff_of_true trivial (fun _ _ _ _ _ _ => trivial)
    · intro a b _
      exact ⟨trivial, trivial, trivial, trivial⟩
    · intro a b c d _ _ _ _
      trivial
  have key := h Bool (fun _ _ => True) (fun x y => x ≤ y) (fun _ _ => True) (fun _ _ => True)
    (fun x _ => !x) hV hH hF false false true false trivial trivial (by decide) (by decide)
  exact absurd key (by decide)

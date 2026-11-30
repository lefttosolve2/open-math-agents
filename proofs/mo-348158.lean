import OMAStatements.S_mo_348158

open OMA.S_mo_348158

theorem OMA.solution : type_of% @OMA.S_mo_348158.main := by
  classical
  intro n V _ G _
  constructor
  · rintro ⟨f, hf⟩
    let color : EdgeColoring G n := fun {_ _} h => (hf _ _ |>.mp h).choose
    have hcolor {u v : V} (h : G.Adj u v) :
        f u (color h) ≠ f v (color h) ∧
          ∀ i, f u i ≠ f v i → i = color h :=
      (hf u v |>.mp h).choose_spec
    have htogether {u v : V} {i : Fin n} (h : (deleteColor color i).r u v) :
        f u i = f v i := by
      change Relation.EqvGen (fun a b => ∃ h : G.Adj a b, color h ≠ i) u v at h
      induction h with
      | rel a b h =>
        obtain ⟨h, hi⟩ := h
        exact not_not.mp (fun hne => hi ((hcolor h).2 i hne).symm)
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    refine ⟨color, ?_, ?_, ?_⟩
    · intro u v h
      exact (hcolor h).2 _ (hcolor h.symm).1.symm
    · intro u v hv
      exact f.injective (funext (fun i => htogether (hv i)))
    · intro u v
      constructor
      · intro h
        refine ⟨color h, fun hc => (hcolor h).1 (htogether hc), ?_⟩
        intro i hi
        by_contra hn
        exact hi (Relation.EqvGen.rel _ _ ⟨h, Ne.symm hn⟩)
      · rintro ⟨i, hi, huniq⟩
        have heq : ∀ j : Fin n, j ≠ i → f u j = f v j := by
          intro j hj
          apply htogether
          by_contra hs
          exact hj (huniq j hs)
        have hdiff : f u i ≠ f v i := by
          intro hfi
          have huv : u = v := f.injective (funext (fun j => by
            by_cases hj : j = i
            · simpa [hj] using hfi
            · exact heq j hj))
          subst v
          exact hi (Relation.EqvGen.refl _)
        exact (hf u v).mpr ⟨i, hdiff, fun j hj => by
          by_contra hn
          exact hj (heq j hn)⟩
  · rintro ⟨color, _, hinj, hadj⟩
    let F (i : Fin n) : Quotient (deleteColor color i) ↪ ℕ :=
      (nonempty_embedding_nat _).some
    let f (u : V) (i : Fin n) := F i (Quotient.mk _ u)
    have hlab (u v : V) (i : Fin n) : f u i = f v i ↔ (deleteColor color i).r u v :=
      ⟨fun h => Quotient.exact ((F i).injective h),
        fun h => congrArg (F i) (Quotient.sound h)⟩
    refine ⟨⟨f, fun {u v} h => hinj u v (fun i => (hlab u v i).mp (congrFun h i))⟩, ?_⟩
    intro u v
    change G.Adj u v ↔ ∃! i, f u i ≠ f v i
    simpa only [Ne, hlab] using hadj u v

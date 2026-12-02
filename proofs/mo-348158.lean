import OMAStatements.S_mo_348158

theorem OMA.solution : type_of% @OMA.S_mo_348158.main := by
  classical
  intro n V _ G _
  constructor
  · -- Forward: embedding into rook graph → valid edge coloring
    rintro ⟨f, hf⟩
    let color : OMA.S_mo_348158.EdgeColoring G n := fun u v h => ((hf u v).mp h).choose
    have hcolor_ne : ∀ {u v : V} (h : G.Adj u v), f u (color h) ≠ f v (color h) :=
      fun h => ((hf _ _).mp h).choose_spec.1
    have hcolor_uniq : ∀ {u v : V} (h : G.Adj u v) (i : Fin n), f u i ≠ f v i → i = color h :=
      fun h i hi => ((hf _ _).mp h).choose_spec.2 i hi
    have hcolor_eq_of_ne : ∀ {u v : V} (h : G.Adj u v) (i : Fin n),
        i ≠ color h → f u i = f v i := by
      intro u v h i hi
      by_contra hne
      exact hi (hcolor_uniq h i hne)
    have hsymm : ∀ u v (h : G.Adj u v), color h.symm = color h := by
      intro u v h
      exact hcolor_uniq h (color h.symm) (Ne.symm (hcolor_ne h.symm))
    -- Key invariant: being connected after deleting color i forces f u i = f v i!
    have hdel_eq : ∀ (i : Fin n) {u v : V},
        (OMA.S_mo_348158.deleteColor color i).r u v → f u i = f v i := by
      intro i u v hrel
      change Relation.EqvGen (fun u v => ∃ h : G.Adj u v, color h ≠ i) u v at hrel
      induction hrel with
      | rel x y hxy =>
        rcases hxy with ⟨hadj, hcol⟩
        exact hcolor_eq_of_ne hadj i hcol.symm
      | refl x => rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
    refine ⟨color, hsymm, ?_, ?_⟩
    · intro u v hall
      apply f.injective
      ext i
      exact hdel_eq i (hall i)
    · intro u v
      constructor
      · intro hadj
        refine ⟨color hadj, ?_, ?_⟩
        · intro hrel
          exact hcolor_ne hadj (hdel_eq (color hadj) hrel)
        · intro i hi
          by_contra hne
          apply hi
          exact Relation.EqvGen.rel u v ⟨hadj, Ne.symm hne⟩
      · rintro ⟨i, hi_not, hi_uniq⟩
        by_contra hnot_adj
        have hne_uv : u ≠ v := by
          rintro rfl
          exact hi_not (Relation.EqvGen.refl u)
        have hfu_ne : f u ≠ f v := fun h => hne_uv (f.injective h)
        -- Since ¬ G.Adj u v and f u ≠ f v, there exist TWO distinct coordinates where f u and f v differ
        have hex1 : ∃ j : Fin n, f u j ≠ f v j := by
          by_contra hall
          push Not at hall
          exact hfu_ne (funext hall)
        obtain ⟨j₁, hj₁⟩ := hex1
        have hex2 : ∃ j₂ : Fin n, j₂ ≠ j₁ ∧ f u j₂ ≠ f v j₂ := by
          by_contra hall
          push Not at hall
          apply hnot_adj
          rw [hf u v]
          refine ⟨j₁, hj₁, fun j hj => ?_⟩
          by_contra hne
          exact hj (hall j hne)
        obtain ⟨j₂, hj₂_ne, hj₂⟩ := hex2
        have hnot1 : ¬ (OMA.S_mo_348158.deleteColor color j₁).r u v :=
          fun hrel => hj₁ (hdel_eq j₁ hrel)
        have hnot2 : ¬ (OMA.S_mo_348158.deleteColor color j₂).r u v :=
          fun hrel => hj₂ (hdel_eq j₂ hrel)
        have heq1 : j₁ = i := hi_uniq j₁ hnot1
        have heq2 : j₂ = i := hi_uniq j₂ hnot2
        exact hj₂_ne (heq2.trans heq1.symm)
  · -- Backward: valid edge coloring → embedding into rook graph via quotient components
    rintro ⟨color, _, hsep, hadj_iff⟩
    have hfin_q : ∀ i : Fin n, Finite (Quotient (OMA.S_mo_348158.deleteColor color i)) :=
      fun i => Quotient.finite _
    have henc : ∀ i : Fin n, Nonempty (Quotient (OMA.S_mo_348158.deleteColor color i) ↪ ℕ) :=
      fun i => by
        haveI := hfin_q i
        obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin (Quotient (OMA.S_mo_348158.deleteColor color i))
        exact ⟨e.toEmbedding.trans Fin.valEmbedding⟩
    let enc : ∀ i : Fin n, Quotient (OMA.S_mo_348158.deleteColor color i) ↪ ℕ :=
      fun i => (henc i).some
    let fFun : V → (Fin n → ℕ) := fun u i => enc i (Quotient.mk (OMA.S_mo_348158.deleteColor color i) u)
    have hf_inj : Function.Injective fFun := by
      intro u v huv
      apply hsep u v
      intro i
      have hi : enc i (Quotient.mk _ u) = enc i (Quotient.mk _ v) := congrFun huv i
      exact Quotient.exact ((enc i).injective hi)
    refine ⟨⟨fFun, hf_inj⟩, fun u v => ?_⟩
    rw [hadj_iff u v]
    have hne_iff : ∀ i : Fin n, fFun u i ≠ fFun v i ↔ ¬ (OMA.S_mo_348158.deleteColor color i).r u v := by
      intro i
      constructor
      · intro hne hrel
        apply hne
        dsimp [fFun]
        rw [Quotient.sound hrel]
      · intro hnot heq
        apply hnot
        exact Quotient.exact ((enc i).injective heq)
    simp_rw [Function.Embedding.coeFn_mk, hne_iff]

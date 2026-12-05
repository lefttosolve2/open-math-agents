import OMAStatements.S_mo_334446

/-!
Proof of OMA.S_mo_334446 (Enforcing monotonicity in a functional equation).

The forward direction restricts a global monotone solution to any finite subset `S`.
For the converse, the product space `unitInterval → unitInterval` is compact by Tychonoff's
theorem. For each finite subset `S : Finset unitInterval`, the set of functions satisfying the
boundary conditions, monotonicity on `S`, and the fiber equation on `S` is closed and nonempty,
and finite intersections are nonempty via `Finset.biUnion`. Compactness yields a point in the
full intersection, giving a global monotone solution.
-/

theorem OMA.solution : type_of% @OMA.S_mo_334446.main := by
  intro f₁ f₂ hf₂
  constructor
  · rintro ⟨g, h0, h1, hmono, hfun⟩ S
    exact ⟨g, h0, h1, hmono.monotoneOn _, fun x _ => hfun x⟩
  · intro hfin
    let F : Finset unitInterval → Set (unitInterval → unitInterval) :=
      fun S => {g | g 0 = 0 ∧ g 1 = 1 ∧ MonotoneOn g (S : Set unitInterval) ∧
        ∀ x ∈ S, f₂ (g x) = f₁ x}
    have hclosed : ∀ S : Finset unitInterval, IsClosed (F S) := by
      intro S
      have hEq : F S =
          ({g : unitInterval → unitInterval | g 0 = 0} ∩
            {g : unitInterval → unitInterval | g 1 = 1}) ∩
          ((⋂ x : unitInterval, ⋂ y : unitInterval, ⋂ _ : x ∈ S, ⋂ _ : y ∈ S, ⋂ _ : x ≤ y,
              {g : unitInterval → unitInterval | g x ≤ g y}) ∩
            (⋂ x : unitInterval, ⋂ _ : x ∈ S,
              {g : unitInterval → unitInterval | f₂ (g x) = f₁ x})) := by
        ext g
        simp only [F, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Finset.mem_coe,
          MonotoneOn]
        tauto
      rw [hEq]
      refine ((isClosed_eq (continuous_apply 0) continuous_const).inter
        (isClosed_eq (continuous_apply 1) continuous_const)).inter ?_
      refine (isClosed_iInter fun x => isClosed_iInter fun y =>
        isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
          isClosed_le (continuous_apply x) (continuous_apply y)).inter ?_
      exact isClosed_iInter fun x => isClosed_iInter fun _ =>
        isClosed_eq (hf₂.comp (continuous_apply x)) continuous_const
    have hfin_nonempty : ∀ I : Finset (Finset unitInterval), (⋂ S ∈ I, F S).Nonempty := by
      intro I
      obtain ⟨g, h0, h1, hmono, hfun⟩ := hfin (I.biUnion id)
      refine ⟨g, Set.mem_iInter₂.mpr fun S hSI => ?_⟩
      refine ⟨h0, h1, ?_, fun x hx => hfun x (Finset.mem_biUnion.mpr ⟨S, hSI, hx⟩)⟩
      refine hmono.mono ?_
      simpa only [Finset.coe_biUnion, id_eq] using
        Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem id hSI)
    have hall : (⋂ S : Finset unitInterval, F S).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subfamily_closed F hclosed
        (by rw [Set.univ_inter]; exact h)
      obtain ⟨g, hg⟩ := hfin_nonempty I
      have hg' : g ∈ Set.univ ∩ ⋂ S ∈ I, F S := ⟨Set.mem_univ _, hg⟩
      rw [hI] at hg'
      exact hg'
    obtain ⟨g, hg⟩ := hall
    rw [Set.mem_iInter] at hg
    refine ⟨g, (hg ∅).1, (hg ∅).2.1, ?_, ?_⟩
    · intro x y hxy
      exact (hg {x, y}).2.2.1 (by simp) (by simp) hxy
    · intro x
      exact (hg {x}).2.2.2 x (by simp)

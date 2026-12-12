import OMAReductions.R_opg_exact_colorings_of_graphs_R2_H2_R1

-- Credit: @para1lel

/-!
A rainbow clique gives the triangular contribution to every palette. The
marked vertex contributes at most one additional color per designated spoke,
and its monochromatic tail contributes the base color. This supplies exact
countercolorings of all sizes for which those triangular intervals miss the
target palette.
-/

namespace OMA.R_opg_exact_colorings_of_graphs_R2_H2_R1_H3_R1

open OMA.S_opg_exact_colorings_of_graphs
open OMA.R_opg_exact_colorings_of_graphs_R2 (finite_color_check explicitPattern_avoids)

private abbrev Edges (α : Type) := {e : Sym2 α // ¬ e.IsDiag}
private abbrev Palette (t d : ℕ) := Unit ⊕ (Edges (Fin t) ⊕ Fin d)

private def spoke {t d : ℕ} (x : Fin t) : Palette t d :=
  if hx : x.val < d then .inr (.inr ⟨x.val, hx⟩) else .inl ()

private def pairColor {t d : ℕ} (_h : d ≤ t) :
    Option (Fin t) → Option (Fin t) → Palette t d
  | none, none => .inl ()
  | some x, none => spoke x
  | none, some x => spoke x
  | some x, some y =>
      if hxy : x ≠ y then .inr (.inl ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hxy⟩)
      else .inl ()

private def pattern {t d : ℕ} (h : d ≤ t) : Sym2 (Option (Fin t)) → Palette t d :=
  Sym2.lift ⟨pairColor h, by
    rintro (_ | x) (_ | y) <;> try rfl
    by_cases hxy : x = y
    · subst y; rfl
    · have hyx : y ≠ x := fun e => hxy e.symm
      simp [pairColor, hxy, hyx, Sym2.eq_swap]⟩

private def markedPalette {t d : ℕ} (h : d ≤ t) (U : Set (Option (Fin t))) : Set (Palette t d) :=
  {pattern h s(none, none)} ∪
    {k | ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ pattern h s(x, y) = k}

private theorem full_palette {t d : ℕ} (h : d ≤ t) : markedPalette h Set.univ = Set.univ := by
  ext k
  simp only [Set.mem_univ, iff_true, markedPalette, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_ofPred_eq, true_and]
  rcases k with u | (⟨e, he⟩ | i)
  · exact Or.inl (by cases u; rfl)
  · induction e using Sym2.inductionOn with
    | _ x y =>
      have hxy : x ≠ y := Sym2.mk_isDiag_iff.not.mp he
      right
      exact ⟨some x, some y, fun e => hxy (Option.some.inj e), by
        simp [pattern, pairColor, hxy]⟩
  · right
    refine ⟨none, some (Fin.castLE h i), by simp, ?_⟩
    simp [pattern, pairColor, spoke, i.isLt]

private def cliqueColor {t d : ℕ} {A : Set (Fin t)} (e : Edges A) : Palette t d :=
  .inr (.inl ⟨e.1.map Subtype.val, fun he => e.2 ((Sym2.isDiag_map Subtype.val_injective).mp he)⟩)

private theorem cliqueColor_injective {t d : ℕ} {A : Set (Fin t)} :
    Function.Injective (cliqueColor (d := d) (A := A)) := by
  intro x y h
  apply Subtype.ext
  apply Sym2.map.injective Subtype.val_injective
  exact congrArg Subtype.val (Sum.inl.inj (Sum.inr.inj h))

private theorem palette_card {t d : ℕ} (h : d ≤ t) (U : Set (Option (Fin t)))
    (hm : none ∈ U) :
    ∃ k ≤ t, ∃ j ≤ min d k, (markedPalette h U).ncard = 1 + k.choose 2 + j := by
  classical
  let A : Set (Fin t) := {x | some x ∈ U}
  let B : Set (Fin d) := {i | some (Fin.castLE h i) ∈ U}
  let core : Set (Palette t d) := cliqueColor (A := A) '' Set.univ
  let star : Set (Palette t d) := (fun i => Sum.inr (Sum.inr i)) '' B
  have form : markedPalette h U = insert (.inl ()) (core ∪ star) := by
    ext k
    change (k = .inl () ∨ ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ pairColor h x y = k) ↔ _
    simp only [Set.mem_insert_iff, Set.mem_union, core, star, Set.mem_image, Set.mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨x, hx, y, hy, hxy, rfl⟩)
      · exact Or.inl rfl
      · cases x with
        | none =>
          cases y with
          | none => exact (hxy rfl).elim
          | some y =>
            by_cases hd : y.val < d
            · exact Or.inr (Or.inr ⟨⟨y.val, hd⟩, hy, by simp [pairColor, spoke, hd]⟩)
            · exact Or.inl (by simp [pairColor, spoke, hd])
        | some x =>
          cases y with
          | none =>
            by_cases hd : x.val < d
            · exact Or.inr (Or.inr ⟨⟨x.val, hd⟩, hx, by simp [pairColor, spoke, hd]⟩)
            · exact Or.inl (by simp [pairColor, spoke, hd])
          | some y =>
            have hne : x ≠ y := fun e => hxy (congrArg some e)
            have hneA : (⟨x, hx⟩ : A) ≠ ⟨y, hy⟩ := fun e => hne (congrArg Subtype.val e)
            exact Or.inr (Or.inl ⟨⟨s(⟨x, hx⟩, ⟨y, hy⟩), Sym2.mk_isDiag_iff.not.mpr hneA⟩,
              by simp [cliqueColor, pairColor, hne]⟩)
    · rintro (rfl | ⟨⟨e, he⟩, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact Or.inl rfl
      · induction e using Sym2.inductionOn with
        | _ x y =>
          have hxy : x.val ≠ y.val := fun e => he (Sym2.mk_isDiag_iff.mpr (Subtype.ext e))
          exact Or.inr ⟨some x.val, x.property, some y.val, y.property,
            fun e => hxy (Option.some.inj e), by simp [pairColor, cliqueColor, hxy]⟩
      · exact Or.inr ⟨none, hm, some (Fin.castLE h i), hi, by simp,
          by simp [pairColor, spoke, i.isLt]⟩
  have hbase : (Sum.inl () : Palette t d) ∉ core ∪ star := by
    rintro (⟨x, _, hx⟩ | ⟨x, _, hx⟩) <;> cases hx
  have hdisj : Disjoint core star := by
    rw [Set.disjoint_left]
    rintro _ ⟨e, _, rfl⟩ ⟨i, _, hi⟩
    simp [cliqueColor] at hi
  have spokes_le_selected : B.ncard ≤ A.ncard := by
    let f : B → A := fun i => ⟨Fin.castLE h i.val, i.property⟩
    exact Nat.card_le_card_of_injective f fun i j eq =>
      Subtype.ext (Fin.ext (congrArg (fun x : A => x.val.val) eq))
  refine ⟨A.ncard, by simpa using A.ncard_le_card, B.ncard,
    le_min (by simpa using B.ncard_le_card) spokes_le_selected, ?_⟩
  rw [form, Set.ncard_insert_of_notMem hbase, Set.ncard_union_eq hdisj]
  have hcore : core.ncard = A.ncard.choose 2 := by
    rw [Set.ncard_image_of_injective _ cliqueColor_injective, Set.ncard_univ,
      Sym2.natCard_subtype_not_diag]
    rfl
  have hstar : star.ncard = B.ncard :=
    Set.ncard_image_of_injective _ fun _ _ e => Sum.inr.inj (Sum.inr.inj e)
  rw [hcore, hstar]
  omega

private def Gap (c m : ℕ) : Prop :=
  ∃ t d : ℕ, d ≤ t ∧ c = 1 + t.choose 2 + d ∧
    ∀ k ≤ t, ∀ j ≤ min d k, m ≠ 1 + k.choose 2 + j

private theorem gap_avoids {c m : ℕ} (gap : Gap c m) : ¬ P c m := by
  classical
  obtain ⟨t, d, h, hc, gap⟩ := gap
  have card : Fintype.card (Palette t d) = c := by
    rw [hc, Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, Sym2.card_subtype_not_diag,
      Fintype.card_fin, Fintype.card_fin]
    omega
  let e := Fintype.equivFinOfCardEq card
  let code := e ∘ pattern h
  have image (U : Finset (Option (Fin t))) :
      ((↑(insert (code s(none, none))
        (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => code s(p.1, p.2))) : Set (Fin c))) =
      e '' markedPalette h (U : Set (Option (Fin t))) := by
    rw [finite_color_check]
    ext k
    simp only [markedPalette, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      Set.mem_image, code, Function.comp_apply]
    constructor
    · rintro (rfl | ⟨x, hx, y, hy, hxy, rfl⟩)
      · exact ⟨_, Or.inl rfl, rfl⟩
      · exact ⟨_, Or.inr ⟨x, hx, y, hy, hxy, rfl⟩, rfl⟩
    · rintro ⟨_, rfl | ⟨x, hx, y, hy, hxy, rfl⟩, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨x, hx, y, hy, hxy, rfl⟩
  apply explicitPattern_avoids code
  · apply Finset.coe_injective
    rw [image, Finset.coe_univ, full_palette h, Set.image_univ, e.range_eq_univ,
      Finset.coe_univ]
  · intro U hU hcU
    have hcount := congrArg Set.ncard (image U)
    rw [Set.ncard_coe_finset, Set.ncard_image_of_injective _ e.injective, hcU] at hcount
    obtain ⟨k, hk, j, hj, count⟩ := palette_card h (U : Set (Option (Fin t))) hU
    exact gap k hk j hj (hcount.trans count)

/-- The residual far range with a target equal to one plus a triangular number. -/
def H1 : Prop :=
  ∀ c m : ℕ, 10 < c → 3 ≤ m → 5*m < 2*c →
    ¬ (∃ k : ℕ, (m = k+1 ∨ m = k+2) ∧ ¬ ∃ n a b : ℕ,
        4*a+6*b ≤ n ∧ k+3*a+8*b = n*(n-1)/2) →
    (∃ k : ℕ, m = 1 + k.choose 2) → ¬ P c m

/-- The residual far range with a nontriangular shifted target outside the proved gaps. -/
def H2 : Prop :=
  ∀ c m : ℕ, 10 < c → 3 ≤ m → 5*m < 2*c →
    ¬ (∃ k : ℕ, (m = k+1 ∨ m = k+2) ∧ ¬ ∃ n a b : ℕ,
        4*a+6*b ≤ n ∧ k+3*a+8*b = n*(n-1)/2) →
    (¬ ∃ k : ℕ, m = 1 + k.choose 2) → ¬ Gap c m → ¬ P c m

theorem main : H1 → H2 → OMA.R_opg_exact_colorings_of_graphs_R2_H2_R1.H3 := by
  intro h1 h2 c m hc hm hfar huniform
  by_cases gap : Gap c m
  · exact gap_avoids gap
  by_cases tri : ∃ k : ℕ, m = 1 + k.choose 2
  · exact h1 c m hc hm hfar huniform tri
  · exact h2 c m hc hm hfar huniform tri gap

end OMA.R_opg_exact_colorings_of_graphs_R2_H2_R1_H3_R1

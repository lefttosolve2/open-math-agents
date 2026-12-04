import OMAStatements.S_mo_295340

open OMA.S_mo_295340

private def isL {α β : Type*} : α ⊕ β → Bool
  | .inl _ => true
  | .inr _ => false

private lemma isL_ne_of_subdivide_adj {V : Type*} {G : Digraph V} {x y : V ⊕ Arc G}
    (h : (subdivide G).Adj x y) : isL x = !isL y := by
  cases x <;> cases y <;> simp [subdivide, isL] at h ⊢

private lemma subdivide_adj_inr_iff {V : Type*} {G : Digraph V} (a : Arc G) (y : V ⊕ Arc G) :
    (subdivide G).Adj (.inr a) y ↔ y = .inl a.val.2 := by
  cases y with
  | inl v => simp [subdivide, eq_comm]
  | inr b => simp [subdivide]

private lemma subdivide_adj_to_inr_iff {V : Type*} {G : Digraph V} (y : V ⊕ Arc G) (a : Arc G) :
    (subdivide G).Adj y (.inr a) ↔ y = .inl a.val.1 := by
  cases y with
  | inl v => simp [subdivide]
  | inr b => simp [subdivide]

private lemma existsUnique_out_of_swapped {V W : Type*} {G : Digraph V} {H : Digraph W}
    (φ : (subdivide G).Adj ≃r (subdivide H).Adj) {x : V ⊕ Arc G}
    (hswap : isL (φ x) ≠ isL x) : ∃! y, (subdivide G).Adj x y := by
  cases x with
  | inr a =>
    refine ⟨.inl a.val.2, ?_, ?_⟩
    · simp [subdivide]
    · intro y hy
      exact (subdivide_adj_inr_iff a y).mp hy
  | inl v =>
    cases hφ : φ (.inl v) with
    | inl w =>
      exfalso
      exact hswap (by simp [hφ, isL])
    | inr b =>
      refine ⟨φ.symm (.inl b.val.2), ?_, ?_⟩
      · dsimp only
        rw [← φ.map_rel_iff, hφ, φ.apply_symm_apply]
        simp [subdivide]
      · intro y hy
        have hy' : (subdivide H).Adj (.inr b) (φ y) := by
          rw [← hφ]
          exact φ.map_rel_iff.mpr hy
        have hEq := (subdivide_adj_inr_iff b (φ y)).mp hy'
        exact φ.injective (by rw [hEq, φ.apply_symm_apply])

private lemma existsUnique_in_of_swapped {V W : Type*} {G : Digraph V} {H : Digraph W}
    (φ : (subdivide G).Adj ≃r (subdivide H).Adj) {x : V ⊕ Arc G}
    (hswap : isL (φ x) ≠ isL x) : ∃! y, (subdivide G).Adj y x := by
  cases x with
  | inr a =>
    refine ⟨.inl a.val.1, ?_, ?_⟩
    · simp [subdivide]
    · intro y hy
      exact (subdivide_adj_to_inr_iff y a).mp hy
  | inl v =>
    cases hφ : φ (.inl v) with
    | inl w =>
      exfalso
      exact hswap (by simp [hφ, isL])
    | inr b =>
      refine ⟨φ.symm (.inl b.val.1), ?_, ?_⟩
      · dsimp only
        rw [← φ.map_rel_iff, hφ, φ.apply_symm_apply]
        simp [subdivide]
      · intro y hy
        have hy' : (subdivide H).Adj (φ y) (.inr b) := by
          rw [← hφ]
          exact φ.map_rel_iff.mpr hy
        have hEq := (subdivide_adj_to_inr_iff (φ y) b).mp hy'
        exact φ.injective (by rw [hEq, φ.apply_symm_apply])

private lemma preserves_side_iff_of_adj {V W : Type*} {G : Digraph V} {H : Digraph W}
    (φ : (subdivide G).Adj ≃r (subdivide H).Adj) {x y : V ⊕ Arc G}
    (h : (subdivide G).Adj x y) : (isL (φ x) = isL x) ↔ (isL (φ y) = isL y) := by
  have h1 := isL_ne_of_subdivide_adj h
  have h2 := isL_ne_of_subdivide_adj (φ.map_rel_iff.mpr h)
  cases hx : isL x <;> cases hy : isL y <;> cases hpx : isL (φ x) <;> cases hpy : isL (φ y) <;>
    simp_all

private def forward_iso {V W : Type*} {G : Digraph V} {H : Digraph W}
    (e : G.Adj ≃r H.Adj) : (subdivide G).Adj ≃r (subdivide H).Adj := by
  let eArc : Arc G ≃ Arc H :=
    { toFun := fun a => ⟨(e a.val.1, e a.val.2), e.map_rel_iff.mpr a.property⟩
      invFun := fun b => ⟨(e.symm b.val.1, e.symm b.val.2), by
        have h := b.property
        rw [← e.apply_symm_apply b.val.1, ← e.apply_symm_apply b.val.2] at h
        exact e.map_rel_iff.mp h⟩
      left_inv := fun ⟨⟨u, v⟩, _⟩ => Subtype.ext (Prod.ext (e.symm_apply_apply u) (e.symm_apply_apply v))
      right_inv := fun ⟨⟨u, v⟩, _⟩ => Subtype.ext (Prod.ext (e.apply_symm_apply u) (e.apply_symm_apply v)) }
  refine
    { toEquiv := Equiv.sumCongr e.toEquiv eArc
      map_rel_iff' := ?_ }
  intro x y
  cases x with
  | inl u =>
    cases y with
    | inl v => simp [subdivide]
    | inr a =>
      change e u = e a.val.1 ↔ u = a.val.1
      exact e.injective.eq_iff
  | inr a =>
    cases y with
    | inl v =>
      change e a.val.2 = e v ↔ a.val.2 = v
      exact e.injective.eq_iff
    | inr b => simp [subdivide]

private noncomputable def shiftStep {V W : Type*} {G : Digraph V} {H : Digraph W}
    (φ : (subdivide G).Adj ≃r (subdivide H).Adj) (x : V ⊕ Arc G) : V ⊕ Arc G :=
  if h : isL (φ x) = isL x then x else Classical.choose (existsUnique_out_of_swapped φ h)

private noncomputable def shiftPrev {V W : Type*} {G : Digraph V} {H : Digraph W}
    (φ : (subdivide G).Adj ≃r (subdivide H).Adj) (x : V ⊕ Arc G) : V ⊕ Arc G :=
  if h : isL (φ x) = isL x then x else Classical.choose (existsUnique_in_of_swapped φ h)

private lemma shiftStep_of_eq {V W : Type*} {G : Digraph V} {H : Digraph W}
    (φ : (subdivide G).Adj ≃r (subdivide H).Adj) {x : V ⊕ Arc G}
    (h : isL (φ x) = isL x) : shiftStep φ x = x := dif_pos h

private lemma shiftPrev_of_eq {V W : Type*} {G : Digraph V} {H : Digraph W}
    (φ : (subdivide G).Adj ≃r (subdivide H).Adj) {x : V ⊕ Arc G}
    (h : isL (φ x) = isL x) : shiftPrev φ x = x := dif_pos h

private lemma shiftStep_adj {V W : Type*} {G : Digraph V} {H : Digraph W}
    (φ : (subdivide G).Adj ≃r (subdivide H).Adj) {x : V ⊕ Arc G}
    (h : isL (φ x) ≠ isL x) : (subdivide G).Adj x (shiftStep φ x) := by
  unfold shiftStep
  rw [dif_neg h]
  exact (Classical.choose_spec (existsUnique_out_of_swapped φ h)).1

private lemma shiftStep_uniq {V W : Type*} {G : Digraph V} {H : Digraph W}
    (φ : (subdivide G).Adj ≃r (subdivide H).Adj) {x y : V ⊕ Arc G}
    (h : isL (φ x) ≠ isL x) (hxy : (subdivide G).Adj x y) : y = shiftStep φ x := by
  unfold shiftStep
  rw [dif_neg h]
  exact (Classical.choose_spec (existsUnique_out_of_swapped φ h)).2 y hxy

private lemma shiftPrev_adj {V W : Type*} {G : Digraph V} {H : Digraph W}
    (φ : (subdivide G).Adj ≃r (subdivide H).Adj) {x : V ⊕ Arc G}
    (h : isL (φ x) ≠ isL x) : (subdivide G).Adj (shiftPrev φ x) x := by
  unfold shiftPrev
  rw [dif_neg h]
  exact (Classical.choose_spec (existsUnique_in_of_swapped φ h)).1

private lemma shiftPrev_uniq {V W : Type*} {G : Digraph V} {H : Digraph W}
    (φ : (subdivide G).Adj ≃r (subdivide H).Adj) {x y : V ⊕ Arc G}
    (h : isL (φ x) ≠ isL x) (hyx : (subdivide G).Adj y x) : y = shiftPrev φ x := by
  unfold shiftPrev
  rw [dif_neg h]
  exact (Classical.choose_spec (existsUnique_in_of_swapped φ h)).2 y hyx

private lemma shiftStep_pres {V W : Type*} {G : Digraph V} {H : Digraph W}
    (φ : (subdivide G).Adj ≃r (subdivide H).Adj) (x : V ⊕ Arc G) :
    (isL (φ (shiftStep φ x)) = isL (shiftStep φ x)) ↔ (isL (φ x) = isL x) := by
  by_cases h : isL (φ x) = isL x
  · rw [shiftStep_of_eq φ h]
  · exact (preserves_side_iff_of_adj φ (shiftStep_adj φ h)).symm

private lemma shiftPrev_pres {V W : Type*} {G : Digraph V} {H : Digraph W}
    (φ : (subdivide G).Adj ≃r (subdivide H).Adj) (x : V ⊕ Arc G) :
    (isL (φ (shiftPrev φ x)) = isL (shiftPrev φ x)) ↔ (isL (φ x) = isL x) := by
  by_cases h : isL (φ x) = isL x
  · rw [shiftPrev_of_eq φ h]
  · exact preserves_side_iff_of_adj φ (shiftPrev_adj φ h)

private lemma backward_iso {V W : Type*} {G : Digraph V} {H : Digraph W}
    (φ : (subdivide G).Adj ≃r (subdivide H).Adj) : Nonempty (G.Adj ≃r H.Adj) := by
  have hleft : Function.LeftInverse (shiftPrev φ) (shiftStep φ) := by
    intro x
    by_cases h : isL (φ x) = isL x
    · rw [shiftStep_of_eq φ h, shiftPrev_of_eq φ h]
    · have hs : isL (φ (shiftStep φ x)) ≠ isL (shiftStep φ x) := mt (shiftStep_pres φ x).mp h
      exact (shiftPrev_uniq φ hs (shiftStep_adj φ h)).symm
  have hright : Function.RightInverse (shiftPrev φ) (shiftStep φ) := by
    intro x
    by_cases h : isL (φ x) = isL x
    · rw [shiftPrev_of_eq φ h, shiftStep_of_eq φ h]
    · have hp : isL (φ (shiftPrev φ x)) ≠ isL (shiftPrev φ x) := mt (shiftPrev_pres φ x).mp h
      exact (shiftStep_uniq φ hp (shiftPrev_adj φ h)).symm
  let stepEquiv : (V ⊕ Arc G) ≃ (V ⊕ Arc G) := ⟨shiftStep φ, shiftPrev φ, hleft, hright⟩
  let stepIso : (subdivide G).Adj ≃r (subdivide G).Adj :=
    { toEquiv := stepEquiv
      map_rel_iff' := by
        intro x y
        change (subdivide G).Adj (shiftStep φ x) (shiftStep φ y) ↔ (subdivide G).Adj x y
        by_cases hx : isL (φ x) = isL x
        · by_cases hy : isL (φ y) = isL y
          · rw [shiftStep_of_eq φ hx, shiftStep_of_eq φ hy]
          · constructor
            · intro h
              have hiff := preserves_side_iff_of_adj φ h
              rw [shiftStep_pres φ x, shiftStep_pres φ y] at hiff
              exact absurd (hiff.mp hx) hy
            · intro h
              exact absurd ((preserves_side_iff_of_adj φ h).mp hx) hy
        · by_cases hy : isL (φ y) = isL y
          · constructor
            · intro h
              have hiff := preserves_side_iff_of_adj φ h
              rw [shiftStep_pres φ x, shiftStep_pres φ y] at hiff
              exact absurd (hiff.mpr hy) hx
            · intro h
              exact absurd ((preserves_side_iff_of_adj φ h).mpr hy) hx
          · have hsx : isL (φ (shiftStep φ x)) ≠ isL (shiftStep φ x) :=
              mt (shiftStep_pres φ x).mp hx
            constructor
            · intro h
              have heq : shiftStep φ y = shiftStep φ (shiftStep φ x) := shiftStep_uniq φ hsx h
              have hyx : y = shiftStep φ x := stepEquiv.injective heq
              rw [hyx]
              exact shiftStep_adj φ hx
            · intro h
              have hyx : y = shiftStep φ x := shiftStep_uniq φ hx h
              rw [hyx]
              exact shiftStep_adj φ hsx }
  let ψ : (subdivide G).Adj ≃r (subdivide H).Adj := stepIso.trans φ
  have hψ_side : ∀ x, isL (ψ x) = isL x := by
    intro x
    change isL (φ (shiftStep φ x)) = isL x
    by_cases h : isL (φ x) = isL x
    · rw [shiftStep_of_eq φ h, h]
    · have hadj := shiftStep_adj φ h
      have h1 := isL_ne_of_subdivide_adj hadj
      have h2 := isL_ne_of_subdivide_adj (φ.map_rel_iff.mpr hadj)
      cases hx : isL x <;> cases hs : isL (shiftStep φ x) <;> cases hpx : isL (φ x) <;>
        cases hps : isL (φ (shiftStep φ x)) <;> simp_all
  have hψ_inl : ∀ v : V, ∃ w : W, ψ (.inl v) = .inl w := by
    intro v
    cases h : ψ (.inl v) with
    | inl w => exact ⟨w, rfl⟩
    | inr b =>
      have := hψ_side (.inl v)
      rw [h] at this
      simp [isL] at this
  have hψ_symm_inl : ∀ w : W, ∃ v : V, ψ.symm (.inl w) = .inl v := by
    intro w
    cases h : ψ.symm (.inl w) with
    | inl v => exact ⟨v, rfl⟩
    | inr a =>
      have := hψ_side (ψ.symm (.inl w))
      rw [ψ.apply_symm_apply, h] at this
      simp [isL] at this
  let f : V → W := fun v => Classical.choose (hψ_inl v)
  let g : W → V := fun w => Classical.choose (hψ_symm_inl w)
  have hf : ∀ v, ψ (.inl v) = .inl (f v) := fun v => Classical.choose_spec (hψ_inl v)
  have hg : ∀ w, ψ.symm (.inl w) = .inl (g w) := fun w => Classical.choose_spec (hψ_symm_inl w)
  have hfg : Function.LeftInverse g f := by
    intro v
    have h1 : Sum.inl (g (f v)) = (Sum.inl v : V ⊕ Arc G) := by
      rw [← hg (f v), ← hf v, ψ.symm_apply_apply]
    exact Sum.inl.inj h1
  have hgf : Function.RightInverse g f := by
    intro w
    have h1 : Sum.inl (f (g w)) = (Sum.inl w : W ⊕ Arc H) := by
      rw [← hf (g w), ← hg w, ψ.apply_symm_apply]
    exact Sum.inl.inj h1
  have hadj_iff_two_step_G : ∀ u v : V,
      G.Adj u v ↔ ∃ y : V ⊕ Arc G, (subdivide G).Adj (.inl u) y ∧ (subdivide G).Adj y (.inl v) := by
    intro u v
    constructor
    · intro h
      exact ⟨.inr ⟨(u, v), h⟩, rfl, rfl⟩
    · rintro ⟨y, h1, h2⟩
      cases y with
      | inl _ => simp [subdivide] at h1
      | inr a =>
        simp only [subdivide] at h1 h2
        rw [h1, ← h2]
        exact a.property
  have hadj_iff_two_step_H : ∀ u v : W,
      H.Adj u v ↔ ∃ z : W ⊕ Arc H, (subdivide H).Adj (.inl u) z ∧ (subdivide H).Adj z (.inl v) := by
    intro u v
    constructor
    · intro h
      exact ⟨.inr ⟨(u, v), h⟩, rfl, rfl⟩
    · rintro ⟨z, h1, h2⟩
      cases z with
      | inl _ => simp [subdivide] at h1
      | inr b =>
        simp only [subdivide] at h1 h2
        rw [h1, ← h2]
        exact b.property
  refine ⟨⟨⟨f, g, hfg, hgf⟩, ?_⟩⟩
  intro u v
  change H.Adj (f u) (f v) ↔ G.Adj u v
  rw [hadj_iff_two_step_H, hadj_iff_two_step_G]
  constructor
  · rintro ⟨z, h1, h2⟩
    refine ⟨ψ.symm z, ?_, ?_⟩
    · rw [← ψ.map_rel_iff, hf u, ψ.apply_symm_apply]
      exact h1
    · rw [← ψ.map_rel_iff, hf v, ψ.apply_symm_apply]
      exact h2
  · rintro ⟨y, h1, h2⟩
    refine ⟨ψ y, ?_, ?_⟩
    · rw [← hf u]
      exact ψ.map_rel_iff.mpr h1
    · rw [← hf v]
      exact ψ.map_rel_iff.mpr h2

theorem OMA.solution : type_of% @OMA.S_mo_295340.main := by
  intro V W _ _ G H
  constructor
  · rintro ⟨e⟩
    exact ⟨forward_iso e⟩
  · rintro ⟨φ⟩
    exact backward_iso φ

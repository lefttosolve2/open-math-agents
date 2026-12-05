import OMAStatements.S_mo_365434

/-!
# Proof for MathOverflow 365434

For a free distributive lattice `L` on 3 generators `g 0, g 1, g 2`, `L` is isomorphic to
`FDL3`, the sublattice of non-constant monotone Boolean functions `(Fin 3 → Bool) → Bool`,
via evaluation and disjunctive normal form (`dnf`). Under this isomorphism, the automorphism
`α` fixing `g 0` and swapping `g 1 ↔ g 2` induces coordinate permutation `Equiv.swap 1 2`.
Every `α`-invariant element of `FDL3` is one of 8 elements generated as a lattice by
`x₀ = g 0`, `m₀ = g 1 ⊓ g 2`, `j₀ = g 1 ⊔ g 2`. Since `m₀ ≤ j₀`, lattice homomorphisms from
`fixedSublattice α` into `Bool` are in bijection with triples `(p, q, r) ∈ Bool³` satisfying
`q ≤ r`, so there are exactly `6` such homomorphisms. If `fixedSublattice α` were free on
some `X`, `LatticeHom (fixedSublattice α) Bool ≃ (X → Bool)` would give `2 ^ |X| = 6`,
contradiction.
-/

namespace OMA.S_mo_365434_Proof

open OMA.S_mo_365434 (IsFree fixedSublattice)

private abbrev B3 := Fin 3 → Bool

private def fdl3Sub : Sublattice (B3 → Bool) where
  carrier := {f | Monotone f ∧ f (fun _ => false) = false ∧ f (fun _ => true) = true}
  supClosed' a ha b hb := by
    refine ⟨fun _ _ h => sup_le_sup (ha.1 h) (hb.1 h), ?_, ?_⟩
    · show a (fun _ => false) ⊔ b (fun _ => false) = false
      rw [ha.2.1, hb.2.1, sup_idem]
    · show a (fun _ => true) ⊔ b (fun _ => true) = true
      rw [ha.2.2, hb.2.2, sup_idem]
  infClosed' a ha b hb := by
    refine ⟨fun _ _ h => inf_le_inf (ha.1 h) (hb.1 h), ?_, ?_⟩
    · show a (fun _ => false) ⊓ b (fun _ => false) = false
      rw [ha.2.1, hb.2.1, inf_idem]
    · show a (fun _ => true) ⊓ b (fun _ => true) = true
      rw [ha.2.2, hb.2.2, inf_idem]

private abbrev FDL3 := ↥fdl3Sub

private def proj (i : Fin 3) : FDL3 :=
  ⟨fun v => v i, ⟨fun _ _ h => h i, rfl, rfl⟩⟩

private def trueSet (f : FDL3) : Finset B3 :=
  Finset.univ.filter fun v => f.1 v = true

private lemma trueSet_nonempty (f : FDL3) : (trueSet f).Nonempty :=
  ⟨fun _ => true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.2.2.2⟩⟩

private def coordSet (v : B3) : Finset (Fin 3) :=
  Finset.univ.filter fun i => v i = true

private lemma coordSet_nonempty_of_mem {f : FDL3} {v : B3} (hv : v ∈ trueSet f) :
    (coordSet v).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hv0 : v = fun _ => false := by
    ext i
    have hi : i ∉ coordSet v := by rw [h]; exact Finset.notMem_empty i
    simp only [coordSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Bool.eq_false_iff.mpr hi
  have hf := (Finset.mem_filter.mp hv).2
  rw [hv0, f.2.2.1] at hf
  exact Bool.false_ne_true hf

private noncomputable def meet {L : Type} [DistribLattice L] (g : Fin 3 → L) (v : B3) : L :=
  if h : (coordSet v).Nonempty then (coordSet v).inf' h g else g 0

private lemma meet_sup {L : Type} [DistribLattice L] (g : Fin 3 → L) {v w : B3}
    (hv : (coordSet v).Nonempty) (hw : (coordSet w).Nonempty) :
    meet g (v ⊔ w) = meet g v ⊓ meet g w := by
  have hvw : (coordSet (v ⊔ w)).Nonempty := by
    rcases hv with ⟨i, hi⟩
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩
    have hi' : v i = true := (Finset.mem_filter.mp hi).2
    show (v i || w i) = true
    rw [hi', Bool.true_or]
  rw [meet, dif_pos hvw, meet, dif_pos hv, meet, dif_pos hw]
  refine le_antisymm ?_ ?_
  · refine le_inf ?_ ?_
    · refine Finset.le_inf' _ _ fun i hi => ?_
      refine Finset.inf'_le g (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩)
      have hi' : v i = true := (Finset.mem_filter.mp hi).2
      show (v i || w i) = true
      rw [hi', Bool.true_or]
    · refine Finset.le_inf' _ _ fun i hi => ?_
      refine Finset.inf'_le g (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩)
      have hi' : w i = true := (Finset.mem_filter.mp hi).2
      show (v i || w i) = true
      rw [hi', Bool.or_true]
  · refine Finset.le_inf' _ _ fun i hi => ?_
    have hi' : (v i || w i) = true := (Finset.mem_filter.mp hi).2
    rcases Bool.or_eq_true_iff.mp hi' with hvi | hwi
    · exact inf_le_of_left_le (Finset.inf'_le g (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩))
    · exact inf_le_of_right_le (Finset.inf'_le g (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hwi⟩))

private noncomputable def dnf {L : Type} [DistribLattice L] (g : Fin 3 → L) (f : FDL3) : L :=
  (trueSet f).sup' (trueSet_nonempty f) (meet g)

private lemma dnf_sup {L : Type} [DistribLattice L] (g : Fin 3 → L) (f₁ f₂ : FDL3) :
    dnf g (f₁ ⊔ f₂) = dnf g f₁ ⊔ dnf g f₂ := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun v hv => ?_
    have hv' : (f₁.1 v || f₂.1 v) = true := (Finset.mem_filter.mp hv).2
    rcases Bool.or_eq_true_iff.mp hv' with h1 | h2
    · exact le_sup_of_le_left (Finset.le_sup' (meet g) (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h1⟩))
    · exact le_sup_of_le_right (Finset.le_sup' (meet g) (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h2⟩))
  · refine sup_le ?_ ?_
    · refine Finset.sup'_le _ _ fun v hv => ?_
      have hv' : f₁.1 v = true := (Finset.mem_filter.mp hv).2
      refine Finset.le_sup' (meet g) (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩)
      show (f₁.1 v || f₂.1 v) = true
      rw [hv', Bool.true_or]
    · refine Finset.sup'_le _ _ fun v hv => ?_
      have hv' : f₂.1 v = true := (Finset.mem_filter.mp hv).2
      refine Finset.le_sup' (meet g) (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩)
      show (f₁.1 v || f₂.1 v) = true
      rw [hv', Bool.or_true]

private lemma dnf_inf {L : Type} [DistribLattice L] (g : Fin 3 → L) (f₁ f₂ : FDL3) :
    dnf g (f₁ ⊓ f₂) = dnf g f₁ ⊓ dnf g f₂ := by
  refine le_antisymm ?_ ?_
  · refine le_inf ?_ ?_
    · refine Finset.sup'_le _ _ fun v hv => ?_
      have hv' : (f₁.1 v && f₂.1 v) = true := (Finset.mem_filter.mp hv).2
      exact Finset.le_sup' (meet g)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Bool.and_eq_true _ _ |>.mp hv').1⟩)
    · refine Finset.sup'_le _ _ fun v hv => ?_
      have hv' : (f₁.1 v && f₂.1 v) = true := (Finset.mem_filter.mp hv).2
      exact Finset.le_sup' (meet g)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Bool.and_eq_true _ _ |>.mp hv').2⟩)
  · dsimp [dnf]
    refine Finset.sup'_induction (trueSet_nonempty f₁) (meet g)
      (p := fun a => a ⊓ (trueSet f₂).sup' (trueSet_nonempty f₂) (meet g) ≤ dnf g (f₁ ⊓ f₂)) ?_ ?_
    · intro x hx y hy
      rw [inf_sup_right]
      exact sup_le hx hy
    · intro v hv
      refine Finset.sup'_induction (trueSet_nonempty f₂) (meet g)
        (p := fun b => meet g v ⊓ b ≤ dnf g (f₁ ⊓ f₂)) ?_ ?_
      · intro x hx y hy
        rw [inf_sup_left]
        exact sup_le hx hy
      · intro w hw
        have hcv : (coordSet v).Nonempty := coordSet_nonempty_of_mem hv
        have hcw : (coordSet w).Nonempty := coordSet_nonempty_of_mem hw
        rw [← meet_sup g hcv hcw]
        have hmem : v ⊔ w ∈ trueSet (f₁ ⊓ f₂) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hv1 : f₁.1 v = true := (Finset.mem_filter.mp hv).2
          have hw2 : f₂.1 w = true := (Finset.mem_filter.mp hw).2
          have h1 : f₁.1 (v ⊔ w) = true :=
            eq_true_of_ne_false fun h => by
              have hle := f₁.2.1 (le_sup_left : v ≤ v ⊔ w)
              rw [hv1, h] at hle
              exact absurd hle (by decide)
          have h2 : f₂.1 (v ⊔ w) = true :=
            eq_true_of_ne_false fun h => by
              have hle := f₂.2.1 (le_sup_right : w ≤ v ⊔ w)
              rw [hw2, h] at hle
              exact absurd hle (by decide)
          show (f₁.1 (v ⊔ w) && f₂.1 (v ⊔ w)) = true
          rw [h1, h2, Bool.and_self]
        exact Finset.le_sup' (meet g) hmem

private noncomputable def dnfHom {L : Type} [DistribLattice L] (g : Fin 3 → L) :
    LatticeHom FDL3 L where
  toFun := dnf g
  map_sup' := dnf_sup g
  map_inf' := dnf_inf g

private lemma dnf_proj {L : Type} [DistribLattice L] (g : Fin 3 → L) (i : Fin 3) :
    dnfHom g (proj i) = g i := by
  dsimp [dnfHom, dnf]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun v hv => ?_
    have hv' : v i = true := (Finset.mem_filter.mp hv).2
    have hcv : (coordSet v).Nonempty := coordSet_nonempty_of_mem hv
    rw [meet, dif_pos hcv]
    exact Finset.inf'_le g (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hv'⟩)
  · let v₀ : B3 := fun j => decide (j = i)
    have hv₀ : v₀ ∈ trueSet (proj i) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, ?_⟩
      simp [proj, v₀]
    have hcv₀ : coordSet v₀ = {i} := by
      ext j
      simp [coordSet, v₀]
    have hne : (coordSet v₀).Nonempty := by rw [hcv₀]; exact Finset.singleton_nonempty i
    have hmeet : meet g v₀ = g i := by
      rw [meet, dif_pos hne]
      simp [hcv₀]
    calc g i = meet g v₀ := hmeet.symm
      _ ≤ dnfHom g (proj i) := Finset.le_sup' (meet g) hv₀

private lemma fdl3_sup'_apply {α : Type} (s : Finset α) (hs : s.Nonempty) (F : α → FDL3) (v : B3) :
    (s.sup' hs F).1 v = true ↔ ∃ a ∈ s, (F a).1 v = true := by
  constructor
  · intro h
    refine Finset.sup'_induction hs F (p := fun x => x.1 v = true → ∃ a ∈ s, (F a).1 v = true)
      ?_ ?_ h
    · intro x hx y hy hxy
      rcases Bool.or_eq_true_iff.mp hxy with hx' | hy'
      · exact hx hx'
      · exact hy hy'
    · intro a ha ha'
      exact ⟨a, ha, ha'⟩
  · rintro ⟨a, ha, ha'⟩
    have hle : (F a).1 v ≤ (s.sup' hs F).1 v := (Finset.le_sup' F ha : F a ≤ s.sup' hs F) v
    rw [ha'] at hle
    exact eq_true_of_ne_false fun hf => absurd (hf ▸ hle) (by decide)

private lemma fdl3_inf'_apply {α : Type} (s : Finset α) (hs : s.Nonempty) (F : α → FDL3) (v : B3) :
    (s.inf' hs F).1 v = true ↔ ∀ a ∈ s, (F a).1 v = true := by
  constructor
  · intro h a ha
    have hle : (s.inf' hs F).1 v ≤ (F a).1 v := (Finset.inf'_le F ha : s.inf' hs F ≤ F a) v
    rw [h] at hle
    exact eq_true_of_ne_false fun hf => absurd (hf ▸ hle) (by decide)
  · intro h
    exact Finset.inf'_induction hs F (p := fun x => x.1 v = true)
      (fun x hx y hy => by show (x.1 v && y.1 v) = true; rw [hx, hy, Bool.and_self]) h

private lemma dnf_proj_self (f : FDL3) : dnfHom proj f = f := by
  apply Subtype.ext
  funext v
  refine Bool.eq_iff_iff.mpr ?_
  change (dnf proj f).1 v = true ↔ f.1 v = true
  dsimp [dnf]
  rw [fdl3_sup'_apply]
  constructor
  · rintro ⟨w, hw, hmeet⟩
    have hcw : (coordSet w).Nonempty := coordSet_nonempty_of_mem hw
    rw [meet, dif_pos hcw, fdl3_inf'_apply] at hmeet
    have hwv : w ≤ v := fun i => by
      by_cases hwi : w i = true
      · rw [hwi]
        have hmt : v i = true := hmeet i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hwi⟩)
        rw [hmt]
      · have hwf : w i = false := Bool.eq_false_iff.mpr hwi
        rw [hwf]
        exact Bool.false_le _
    have hfw : f.1 w = true := (Finset.mem_filter.mp hw).2
    have hle := f.2.1 hwv
    rw [hfw] at hle
    exact eq_true_of_ne_false fun hf => absurd (hf ▸ hle) (by decide)
  · intro hfv
    have hmem : v ∈ trueSet f := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hfv⟩
    have hcv : (coordSet v).Nonempty := coordSet_nonempty_of_mem hmem
    refine ⟨v, hmem, ?_⟩
    rw [meet, dif_pos hcv, fdl3_inf'_apply]
    intro i hi
    exact (Finset.mem_filter.mp hi).2

private def swapHom : LatticeHom FDL3 FDL3 where
  toFun f := ⟨fun v => f.1 (v ∘ Equiv.swap 1 2),
    ⟨fun _ _ h => f.2.1 fun i => h (Equiv.swap 1 2 i), f.2.2.1, f.2.2.2⟩⟩
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl

private lemma swapHom_proj (i : Fin 3) : swapHom (proj i) = proj (Equiv.swap 1 2 i) := by
  apply Subtype.ext
  funext v
  rfl

private abbrev v1 : B3 := ![true, false, false]
private abbrev v2 : B3 := ![false, true, false]
private abbrev v3 : B3 := ![false, true, true]
private abbrev v4 : B3 := ![true, true, false]

private lemma symm_ext {f g : FDL3}
    (hf : swapHom f = f) (hg : swapHom g = g)
    (h1 : f.1 v1 = g.1 v1) (h2 : f.1 v2 = g.1 v2)
    (h3 : f.1 v3 = g.1 v3) (h4 : f.1 v4 = g.1 v4) : f = g := by
  apply Subtype.ext
  funext v
  have hf_sw : ∀ w, f.1 (w ∘ Equiv.swap 1 2) = f.1 w := fun w => congrFun (congrArg Subtype.val hf) w
  have hg_sw : ∀ w, g.1 (w ∘ Equiv.swap 1 2) = g.1 w := fun w => congrFun (congrArg Subtype.val hg) w
  have hvv : v = ![v 0, v 1, v 2] := by
    ext i
    fin_cases i <;> rfl
  rw [hvv]
  have hz : (![false, false, false] : B3) = fun _ => false := by ext i; fin_cases i <;> rfl
  have ho : (![true, true, true] : B3) = fun _ => true := by ext i; fin_cases i <;> rfl
  cases hv0 : v 0 <;> cases hv1 : v 1 <;> cases hv2 : v 2
  · rw [hz]; exact (f.2.2.1).trans (g.2.2.1).symm
  · have hve : (![false, false, true] : B3) = v2 ∘ Equiv.swap 1 2 := by ext i; fin_cases i <;> decide
    rw [hve, hf_sw, hg_sw]; exact h2
  · exact h2
  · exact h3
  · exact h1
  · have hve : (![true, false, true] : B3) = v4 ∘ Equiv.swap 1 2 := by ext i; fin_cases i <;> decide
    rw [hve, hf_sw, hg_sw]; exact h4
  · exact h4
  · rw [ho]; exact (f.2.2.2).trans (g.2.2.2).symm

private lemma fdl3_symm_mem_eight {f : FDL3} (hf : swapHom f = f) :
    let X := proj 0
    let B := proj 1 ⊓ proj 2
    let C := proj 1 ⊔ proj 2
    f = X ⊓ B ∨ f = B ∨ f = X ⊓ C ∨ f = X ∨
    f = (X ⊓ C) ⊔ B ∨ f = C ∨ f = X ⊔ B ∨ f = X ⊔ C := by
  intro X B C
  have h23 : f.1 v2 ≤ f.1 v3 := f.2.1 (by intro i; fin_cases i <;> decide)
  have h24 : f.1 v2 ≤ f.1 v4 := f.2.1 (by intro i; fin_cases i <;> decide)
  have h14 : f.1 v1 ≤ f.1 v4 := f.2.1 (by intro i; fin_cases i <;> decide)
  have hXs : swapHom X = X := by rw [swapHom_proj]; decide
  have hBs : swapHom B = B := by
    show swapHom (proj 1 ⊓ proj 2) = proj 1 ⊓ proj 2
    rw [map_inf, swapHom_proj, swapHom_proj]
    have e1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
    have e2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
    rw [e1, e2, inf_comm]
  have hCs : swapHom C = C := by
    show swapHom (proj 1 ⊔ proj 2) = proj 1 ⊔ proj 2
    rw [map_sup, swapHom_proj, swapHom_proj]
    have e1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
    have e2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
    rw [e1, e2, sup_comm]
  cases hb1 : f.1 v1 <;> cases hb2 : f.1 v2 <;> cases hb3 : f.1 v3 <;> cases hb4 : f.1 v4
  · left; exact symm_ext hf (by simp [map_inf, hXs, hBs]) (by rw [hb1]; decide) (by rw [hb2]; decide) (by rw [hb3]; decide) (by rw [hb4]; decide)
  · right; right; left; exact symm_ext hf (by simp [map_inf, hXs, hCs]) (by rw [hb1]; decide) (by rw [hb2]; decide) (by rw [hb3]; decide) (by rw [hb4]; decide)
  · right; left; exact symm_ext hf hBs (by rw [hb1]; decide) (by rw [hb2]; decide) (by rw [hb3]; decide) (by rw [hb4]; decide)
  · right; right; right; right; left; exact symm_ext hf (by simp [map_sup, map_inf, hXs, hBs, hCs]) (by rw [hb1]; decide) (by rw [hb2]; decide) (by rw [hb3]; decide) (by rw [hb4]; decide)
  · exfalso; rw [hb2, hb3] at h23; exact absurd h23 (by decide)
  · exfalso; rw [hb2, hb3] at h23; exact absurd h23 (by decide)
  · exfalso; rw [hb2, hb4] at h24; exact absurd h24 (by decide)
  · right; right; right; right; right; left; exact symm_ext hf hCs (by rw [hb1]; decide) (by rw [hb2]; decide) (by rw [hb3]; decide) (by rw [hb4]; decide)
  · exfalso; rw [hb1, hb4] at h14; exact absurd h14 (by decide)
  · right; right; right; left; exact symm_ext hf hXs (by rw [hb1]; decide) (by rw [hb2]; decide) (by rw [hb3]; decide) (by rw [hb4]; decide)
  · exfalso; rw [hb1, hb4] at h14; exact absurd h14 (by decide)
  · right; right; right; right; right; right; left; exact symm_ext hf (by simp [map_sup, hXs, hBs]) (by rw [hb1]; decide) (by rw [hb2]; decide) (by rw [hb3]; decide) (by rw [hb4]; decide)
  · exfalso; rw [hb1, hb4] at h14; exact absurd h14 (by decide)
  · exfalso; rw [hb2, hb3] at h23; exact absurd h23 (by decide)
  · exfalso; rw [hb1, hb4] at h14; exact absurd h14 (by decide)
  · right; right; right; right; right; right; right; exact symm_ext hf (by simp [map_sup, hXs, hCs]) (by rw [hb1]; decide) (by rw [hb2]; decide) (by rw [hb3]; decide) (by rw [hb4]; decide)

end OMA.S_mo_365434_Proof

theorem OMA.solution : type_of% @OMA.S_mo_365434.main := by
  classical
  intro L _ g hg α hα
  rintro ⟨X, h, hKfree⟩
  let Φ : LatticeHom L OMA.S_mo_365434_Proof.FDL3 :=
    (hg OMA.S_mo_365434_Proof.FDL3 OMA.S_mo_365434_Proof.proj).choose
  have hΦ_eq : ∀ i, Φ (g i) = OMA.S_mo_365434_Proof.proj i :=
    (hg OMA.S_mo_365434_Proof.FDL3 OMA.S_mo_365434_Proof.proj).choose_spec.1
  let Ψ : LatticeHom OMA.S_mo_365434_Proof.FDL3 L :=
    OMA.S_mo_365434_Proof.dnfHom g
  have hΨΦ : Ψ.comp Φ = LatticeHom.id L := by
    refine (hg L g).unique ?_ (fun i => rfl)
    intro i
    simp [LatticeHom.comp_apply, hΦ_eq, Ψ, OMA.S_mo_365434_Proof.dnf_proj]
  let Φα : LatticeHom L OMA.S_mo_365434_Proof.FDL3 :=
    { toFun := fun a => Φ (α a)
      map_sup' := fun a b => by rw [OrderIso.map_sup, map_sup]
      map_inf' := fun a b => by rw [OrderIso.map_inf, map_inf] }
  have hswapΦ : OMA.S_mo_365434_Proof.swapHom.comp Φ = Φα := by
    refine (hg OMA.S_mo_365434_Proof.FDL3 (fun i => Φ (α (g i)))).unique ?_ (fun i => rfl)
    intro i
    simp only [LatticeHom.comp_apply, hΦ_eq, OMA.S_mo_365434_Proof.swapHom_proj, hα i]
  let K := OMA.S_mo_365434.fixedSublattice α
  have hx₀_mem : g 0 ∈ K := by
    show α (g 0) = g 0
    rw [hα 0]; rfl
  have hm₀_mem : g 1 ⊓ g 2 ∈ K := by
    show α (g 1 ⊓ g 2) = g 1 ⊓ g 2
    rw [OrderIso.map_inf, hα 1, hα 2]
    exact inf_comm _ _
  have hj₀_mem : g 1 ⊔ g 2 ∈ K := by
    show α (g 1 ⊔ g 2) = g 1 ⊔ g 2
    rw [OrderIso.map_sup, hα 1, hα 2]
    exact sup_comm _ _
  let x₀ : ↥K := ⟨g 0, hx₀_mem⟩
  let m₀ : ↥K := ⟨g 1 ⊓ g 2, hm₀_mem⟩
  let j₀ : ↥K := ⟨g 1 ⊔ g 2, hj₀_mem⟩
  have hm_le_j : m₀ ≤ j₀ :=
    show g 1 ⊓ g 2 ≤ g 1 ⊔ g 2 from inf_le_left.trans le_sup_left
  have hK_gen : ∀ a : ↥K,
      a = x₀ ⊓ m₀ ∨ a = m₀ ∨ a = x₀ ⊓ j₀ ∨ a = x₀ ∨
      a = (x₀ ⊓ j₀) ⊔ m₀ ∨ a = j₀ ∨ a = x₀ ⊔ m₀ ∨ a = x₀ ⊔ j₀ := by
    intro a
    have ha_sw : OMA.S_mo_365434_Proof.swapHom (Φ a.1) = Φ a.1 := by
      have h1 := DFunLike.congr_fun hswapΦ a.1
      change OMA.S_mo_365434_Proof.swapHom (Φ a.1) = Φ (α a.1) at h1
      rw [h1]
      have ha_fix : α a.1 = a.1 := a.2
      rw [ha_fix]
    have h8 := OMA.S_mo_365434_Proof.fdl3_symm_mem_eight ha_sw
    have hΨ_eq : Ψ (Φ a.1) = a.1 := DFunLike.congr_fun hΨΦ a.1
    have hΨ_proj0 : Ψ (OMA.S_mo_365434_Proof.proj 0) = x₀.1 :=
      OMA.S_mo_365434_Proof.dnf_proj g 0
    have hΨ_proj1 : Ψ (OMA.S_mo_365434_Proof.proj 1) = g 1 :=
      OMA.S_mo_365434_Proof.dnf_proj g 1
    have hΨ_proj2 : Ψ (OMA.S_mo_365434_Proof.proj 2) = g 2 :=
      OMA.S_mo_365434_Proof.dnf_proj g 2
    rcases h8 with he | he | he | he | he | he | he | he <;>
    · have := congrArg Ψ he
      rw [hΨ_eq] at this
      simp only [map_inf, map_sup, hΨ_proj0, hΨ_proj1, hΨ_proj2] at this
      first
      | exact Or.inl (Subtype.ext this)
      | exact Or.inr (Or.inl (Subtype.ext this))
      | exact Or.inr (Or.inr (Or.inl (Subtype.ext this)))
      | exact Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext this))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext this)))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext this))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext this)))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Subtype.ext this)))))))
  let S₆ := {t : Bool × Bool × Bool // t.2.1 ≤ t.2.2}
  have hS6_card : Fintype.card S₆ = 6 := by decide
  let incl : LatticeHom ↥K L :=
    { toFun := Subtype.val
      map_sup' := fun _ _ => rfl
      map_inf' := fun _ _ => rfl }
  let toS6 : LatticeHom ↥K Bool → S₆ := fun ψ =>
    ⟨(ψ x₀, ψ m₀, ψ j₀), by
      show ψ m₀ ≤ ψ j₀
      rw [← inf_eq_left, ← map_inf, inf_eq_left.mpr hm_le_j]⟩
  have htoS6_inj : Function.Injective toS6 := by
    intro ψ₁ ψ₂ hψ
    have hx : ψ₁ x₀ = ψ₂ x₀ := congrArg (fun t => t.1.1) hψ
    have hm : ψ₁ m₀ = ψ₂ m₀ := congrArg (fun t => t.1.2.1) hψ
    have hj : ψ₁ j₀ = ψ₂ j₀ := congrArg (fun t => t.1.2.2) hψ
    ext a
    rcases hK_gen a with ha | ha | ha | ha | ha | ha | ha | ha <;>
    · rw [ha]; simp only [map_inf, map_sup, hx, hm, hj]
  have htoS6_surj : Function.Surjective toS6 := by
    rintro ⟨⟨p, q, r⟩, hqr⟩
    let f : Fin 3 → Bool := ![p, q, r]
    obtain ⟨φ, hφ, _⟩ := hg Bool f
    refine ⟨φ.comp incl, ?_⟩
    apply Subtype.ext
    ext
    · exact hφ 0
    · show (φ (g 1 ⊓ g 2)) = q
      rw [map_inf, hφ 1, hφ 2]
      exact inf_eq_left.mpr hqr
    · show (φ (g 1 ⊔ g 2)) = r
      rw [map_sup, hφ 1, hφ 2]
      exact sup_eq_right.mpr hqr
  let e1 : LatticeHom ↥K Bool ≃ S₆ :=
    Equiv.ofBijective toS6 ⟨htoS6_inj, htoS6_surj⟩
  let toFunX : LatticeHom ↥K Bool → (X → Bool) := fun ψ x => ψ (h x)
  have he2_bij : Function.Bijective toFunX := by
    refine ⟨fun ψ₁ ψ₂ hψ => ?_, fun f => ?_⟩
    · exact (hKfree Bool (fun x => ψ₁ (h x))).unique (fun _ => rfl) (fun x => (congrFun hψ x).symm)
    · obtain ⟨ψ, hψ, _⟩ := hKfree Bool f
      exact ⟨ψ, funext hψ⟩
  let e2 : LatticeHom ↥K Bool ≃ (X → Bool) := Equiv.ofBijective toFunX he2_bij
  let e3 : (X → Bool) ≃ S₆ := e2.symm.trans e1
  have hfinX : Finite X := by
    classical
    have hfinFun : Finite (X → Bool) := Finite.of_equiv S₆ e3.symm
    exact Finite.of_injective (fun x y => decide (x = y)) fun a b hab => by
      have := congrFun hab a
      simp at this
      exact this.symm
  let _ : Fintype X := Fintype.ofFinite X
  have hcard : Fintype.card (X → Bool) = 6 := by
    rw [Fintype.card_congr e3, hS6_card]
  rw [Fintype.card_fun, Fintype.card_bool] at hcard
  have hle : Fintype.card X ≤ 2 ∨ 3 ≤ Fintype.card X := by omega
  rcases hle with hle2 | hge3
  · have : 2 ^ Fintype.card X ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hle2
    omega
  · have : 2 ^ 3 ≤ 2 ^ Fintype.card X := Nat.pow_le_pow_right (by omega) hge3
    omega

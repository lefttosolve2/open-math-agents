import OMAStatements.S_mo_463095
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_463095.Pf

open OMA.S_mo_463095

section General

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem rel_equiv (f : X → Y) (G : Presheaf Y) (U : OpenSet X) :
    Equivalence (invGermRel f G U) where
  refl a := ⟨a.V, a.hsub, subset_rfl, subset_rfl, rfl⟩
  symm := by
    rintro a b ⟨W, hW, h1, h2, e⟩
    exact ⟨W, hW, h2, h1, e.symm⟩
  trans := by
    rintro a b c ⟨W, hW, h1, h2, e⟩ ⟨W', hW', h1', h2', e'⟩
    refine ⟨⟨W.1 ∩ W'.1, W.2.inter W'.2⟩, Set.subset_inter hW hW',
      Set.inter_subset_left.trans h1, Set.inter_subset_right.trans h2', ?_⟩
    calc G.res (U := a.V) (V := ⟨W.1 ∩ W'.1, W.2.inter W'.2⟩)
          (Set.inter_subset_left.trans h1) a.sec
        = G.res (U := W) (V := ⟨W.1 ∩ W'.1, W.2.inter W'.2⟩) Set.inter_subset_left
            (G.res h1 a.sec) := (G.res_comp _ _ _).symm
      _ = G.res (U := W) (V := ⟨W.1 ∩ W'.1, W.2.inter W'.2⟩) Set.inter_subset_left
            (G.res h2 b.sec) := by rw [e]
      _ = G.res (U := W') (V := ⟨W.1 ∩ W'.1, W.2.inter W'.2⟩) Set.inter_subset_right
            (G.res h1' b.sec) := by rw [G.res_comp, G.res_comp]
      _ = G.res (U := W') (V := ⟨W.1 ∩ W'.1, W.2.inter W'.2⟩) Set.inter_subset_right
            (G.res h2' c.sec) := by rw [e']
      _ = _ := G.res_comp _ _ _

theorem rel_of_eq {f : X → Y} {G : Presheaf Y} {U : OpenSet X} {a b : InvGerm f G U}
    (h : Quot.mk (invGermRel f G U) a = Quot.mk (invGermRel f G U) b) :
    invGermRel f G U a b :=
  (rel_equiv f G U).eqvGen_iff.mp (Quot.eqvGen_exact h)

/-- The sheaf of all `Bool`-valued functions. -/
def funPre (Y : Type) [TopologicalSpace Y] : Presheaf Y where
  obj V := V.1 → Bool
  res h s := fun x => s ⟨x.1, h x.2⟩
  res_id _ _ := rfl
  res_comp _ _ _ := rfl

theorem funPre_sheaf : IsSheaf (funPre Y) := by
  intro U ι Us hcov
  have mem : ∀ x : U.1, ∃ i, x.1 ∈ (Us i).1 := fun x =>
    Set.mem_iUnion.mp (show x.1 ∈ ⋃ i, (Us i).1 by rw [← hcov]; exact x.2)
  constructor
  · intro s t hst
    funext x
    obtain ⟨i, hi⟩ := mem x
    exact congrFun (hst i) ⟨x.1, hi⟩
  · intro fam hfam
    refine ⟨fun x => fam (mem x).choose ⟨x.1, (mem x).choose_spec⟩, fun i => ?_⟩
    funext x
    have hxU : x.1 ∈ U.1 := by rw [hcov]; exact Set.mem_iUnion.mpr ⟨i, x.2⟩
    exact congrFun (hfam (mem ⟨x.1, hxU⟩).choose i) ⟨x.1, (mem ⟨x.1, hxU⟩).choose_spec, x.2⟩

theorem not_sheaf_aux (f : X → Y) (U A B : OpenSet X) (hU : U.1 = A.1 ∪ B.1)
    (hAB : A.1 ∩ B.1 = ∅) (y : Y)
    (hyA : ∀ W : OpenSet Y, f '' A.1 ⊆ W.1 → y ∈ W.1)
    (hyB : ∀ W : OpenSet Y, f '' B.1 ⊆ W.1 → y ∈ W.1) :
    ¬ IsSheaf (inverseImagePresheaf f (funPre Y)) := by
  intro hS
  let Us : Bool → OpenSet X := fun b => cond b A B
  have hcov : U.1 = ⋃ b, (Us b).1 := by
    rw [hU]
    ext x
    constructor
    · rintro (h | h)
      · exact Set.mem_iUnion.mpr ⟨true, h⟩
      · exact Set.mem_iUnion.mpr ⟨false, h⟩
    · intro h
      obtain ⟨b, hb⟩ := Set.mem_iUnion.mp h
      cases b
      · exact Or.inr hb
      · exact Or.inl hb
  let univY : OpenSet Y := ⟨Set.univ, isOpen_univ⟩
  let fam : ∀ b, (inverseImagePresheaf f (funPre Y)).obj (Us b) := fun b =>
    Quot.mk _ ⟨univY, Set.subset_univ _, fun _ => b⟩
  have hemp : ∀ i j : Bool, i ≠ j → f '' ((Us i).1 ∩ (Us j).1) ⊆ (∅ : Set Y) := by
    intro i j hij z hz
    obtain ⟨x, hx, -⟩ := hz
    have : x ∈ A.1 ∩ B.1 := by
      cases i <;> cases j
      · exact absurd rfl hij
      · exact ⟨hx.2, hx.1⟩
      · exact hx
      · exact absurd rfl hij
    rw [hAB] at this
    exact this
  have hcomp : ∀ i j, (inverseImagePresheaf f (funPre Y)).res
      (U := Us i) (V := ⟨(Us i).1 ∩ (Us j).1, (Us i).2.inter (Us j).2⟩)
      Set.inter_subset_left (fam i) =
      (inverseImagePresheaf f (funPre Y)).res
      (U := Us j) (V := ⟨(Us i).1 ∩ (Us j).1, (Us i).2.inter (Us j).2⟩)
      Set.inter_subset_right (fam j) := by
    intro i j
    by_cases hij : i = j
    · subst hij; rfl
    · exact Quot.sound ⟨⟨∅, isOpen_empty⟩, hemp i j hij, Set.empty_subset _,
        Set.empty_subset _, funext fun x => x.2.elim⟩
  obtain ⟨s, hs⟩ := (hS U Bool Us hcov).2 fam hcomp
  induction s using Quot.ind with
  | mk a =>
  obtain ⟨W1, hW1, h11, h12, e1⟩ := rel_of_eq (hs true)
  obtain ⟨W2, hW2, h21, h22, e2⟩ := rel_of_eq (hs false)
  have y1 := hyA W1 hW1
  have y2 := hyB W2 hW2
  have v1 := congrFun e1 ⟨y, y1⟩
  have v2 := congrFun e2 ⟨y, y2⟩
  have : a.sec ⟨y, h11 y1⟩ = a.sec ⟨y, h21 y2⟩ := rfl
  change a.sec ⟨y, h11 y1⟩ = true at v1
  change a.sec ⟨y, h21 y2⟩ = false at v2
  rw [this, v2] at v1
  exact Bool.false_ne_true v1

end General

section OpenEmb

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem eval_nat (f : X → Y) (G : Presheaf Y) (hopen : IsOpenMap f) (U V : OpenSet X)
    (h : V.1 ⊆ U.1) (s : (inverseImagePresheaf f G).obj U) :
    openMapColimitEval f G hopen V ((inverseImagePresheaf f G).res h s) =
      G.res (U := ⟨f '' U.1, hopen U.1 U.2⟩) (V := ⟨f '' V.1, hopen V.1 V.2⟩)
        (Set.image_mono h) (openMapColimitEval f G hopen U s) := by
  induction s using Quot.ind with
  | mk a => exact (G.res_comp _ _ _).symm

theorem eval_inj (f : X → Y) (G : Presheaf Y) (hopen : IsOpenMap f) (U : OpenSet X) :
    Function.Injective (openMapColimitEval f G hopen U) := by
  intro s t
  induction s using Quot.ind with
  | mk a =>
  induction t using Quot.ind with
  | mk b =>
  intro h
  exact Quot.sound ⟨⟨f '' U.1, hopen U.1 U.2⟩, subset_rfl, a.hsub, b.hsub, h⟩

theorem eval_surj (f : X → Y) (G : Presheaf Y) (hopen : IsOpenMap f) (U : OpenSet X) :
    Function.Surjective (openMapColimitEval f G hopen U) := fun σ =>
  ⟨Quot.mk _ ⟨⟨f '' U.1, hopen U.1 U.2⟩, subset_rfl, σ⟩, G.res_id _ σ⟩

theorem open_emb_sheaf (f : X → Y) (G : Presheaf Y) (hopen : IsOpenMap f)
    (hinj : Function.Injective f) (hG : IsSheaf G) :
    IsSheaf (inverseImagePresheaf f G) := by
  intro U ι Us hcov
  let V' : OpenSet Y := ⟨f '' U.1, hopen U.1 U.2⟩
  let Vs : ι → OpenSet Y := fun i => ⟨f '' (Us i).1, hopen _ (Us i).2⟩
  have hcov' : V'.1 = ⋃ i, (Vs i).1 := by
    show f '' U.1 = ⋃ i, f '' (Us i).1
    rw [hcov, Set.image_iUnion]
  obtain ⟨hloc, hglue⟩ := hG V' ι Vs hcov'
  constructor
  · intro s t hst
    apply eval_inj f G hopen U
    apply hloc
    intro i
    have := congrArg (openMapColimitEval f G hopen (Us i)) (hst i)
    rw [eval_nat, eval_nat] at this
    exact this
  · intro fam hfam
    let g : ∀ i, G.obj (Vs i) := fun i => openMapColimitEval f G hopen (Us i) (fam i)
    have hg : ∀ i j,
        G.res (U := Vs i) (V := ⟨(Vs i).1 ∩ (Vs j).1, (Vs i).2.inter (Vs j).2⟩)
          Set.inter_subset_left (g i) =
        G.res (U := Vs j) (V := ⟨(Vs i).1 ∩ (Vs j).1, (Vs i).2.inter (Vs j).2⟩)
          Set.inter_subset_right (g j) := by
      intro i j
      have h0 := congrArg (openMapColimitEval f G hopen
        ⟨(Us i).1 ∩ (Us j).1, (Us i).2.inter (Us j).2⟩) (hfam i j)
      rw [eval_nat, eval_nat] at h0
      have h1 := congrArg (G.res (U := ⟨f '' ((Us i).1 ∩ (Us j).1),
        hopen _ ((Us i).2.inter (Us j).2)⟩)
        (V := ⟨(Vs i).1 ∩ (Vs j).1, (Vs i).2.inter (Vs j).2⟩)
        (Set.image_inter hinj).ge) h0
      rw [G.res_comp, G.res_comp] at h1
      exact h1
    obtain ⟨σ, hσ⟩ := hglue g hg
    obtain ⟨s, hs⟩ := eval_surj f G hopen U σ
    refine ⟨s, fun i => eval_inj f G hopen (Us i) ?_⟩
    rw [eval_nat, hs]
    exact hσ i

end OpenEmb

section Godement

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem res_agree (G : Presheaf Y) {A B W Q : OpenSet Y} (h1 : W.1 ⊆ A.1) (h2 : W.1 ⊆ B.1)
    (a : G.obj A) (b : G.obj B) (e : G.res h1 a = G.res h2 b) (hQW : Q.1 ⊆ W.1)
    (hA : Q.1 ⊆ A.1) (hB : Q.1 ⊆ B.1) : G.res hA a = G.res hB b :=
  calc G.res hA a = G.res hQW (G.res h1 a) := (G.res_comp _ _ _).symm
    _ = G.res hQW (G.res h2 b) := by rw [e]
    _ = G.res hB b := G.res_comp _ _ _

theorem godement (f : X → Y) (G : Presheaf Y) (U₁ U₂ : OpenSet X) (hG : IsSheaf G)
    (hsep : ∀ (W : OpenSet Y), f '' (U₁.1 ∩ U₂.1) ⊆ W.1 →
        ∃ (V₁ V₂ : OpenSet Y), f '' U₁.1 ⊆ V₁.1 ∧ f '' U₂.1 ⊆ V₂.1 ∧ V₁.1 ∩ V₂.1 ⊆ W.1)
    (s₁ : (inverseImagePresheaf f G).obj U₁) (s₂ : (inverseImagePresheaf f G).obj U₂)
    (hc : (inverseImagePresheaf f G).res (V := ⟨U₁.1 ∩ U₂.1, U₁.2.inter U₂.2⟩)
          Set.inter_subset_left s₁ =
        (inverseImagePresheaf f G).res (V := ⟨U₁.1 ∩ U₂.1, U₁.2.inter U₂.2⟩)
          Set.inter_subset_right s₂) :
    ∃ s : (inverseImagePresheaf f G).obj ⟨U₁.1 ∪ U₂.1, U₁.2.union U₂.2⟩,
      (inverseImagePresheaf f G).res Set.subset_union_left s = s₁ ∧
      (inverseImagePresheaf f G).res Set.subset_union_right s = s₂ := by
  induction s₁ using Quot.ind with
  | mk a1 =>
  induction s₂ using Quot.ind with
  | mk a2 =>
  obtain ⟨W, hW, h1, h2, e⟩ := rel_of_eq hc
  obtain ⟨V₁, V₂, hV1, hV2, hV12⟩ := hsep W hW
  let P1 : OpenSet Y := ⟨V₁.1 ∩ a1.V.1, V₁.2.inter a1.V.2⟩
  let P2 : OpenSet Y := ⟨V₂.1 ∩ a2.V.1, V₂.2.inter a2.V.2⟩
  let Us : Bool → OpenSet Y := fun b => cond b P1 P2
  let P : OpenSet Y := ⟨P1.1 ∪ P2.1, P1.2.union P2.2⟩
  have hcov : P.1 = ⋃ b, (Us b).1 := by
    ext x
    constructor
    · rintro (h | h)
      · exact Set.mem_iUnion.mpr ⟨true, h⟩
      · exact Set.mem_iUnion.mpr ⟨false, h⟩
    · intro h
      obtain ⟨b, hb⟩ := Set.mem_iUnion.mp h
      cases b
      · exact Or.inr hb
      · exact Or.inl hb
  let fam : ∀ b, G.obj (Us b) := fun b =>
    Bool.rec (motive := fun b => G.obj (Us b))
      (G.res (U := a2.V) (V := P2) Set.inter_subset_right a2.sec)
      (G.res (U := a1.V) (V := P1) Set.inter_subset_right a1.sec) b
  have hQ : P1.1 ∩ P2.1 ⊆ W.1 := fun y hy => hV12 ⟨hy.1.1, hy.2.1⟩
  have hQ' : P2.1 ∩ P1.1 ⊆ W.1 := fun y hy => hV12 ⟨hy.2.1, hy.1.1⟩
  have hcomp : ∀ i j,
      G.res (U := Us i) (V := ⟨(Us i).1 ∩ (Us j).1, (Us i).2.inter (Us j).2⟩)
        Set.inter_subset_left (fam i) =
      G.res (U := Us j) (V := ⟨(Us i).1 ∩ (Us j).1, (Us i).2.inter (Us j).2⟩)
        Set.inter_subset_right (fam j) := by
    intro i j
    cases i <;> cases j
    · rfl
    · show G.res _ (G.res _ a2.sec) = G.res _ (G.res _ a1.sec)
      rw [G.res_comp, G.res_comp]
      exact (res_agree G h1 h2 _ _ e hQ' _ _).symm
    · show G.res _ (G.res _ a1.sec) = G.res _ (G.res _ a2.sec)
      rw [G.res_comp, G.res_comp]
      exact res_agree G h1 h2 _ _ e hQ _ _
    · rfl
  obtain ⟨σ, hσ⟩ := (hG P Bool Us hcov).2 fam hcomp
  have hsub : f '' (U₁.1 ∪ U₂.1) ⊆ P.1 := by
    rw [Set.image_union]
    exact Set.union_subset_union (Set.subset_inter hV1 a1.hsub) (Set.subset_inter hV2 a2.hsub)
  refine ⟨Quot.mk _ ⟨P, hsub, σ⟩, ?_, ?_⟩
  · exact Quot.sound ⟨P1, Set.subset_inter hV1 a1.hsub, Set.subset_union_left,
      Set.inter_subset_right, hσ true⟩
  · exact Quot.sound ⟨P2, Set.subset_inter hV2 a2.hsub, Set.subset_union_right,
      Set.inter_subset_right, hσ false⟩

end Godement

/-- The 3-point topology on `Fin 3` whose nonempty opens contain `0`. -/
def topFin3 : TopologicalSpace (Fin 3) where
  IsOpen s := s = ∅ ∨ (0 : Fin 3) ∈ s
  isOpen_univ := Or.inr trivial
  isOpen_inter s t hs ht := by
    rcases hs with hs | hs
    · left; rw [hs]; exact Set.empty_inter t
    rcases ht with ht | ht
    · left; rw [ht]; exact Set.inter_empty s
    · right; exact ⟨hs, ht⟩
  isOpen_sUnion S hS := by
    by_cases h : ∃ s ∈ S, (0 : Fin 3) ∈ s
    · obtain ⟨s, hs, h0⟩ := h
      exact Or.inr (Set.mem_sUnion.mpr ⟨s, hs, h0⟩)
    · left
      push Not at h
      apply Set.sUnion_eq_empty.mpr
      intro s hs
      rcases hS s hs with h1 | h1
      · exact h1
      · exact absurd h1 (h s hs)

theorem part3 :
    ∃ (t : TopologicalSpace (Fin 3)),
      (∀ s : Set (Fin 3), @IsOpen _ t s ↔ s = ∅ ∨ (0 : Fin 3) ∈ s) ∧
      @IsClosed _ t {x : Fin 3 | x ≠ 0} ∧
      letI : TopologicalSpace (Fin 3) := t
      ∃ G : Presheaf (Fin 3), IsSheaf G ∧
        ¬ IsSheaf (inverseImagePresheaf (Subtype.val : {x : Fin 3 // x ≠ 0} → Fin 3) G) := by
  refine ⟨topFin3, fun s => Iff.rfl, ?_, ?_⟩
  · exact @IsClosed.mk _ topFin3 _ (Or.inr (by simp))
  · letI : TopologicalSpace (Fin 3) := topFin3
    refine ⟨funPre (Fin 3), funPre_sheaf, ?_⟩
    have hopen : ∀ k : Fin 3, k ≠ 0 →
        IsOpen {x : {x : Fin 3 // x ≠ 0} | x.1 = k} := by
      intro k hk
      refine isOpen_induced_iff.mpr ⟨{0, k}, Or.inr (by simp), ?_⟩
      ext ⟨x, hx⟩
      simp [hx]
    have hy : ∀ k : Fin 3, ∀ hk : k ≠ 0, ∀ W : OpenSet (Fin 3),
        Subtype.val '' {x : {x : Fin 3 // x ≠ 0} | x.1 = k} ⊆ W.1 → (0 : Fin 3) ∈ W.1 := by
      intro k hk W hW
      have hkW : k ∈ W.1 := hW ⟨⟨k, hk⟩, rfl, rfl⟩
      rcases W.2 with h | h
      · rw [h] at hkW; exact hkW.elim
      · exact h
    refine not_sheaf_aux Subtype.val ⟨Set.univ, isOpen_univ⟩
      ⟨_, hopen 1 (by decide)⟩ ⟨_, hopen 2 (by decide)⟩ ?_ ?_ 0
      (hy 1 (by decide)) (hy 2 (by decide))
    · ext ⟨x, hx⟩
      simp only [Set.mem_univ, Set.mem_union, Set.mem_setOf_eq, true_iff]
      revert x
      decide
    · ext ⟨x, hx⟩
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro h1 h2
      rw [h1] at h2
      exact absurd h2 (by decide)

end OMA.S_mo_463095.Pf

open OMA.S_mo_463095 OMA.S_mo_463095.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_463095.main := by
  refine ⟨?_, ?_, part3, ?_⟩
  · intro X Y _ _ f G _ hopen hinj hG
    exact ⟨fun U => ⟨eval_inj f G hopen U, eval_surj f G hopen U⟩,
      open_emb_sheaf f G hopen hinj hG⟩
  · intro _ _ hB hU f
    refine ⟨continuous_def.mpr fun s _ => hB _, fun s _ => hU _, funPre Unit, funPre_sheaf, ?_⟩
    refine not_sheaf_aux f ⟨Set.univ, hB _⟩ ⟨{true}, hB _⟩ ⟨{false}, hB _⟩ ?_ ?_ ()
      (fun W hW => hW ⟨true, rfl, rfl⟩) (fun W hW => hW ⟨false, rfl, rfl⟩)
    · ext b; cases b <;> simp
    · ext b; cases b <;> simp
  · intro X Y _ _ f G U₁ U₂ hG hsep s₁ s₂ hc
    exact godement f G U₁ U₂ hG hsep s₁ s₂ hc

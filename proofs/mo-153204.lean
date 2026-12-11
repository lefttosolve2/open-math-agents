import OMAStatements.S_mo_153204

open OMA.S_mo_153204

namespace OMA.P_mo_153204

/-! Part 1: Cumulative isNCell and TreeEquiv properties -/

lemma isNCell_pred (C : SingleSortedGlobular) :
    ∀ (n : Nat) (x : C.Ob), isNCell C (n + 1) x → isNCell C n x
  | 0, _, _ => trivial
  | n + 1, x, ⟨h, hd, hc⟩ => ⟨h, isNCell_pred C n _ hd, isNCell_pred C n _ hc⟩

lemma isNCell_mono (C : SingleSortedGlobular) (n k : Nat) (x : C.Ob)
    (hkn : k ≤ n) (hn : isNCell C n x) : isNCell C k x := by
  revert hn
  induction hkn with
  | refl => intro hn; exact hn
  | step _ ih => intro hn; exact ih (isNCell_pred C _ x hn)

def homCongr {C : SingleSortedGlobular} {A A' B B' : C.Ob}
    (hA : A = A') (hB : B = B') (f : Hom C A B) : Hom C A' B' :=
  ⟨f.val, f.isArr, f.dom_eq.trans hA, f.cod_eq.trans hB⟩

lemma comp_homCongr_val (C : SingleSortedCat) {A A' B B' D D' : C.Ob}
    (hA : A = A') (hB : B = B') (hD : D = D')
    (g : Hom C.toSingleSortedGlobular B D) (f : Hom C.toSingleSortedGlobular A B) :
    (C.comp (homCongr hB hD g) (homCongr hA hB f)).val = (C.comp g f).val := by
  subst hA; subst hB; subst hD; rfl

lemma id_congr_val (C : SingleSortedCat) {A A' : C.Ob} (hA : A = A') :
    (C.id A').val = (C.id A).val := by
  subst hA; rfl

def mergeX (C : SingleSortedCat) (A B : C.Ob)
    (X0 X1 : List Bool → C.Ob) : List Bool → C.Ob
  | [] => A
  | false :: [] => A
  | true :: [] => B
  | false :: b :: rest => X0 (b :: rest)
  | true :: b :: rest => X1 (b :: rest)

lemma mergeX_false_cons (C : SingleSortedCat) (A B : C.Ob)
    (X0 X1 : List Bool → C.Ob) (t : List Bool) (ht : t ≠ []) :
    mergeX C A B X0 X1 (false :: t) = X0 t := by
  cases t with
  | nil => exact False.elim (ht rfl)
  | cons _ _ => rfl

lemma mergeX_true_cons (C : SingleSortedCat) (A B : C.Ob)
    (X0 X1 : List Bool → C.Ob) (t : List Bool) (ht : t ≠ []) :
    mergeX C A B X0 X1 (true :: t) = X1 t := by
  cases t with
  | nil => exact False.elim (ht rfl)
  | cons _ _ => rfl

lemma append_singleton_ne_nil (t : List Bool) (b : Bool) : t ++ [b] ≠ [] := by
  cases t <;> intro h <;> cases h

lemma append_pair_ne_nil (t : List Bool) (b1 b2 : Bool) : t ++ [b1, b2] ≠ [] := by
  cases t <;> intro h <;> cases h

lemma treeEquiv_unfold (C : SingleSortedCat) (A B : C.Ob) :
    Nonempty (TreeEquiv C A B) ↔
      ∃ (f : Hom C.toSingleSortedGlobular A B) (g : Hom C.toSingleSortedGlobular B A),
        Nonempty (TreeEquiv C (C.comp g f).val (C.id A).val) ∧
        Nonempty (TreeEquiv C (C.comp f g).val (C.id B).val) := by
  constructor
  · rintro ⟨T⟩
    rcases T with ⟨X, h0, h1, f0, f1, c00, c01, c10, c11⟩
    subst h0; subst h1
    refine ⟨f0 [], f1 [], ⟨?_⟩, ⟨?_⟩⟩
    · exact {
        X := fun t => X (false :: t)
        root0 := c00 []
        root1 := c01 []
        f0 := fun t => f0 (false :: t)
        f1 := fun t => f1 (false :: t)
        child00 := fun t => c00 (false :: t)
        child01 := fun t => c01 (false :: t)
        child10 := fun t => c10 (false :: t)
        child11 := fun t => c11 (false :: t)
      }
    · exact {
        X := fun t => X (true :: t)
        root0 := c10 []
        root1 := c11 []
        f0 := fun t => f0 (true :: t)
        f1 := fun t => f1 (true :: t)
        child00 := fun t => c00 (true :: t)
        child01 := fun t => c01 (true :: t)
        child10 := fun t => c10 (true :: t)
        child11 := fun t => c11 (true :: t)
      }
  · rintro ⟨f, g, ⟨T0⟩, ⟨T1⟩⟩
    let X := mergeX C A B T0.X T1.X
    let f0 : ∀ t : List Bool, Hom C.toSingleSortedGlobular (X (t ++ [false])) (X (t ++ [true])) :=
      fun t => match t with
      | [] => f
      | false :: t' =>
        homCongr
          (mergeX_false_cons C A B T0.X T1.X _ (append_singleton_ne_nil t' false)).symm
          (mergeX_false_cons C A B T0.X T1.X _ (append_singleton_ne_nil t' true)).symm
          (T0.f0 t')
      | true :: t' =>
        homCongr
          (mergeX_true_cons C A B T0.X T1.X _ (append_singleton_ne_nil t' false)).symm
          (mergeX_true_cons C A B T0.X T1.X _ (append_singleton_ne_nil t' true)).symm
          (T1.f0 t')
    let f1 : ∀ t : List Bool, Hom C.toSingleSortedGlobular (X (t ++ [true])) (X (t ++ [false])) :=
      fun t => match t with
      | [] => g
      | false :: t' =>
        homCongr
          (mergeX_false_cons C A B T0.X T1.X _ (append_singleton_ne_nil t' true)).symm
          (mergeX_false_cons C A B T0.X T1.X _ (append_singleton_ne_nil t' false)).symm
          (T0.f1 t')
      | true :: t' =>
        homCongr
          (mergeX_true_cons C A B T0.X T1.X _ (append_singleton_ne_nil t' true)).symm
          (mergeX_true_cons C A B T0.X T1.X _ (append_singleton_ne_nil t' false)).symm
          (T1.f1 t')
    refine ⟨{
      X := X
      root0 := rfl
      root1 := rfl
      f0 := f0
      f1 := f1
      child00 := fun t => ?_
      child01 := fun t => ?_
      child10 := fun t => ?_
      child11 := fun t => ?_
    }⟩
    · cases t with
      | nil => exact T0.root0
      | cons b t' =>
        cases b
        · exact (mergeX_false_cons C A B T0.X T1.X _ (append_pair_ne_nil t' false false)).trans
            ((T0.child00 t').trans (comp_homCongr_val C
              (mergeX_false_cons C A B T0.X T1.X _ (append_singleton_ne_nil t' false)).symm
              (mergeX_false_cons C A B T0.X T1.X _ (append_singleton_ne_nil t' true)).symm
              (mergeX_false_cons C A B T0.X T1.X _ (append_singleton_ne_nil t' false)).symm
              (T0.f1 t') (T0.f0 t')).symm)
        · exact (mergeX_true_cons C A B T0.X T1.X _ (append_pair_ne_nil t' false false)).trans
            ((T1.child00 t').trans (comp_homCongr_val C
              (mergeX_true_cons C A B T0.X T1.X _ (append_singleton_ne_nil t' false)).symm
              (mergeX_true_cons C A B T0.X T1.X _ (append_singleton_ne_nil t' true)).symm
              (mergeX_true_cons C A B T0.X T1.X _ (append_singleton_ne_nil t' false)).symm
              (T1.f1 t') (T1.f0 t')).symm)
    · cases t with
      | nil => exact T0.root1
      | cons b t' =>
        cases b
        · exact (mergeX_false_cons C A B T0.X T1.X _ (append_pair_ne_nil t' false true)).trans
            ((T0.child01 t').trans (id_congr_val C
              (mergeX_false_cons C A B T0.X T1.X _ (append_singleton_ne_nil t' false)).symm).symm)
        · exact (mergeX_true_cons C A B T0.X T1.X _ (append_pair_ne_nil t' false true)).trans
            ((T1.child01 t').trans (id_congr_val C
              (mergeX_true_cons C A B T0.X T1.X _ (append_singleton_ne_nil t' false)).symm).symm)
    · cases t with
      | nil => exact T1.root0
      | cons b t' =>
        cases b
        · exact (mergeX_false_cons C A B T0.X T1.X _ (append_pair_ne_nil t' true false)).trans
            ((T0.child10 t').trans (comp_homCongr_val C
              (mergeX_false_cons C A B T0.X T1.X _ (append_singleton_ne_nil t' true)).symm
              (mergeX_false_cons C A B T0.X T1.X _ (append_singleton_ne_nil t' false)).symm
              (mergeX_false_cons C A B T0.X T1.X _ (append_singleton_ne_nil t' true)).symm
              (T0.f0 t') (T0.f1 t')).symm)
        · exact (mergeX_true_cons C A B T0.X T1.X _ (append_pair_ne_nil t' true false)).trans
            ((T1.child10 t').trans (comp_homCongr_val C
              (mergeX_true_cons C A B T0.X T1.X _ (append_singleton_ne_nil t' true)).symm
              (mergeX_true_cons C A B T0.X T1.X _ (append_singleton_ne_nil t' false)).symm
              (mergeX_true_cons C A B T0.X T1.X _ (append_singleton_ne_nil t' true)).symm
              (T1.f0 t') (T1.f1 t')).symm)
    · cases t with
      | nil => exact T1.root1
      | cons b t' =>
        cases b
        · exact (mergeX_false_cons C A B T0.X T1.X _ (append_pair_ne_nil t' true true)).trans
            ((T0.child11 t').trans (id_congr_val C
              (mergeX_false_cons C A B T0.X T1.X _ (append_singleton_ne_nil t' true)).symm).symm)
        · exact (mergeX_true_cons C A B T0.X T1.X _ (append_pair_ne_nil t' true true)).trans
            ((T1.child11 t').trans (id_congr_val C
              (mergeX_true_cons C A B T0.X T1.X _ (append_singleton_ne_nil t' true)).symm).symm)

abbrev flipHead : List Bool → List Bool
  | [] => []
  | b :: bs => (!b) :: bs

lemma treeEquiv_symm (C : SingleSortedCat) (A B : C.Ob) :
    Nonempty (TreeEquiv C A B) → Nonempty (TreeEquiv C B A) := by
  rintro ⟨T⟩
  refine ⟨{
    X := fun t => T.X (flipHead t)
    root0 := T.root1
    root1 := T.root0
    f0 := fun t => match t with
      | [] => T.f1 []
      | b :: bs => T.f0 (flipHead (b :: bs))
    f1 := fun t => match t with
      | [] => T.f0 []
      | b :: bs => T.f1 (flipHead (b :: bs))
    child00 := fun t => match t with
      | [] => T.child10 []
      | b :: bs => T.child00 (flipHead (b :: bs))
    child01 := fun t => by
      cases t with
      | nil => exact T.child11 []
      | cons b bs => exact T.child01 (flipHead (b :: bs))
    child10 := fun t => match t with
      | [] => T.child00 []
      | b :: bs => T.child10 (flipHead (b :: bs))
    child11 := fun t => by
      cases t with
      | nil => exact T.child01 []
      | cons b bs => exact T.child11 (flipHead (b :: bs))
  }⟩

def iterId (C : SingleSortedCat) : Nat → C.Ob → C.Ob
  | 0, A => A
  | n + 1, A => (C.id (iterId C n A)).val

def reflX (C : SingleSortedCat) (A : C.Ob) : List Bool → C.Ob
  | [] => A
  | _ :: rest => iterId C rest.length A

lemma reflX_append_singleton (C : SingleSortedCat) (A : C.Ob) (t : List Bool) (b : Bool) :
    reflX C A (t ++ [b]) = iterId C t.length A := by
  cases t with
  | nil => rfl
  | cons a as =>
    change iterId C (as ++ [b]).length A = iterId C (as.length + 1) A
    rw [List.length_append]
    rfl

lemma reflX_append_pair (C : SingleSortedCat) (A : C.Ob) (t : List Bool) (b1 b2 : Bool) :
    reflX C A (t ++ [b1, b2]) = (C.id (iterId C t.length A)).val := by
  have h : t ++ [b1, b2] = (t ++ [b1]) ++ [b2] :=
    (List.append_assoc t [b1] [b2]).symm
  rw [h, reflX_append_singleton, List.length_append]
  rfl

lemma treeEquiv_refl (C : SingleSortedCat)
    (hid : ∀ x : C.Ob, (C.comp (C.id x) (C.id x)).val = (C.id x).val)
    (A : C.Ob) : Nonempty (TreeEquiv C A A) := by
  refine ⟨{
    X := reflX C A
    root0 := rfl
    root1 := rfl
    f0 := fun t => homCongr (reflX_append_singleton C A t false).symm
      (reflX_append_singleton C A t true).symm (C.id (iterId C t.length A))
    f1 := fun t => homCongr (reflX_append_singleton C A t true).symm
      (reflX_append_singleton C A t false).symm (C.id (iterId C t.length A))
    child00 := fun t => (reflX_append_pair C A t false false).trans
      ((hid (iterId C t.length A)).symm.trans
        (comp_homCongr_val C
          (reflX_append_singleton C A t false).symm
          (reflX_append_singleton C A t true).symm
          (reflX_append_singleton C A t false).symm
          (C.id (iterId C t.length A)) (C.id (iterId C t.length A))).symm)
    child01 := fun t => (reflX_append_pair C A t false true).trans
      (id_congr_val C (reflX_append_singleton C A t false).symm).symm
    child10 := fun t => (reflX_append_pair C A t true false).trans
      ((hid (iterId C t.length A)).symm.trans
        (comp_homCongr_val C
          (reflX_append_singleton C A t true).symm
          (reflX_append_singleton C A t false).symm
          (reflX_append_singleton C A t true).symm
          (C.id (iterId C t.length A)) (C.id (iterId C t.length A))).symm)
    child11 := fun t => (reflX_append_pair C A t true true).trans
      (id_congr_val C (reflX_append_singleton C A t true).symm).symm
  }⟩

/-! Part 2: Faithful embedding of GradedStrictOmega -/

lemma ofGraded_comp_val (G : GradedStrictOmega) {n : Nat} {cA cB cD : G.Cell n}
    (g : Hom (ofGradedGlob G) ⟨n, cB⟩ ⟨n, cD⟩)
    (f : Hom (ofGradedGlob G) ⟨n, cA⟩ ⟨n, cB⟩)
    (cg cf : G.Cell (n + 1))
    (hg : g.val = ⟨n + 1, cg⟩) (hf : f.val = ⟨n + 1, cf⟩)
    (hs : G.src cg = G.tgt cf) :
    ((ofGradedCat G).comp g f).val = ⟨n + 1, G.vcomp cg cf hs⟩ := by
  rcases g with ⟨⟨ng, cg'⟩, hgv, hgd, hgc⟩
  rcases f with ⟨⟨nf, cf'⟩, hfv, hfd, hfc⟩
  cases hg
  cases hf
  rfl

lemma ofGraded_comp_id_left (G : GradedStrictOmega) {A B : Sigma G.Cell}
    (f : Hom (ofGradedGlob G) A B) :
    ((ofGradedCat G).comp ((ofGradedCat G).id B) f).val = f.val := by
  rcases A with ⟨nA, cA⟩
  rcases B with ⟨nB, cB⟩
  rcases f with ⟨⟨nf, cf⟩, hfv, hfd, hfc⟩
  cases nf with
  | zero => exact False.elim (Nat.not_lt_zero 0 hfv)
  | succ mf =>
    dsimp only [ofGradedGlob] at hfd hfc
    have h1 : mf = nA := congrArg Sigma.fst hfd
    have h2 : mf = nB := congrArg Sigma.fst hfc
    subst h1; subst h2
    have htgt : G.tgt cf = cB := eq_of_heq (Sigma.mk.inj hfc).2
    subst htgt
    have hv := ofGraded_comp_val G
      ((ofGradedCat G).id ⟨mf, G.tgt cf⟩)
      ⟨⟨mf + 1, cf⟩, hfv, hfd, hfc⟩
      (G.idCell (G.tgt cf)) cf rfl rfl (G.src_id (G.tgt cf))
    rw [hv, G.vcomp_id_left]

lemma ofGraded_comp_id_right (G : GradedStrictOmega) {A B : Sigma G.Cell}
    (f : Hom (ofGradedGlob G) A B) :
    ((ofGradedCat G).comp f ((ofGradedCat G).id A)).val = f.val := by
  rcases A with ⟨nA, cA⟩
  rcases B with ⟨nB, cB⟩
  rcases f with ⟨⟨nf, cf⟩, hfv, hfd, hfc⟩
  cases nf with
  | zero => exact False.elim (Nat.not_lt_zero 0 hfv)
  | succ mf =>
    dsimp only [ofGradedGlob] at hfd hfc
    have h1 : mf = nA := congrArg Sigma.fst hfd
    have h2 : mf = nB := congrArg Sigma.fst hfc
    subst h1; subst h2
    have hsrc : G.src cf = cA := eq_of_heq (Sigma.mk.inj hfd).2
    subst hsrc
    have hv := ofGraded_comp_val G
      ⟨⟨mf + 1, cf⟩, hfv, hfd, hfc⟩
      ((ofGradedCat G).id ⟨mf, G.src cf⟩)
      cf (G.idCell (G.src cf)) rfl rfl (G.tgt_id (G.src cf)).symm
    rw [hv, G.vcomp_id_right]

lemma ofGraded_comp_assoc (G : GradedStrictOmega) {A B D E : Sigma G.Cell}
    (h : Hom (ofGradedGlob G) D E)
    (g : Hom (ofGradedGlob G) B D)
    (f : Hom (ofGradedGlob G) A B) :
    ((ofGradedCat G).comp ((ofGradedCat G).comp h g) f).val =
    ((ofGradedCat G).comp h ((ofGradedCat G).comp g f)).val := by
  rcases A with ⟨nA, cA⟩
  rcases B with ⟨nB, cB⟩
  rcases D with ⟨nD, cD⟩
  rcases E with ⟨nE, cE⟩
  rcases h with ⟨⟨nh, ch⟩, hhv, hhd, hhc⟩
  rcases g with ⟨⟨ng, cg⟩, hgv, hgd, hgc⟩
  rcases f with ⟨⟨nf, cf⟩, hfv, hfd, hfc⟩
  cases nh with
  | zero => exact False.elim (Nat.not_lt_zero 0 hhv)
  | succ mh =>
    cases ng with
    | zero => exact False.elim (Nat.not_lt_zero 0 hgv)
    | succ mg =>
      cases nf with
      | zero => exact False.elim (Nat.not_lt_zero 0 hfv)
      | succ mf =>
        dsimp only [ofGradedGlob] at hhd hhc hgd hgc hfd hfc
        have h1 : mh = nD := congrArg Sigma.fst hhd
        have h2 : mh = nE := congrArg Sigma.fst hhc
        have h3 : mg = nB := congrArg Sigma.fst hgd
        have h4 : mg = nD := congrArg Sigma.fst hgc
        have h5 : mf = nA := congrArg Sigma.fst hfd
        have h6 : mf = nB := congrArg Sigma.fst hfc
        subst h1; subst h2; subst h3; subst h4; subst h5; subst h6
        have hhg : G.src ch = G.tgt cg :=
          (eq_of_heq (Sigma.mk.inj hhd).2).trans (eq_of_heq (Sigma.mk.inj hgc).2).symm
        have hgf : G.src cg = G.tgt cf :=
          (eq_of_heq (Sigma.mk.inj hgd).2).trans (eq_of_heq (Sigma.mk.inj hfc).2).symm
        have h_hg := ofGraded_comp_val G
          ⟨⟨_, ch⟩, hhv, hhd, hhc⟩ ⟨⟨_, cg⟩, hgv, hgd, hgc⟩ ch cg rfl rfl hhg
        have h_gf := ofGraded_comp_val G
          ⟨⟨_, cg⟩, hgv, hgd, hgc⟩ ⟨⟨_, cf⟩, hfv, hfd, hfc⟩ cg cf rfl rfl hgf
        have h_lhs := ofGraded_comp_val G
          ((ofGradedCat G).comp ⟨⟨_, ch⟩, hhv, hhd, hhc⟩ ⟨⟨_, cg⟩, hgv, hgd, hgc⟩)
          ⟨⟨_, cf⟩, hfv, hfd, hfc⟩
          (G.vcomp ch cg hhg) cf h_hg rfl (by rw [G.src_vcomp]; exact hgf)
        have h_rhs := ofGraded_comp_val G
          ⟨⟨_, ch⟩, hhv, hhd, hhc⟩
          ((ofGradedCat G).comp ⟨⟨_, cg⟩, hgv, hgd, hgc⟩ ⟨⟨_, cf⟩, hfv, hfd, hfc⟩)
          ch (G.vcomp cg cf hgf) rfl h_gf (by rw [G.tgt_vcomp]; exact hhg)
        exact h_lhs.trans (Eq.trans (congrArg (Sigma.mk _) (G.vcomp_assoc ch cg cf hhg hgf)) h_rhs.symm)

def ofGradedHcomp (G : GradedStrictOmega) {A B D : Sigma G.Cell}
    {g1 g2 : Hom (ofGradedGlob G) B D} {f1 f2 : Hom (ofGradedGlob G) A B}
    (β : Hom (ofGradedGlob G) g1.val g2.val)
    (α : Hom (ofGradedGlob G) f1.val f2.val) :
    Hom (ofGradedGlob G) ((ofGradedCat G).comp g1 f1).val ((ofGradedCat G).comp g2 f2).val := by
  rcases A with ⟨nA, cA⟩
  rcases B with ⟨nB, cB⟩
  rcases D with ⟨nD, cD⟩
  rcases g1 with ⟨⟨ng1, cg1⟩, hg1v, hg1d, hg1c⟩
  rcases g2 with ⟨⟨ng2, cg2⟩, hg2v, hg2d, hg2c⟩
  rcases f1 with ⟨⟨nf1, cf1⟩, hf1v, hf1d, hf1c⟩
  rcases f2 with ⟨⟨nf2, cf2⟩, hf2v, hf2d, hf2c⟩
  rcases β with ⟨⟨nβ, cβ⟩, hβv, hβd, hβc⟩
  rcases α with ⟨⟨nα, cα⟩, hαv, hαd, hαc⟩
  cases ng1 with
  | zero => exact False.elim (Nat.not_lt_zero 0 hg1v)
  | succ mg1 =>
    cases ng2 with
    | zero => exact False.elim (Nat.not_lt_zero 0 hg2v)
    | succ mg2 =>
      cases nf1 with
      | zero => exact False.elim (Nat.not_lt_zero 0 hf1v)
      | succ mf1 =>
        cases nf2 with
        | zero => exact False.elim (Nat.not_lt_zero 0 hf2v)
        | succ mf2 =>
          cases nβ with
          | zero => exact False.elim (Nat.not_lt_zero 0 hβv)
          | succ mβ =>
            cases nα with
            | zero => exact False.elim (Nat.not_lt_zero 0 hαv)
            | succ mα =>
              dsimp only [ofGradedGlob] at hg1d hg1c hg2d hg2c hf1d hf1c hf2d hf2c hβd hβc hαd hαc
              have e1 : mg1 = nB := congrArg Sigma.fst hg1d
              have e2 : mg1 = nD := congrArg Sigma.fst hg1c
              have e3 : mg2 = nB := congrArg Sigma.fst hg2d
              have e4 : mg2 = nD := congrArg Sigma.fst hg2c
              have e5 : mf1 = nA := congrArg Sigma.fst hf1d
              have e6 : mf1 = nB := congrArg Sigma.fst hf1c
              have e7 : mf2 = nA := congrArg Sigma.fst hf2d
              have e8 : mf2 = nB := congrArg Sigma.fst hf2c
              have e9 : mβ = mg1 + 1 := congrArg Sigma.fst hβd
              have e10 : mα = mf1 + 1 := congrArg Sigma.fst hαd
              subst e1; subst e2; subst e3; subst e5
              subst e6; subst e7; subst e9; subst e10
              have hs1 : G.src cβ = cg1 := eq_of_heq (Sigma.mk.inj hβd).2
              have ht1 : G.tgt cβ = cg2 := eq_of_heq (Sigma.mk.inj hβc).2
              have hs2 : G.src cα = cf1 := eq_of_heq (Sigma.mk.inj hαd).2
              have ht2 : G.tgt cα = cf2 := eq_of_heq (Sigma.mk.inj hαc).2
              have h1 : G.src cg1 = G.tgt cf1 :=
                (eq_of_heq (Sigma.mk.inj hg1d).2).trans (eq_of_heq (Sigma.mk.inj hf1c).2).symm
              have h2 : G.src cg2 = G.tgt cf2 :=
                (eq_of_heq (Sigma.mk.inj hg2d).2).trans (eq_of_heq (Sigma.mk.inj hf2c).2).symm
              have hss : G.src (G.src cβ) = G.tgt (G.src cα) := by
                rw [hs1, hs2]; exact h1
              refine {
                val := ⟨_ + 2, G.hcomp cβ cα hss⟩
                isArr := Nat.zero_lt_succ (_ + 1)
                dom_eq := ?_
                cod_eq := ?_
              }
              · have hv1 := ofGraded_comp_val G
                  ⟨⟨_, cg1⟩, hg1v, hg1d, hg1c⟩ ⟨⟨_, cf1⟩, hf1v, hf1d, hf1c⟩
                  cg1 cf1 rfl rfl h1
                rw [hv1]
                dsimp only [ofGradedGlob]
                rw [G.src_hcomp]
                subst hs1; subst hs2
                rfl
              · have hv2 := ofGraded_comp_val G
                  ⟨⟨_, cg2⟩, hg2v, hg2d, hg2c⟩ ⟨⟨_, cf2⟩, hf2v, hf2d, hf2c⟩
                  cg2 cf2 rfl rfl h2
                rw [hv2]
                dsimp only [ofGradedGlob]
                rw [G.tgt_hcomp]
                subst ht1; subst ht2
                rfl

lemma ofGraded_comp_is_id (G : GradedStrictOmega) {A B D : Sigma G.Cell}
    (g : Hom (ofGradedGlob G) B D) (f : Hom (ofGradedGlob G) A B)
    (hg : g.val = ((ofGradedCat G).id B).val)
    (hf : f.val = ((ofGradedCat G).id A).val) :
    ((ofGradedCat G).comp g f).val = ((ofGradedCat G).id A).val := by
  rcases A with ⟨nA, cA⟩
  rcases B with ⟨nB, cB⟩
  rcases D with ⟨nD, cD⟩
  rcases g with ⟨⟨ng, cg⟩, hgv, hgd, hgc⟩
  rcases f with ⟨⟨nf, cf⟩, hfv, hfd, hfc⟩
  dsimp only [ofGradedCat] at hg hf
  cases hg
  cases hf
  dsimp only [ofGradedGlob] at hfc hgc
  have h1 : nB = nA := congrArg Sigma.fst hfc.symm
  have h2 : nD = nB := congrArg Sigma.fst hgc.symm
  cases h2
  cases h1
  have hc2 : cD = cB := (eq_of_heq (Sigma.mk.inj hgc.symm).2).trans (G.tgt_id cB)
  cases hc2
  have hc1 : cB = cA := (eq_of_heq (Sigma.mk.inj hfc.symm).2).trans (G.tgt_id cA)
  cases hc1
  have hv := ofGraded_comp_val G
    ⟨⟨nA + 1, G.idCell cA⟩, hgv, hgd, hgc⟩
    ⟨⟨nA + 1, G.idCell cA⟩, hfv, hfd, hfc⟩
    (G.idCell cA) (G.idCell cA) rfl rfl ((G.src_id cA).trans (G.tgt_id cA).symm)
  have hid : ∀ (y : G.Cell nA) (hy : G.tgt (G.idCell cA) = y),
      G.vcomp (G.idCell y) (G.idCell cA) ((G.src_id y).trans hy.symm) = G.idCell cA := by
    intro y hy
    cases hy
    exact G.vcomp_id_left (G.idCell cA)
  exact hv.trans (congrArg (Sigma.mk (nA + 1)) (hid cA (G.tgt_id cA)))

lemma ofGraded_hcomp_is_id (G : GradedStrictOmega) {A B D : Sigma G.Cell}
    {g1 g2 : Hom (ofGradedGlob G) B D} {f1 f2 : Hom (ofGradedGlob G) A B}
    (β : Hom (ofGradedGlob G) g1.val g2.val)
    (α : Hom (ofGradedGlob G) f1.val f2.val)
    (hβ : β.val = ((ofGradedCat G).id g1.val).val)
    (hα : α.val = ((ofGradedCat G).id f1.val).val) :
    (ofGradedHcomp G β α).val = ((ofGradedCat G).id ((ofGradedCat G).comp g1 f1).val).val := by
  rcases A with ⟨nA, cA⟩
  rcases B with ⟨nB, cB⟩
  rcases D with ⟨nD, cD⟩
  rcases g1 with ⟨⟨ng1, cg1⟩, hg1v, hg1d, hg1c⟩
  rcases g2 with ⟨⟨ng2, cg2⟩, hg2v, hg2d, hg2c⟩
  rcases f1 with ⟨⟨nf1, cf1⟩, hf1v, hf1d, hf1c⟩
  rcases f2 with ⟨⟨nf2, cf2⟩, hf2v, hf2d, hf2c⟩
  rcases β with ⟨⟨nβ, cβ⟩, hβv, hβd, hβc⟩
  rcases α with ⟨⟨nα, cα⟩, hαv, hαd, hαc⟩
  cases ng1 with
  | zero => exact False.elim (Nat.not_lt_zero 0 hg1v)
  | succ mg1 =>
    cases ng2 with
    | zero => exact False.elim (Nat.not_lt_zero 0 hg2v)
    | succ mg2 =>
      cases nf1 with
      | zero => exact False.elim (Nat.not_lt_zero 0 hf1v)
      | succ mf1 =>
        cases nf2 with
        | zero => exact False.elim (Nat.not_lt_zero 0 hf2v)
        | succ mf2 =>
          cases nβ with
          | zero => exact False.elim (Nat.not_lt_zero 0 hβv)
          | succ mβ =>
            cases nα with
            | zero => exact False.elim (Nat.not_lt_zero 0 hαv)
            | succ mα =>
              dsimp only [ofGradedGlob] at hg1d hg1c hg2d hg2c hf1d hf1c hf2d hf2c hβd hβc hαd hαc
              have e1 : mg1 = nB := congrArg Sigma.fst hg1d
              have e2 : mg1 = nD := congrArg Sigma.fst hg1c
              have e3 : mg2 = nB := congrArg Sigma.fst hg2d
              have e4 : mg2 = nD := congrArg Sigma.fst hg2c
              have e5 : mf1 = nA := congrArg Sigma.fst hf1d
              have e6 : mf1 = nB := congrArg Sigma.fst hf1c
              have e7 : mf2 = nA := congrArg Sigma.fst hf2d
              have e8 : mf2 = nB := congrArg Sigma.fst hf2c
              have e9 : mβ = mg1 + 1 := congrArg Sigma.fst hβd
              have e10 : mα = mf1 + 1 := congrArg Sigma.fst hαd
              subst e1; subst e2; subst e3; subst e5
              subst e6; subst e7; subst e9; subst e10
              have hcβ : cβ = G.idCell cg1 := eq_of_heq (Sigma.mk.inj hβ).2
              have hcα : cα = G.idCell cf1 := eq_of_heq (Sigma.mk.inj hα).2
              subst hcβ; subst hcα
              have h1 : G.src cg1 = G.tgt cf1 :=
                (eq_of_heq (Sigma.mk.inj hg1d).2).trans (eq_of_heq (Sigma.mk.inj hf1c).2).symm
              have hv1 := ofGraded_comp_val G
                ⟨⟨_, cg1⟩, hg1v, hg1d, hg1c⟩ ⟨⟨_, cf1⟩, hf1v, hf1d, hf1c⟩
                cg1 cf1 rfl rfl h1
              dsimp only [ofGradedHcomp]
              rw [hv1]
              dsimp only [ofGradedCat]
              congr 1
              exact G.hcomp_id cg1 cf1 h1

def ofGradedHcomp' (G : GradedStrictOmega) {A B D : (ofGradedCat G).Ob}
    {g1 g2 : Hom (ofGradedCat G).toSingleSortedGlobular B D}
    {f1 f2 : Hom (ofGradedCat G).toSingleSortedGlobular A B}
    (β : Hom (ofGradedCat G).toSingleSortedGlobular g1.val g2.val)
    (α : Hom (ofGradedCat G).toSingleSortedGlobular f1.val f2.val) :
    Hom (ofGradedCat G).toSingleSortedGlobular
      ((ofGradedCat G).comp g1 f1).val ((ofGradedCat G).comp g2 f2).val :=
  ofGradedHcomp G β α

def ofGradedAssoc (G : GradedStrictOmega) {A B D E : (ofGradedCat G).Ob}
    (h : Hom (ofGradedCat G).toSingleSortedGlobular D E)
    (g : Hom (ofGradedCat G).toSingleSortedGlobular B D)
    (f : Hom (ofGradedCat G).toSingleSortedGlobular A B) :
    Hom (ofGradedCat G).toSingleSortedGlobular
      ((ofGradedCat G).comp ((ofGradedCat G).comp h g) f).val
      ((ofGradedCat G).comp h ((ofGradedCat G).comp g f)).val :=
  let i := (ofGradedCat G).id ((ofGradedCat G).comp ((ofGradedCat G).comp h g) f).val
  ⟨i.val, i.isArr, i.dom_eq, i.cod_eq.trans (ofGraded_comp_assoc G h g f)⟩

def ofGradedLeftUnit (G : GradedStrictOmega) {A B : (ofGradedCat G).Ob}
    (f : Hom (ofGradedCat G).toSingleSortedGlobular A B) :
    Hom (ofGradedCat G).toSingleSortedGlobular
      ((ofGradedCat G).comp ((ofGradedCat G).id B) f).val f.val :=
  let i := (ofGradedCat G).id ((ofGradedCat G).comp ((ofGradedCat G).id B) f).val
  ⟨i.val, i.isArr, i.dom_eq, i.cod_eq.trans (ofGraded_comp_id_left G f)⟩

def ofGradedRightUnit (G : GradedStrictOmega) {A B : (ofGradedCat G).Ob}
    (f : Hom (ofGradedCat G).toSingleSortedGlobular A B) :
    Hom (ofGradedCat G).toSingleSortedGlobular
      ((ofGradedCat G).comp f ((ofGradedCat G).id A)).val f.val :=
  let i := (ofGradedCat G).id ((ofGradedCat G).comp f ((ofGradedCat G).id A)).val
  ⟨i.val, i.isArr, i.dom_eq, i.cod_eq.trans (ofGraded_comp_id_right G f)⟩

lemma ofGraded_pentagon_equiv (G : GradedStrictOmega) {A B D E F : (ofGradedCat G).Ob}
    (k : Hom (ofGradedCat G).toSingleSortedGlobular E F)
    (h : Hom (ofGradedCat G).toSingleSortedGlobular D E)
    (g : Hom (ofGradedCat G).toSingleSortedGlobular B D)
    (f : Hom (ofGradedCat G).toSingleSortedGlobular A B) :
    Nonempty (TreeEquiv (ofGradedCat G)
      ((ofGradedCat G).comp (ofGradedAssoc G k h ((ofGradedCat G).comp g f))
        (ofGradedAssoc G ((ofGradedCat G).comp k h) g f)).val
      ((ofGradedCat G).comp (ofGradedHcomp' G ((ofGradedCat G).id k.val) (ofGradedAssoc G h g f))
        ((ofGradedCat G).comp (ofGradedAssoc G k ((ofGradedCat G).comp h g) f)
          (ofGradedHcomp' G (ofGradedAssoc G k h g) ((ofGradedCat G).id f.val)))).val) := by
  have hlhs : ((ofGradedCat G).comp (ofGradedAssoc G k h ((ofGradedCat G).comp g f))
      (ofGradedAssoc G ((ofGradedCat G).comp k h) g f)).val =
    ((ofGradedCat G).id ((ofGradedCat G).comp ((ofGradedCat G).comp ((ofGradedCat G).comp k h) g) f).val).val :=
    ofGraded_comp_is_id G _ _ rfl rfl
  have hrhs1 : (ofGradedHcomp' G (ofGradedAssoc G k h g) ((ofGradedCat G).id f.val)).val =
    ((ofGradedCat G).id ((ofGradedCat G).comp ((ofGradedCat G).comp ((ofGradedCat G).comp k h) g) f).val).val :=
    ofGraded_hcomp_is_id G _ _ rfl rfl
  have hrhs2 : ((ofGradedCat G).comp (ofGradedAssoc G k ((ofGradedCat G).comp h g) f)
      (ofGradedHcomp' G (ofGradedAssoc G k h g) ((ofGradedCat G).id f.val))).val =
    ((ofGradedCat G).id ((ofGradedCat G).comp ((ofGradedCat G).comp ((ofGradedCat G).comp k h) g) f).val).val :=
    ofGraded_comp_is_id G _ _ rfl hrhs1
  have hrhs3 : (ofGradedHcomp' G ((ofGradedCat G).id k.val) (ofGradedAssoc G h g f)).val =
    ((ofGradedCat G).id ((ofGradedCat G).comp k ((ofGradedCat G).comp ((ofGradedCat G).comp h g) f)).val).val :=
    ofGraded_hcomp_is_id G _ _ rfl rfl
  have hrhs : ((ofGradedCat G).comp (ofGradedHcomp' G ((ofGradedCat G).id k.val) (ofGradedAssoc G h g f))
      ((ofGradedCat G).comp (ofGradedAssoc G k ((ofGradedCat G).comp h g) f)
        (ofGradedHcomp' G (ofGradedAssoc G k h g) ((ofGradedCat G).id f.val)))).val =
    ((ofGradedCat G).id ((ofGradedCat G).comp ((ofGradedCat G).comp ((ofGradedCat G).comp k h) g) f).val).val :=
    ofGraded_comp_is_id G _ _ hrhs3 hrhs2
  rw [hlhs, hrhs]
  exact treeEquiv_refl (ofGradedCat G) (fun x => ofGraded_comp_id_left G ((ofGradedCat G).id x)) _

lemma ofGraded_triangle_equiv (G : GradedStrictOmega) {A B D : (ofGradedCat G).Ob}
    (g : Hom (ofGradedCat G).toSingleSortedGlobular B D)
    (f : Hom (ofGradedCat G).toSingleSortedGlobular A B) :
    Nonempty (TreeEquiv (ofGradedCat G)
      ((ofGradedCat G).comp (ofGradedHcomp' G ((ofGradedCat G).id g.val) (ofGradedLeftUnit G f))
        (ofGradedAssoc G g ((ofGradedCat G).id B) f)).val
      (ofGradedHcomp' G (ofGradedRightUnit G g) ((ofGradedCat G).id f.val)).val) := by
  have hlhs1 : (ofGradedHcomp' G ((ofGradedCat G).id g.val) (ofGradedLeftUnit G f)).val =
    ((ofGradedCat G).id ((ofGradedCat G).comp g ((ofGradedCat G).comp ((ofGradedCat G).id B) f)).val).val :=
    ofGraded_hcomp_is_id G _ _ rfl rfl
  have hlhs : ((ofGradedCat G).comp (ofGradedHcomp' G ((ofGradedCat G).id g.val) (ofGradedLeftUnit G f))
      (ofGradedAssoc G g ((ofGradedCat G).id B) f)).val =
    ((ofGradedCat G).id ((ofGradedCat G).comp ((ofGradedCat G).comp g ((ofGradedCat G).id B)) f).val).val :=
    ofGraded_comp_is_id G _ _ hlhs1 rfl
  have hrhs : (ofGradedHcomp' G (ofGradedRightUnit G g) ((ofGradedCat G).id f.val)).val =
    ((ofGradedCat G).id ((ofGradedCat G).comp ((ofGradedCat G).comp g ((ofGradedCat G).id B)) f).val).val :=
    ofGraded_hcomp_is_id G _ _ rfl rfl
  rw [hlhs, hrhs]
  exact treeEquiv_refl (ofGradedCat G) (fun x => ofGraded_comp_id_left G ((ofGradedCat G).id x)) _

lemma ofGraded_assoc_equiv (G : GradedStrictOmega) {A B D E : (ofGradedCat G).Ob}
    (h : Hom (ofGradedCat G).toSingleSortedGlobular D E)
    (g : Hom (ofGradedCat G).toSingleSortedGlobular B D)
    (f : Hom (ofGradedCat G).toSingleSortedGlobular A B) :
    Nonempty (TreeEquiv (ofGradedCat G)
      ((ofGradedCat G).comp ((ofGradedCat G).comp h g) f).val
      ((ofGradedCat G).comp h ((ofGradedCat G).comp g f)).val) := by
  rw [ofGraded_comp_assoc G h g f]
  exact treeEquiv_refl (ofGradedCat G) (fun x => ofGraded_comp_id_left G ((ofGradedCat G).id x)) _

lemma ofGraded_leftUnit_equiv (G : GradedStrictOmega) {A B : (ofGradedCat G).Ob}
    (f : Hom (ofGradedCat G).toSingleSortedGlobular A B) :
    Nonempty (TreeEquiv (ofGradedCat G) ((ofGradedCat G).comp ((ofGradedCat G).id B) f).val f.val) := by
  rw [ofGraded_comp_id_left G f]
  exact treeEquiv_refl (ofGradedCat G) (fun x => ofGraded_comp_id_left G ((ofGradedCat G).id x)) _

lemma ofGraded_rightUnit_equiv (G : GradedStrictOmega) {A B : (ofGradedCat G).Ob}
    (f : Hom (ofGradedCat G).toSingleSortedGlobular A B) :
    Nonempty (TreeEquiv (ofGradedCat G) ((ofGradedCat G).comp f ((ofGradedCat G).id A)).val f.val) := by
  rw [ofGraded_comp_id_right G f]
  exact treeEquiv_refl (ofGradedCat G) (fun x => ofGraded_comp_id_left G ((ofGradedCat G).id x)) _

set_option maxHeartbeats 800000 in
def ofGradedWeakOmega (G : GradedStrictOmega) : SingleSortedWeakOmega :=
  ⟨ofGradedCat G, ofGradedHcomp' G, ofGradedAssoc G, ofGradedLeftUnit G, ofGradedRightUnit G,
    ofGraded_assoc_equiv G, ofGraded_leftUnit_equiv G, ofGraded_rightUnit_equiv G,
    ofGraded_pentagon_equiv G, ofGraded_triangle_equiv G⟩

lemma ofGraded_isNCell (G : GradedStrictOmega) (k n : Nat) (c : G.Cell n) :
    isNCell (ofGradedGlob G) k ⟨n, c⟩ ↔ k ≤ n := by
  induction k generalizing n with
  | zero =>
    constructor
    · intro _; exact Nat.zero_le n
    · intro _; trivial
  | succ k ih =>
    cases n with
    | zero =>
      constructor
      · rintro ⟨h, _⟩; exact False.elim (Nat.not_lt_zero 0 h)
      · intro h; exact False.elim (Nat.not_lt_zero k h)
    | succ m =>
      constructor
      · rintro ⟨_, hd, _⟩
        exact Nat.succ_le_succ ((ih m (G.src c)).mp hd)
      · intro h
        refine ⟨Nat.zero_lt_succ m, ?_, ?_⟩
        · exact (ih m (G.src c)).mpr (Nat.le_of_succ_le_succ h)
        · exact (ih m (G.tgt c)).mpr (Nat.le_of_succ_le_succ h)

/-! Part 3: Untyped single-sorted dimension pathologies -/

def unitCat : SingleSortedCat where
  Ob := Unit
  IsArrow := fun _ => True
  dom := fun _ _ => ()
  cod := fun _ _ => ()
  globular := fun _ _ _ _ => ⟨rfl, rfl⟩
  id := fun _ => ⟨(), trivial, rfl, rfl⟩
  comp := fun _ _ => ⟨(), trivial, rfl, rfl⟩

def unitWeakOmega : SingleSortedWeakOmega where
  toSingleSortedCat := unitCat
  hcomp := fun _ _ => ⟨(), trivial, rfl, rfl⟩
  assoc := fun _ _ _ => ⟨(), trivial, rfl, rfl⟩
  leftUnit := fun _ => ⟨(), trivial, rfl, rfl⟩
  rightUnit := fun _ => ⟨(), trivial, rfl, rfl⟩
  assoc_equiv := fun _ _ _ => treeEquiv_refl unitCat (fun _ => rfl) ()
  leftUnit_equiv := fun _ => treeEquiv_refl unitCat (fun _ => rfl) ()
  rightUnit_equiv := fun _ => treeEquiv_refl unitCat (fun _ => rfl) ()
  pentagon_equiv := fun _ _ _ _ => treeEquiv_refl unitCat (fun _ => rfl) ()
  triangle_equiv := fun _ _ => treeEquiv_refl unitCat (fun _ => rfl) ()

lemma unit_isNCell_all (n : Nat) :
    isNCell unitWeakOmega.toSingleSortedGlobular n () := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨trivial, ih, ih⟩

def mixedDimGlob : SingleSortedGlobular where
  Ob := Bool
  IsArrow := fun b => b = true
  dom := fun _ _ => true
  cod := fun _ _ => false
  globular := fun _ _ _ hcod => False.elim (Bool.noConfusion hcod)

/-! Part 4: Non-contractibility of TreeEquiv and coherence separation -/

def mkDeloopTree (f : Hom (ofGradedGlob deloopZ2) ⟨0, ()⟩ ⟨0, ()⟩)
    (T0 : TreeEquiv (ofGradedCat deloopZ2)
      ((ofGradedCat deloopZ2).comp f f).val ((ofGradedCat deloopZ2).id ⟨0, ()⟩).val) :
    TreeEquiv (ofGradedCat deloopZ2) ⟨0, ()⟩ ⟨0, ()⟩ := by
  let C := ofGradedCat deloopZ2
  let Z : C.Ob := ⟨0, ()⟩
  let X := mergeX C Z Z T0.X T0.X
  let f0 : ∀ t : List Bool, Hom C.toSingleSortedGlobular (X (t ++ [false])) (X (t ++ [true])) :=
    fun t => match t with
    | [] => f
    | false :: t' => homCongr
      (mergeX_false_cons C Z Z T0.X T0.X _ (append_singleton_ne_nil t' false)).symm
      (mergeX_false_cons C Z Z T0.X T0.X _ (append_singleton_ne_nil t' true)).symm (T0.f0 t')
    | true :: t' => homCongr
      (mergeX_true_cons C Z Z T0.X T0.X _ (append_singleton_ne_nil t' false)).symm
      (mergeX_true_cons C Z Z T0.X T0.X _ (append_singleton_ne_nil t' true)).symm (T0.f0 t')
  let f1 : ∀ t : List Bool, Hom C.toSingleSortedGlobular (X (t ++ [true])) (X (t ++ [false])) :=
    fun t => match t with
    | [] => f
    | false :: t' => homCongr
      (mergeX_false_cons C Z Z T0.X T0.X _ (append_singleton_ne_nil t' true)).symm
      (mergeX_false_cons C Z Z T0.X T0.X _ (append_singleton_ne_nil t' false)).symm (T0.f1 t')
    | true :: t' => homCongr
      (mergeX_true_cons C Z Z T0.X T0.X _ (append_singleton_ne_nil t' true)).symm
      (mergeX_true_cons C Z Z T0.X T0.X _ (append_singleton_ne_nil t' false)).symm (T0.f1 t')
  refine {
    X := X
    root0 := rfl
    root1 := rfl
    f0 := f0
    f1 := f1
    child00 := fun t => ?_
    child01 := fun t => ?_
    child10 := fun t => ?_
    child11 := fun t => ?_
  }
  · cases t with
    | nil => exact T0.root0
    | cons b t' =>
      cases b
      · exact (mergeX_false_cons C Z Z T0.X T0.X _ (append_pair_ne_nil t' false false)).trans
          ((T0.child00 t').trans (comp_homCongr_val C
            (mergeX_false_cons C Z Z T0.X T0.X _ (append_singleton_ne_nil t' false)).symm
            (mergeX_false_cons C Z Z T0.X T0.X _ (append_singleton_ne_nil t' true)).symm
            (mergeX_false_cons C Z Z T0.X T0.X _ (append_singleton_ne_nil t' false)).symm
            (T0.f1 t') (T0.f0 t')).symm)
      · exact (mergeX_true_cons C Z Z T0.X T0.X _ (append_pair_ne_nil t' false false)).trans
          ((T0.child00 t').trans (comp_homCongr_val C
            (mergeX_true_cons C Z Z T0.X T0.X _ (append_singleton_ne_nil t' false)).symm
            (mergeX_true_cons C Z Z T0.X T0.X _ (append_singleton_ne_nil t' true)).symm
            (mergeX_true_cons C Z Z T0.X T0.X _ (append_singleton_ne_nil t' false)).symm
            (T0.f1 t') (T0.f0 t')).symm)
  · cases t with
    | nil => exact T0.root1
    | cons b t' =>
      cases b
      · exact (mergeX_false_cons C Z Z T0.X T0.X _ (append_pair_ne_nil t' false true)).trans
          ((T0.child01 t').trans (id_congr_val C
            (mergeX_false_cons C Z Z T0.X T0.X _ (append_singleton_ne_nil t' false)).symm).symm)
      · exact (mergeX_true_cons C Z Z T0.X T0.X _ (append_pair_ne_nil t' false true)).trans
          ((T0.child01 t').trans (id_congr_val C
            (mergeX_true_cons C Z Z T0.X T0.X _ (append_singleton_ne_nil t' false)).symm).symm)
  · cases t with
    | nil => exact T0.root0
    | cons b t' =>
      cases b
      · exact (mergeX_false_cons C Z Z T0.X T0.X _ (append_pair_ne_nil t' true false)).trans
          ((T0.child10 t').trans (comp_homCongr_val C
            (mergeX_false_cons C Z Z T0.X T0.X _ (append_singleton_ne_nil t' true)).symm
            (mergeX_false_cons C Z Z T0.X T0.X _ (append_singleton_ne_nil t' false)).symm
            (mergeX_false_cons C Z Z T0.X T0.X _ (append_singleton_ne_nil t' true)).symm
            (T0.f0 t') (T0.f1 t')).symm)
      · exact (mergeX_true_cons C Z Z T0.X T0.X _ (append_pair_ne_nil t' true false)).trans
          ((T0.child10 t').trans (comp_homCongr_val C
            (mergeX_true_cons C Z Z T0.X T0.X _ (append_singleton_ne_nil t' true)).symm
            (mergeX_true_cons C Z Z T0.X T0.X _ (append_singleton_ne_nil t' false)).symm
            (mergeX_true_cons C Z Z T0.X T0.X _ (append_singleton_ne_nil t' true)).symm
            (T0.f0 t') (T0.f1 t')).symm)
  · cases t with
    | nil => exact T0.root1
    | cons b t' =>
      cases b
      · exact (mergeX_false_cons C Z Z T0.X T0.X _ (append_pair_ne_nil t' true true)).trans
          ((T0.child11 t').trans (id_congr_val C
            (mergeX_false_cons C Z Z T0.X T0.X _ (append_singleton_ne_nil t' true)).symm).symm)
      · exact (mergeX_true_cons C Z Z T0.X T0.X _ (append_pair_ne_nil t' true true)).trans
          ((T0.child11 t').trans (id_congr_val C
            (mergeX_true_cons C Z Z T0.X T0.X _ (append_singleton_ne_nil t' true)).symm).symm)

lemma deloopZ2_noncontractible :
    ∃ T1 T2 : TreeEquiv (ofGradedCat deloopZ2) ⟨0, ()⟩ ⟨0, ()⟩, T1 ≠ T2 := by
  have hid : ∀ x : (ofGradedCat deloopZ2).Ob,
      ((ofGradedCat deloopZ2).comp ((ofGradedCat deloopZ2).id x) ((ofGradedCat deloopZ2).id x)).val =
      ((ofGradedCat deloopZ2).id x).val :=
    fun x => ofGraded_comp_id_left deloopZ2 ((ofGradedCat deloopZ2).id x)
  let fid : Hom (ofGradedGlob deloopZ2) ⟨0, ()⟩ ⟨0, ()⟩ := ⟨⟨1, false⟩, Nat.zero_lt_succ 0, rfl, rfl⟩
  let fflip : Hom (ofGradedGlob deloopZ2) ⟨0, ()⟩ ⟨0, ()⟩ := ⟨⟨1, true⟩, Nat.zero_lt_succ 0, rfl, rfl⟩
  have h_id_base : Nonempty (TreeEquiv (ofGradedCat deloopZ2)
      ((ofGradedCat deloopZ2).comp fid fid).val ((ofGradedCat deloopZ2).id ⟨0, ()⟩).val) := by
    have hcomp : ((ofGradedCat deloopZ2).comp fid fid).val = ((ofGradedCat deloopZ2).id ⟨0, ()⟩).val := rfl
    rw [hcomp]
    exact treeEquiv_refl _ hid _
  have h_flip_base : Nonempty (TreeEquiv (ofGradedCat deloopZ2)
      ((ofGradedCat deloopZ2).comp fflip fflip).val ((ofGradedCat deloopZ2).id ⟨0, ()⟩).val) := by
    have hcomp : ((ofGradedCat deloopZ2).comp fflip fflip).val = ((ofGradedCat deloopZ2).id ⟨0, ()⟩).val := by
      have hv := ofGraded_comp_val deloopZ2 fflip fflip true true rfl rfl rfl
      rw [hv]
      rfl
    rw [hcomp]
    exact treeEquiv_refl _ hid _
  rcases h_id_base with ⟨Tid⟩
  rcases h_flip_base with ⟨Tflip⟩
  refine ⟨mkDeloopTree fid Tid, mkDeloopTree fflip Tflip, ?_⟩
  intro h
  have hv : ((mkDeloopTree fid Tid).f0 []).val = ((mkDeloopTree fflip Tflip).f0 []).val := by rw [h]
  dsimp only [mkDeloopTree, fid, fflip] at hv
  cases hv

lemma trunc2Z2_pentagon_fails :
    ¬ Nonempty (TreeEquiv trunc2Z2Cat
      (.cell2 false (pentagonPath1Bit true true true false))
      (.cell2 false (pentagonPath2Bit true true true false))) := by
  rintro ⟨T⟩
  have hf := T.f0 []
  dsimp only [List.nil_append] at hf
  rw [T.root0, T.root1] at hf
  rcases hf with ⟨v, hv, hd, hc⟩
  cases v with
  | obj0 => exact False.elim hv
  | cell1 _ => cases hd
  | cell2 _ _ => cases hd
  | idHigher n a b =>
    cases n with
    | zero =>
      dsimp only [trunc2Z2Cat] at hd hc
      have h1 : Trunc2Z2Cell.cell2 a b = .cell2 false false := hd
      have h2 : Trunc2Z2Cell.cell2 a b = .cell2 false true := hc
      cases h1.symm.trans h2
    | succ _ => cases hd

inductive TinyCell : Type where
  | obj0 : TinyCell
  | cell1 : TinyCell
  | cell2 : Bool → TinyCell
  | cell3 : Bool → Bool → TinyCell
  | idHigher : Nat → Bool → Bool → TinyCell

def tinyCat : SingleSortedCat where
  Ob := TinyCell
  IsArrow := fun x => match x with | .obj0 => False | _ => True
  dom := fun x hx => match x, hx with
    | .obj0, h => False.elim h
    | .cell1, _ => .obj0
    | .cell2 _, _ => .cell1
    | .cell3 a _, _ => .cell2 a
    | .idHigher 0 a b, _ => .cell3 a b
    | .idHigher (n + 1) a b, _ => .idHigher n a b
  cod := fun x hx => match x, hx with
    | .obj0, h => False.elim h
    | .cell1, _ => .obj0
    | .cell2 _, _ => .cell1
    | .cell3 _ b, _ => .cell2 b
    | .idHigher 0 a b, _ => .cell3 a b
    | .idHigher (n + 1) a b, _ => .idHigher n a b
  globular := fun α hα hdom hcod => by
    cases α with
    | obj0 => exact False.elim hα
    | cell1 => exact False.elim hdom
    | cell2 _ => exact ⟨rfl, rfl⟩
    | cell3 _ _ => exact ⟨rfl, rfl⟩
    | idHigher n _ _ =>
      cases n with
      | zero => exact ⟨rfl, rfl⟩
      | succ _ => exact ⟨rfl, rfl⟩
  id := fun x => match x with
    | .obj0 => ⟨.cell1, trivial, rfl, rfl⟩
    | .cell1 => ⟨.cell2 false, trivial, rfl, rfl⟩
    | .cell2 a => ⟨.cell3 a a, trivial, rfl, rfl⟩
    | .cell3 a b => ⟨.idHigher 0 a b, trivial, rfl, rfl⟩
    | .idHigher n a b => ⟨.idHigher (n + 1) a b, trivial, rfl, rfl⟩
  comp := fun {A B D} g f => by
    rcases g with ⟨gv, hgv, hgd, hgc⟩
    rcases f with ⟨fv, hfv, hfd, hfc⟩
    cases gv with
    | obj0 => exact False.elim hgv
    | cell1 =>
      cases fv with
      | obj0 => exact False.elim hfv
      | cell1 => exact ⟨.cell1, trivial, hfd, hgc⟩
      | cell2 _ => exact False.elim (by cases (hgd.trans hfc.symm))
      | cell3 _ _ => exact False.elim (by cases (hgd.trans hfc.symm))
      | idHigher n _ _ => cases n <;> exact False.elim (by cases (hgd.trans hfc.symm))
    | cell2 b2 =>
      cases fv with
      | obj0 => exact False.elim hfv
      | cell1 => exact False.elim (by cases (hgd.trans hfc.symm))
      | cell2 b1 => exact ⟨.cell2 (xor b2 b1), trivial, hfd, hgc⟩
      | cell3 _ _ => exact False.elim (by cases (hgd.trans hfc.symm))
      | idHigher n _ _ => cases n <;> exact False.elim (by cases (hgd.trans hfc.symm))
    | cell3 a2 b2 =>
      cases fv with
      | obj0 => exact False.elim hfv
      | cell1 => exact False.elim (by cases (hgd.trans hfc.symm))
      | cell2 _ => exact False.elim (by cases (hgd.trans hfc.symm))
      | cell3 a1 b1 => exact ⟨.cell3 a1 b2, trivial, hfd, hgc⟩
      | idHigher n _ _ => cases n <;> exact False.elim (by cases (hgd.trans hfc.symm))
    | idHigher n2 a2 b2 =>
      cases n2 with
      | zero =>
        cases fv with
        | obj0 => exact False.elim hfv
        | cell1 => exact False.elim (by cases (hgd.trans hfc.symm))
        | cell2 _ => exact False.elim (by cases (hgd.trans hfc.symm))
        | cell3 _ _ => exact False.elim (by cases (hgd.trans hfc.symm))
        | idHigher n1 a1 b1 =>
          cases n1 with
          | zero =>
            exact ⟨.idHigher 0 a2 b2, trivial, by
              have heq := hgd.trans hfc.symm
              rw [heq]; exact hfd, hgc⟩
          | succ _ => exact False.elim (by cases (hgd.trans hfc.symm))
      | succ m2 =>
        cases fv with
        | obj0 => exact False.elim hfv
        | cell1 => exact False.elim (by cases (hgd.trans hfc.symm))
        | cell2 _ => exact False.elim (by cases (hgd.trans hfc.symm))
        | cell3 _ _ => exact False.elim (by cases (hgd.trans hfc.symm))
        | idHigher n1 a1 b1 =>
          cases n1 with
          | zero => exact False.elim (by cases (hgd.trans hfc.symm))
          | succ m1 =>
            exact ⟨.idHigher (m2 + 1) a2 b2, trivial, by
              have heq := hgd.trans hfc.symm
              rw [heq]; exact hfd, hgc⟩

lemma tiny_comp_id_id (x : tinyCat.Ob) :
    (tinyCat.comp (tinyCat.id x) (tinyCat.id x)).val = (tinyCat.id x).val := by
  cases x with
  | obj0 => rfl
  | cell1 => rfl
  | cell2 _ => rfl
  | cell3 _ _ => rfl
  | idHigher n _ _ => cases n <;> rfl

lemma tiny_cell2_equiv (a b : Bool) :
    Nonempty (TreeEquiv tinyCat (.cell2 a) (.cell2 b)) :=
  (treeEquiv_unfold tinyCat (.cell2 a) (.cell2 b)).mpr
    ⟨⟨.cell3 a b, trivial, rfl, rfl⟩, ⟨.cell3 b a, trivial, rfl, rfl⟩,
      treeEquiv_refl tinyCat tiny_comp_id_id (.cell3 a a),
      treeEquiv_refl tinyCat tiny_comp_id_id (.cell3 b b)⟩

lemma tiny_comp_id_left {A B : tinyCat.Ob} (f : Hom tinyCat.toSingleSortedGlobular A B) :
    (tinyCat.comp (tinyCat.id B) f).val = f.val := by
  rcases f with ⟨fv, hfv, hfd, hfc⟩
  cases fv with
  | obj0 => exact False.elim hfv
  | cell1 =>
    dsimp only [tinyCat] at hfc; subst hfc; rfl
  | cell2 b =>
    dsimp only [tinyCat] at hfc; subst hfc
    cases b <;> rfl
  | cell3 a b =>
    dsimp only [tinyCat] at hfc; subst hfc; rfl
  | idHigher n a b =>
    dsimp only [tinyCat] at hfc; subst hfc
    cases n <;> rfl

lemma tiny_comp_id_right {A B : tinyCat.Ob} (f : Hom tinyCat.toSingleSortedGlobular A B) :
    (tinyCat.comp f (tinyCat.id A)).val = f.val := by
  rcases f with ⟨fv, hfv, hfd, hfc⟩
  cases fv with
  | obj0 => exact False.elim hfv
  | cell1 =>
    dsimp only [tinyCat] at hfd; subst hfd; rfl
  | cell2 b =>
    dsimp only [tinyCat] at hfd; subst hfd
    cases b <;> rfl
  | cell3 a b =>
    dsimp only [tinyCat] at hfd; subst hfd; rfl
  | idHigher n a b =>
    dsimp only [tinyCat] at hfd; subst hfd
    cases n <;> rfl

lemma tiny_comp_assoc {A B D E : tinyCat.Ob}
    (h : Hom tinyCat.toSingleSortedGlobular D E)
    (g : Hom tinyCat.toSingleSortedGlobular B D)
    (f : Hom tinyCat.toSingleSortedGlobular A B) :
    (tinyCat.comp (tinyCat.comp h g) f).val = (tinyCat.comp h (tinyCat.comp g f)).val := by
  rcases h with ⟨hv, hhv, hhd, hhc⟩
  rcases g with ⟨gv, hgv, hgd, hgc⟩
  rcases f with ⟨fv, hfv, hfd, hfc⟩
  cases hv with
  | obj0 => exact False.elim hhv
  | cell1 =>
    cases gv with
    | obj0 => exact False.elim hgv
    | cell1 =>
      cases fv with
      | obj0 => exact False.elim hfv
      | cell1 => rfl
      | cell2 _ => exact False.elim (by cases (hgd.trans hfc.symm))
      | cell3 _ _ => exact False.elim (by cases (hgd.trans hfc.symm))
      | idHigher n _ _ => cases n <;> exact False.elim (by cases (hgd.trans hfc.symm))
    | cell2 _ => exact False.elim (by cases (hhd.trans hgc.symm))
    | cell3 _ _ => exact False.elim (by cases (hhd.trans hgc.symm))
    | idHigher n _ _ => cases n <;> exact False.elim (by cases (hhd.trans hgc.symm))
  | cell2 bh =>
    cases gv with
    | obj0 => exact False.elim hgv
    | cell1 => exact False.elim (by cases (hhd.trans hgc.symm))
    | cell2 bg =>
      cases fv with
      | obj0 => exact False.elim hfv
      | cell1 => exact False.elim (by cases (hgd.trans hfc.symm))
      | cell2 bf =>
        dsimp only [tinyCat]
        cases bh <;> cases bg <;> cases bf <;> rfl
      | cell3 _ _ => exact False.elim (by cases (hgd.trans hfc.symm))
      | idHigher n _ _ => cases n <;> exact False.elim (by cases (hgd.trans hfc.symm))
    | cell3 _ _ => exact False.elim (by cases (hhd.trans hgc.symm))
    | idHigher n _ _ => cases n <;> exact False.elim (by cases (hhd.trans hgc.symm))
  | cell3 ah bh =>
    cases gv with
    | obj0 => exact False.elim hgv
    | cell1 => exact False.elim (by cases (hhd.trans hgc.symm))
    | cell2 _ => exact False.elim (by cases (hhd.trans hgc.symm))
    | cell3 ag bg =>
      cases fv with
      | obj0 => exact False.elim hfv
      | cell1 => exact False.elim (by cases (hgd.trans hfc.symm))
      | cell2 _ => exact False.elim (by cases (hgd.trans hfc.symm))
      | cell3 af bf => rfl
      | idHigher n _ _ => cases n <;> exact False.elim (by cases (hgd.trans hfc.symm))
    | idHigher n _ _ => cases n <;> exact False.elim (by cases (hhd.trans hgc.symm))
  | idHigher nh ah bh =>
    cases nh with
    | zero =>
      cases gv with
      | obj0 => exact False.elim hgv
      | cell1 => exact False.elim (by cases (hhd.trans hgc.symm))
      | cell2 _ => exact False.elim (by cases (hhd.trans hgc.symm))
      | cell3 _ _ => exact False.elim (by cases (hhd.trans hgc.symm))
      | idHigher ng ag bg =>
        cases ng with
        | zero =>
          cases fv with
          | obj0 => exact False.elim hfv
          | cell1 => exact False.elim (by cases (hgd.trans hfc.symm))
          | cell2 _ => exact False.elim (by cases (hgd.trans hfc.symm))
          | cell3 _ _ => exact False.elim (by cases (hgd.trans hfc.symm))
          | idHigher nf af bf =>
            cases nf with
            | zero =>
              dsimp only [tinyCat] at hhd hhc hgd hgc hfd hfc
              have e1 : TinyCell.cell3 ah bh = .cell3 ag bg := hhd.trans hgc.symm
              injection e1 with ea eb
              subst ea; subst eb
              rfl
            | succ _ => exact False.elim (by cases (hgd.trans hfc.symm))
        | succ _ => exact False.elim (by cases (hhd.trans hgc.symm))
    | succ mh =>
      cases gv with
      | obj0 => exact False.elim hgv
      | cell1 => exact False.elim (by cases (hhd.trans hgc.symm))
      | cell2 _ => exact False.elim (by cases (hhd.trans hgc.symm))
      | cell3 _ _ => exact False.elim (by cases (hhd.trans hgc.symm))
      | idHigher ng ag bg =>
        cases ng with
        | zero => exact False.elim (by cases (hhd.trans hgc.symm))
        | succ mg =>
          cases fv with
          | obj0 => exact False.elim hfv
          | cell1 => exact False.elim (by cases (hgd.trans hfc.symm))
          | cell2 _ => exact False.elim (by cases (hgd.trans hfc.symm))
          | cell3 _ _ => exact False.elim (by cases (hgd.trans hfc.symm))
          | idHigher nf af bf =>
            cases nf with
            | zero => exact False.elim (by cases (hgd.trans hfc.symm))
            | succ mf =>
              dsimp only [tinyCat] at hhd hhc hgd hgc hfd hfc
              have e1 : TinyCell.idHigher mh ah bh = .idHigher mg ag bg := hhd.trans hgc.symm
              injection e1 with em ea eb
              subst em; subst ea; subst eb
              rfl

def tinyHcompVal : TinyCell → TinyCell → TinyCell
  | .cell2 bβ, .cell2 bα => .cell2 (xor bβ bα)
  | .cell3 aβ bβ, .cell3 aα bα => .cell3 (xor aβ aα) (xor bβ bα)
  | .idHigher nβ _ bβ, .idHigher _ aα _ => .idHigher nβ aα bβ
  | _, _ => .obj0

lemma tinyHcomp_isArr {A B D : tinyCat.Ob}
    {g1 g2 : Hom tinyCat.toSingleSortedGlobular B D}
    {f1 f2 : Hom tinyCat.toSingleSortedGlobular A B}
    (β : Hom tinyCat.toSingleSortedGlobular g1.val g2.val)
    (α : Hom tinyCat.toSingleSortedGlobular f1.val f2.val) :
    tinyCat.IsArrow (tinyHcompVal β.val α.val) := by
  rcases g1 with ⟨gv1, hgv1, hgd1, hgc1⟩
  rcases f1 with ⟨fv1, hfv1, hfd1, hfc1⟩
  rcases β with ⟨βv, hβv, hβd, hβc⟩
  rcases α with ⟨αv, hαv, hαd, hαc⟩
  cases βv with
  | obj0 => exact False.elim hβv
  | cell1 =>
    dsimp only [tinyCat] at hβd; subst hβd; exact False.elim hgv1
  | cell2 _ =>
    cases αv with
    | obj0 => exact False.elim hαv
    | cell1 => dsimp only [tinyCat] at hαd; subst hαd; exact False.elim hfv1
    | cell2 _ => trivial
    | cell3 _ _ =>
      dsimp only [tinyCat] at hβd hαd; subst hβd; subst hαd
      exact False.elim (by cases (hgd1.trans hfc1.symm))
    | idHigher n _ _ =>
      cases n with
      | zero =>
        dsimp only [tinyCat] at hβd hαd; subst hβd; subst hαd
        exact False.elim (by cases (hgd1.trans hfc1.symm))
      | succ k =>
        dsimp only [tinyCat] at hβd hαd; subst hβd; subst hαd
        cases k <;> exact False.elim (by cases (hgd1.trans hfc1.symm))
  | cell3 _ _ =>
    cases αv with
    | obj0 => exact False.elim hαv
    | cell1 => dsimp only [tinyCat] at hαd; subst hαd; exact False.elim hfv1
    | cell2 _ =>
      dsimp only [tinyCat] at hβd hαd; subst hβd; subst hαd
      exact False.elim (by cases (hgd1.trans hfc1.symm))
    | cell3 _ _ => trivial
    | idHigher n _ _ =>
      cases n with
      | zero =>
        dsimp only [tinyCat] at hβd hαd; subst hβd; subst hαd
        exact False.elim (by cases (hgd1.trans hfc1.symm))
      | succ k =>
        dsimp only [tinyCat] at hβd hαd; subst hβd; subst hαd
        cases k <;> exact False.elim (by cases (hgd1.trans hfc1.symm))
  | idHigher nβ _ _ =>
    cases nβ with
    | zero =>
      cases αv with
      | obj0 => exact False.elim hαv
      | cell1 => dsimp only [tinyCat] at hαd; subst hαd; exact False.elim hfv1
      | cell2 _ =>
        dsimp only [tinyCat] at hβd hαd; subst hβd; subst hαd
        exact False.elim (by cases (hgd1.trans hfc1.symm))
      | cell3 _ _ =>
        dsimp only [tinyCat] at hβd hαd; subst hβd; subst hαd
        exact False.elim (by cases (hgd1.trans hfc1.symm))
      | idHigher nα _ _ =>
        cases nα with
        | zero => trivial
        | succ mα =>
          dsimp only [tinyCat] at hβd hαd; subst hβd; subst hαd
          cases mα <;> exact False.elim (by cases (hgd1.trans hfc1.symm))
    | succ mβ =>
      cases αv with
      | obj0 => exact False.elim hαv
      | cell1 => dsimp only [tinyCat] at hαd; subst hαd; exact False.elim hfv1
      | cell2 _ =>
        dsimp only [tinyCat] at hβd hαd; subst hβd; subst hαd
        cases mβ <;> exact False.elim (by cases (hgd1.trans hfc1.symm))
      | cell3 _ _ =>
        dsimp only [tinyCat] at hβd hαd; subst hβd; subst hαd
        cases mβ <;> exact False.elim (by cases (hgd1.trans hfc1.symm))
      | idHigher nα _ _ =>
        cases nα with
        | zero =>
          dsimp only [tinyCat] at hβd hαd; subst hβd; subst hαd
          cases mβ <;> exact False.elim (by cases (hgd1.trans hfc1.symm))
        | succ _ => trivial

lemma tinyHcomp_dom_cod {A B D : tinyCat.Ob}
    {g1 g2 : Hom tinyCat.toSingleSortedGlobular B D}
    {f1 f2 : Hom tinyCat.toSingleSortedGlobular A B}
    (β : Hom tinyCat.toSingleSortedGlobular g1.val g2.val)
    (α : Hom tinyCat.toSingleSortedGlobular f1.val f2.val) :
    tinyCat.dom (tinyHcompVal β.val α.val) (tinyHcomp_isArr β α) = (tinyCat.comp g1 f1).val ∧
    tinyCat.cod (tinyHcompVal β.val α.val) (tinyHcomp_isArr β α) = (tinyCat.comp g2 f2).val := by
  rcases g1 with ⟨gv1, hgv1, hgd1, hgc1⟩
  rcases g2 with ⟨gv2, hgv2, hgd2, hgc2⟩
  rcases f1 with ⟨fv1, hfv1, hfd1, hfc1⟩
  rcases f2 with ⟨fv2, hfv2, hfd2, hfc2⟩
  rcases β with ⟨βv, hβv, hβd, hβc⟩
  rcases α with ⟨αv, hαv, hαd, hαc⟩
  cases βv with
  | obj0 => exact False.elim hβv
  | cell1 =>
    dsimp only [tinyCat] at hβd; subst hβd; exact False.elim hgv1
  | cell2 bβ =>
    cases αv with
    | obj0 => exact False.elim hαv
    | cell1 => dsimp only [tinyCat] at hαd; subst hαd; exact False.elim hfv1
    | cell2 bα =>
      dsimp only [tinyCat] at hβd hβc hαd hαc
      subst hβd; subst hβc; subst hαd; subst hαc
      exact ⟨rfl, rfl⟩
    | cell3 _ _ =>
      dsimp only [tinyCat] at hβd hαd; subst hβd; subst hαd
      exact False.elim (by cases (hgd1.trans hfc1.symm))
    | idHigher n _ _ =>
      cases n with
      | zero =>
        dsimp only [tinyCat] at hβd hαd; subst hβd; subst hαd
        exact False.elim (by cases (hgd1.trans hfc1.symm))
      | succ k =>
        dsimp only [tinyCat] at hβd hαd; subst hβd; subst hαd
        cases k <;> exact False.elim (by cases (hgd1.trans hfc1.symm))
  | cell3 aβ bβ =>
    cases αv with
    | obj0 => exact False.elim hαv
    | cell1 => dsimp only [tinyCat] at hαd; subst hαd; exact False.elim hfv1
    | cell2 _ =>
      dsimp only [tinyCat] at hβd hαd; subst hβd; subst hαd
      exact False.elim (by cases (hgd1.trans hfc1.symm))
    | cell3 aα bα =>
      dsimp only [tinyCat] at hβd hβc hαd hαc
      subst hβd; subst hβc; subst hαd; subst hαc
      exact ⟨rfl, rfl⟩
    | idHigher n _ _ =>
      cases n with
      | zero =>
        dsimp only [tinyCat] at hβd hαd; subst hβd; subst hαd
        exact False.elim (by cases (hgd1.trans hfc1.symm))
      | succ k =>
        dsimp only [tinyCat] at hβd hαd; subst hβd; subst hαd
        cases k <;> exact False.elim (by cases (hgd1.trans hfc1.symm))
  | idHigher nβ aβ bβ =>
    cases nβ with
    | zero =>
      cases αv with
      | obj0 => exact False.elim hαv
      | cell1 => dsimp only [tinyCat] at hαd; subst hαd; exact False.elim hfv1
      | cell2 _ =>
        dsimp only [tinyCat] at hβd hαd; subst hβd; subst hαd
        exact False.elim (by cases (hgd1.trans hfc1.symm))
      | cell3 _ _ =>
        dsimp only [tinyCat] at hβd hαd; subst hβd; subst hαd
        exact False.elim (by cases (hgd1.trans hfc1.symm))
      | idHigher nα aα bα =>
        cases nα with
        | zero =>
          dsimp only [tinyCat] at hβd hβc hαd hαc
          subst hβd; subst hβc; subst hαd; subst hαc
          dsimp only [tinyCat] at hgd1 hfc1
          injection hgd1.trans hfc1.symm with ea; subst ea
          exact ⟨rfl, rfl⟩
        | succ mα =>
          dsimp only [tinyCat] at hβd hαd; subst hβd; subst hαd
          cases mα <;> exact False.elim (by cases (hgd1.trans hfc1.symm))
    | succ mβ =>
      cases αv with
      | obj0 => exact False.elim hαv
      | cell1 => dsimp only [tinyCat] at hαd; subst hαd; exact False.elim hfv1
      | cell2 _ =>
        dsimp only [tinyCat] at hβd hαd; subst hβd; subst hαd
        cases mβ <;> exact False.elim (by cases (hgd1.trans hfc1.symm))
      | cell3 _ _ =>
        dsimp only [tinyCat] at hβd hαd; subst hβd; subst hαd
        cases mβ <;> exact False.elim (by cases (hgd1.trans hfc1.symm))
      | idHigher nα aα bα =>
        cases nα with
        | zero =>
          dsimp only [tinyCat] at hβd hαd; subst hβd; subst hαd
          cases mβ <;> exact False.elim (by cases (hgd1.trans hfc1.symm))
        | succ mα =>
          dsimp only [tinyCat] at hβd hβc hαd hαc
          subst hβd; subst hβc; subst hαd; subst hαc
          cases mβ with
          | zero =>
            cases mα with
            | zero =>
              dsimp only [tinyCat] at hgd1 hfc1
              injection hgd1.trans hfc1.symm with ea eb; subst ea; subst eb
              exact ⟨rfl, rfl⟩
            | succ _ =>
              dsimp only [tinyCat] at hgd1 hfc1
              exact False.elim (by cases (hgd1.trans hfc1.symm))
          | succ kβ =>
            cases mα with
            | zero =>
              dsimp only [tinyCat] at hgd1 hfc1
              exact False.elim (by cases (hgd1.trans hfc1.symm))
            | succ kα =>
              dsimp only [tinyCat] at hgd1 hfc1
              injection hgd1.trans hfc1.symm with em ea eb; subst em; subst ea; subst eb
              exact ⟨rfl, rfl⟩

def tinyHcomp {A B D : tinyCat.Ob}
    {g1 g2 : Hom tinyCat.toSingleSortedGlobular B D}
    {f1 f2 : Hom tinyCat.toSingleSortedGlobular A B}
    (β : Hom tinyCat.toSingleSortedGlobular g1.val g2.val)
    (α : Hom tinyCat.toSingleSortedGlobular f1.val f2.val) :
    Hom tinyCat.toSingleSortedGlobular (tinyCat.comp g1 f1).val (tinyCat.comp g2 f2).val :=
  ⟨tinyHcompVal β.val α.val, tinyHcomp_isArr β α,
    (tinyHcomp_dom_cod β α).1, (tinyHcomp_dom_cod β α).2⟩

def tinyAssoc {A B D E : tinyCat.Ob}
    (h : Hom tinyCat.toSingleSortedGlobular D E)
    (g : Hom tinyCat.toSingleSortedGlobular B D)
    (f : Hom tinyCat.toSingleSortedGlobular A B) :
    Hom tinyCat.toSingleSortedGlobular
      (tinyCat.comp (tinyCat.comp h g) f).val
      (tinyCat.comp h (tinyCat.comp g f)).val := by
  rcases h with ⟨hv, hhv, hhd, hhc⟩
  rcases g with ⟨gv, hgv, hgd, hgc⟩
  rcases f with ⟨fv, hfv, hfd, hfc⟩
  cases hv with
  | obj0 => exact False.elim hhv
  | cell1 =>
    cases gv with
    | obj0 => exact False.elim hgv
    | cell1 =>
      cases fv with
      | obj0 => exact False.elim hfv
      | cell1 => exact ⟨.cell2 true, trivial, rfl, rfl⟩
      | cell2 _ => exact False.elim (by cases (hgd.trans hfc.symm))
      | cell3 _ _ => exact False.elim (by cases (hgd.trans hfc.symm))
      | idHigher n _ _ => cases n <;> exact False.elim (by cases (hgd.trans hfc.symm))
    | cell2 _ => exact False.elim (by cases (hhd.trans hgc.symm))
    | cell3 _ _ => exact False.elim (by cases (hhd.trans hgc.symm))
    | idHigher n _ _ => cases n <;> exact False.elim (by cases (hhd.trans hgc.symm))
  | _ =>
    let h' : Hom tinyCat.toSingleSortedGlobular D E := ⟨_, hhv, hhd, hhc⟩
    let g' : Hom tinyCat.toSingleSortedGlobular B D := ⟨_, hgv, hgd, hgc⟩
    let f' : Hom tinyCat.toSingleSortedGlobular A B := ⟨_, hfv, hfd, hfc⟩
    let i := tinyCat.id (tinyCat.comp (tinyCat.comp h' g') f').val
    exact ⟨i.val, i.isArr, i.dom_eq, i.cod_eq.trans (tiny_comp_assoc h' g' f')⟩

lemma tiny_comp_is_id {A B D : tinyCat.Ob}
    (g : Hom tinyCat.toSingleSortedGlobular B D)
    (f : Hom tinyCat.toSingleSortedGlobular A B)
    (hg : g.val = (tinyCat.id B).val)
    (hf : f.val = (tinyCat.id A).val) :
    (tinyCat.comp g f).val = (tinyCat.id A).val := by
  rcases g with ⟨gv, hgv, hgd, hgc⟩
  rcases f with ⟨fv, hfv, hfd, hfc⟩
  dsimp only at hg hf
  subst hg; subst hf
  cases A with
  | obj0 =>
    have hBA : B = .obj0 := hfc.symm
    subst hBA; rfl
  | cell1 =>
    have hBA : B = .cell1 := hfc.symm
    subst hBA; rfl
  | cell2 a =>
    have hBA : B = .cell2 a := hfc.symm
    subst hBA; rfl
  | cell3 a b =>
    have hBA : B = .cell3 a b := hfc.symm
    subst hBA; rfl
  | idHigher n a b =>
    have hBA : B = .idHigher n a b := hfc.symm
    subst hBA; cases n <;> rfl

lemma tiny_hcomp_is_id {A B D : tinyCat.Ob}
    {g1 g2 : Hom tinyCat.toSingleSortedGlobular B D}
    {f1 f2 : Hom tinyCat.toSingleSortedGlobular A B}
    (β : Hom tinyCat.toSingleSortedGlobular g1.val g2.val)
    (α : Hom tinyCat.toSingleSortedGlobular f1.val f2.val)
    (hβ : β.val = (tinyCat.id g1.val).val)
    (hα : α.val = (tinyCat.id f1.val).val) :
    (tinyHcomp β α).val = (tinyCat.id (tinyCat.comp g1 f1).val).val := by
  rcases g1 with ⟨gv1, hgv1, hgd1, hgc1⟩
  rcases g2 with ⟨gv2, hgv2, hgd2, hgc2⟩
  rcases f1 with ⟨fv1, hfv1, hfd1, hfc1⟩
  rcases f2 with ⟨fv2, hfv2, hfd2, hfc2⟩
  rcases β with ⟨βv, hβv, hβd, hβc⟩
  rcases α with ⟨αv, hαv, hαd, hαc⟩
  dsimp only at hβ hα
  subst hβ; subst hα
  cases gv1 with
  | obj0 => exact False.elim hgv1
  | cell1 =>
    have h2 : gv2 = .cell1 := hβc.symm
    subst h2
    cases fv1 with
    | obj0 => exact False.elim hfv1
    | cell1 =>
      have h4 : fv2 = .cell1 := hαc.symm
      subst h4; rfl
    | cell2 _ => exact False.elim (by cases (hgd1.trans hfc1.symm))
    | cell3 _ _ => exact False.elim (by cases (hgd1.trans hfc1.symm))
    | idHigher n _ _ => cases n <;> exact False.elim (by cases (hgd1.trans hfc1.symm))
  | cell2 bg =>
    have h2 : gv2 = .cell2 bg := hβc.symm
    subst h2
    cases fv1 with
    | obj0 => exact False.elim hfv1
    | cell1 => exact False.elim (by cases (hgd1.trans hfc1.symm))
    | cell2 bf =>
      have h4 : fv2 = .cell2 bf := hαc.symm
      subst h4; rfl
    | cell3 _ _ => exact False.elim (by cases (hgd1.trans hfc1.symm))
    | idHigher n _ _ => cases n <;> exact False.elim (by cases (hgd1.trans hfc1.symm))
  | cell3 ag bg =>
    have h2 : gv2 = .cell3 ag bg := hβc.symm
    subst h2
    cases fv1 with
    | obj0 => exact False.elim hfv1
    | cell1 => exact False.elim (by cases (hgd1.trans hfc1.symm))
    | cell2 _ => exact False.elim (by cases (hgd1.trans hfc1.symm))
    | cell3 af bf =>
      have h4 : fv2 = .cell3 af bf := hαc.symm
      subst h4
      dsimp only [tinyCat] at hgd1 hfc1
      have heq : TinyCell.cell2 ag = .cell2 bf := hgd1.trans hfc1.symm
      injection heq with eab; subst eab
      rfl
    | idHigher n _ _ => cases n <;> exact False.elim (by cases (hgd1.trans hfc1.symm))
  | idHigher ng ag bg =>
    cases ng with
    | zero =>
      have h2 : gv2 = .idHigher 0 ag bg := hβc.symm
      subst h2
      cases fv1 with
      | obj0 => exact False.elim hfv1
      | cell1 => exact False.elim (by cases (hgd1.trans hfc1.symm))
      | cell2 _ => exact False.elim (by cases (hgd1.trans hfc1.symm))
      | cell3 _ _ => exact False.elim (by cases (hgd1.trans hfc1.symm))
      | idHigher nf af bf =>
        cases nf with
        | zero =>
          have h4 : fv2 = .idHigher 0 af bf := hαc.symm
          subst h4
          dsimp only [tinyCat] at hgd1 hfc1
          have heq : TinyCell.cell3 ag bg = .cell3 af bf := hgd1.trans hfc1.symm
          injection heq with ea eb; subst ea; subst eb
          rfl
        | succ _ => exact False.elim (by cases (hgd1.trans hfc1.symm))
    | succ mg =>
      have h2 : gv2 = .idHigher (mg + 1) ag bg := hβc.symm
      subst h2
      cases fv1 with
      | obj0 => exact False.elim hfv1
      | cell1 => exact False.elim (by cases (hgd1.trans hfc1.symm))
      | cell2 _ => exact False.elim (by cases (hgd1.trans hfc1.symm))
      | cell3 _ _ => exact False.elim (by cases (hgd1.trans hfc1.symm))
      | idHigher nf af bf =>
        cases nf with
        | zero => exact False.elim (by cases (hgd1.trans hfc1.symm))
        | succ mf =>
          have h4 : fv2 = .idHigher (mf + 1) af bf := hαc.symm
          subst h4
          dsimp only [tinyCat] at hgd1 hfc1
          have heq : TinyCell.idHigher mg ag bg = .idHigher mf af bf := hgd1.trans hfc1.symm
          injection heq with em ea eb; subst em; subst ea; subst eb
          rfl

lemma tinyAssoc_is_id {A B D E : tinyCat.Ob}
    (h : Hom tinyCat.toSingleSortedGlobular D E)
    (g : Hom tinyCat.toSingleSortedGlobular B D)
    (f : Hom tinyCat.toSingleSortedGlobular A B)
    (hh : h.val ≠ .cell1) :
    (tinyAssoc h g f).val = (tinyCat.id (tinyCat.comp (tinyCat.comp h g) f).val).val := by
  rcases h with ⟨hv, hhv, hhd, hhc⟩
  cases hv with
  | obj0 => exact False.elim hhv
  | cell1 => exact False.elim (hh rfl)
  | cell2 _ => rfl
  | cell3 _ _ => rfl
  | idHigher n _ _ => cases n <;> rfl

lemma tiny_ne_cell1_prev {A B D : tinyCat.Ob}
    (g : Hom tinyCat.toSingleSortedGlobular B D)
    (f : Hom tinyCat.toSingleSortedGlobular A B)
    (hg : g.val ≠ .cell1) : f.val ≠ .cell1 := by
  rcases g with ⟨gv, hgv, hgd, hgc⟩
  rcases f with ⟨fv, hfv, hfd, hfc⟩
  intro hf
  dsimp only at hf
  subst hf
  have hB : B = .obj0 := hfc.symm
  subst hB
  cases gv with
  | obj0 => exact False.elim hgv
  | cell1 => exact hg rfl
  | cell2 _ => cases hgd
  | cell3 _ _ => cases hgd
  | idHigher n _ _ => cases n <;> cases hgd

lemma tiny_comp_ne_cell1 {A B D : tinyCat.Ob}
    (g : Hom tinyCat.toSingleSortedGlobular B D)
    (f : Hom tinyCat.toSingleSortedGlobular A B)
    (hg : g.val ≠ .cell1) : (tinyCat.comp g f).val ≠ .cell1 := by
  rcases g with ⟨gv, hgv, hgd, hgc⟩
  rcases f with ⟨fv, hfv, hfd, hfc⟩
  cases gv with
  | obj0 => exact False.elim hgv
  | cell1 => exact False.elim (hg rfl)
  | cell2 _ =>
    cases fv with
    | obj0 => exact False.elim hfv
    | cell1 => exact False.elim (by cases (hgd.trans hfc.symm))
    | cell2 _ => intro h; cases h
    | cell3 _ _ => exact False.elim (by cases (hgd.trans hfc.symm))
    | idHigher n _ _ => cases n <;> exact False.elim (by cases (hgd.trans hfc.symm))
  | cell3 _ _ =>
    cases fv with
    | obj0 => exact False.elim hfv
    | cell1 => exact False.elim (by cases (hgd.trans hfc.symm))
    | cell2 _ => exact False.elim (by cases (hgd.trans hfc.symm))
    | cell3 _ _ => intro h; cases h
    | idHigher n _ _ => cases n <;> exact False.elim (by cases (hgd.trans hfc.symm))
  | idHigher ng _ _ =>
    cases ng with
    | zero =>
      cases fv with
      | obj0 => exact False.elim hfv
      | cell1 => exact False.elim (by cases (hgd.trans hfc.symm))
      | cell2 _ => exact False.elim (by cases (hgd.trans hfc.symm))
      | cell3 _ _ => exact False.elim (by cases (hgd.trans hfc.symm))
      | idHigher nf _ _ =>
        cases nf with
        | zero => intro h; cases h
        | succ _ => exact False.elim (by cases (hgd.trans hfc.symm))
    | succ _ =>
      cases fv with
      | obj0 => exact False.elim hfv
      | cell1 => exact False.elim (by cases (hgd.trans hfc.symm))
      | cell2 _ => exact False.elim (by cases (hgd.trans hfc.symm))
      | cell3 _ _ => exact False.elim (by cases (hgd.trans hfc.symm))
      | idHigher nf _ _ =>
        cases nf with
        | zero => exact False.elim (by cases (hgd.trans hfc.symm))
        | succ _ => intro h; cases h

lemma tinyCat_comp_cell1 {X Y Z : tinyCat.Ob}
    (g : Hom tinyCat.toSingleSortedGlobular Y Z)
    (f : Hom tinyCat.toSingleSortedGlobular X Y)
    (hg : g.val = .cell1) (hf : f.val = .cell1) :
    (tinyCat.comp g f).val = .cell1 := by
  rcases g with ⟨gv, _, _, _⟩
  rcases f with ⟨fv, _, _, _⟩
  dsimp only at hg hf; subst hg; subst hf; rfl

lemma tinyCat_comp_cell2 {X Y Z : tinyCat.Ob}
    (g : Hom tinyCat.toSingleSortedGlobular Y Z)
    (f : Hom tinyCat.toSingleSortedGlobular X Y)
    (bg bf : Bool) (hg : g.val = .cell2 bg) (hf : f.val = .cell2 bf) :
    (tinyCat.comp g f).val = .cell2 (xor bg bf) := by
  rcases g with ⟨gv, _, _, _⟩
  rcases f with ⟨fv, _, _, _⟩
  dsimp only at hg hf; subst hg; subst hf; rfl

lemma tinyAssoc_cell1 {X Y Z W : tinyCat.Ob}
    (h : Hom tinyCat.toSingleSortedGlobular Z W)
    (g : Hom tinyCat.toSingleSortedGlobular Y Z)
    (f : Hom tinyCat.toSingleSortedGlobular X Y)
    (hh : h.val = .cell1) (hg : g.val = .cell1) (hf : f.val = .cell1) :
    (tinyAssoc h g f).val = .cell2 true := by
  rcases h with ⟨hv, _, _, _⟩
  rcases g with ⟨gv, _, _, _⟩
  rcases f with ⟨fv, _, _, _⟩
  dsimp only at hh hg hf; subst hh; subst hg; subst hf; rfl

lemma tinyHcomp_cell2 {X Y Z : tinyCat.Ob}
    {g1 g2 : Hom tinyCat.toSingleSortedGlobular Y Z}
    {f1 f2 : Hom tinyCat.toSingleSortedGlobular X Y}
    (β : Hom tinyCat.toSingleSortedGlobular g1.val g2.val)
    (α : Hom tinyCat.toSingleSortedGlobular f1.val f2.val)
    (bβ bα : Bool)
    (hg1 : g1.val = .cell1) (hg2 : g2.val = .cell1)
    (hf1 : f1.val = .cell1) (hf2 : f2.val = .cell1)
    (hβ : β.val = .cell2 bβ) (hα : α.val = .cell2 bα) :
    (tinyHcomp β α).val = .cell2 (xor bβ bα) := by
  rcases g1 with ⟨gv1, _, _, _⟩
  rcases g2 with ⟨gv2, _, _, _⟩
  rcases f1 with ⟨fv1, _, _, _⟩
  rcases f2 with ⟨fv2, _, _, _⟩
  rcases β with ⟨βv, _, _, _⟩
  rcases α with ⟨αv, _, _, _⟩
  dsimp only at hg1 hg2 hf1 hf2 hβ hα
  subst hg1; subst hg2; subst hf1; subst hf2; subst hβ; subst hα; rfl

lemma tiny_pentagon_equiv {A B D E F : tinyCat.Ob}
    (k : Hom tinyCat.toSingleSortedGlobular E F)
    (h : Hom tinyCat.toSingleSortedGlobular D E)
    (g : Hom tinyCat.toSingleSortedGlobular B D)
    (f : Hom tinyCat.toSingleSortedGlobular A B) :
    Nonempty (TreeEquiv tinyCat
      (tinyCat.comp (tinyAssoc k h (tinyCat.comp g f)) (tinyAssoc (tinyCat.comp k h) g f)).val
      (tinyCat.comp (tinyHcomp (tinyCat.id k.val) (tinyAssoc h g f))
        (tinyCat.comp (tinyAssoc k (tinyCat.comp h g) f) (tinyHcomp (tinyAssoc k h g) (tinyCat.id f.val)))).val) := by
  by_cases hk : k.val = .cell1
  · rcases k with ⟨kv, hkv, hkd, hkc⟩
    dsimp only at hk; subst hk
    rcases h with ⟨hv, hhv, hhd, hhc⟩
    cases hv with
    | obj0 => exact False.elim hhv
    | cell1 =>
      rcases g with ⟨gv, hgv, hgd, hgc⟩
      cases gv with
      | obj0 => exact False.elim hgv
      | cell1 =>
        rcases f with ⟨fv, hfv, hfd, hfc⟩
        cases fv with
        | obj0 => exact False.elim hfv
        | cell1 =>
          let k0 : Hom tinyCat.toSingleSortedGlobular E F := ⟨.cell1, hkv, hkd, hkc⟩
          let h0 : Hom tinyCat.toSingleSortedGlobular D E := ⟨.cell1, hhv, hhd, hhc⟩
          let g0 : Hom tinyCat.toSingleSortedGlobular B D := ⟨.cell1, hgv, hgd, hgc⟩
          let f0 : Hom tinyCat.toSingleSortedGlobular A B := ⟨.cell1, hfv, hfd, hfc⟩
          have hlhs : (tinyCat.comp (tinyAssoc k0 h0 (tinyCat.comp g0 f0))
              (tinyAssoc (tinyCat.comp k0 h0) g0 f0)).val = .cell2 false :=
            tinyCat_comp_cell2 _ _ true true
              (tinyAssoc_cell1 k0 h0 (tinyCat.comp g0 f0) rfl rfl (tinyCat_comp_cell1 g0 f0 rfl rfl))
              (tinyAssoc_cell1 (tinyCat.comp k0 h0) g0 f0 (tinyCat_comp_cell1 k0 h0 rfl rfl) rfl rfl)
          have h1 : (tinyHcomp (tinyCat.id k0.val) (tinyAssoc h0 g0 f0)).val = .cell2 true :=
            tinyHcomp_cell2 (tinyCat.id k0.val) (tinyAssoc h0 g0 f0) false true
              rfl rfl rfl rfl rfl (tinyAssoc_cell1 h0 g0 f0 rfl rfl rfl)
          have h2 : (tinyAssoc k0 (tinyCat.comp h0 g0) f0).val = .cell2 true :=
            tinyAssoc_cell1 k0 (tinyCat.comp h0 g0) f0 rfl (tinyCat_comp_cell1 h0 g0 rfl rfl) rfl
          have h3 : (tinyHcomp (tinyAssoc k0 h0 g0) (tinyCat.id f0.val)).val = .cell2 true :=
            tinyHcomp_cell2 (tinyAssoc k0 h0 g0) (tinyCat.id f0.val) true false
              (tinyCat_comp_cell1 k0 h0 rfl rfl) rfl rfl rfl (tinyAssoc_cell1 k0 h0 g0 rfl rfl rfl) rfl
          have h23 : (tinyCat.comp (tinyAssoc k0 (tinyCat.comp h0 g0) f0)
              (tinyHcomp (tinyAssoc k0 h0 g0) (tinyCat.id f0.val))).val = .cell2 false :=
            tinyCat_comp_cell2 _ _ true true h2 h3
          have hrhs : (tinyCat.comp (tinyHcomp (tinyCat.id k0.val) (tinyAssoc h0 g0 f0))
              (tinyCat.comp (tinyAssoc k0 (tinyCat.comp h0 g0) f0)
                (tinyHcomp (tinyAssoc k0 h0 g0) (tinyCat.id f0.val)))).val = .cell2 true :=
            tinyCat_comp_cell2 _ _ true false h1 h23
          exact hlhs.symm ▸ hrhs.symm ▸ tiny_cell2_equiv false true
        | cell2 _ => exact False.elim (by cases (hgd.trans hfc.symm))
        | cell3 _ _ => exact False.elim (by cases (hgd.trans hfc.symm))
        | idHigher n _ _ => cases n <;> exact False.elim (by cases (hgd.trans hfc.symm))
      | cell2 _ => exact False.elim (by cases (hhd.trans hgc.symm))
      | cell3 _ _ => exact False.elim (by cases (hhd.trans hgc.symm))
      | idHigher n _ _ => cases n <;> exact False.elim (by cases (hhd.trans hgc.symm))
    | cell2 _ => exact False.elim (by cases (hkd.trans hhc.symm))
    | cell3 _ _ => exact False.elim (by cases (hkd.trans hhc.symm))
    | idHigher n _ _ => cases n <;> exact False.elim (by cases (hkd.trans hhc.symm))
  · have hh : h.val ≠ .cell1 := tiny_ne_cell1_prev k h hk
    have hkh : (tinyCat.comp k h).val ≠ .cell1 := tiny_comp_ne_cell1 k h hk
    have hlhs : (tinyCat.comp (tinyAssoc k h (tinyCat.comp g f)) (tinyAssoc (tinyCat.comp k h) g f)).val =
        (tinyCat.id (tinyCat.comp (tinyCat.comp (tinyCat.comp k h) g) f).val).val :=
      tiny_comp_is_id _ _ (tinyAssoc_is_id k h (tinyCat.comp g f) hk)
        (tinyAssoc_is_id (tinyCat.comp k h) g f hkh)
    have hrhs1 : (tinyHcomp (tinyAssoc k h g) (tinyCat.id f.val)).val =
        (tinyCat.id (tinyCat.comp (tinyCat.comp (tinyCat.comp k h) g) f).val).val :=
      tiny_hcomp_is_id _ _ (tinyAssoc_is_id k h g hk) rfl
    have hrhs2 : (tinyCat.comp (tinyAssoc k (tinyCat.comp h g) f)
        (tinyHcomp (tinyAssoc k h g) (tinyCat.id f.val))).val =
        (tinyCat.id (tinyCat.comp (tinyCat.comp (tinyCat.comp k h) g) f).val).val :=
      tiny_comp_is_id _ _ (tinyAssoc_is_id k (tinyCat.comp h g) f hk) hrhs1
    have hrhs3 : (tinyHcomp (tinyCat.id k.val) (tinyAssoc h g f)).val =
        (tinyCat.id (tinyCat.comp k (tinyCat.comp (tinyCat.comp h g) f)).val).val :=
      tiny_hcomp_is_id _ _ rfl (tinyAssoc_is_id h g f hh)
    have hrhs : (tinyCat.comp (tinyHcomp (tinyCat.id k.val) (tinyAssoc h g f))
        (tinyCat.comp (tinyAssoc k (tinyCat.comp h g) f) (tinyHcomp (tinyAssoc k h g) (tinyCat.id f.val)))).val =
        (tinyCat.id (tinyCat.comp (tinyCat.comp (tinyCat.comp k h) g) f).val).val :=
      tiny_comp_is_id _ _ hrhs3 hrhs2
    rw [hlhs, hrhs]
    exact treeEquiv_refl tinyCat tiny_comp_id_id _

def tinyLeftUnit {A B : tinyCat.Ob}
    (f : Hom tinyCat.toSingleSortedGlobular A B) :
    Hom tinyCat.toSingleSortedGlobular (tinyCat.comp (tinyCat.id B) f).val f.val :=
  let i := tinyCat.id (tinyCat.comp (tinyCat.id B) f).val
  ⟨i.val, i.isArr, i.dom_eq, i.cod_eq.trans (tiny_comp_id_left f)⟩

def tinyRightUnit {A B : tinyCat.Ob}
    (f : Hom tinyCat.toSingleSortedGlobular A B) :
    Hom tinyCat.toSingleSortedGlobular (tinyCat.comp f (tinyCat.id A)).val f.val :=
  let i := tinyCat.id (tinyCat.comp f (tinyCat.id A)).val
  ⟨i.val, i.isArr, i.dom_eq, i.cod_eq.trans (tiny_comp_id_right f)⟩

lemma tinyLeftUnit_cell1 {X Y : tinyCat.Ob}
    (f : Hom tinyCat.toSingleSortedGlobular X Y) (hf : f.val = .cell1) :
    (tinyLeftUnit f).val = .cell2 false := by
  rcases f with ⟨fv, hfv, hfd, hfc⟩
  dsimp only at hf; subst hf
  have hY : Y = .obj0 := hfc.symm
  subst hY; rfl

lemma tinyRightUnit_cell1 {X Y : tinyCat.Ob}
    (g : Hom tinyCat.toSingleSortedGlobular X Y) (hg : g.val = .cell1) :
    (tinyRightUnit g).val = .cell2 false := by
  rcases g with ⟨gv, hgv, hgd, hgc⟩
  dsimp only at hg; subst hg
  have hX : X = .obj0 := hgd.symm
  subst hX; rfl

lemma tiny_triangle_equiv {A B D : tinyCat.Ob}
    (g : Hom tinyCat.toSingleSortedGlobular B D)
    (f : Hom tinyCat.toSingleSortedGlobular A B) :
    Nonempty (TreeEquiv tinyCat
      (tinyCat.comp (tinyHcomp (tinyCat.id g.val) (tinyLeftUnit f))
        (tinyAssoc g (tinyCat.id B) f)).val
      (tinyHcomp (tinyRightUnit g) (tinyCat.id f.val)).val) := by
  by_cases hg : g.val = .cell1
  · rcases g with ⟨gv, hgv, hgd, hgc⟩
    dsimp only at hg; subst hg
    rcases f with ⟨fv, hfv, hfd, hfc⟩
    cases fv with
    | obj0 => exact False.elim hfv
    | cell1 =>
      have hB : B = .obj0 := hgd.symm
      subst hB
      let g0 : Hom tinyCat.toSingleSortedGlobular .obj0 D := ⟨.cell1, hgv, hgd, hgc⟩
      let f0 : Hom tinyCat.toSingleSortedGlobular A .obj0 := ⟨.cell1, hfv, hfd, hfc⟩
      have h1 : (tinyHcomp (tinyCat.id g0.val) (tinyLeftUnit f0)).val = .cell2 false :=
        tinyHcomp_cell2 (tinyCat.id g0.val) (tinyLeftUnit f0) false false
          rfl rfl (tinyCat_comp_cell1 (tinyCat.id .obj0) f0 rfl rfl) rfl rfl
          (tinyLeftUnit_cell1 f0 rfl)
      have h2 : (tinyAssoc g0 (tinyCat.id TinyCell.obj0) f0).val = .cell2 true :=
        tinyAssoc_cell1 g0 (tinyCat.id TinyCell.obj0) f0 rfl rfl rfl
      have hlhs : (tinyCat.comp (tinyHcomp (tinyCat.id g0.val) (tinyLeftUnit f0))
          (tinyAssoc g0 (tinyCat.id TinyCell.obj0) f0)).val = .cell2 true :=
        tinyCat_comp_cell2 _ _ false true h1 h2
      have hrhs : (tinyHcomp (tinyRightUnit g0) (tinyCat.id f0.val)).val = .cell2 false :=
        tinyHcomp_cell2 (tinyRightUnit g0) (tinyCat.id f0.val) false false
          (tinyCat_comp_cell1 g0 (tinyCat.id .obj0) rfl rfl) rfl rfl rfl
          (tinyRightUnit_cell1 g0 rfl) rfl
      exact hlhs.symm ▸ hrhs.symm ▸ tiny_cell2_equiv true false
    | cell2 _ => exact False.elim (by cases (hgd.trans hfc.symm))
    | cell3 _ _ => exact False.elim (by cases (hgd.trans hfc.symm))
    | idHigher n _ _ => cases n <;> exact False.elim (by cases (hgd.trans hfc.symm))
  · have hlhs1 : (tinyHcomp (tinyCat.id g.val) (tinyLeftUnit f)).val =
        (tinyCat.id (tinyCat.comp g (tinyCat.comp (tinyCat.id B) f)).val).val :=
      tiny_hcomp_is_id _ _ rfl rfl
    have hlhs : (tinyCat.comp (tinyHcomp (tinyCat.id g.val) (tinyLeftUnit f))
        (tinyAssoc g (tinyCat.id B) f)).val =
        (tinyCat.id (tinyCat.comp (tinyCat.comp g (tinyCat.id B)) f).val).val :=
      tiny_comp_is_id _ _ hlhs1 (tinyAssoc_is_id g (tinyCat.id B) f hg)
    have hrhs : (tinyHcomp (tinyRightUnit g) (tinyCat.id f.val)).val =
        (tinyCat.id (tinyCat.comp (tinyCat.comp g (tinyCat.id B)) f).val).val :=
      tiny_hcomp_is_id _ _ rfl rfl
    rw [hlhs, hrhs]
    exact treeEquiv_refl tinyCat tiny_comp_id_id _

lemma tiny_assoc_equiv {A B D E : tinyCat.Ob}
    (h : Hom tinyCat.toSingleSortedGlobular D E)
    (g : Hom tinyCat.toSingleSortedGlobular B D)
    (f : Hom tinyCat.toSingleSortedGlobular A B) :
    Nonempty (TreeEquiv tinyCat
      (tinyCat.comp (tinyCat.comp h g) f).val
      (tinyCat.comp h (tinyCat.comp g f)).val) := by
  rw [tiny_comp_assoc]
  exact treeEquiv_refl tinyCat tiny_comp_id_id _

lemma tiny_leftUnit_equiv {A B : tinyCat.Ob}
    (f : Hom tinyCat.toSingleSortedGlobular A B) :
    Nonempty (TreeEquiv tinyCat (tinyCat.comp (tinyCat.id B) f).val f.val) := by
  rw [tiny_comp_id_left f]
  exact treeEquiv_refl tinyCat tiny_comp_id_id _

lemma tiny_rightUnit_equiv {A B : tinyCat.Ob}
    (f : Hom tinyCat.toSingleSortedGlobular A B) :
    Nonempty (TreeEquiv tinyCat (tinyCat.comp f (tinyCat.id A)).val f.val) := by
  rw [tiny_comp_id_right f]
  exact treeEquiv_refl tinyCat tiny_comp_id_id _

set_option maxHeartbeats 800000 in
def tinyWeakOmega : SingleSortedWeakOmega where
  toSingleSortedCat := tinyCat
  hcomp := tinyHcomp
  assoc := tinyAssoc
  leftUnit := tinyLeftUnit
  rightUnit := tinyRightUnit
  assoc_equiv := tiny_assoc_equiv
  leftUnit_equiv := tiny_leftUnit_equiv
  rightUnit_equiv := tiny_rightUnit_equiv
  pentagon_equiv := tiny_pentagon_equiv
  triangle_equiv := tiny_triangle_equiv

lemma tiny_pentagon_ne_aux (o : tinyCat.Ob)
    (c1 : Hom tinyCat.toSingleSortedGlobular o o) (hc1 : c1.val = .cell1) :
    (tinyCat.comp (tinyAssoc c1 c1 (tinyCat.comp c1 c1))
      (tinyAssoc (tinyCat.comp c1 c1) c1 c1)).val ≠
    (tinyCat.comp (tinyHcomp (tinyCat.id c1.val) (tinyAssoc c1 c1 c1))
      (tinyCat.comp (tinyAssoc c1 (tinyCat.comp c1 c1) c1)
        (tinyHcomp (tinyAssoc c1 c1 c1) (tinyCat.id c1.val)))).val := by
  have hlhs : (tinyCat.comp (tinyAssoc c1 c1 (tinyCat.comp c1 c1))
      (tinyAssoc (tinyCat.comp c1 c1) c1 c1)).val = .cell2 false :=
    tinyCat_comp_cell2 _ _ true true
      (tinyAssoc_cell1 c1 c1 (tinyCat.comp c1 c1) hc1 hc1 (tinyCat_comp_cell1 c1 c1 hc1 hc1))
      (tinyAssoc_cell1 (tinyCat.comp c1 c1) c1 c1 (tinyCat_comp_cell1 c1 c1 hc1 hc1) hc1 hc1)
  have hid : (tinyCat.id c1.val).val = .cell2 false := by rw [hc1]; rfl
  have h1 : (tinyHcomp (tinyCat.id c1.val) (tinyAssoc c1 c1 c1)).val = .cell2 true :=
    tinyHcomp_cell2 (tinyCat.id c1.val) (tinyAssoc c1 c1 c1) false true
      hc1 hc1 (tinyCat_comp_cell1 (tinyCat.comp c1 c1) c1 (tinyCat_comp_cell1 c1 c1 hc1 hc1) hc1)
      (tinyCat_comp_cell1 c1 (tinyCat.comp c1 c1) hc1 (tinyCat_comp_cell1 c1 c1 hc1 hc1))
      hid (tinyAssoc_cell1 c1 c1 c1 hc1 hc1 hc1)
  have h2 : (tinyAssoc c1 (tinyCat.comp c1 c1) c1).val = .cell2 true :=
    tinyAssoc_cell1 c1 (tinyCat.comp c1 c1) c1 hc1 (tinyCat_comp_cell1 c1 c1 hc1 hc1) hc1
  have h3 : (tinyHcomp (tinyAssoc c1 c1 c1) (tinyCat.id c1.val)).val = .cell2 true :=
    tinyHcomp_cell2 (tinyAssoc c1 c1 c1) (tinyCat.id c1.val) true false
      (tinyCat_comp_cell1 (tinyCat.comp c1 c1) c1 (tinyCat_comp_cell1 c1 c1 hc1 hc1) hc1)
      (tinyCat_comp_cell1 c1 (tinyCat.comp c1 c1) hc1 (tinyCat_comp_cell1 c1 c1 hc1 hc1)) hc1 hc1
      (tinyAssoc_cell1 c1 c1 c1 hc1 hc1 hc1) hid
  have h23 : (tinyCat.comp (tinyAssoc c1 (tinyCat.comp c1 c1) c1)
      (tinyHcomp (tinyAssoc c1 c1 c1) (tinyCat.id c1.val))).val = .cell2 false :=
    tinyCat_comp_cell2 _ _ true true h2 h3
  have hrhs : (tinyCat.comp (tinyHcomp (tinyCat.id c1.val) (tinyAssoc c1 c1 c1))
      (tinyCat.comp (tinyAssoc c1 (tinyCat.comp c1 c1) c1)
        (tinyHcomp (tinyAssoc c1 c1 c1) (tinyCat.id c1.val)))).val = .cell2 true :=
    tinyCat_comp_cell2 _ _ true false h1 h23
  intro h
  exact Bool.noConfusion (TinyCell.cell2.inj (hlhs.symm.trans (h.trans hrhs)))

lemma tiny_pentagon_ne :
    let c1 : Hom tinyCat.toSingleSortedGlobular .obj0 .obj0 := ⟨.cell1, trivial, rfl, rfl⟩
    (tinyCat.comp (tinyAssoc c1 c1 (tinyCat.comp c1 c1))
      (tinyAssoc (tinyCat.comp c1 c1) c1 c1)).val ≠
    (tinyCat.comp (tinyHcomp (tinyCat.id c1.val) (tinyAssoc c1 c1 c1))
      (tinyCat.comp (tinyAssoc c1 (tinyCat.comp c1 c1) c1)
        (tinyHcomp (tinyAssoc c1 c1 c1) (tinyCat.id c1.val)))).val :=
  tiny_pentagon_ne_aux .obj0 ⟨.cell1, trivial, rfl, rfl⟩ rfl

end OMA.P_mo_153204

theorem OMA.solution : type_of% @OMA.S_mo_153204.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact OMA.P_mo_153204.isNCell_mono
  · exact OMA.P_mo_153204.treeEquiv_unfold
  · exact OMA.P_mo_153204.treeEquiv_symm
  · exact OMA.P_mo_153204.treeEquiv_refl
  · intro G
    exact ⟨⟨OMA.P_mo_153204.ofGradedWeakOmega G, rfl⟩, OMA.P_mo_153204.ofGraded_isNCell G⟩
  · exact ⟨OMA.P_mo_153204.unitWeakOmega, (), trivial, rfl, rfl, OMA.P_mo_153204.unit_isNCell_all⟩
  · exact ⟨OMA.P_mo_153204.mixedDimGlob, true, false,
      ⟨⟨true, rfl, rfl, rfl⟩⟩, rfl, Bool.noConfusion⟩
  · exact OMA.P_mo_153204.deloopZ2_noncontractible
  · exact OMA.P_mo_153204.trunc2Z2_pentagon_fails
  · refine ⟨OMA.P_mo_153204.tinyWeakOmega, .obj0, .obj0, .obj0, .obj0, .obj0,
      ⟨.cell1, trivial, rfl, rfl⟩, ⟨.cell1, trivial, rfl, rfl⟩,
      ⟨.cell1, trivial, rfl, rfl⟩, ⟨.cell1, trivial, rfl, rfl⟩, ?_, ?_⟩
    · exact OMA.P_mo_153204.tiny_pentagon_ne
    · decide

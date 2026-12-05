import OMAStatements.S_mo_206926
import Mathlib

/-!
R is symmetric and transitive by induction on R, so WR is an equivalence. The constructor s is
T.sup on the underlying trees. For the universal property, define by recursion on trees a graph
relation G t x (x is an h-value of a family of values of the branches), show by induction on R that
related trees have values and that all their values are r-related, choose fold from it, and prove
uniqueness by induction on the tree.
-/

open OMA.S_mo_206926 in
theorem OMA.solution : type_of% @OMA.S_mo_206926.main := by
  intro A B _ _ f _
  have mkPR : ∀ {X : Type} {r : X → X → Prop} (u v : P f X r), u.1 ≈ v.1 →
      (∀ (i : Pos f u.1) (j : Pos f v.1), i.val ≈ j.val → r (u.2.val i) (v.2.val j)) → PR u v :=
    fun _ _ h1 h2 => And.intro h1 h2
  have Rsymm : ∀ t t' : T f, R t t' → R t' t := by
    intro t t' hR
    induction hR with
    | @node a a' k k' haa _ ih =>
      exact R.node (Setoid.symm haa) (fun j i hji => ih i j (Setoid.symm hji))
  have Rtrans : ∀ t t' t'' : T f, R t t' → R t' t'' → R t t'' := by
    intro t t' t'' hR
    induction hR generalizing t'' with
    | @node a a' k k' haa _ ih =>
      intro h2
      cases h2 with
      | node haa2 hk2 =>
        exact R.node (Setoid.trans haa haa2) (fun i j hij =>
          ih i ⟨i.val, Setoid.trans i.property haa⟩ (Setoid.refl _) _
            (hk2 ⟨i.val, Setoid.trans i.property haa⟩ j hij))
  refine ⟨⟨fun x => x.property, fun hxy => Rsymm _ _ hxy, fun h1 h2 => Rtrans _ _ _ h1 h2⟩, ?_⟩
  let s : P f (W f) WR → W f := fun u =>
    ⟨T.sup u.1 (fun i => (u.2.val i).val), R.node (Setoid.refl _) (fun i j hij => u.2.property i j hij)⟩
  refine ⟨s, fun _ => rfl, ?_, ?_⟩
  · intro u v huv
    obtain ⟨h1, h2⟩ := huv
    exact R.node h1 (fun i j hij => h2 i j hij)
  · intro X r hr h hh
    obtain ⟨G, hG⟩ : ∃ G : T f → X → Prop, ∀ (a : A) (k : Pos f a → T f) (x : X),
        G (T.sup a k) x ↔ ∃ F : Pos f a → X, ∃ hF : ∀ i j : Pos f a, i.val ≈ j.val → r (F i) (F j),
          (∀ i, G (k i) (F i)) ∧ r x (h ⟨a, ⟨F, hF⟩⟩) :=
      ⟨fun t => T.rec (motive := fun _ => X → Prop) (fun a k ih x => ∃ F : Pos f a → X,
        ∃ hF : ∀ i j : Pos f a, i.val ≈ j.val → r (F i) (F j),
          (∀ i, ih i (F i)) ∧ r x (h ⟨a, ⟨F, hF⟩⟩)) t, fun _ _ _ => Iff.rfl⟩
    have K : ∀ t t' : T f, R t t' →
        (∃ x, G t x) ∧ (∃ x', G t' x') ∧ ∀ x x', G t x → G t' x' → r x x' := by
      intro t t' hR
      induction hR with
      | @node a a' k k' haa _ ih =>
        refine ⟨?_, ?_, ?_⟩
        · choose F hF using fun i : Pos f a =>
            (ih i ⟨i.val, Setoid.trans i.property haa⟩ (Setoid.refl _)).1
          have hresp : ∀ i i' : Pos f a, i.val ≈ i'.val → r (F i) (F i') := by
            intro i i' hii'
            obtain ⟨x', hx'⟩ := (ih i ⟨i.val, Setoid.trans i.property haa⟩ (Setoid.refl _)).2.1
            have h1 := (ih i ⟨i.val, Setoid.trans i.property haa⟩ (Setoid.refl _)).2.2 _ _ (hF i) hx'
            have h2 := (ih i' ⟨i.val, Setoid.trans i.property haa⟩ (Setoid.symm hii')).2.2 _ _
              (hF i') hx'
            exact hr.trans h1 (hr.symm h2)
          exact ⟨_, (hG a k _).mpr ⟨F, hresp, hF, hr.refl _⟩⟩
        · choose F hF using fun j : Pos f a' =>
            (ih ⟨j.val, Setoid.trans j.property (Setoid.symm haa)⟩ j (Setoid.refl _)).2.1
          have hresp : ∀ j j' : Pos f a', j.val ≈ j'.val → r (F j) (F j') := by
            intro j j' hjj'
            obtain ⟨x, hx⟩ := (ih ⟨j.val, Setoid.trans j.property (Setoid.symm haa)⟩ j
              (Setoid.refl _)).1
            have h1 := (ih ⟨j.val, Setoid.trans j.property (Setoid.symm haa)⟩ j
              (Setoid.refl _)).2.2 _ _ hx (hF j)
            have h2 := (ih ⟨j.val, Setoid.trans j.property (Setoid.symm haa)⟩ j' hjj').2.2 _ _
              hx (hF j')
            exact hr.trans (hr.symm h1) h2
          exact ⟨_, (hG a' k' _).mpr ⟨F, hresp, hF, hr.refl _⟩⟩
        · intro x x' hx hx'
          obtain ⟨F, hF, hGF, hxF⟩ := (hG a k x).mp hx
          obtain ⟨F', hF', hGF', hxF'⟩ := (hG a' k' x').mp hx'
          exact hr.trans hxF (hr.trans (hh ⟨a, ⟨F, hF⟩⟩ ⟨a', ⟨F', hF'⟩⟩ (mkPR _ _ haa
            (fun i j hij => (ih i j hij).2.2 _ _ (hGF i) (hGF' j)))) (hr.symm hxF'))
    choose fold hfold using fun w : W f => (K w.val w.val w.property).1
    have e : ∀ x y : W f, WR x y → r (fold x) (fold y) := fun x y hxy =>
      (K x.val y.val hxy).2.2 _ _ (hfold x) (hfold y)
    have hprop : ∀ u : P f (W f) WR, r (fold (s u))
        (h ⟨u.1, ⟨fun i => fold (u.2.val i), fun i j q => e _ _ (u.2.property i j q)⟩⟩) := by
      intro u
      obtain ⟨F, hF, hGF, hx⟩ := (hG u.1 (fun i => (u.2.val i).val) (fold (s u))).mp (hfold (s u))
      exact hr.trans hx (hh _ _ (mkPR _ _ (Setoid.refl _) (fun i j hij =>
        (K _ _ (u.2.property i j hij)).2.2 _ _ (hGF i) (hfold (u.2.val j)))))
    refine ⟨fold, e, hprop, ?_⟩
    intro g eg hg
    have Rinv : ∀ (a a' : A) (k : Pos f a → T f) (k' : Pos f a' → T f),
        R (T.sup a k) (T.sup a' k') → ∀ i j, i.val ≈ j.val → R (k i) (k' j) := by
      intro a a' k k' hR
      cases hR with
      | node _ hk => exact hk
    have claim : ∀ t (ht : R t t), r (g ⟨t, ht⟩) (fold ⟨t, ht⟩) := by
      intro t
      induction t with
      | sup a k ih =>
        intro ht
        have hk := Rinv a a k k ht
        let ki : Pos f a → W f := fun i => ⟨k i, hk i i (Setoid.refl _)⟩
        let u : P f (W f) WR := ⟨a, ⟨ki, fun i j q => hk i j q⟩⟩
        have h1 : r (g ⟨T.sup a k, ht⟩)
            (h ⟨a, ⟨fun i => g (ki i), fun i j q => eg (ki i) (ki j) (hk i j q)⟩⟩) := hg u
        have h2 : r (fold ⟨T.sup a k, ht⟩)
            (h ⟨a, ⟨fun i => fold (ki i), fun i j q => e (ki i) (ki j) (hk i j q)⟩⟩) := hprop u
        have hmid := hh ⟨a, ⟨fun i => g (ki i), fun i j q => eg (ki i) (ki j) (hk i j q)⟩⟩
          ⟨a, ⟨fun i => fold (ki i), fun i j q => e (ki i) (ki j) (hk i j q)⟩⟩
          (mkPR _ _ (Setoid.refl a) (fun i j q =>
            hr.trans (eg (ki i) (ki j) (hk i j q)) (ih j (hk j j (Setoid.refl _)))))
        exact hr.trans h1 (hr.trans hmid (hr.symm h2))
    intro w
    exact claim w.val w.property

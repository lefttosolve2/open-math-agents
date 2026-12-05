import OMAStatements.S_mo_206926
import Mathlib

namespace OMA.S_mo_206926

private lemma R_symm {A B : Type} [Setoid A] [Setoid B] {f : B → A}
    {t1 t2 : T f} (h : R t1 t2) : R t2 t1 := by
  induction h with
  | node ha _ ih =>
    exact R.node (Setoid.symm ha) fun i j hij => ih j i (Setoid.symm hij)

private lemma R_trans {A B : Type} [Setoid A] [Setoid B] {f : B → A}
    {t1 t2 t3 : T f} (h12 : R t1 t2) (h23 : R t2 t3) : R t1 t3 := by
  induction h12 generalizing t3 with
  | node ha12 hk12 ih =>
    cases h23 with
    | node ha23 hk23 =>
      refine R.node (Setoid.trans ha12 ha23) fun i j hij => ?_
      let m : Pos f _ := ⟨i.val, Setoid.trans i.property ha12⟩
      exact ih i m (Setoid.refl i.val) (hk23 m j hij)

private inductive Eval {A B : Type} [Setoid A] [Setoid B] {f : B → A}
    {X : Type} {r : X → X → Prop} (h : P f X r → X) : T f → X → Prop where
  | sup {a : A} {k : Pos f a → T f} {g : Pos f a → X}
      (hg : ∀ i, Eval h (k i) (g i))
      (hext : ∀ i j, i.val ≈ j.val → r (g i) (g j))
      {x : X} (hx : r x (h ⟨a, ⟨g, hext⟩⟩)) :
      Eval h (.sup a k) x

private lemma eval_ext {A B : Type} [Setoid A] [Setoid B] {f : B → A}
    {X : Type} {r : X → X → Prop} (hr : Equivalence r)
    (h : P f X r → X) (hh : ∀ u v, PR u v → r (h u) (h v)) :
    ∀ {t1 t2 : T f} {x1 x2 : X}, R t1 t2 → Eval h t1 x1 → Eval h t2 x2 → r x1 x2 := by
  intro t1
  induction t1 with
  | sup a1 k1 ih =>
    intro t2 x1 x2 hR he1 he2
    cases hR with
    | node ha hk =>
      cases he1 with
      | sup hg1 hext1 hx1 =>
        cases he2 with
        | sup hg2 hext2 hx2 =>
          have hpr : PR ⟨a1, ⟨_, hext1⟩⟩ ⟨_, ⟨_, hext2⟩⟩ :=
            ⟨ha, fun i j hij => ih i (hk i j hij) (hg1 i) (hg2 j)⟩
          exact hr.trans hx1 (hr.trans (hh _ _ hpr) (hr.symm hx2))

private lemma eval_exists {A B : Type} [Setoid A] [Setoid B] {f : B → A}
    {X : Type} {r : X → X → Prop} (hr : Equivalence r)
    (h : P f X r → X) (hh : ∀ u v, PR u v → r (h u) (h v)) :
    ∀ t : T f, R t t → ∃ x : X, Eval h t x := by
  intro t
  induction t with
  | sup a k ih =>
    intro ht
    cases ht with
    | node _ hk =>
      have hex : ∀ i : Pos f a, ∃ x : X, Eval h (k i) x :=
        fun i => ih i (hk i i (Setoid.refl i.val))
      let g : Pos f a → X := fun i => Classical.choose (hex i)
      have hg : ∀ i, Eval h (k i) (g i) := fun i => Classical.choose_spec (hex i)
      have hext : ∀ i j, i.val ≈ j.val → r (g i) (g j) :=
        fun i j hij => eval_ext hr h hh (hk i j hij) (hg i) (hg j)
      exact ⟨h ⟨a, ⟨g, hext⟩⟩, Eval.sup hg hext (hr.refl _)⟩

end OMA.S_mo_206926

theorem OMA.solution : type_of% @OMA.S_mo_206926.main := by
  intro A B _ _ f _
  refine ⟨⟨fun x => x.property, fun h => OMA.S_mo_206926.R_symm h,
    fun h1 h2 => OMA.S_mo_206926.R_trans h1 h2⟩, ?_⟩
  let s : OMA.S_mo_206926.P f (OMA.S_mo_206926.W f) OMA.S_mo_206926.WR → OMA.S_mo_206926.W f :=
    fun u => ⟨OMA.S_mo_206926.T.sup u.1 (fun i => (u.2.val i).val),
      OMA.S_mo_206926.R.node (Setoid.refl u.1) (fun i j hij => u.2.property i j hij)⟩
  refine ⟨s, fun _ => rfl, fun _ _ ⟨ha, hk⟩ => OMA.S_mo_206926.R.node ha hk, ?_⟩
  intro X r hr h hh
  let fold : OMA.S_mo_206926.W f → X :=
    fun w => Classical.choose (OMA.S_mo_206926.eval_exists hr h hh w.val w.property)
  have hfold_eval : ∀ w : OMA.S_mo_206926.W f, OMA.S_mo_206926.Eval h w.val (fold w) :=
    fun w => Classical.choose_spec (OMA.S_mo_206926.eval_exists hr h hh w.val w.property)
  have e : ∀ x y, OMA.S_mo_206926.WR x y → r (fold x) (fold y) :=
    fun x y hxy => OMA.S_mo_206926.eval_ext hr h hh hxy (hfold_eval x) (hfold_eval y)
  have hfold_comp : ∀ u : OMA.S_mo_206926.P f (OMA.S_mo_206926.W f) OMA.S_mo_206926.WR,
      r (fold (s u))
        (h ⟨u.1, ⟨fun i => fold (u.2.val i), fun i j q => e _ _ (u.2.property i j q)⟩⟩) := by
    intro u
    have hev : OMA.S_mo_206926.Eval h (s u).val
        (h ⟨u.1, ⟨fun i => fold (u.2.val i), fun i j q => e _ _ (u.2.property i j q)⟩⟩) :=
      OMA.S_mo_206926.Eval.sup (fun i => hfold_eval (u.2.val i))
        (fun i j q => e _ _ (u.2.property i j q)) (hr.refl _)
    exact OMA.S_mo_206926.eval_ext hr h hh (s u).property (hfold_eval (s u)) hev
  refine ⟨fold, e, hfold_comp, ?_⟩
  intro g eg hg_comp w
  rcases w with ⟨t, ht⟩
  induction t with
  | sup a k ih =>
    cases ht with
    | node _ hk =>
      let u : OMA.S_mo_206926.P f (OMA.S_mo_206926.W f) OMA.S_mo_206926.WR :=
        ⟨a, ⟨fun i => ⟨k i, hk i i (Setoid.refl i.val)⟩, hk⟩⟩
      have hsu : s u = ⟨OMA.S_mo_206926.T.sup a k, OMA.S_mo_206926.R.node (Setoid.refl a) hk⟩ := rfl
      have hpr : OMA.S_mo_206926.PR
          ⟨u.1, ⟨fun i => g (u.2.val i), fun i j q => eg _ _ (u.2.property i j q)⟩⟩
          ⟨u.1, ⟨fun i => fold (u.2.val i), fun i j q => e _ _ (u.2.property i j q)⟩⟩ := by
        refine ⟨Setoid.refl a, fun i j hij => ?_⟩
        exact hr.trans (ih i (hk i i (Setoid.refl i.val))) (e _ _ (hk i j hij))
      have hstep : r (g (s u)) (fold (s u)) :=
        hr.trans (hg_comp u) (hr.trans (hh _ _ hpr) (hr.symm (hfold_comp u)))
      exact hstep

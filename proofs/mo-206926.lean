import OMAStatements.S_mo_206926
import Mathlib

namespace Aux206926
open OMA.S_mo_206926

variable {A B : Type} [Setoid A] [Setoid B]

theorem R_symm {f : B → A} {t t' : T f} (h : R t t') : R t' t := by
  induction h with
  | node h hk ih => exact R.node (Setoid.symm h) (fun i j hij => ih j i (Setoid.symm hij))

theorem R_trans {f : B → A} {t t' t'' : T f} (h : R t t') : R t' t'' → R t t'' := by
  induction h generalizing t'' with
  | node h hk ih =>
    intro h2
    cases h2 with
    | node h' hk' =>
      exact R.node (Setoid.trans h h') (fun i j hij =>
        ih i ⟨i.val, Setoid.trans i.property h⟩ (Setoid.refl _)
          (hk' ⟨i.val, Setoid.trans i.property h⟩ j hij))

theorem R_inv {f : B → A} {a a' : A} {k : Pos f a → T f} {k' : Pos f a' → T f}
    (h : R (T.sup a k) (T.sup a' k')) :
    a ≈ a' ∧ ∀ i j, i.val ≈ j.val → R (k i) (k' j) := by
  cases h with
  | node h1 h2 => exact ⟨h1, h2⟩

noncomputable def foldT (f : B → A) {X : Type} (r : X → X → Prop) (h : P f X r → X) (x0 : X) :
    T f → X := fun t =>
  T.rec (motive := fun _ => X)
    (fun a _ ih =>
      @dite X (∀ i j : Pos f a, i.val ≈ j.val → r (ih i) (ih j)) (Classical.propDecidable _)
        (fun hk => h ⟨a, ⟨ih, hk⟩⟩) (fun _ => x0)) t

theorem foldT_sup (f : B → A) {X : Type} (r : X → X → Prop) (h : P f X r → X) (x0 : X)
    (a : A) (k : Pos f a → T f)
    (hk : ∀ i j : Pos f a, i.val ≈ j.val → r (foldT f r h x0 (k i)) (foldT f r h x0 (k j))) :
    foldT f r h x0 (T.sup a k) = h ⟨a, ⟨fun i => foldT f r h x0 (k i), hk⟩⟩ := by
  show @dite X (∀ i j : Pos f a, i.val ≈ j.val →
      r (foldT f r h x0 (k i)) (foldT f r h x0 (k j))) (Classical.propDecidable _)
      (fun hk => h ⟨a, ⟨fun i => foldT f r h x0 (k i), hk⟩⟩) (fun _ => x0) = _
  exact dif_pos hk

theorem foldT_resp (f : B → A) {X : Type} (r : X → X → Prop) (hr : Equivalence r)
    (h : P f X r → X) (hh : ∀ u v, PR u v → r (h u) (h v)) (x0 : X)
    {t t' : T f} (ht : R t t') : r (foldT f r h x0 t) (foldT f r h x0 t') := by
  induction ht with
  | @node a a' k k' hA hk ih =>
    have hk1 : ∀ i j : Pos f a, i.val ≈ j.val →
        r (foldT f r h x0 (k i)) (foldT f r h x0 (k j)) := by
      intro i j hij
      exact hr.trans (ih i ⟨i.val, Setoid.trans i.property hA⟩ (Setoid.refl _))
        (hr.symm (ih j ⟨i.val, Setoid.trans i.property hA⟩ (Setoid.symm hij)))
    have hk2 : ∀ i j : Pos f a', i.val ≈ j.val →
        r (foldT f r h x0 (k' i)) (foldT f r h x0 (k' j)) := by
      intro i j hij
      exact hr.trans
        (hr.symm (ih ⟨i.val, Setoid.trans i.property (Setoid.symm hA)⟩ i (Setoid.refl _)))
        (ih ⟨i.val, Setoid.trans i.property (Setoid.symm hA)⟩ j hij)
    rw [foldT_sup f r h x0 a k hk1, foldT_sup f r h x0 a' k' hk2]
    exact hh _ _ ⟨hA, ih⟩

end Aux206926

theorem OMA.solution : type_of% @OMA.S_mo_206926.main := by
  intro A B _ _ f hf
  refine ⟨⟨fun x => x.property, fun h => Aux206926.R_symm h,
    fun h1 h2 => Aux206926.R_trans h1 h2⟩, ?_⟩
  refine ⟨fun u => ⟨OMA.S_mo_206926.T.sup u.1 (fun i => (u.2.val i).val),
    OMA.S_mo_206926.R.node (Setoid.refl _) (fun i j hij => u.2.property i j hij)⟩,
    fun u => rfl, fun u v huv => OMA.S_mo_206926.R.node huv.1 huv.2, ?_⟩
  intro X r hr h hh
  by_cases hX : Nonempty X
  · obtain ⟨x0⟩ := hX
    refine ⟨fun w => Aux206926.foldT f r h x0 w.val,
      fun x y hxy => Aux206926.foldT_resp f r hr h hh x0 hxy, ?_, ?_⟩
    · intro u
      have hk : ∀ i j : OMA.S_mo_206926.Pos f u.1, i.val ≈ j.val →
          r (Aux206926.foldT f r h x0 (u.2.val i).val)
            (Aux206926.foldT f r h x0 (u.2.val j).val) :=
        fun i j hij => Aux206926.foldT_resp f r hr h hh x0 (u.2.property i j hij)
      have e1 := Aux206926.foldT_sup f r h x0 u.1 (fun i => (u.2.val i).val) hk
      show r (Aux206926.foldT f r h x0
        (OMA.S_mo_206926.T.sup u.1 (fun i => (u.2.val i).val))) _
      rw [e1]
      exact hr.refl _
    · intro g eg hg w
      obtain ⟨t, ht⟩ := w
      show r (g ⟨t, ht⟩) (Aux206926.foldT f r h x0 t)
      induction t with
      | sup a k ih =>
        have hk := (Aux206926.R_inv ht).2
        have hk' : ∀ i j : OMA.S_mo_206926.Pos f a, i.val ≈ j.val →
            r (Aux206926.foldT f r h x0 (k i)) (Aux206926.foldT f r h x0 (k j)) :=
          fun i j hij => Aux206926.foldT_resp f r hr h hh x0 (hk i j hij)
        rw [Aux206926.foldT_sup f r h x0 a k hk']
        have h1 := hg ⟨a, ⟨fun i => ⟨k i, hk i i (Setoid.refl _)⟩, fun i j hij => hk i j hij⟩⟩
        exact hr.trans h1 (hh _ _ ⟨Setoid.refl _, fun i j hij =>
          hr.trans (eg ⟨k i, hk i i (Setoid.refl _)⟩ ⟨k j, hk j j (Setoid.refl _)⟩ (hk i j hij))
            (ih j (hk j j (Setoid.refl _)))⟩)
  · have hW : ∀ t : OMA.S_mo_206926.T f, OMA.S_mo_206926.R t t → False := by
      intro t
      induction t with
      | sup a k ih =>
        intro ht
        have hk := (Aux206926.R_inv ht).2
        have hpos : ∀ i : OMA.S_mo_206926.Pos f a, False :=
          fun i => ih i (hk i i (Setoid.refl _))
        exact hX ⟨h ⟨a, ⟨fun i => (hpos i).elim, fun i => (hpos i).elim⟩⟩⟩
    refine ⟨fun w => (hW w.val w.property).elim, fun x => (hW x.val x.property).elim,
      fun u => ?_, fun g eg hg w => (hW w.val w.property).elim⟩
    exact (hW (OMA.S_mo_206926.T.sup u.1 (fun i => (u.2.val i).val))
      (OMA.S_mo_206926.R.node (Setoid.refl _) (fun i j hij => u.2.property i j hij))).elim

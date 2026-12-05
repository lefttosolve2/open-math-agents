import OMAStatements.S_mo_206926
import Mathlib
namespace OMA.S_mo_206926
variable {A B : Type} [Setoid A] [Setoid B] {f : B → A}
private theorem rs {x y : T f} (h : R x y) : R y x := by
  induction h with
  | node ha hk ih => exact .node (Setoid.symm ha) fun i j q => ih j i (Setoid.symm q)
private theorem rt {x y : T f} (h : R x y) : ∀ {z}, R y z → R x z := by
  induction h with
  | @node a b k l ha hk ih =>
    intro z hz
    cases hz with
    | node hb hl =>
      apply R.node (Setoid.trans ha hb)
      intro i j q
      let m : Pos f b := ⟨i.val, Setoid.trans i.property ha⟩
      exact ih i m (Setoid.refl _) (hl m j q)
private def supW (u : P f (W f) WR) : W f :=
  ⟨.sup u.1 (fun i => (u.2.val i).val), .node (Setoid.refl _) u.2.property⟩
private theorem branches {a b : A} {k : Pos f a → T f} {l : Pos f b → T f} (h : R (.sup a k) (.sup b l)) : ∀ i j, i.val ≈ j.val → R (k i) (l j) := by cases h; assumption
private inductive Ev {X : Type} {r : X → X → Prop} (h : P f X r → X) : T f → X → Prop where
 | node {a : A} {k : Pos f a → T f} (v : {v : Pos f a → X // ∀ i j, i.val ≈ j.val → r (v i) (v j)}) : (∀ i, Ev h (k i) (v.val i)) → Ev h (.sup a k) (h ⟨a,v⟩)
variable {X : Type} {r : X → X → Prop} {h : P f X r → X}
private theorem respect (eh : ∀ u v, PR u v → r (h u) (h v)) {t x} (d : Ev h t x) : ∀ {t' y}, Ev h t' y → R t t' → r x y := by
 induction d with
 | node v hv ih =>
   intro t' y dy ht
   cases dy with
   | node v' hv' =>
     cases ht with
     | node ha hk => exact eh _ _ ⟨ha,fun i j q => ih i (hv' j) (hk i j q)⟩
private theorem total (eh : ∀ u v, PR u v → r (h u) (h v)) (t : T f) : R t t → ∃ x, Ev h t x := by
 induction t with
 | sup a k ih =>
   intro ht
   have hk := branches ht
   choose v hv using fun i => ih i (hk i i (Setoid.refl _))
   let V : {v : Pos f a → X // ∀ i j, i.val ≈ j.val → r (v i) (v j)} := ⟨v, fun i j q => respect eh (hv i) (hv j) (hk i j q)⟩
   exact ⟨_, Ev.node V hv⟩
end OMA.S_mo_206926
open OMA.S_mo_206926

theorem OMA.solution : type_of% @OMA.S_mo_206926.main := by
 intro A B sa sb f hf
 refine ⟨⟨fun w => w.property, fun q => rs q, fun q p => rt q p⟩, supW, fun _ => rfl, fun u v q => R.node q.1 q.2, ?_⟩
 intro X r er h eh
 let fold (w : W f) := (total eh w.val w.property).choose
 have d (w : W f) : Ev h w.val (fold w) := (total eh w.val w.property).choose_spec
 have e (x y : W f) (q : WR x y) := respect eh (d x) (d y) q
 have law (u : P f (W f) WR) : r (fold (supW u)) (h ⟨u.1, ⟨fun i => fold (u.2.val i), fun i j q => e _ _ (u.2.property i j q)⟩⟩) := by
   apply respect eh (d (supW u)) _ (supW u).property
   exact Ev.node _ (fun i => d (u.2.val i))
 refine ⟨fold, e, law, ?_⟩
 intro g eg eqn w
 obtain ⟨t, ht⟩ := w
 induction t with
 | sup a k ih =>
   let ch (i : Pos f a) : W f := ⟨k i, branches ht i i (Setoid.refl _)⟩
   let u : P f (W f) WR := ⟨a, ⟨ch, branches ht⟩⟩
   apply er.trans (eqn u)
   apply er.trans _ (er.symm (law u))
   apply eh
   refine ⟨Setoid.refl _, ?_⟩
   intro i j q
   exact er.trans (ih i (ch i).property) (e _ _ (branches ht i j q))

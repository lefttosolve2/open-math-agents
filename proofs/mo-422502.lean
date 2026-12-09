import OMAStatements.S_mo_422502
import Mathlib

open OMA.S_mo_422502

namespace OMA.P_mo_422502

variable {D : PseudoDoubleCat}

lemma c {A B C E : D.Obj} {f f' : D.HMor A B} {g g' : D.HMor C E}
    {u : D.VMor A C} {v : D.VMor B E} (hf : f = f') (hg : g = g')
    (a : D.Square f g u v) : castSq hf hg a ≍ a := by
  cases hf; cases hg; rfl

lemma hc {A B C A' B' C' : D.Obj}
    {f F : D.HMor A B} {g G : D.HMor A' B'} {p P : D.HMor B C} {q Q : D.HMor B' C'}
    {u : D.VMor A A'} {v : D.VMor B B'} {w : D.VMor C C'}
    {a : D.Square f g u v} {b : D.Square F G u v}
    {x : D.Square p q v w} {y : D.Square P Q v w}
    (hf : f = F) (hg : g = G) (hp : p = P) (hq : q = Q)
    (ha : a ≍ b) (hx : x ≍ y) : D.hcompSq a x ≍ D.hcompSq b y := by
  cases hf; cases hg; cases hp; cases hq
  cases eq_of_heq ha; cases eq_of_heq hx; rfl

lemma vc {A B C E F G : D.Obj}
    {f f' : D.HMor A B} {g g' : D.HMor C E} {h h' : D.HMor F G}
    {u : D.VMor A C} {v : D.VMor B E} {w : D.VMor C F} {x : D.VMor E G}
    {a : D.Square f g u v} {a' : D.Square f' g' u v}
    {b : D.Square g h w x} {b' : D.Square g' h' w x}
    (hf : f = f') (hg : g = g') (hh : h = h')
    (ha : a ≍ a') (hb : b ≍ b') : D.vcompSq a b ≍ D.vcompSq a' b' := by
  cases hf; cases hg; cases hh
  cases eq_of_heq ha; cases eq_of_heq hb; rfl

lemma assoc {A B C E A' B' C' E' : D.Obj}
    {f : D.HMor A B} {g : D.HMor B C} {h : D.HMor C E}
    {f' : D.HMor A' B'} {g' : D.HMor B' C'} {h' : D.HMor C' E'}
    {u : D.VMor A A'} {v : D.VMor B B'} {w : D.VMor C C'} {x : D.VMor E E'}
    (a : D.Square f f' u v) (b : D.Square g g' v w) (d : D.Square h h' w x) :
    D.hcompSq a (D.hcompSq b d) ≍ D.hcompSq (D.hcompSq a b) d := by
  have hh := D.hcompSq_assoc a b d
  exact (c (D.hassoc h g f) (D.hassoc h' g' f') (D.hcompSq a (D.hcompSq b d))).symm.trans (heq_of_eq hh)

lemma leftId {A B C E : D.Obj} {f : D.HMor A B} {g : D.HMor C E}
    {u : D.VMor A C} {v : D.VMor B E} (a : D.Square f g u v) :
    D.hcompSq (D.hidSq u) a ≍ a :=
  (c (D.hcomp_id f) (D.hcomp_id g) _).symm.trans (heq_of_eq (D.hcompSq_hid_left a))

lemma rightId {A B C E : D.Obj} {f : D.HMor A B} {g : D.HMor C E}
    {u : D.VMor A C} {v : D.VMor B E} (a : D.Square f g u v) :
    D.hcompSq a (D.hidSq v) ≍ a :=
  (c (D.hid_comp f) (D.hid_comp g) _).symm.trans (heq_of_eq (D.hcompSq_hid_right a))

lemma unitNat {A B : D.Obj} (f : D.HMor A B) :
    D.hcompSq (D.vidSq f) (D.vunitInv B) ≍
      D.hcompSq (D.vunitInv A) (D.vcompSq (D.vidSq f) (D.vidSq f)) :=
  (c ((D.hid_comp f).trans (D.hcomp_id f).symm) _ _).symm.trans (heq_of_eq (D.vunitInv_nat f))

lemma relNNO : Nonempty (DoubleNNO relDoubleCat Unit Nat (fun _ => 0) Nat.succ) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩⟩
  · intro P b s
    refine ⟨fun a b' h => ?_⟩
    change a = b' at h
    subst b'
    induction a with
    | zero => exact b.down () () rfl
    | succ a ih => exact s.down a a ih
  all_goals intros; change @Eq (PLift _) _ _; apply Subsingleton.elim

lemma sqExt {A B C E : Type} {f : A → B} {g : C → E} {u : Span A C} {v : Span B E}
    {a b : SpanSquare f g u v} (h : a.map = b.map) : a = b := by
  cases a; cases b; cases h; rfl

def spanNNO : DoubleNNO spanDoubleCat Unit Nat (fun _ => 0) Nat.succ where
  indSq := fun {P} b s =>
    have left : ∀ n, P.left (Nat.rec (b.map ()) (fun _ x => s.map x) n) = n := by
      intro n; induction n with
      | zero => exact b.comm_left ()
      | succ n ih => exact (s.comm_left _).trans (congrArg Nat.succ ih)
    have right : ∀ n, P.right (Nat.rec (b.map ()) (fun _ x => s.map x) n) = n := by
      intro n; induction n with
      | zero => exact b.comm_right ()
      | succ n ih => exact (s.comm_right _).trans (congrArg Nat.succ ih)
    ⟨_, left, right⟩
  beta_zero := by
    intros; congr
  beta_succ := by
    intros; rfl
  eta := by
    intro P b s t hz hs
    have h0 := congrArg (fun (a : SpanSquare _ _ _ _) => a.map ()) hz
    have hS (n : Nat) := congrArg (fun (a : SpanSquare _ _ _ _) => a.map n) hs
    apply sqExt
    funext n
    induction n with
    | zero => exact h0
    | succ n ih => exact (hS n).trans (congrArg s.map ih)

end OMA.P_mo_422502

open OMA.P_mo_422502

theorem OMA.solution : type_of% @OMA.S_mo_422502.main := by
  refine ⟨?_, ?_, ?_, relNNO, ?_⟩
  · intro D one N z s n
    symm
    apply n.eta
    · apply eq_of_heq
      exact (c _ _ _).trans (by rw [D.vidSq_hid]; exact rightId _)
    · apply eq_of_heq
      rw [D.vidSq_hid]
      exact (c _ _ _).trans ((rightId _).trans ((leftId _).symm.trans (c _ _ _).symm))
  · intro D one N z s n P Q b d t u
    let x := n.indSq b t
    let y := n.indSq d u
    let k := D.vunitInv N
    let l := D.vcompSq x y
    let v := D.hcompSq k l
    let v' := castSq (D.hid_comp (D.hid N)) (D.hid_comp (D.hid N)) v
    have z1 : D.hcompSq (D.vidSq z) x ≍ b := (c _ _ _).symm.trans (heq_of_eq (n.beta_zero b t))
    have z2 : D.hcompSq (D.vidSq z) y ≍ d := (c _ _ _).symm.trans (heq_of_eq (n.beta_zero d u))
    have s1 : D.hcompSq (D.vidSq s) x ≍ D.hcompSq x t :=
      (c _ _ _).symm.trans ((heq_of_eq (n.beta_succ b t)).trans (c _ _ _))
    have s2 : D.hcompSq (D.vidSq s) y ≍ D.hcompSq y u :=
      (c _ _ _).symm.trans ((heq_of_eq (n.beta_succ d u)).trans (c _ _ _))
    symm
    apply n.eta
    · apply eq_of_heq
      have e1 : castSq (D.hid_comp z) (D.hid_comp z) (D.hcompSq (D.vidSq z) v') ≍ D.hcompSq (D.vidSq z) v := by
        refine (c _ _ _).trans ?_
        exact hc rfl rfl (D.hid_comp (D.hid N)).symm (D.hid_comp (D.hid N)).symm
          (HEq.refl _) (c _ _ _)
      have e2 : D.hcompSq (D.vidSq z) v ≍ D.hcompSq (D.hcompSq (D.vidSq z) k) l := assoc _ _ _
      have e3 : D.hcompSq (D.hcompSq (D.vidSq z) k) l ≍ D.hcompSq (D.hcompSq (D.vunitInv one) (D.vcompSq (D.vidSq z) (D.vidSq z))) l := by
        apply hc <;> try simp only [D.hid_comp, D.hcomp_id]
        all_goals try exact HEq.rfl
        exact unitNat z
      have e4 : D.hcompSq (D.hcompSq (D.vunitInv one) (D.vcompSq (D.vidSq z) (D.vidSq z))) l ≍ D.hcompSq (D.vunitInv one) (D.hcompSq (D.vcompSq (D.vidSq z) (D.vidSq z)) l) := (assoc _ _ _).symm
      have e5 : D.hcompSq (D.vunitInv one) (D.hcompSq (D.vcompSq (D.vidSq z) (D.vidSq z)) l) ≍ D.hcompSq (D.vunitInv one) (D.vcompSq (D.hcompSq (D.vidSq z) x) (D.hcompSq (D.vidSq z) y)) := by rw [← D.interchange]
      have e6 : D.hcompSq (D.vunitInv one) (D.vcompSq (D.hcompSq (D.vidSq z) x) (D.hcompSq (D.vidSq z) y)) ≍ D.hcompSq (D.vunitInv one) (D.vcompSq b d) := by
        apply hc <;> try simp only [D.hid_comp, D.hcomp_id]
        all_goals try exact HEq.rfl
        apply vc <;> try simp only [D.hid_comp, D.hcomp_id]
        all_goals try exact HEq.rfl
        · exact z1
        · exact z2
      have e7 : D.hcompSq (D.vunitInv one) (D.vcompSq b d) ≍ castSq (D.hcomp_id z) (D.hcomp_id z) (D.hcompSq (D.vunitInv one) (D.vcompSq b d)) := (c _ _ _).symm
      exact e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7))))))
    · apply eq_of_heq
      have e1 : castSq (D.hid_comp s) (D.hid_comp s) (D.hcompSq (D.vidSq s) v') ≍ D.hcompSq (D.vidSq s) v := by
        refine (c _ _ _).trans ?_
        exact hc rfl rfl (D.hid_comp (D.hid N)).symm (D.hid_comp (D.hid N)).symm
          (HEq.refl _) (c _ _ _)
      have e2 : D.hcompSq (D.vidSq s) v ≍ D.hcompSq (D.hcompSq (D.vidSq s) k) l := assoc _ _ _
      have e3 : D.hcompSq (D.hcompSq (D.vidSq s) k) l ≍ D.hcompSq (D.hcompSq k (D.vcompSq (D.vidSq s) (D.vidSq s))) l := by
        apply hc <;> try simp only [D.hid_comp, D.hcomp_id]
        all_goals try exact HEq.rfl
        exact unitNat s
      have e4 : D.hcompSq (D.hcompSq k (D.vcompSq (D.vidSq s) (D.vidSq s))) l ≍ D.hcompSq k (D.hcompSq (D.vcompSq (D.vidSq s) (D.vidSq s)) l) := (assoc _ _ _).symm
      have e5 : D.hcompSq k (D.hcompSq (D.vcompSq (D.vidSq s) (D.vidSq s)) l) ≍ D.hcompSq k (D.vcompSq (D.hcompSq (D.vidSq s) x) (D.hcompSq (D.vidSq s) y)) := by rw [← D.interchange]
      have e6 : D.hcompSq k (D.vcompSq (D.hcompSq (D.vidSq s) x) (D.hcompSq (D.vidSq s) y)) ≍ D.hcompSq k (D.vcompSq (D.hcompSq x t) (D.hcompSq y u)) := by
        apply hc <;> try simp only [D.hid_comp, D.hcomp_id]
        all_goals try exact HEq.rfl
        apply vc <;> try simp only [D.hid_comp, D.hcomp_id]
        all_goals try exact HEq.rfl
        · exact s1
        · exact s2
      have e7 : D.hcompSq k (D.vcompSq (D.hcompSq x t) (D.hcompSq y u)) ≍ D.hcompSq k (D.hcompSq l (D.vcompSq t u)) := by rw [D.interchange]
      have e8 : D.hcompSq k (D.hcompSq l (D.vcompSq t u)) ≍ D.hcompSq v (D.vcompSq t u) := assoc _ _ _
      have e9 : D.hcompSq v (D.vcompSq t u) ≍ D.hcompSq v' (D.vcompSq t u) := by
        apply hc <;> try simp only [D.hid_comp, D.hcomp_id]
        all_goals try exact HEq.rfl
        exact (c _ _ _).symm
      have e10 : D.hcompSq v' (D.vcompSq t u) ≍ castSq (D.hcomp_id s) (D.hcomp_id s) (D.hcompSq v' (D.vcompSq t u)) := (c _ _ _).symm
      exact e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans (e9.trans (e10)))))))))
  · intro D one N z s n P Q b t d u a hz hs
    let x := n.indSq b t
    let v := D.hcompSq x a
    let v' := castSq (D.hid_comp (D.hid N)) (D.hid_comp (D.hid N)) v
    have z1 : D.hcompSq (D.vidSq z) x ≍ b := (c _ _ _).symm.trans (heq_of_eq (n.beta_zero b t))
    have s1 : D.hcompSq (D.vidSq s) x ≍ D.hcompSq x t :=
      (c _ _ _).symm.trans ((heq_of_eq (n.beta_succ b t)).trans (c _ _ _))
    apply n.eta
    · apply eq_of_heq
      have e1 : castSq (D.hid_comp z) (D.hid_comp z) (D.hcompSq (D.vidSq z) v') ≍ D.hcompSq (D.vidSq z) v := by
        refine (c _ _ _).trans ?_
        exact hc rfl rfl (D.hid_comp (D.hid N)).symm (D.hid_comp (D.hid N)).symm
          (HEq.refl _) (c _ _ _)
      have e2 : D.hcompSq (D.vidSq z) v ≍ D.hcompSq (D.hcompSq (D.vidSq z) x) a := assoc _ _ _
      have e3 : D.hcompSq (D.hcompSq (D.vidSq z) x) a ≍ D.hcompSq b a := by
        apply hc <;> try simp only [D.hid_comp, D.hcomp_id]
        all_goals try exact HEq.rfl
        exact z1
      have e4 : D.hcompSq b a ≍ d := (c _ _ _).symm.trans (heq_of_eq hz)
      exact e1.trans (e2.trans (e3.trans (e4)))
    · apply eq_of_heq
      have e1 : castSq (D.hid_comp s) (D.hid_comp s) (D.hcompSq (D.vidSq s) v') ≍ D.hcompSq (D.vidSq s) v := by
        refine (c _ _ _).trans ?_
        exact hc rfl rfl (D.hid_comp (D.hid N)).symm (D.hid_comp (D.hid N)).symm
          (HEq.refl _) (c _ _ _)
      have e2 : D.hcompSq (D.vidSq s) v ≍ D.hcompSq (D.hcompSq (D.vidSq s) x) a := assoc _ _ _
      have e3 : D.hcompSq (D.hcompSq (D.vidSq s) x) a ≍ D.hcompSq (D.hcompSq x t) a := by
        apply hc <;> try simp only [D.hid_comp, D.hcomp_id]
        all_goals try exact HEq.rfl
        exact s1
      have e4 : D.hcompSq (D.hcompSq x t) a ≍ D.hcompSq x (D.hcompSq t a) := (assoc _ _ _).symm
      have e5 : D.hcompSq x (D.hcompSq t a) ≍ D.hcompSq x (D.hcompSq a u) := by
        apply hc <;> try simp only [D.hid_comp, D.hcomp_id]
        all_goals try exact HEq.rfl
        exact (c _ _ _).symm.trans ((heq_of_eq hs).trans (c _ _ _))
      have e6 : D.hcompSq x (D.hcompSq a u) ≍ D.hcompSq v u := assoc _ _ _
      have e7 : D.hcompSq v u ≍ D.hcompSq v' u := by
        apply hc <;> try simp only [D.hid_comp, D.hcomp_id]
        all_goals try exact HEq.rfl
        exact (c _ _ _).symm
      have e8 : D.hcompSq v' u ≍ castSq (D.hcomp_id s) (D.hcomp_id s) (D.hcompSq v' u) := (c _ _ _).symm
      exact e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8)))))))
  · refine ⟨spanNNO, ?_, rfl, rfl, ?_, ?_⟩
    · intro h
      have hh := congrArg (fun (a : SpanSquare _ _ _ _) => a.map (0 : Nat)) h
      change ((0 : Nat), false) = (0, true) at hh
      cases hh
    · refine ⟨spanNNO.indSq (boolBaseSq false) boolStepNot, rfl, ?_⟩
      intro h
      have hh := congrArg (fun (a : SpanSquare _ _ _ _) => a.map (0 : Nat)) h
      change ((1 : Nat), true) = (1, false) at hh
      cases hh
    · refine ⟨spanNNO.indSq (boolBaseSq true) boolStepId, rfl, ?_⟩
      intro h
      have hh := congrArg (fun (a : SpanSquare _ _ _ _) => a.map ()) h
      change ((0 : Nat), true) = (0, false) at hh
      cases hh

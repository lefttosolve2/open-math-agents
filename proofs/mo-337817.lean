import OMAStatements.S_mo_337817
import Mathlib

-- Problem: mo-337817
-- Upstream: https://mathoverflow.net/questions/337817
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_337817
namespace OMA.Aux_mo_337817
variable {K : Type} {F : FinField K} {m : ℕ} {hm : m ≥ 1}

noncomputable abbrev fld (F : FinField K) : Field K :=
  letI : Add K := ⟨F.add⟩
  letI : Mul K := ⟨F.mul⟩
  letI : Neg K := ⟨F.neg⟩
  letI : Inv K := ⟨F.inv⟩
  letI : Zero K := ⟨F.zero⟩
  letI : One K := ⟨F.one⟩
  Field.ofMinimalAxioms K F.add_assoc F.zero_add F.add_left_neg F.mul_assoc F.mul_comm
    F.one_mul F.mul_inv_cancel F.inv_zero F.left_distrib ⟨_, _, F.zero_ne_one⟩

def Shape (M : Mobius F) (e : Bool) (u : UnitOf F) : Prop :=
  if e then M.a = F.zero ∧ M.d = F.zero ∧ M.c ≠ F.zero ∧ F.div M.b M.c = u.val
  else M.b = F.zero ∧ M.c = F.zero ∧ M.d ≠ F.zero ∧ F.div M.a M.d = u.val

lemma classify (g : NeronAutRaw F m hm) (i : Fin m) :
    ∃ u : UnitOf F, Shape (g.φ i) (g.branchMap i false) u ∧
      ∀ b, g.branchMap i b = xor (g.branchMap i false) b := by
  let _ := fld F
  let _ := F.decEq
  have h := g.pres_branch i false
  have k := g.pres_branch i true
  have D := (g.φ i).det_ne
  change (g.φ i).a * (g.φ i).d - (g.φ i).b * (g.φ i).c ≠ (0 : K) at D
  change (if (g.φ i).c * 0 + (g.φ i).d = (0 : K) then none else some (((g.φ i).a * 0 + (g.φ i).b) / ((g.φ i).c * 0 + (g.φ i).d))) = _ at h
  change (if (g.φ i).c = (0 : K) then none else some ((g.φ i).a / (g.φ i).c)) = _ at k
  simp only [mul_zero, zero_add] at h
  cases he : g.branchMap i false <;> cases hf : g.branchMap i true <;>
    rw [he] at h <;> rw [hf] at k <;>
    simp [branchPt, div_eq_zero_iff, show F.zero = (0 : K) from rfl] at h k
  · grind
  · obtain ⟨hd,hb⟩ := h
    have ha : (g.φ i).a ≠ 0 := by intro H; simp [H,k] at D
    refine ⟨⟨(g.φ i).a / (g.φ i).d, div_ne_zero ha hd⟩, ?_, ?_⟩
    · exact ⟨hb.resolve_right hd,k,hd,rfl⟩
    · intro b; cases b <;> simp [he,hf]
  · obtain ⟨hc,ha⟩ := k
    have hb : (g.φ i).b ≠ 0 := by intro H; simp [H,h] at D
    refine ⟨⟨(g.φ i).b / (g.φ i).c, div_ne_zero hb hc⟩, ?_, ?_⟩
    · exact ⟨ha.resolve_right hc,h,hc,rfl⟩
    · intro b; cases b <;> simp [he,hf]
  · simp [h,k] at D

def act (e : Bool) (u : UnitOf F) (p : P1 K) : P1 K :=
  letI := F.decEq
  match p with
  | none => branchPt F (!e)
  | some x => if e then (if x = F.zero then none else some (F.div u.val x))
              else some (F.mul u.val x)

lemma action {M : Mobius F} {e : Bool} {u : UnitOf F} (h : Shape M e u)
    (p : P1 K) : M.eval p = act e u p := by
  let _ := fld F
  let _ := F.decEq
  cases p with
  | none =>
    change (if M.c = (0 : K) then none else some (M.a / M.c)) = branchPt F (!e)
    cases e <;> simp [Shape, show F.zero = (0 : K) from rfl] at h
    · simp [h.2.1, branchPt]
    · simp [h.1,h.2.2.1,branchPt]; rfl
  | some x =>
    change (if M.c * x + M.d = (0 : K) then none else some ((M.a * x + M.b) / (M.c * x + M.d))) =
      (if e then (if x = (0 : K) then none else some (u.val / x)) else some (u.val * x))
    cases e <;> simp [Shape, show F.zero = (0 : K) from rfl, show F.div = (· / ·) from rfl] at h
    · simp [h.1,h.2.1,h.2.2.1,← h.2.2.2,div_mul_eq_mul_div]
    · simp [h.1,h.2.1,h.2.2.1,← h.2.2.2,div_div]

lemma unique {M N : Mobius F} {e f : Bool} {u v : UnitOf F}
    (h : Shape M e u) (k : Shape N f v) (E : ∀ p, M.eval p = N.eval p) :
    e = f ∧ u = v := by
  have a := E none
  have b := E (some F.one)
  rw [action h, action k] at a b
  have ho : F.one ≠ F.zero := Ne.symm F.zero_ne_one
  have hd : ∀ x, F.div x F.one = x := by
    let _ := fld F
    intro x
    exact div_one x
  cases e <;> cases f <;> simp [act,branchPt] at a
  all_goals
    refine ⟨rfl, Subtype.ext ?_⟩
    simpa [act,ho,hd, F.mul_comm _ F.one,F.one_mul] using b

section
variable [NeZero m]
lemma step (i j : Fin m) : j.val = (i.val + 1) % m ↔ j = i + 1 := by
  rw [← Fin.val_inj, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

lemma node (i j : Fin m) (b c : Bool) :
    SameNode m (i,b) (j,c) ↔
      if b = c then i = j else if b then j = i + 1 else i = j + 1 := by
  cases b <;> cases c <;> simp [SameNode, step]

lemma dih (hm : m ≥ 1) (r i : Fin m) (e : Bool) :
    dihedralAct m hm r e i = if e then r - i else r + i := by
  cases e
  · rfl
  · simp only [dihedralAct, ↓reduceIte, sub_eq_add_neg, ← Fin.val_inj, Fin.val_add, Fin.val_neg]
    split
    · rename_i h; simp [h]
    · rfl

lemma nodes (r i j : Fin m) (e b c : Bool) :
    SameNode m (i,b) (j,c) ↔
    SameNode m (dihedralAct m hm r e i,xor e b) (dihedralAct m hm r e j,xor e c) := by
  rw [node,node,dih,dih]
  cases e <;> cases b <;> cases c <;> simp <;> constructor <;> intro H <;> linear_combination (norm := abel) H
end

def Rep (g : NeronAutRaw F m hm) (s : SemidirectAut F m) : Prop :=
  ∀ i, g.σ i = dihedralAct m hm s.r s.ε i ∧ Shape (g.φ i) s.ε (s.lam i)

open Fin.NatCast in
lemma existsRep (g : NeronAutRaw F m hm) : ∃ s, Rep g s := by
  let _ : NeZero m := ⟨by omega⟩
  choose u hu hb using classify g
  have next (i : Fin m) :
      g.branchMap (i+1) false = g.branchMap i false ∧
      g.σ (i+1) = if g.branchMap i false then g.σ i - 1 else g.σ i + 1 := by
    have H := (g.pres_node (i,true) (i+1,false)).mp (by simp [node])
    change SameNode m (g.σ i,g.branchMap i true) (g.σ (i+1),g.branchMap (i+1) false) at H
    rw [node,hb i true] at H
    have inj : Function.Injective g.σ := Function.LeftInverse.injective g.σ_left
    cases a : g.branchMap i false <;> cases b : g.branchMap (i+1) false <;>
      simp [a,b,inj.eq_iff] at H ⊢
    all_goals first | exact H | exact eq_sub_of_add_eq H.symm | grind
  refine ⟨⟨g.σ 0,g.branchMap 0 false,u⟩, ?_⟩
  have alln (n : ℕ) : g.branchMap (n : Fin m) false = g.branchMap 0 false ∧
      g.σ n = dihedralAct m hm (g.σ 0) (g.branchMap 0 false) n := by
    induction n with
    | zero => simp [dih]
    | succ n ih =>
      rw [show ((n+1 : ℕ) : Fin m) = (n : Fin m) + 1 from (step (n : Fin m) ((n+1 : ℕ) : Fin m)).mp (by rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_add_mod]), (next _).1, (next _).2, ih.1, ih.2, dih, dih]
      cases g.branchMap 0 false <;> simp <;> abel
  intro i
  have H := alln i.val
  rw [Fin.cast_val_eq_self] at H
  exact ⟨H.2,H.1 ▸ hu i⟩

lemma repUnique {g h : NeronAutRaw F m hm} {s t : SemidirectAut F m}
    (a : Rep g s) (b : Rep h t) (E : NeronAutEq g h) : s = t := by
  let _ : NeZero m := ⟨by omega⟩
  have H i := unique (a i).2 (b i).2 (E.2 i)
  have he := (H 0).1
  have hl := funext fun i => (H i).2
  have hr := E.1 0
  rw [(a _).1,(b _).1,dih,dih] at hr
  simp at hr
  cases s; cases t; congr

def mat (e : Bool) (u : UnitOf F) : Mobius F :=
  if e then ⟨F.zero,u.val,F.one,F.zero,by
    let _ := fld F
    change (0 : K) * 0 - u.val * 1 ≠ 0
    simpa using (show u.val ≠ (0 : K) from u.property)⟩
  else ⟨u.val,F.zero,F.zero,F.one,by
    let _ := fld F
    change u.val * 1 - (0 : K) * 0 ≠ 0
    simpa using (show u.val ≠ (0 : K) from u.property)⟩

lemma matShape (e : Bool) (u : UnitOf F) : Shape (mat e u) e u := by
  have hd : F.div u.val F.one = u.val := by
    let _ := fld F
    exact div_one _
  cases e <;> simp [Shape,mat,hd,Ne.symm F.zero_ne_one]

def raw (hm : m ≥ 1) (s : SemidirectAut F m) : NeronAutRaw F m hm :=
  letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  { σ := dihedralAct m hm s.r s.ε
    σInv := fun i => if s.ε then s.r - i else i - s.r
    σ_left := by intro i; rw [dih]; cases s.ε <;> simp
    σ_right := by intro i; rw [dih]; cases s.ε <;> simp
    φ := fun i => mat s.ε (s.lam i)
    branchMap := fun _ => xor s.ε
    pres_branch := by
      intro i b
      rw [action (matShape _ _)]
      have hz : F.mul (s.lam i).val F.zero = F.zero := by
        let _ := fld F
        exact mul_zero _
      cases s.ε <;> cases b <;> simp [branchPt,act,hz]
    pres_node := by intro p q; exact nodes _ _ _ _ _ _ }

lemma rawRep (s : SemidirectAut F m) : Rep (raw hm s) s :=
  fun _ => ⟨rfl,matShape _ _⟩

noncomputable def bij (F : FinField K) (hm : m ≥ 1) :
    Bijection (NeronAut F m hm) (SemidirectAut F m) where
  toFun := Quot.lift (fun g => (existsRep g).choose)
    (fun g h => repUnique (existsRep g).choose_spec (existsRep h).choose_spec)
  invFun := fun s => Quot.mk _ (raw hm s)
  left_inv := by
    refine Quot.ind ?_
    intro g
    apply Quot.sound
    have H := (existsRep g).choose_spec
    refine ⟨fun i => (H i).1.symm, fun i p => ?_⟩
    exact (action ((rawRep (existsRep g).choose (hm := hm) i).2) p).trans (action (H i).2 p).symm
  right_inv := fun s => repUnique (existsRep (raw hm s)).choose_spec (rawRep s)
    ⟨fun _ => rfl, fun _ _ => rfl⟩

lemma compose {M N : Mobius F} {e f : Bool} {u v w : UnitOf F}
    (h : Shape M e u) (k : Shape N f v)
    (hw : w.val = if e then F.div u.val v.val else F.mul u.val v.val)
    (D : _) : Shape (M.comp N D) (xor e f) w := by
  let _ := fld F
  have hv : v.val ≠ (0 : K) := v.property
  cases e <;> cases f <;>
    simp [Shape, Mobius.comp, show F.zero = (0 : K) from rfl,
      show F.div = (· / ·) from rfl, show F.add = (· + ·) from rfl,
      show F.mul = (· * ·) from rfl] at h k hw ⊢ <;>
    obtain ⟨a,b,c,d⟩ := h <;> obtain ⟨p,q,r,s⟩ := k <;>
    rw [← s] at hv <;>
    simp [a,b,c,p,q,r,hw,← d,← s,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] at hv ⊢ <;>
    grind

lemma productRep {g h l : NeronAutRaw F m hm} {s t : SemidirectAut F m}
    (a : Rep g s) (b : Rep h t) (D : ∀ _i : Fin m, _)
    (P : ∀ i, l.σ i = g.σ (h.σ i))
    (Q : ∀ i, l.φ i = (g.φ (h.σ i)).comp (h.φ i) (D i)) :
    Rep l (SemidirectAut.mul hm s t) := by
  let _ : NeZero m := ⟨Nat.ne_of_gt hm⟩
  intro i
  constructor
  · rw [P,(a _).1,(b _).1]
    simp only [SemidirectAut.mul,dih]
    cases s.ε <;> cases t.ε <;> simp <;> abel
  · rw [Q]
    apply compose (a _).2 (b _).2
    rw [(b i).1]
    rfl

abbrev enumeration (F : FinField K) : Fintype K :=
  ⟨⟨F.elems,F.elems_nodup⟩,F.elems_complete⟩

lemma size (F : FinField K) : @Fintype.card K (enumeration F) = F.card := rfl

lemma count (F : FinField K) (m : ℕ) (hm : m ≥ 1) :
    Nonempty (Bijection (NeronAut F m hm) (Fin (2 * m * (F.card - 1) ^ m))) := by
  let _ := enumeration F
  let _ := F.decEq
  let b := bij F hm
  let E : NeronAut F m hm ≃ Fin m × Bool × (Fin m → UnitOf F) :=
    (show NeronAut F m hm ≃ SemidirectAut F m from
      ⟨b.toFun,b.invFun,b.left_inv,b.right_inv⟩).trans
      ⟨fun s => (s.r,s.ε,s.lam),fun p => ⟨p.1,p.2.1,p.2.2⟩,fun _ => rfl,fun _ => rfl⟩
  have U : Fintype.card (UnitOf F) = F.card - 1 := by
    rw [Fintype.card_subtype_compl (fun x => x = F.zero)]
    simp [size F]
  let T := E.trans (Fintype.equivFinOfCardEq (n := 2 * m * (F.card - 1) ^ m)
    (by rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fun,U,Fintype.card_fin,
      Fintype.card_bool]; ring))
  exact ⟨⟨T,T.symm,T.left_inv,T.right_inv⟩⟩

def two : FinField (Fin 2) :=
  ⟨0,1,(· + ·),Neg.neg,(· * ·),id,inferInstance,by decide,by decide,by decide,
    by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    [0,1],by decide,by decide⟩

def three : FinField (Fin 3) :=
  ⟨0,1,(· + ·),Neg.neg,(· * ·),id,inferInstance,by decide,by decide,by decide,
    by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    [0,1,2],by decide,by decide⟩

lemma torusCount : Nonempty (Bijection (NonSplitNodalAut three 2) (Fin 8)) := by
  unfold NonSplitNodalAut NormOneTorus
  let T := Fintype.equivFinOfCardEq (α := {p : Fin 3 × Fin 3 //
    three.sub (three.mul p.1 p.1) (three.mul 2 (three.mul p.2 p.2)) = three.one} × Bool)
    (n := 8) (by decide)
  exact ⟨⟨T,T.symm,T.left_inv,T.right_inv⟩⟩

def norm (a b : Fin 3) := three.sub (three.mul a a) (three.mul 2 (three.mul b b))

lemma closed : ∀ a b c d : Fin 3, ∀ e : Bool,
    norm a b = three.one → norm c d = three.one →
    let y := if e then three.neg d else d
    norm (three.add (three.mul a c) (three.mul 2 (three.mul b y)))
         (three.add (three.mul a y) (three.mul b c)) = three.one := by
  decide

end OMA.Aux_mo_337817
open OMA.Aux_mo_337817

theorem OMA.solution : type_of% @OMA.S_mo_337817.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K F m hm
    refine ⟨by simp [neronArithmeticGenus], ⟨bij F hm, ?_⟩, count F m hm⟩
    intro g h D l P Q
    exact repUnique (existsRep l).choose_spec
      (productRep (existsRep g).choose_spec (existsRep h).choose_spec D P Q)
      ⟨fun _ => rfl,fun _ _ => rfl⟩
  · intro K F B
    refine ⟨B+1,by omega,?_,count F _ _⟩
    let _ := enumeration F
    have H : 1 < F.card := by
      rw [← size F]
      exact Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨_,_,F.zero_ne_one⟩⟩
    have hp : 0 < (F.card - 1) ^ (B+1) := pow_pos (by omega) _
    exact lt_of_lt_of_le (by omega : B < 2 * (B+1)) (Nat.le_mul_of_pos_right _ hp)
  · refine ⟨two,three,2,rfl,rfl,by decide,count two 1 (by decide),count two 3 (by decide),
      count three 1 (by decide),count three 2 (by decide),count three 3 (by decide),
      torusCount,?_,?_⟩
    · rintro ⟨⟨⟨a,b⟩,h⟩,e⟩ ⟨⟨⟨c,d⟩,k⟩,f⟩
      exact ⟨closed a b c d e h k,trivial⟩
    · refine ⟨(⟨(1,0),by decide⟩,true),(⟨(0,1),by decide⟩,false),by decide,by decide,?_⟩
      intro H
      have h := congrArg (fun x : NonSplitNodalAut three 2 => x.1.val.2) H
      exact absurd h (by decide)

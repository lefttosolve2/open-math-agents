import OMAStatements.S_mo_409609
import Mathlib

open OMA.S_mo_409609

namespace OMA.P_mo_409609

variable {C : TriangulatedCat}

lemma hz_left_ext (W : C.Obj) : IsExtClosed C (fun X => HomZero C X W) := by
  intro X Y Z f g h ht hx hz k
  obtain ⟨l, hl⟩ := C.hom_exact_left ht W k (hx _)
  rw [← hl, hz l, C.zero_comp]

lemma hz_right_ext (W : C.Obj) : IsExtClosed C (fun X => HomZero C W X) := by
  intro X Y Z f g h ht hx hz k
  obtain ⟨l, hl⟩ := C.hom_exact_right ht W k (hz _)
  rw [← hl, hx l, C.comp_zero]

lemma hz_left_ret (W : C.Obj) : IsRetractClosed C (fun X => HomZero C X W) := by
  intro X A ha hr k
  obtain ⟨f,s,hs⟩ := hr
  calc
    k = C.comp k (C.id X) := (C.comp_id k).symm
    _ = C.comp (C.comp k f) s := by rw [← hs, C.comp_assoc]
    _ = _ := by rw [ha (C.comp k f), C.zero_comp]

lemma hz_right_ret (W : C.Obj) : IsRetractClosed C (fun X => HomZero C W X) := by
  intro X A ha hr k
  obtain ⟨f,s,hs⟩ := hr
  calc
    k = C.comp (C.id X) k := (C.id_comp k).symm
    _ = C.comp f (C.comp s k) := by rw [← hs, C.comp_assoc]
    _ = _ := by rw [ha (C.comp s k), C.comp_zero]

lemma ret_shift {X Y : C.Obj} (h : IsRetract C X Y) : IsRetract C (C.shift X) (C.shift Y) := by
  obtain ⟨f,s,hs⟩ := h
  exact ⟨C.shiftMap f,C.shiftMap s,by rw [← C.shiftMap_comp, hs, C.shiftMap_id]⟩

lemma ret_inv {X Y : C.Obj} (h : IsRetract C X Y) : IsRetract C (C.invShift X) (C.invShift Y) := by
  obtain ⟨f,s,hs⟩ := h
  exact ⟨C.invShiftMap f,C.invShiftMap s,by rw [← C.invShiftMap_comp, hs, C.invShiftMap_id]⟩

lemma aisle_char (T : TStructure C) (X : C.Obj) :
    T.le0 X ↔ ∀ Y, T.ge0 Y → HomZero C X (C.invShift Y) := by
  constructor
  · intro h Y hy
    exact T.orthog X Y h hy
  · intro h
    obtain ⟨A,B,f,g,k,ha,hb,ht⟩ := T.trunc X
    obtain ⟨s,hs⟩ := C.hom_exact_right ht X (C.id X) (by rw [C.comp_id, h B hb g])
    exact T.retract_le0 ha ⟨f,s,hs⟩

lemma coaisle_char (T : TStructure C) (Y : C.Obj) :
    T.ge0 Y ↔ ∀ X, T.le0 X → HomZero C X (C.invShift Y) := by
  constructor
  · intro h X hx
    exact T.orthog X Y hx h
  · intro h
    obtain ⟨A,B,f,g,k,ha,hb,ht⟩ := T.trunc (C.invShift Y)
    obtain ⟨s,hs⟩ := C.hom_exact_left ht (C.invShift Y) (C.id _) (by rw [C.id_comp, h A ha f])
    have hh := ret_shift (C := C) (X := C.invShift Y) (Y := C.invShift B) ⟨s,g,hs⟩
    rw [C.shift_invShift, C.shift_invShift] at hh
    exact T.retract_ge0 hb hh

lemma aisle_closed (T : TStructure C) : IsExtClosed C T.le0 := by
  intro X Y Z f g h ht hx hz
  apply (aisle_char T Y).2
  intro W hw
  exact hz_left_ext (C.invShift W) ht (T.orthog X W hx hw) (T.orthog Z W hz hw)

lemma coaisle_closed (T : TStructure C) : IsExtClosed C T.ge0 := by
  intro X Y Z f g h ht hx hz
  apply (coaisle_char T Y).2
  intro W hw
  obtain ⟨h',ht'⟩ := C.dist_triangle_invShift ht
  exact hz_right_ext W ht' (T.orthog W X hw hx) (T.orthog W Z hw hz)

lemma heart_neg (T : TStructure C) : HasNegExtVanishing C (Heart T) := by
  intro X Y hx hy n hn
  have hstable : ∀ k, T.ge0 (invShiftNat C k Y) := by
    intro k
    induction k with
    | zero => exact hy.2
    | succ k ih => exact T.invShift_ge0 _ ih
  cases n with
  | zero => omega
  | succ k => exact T.orthog X _ hx.1 (hstable k)

lemma gen_le (T : TStructure C) {A : C.Obj → Prop}
    (ha : ∀ X, A X → Heart T X) (X) (hx : GenAisle C A X) : T.le0 X := by
  induction hx with
  | base h =>
    obtain ⟨k,Y,hy,rfl⟩ := h
    induction k with
    | zero => exact (ha Y hy).1
    | succ k ih => exact T.shift_le0 _ ih
  | ext ht _ _ ihx ihz => exact aisle_closed T ht ihx ihz
  | retract _ hr ih => exact T.retract_le0 ih hr

lemma gen_ge (T : TStructure C) {A : C.Obj → Prop}
    (ha : ∀ X, A X → Heart T X) (X) (hx : GenCoAisle C A X) : T.ge0 X := by
  induction hx with
  | base h =>
    obtain ⟨k,Y,hy,rfl⟩ := h
    induction k with
    | zero => exact (ha Y hy).2
    | succ k ih => exact T.invShift_ge0 _ ih
  | ext ht _ _ ihx ihz => exact coaisle_closed T ht ihx ihz
  | retract _ hr ih => exact T.retract_ge0 ih hr

lemma gen_shift {A : C.Obj → Prop} (X) (hx : GenAisle C A X) : GenAisle C A (C.shift X) := by
  induction hx with
  | base h =>
    obtain ⟨k,Y,hy,rfl⟩ := h
    exact ExtRetractClosure.base ⟨k+1,Y,hy,rfl⟩
  | ext ht _ _ ihx ihz =>
    obtain ⟨h',ht'⟩ := C.dist_triangle_shift ht
    exact ExtRetractClosure.ext ht' ihx ihz
  | retract _ hr ih => exact ExtRetractClosure.retract ih (ret_shift hr)

lemma gen_inv {A : C.Obj → Prop} (X) (hx : GenCoAisle C A X) : GenCoAisle C A (C.invShift X) := by
  induction hx with
  | base h =>
    obtain ⟨k,Y,hy,rfl⟩ := h
    exact ExtRetractClosure.base ⟨k+1,Y,hy,rfl⟩
  | ext ht _ _ ihx ihz =>
    obtain ⟨h',ht'⟩ := C.dist_triangle_invShift ht
    exact ExtRetractClosure.ext ht' ihx ihz
  | retract _ hr ih => exact ExtRetractClosure.retract ih (ret_inv hr)

lemma gen_base_hz {A : C.Obj → Prop} (hn : HasNegExtVanishing C A)
    {X Y} (hx : A X) (hy : A Y) (k n : Nat) (h : n > 0) :
    HomZero C (shiftNat C k X) (invShiftNat C n Y) := by
  induction k generalizing n with
  | zero => exact hn X Y hx hy n h
  | succ k ih =>
    intro f
    apply C.invShiftMap_inj_zero
    have hh : HomZero C (C.invShift (C.shift (shiftNat C k X)))
        (C.invShift (invShiftNat C n Y)) := by
      rw [C.invShift_shift]
      exact ih (n+1) (by omega)
    exact hh (C.invShiftMap f)

lemma gen_orthog {A : C.Obj → Prop} (hn : HasNegExtVanishing C A)
    (X Y) (hx : GenAisle C A X) (hy : GenCoAisle C A Y) :
    HomZero C X (C.invShift Y) := by
  induction hy with
  | base h =>
    obtain ⟨n,V,hv,rfl⟩ := h
    induction hx with
    | base h =>
      obtain ⟨k,U,hu,rfl⟩ := h
      exact gen_base_hz hn hu hv k (n+1) (by omega)
    | ext ht _ _ ihx ihz => exact hz_left_ext _ ht ihx ihz
    | retract _ hr ih => exact hz_left_ret _ ih hr
  | ext ht _ _ ihx ihz =>
    obtain ⟨h',ht'⟩ := C.dist_triangle_invShift ht
    exact hz_right_ext X ht' ihx ihz
  | retract _ hr ih => exact hz_right_ret X ih (ret_inv hr)

lemma gen_contains {A : C.Obj → Prop} (X) (hx : A X) :
    GenAisle C A X ∧ GenCoAisle C A X :=
  ⟨ExtRetractClosure.base ⟨0,X,hx,rfl⟩,ExtRetractClosure.base ⟨0,X,hx,rfl⟩⟩

lemma abstract_second (C : TriangulatedCat) (A : C.Obj → Prop)
    (hn : HasNegExtVanishing C A)
    (ht : HasTruncations C (GenAisle C A) (GenCoAisle C A)) :
    (∃ T : TStructure C, (∀ X, T.le0 X ↔ GenAisle C A X) ∧
        (∀ Y, T.ge0 Y ↔ GenCoAisle C A Y) ∧ (∀ X, A X → Heart T X)) ∧
    (∀ T' : TStructure C, (∀ X, A X → Heart T' X) →
        (∀ X, T'.le0 X ↔ GenAisle C A X) ∧
        (∀ Y, T'.ge0 Y ↔ GenCoAisle C A Y)) := by
  let T : TStructure C := ⟨_,_,gen_shift,gen_inv,gen_orthog hn,ht,
    fun h hr => ExtRetractClosure.retract h hr,fun h hr => ExtRetractClosure.retract h hr⟩
  refine ⟨⟨T,fun _ => Iff.rfl,fun _ => Iff.rfl,gen_contains⟩,?_⟩
  intro T' ha
  exact ⟨fun X => ⟨fun hx => (aisle_char T X).2 (fun Y hy => T'.orthog X Y hx (gen_ge T' ha Y hy)), gen_le T' ha X⟩,
    fun Y => ⟨fun hy => (coaisle_char T Y).2 (fun X hx => T'.orthog X Y (gen_le T' ha X hx) hy), gen_ge T' ha Y⟩⟩

abbrev D := BoundedGradedF2

lemma and_parts {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all

lemma hom_eq {X Y : BoundedGradedObj} (f g : BoundedGradedHom X Y) (h : f.fn = g.fn) : f = g := by
  cases f
  cases g
  congr

def supports (P : Int → Prop) (X : BoundedGradedObj) : Prop :=
  ∀ n, X.supp n = true → P n

lemma supp_ext (P : Int → Prop) : IsExtClosed D (supports P) := by
  intro X Y Z f g h ht hx hz n hn
  change BoundedGradedHom X Y at f
  change BoundedGradedHom Y Z at g
  have ht' := ht n
  cases hf : f.fn n with
  | true => exact hx n (f.valid n hf).1
  | false =>
    have hg := ht'.2.1 hn hf
    exact hz n (g.valid n hg).2

lemma supp_ret (P : Int → Prop) : IsRetractClosed D (supports P) := by
  intro X Y hy hr n hn
  obtain ⟨f,s,hs⟩ := hr
  have h := congrFun (congrArg BoundedGradedHom.fn hs) n
  change (s.fn n && f.fn n) = X.supp n at h
  rw [hn] at h
  exact hy n (s.valid n (and_parts h).1).2

lemma pos_shift_supp (X : BoundedGradedObj) (k : Nat) (n : Int) :
    (shiftNat D k X).supp n = X.supp (n + (k : Int)) := by
  induction k generalizing n with
  | zero => simp [shiftNat]
  | succ k ih =>
    change (shiftNat D k X).supp (n+1) = _
    rw [ih]
    congr 1
    omega

lemma neg_shift_supp (X : BoundedGradedObj) (k : Nat) (n : Int) :
    (invShiftNat D k X).supp n = X.supp (n - (k : Int)) := by
  induction k generalizing n with
  | zero => simp [invShiftNat]
  | succ k ih =>
    change (invShiftNat D k X).supp (n-1) = _
    rw [ih]
    congr 1
    omega

lemma gen_sup_le (X) (hx : GenAisle D deg0Subcat X) : supports (· ≤ 0) X := by
  induction hx with
  | base h =>
    obtain ⟨k,Y,hy,rfl⟩ := h
    intro n hn
    have hh := hy _ ((pos_shift_supp Y k n).symm.trans hn)
    omega
  | ext ht _ _ ihx ihz => exact supp_ext _ ht ihx ihz
  | retract _ hr ih => exact supp_ret _ ih hr

lemma gen_sup_ge (X) (hx : GenCoAisle D deg0Subcat X) : supports (0 ≤ ·) X := by
  induction hx with
  | base h =>
    obtain ⟨k,Y,hy,rfl⟩ := h
    intro n hn
    have hh := hy _ ((neg_shift_supp Y k n).symm.trans hn)
    omega
  | ext ht _ _ ihx ihz => exact supp_ext _ ht ihx ihz
  | retract _ hr ih => exact supp_ret _ ih hr

def cut (X : BoundedGradedObj) (p : Int → Bool) : BoundedGradedObj :=
  ⟨fun n => X.supp n && p n, X.lo, X.hi,
    fun n hn => X.bounded n (and_parts hn).1⟩

def incl (X : BoundedGradedObj) (p : Int → Bool) : D.Hom (cut X p) X :=
  ⟨(cut X p).supp,fun n hn => ⟨hn,(and_parts hn).1⟩⟩

def proj (X : BoundedGradedObj) (p : Int → Bool) : D.Hom X (cut X p) :=
  ⟨(cut X p).supp,fun n hn => ⟨(and_parts hn).1,hn⟩⟩

lemma cut_triangle (X : BoundedGradedObj) (p : Int → Bool) :
    D.IsDistTriangle (incl X p) (proj X (fun n => !(p n))) (D.zeroHom _ _) := by
  intro n
  change ((X.supp n && p n) && (X.supp n && !p n)) = false ∧
    (X.supp n = true → (X.supp n && p n) = false → (X.supp n && !p n) = true) ∧
    (X.supp n = true → (X.supp n && !p n) = false → (X.supp n && p n) = true) ∧
    ((X.supp n && !p n) && false) = false
  cases X.supp n <;> cases p n <;> simp

lemma gen_from_le_aux (k : Nat) (X : BoundedGradedObj)
    (hx : supports (fun n => -(k : Int) ≤ n ∧ n ≤ 0) X) :
    GenAisle D deg0Subcat X := by
  induction k generalizing X with
  | zero =>
    apply (gen_contains (C := D) (A := deg0Subcat) X ?_).1
    intro n hn
    have := hx n hn
    omega
  | succ k ih =>
    let p : Int → Bool := fun n => decide (n = 0)
    have h0 : deg0Subcat (cut X p) := by
      intro n hn
      exact of_decide_eq_true (and_parts hn).2
    have hrest : supports (fun n => -(k : Int) ≤ n ∧ n ≤ 0)
        (bgInvShift (cut X (fun n => !(p n)))) := by
      intro n hn
      change (X.supp (n-1) && !(p (n-1))) = true at hn
      have hh := and_parts hn
      have hh' := hx _ hh.1
      have ne : n-1 ≠ 0 := by simpa [p] using hh.2
      omega
    have hr := gen_shift _ (ih _ hrest)
    change GenAisle D deg0Subcat (D.shift (D.invShift (cut X (fun n => !(p n))))) at hr
    have hr' : GenAisle D deg0Subcat (cut X (fun n => !(p n))) :=
      (D.shift_invShift (cut X (fun n => !(p n)))) ▸ hr
    exact ExtRetractClosure.ext (cut_triangle X p) (gen_contains (C := D) _ h0).1 hr'

lemma gen_from_ge_aux (k : Nat) (X : BoundedGradedObj)
    (hx : supports (fun n => 0 ≤ n ∧ n ≤ (k : Int)) X) :
    GenCoAisle D deg0Subcat X := by
  induction k generalizing X with
  | zero =>
    apply (gen_contains (C := D) (A := deg0Subcat) X ?_).2
    intro n hn
    have := hx n hn
    omega
  | succ k ih =>
    let p : Int → Bool := fun n => decide (n = 0)
    have h0 : deg0Subcat (cut X p) := by
      intro n hn
      exact of_decide_eq_true (and_parts hn).2
    have hrest : supports (fun n => 0 ≤ n ∧ n ≤ (k : Int))
        (bgShift (cut X (fun n => !(p n)))) := by
      intro n hn
      change (X.supp (n+1) && !(p (n+1))) = true at hn
      have hh := and_parts hn
      have hh' := hx _ hh.1
      have ne : n+1 ≠ 0 := by simpa [p] using hh.2
      omega
    have hr := gen_inv _ (ih _ hrest)
    change GenCoAisle D deg0Subcat (D.invShift (D.shift (cut X (fun n => !(p n))))) at hr
    have hr' : GenCoAisle D deg0Subcat (cut X (fun n => !(p n))) :=
      (D.invShift_shift (cut X (fun n => !(p n)))) ▸ hr
    exact ExtRetractClosure.ext (cut_triangle X p) (gen_contains (C := D) _ h0).2 hr' 

lemma gen_from_le (X : BoundedGradedObj) (hx : supports (· ≤ 0) X) :
    GenAisle D deg0Subcat X := by
  apply gen_from_le_aux (-X.lo).toNat
  intro n hn
  have := X.bounded n hn
  have := hx n hn
  omega

lemma gen_from_ge (X : BoundedGradedObj) (hx : supports (0 ≤ ·) X) :
    GenCoAisle D deg0Subcat X := by
  apply gen_from_ge_aux X.hi.toNat
  intro n hn
  have := X.bounded n hn
  have := hx n hn
  omega

lemma deg_neg : HasNegExtVanishing D deg0Subcat := by
  intro X Y hx hy k hk f
  change f = ⟨fun _ => false, _⟩
  apply hom_eq
  funext n
  cases hf : f.fn n with
  | false => rfl
  | true =>
    have hv := f.valid n hf
    have h1 := hx n hv.1
    have h2 := hy _ ((neg_shift_supp Y k n).symm.trans hv.2)
    omega

lemma deg_trunc : HasTruncations D (GenAisle D deg0Subcat) (GenCoAisle D deg0Subcat) := by
  intro X
  let p : Int → Bool := fun n => decide (n ≤ 0)
  let A := cut X p
  let Z := cut X (fun n => !(p n))
  let B := D.shift Z
  have ha : GenAisle D deg0Subcat A := by
    apply gen_from_le
    intro n hn
    exact of_decide_eq_true (and_parts hn).2
  have hb : GenCoAisle D deg0Subcat B := by
    apply gen_from_ge
    intro n hn
    change (X.supp (n+1) && !(p (n+1))) = true at hn
    have hn' : ¬ n+1 ≤ 0 := by simpa [p] using (and_parts hn).2
    omega
  let g : D.Hom X (D.invShift B) :=
    ⟨Z.supp,fun n hn => ⟨(and_parts hn).1, by
      change Z.supp (n-1+1) = true
      simpa using hn⟩⟩
  refine ⟨A,B,incl X p,g,D.zeroHom _ _,ha,hb,?_⟩
  intro n
  exact cut_triangle X p n

lemma zero_hz (X Y : BoundedGradedObj) (hx : zeroSubcat X) : HomZero D X Y := by
  intro f
  change f = ⟨fun _ => false, _⟩
  apply hom_eq
  funext n
  cases hf : f.fn n with
  | false => rfl
  | true => have := (f.valid n hf).1; rw [hx n] at this; contradiction

lemma zero_gen_le (X) (hx : GenAisle D zeroSubcat X) : zeroSubcat X := by
  induction hx with
  | base h =>
    obtain ⟨k,Y,hy,rfl⟩ := h
    intro n
    exact (pos_shift_supp Y k n).trans (hy _)
  | ext ht _ _ ihx ihz =>
    intro n
    apply Bool.eq_false_of_not_eq_true
    intro hn
    exact (supp_ext (fun _ => False) ht (fun n h => by rw [ihx n] at h; contradiction)
      (fun n h => by rw [ihz n] at h; contradiction) n hn)
  | retract _ hr ih =>
    intro n
    apply Bool.eq_false_of_not_eq_true
    intro hn
    exact (supp_ret (fun _ => False) (fun n h => by rw [ih n] at h; contradiction) hr n hn)

lemma zero_gen_ge (X) (hx : GenCoAisle D zeroSubcat X) : zeroSubcat X := by
  induction hx with
  | base h =>
    obtain ⟨k,Y,hy,rfl⟩ := h
    intro n
    exact (neg_shift_supp Y k n).trans (hy _)
  | ext ht _ _ ihx ihz =>
    intro n
    apply Bool.eq_false_of_not_eq_true
    intro hn
    exact (supp_ext (fun _ => False) ht (fun n h => by rw [ihx n] at h; contradiction)
      (fun n h => by rw [ihz n] at h; contradiction) n hn)
  | retract _ hr ih =>
    intro n
    apply Bool.eq_false_of_not_eq_true
    intro hn
    exact (supp_ret (fun _ => False) (fun n h => by rw [ih n] at h; contradiction) hr n hn)

lemma bad_neg : ¬ HasNegExtVanishing D badTwoDegSubcat := by
  intro hn
  have hz := hn simpleDeg0 (D.shift simpleDeg0) (Or.inl rfl) (Or.inr rfl) 1 (by omega)
  change HomZero D simpleDeg0 (D.invShift (D.shift simpleDeg0)) at hz
  let f : D.Hom simpleDeg0 (D.invShift (D.shift simpleDeg0)) :=
    ⟨simpleDeg0.supp, fun n hn => ⟨hn, by
      change simpleDeg0.supp (n-1+1) = true
      simpa using hn⟩⟩
  have h := congrFun (congrArg BoundedGradedHom.fn (hz f)) 0
  have h' : simpleDeg0.supp 0 = false := h
  simp [simpleDeg0] at h'

end OMA.P_mo_409609

open OMA.P_mo_409609

theorem OMA.solution : type_of% @OMA.S_mo_409609.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro C T A
    refine ⟨aisle_closed T, coaisle_closed T,?_,heart_neg T,?_⟩
    · intro X Y Z f g h ht hx hz
      exact ⟨aisle_closed T ht hx.1 hz.1,coaisle_closed T ht hx.2 hz.2⟩
    · intro ha
      exact ⟨fun X Y hx hy => heart_neg T X Y (ha X hx) (ha Y hy),gen_le T ha,gen_ge T ha⟩
  · intro C A hn
    exact ⟨gen_shift,gen_inv,gen_orthog hn,gen_contains,abstract_second C A hn⟩
  · refine ⟨deg_neg,deg_trunc,?_⟩
    intro X
    exact ⟨fun ⟨hl,hg⟩ n hn => le_antisymm (gen_sup_le X hl n hn) (gen_sup_ge X hg n hn),gen_contains X⟩
  · refine ⟨bad_neg,?_,?_,?_⟩
    · intro T h
      exact bad_neg (fun X Y hx hy => heart_neg T X Y (h X hx) (h Y hy))
    · intro X Y hx hy k hk
      exact zero_hz _ _ hx
    · intro ht
      obtain ⟨A,B,f,g,h,ha,hb,hd⟩ := ht simpleDeg0
      have h0 : A.supp 0 = false := zero_gen_le A ha 0
      have h1 : (D.invShift B).supp 0 = false := by
        change B.supp (0-1) = false
        simpa using zero_gen_ge B hb (-1)
      have hf : f.fn 0 = false := by
        cases e : f.fn 0 <;> simp
        have := (f.valid 0 e).1
        rw [h0] at this
        contradiction
      have hg := (hd 0).2.1 (by rfl) hf
      have := (g.valid 0 hg).2
      rw [h1] at this
      contradiction

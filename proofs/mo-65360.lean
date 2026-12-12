import OMAStatements.S_mo_65360
import Mathlib

-- Problem: mo-65360
-- Upstream: https://mathoverflow.net/questions/65360
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_65360
open OMA.S_mo_65360

abbrev grp {A : Type} (G : GroupData A) : Group A :=
  letI : Mul A := ⟨G.mul⟩
  letI : Inv A := ⟨G.inv⟩
  letI : One A := ⟨G.one⟩
  Group.ofLeftAxioms G.mul_assoc G.one_mul G.mul_left_inv

theorem cancel {A : Type} (G : GroupData A) (x y : A) :
    G.mul x (G.mul (G.inv x) y) = y := by
  let _ := grp G
  exact mul_inv_cancel_left x y

theorem part0 : (∀ {α : Type} (G : TopGroupData α) (H : α → Prop),
      IsMaximalClosedSubgroup G H →
        (IsMaximalSubgroup G.toGroupData H ↔
          ∀ D, IsSubgroup G.toGroupData D → (∀ x, H x → D x) →
            IsDense G D → ∀ x, D x) ∧
        (G.IsOpen H → IsMaximalSubgroup G.toGroupData H)) := by
  intro A G H h
  obtain ⟨hs,hc,hp,hm⟩ := h
  have crit : IsMaximalSubgroup G.toGroupData H ↔
      ∀ D, IsSubgroup G.toGroupData D → (∀ x, H x → D x) →
        IsDense G D → ∀ x, D x := by
    constructor
    · intro m D d le den
      by_cases e : ∃ x, D x ∧ ¬ H x
      · exact m.2.2 D d le e
      obtain ⟨x,hx⟩ := hp
      exfalso
      apply hx
      apply hc
      intro U o u
      obtain ⟨y,v,w⟩ := den x U o u
      exact ⟨y,v,Classical.byContradiction fun n => e ⟨y,w,n⟩⟩
    · intro c
      refine ⟨hs,hp,?_⟩
      rintro D d le ⟨x,u,v⟩
      have inc : ∀ y, D y → Closure G D y := fun y hy _ _ a => ⟨y,a,hy⟩
      apply c D d le
      apply hm (Closure G D) _ _ (fun y a => inc y (le y a)) ⟨x,inc x u,v⟩
      · refine ⟨inc _ d.1,?_,?_⟩
        · intro a b ha hb U o z
          obtain ⟨V,W,p,q,r,s,t⟩ := G.continuous_mul U o a b z
          obtain ⟨i,l,m⟩ := ha V p r
          obtain ⟨j,n,k⟩ := hb W q s
          exact ⟨_,t i j l n,d.2.1 i j m k⟩
        · intro a ha U o z
          obtain ⟨i,l,m⟩ := ha _ (G.continuous_inv U o) z
          exact ⟨_,l,d.2.2 i m⟩
      · intro a ha U o z
        obtain ⟨i,l,m⟩ := ha U o z
        exact m U o l
  refine ⟨crit,fun op => crit.mpr ?_⟩
  intro D d le den x
  obtain ⟨V,W,p,_,r,s,t⟩ := G.continuous_mul H op (G.inv x) x
    (by rw [G.mul_left_inv]; exact hs.1)
  obtain ⟨y,l,m⟩ := den x _ (G.continuous_inv V p) r
  have a := d.2.1 y _ m (le _ (t _ x l s))
  rwa [cancel] at a

theorem part1 : (∀ {α β : Type} (G : GroupData α) (Q : GroupData β) (π : SurjHom G Q) (H : α → Prop),
      IsSubgroup G H → (∀ x, π.toFun x = Q.one → H x) →
        (IsMaximalSubgroup G H ↔
          IsMaximalSubgroup Q (fun q => ∃ x, H x ∧ π.toFun x = q))) := by
  intro A B G Q f H h ker
  let _ := grp G
  let _ := grp Q
  let p : A →* B := MonoidHom.mk' f.toFun f.map_mul
  let im (K : A → Prop) := fun q => ∃ x, K x ∧ p x = q
  have sub (K) (s : IsSubgroup G K) : IsSubgroup Q (im K) := by
    refine ⟨⟨1,s.1,map_one p⟩,?_,?_⟩
    · rintro _ _ ⟨x,a,rfl⟩ ⟨y,b,rfl⟩
      exact ⟨_,s.2.1 x y a b,map_mul p x y⟩
    · rintro _ ⟨x,a,rfl⟩
      exact ⟨_,s.2.2 x a,map_inv p x⟩
  have back (K) (s : IsSubgroup G K) (l : ∀ x, H x → K x) (x) :
      im K (p x) → K x := by
    rintro ⟨y,a,b⟩
    have e : p (y⁻¹ * x) = 1 := by rw [map_mul,map_inv,b,inv_mul_cancel]
    rw [← mul_inv_cancel_left y x]
    exact s.2.1 _ _ a (l _ (ker _ e))
  change IsMaximalSubgroup G H ↔ IsMaximalSubgroup Q (im H)
  constructor
  · rintro ⟨_,⟨x,a⟩,m⟩
    refine ⟨sub H h,⟨p x,fun b => a (back H h (fun _ => id) x b)⟩,?_⟩
    rintro K s l ⟨q,b,c⟩ z
    obtain ⟨y,rfl⟩ := show ∃ y, p y = q from f.surj q
    obtain ⟨w,rfl⟩ := show ∃ w, p w = z from f.surj z
    apply m (fun u => K (p u)) _ (fun u hu => l _ ⟨u,hu,rfl⟩)
      ⟨y,b,fun hy => c ⟨y,hy,rfl⟩⟩ w
    change K (p 1) ∧ (∀ i j, K (p i) → K (p j) → K (p (i*j))) ∧
      ∀ i, K (p i) → K (p i⁻¹)
    simp only [map_one,map_mul,map_inv]
    exact ⟨s.1,fun _ _ => s.2.1 _ _,fun _ => s.2.2 _⟩
  · rintro ⟨_,⟨q,a⟩,m⟩
    obtain ⟨x,b⟩ := f.surj q
    refine ⟨h,⟨x,fun c => a ⟨x,c,b⟩⟩,?_⟩
    rintro K s l ⟨y,c,d⟩ z
    apply back K s l z
    apply m (im K) (sub K s) _ ⟨p y,⟨y,c,rfl⟩,fun e => d (back H h (fun _ => id) y e)⟩
    rintro _ ⟨u,v,rfl⟩
    exact ⟨u,l u v,rfl⟩

theorem part2 : (∀ {α : Type} (G : GroupData α) (H : α → Prop),
      IsSubgroup G H → (∃ x, ¬ H x) →
        (IsMaximalSubgroup G H ↔ IsPrimitiveCosetAction G H)) := by
  intro A G H h hp
  let _ := grp G
  constructor
  · rintro ⟨_,_,m⟩ R ⟨r,s,t,l,i⟩ ⟨x,y,a,b⟩ u v
    have e (z) (hz : H z) : R 1 z := by simpa only [one_mul] using
      (show R 1 (1*z) from i 1 z hz)
    have f (g x y) (a : R x y) : R (g*x) (g*y) := l g x y a
    have all : ∀ z, R 1 z := by
      apply m (R 1) _ e
      · exact ⟨_,by simpa using! f x⁻¹ x y a,b⟩
      · refine ⟨r _,?_,?_⟩
        · intro i j hi hj
          exact t _ _ _ hi (by simpa using! f i 1 j hj)
        · intro i hi
          exact s _ _ (by simpa using! f i⁻¹ 1 i hi)
    exact t _ _ _ (s _ _ (all u)) (all v)
  · intro p
    refine ⟨h,hp,?_⟩
    rintro K k l ⟨x,a,b⟩ z
    let R := fun i j : A => K (i⁻¹*j)
    have c : IsCosetCongruence G H R := by
      unfold IsCosetCongruence R
      refine ⟨fun i => by simpa using (show K 1 from k.1),?_,?_,?_,?_⟩
      · intro i j h
        simpa using (show K ((i⁻¹*j)⁻¹) from k.2.2 _ h)
      · intro i j u a b
        simpa [mul_assoc] using (show K ((i⁻¹*j)*(j⁻¹*u)) from k.2.1 _ _ a b)
      · intro g i j h
        change K ((g*i)⁻¹*(g*j))
        simpa [mul_assoc] using h
      · intro i j h
        change K (i⁻¹*(i*j))
        simpa using l j h
    have w : ¬ H ((1 : A)⁻¹*x) := by simpa using b
    simpa [R] using p R c ⟨1,x,by simpa [R] using a,w⟩ 1 z

theorem part3 : (∀ {α : Type} (G : GroupData α) (X : Type) (αAct : GroupAction G X),
      (∀ x y : X, x = y ∨ x ≠ y) →
      IsTwoTransitive G X αAct →
      ∀ x0 x1 : X, x0 ≠ x1 →
        IsMaximalSubgroup G (fun g => αAct.act g x0 = x0)) := by
  intro A G X f _ tr x y ne
  obtain ⟨u,a,_⟩ := tr x y y x ne ne.symm
  have undo (g z) : f.act (G.inv g) (f.act g z) = z := by
    rw [← f.act_mul,G.mul_left_inv,f.act_one]
  refine ⟨⟨f.act_one x,?_,?_⟩,⟨u,fun b => ne (b.symm.trans a)⟩,?_⟩
  · intro i j hi hj
    rw [f.act_mul,hj,hi]
  · intro i hi
    simpa only [hi] using undo i x
  · rintro K k l ⟨g,b,c⟩ z
    by_cases h : f.act z x = x
    · exact l z h
    obtain ⟨w,d,e⟩ := tr x (f.act g x) x (f.act z x) (Ne.symm c) (Ne.symm h)
    have t : f.act (G.mul (G.inv (G.mul w g)) z) x = x := by
      rw [f.act_mul,← e,← f.act_mul w g,undo]
    exact cancel G (G.mul w g) z ▸ k.2.1 _ _ (k.2.1 _ _ (l w d) b) (l _ t)

local instance ringF (F : FieldData) : CommRing F.Carrier :=
  letI : Add F.Carrier := ⟨F.add⟩
  letI : Mul F.Carrier := ⟨F.mul⟩
  letI : Neg F.Carrier := ⟨F.neg⟩
  letI : Zero F.Carrier := ⟨F.zero⟩
  letI : One F.Carrier := ⟨F.one⟩
  CommRing.ofMinimalAxioms F.add_assoc F.zero_add F.add_left_neg F.mul_assoc
    F.mul_comm F.one_mul F.left_distrib

variable {F : FieldData}

theorem det (x : SL2 F) : x.a*x.d - x.b*x.c = 1 := x.det_one

def mm (x y : SL2 F) : SL2 F :=
  ⟨x.a*y.a+x.b*y.c,x.a*y.b+x.b*y.d,x.c*y.a+x.d*y.c,x.c*y.b+x.d*y.d,by
    change (x.a*y.a+x.b*y.c)*(x.c*y.b+x.d*y.d) -
      (x.a*y.b+x.b*y.d)*(x.c*y.a+x.d*y.c) = 1
    linear_combination (y.a*y.d-y.b*y.c) * det x + det y⟩

def mi (x : SL2 F) : SL2 F :=
  ⟨x.d,-x.b,-x.c,x.a,by
    change x.d*x.a - -x.b * -x.c = 1
    linear_combination det x⟩

def uni (t : F.Carrier) : SL2 F :=
  ⟨1,t,0,1,by change (1 : F.Carrier)*1 - t*0 = 1; simp⟩

theorem extM {x y : SL2 F} (a : x.a = y.a) (b : x.b = y.b)
    (c : x.c = y.c) (d : x.d = y.d) : x = y := by
  cases x; cases y; congr

def mg (F : FieldData) : GroupData (SL2 F) where
  one := uni 0
  mul := mm
  inv := mi
  mul_assoc x y z := by apply extM <;> simp only [mm] <;> ring
  one_mul x := by apply extM <;> simp [mm,uni]
  mul_one x := by apply extM <;> simp [mm,uni]
  mul_left_inv x := by
    apply extM <;> simp only [mm,mi,uni]
    · linear_combination det x
    · ring
    · ring
    · linear_combination det x

theorem part4 : (∀ (F : FieldData),
      ∃ (G : GroupData (SL2 F)),
        (G.one.a = F.one ∧ G.one.b = F.zero ∧ G.one.c = F.zero ∧ G.one.d = F.one) ∧
        (∀ M N : SL2 F,
          (G.mul M N).a = F.add (F.mul M.a N.a) (F.mul M.b N.c) ∧
          (G.mul M N).b = F.add (F.mul M.a N.b) (F.mul M.b N.d) ∧
          (G.mul M N).c = F.add (F.mul M.c N.a) (F.mul M.d N.c) ∧
          (G.mul M N).d = F.add (F.mul M.c N.b) (F.mul M.d N.d)) ∧
        IsMaximalSubgroup G (sl2Borel F)) := by
  intro F
  let w : SL2 F := ⟨0,-1,1,0,by
    change (0 : F.Carrier)*0 - -1*1 = 1
    simp⟩
  refine ⟨mg F,⟨rfl,rfl,rfl,rfl⟩,fun _ _ => ⟨rfl,rfl,rfl,rfl⟩,
    ⟨rfl,?_,?_⟩,⟨w,Ne.symm F.zero_ne_one⟩,?_⟩
  · intro x y hx hy
    change x.c = 0 at hx
    change y.c = 0 at hy
    change x.c*y.a+x.d*y.c = 0
    simp [hx,hy]
  · intro x hx
    change x.c = 0 at hx
    change -x.c = 0
    simp [hx]
  · rintro K k l ⟨x,a,b⟩ y
    by_cases h : y.c = 0
    · exact l y h
    let t := (y.a*F.inv y.c - x.a*F.inv x.c)
    have e : sl2Borel F (mi (mm (uni t) x) |> fun z => mm z y) := by
      change -(0*x.a+1*x.c)*y.a+(1*x.a+t*x.c)*y.c = 0
      have p : x.c * F.inv x.c = 1 := F.mul_inv_cancel _ b
      have q : y.c * F.inv y.c = 1 := F.mul_inv_cancel _ h
      unfold t
      linear_combination y.a*x.c*q - x.a*y.c*p
    have r := k.2.1 _ _ (k.2.1 _ _ (l (uni t) rfl) a) (l _ e)
    exact (cancel (mg F) (mm (uni t) x) y) ▸ r
noncomputable section

def val (x : RawQ) : ℚ := x.1 / ((x.2 : ℚ) + 1)

theorem ve (x y : RawQ) : val x = val y ↔ rawQEq x y := by
  unfold val rawQEq
  rw [div_eq_div_iff (by positivity) (by positivity)]
  norm_cast

def ev : RatQ ≃ ℚ := Equiv.ofBijective
  (Quot.lift val (fun x y h => (ve x y).mpr h) : RatQ → ℚ) (by
    constructor
    · intro a b
      induction a using Quot.inductionOn
      induction b using Quot.inductionOn
      exact fun h => Quot.sound ((ve _ _).mp h)
    · intro q
      refine ⟨mkQ q.num (q.den - 1),?_⟩
      change (q.num : ℚ) / (((q.den - 1 : ℕ) : ℚ) + 1) = q
      rw [← Nat.cast_add_one,Nat.sub_add_cancel q.den_pos,Rat.num_div_den])

theorem evmk (a : ℤ) (d : ℕ) : ev (mkQ a d) = a / ((d : ℚ)+1) := rfl

theorem va (x y : RawQ) : val (rawQAdd x y) = val x + val y := by
  simp only [val,rawQAdd,Nat.cast_one,
    Nat.cast_sub (show 1 ≤ (x.2+1)*(y.2+1) by exact Nat.one_le_iff_ne_zero.mpr (by positivity))]
  push_cast
  field_simp; ring

theorem vn (x : RawQ) : val (rawQNeg x) = -val x := by
  simp [val,rawQNeg,neg_div]

theorem vs (m : ℤ) (x : RawQ) : val (rawQScale2 m x) = 2^m * val x := by
  cases m with
  | ofNat k =>
    simp [rawQScale2,val]
    ring
  | negSucc k =>
    simp only [val,rawQScale2,Nat.cast_one,
      Nat.cast_sub (show 1 ≤ (x.2+1)*2^(k+1) by exact Nat.one_le_iff_ne_zero.mpr (by positivity)),zpow_negSucc]
    push_cast
    field_simp; ring

theorem vb (x : RawQ) (n : ℕ) :
    rawQAbsLt x n ↔ |val x| < 1 / ((n : ℚ)+1) := by
  unfold val rawQAbsLt
  rw [abs_div,abs_of_pos (show (0 : ℚ) < x.2+1 by positivity),
    div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
  have e : (x.1.natAbs : ℚ) = |(x.1 : ℚ)| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [← e]
  norm_cast

abbrev P := RatQ × ℤ
def pt (a : ℚ) (m : ℤ) : P := (ev.symm a,m)

theorem rep (x : P) : pt (ev x.1) x.2 = x := by simp [pt]

theorem pe {a b : ℚ} {m n : ℤ} (h : a = b) (k : m = n) : pt a m = pt b n := by
  rw [h,k]

def ag : GroupData P where
  one := pt 0 0
  mul x y := pt (ev x.1 + 2^x.2 * ev y.1) (x.2+y.2)
  inv x := pt (-(2^(-x.2) * ev x.1)) (-x.2)
  mul_assoc x y z := by
    apply pe
    · simp only [pt,Equiv.apply_symm_apply,zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
      ring
    · exact add_assoc _ _ _
  one_mul x := by simp [pt]
  mul_one x := by simp [pt]
  mul_left_inv x := by simp [pt]

def sl (U : P → Prop) (m : ℤ) : Set ℚ := {a | U (pt a m)}

def tg : TopGroupData P where
  toGroupData := ag
  IsOpen U := ∀ m, _root_.IsOpen (sl U m)
  isOpen_univ _ := isOpen_univ
  isOpen_inter _ _ h k m := (h m).inter (k m)
  isOpen_sUnion S h m := by
    change _root_.IsOpen {a : ℚ | ∃ U, S U ∧ U (pt a m)}
    simp only [Set.ofPred_exists,Set.ofPred_and]
    apply isOpen_iUnion
    intro U
    by_cases e : S U
    · simpa only [sl,e,Set.ofPred_true,Set.univ_inter] using h U e m
    · simp [e]
  continuous_mul U o x y h := by
    let f := fun z : ℚ × ℚ => z.1 + (2 : ℚ)^x.2 * z.2
    have c : Continuous f := by unfold f; fun_prop
    have op := (o (x.2+y.2)).preimage c
    obtain ⟨V,W,v,w,a,b,t⟩ := isOpen_prod_iff.mp op (ev x.1) (ev y.1) h
    refine ⟨fun z => z.2 = x.2 ∧ ev z.1 ∈ V,fun z => z.2 = y.2 ∧ ev z.1 ∈ W,
      ?_,?_,⟨rfl,a⟩,⟨rfl,b⟩,?_⟩
    · intro m
      by_cases e : m = x.2 <;> simp [sl,pt,e,v]
    · intro m
      by_cases e : m = y.2 <;> simp [sl,pt,e,w]
    · rintro i j ⟨u,l⟩ ⟨r,s⟩
      change U (pt (ev i.1 + 2^i.2 * ev j.1) (i.2+j.2))
      rw [u,r]
      exact t (show (ev i.1,ev j.1) ∈ V ×ˢ W from ⟨l,s⟩)
  continuous_inv U o m := by
    have c : Continuous (fun z : ℚ => -(2^(-m)*z)) := by fun_prop
    simpa [sl,ag,pt,Set.preimage] using (o (-m)).preimage c

theorem ballQ (x y r : ℚ) :
    y ∈ Metric.ball x (r : ℝ) ↔ |y-x| < r := by
  rw [Metric.mem_ball,Rat.dist_eq]
  norm_cast

theorem small {S : Set ℚ} (o : _root_.IsOpen S) {x : ℚ} (a : x ∈ S) :
    ∃ n : ℕ, ∀ y : ℚ, |y-x| < 1 / ((n : ℚ)+1) → y ∈ S := by
  obtain ⟨r,h,t⟩ := Metric.isOpen_iff.mp o x a
  obtain ⟨n,e⟩ := exists_nat_one_div_lt h
  refine ⟨n,fun y l => t ?_⟩
  apply Metric.ball_subset_ball (show ((1 / ((n : ℚ)+1) : ℚ) : ℝ) ≤ r by
    push_cast; exact e.le)
  exact (ballQ _ _ _).mpr l

theorem rawpt (x : RawQ) (m : ℤ) : pt (val x) m = (Quot.mk rawQEq x,m) := by
  exact rep (Quot.mk rawQEq x,m)

theorem opens (U : P → Prop) :
    tg.IsOpen U ↔
      ∀ x : RawQ, ∀ m : Int, U (Quot.mk rawQEq x, m) →
        ∃ n : Nat, ∀ y : RawQ,
          rawQAbsLt (rawQAdd y (rawQNeg x)) n → U (Quot.mk rawQEq y, m) := by
  simp only [vb,va,vn,← sub_eq_add_neg]
  constructor
  · intro o x m a
    erw [← rawpt] at a
    obtain ⟨n,t⟩ := small (o m) (x := val x) a
    refine ⟨n,fun y => ?_⟩
    erw [← rawpt]
    exact t (val y)
  · intro h m
    apply Metric.isOpen_iff.mpr
    have sur (q : ℚ) : ∃ x, val x = q := by
      obtain ⟨z,rfl⟩ := ev.surjective q
      induction z using Quot.inductionOn with
      | _ x => exact ⟨x,rfl⟩
    intro q a
    obtain ⟨x,rfl⟩ := sur q
    change U (pt (val x) m) at a
    rw [rawpt] at a
    obtain ⟨n,t⟩ := h x m a
    refine ⟨((1 / ((n : ℚ)+1) : ℚ) : ℝ),by positivity,?_⟩
    intro z b
    obtain ⟨y,rfl⟩ := sur z
    change U (pt (val y) m)
    rw [rawpt]
    exact t y ((ballQ _ _ _).mp b)

def ZH (x : P) := x.1 = mkQ 0 0

theorem zh (x : P) : ZH x ↔ ev x.1 = 0 := by
  unfold ZH
  rw [← ev.injective.eq_iff,evmk]
  simp

theorem pm (x y : ℚ) (m n : ℤ) :
    ag.mul (pt x m) (pt y n) = pt (x + 2^m*y) (m+n) := by simp [ag,pt]

theorem denseK (K : P → Prop) (s : IsSubgroup ag K)
    (l : ∀ x, ZH x → K x) (e : ∃ x, K x ∧ ¬ ZH x) : IsDense tg K := by
  have zero (m) : K (pt 0 m) := l _ ((zh _).mpr (by simp [pt]))
  have shift (x m n) (h : K (pt x m)) : K (pt x n) := by
    simpa [pm] using s.2.1 _ _ h (zero (n-m))
  have neg (x) (h : K (pt x 0)) : K (pt (-x) 0) := by
    simpa [ag,pt] using s.2.2 _ h
  obtain ⟨z,hz,nz⟩ := e
  have a := shift (ev z.1) z.2 0 (by rwa [rep])
  have b : ev z.1 ≠ 0 := mt (zh z).mpr nz
  obtain ⟨u,hu,ku⟩ : ∃ u : ℚ, 0 < u ∧ K (pt u 0) := by
    rcases lt_or_gt_of_ne b with h|h
    · exact ⟨_,neg_pos.mpr h,neg _ a⟩
    · exact ⟨_,h,a⟩
  intro x U o hx
  obtain ⟨n,t⟩ := small (o x.2) (x := ev x.1) (by change U _; rwa [rep])
  let r : ℚ := 1 / ((n : ℚ)+1)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (u/r) (by norm_num : (1 : ℚ) < 2)
  let d := u / 2^k
  have hd : 0 < d := by unfold d; positivity
  have dr : d < r := (div_lt_iff₀ (by positivity)).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ hr).mp hk)
  have kd : K (pt d 0) := by
    have f := s.2.1 _ _ (zero (-(k : ℤ))) ku
    rw [pm,zero_add,zpow_neg,zpow_natCast,← div_eq_inv_mul] at f
    exact shift _ _ _ f
  have kn (i : ℕ) : K (pt (i*d) 0) := by
    induction i with
    | zero => simpa using zero 0
    | succ i ih => simpa [pm,add_mul] using s.2.1 _ _ ih kd
  have ki (i : ℤ) : K (pt (i*d) 0) := by
    cases i with
    | ofNat i => exact kn i
    | negSucc i => simpa [neg_mul,add_mul,add_comm] using neg _ (kn (i+1))
  let j := ⌊ev x.1 / d⌋
  have jl : (j : ℚ)*d ≤ ev x.1 := (le_div_iff₀ hd).mp (Int.floor_le _)
  have ju : ev x.1 < ((j : ℚ)+1)*d := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one _)
  refine ⟨_,t (j*d) ?_,shift _ _ _ (ki j)⟩
  change _ < r
  rw [abs_lt]
  constructor <;> linarith

def D (q : ℚ) := ∃ (a : ℤ) (k : ℕ), q = a / (2 : ℚ)^k

theorem dy (q : RatQ) : IsDyadic q ↔ D (ev q) := by
  unfold IsDyadic D
  apply exists_congr
  intro a
  apply exists_congr
  intro k
  rw [← ev.injective.eq_iff,evmk,← Nat.cast_add_one,
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity))]
  push_cast
  rfl

theorem dadd {x y} (a : D x) (b : D y) : D (x+y) := by
  obtain ⟨i,k,rfl⟩ := a
  obtain ⟨j,l,rfl⟩ := b
  refine ⟨i*2^l+j*2^k,k+l,?_⟩
  push_cast
  rw [pow_add]
  field_simp

theorem dscale (m : ℤ) {x} (a : D x) : D (2^m*x) := by
  obtain ⟨i,k,rfl⟩ := a
  cases m with
  | ofNat l =>
    refine ⟨2^l*i,k,?_⟩
    simp [mul_div_assoc]
  | negSucc l =>
    refine ⟨i,k+(l+1),?_⟩
    rw [zpow_negSucc,pow_add _ k]
    field_simp

theorem dthird : ¬ D (1/3) := by
  rintro ⟨i,k,h⟩
  rw [div_eq_div_iff (by norm_num) (by positivity),one_mul,mul_comm] at h
  have e : (2 : ℤ)^k = 3*i := by exact_mod_cast h
  have f := Int.prime_three.dvd_of_dvd_pow (show (3 : ℤ) ∣ 2^k from ⟨i,e⟩)
  norm_num at f

theorem zmax : IsMaximalClosedSubgroup tg ZH := by
  refine ⟨⟨?_,?_,?_⟩,?_,⟨pt 1 0,by simp [zh,pt]⟩,?_⟩
  · simp [zh,tg,ag,pt]
  · intro x y a b
    rw [zh] at a b ⊢
    simp [tg,ag,pt,a,b]
  · intro x a
    rw [zh] at a ⊢
    simp [tg,ag,pt,a]
  · intro x hx
    by_contra h
    have o : tg.IsOpen (fun y => ¬ ZH y) := by
      intro m
      simpa [sl,zh,pt,Set.compl_def] using
        (isClosed_singleton (X := ℚ) (x := 0)).isOpen_compl
    obtain ⟨y,a,b⟩ := hx _ o h
    exact a b
  · intro K s c l e x
    exact c x (denseK K s l e x)

theorem dsub : IsSubgroup ag (fun x => IsDyadic x.1) := by
  refine ⟨?_,?_,?_⟩
  · apply (dy _).mpr
    exact ⟨0,0,by simp [ag,pt]⟩
  · intro x y a b
    rw [dy] at a b ⊢
    simpa [ag,pt] using dadd a (dscale x.2 b)
  · intro x a
    rw [dy] at a ⊢
    obtain ⟨i,k,h⟩ := dscale (-x.2) a
    exact ⟨-i,k,by simp only [ag,pt,Equiv.apply_symm_apply,h,Int.cast_neg,neg_div]⟩

theorem part5 : (∃ (G : TopGroupData (RatQ × Int)),
      G.one = (mkQ 0 0, 0) ∧
      (∀ x y : RawQ, ∀ m n : Int,
        G.mul (Quot.mk rawQEq x, m) (Quot.mk rawQEq y, n) =
          (Quot.mk rawQEq (rawQAdd x (rawQScale2 m y)), m + n)) ∧
      (∀ x : RawQ, ∀ m : Int,
        G.inv (Quot.mk rawQEq x, m) =
          (Quot.mk rawQEq (rawQNeg (rawQScale2 (-m) x)), -m)) ∧
      (∀ U : (RatQ × Int) → Prop,
        G.IsOpen U ↔
          ∀ x : RawQ, ∀ m : Int, U (Quot.mk rawQEq x, m) →
            ∃ n : Nat, ∀ y : RawQ,
              rawQAbsLt (rawQAdd y (rawQNeg x)) n → U (Quot.mk rawQEq y, m)) ∧
      IsMaximalClosedSubgroup G (fun p => p.1 = mkQ 0 0) ∧
      ¬ IsMaximalSubgroup G.toGroupData (fun p => p.1 = mkQ 0 0) ∧
      IsSubgroup G.toGroupData (fun p => IsDyadic p.1) ∧
      IsDense G (fun p => IsDyadic p.1) ∧
      (∀ p : RatQ × Int, p.1 = mkQ 0 0 → IsDyadic p.1) ∧
      (∃ p : RatQ × Int, IsDyadic p.1 ∧ p.1 ≠ mkQ 0 0) ∧
      (∃ p : RatQ × Int, ¬ IsDyadic p.1)) := by
  have l : ∀ x : P, ZH x → IsDyadic x.1 := by
    intro x h
    exact (dy _).mpr ⟨0,0,by simp [(zh x).mp h]⟩
  have e : ∃ x : P, IsDyadic x.1 ∧ ¬ ZH x :=
    ⟨pt 1 0,(dy _).mpr ⟨1,0,by simp [pt]⟩,by simp [zh,pt]⟩
  have n : ¬ IsDyadic (pt (1/3) 0).1 := by simpa [dy,pt] using dthird
  refine ⟨tg,?_,?_,?_,opens,zmax,fun m => n (m.2.2 _ dsub l e _),dsub,
    denseK _ dsub l e,l,e,_,n⟩
  · change pt 0 0 = (mkQ 0 0,0)
    refine Prod.ext ?_ rfl
    apply ev.injective
    simp [pt,evmk]
  · intro x y m n
    change pt (val x + 2^m * val y) (m+n) = _
    erw [← rawpt,va,vs]
  · intro x m
    change pt (-(2^(-m)*val x)) (-m) = _
    erw [← rawpt,vn,vs]

end

end OMA.Aux_mo_65360

open OMA.Aux_mo_65360

theorem OMA.solution : type_of% @OMA.S_mo_65360.main := by
  exact ⟨part0, part1, part2, part3, part4, part5⟩

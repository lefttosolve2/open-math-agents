import OMAStatements.S_mo_321546
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Logic.Equiv.Defs
import Mathlib.Order.Monotone.Basic

open OMA.S_mo_321546

namespace OMA.P_mo_321546

theorem transAdd (D : SeqDirSys) (i d : Nat) (h : i ≤ i + d) (x : D.obj i) :
    trans D i (i + d) h x = iterStep D i d x := by
  have castIter (n : Nat) (e : i + n = i + d) :
      (e ▸ iterStep D i n x) = iterStep D i d x := by
    have hn : n = d := Nat.add_left_cancel e
    subst n
    rfl
  exact castIter _ _

theorem self (D : SeqDirSys) (i : Nat) (x : D.obj i) :
    trans D i i (Nat.le_refl i) x = x :=
  transAdd D i 0 (Nat.le_refl i) x

theorem advance (D : SeqDirSys) {i j : Nat} (h : i ≤ j) (x : D.obj i) :
    trans D i (j + 1) (Nat.le_succ_of_le h) x = D.step j (trans D i j h x) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  exact (transAdd D i (d + 1) (Nat.le_succ_of_le h) x).trans
    (congrArg (D.step (i + d)) (transAdd D i d h x).symm)

theorem compose (D : SeqDirSys) {i j k : Nat} (h : i ≤ j) (h' : j ≤ k) (x : D.obj i) :
    trans D j k h' (trans D i j h x) = trans D i k (h.trans h') x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h'
  induction d with
  | zero => exact self D j _
  | succ d ih =>
    have hd : j ≤ j + d := Nat.le_add_right j d
    exact (advance D hd _).trans
      ((congrArg (D.step (j + d)) (ih hd)).trans (advance D (h.trans hd) x).symm)

def stages (D : SeqDirSys) : Setoid (Sigma D.obj) where
  r := ColimRel D
  iseqv := ⟨fun a => ⟨a.1, le_rfl, le_rfl, rfl⟩,
    fun ⟨k, ha, hb, e⟩ => ⟨k, hb, ha, e.symm⟩, by
      intro a b c ⟨k, ha, hb, e⟩ ⟨l, hb', hc, e'⟩
      refine ⟨max k l, ha.trans (le_max_left ..), hc.trans (le_max_right ..), ?_⟩
      rw [← compose D ha (le_max_left k l), e, compose D hb,
        ← compose D hb' (le_max_right k l), e', compose D hc]⟩

theorem atStage (D : SeqDirSys) {i j : Nat} (h : i ≤ j) (x : D.obj i) :
    colimIn D i x = colimIn D j (trans D i j h x) :=
  Quot.sound (show ColimRel D ⟨i, x⟩ ⟨j, trans D i j h x⟩ from
    ⟨j, h, le_rfl, (self D j _).symm⟩)

theorem subTrans (D : SeqDirSys) (φ : CofinalSeq) {i j : Nat} (h : i ≤ j) (x : D.obj (φ.fn i)) :
    trans (subDirSys D φ) i j h x = trans D (φ.fn i) (φ.fn j) (monotone_nat_of_le_succ φ.mono h) x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact (self (subDirSys D φ) i x).trans (self D (φ.fn i) x).symm
  | succ d ih =>
    have hd : i ≤ i + d := Nat.le_add_right i d
    exact (advance (subDirSys D φ) hd x).trans
      ((congrArg ((subDirSys D φ).step (i + d)) (ih hd)).trans
        (compose D (monotone_nat_of_le_succ φ.mono hd) (φ.mono (i + d)) x))

theorem cofinal (D : SeqDirSys) (φ : CofinalSeq) :
    ∃ f : Colim (subDirSys D φ) ≃ Colim D,
      ∀ j x, f (colimIn (subDirSys D φ) j x) = colimIn D (φ.fn j) x := by
  let E := subDirSys D φ
  let f : Colim E → Colim D := Quot.lift (fun a : Sigma E.obj => colimIn D (φ.fn a.1) a.2) (by
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, hi, hj, e⟩
    exact Quot.sound ⟨φ.fn k, monotone_nat_of_le_succ φ.mono hi,
      monotone_nat_of_le_succ φ.mono hj, (subTrans D φ hi x).symm.trans (e.trans (subTrans D φ hj y))⟩)
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, fun _ _ => rfl⟩
  · rintro ⟨⟨i, x⟩⟩ ⟨⟨j, y⟩⟩ e
    obtain ⟨k, hi, hj, he⟩ := @Quotient.exact _ (stages D) ⟨φ.fn i, x⟩ ⟨φ.fn j, y⟩ e
    let l := max (max i j) (φ.cofinalIdx k)
    have hk : k ≤ φ.fn l := (φ.cofinal_le k).trans
      (monotone_nat_of_le_succ φ.mono (le_max_right (max i j) (φ.cofinalIdx k)))
    apply Quot.sound
    have hil : i ≤ l := (le_max_left i j).trans (le_max_left ..)
    have hjl : j ≤ l := (le_max_right i j).trans (le_max_left ..)
    exact ⟨l, hil, hjl, (subTrans D φ hil x).trans
      ((compose D hi hk x).symm.trans ((congrArg (trans D k (φ.fn l) hk) he).trans
        ((compose D hj hk y).trans (subTrans D φ hjl y).symm)))⟩
  · rintro ⟨⟨i, x⟩⟩
    exact ⟨colimIn E (φ.cofinalIdx i) (trans D i _ (φ.cofinal_le i) x),
      (atStage D (φ.cofinal_le i) x).symm⟩

theorem constTrans {M : Type} (ab : AbGrp M) (p : Nat) {i j : Nat} (h : i ≤ j) (x : M) :
    trans (mulPDirSys ab p) i j h x = iterFn (nsmul ab p) (j - i) x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have he : ∀ n, iterStep (mulPDirSys ab p) i n x = iterFn (nsmul ab p) n x := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (nsmul ab p) ih
  exact (transAdd (mulPDirSys ab p) i d h x).trans
    ((he d).trans (congrArg (fun n => iterFn (nsmul ab p) n x) (Nat.add_sub_cancel_left i d).symm))

theorem collapse {M : Type} (ab : AbGrp M) (p : Nat) (h : ∀ m, nsmul ab p m = ab.zero) :
    ∀ x y : Colim (mulPDirSys ab p), x = y := by
  rintro ⟨⟨i, x⟩⟩ ⟨⟨j, y⟩⟩
  let k := max i j
  have hi : i ≤ k := le_max_left ..
  have hj : j ≤ k := le_max_right ..
  exact Quot.sound ⟨k + 1, Nat.le_succ_of_le hi, Nat.le_succ_of_le hj,
    (advance _ hi x).trans ((h _).trans ((h _).symm.trans (advance _ hj y).symm))⟩

theorem localize {M : Type} (ab : AbGrp M) (p : Nat)
    (hin : Function.Injective (nsmul ab p)) :
    (∀ a b, colimIn (mulPDirSys ab p) 0 a = colimIn (mulPDirSys ab p) 0 b → a = b) ∧
    (∃ f : Colim (mulPDirSys ab p) → Colim (mulPDirSys ab p),
      (∀ i m, f (colimIn (mulPDirSys ab p) i m) = colimIn (mulPDirSys ab p) i (nsmul ab p m)) ∧
      Function.Injective f ∧ Function.Surjective f ∧ (∀ z, ∃ k m, iterFn f k z = colimIn (mulPDirSys ab p) 0 m)) := by
  let D := mulPDirSys ab p
  let s := nsmul ab p
  have comm : ∀ d x, iterFn s d (s x) = s (iterFn s d x) := by
    intro d x
    induction d with
    | zero => rfl
    | succ d ih => exact congrArg s ih
  have inj : ∀ d, Function.Injective (iterFn s d) := by
    intro d
    induction d with
    | zero => exact fun {_ _} h => h
    | succ d ih => exact fun {_ _} h => ih (hin h)
  let f : Colim D → Colim D := Quot.lift (fun a : Sigma D.obj => colimIn D a.1 (s a.2)) (by
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, hi, hj, e⟩
    apply Quot.sound
    refine ⟨k, hi, hj, ?_⟩
    change trans D i k hi (s x) = trans D j k hj (s y)
    have he := (constTrans ab p hi x).symm.trans (e.trans (constTrans ab p hj y))
    exact (constTrans ab p hi (s x)).trans
      ((comm _ _).trans ((congrArg s he).trans
        ((comm _ _).symm.trans (constTrans ab p hj (s y)).symm))))
  refine ⟨?_, f, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro a b h
    obtain ⟨k, ha, hb, e⟩ := @Quotient.exact _ (stages D) ⟨0, a⟩ ⟨0, b⟩ h
    apply inj (k - 0)
    exact (constTrans ab p ha a).symm.trans (e.trans (constTrans ab p hb b))
  · rintro ⟨⟨i, x⟩⟩ ⟨⟨j, y⟩⟩ h
    obtain ⟨k, hi, hj, e⟩ := @Quotient.exact _ (stages D) ⟨i, s x⟩ ⟨j, s y⟩ h
    apply Quot.sound
    refine ⟨k, hi, hj, ?_⟩
    change trans D i k hi x = trans D j k hj y
    have he := (constTrans ab p hi (s x)).symm.trans (e.trans (constTrans ab p hj (s y)))
    exact (constTrans ab p hi x).trans
      ((hin ((comm _ _).symm.trans (he.trans (comm _ _)))).trans (constTrans ab p hj y).symm)
  · rintro ⟨⟨i, x⟩⟩
    refine ⟨colimIn D (i + 1) x, ?_⟩
    change colimIn D (i + 1) (s x) = colimIn D i x
    have he := (advance D (Nat.le_refl i) x).trans
      (congrArg (D.step i) (self D i x))
    exact (congrArg (colimIn D (i + 1)) he).symm.trans (atStage D (Nat.le_succ i) x).symm
  · rintro ⟨⟨i, x⟩⟩
    refine ⟨i, x, ?_⟩
    have eval : ∀ d y, iterFn f d (colimIn D i y) = colimIn D i (iterFn s d y) := by
      intro d y
      induction d with
      | zero => rfl
      | succ d ih => exact (congrArg f ih).trans rfl
    change iterFn f i (colimIn D i x) = colimIn D 0 x
    rw [eval, atStage D (Nat.zero_le i) x]
    have he := constTrans ab p (Nat.zero_le i) x
    rw [Nat.sub_zero] at he
    exact congrArg (colimIn D i) he.symm

theorem fixedMap {G M N : Type} {gG : Grp G} {mM : GMod gG M} {mN : GMod gG N}
    {S : NormalDescSystem gG} (f : GModHom mM mN) {x : M} (h : IsSmooth mM S x) :
    IsSmooth mN S (f.toFun x) := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, fun g hg => (f.map_act g x).symm.trans (congrArg f.toFun (hi g hg))⟩

theorem intScalar (p : Nat) (x : Int) : nsmul intAb p x = (p : Int) * x := by
  induction p with
  | zero => simp [nsmul, intAb]
  | succ p ih =>
    change nsmul intAb p x + x = ((p + 1 : Nat) : Int) * x
    rw [ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

theorem modScalar (p : Nat) (hp : 0 < p) (x : Fin p) (n : Nat) :
    (nsmul (finModAb p hp) n x).val = (n * x.val) % p := by
  induction n with
  | zero => simp [nsmul, finModAb]
  | succ n ih =>
    change (((nsmul (finModAb p hp) n x).val + x.val) % p) = _
    rw [ih, Nat.mod_add_mod, Nat.succ_mul]

end OMA.P_mo_321546

open OMA.P_mo_321546

theorem OMA.solution : type_of% @OMA.S_mo_321546.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro G M gG mM S
    refine ⟨⟨⟨0, fun g _ => mM.act_zero g⟩, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rintro x y ⟨i, hi⟩ ⟨j, hj⟩
      have desc (g : G) : Antitone (fun n => S.mem n g) :=
        antitone_nat_of_succ_le (fun n => S.desc n)
      exact ⟨max i j, fun g hg => by rw [mM.act_add, hi g (desc g (le_max_left ..) hg),
        hj g (desc g (le_max_right ..) hg)]⟩
    · rintro x ⟨i, hi⟩
      exact ⟨i, fun g hg => by rw [mM.act_neg, hi g hg]⟩
    · rintro g x ⟨i, hi⟩
      refine ⟨i, fun h hh => ?_⟩
      have e : gG.mul g (gG.mul (gG.mul (gG.inv g) h) (gG.inv (gG.inv g))) = gG.mul h g := by
        have invInv : gG.inv (gG.inv g) = g := calc
          _ = gG.mul (gG.mul g (gG.inv g)) (gG.inv (gG.inv g)) := by rw [gG.mul_inv, gG.one_mul]
          _ = g := by rw [gG.mul_assoc, gG.mul_inv, gG.mul_one]
        rw [invInv, ← gG.mul_assoc, ← gG.mul_assoc, gG.mul_inv, gG.one_mul]
      rw [← mM.act_mul, ← e, mM.act_mul, hi _ (S.normal i (gG.inv g) hh)]
    · exact fun N mN f h n => fixedMap f (h n)
    · intro A B C mA mB mC f g hf hex
      have lift a : IsSmooth mB S (f.toFun a) → IsSmooth mA S a := by
        rintro ⟨i, hi⟩
        exact ⟨i, fun h hh => hf _ _ ((f.map_act h a).trans (hi h hh))⟩
      refine ⟨fun a => ⟨fixedMap f, lift a⟩, fun b hb => ⟨?_, ?_⟩⟩
      · intro h
        obtain ⟨a, rfl⟩ := (hex b).mp h
        exact ⟨a, lift a hb, rfl⟩
      · rintro ⟨a, _, e⟩
        exact (hex b).mpr ⟨a, e⟩
  · intro G M gG mM S T h m
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨j, hj⟩ := h.1 i
      exact ⟨j, fun g hg => hi g (hj g hg)⟩
    · rintro ⟨j, hj⟩
      obtain ⟨i, hi⟩ := h.2 j
      exact ⟨i, fun g hg => hj g (hi g hg)⟩
  · intro D φ
    obtain ⟨e, he⟩ := cofinal D φ
    exact ⟨e, e.symm, he, e.apply_symm_apply, e.symm_apply_apply⟩
  · intro M ab p f
    change f.toFun ((p : Int) * 1) = nsmul ab p (f.toFun 1)
    rw [Int.mul_one]
    induction p with
    | zero =>
      have h := congrArg (ab.add (ab.neg (f.toFun 0))) (f.map_add 0 0)
      rw [Int.zero_add, ← ab.add_assoc, ab.add_comm (ab.neg _), ab.add_neg, ab.zero_add] at h
      exact h.symm
    | succ p ih =>
      rw [Int.natCast_succ, f.map_add, ih]
      rfl
  · exact fun M => collapse
  · intro M ab p hin
    exact localize ab p (fun {_ _} h => hin _ _ h)
  · intro p hp
    have hin : Function.Injective (nsmul intAb p) := by
      intro a b e
      rw [intScalar, intScalar] at e
      exact mul_left_cancel₀ (by omega : (p : Int) ≠ 0) e
    have hi := (localize intAb p hin).1
    refine ⟨hi, fun h => Int.one_ne_zero (hi _ _ h), collapse _ p (fun x => Fin.ext ?_)⟩
    rw [modScalar, Nat.mul_mod_right]
    rfl

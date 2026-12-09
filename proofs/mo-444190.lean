import OMAStatements.S_mo_444190
import Mathlib

open OMA.S_mo_444190

namespace OMA.P_mo_444190

variable {K : CommRingData} (A : AlgData K)

lemma mapSum (g : A.A → A.A) (hz : g A.zero = A.zero)
    (ha : ∀ x y, g (A.add x y) = A.add (g x) (g y)) {n : Nat} (f : Fin n → A.A) :
    g (finSum A.zero A.add f) = finSum A.zero A.add (fun k => g (f k)) := by
  induction n with
  | zero => exact hz
  | succ n ih => simp only [finSum, ha, ih]

lemma sumAdd {n : Nat} (f g : Fin n → A.A) :
    finSum A.zero A.add (fun k => A.add (f k) (g k)) =
    A.add (finSum A.zero A.add f) (finSum A.zero A.add g) := by
  induction n with
  | zero => simp [finSum, A.zero_add]
  | succ n ih =>
    simp only [finSum, ih]
    simp only [A.add_assoc]
    congr 1
    rw [← A.add_assoc, A.add_comm (g ⟨0, Nat.zero_lt_succ _⟩), A.add_assoc]

lemma sumZero (n : Nat) : finSum A.zero A.add (fun _ : Fin n => A.zero) = A.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSum, ih, A.zero_add]

lemma swapSum {n m : Nat} (f : Fin n → Fin m → A.A) :
    finSum A.zero A.add (fun a => finSum A.zero A.add (f a)) =
    finSum A.zero A.add (fun b => finSum A.zero A.add (fun a => f a b)) := by
  induction n with
  | zero => simp [finSum, sumZero]
  | succ n ih => simp only [finSum, ih, sumAdd]

lemma revRev {n i : Nat} (I : Fin i → Fin n) : finRev (finRev I) = I := by
  funext k
  unfold finRev
  congr 1
  apply Fin.ext
  simp
  omega

lemma consEval {n i : Nat} (r : Fin n) (I : Fin i → Fin n) (k : Fin (i+1)) :
    finCons r I k = if h : k.val = 0 then r else I ⟨k.val-1, by omega⟩ := by
  obtain ⟨_ | k, hk⟩ := k <;> simp [finCons]

lemma revSnoc {n i : Nat} (J : Fin i → Fin n) (r : Fin n) :
    finRev (finSnoc J r) = finCons r (finRev J) := by
  funext k
  simp only [finRev, finSnoc, consEval]
  split_ifs <;> first | omega | rfl | (congr 1; apply Fin.ext; simp; omega)

lemma revSplice {n i j : Nat} (h : j+2 ≤ i) (p : Fin j → Fin n)
    (s : Fin (i-j-2) → Fin n) (a b : Fin n) :
    finRev (splice2 j h p a b s) =
    splice2 (i-j-2) (by omega) (finRev s) b a
      (fun k => p ⟨j-1-k.val, by omega⟩) := by
  funext k
  simp only [finRev, splice2]
  split_ifs <;> first | omega | rfl | (congr 1; apply Fin.ext; simp; omega)

lemma consSplice {n i j : Nat} (h : j+2 ≤ i) (r a b : Fin n)
    (p : Fin j → Fin n) (s : Fin (i-j-2) → Fin n) :
    finCons r (splice2 j h p a b s) =
    splice2 (j+1) (by omega) (finCons r p) a b (fun k => s ⟨k.val, by omega⟩) := by
  funext k
  simp only [splice2, consEval]
  split_ifs <;> first | omega | rfl | (congr 1; apply Fin.ext; simp; omega)

lemma consCons {n i : Nat} (a b : Fin n) (I : Fin i → Fin n) :
    finCons a (finCons b I) =
    splice2 0 (by omega) (fun k => Fin.elim0 k) a b (fun k => I ⟨k.val, by omega⟩) := by
  funext k
  simp only [splice2, consEval]
  split_ifs <;> first | omega | rfl | (congr 1; apply Fin.ext; simp; omega)

lemma intertwine {n i : Nat} (x : Fin n → A.A) (T : TensorTerm A n (i+1)) :
    phiMap A n i (diff1 A x T) = diff2 A x (phiMap A n (i+1) T) := by
  funext J
  simp [phiMap, diff1, diff2, revSnoc]

lemma correspondence {n i : Nat} (Q : (Fin n → Fin n → K.R) → Prop)
    (T : TensorTerm A n i) : InKoszul1 A Q i T ↔ InKoszul2 A Q i (phiMap A n i T) := by
  constructor
  · intro H j hj p s w hw
    simp only [phiMap, revSplice]
    rw [swapSum A]
    exact H (i-j-2) (by omega) (finRev s) (fun k => p ⟨j-1-k.val, by omega⟩) w hw
  · intro H j hj p s w hw
    have E := H (i-j-2) (by omega) (finRev s) (fun k => p ⟨j-1-k.val, by omega⟩) w hw
    rw [swapSum A] at E
    simp only [phiMap] at E
    have eq (a b : Fin n) : finRev (splice2 (i-j-2) (by omega) (finRev s) b a
      (fun k => p ⟨j-1-k.val, by omega⟩)) = splice2 j hj p a b s := by
      rw [← revSplice hj p s, revRev]
    simpa only [eq] using E

lemma closed {n i : Nat} (x : Fin n → A.A) (Q : (Fin n → Fin n → K.R) → Prop)
    (T : TensorTerm A n (i+1)) (H : InKoszul1 A Q (i+1) T) :
    InKoszul1 A Q i (diff1 A x T) := by
  intro j hj p s w hw
  simp only [diff1]
  simp_rw [mapSum A _ (A.smul_zero _) (A.smul_add _), ← A.smul_mul_left]
  conv =>
    lhs
    arg 3
    ext a
    rw [swapSum A]
  rw [swapSum A]
  have E (r : Fin n) : finSum A.zero A.add (fun a =>
      finSum A.zero A.add (fun b => A.mul (A.smul (w b a)
        (T (finCons r (splice2 j hj p a b s)))) (x r))) = A.zero := by
    have he := congrArg (fun z => A.mul z (x r))
      (H (j+1) (by omega) (finCons r p) (fun k => s ⟨k.val, by omega⟩) w hw)
    simp only [mapSum A (fun z => A.mul z (x r)) (A.zero_mul (x r)) (fun a b => A.right_distrib a b (x r)), A.zero_mul] at he
    simpa only [consSplice] using he
  simp only [E, sumZero]

lemma square {n i : Nat} (x : Fin n → A.A) (Q : (Fin n → Fin n → K.R) → Prop)
    (V : VanishesOnRel A x Q) (T : TensorTerm A n (i+2)) (H : InKoszul1 A Q (i+2) T) :
    diff1 A x (diff1 A x T) = fun _ => A.zero := by
  funext I
  simp only [diff1]
  simp_rw [mapSum A (fun z => A.mul z _) (A.zero_mul _) (A.right_distrib · · _), A.mul_assoc]
  rw [swapSum A]
  apply V
  intro w hw
  simp_rw [consCons]
  exact H 0 (by omega) (fun k => Fin.elim0 k) (fun k => I ⟨k.val, by omega⟩) w hw

abbrev intK : CommRingData where
  R := Int
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  add_left_neg := neg_add_cancel
  add_comm := add_comm
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  mul_comm := mul_comm
  left_distrib := mul_add
  right_distrib := add_mul

abbrev intA : AlgData intK where
  A := Int
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  smul := fun r a => (r : Int) * a
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  add_left_neg := neg_add_cancel
  add_comm := add_comm
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  left_distrib := mul_add
  right_distrib := add_mul
  mul_zero := mul_zero
  zero_mul := zero_mul
  smul_zero := mul_zero
  smul_add := mul_add
  smul_mul_left := mul_assoc
  smul_mul_right := fun r a b => by change a * (r * b) = r * (a * b); ring

def xval (k : Fin 2) : intA.A := if k = 0 then 1 else 0
def wval (a b : Fin 2) : intK.R := if a = 0 ∧ b = 0 then 1 else 0
def tval (I : Fin 2 → Fin 2) : intA.A := if I 0 = 0 ∧ I 1 = 1 then 1 else 0

lemma Vint : VanishesOnRel intA xval (fun w => w = wval) := by
  intro M h
  have E := h wval rfl
  simp [finSum, intA, intK, wval] at E
  simpa [finSum, xval, intA, intK] using E

lemma Hint : InKoszul1 intA (fun w => w = wval) 2 tval := by
  intro j hj p s w hw
  have : j = 0 := by omega
  subst j
  subst w
  simp [finSum, intA, intK, wval, tval, splice2]

end OMA.P_mo_444190

open OMA.P_mo_444190

theorem OMA.solution : type_of% @OMA.S_mo_444190.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K A n x
    refine ⟨?_, fun i T => intertwine A x T, ?_, ?_⟩
    · intro i
      refine ⟨⟨phiMap A n i, phiMap A n i, ?_, ?_⟩, fun _ => rfl, fun _ _ => rfl⟩ <;>
        intro T <;> funext J <;> simp [phiMap, revRev]
    all_goals
      intro i a T
      funext J
      simp only [diff1, diff2, leftAct, A.mul_assoc]
      exact (mapSum A (A.mul a) (A.mul_zero a) (A.left_distrib a) _).symm
  · intro K A n x Q
    refine ⟨fun i T => correspondence A Q T, fun i T => closed A x Q T, ?_⟩
    intro i f hf
    have hp : phiMap A n (i+1) (phiMap A n (i+1) f) = f := by funext J; simp [phiMap, revRev]
    have h := (correspondence A Q (phiMap A n (i+1) f)).mpr (by rw [hp]; exact hf)
    have h2 := (correspondence A Q _).mp (closed A x Q _ h)
    rwa [intertwine, hp] at h2
  · intro K A n x Q V
    refine ⟨fun i T => square A x Q V T, ?_⟩
    intro i f hf
    have hp : phiMap A n (i+2) (phiMap A n (i+2) f) = f := by funext J; simp [phiMap, revRev]
    have h := (correspondence A Q (phiMap A n (i+2) f)).mpr (by rw [hp]; exact hf)
    have hs := congrArg (phiMap A n i) (square A x Q V _ h)
    rwa [intertwine, intertwine, hp] at hs
  · refine ⟨intK, intA, 2, xval, fun w => w = wval, tval, Vint, Hint, ?_, square intA xval _ Vint _ Hint,
      intertwine intA xval tval, ?_⟩
    · intro h
      have e := congrFun h (fun _ => (1 : Fin 2))
      simp [diff1, finSum, intA, intK, xval, tval, finCons] at e
    · intro h
      have e := congrFun h (fun _ => (1 : Fin 2))
      simp [naiveMap, diff1, diff2, finSum, intA, intK, xval, tval, finCons, finSnoc] at e

import OMAStatements.S_mo_444566
import Mathlib

open OMA.S_mo_444566

namespace OMA.P_mo_444566

def pull (S : CorrespondenceRing) : S.Corr →+ S.CH0 :=
  { toFun := S.r
    map_zero' := by have h := S.r_add 0 0; simp at h; exact h
    map_add' := S.r_add }

def action (S : CorrespondenceRing) (z : S.CH0) : S.Corr →+ S.CH0 :=
  { toFun := fun a => S.act a z
    map_zero' := by have h := S.act_add_left 0 0 z; simp at h; exact h
    map_add' := fun a b => S.act_add_left a b z }

theorem act_eq (S : CorrespondenceRing) {a b : S.Corr} (h : S.r a = S.r b)
    (z : S.CH0) : S.act a z = S.act b z := by
  have hr : pull S (a - b) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr h
  have hz : action S z (a - b) = 0 := S.moving_lemma _ _ hr
  rw [map_sub] at hz
  exact sub_eq_zero.mp hz

theorem pull_mul (S : CorrespondenceRing) (a b : S.Corr) :
    S.r (a * b) = S.act a (S.r b) := by
  rw [S.r_eq_act_eta (a * b), S.act_mul, ← S.r_eq_act_eta b]

noncomputable def descended (S : CorrespondenceRing) (x y : S.CH0) : S.CH0 :=
  S.act (Classical.choose (S.r_surj x)) y

theorem descended_r (S : CorrespondenceRing) (a : S.Corr) (y : S.CH0) :
    descended S (S.r a) y = S.act a y :=
  act_eq S (Classical.choose_spec (S.r_surj (S.r a))) y

theorem descent (S : CorrespondenceRing) : IsDescendedMul S (descended S) := by
  have mul (a b : S.Corr) : descended S (S.r a) (S.r b) = S.r (a * b) :=
    (descended_r S a _).trans (pull_mul S a b).symm
  refine ⟨mul, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    obtain ⟨a, rfl⟩ := S.r_surj x
    obtain ⟨b, rfl⟩ := S.r_surj y
    obtain ⟨c, rfl⟩ := S.r_surj z
    simp only [mul, mul_assoc]
  · intro x
    rw [descended_r, S.act_one]
  · intro x
    obtain ⟨a, rfl⟩ := S.r_surj x
    rw [mul, mul_one]
  · intro x y z
    obtain ⟨a, rfl⟩ := S.r_surj x
    obtain ⟨b, rfl⟩ := S.r_surj y
    rw [← S.r_add, descended_r, descended_r, descended_r, S.act_add_left]
  · exact fun x => S.act_add_right _
  · exact fun x y => (S.deg_act _ _).trans (congrArg (fun n => S.deg n * S.deg y)
      (Classical.choose_spec (S.r_surj x)))

theorem map_natMul {A C : Type} [AddCommGroup A] [AddCommGroup C]
    (f : A →+ C) (n : Nat) (x : A) : f (natMul n x) = natMul n (f x) := by
  induction n with
  | zero => exact map_zero f
  | succ n ih => rw [natMul, natMul, map_add, ih]

def model {A C : Type} [Ring A] [Ring C] (r : A →+* C)
    (surj : Function.Surjective r) (deg : C →+* ℤ) : CorrespondenceRing where
  Corr := A
  CH0 := C
  instRing := inferInstance
  instAddCommGroup := inferInstance
  r := r
  r_add := map_add r
  r_surj := surj
  act a x := r a * x
  act_one x := by rw [map_one, one_mul]
  act_mul a b x := by rw [map_mul, mul_assoc]
  act_add_left a b x := by rw [map_add, add_mul]
  act_add_right a x y := mul_add _ _ _
  r_eq_act_eta a := by rw [map_one, mul_one]
  moving_lemma a x h := by rw [h, zero_mul]
  deg := deg
  deg_add := map_add deg
  deg_eta := by rw [map_one, map_one]
  deg_act a x := map_mul deg _ _

def fstRing (A C : Type) [Ring A] [Ring C] : A × C →+* A where
  toFun := Prod.fst
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

abbrev G := (ZMod 3)ˣ

def invol : G := -1

theorem invol_sq : invol * invol = 1 := by simp [invol]

def cremona : CorrespondenceRing :=
  model (fstRing ℤ ℤ) (fun x => ⟨(x, 0), rfl⟩) (RingHom.id ℤ)

def cremonaGraph : BirGraph cremona G where
  graph f := (1, if f = 1 then 1 else 2)
  graph_one := by change (1, if (1 : G) = 1 then 1 else 2) = ((1, 1) : ℤ × ℤ); simp
  deg_graph _ := rfl
  r_graph_mul _ _ := rfl

abbrev T := ℤ × ZMod 3

def torsionModel : CorrespondenceRing :=
  model (RingHom.id T) (fun x => ⟨x, rfl⟩) (fstRing ℤ (ZMod 3))

def torsionGraph : BirGraph torsionModel G where
  graph f := (1, f.val)
  graph_one := rfl
  deg_graph _ := rfl
  r_graph_mul _ _ := rfl

theorem torsionDescent :
    IsDescendedMul torsionModel (fun (x y : T) => x * y) :=
  ⟨fun _ _ => rfl, fun (x y z : T) => mul_assoc x y z, fun (x : T) => one_mul x,
    fun (x : T) => mul_one x, fun (x y z : T) => add_mul x y z,
    fun (x y z : T) => mul_add x y z, map_mul (fstRing ℤ (ZMod 3))⟩

end OMA.P_mo_444566

open OMA.P_mo_444566

theorem OMA.solution : type_of% @OMA.S_mo_444566.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S
    refine ⟨?_, ?_, descended S, descent S, ?_⟩
    · intro a b h
      rw [pull_mul, S.moving_lemma _ _ h]
    · intro a b h
      rw [pull_mul, h]
      have hh := S.act_add_right a 0 0
      simpa using hh
    · intro star hs x y
      obtain ⟨a, rfl⟩ := S.r_surj x
      obtain ⟨b, rfl⟩ := S.r_surj y
      exact (hs.1 a b).trans ((descent S).1 a b).symm
  · intro S star hs
    obtain ⟨hr, _, hl, hu, haddl, haddr, hd⟩ := hs
    let L (y : S.CH0) : S.CH0 →+ S.CH0 :=
      { toFun := fun x => star x y
        map_zero' := by have h := haddl 0 0 y; simp at h; exact h
        map_add' := fun x z => haddl x z y }
    let R (x : S.CH0) : S.CH0 →+ S.CH0 :=
      { toFun := star x
        map_zero' := by have h := haddr x 0 0; simp at h; exact h
        map_add' := haddr x }
    let D : S.CH0 →+ ℤ :=
      { toFun := S.deg
        map_zero' := by have h := S.deg_add 0 0; simp at h; exact h
        map_add' := S.deg_add }
    refine ⟨fun x y h => by rw [hd, h, zero_mul], fun x y h => by rw [hd, h, mul_zero], ?_, ?_⟩
    · intro m n x y hx hy
      constructor
      · change natMul m (L y x) = 0
        rw [← map_natMul, hx, map_zero]
      · change natMul n (R x y) = 0
        rw [← map_natMul, hy, map_zero]
    · intro H _ B
      have graphMul (f g : H) : S.r (B.graph (f * g)) = S.r (B.graph f * B.graph g) :=
        (B.r_graph_mul f g).trans (pull_mul S _ _).symm
      have starMul (f g : H) : star (S.r (B.graph f)) (S.r (B.graph g)) =
          S.r (B.graph (f * g)) := (hr _ _).trans (graphMul f g).symm
      have tOne : torsionClass S B 1 = 0 := by simp [torsionClass, B.graph_one]
      have tDeg (f : H) : S.deg (torsionClass S B f) = 0 := by
        change D (S.r (B.graph f) - S.r 1) = 0
        rw [map_sub]
        exact sub_eq_zero.mpr ((B.deg_graph f).trans S.deg_eta.symm)
      have subL (x y z : S.CH0) : star (x - y) z = star x z - star y z := map_sub (L z) x y
      have subR (x y z : S.CH0) : star x (y - z) = star x y - star x z := map_sub (R x) y z
      have circle (f g : H) : torsionClass S B (f * g) =
          torsionClass S B f + torsionClass S B g + star (torsionClass S B f) (torsionClass S B g) := by
        simp only [torsionClass, subL, subR, hl, hu, starMul]
        abel
      refine ⟨graphMul, starMul, tOne, tDeg, circle, ?_, ?_, ?_⟩
      · intro f
        rw [← circle, mul_inv_cancel, tOne]
      · intro f h
        have hh := circle f f
        rw [h, tOne] at hh
        exact eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using hh.symm)
      · intro hz f g
        rw [circle, hz _ _ (tDeg f) (tDeg g), add_zero]
  · refine ⟨cremona, (0, 1), G, inferInstance, cremonaGraph, invol, invol_sq, ?_, ?_, ?_, rfl, rfl⟩
    · change (1, if invol = 1 then 1 else 2) = ((1, 2) : ℤ × ℤ)
      have h : invol ≠ 1 := by decide
      simp [h]
    · have h : ((1, 2) : ℤ × ℤ) * (1, 2) =
          (1 : ℤ × ℤ) + ((0, 1) + (0, 1) + (0, 1)) := by decide
      exact h
    · rw [invol_sq, cremonaGraph.graph_one]
      have h : ((1, 2) : ℤ × ℤ) * (1, 2) ≠ (1 : ℤ × ℤ) := by decide
      exact h
  · refine ⟨torsionModel, (fun (x y : T) => x * y), G, inferInstance, torsionGraph, invol,
      torsionDescent, invol_sq, ?_, ?_, ?_, ?_⟩
    · intro x h
      change x.1 = 0 at h
      change natMul 3 (x : T) = (0 : T)
      rcases x with ⟨a, b⟩
      change a = 0 at h
      subst a
      have hb : ∀ c : ZMod 3, 0 + c + c + c = 0 := by decide
      exact Prod.ext rfl (hb b)
    · change ((1, (-1 : ZMod 3)) : T) - 1 ≠ 0
      decide
    · change (((1, (-1 : ZMod 3)) : T) - 1) * (((1, (-1 : ZMod 3)) : T) - 1) ≠ 0
      decide
    · rw [invol_sq]
      change (1 : T) - 1 ≠ (((1, (-1 : ZMod 3)) : T) - 1) + (((1, (-1 : ZMod 3)) : T) - 1)
      decide

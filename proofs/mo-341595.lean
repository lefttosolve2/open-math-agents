import OMAStatements.S_mo_341595
import Mathlib

-- Problem: mo-341595
-- Upstream: https://mathoverflow.net/questions/341595
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_341595
open OMA.S_mo_341595

def intGrp : AbGrp where
  car := ℤ
  zero := 0
  add := fun a b => a + b
  neg := fun a => -a
  add_assoc := fun a b c => add_assoc a b c
  zero_add := fun a => zero_add a
  add_zero := fun a => add_zero a
  add_comm := fun a b => add_comm a b
  add_left_neg := fun a => neg_add_cancel a

def zeroHom (G H : AbGrp) : AbHom G H where
  fn := fun _ => H.zero
  map_zero := rfl
  map_add := fun _ _ => (H.zero_add H.zero).symm

theorem ab_eq_of_add_neg (G : AbGrp) (x y : G.car) (h : G.add x (G.neg y) = G.zero) : x = y := by
  have : x = G.add (G.add x (G.neg y)) y := by
    rw [G.add_assoc, G.add_left_neg, G.add_zero]
  rw [this, h, G.zero_add]

theorem ring_eq_of_add_neg (A : CommRingData) (x y : A.car) (h : A.add x (A.neg y) = A.zero) :
    x = y := by
  have : x = A.add (A.add x (A.neg y)) y := by
    rw [A.add_assoc, A.add_left_neg, A.add_zero]
  rw [this, h, A.zero_add]

theorem ring_eq_neg (A : CommRingData) (x y : A.car) (h : A.add x y = A.zero) : x = A.neg y := by
  have : x = A.add (A.add x y) (A.neg y) := by
    rw [A.add_assoc, A.add_comm y, A.add_left_neg, A.add_zero]
  rw [this, h, A.zero_add]

theorem hom_neg {A B : CommRingData} (φ : RingHomData A B) (b : A.car) :
    φ.fn (A.neg b) = B.neg (φ.fn b) := by
  apply ring_eq_neg
  rw [← φ.map_add, A.add_left_neg, φ.map_zero]

theorem hom_pow {A B : CommRingData} (φ : RingHomData A B) (a : A.car) (n : Nat) :
    φ.fn (ringPow A a n) = ringPow B (φ.fn a) n := by
  induction n with
  | zero => exact φ.map_one
  | succ n ih => simp only [ringPow, φ.map_mul, ih]

theorem dom_pow_zero (K : DomainData) (b : K.car) (n : Nat)
    (h : ringPow K.toCommRingData b n = K.zero) : b = K.zero := by
  induction n with
  | zero => exact absurd h K.one_ne_zero
  | succ n ih =>
    rcases K.mul_eq_zero _ _ h with h1 | h1
    · exact h1
    · exact ih h1

end OMA.Aux_mo_341595

open OMA.S_mo_341595 OMA.Aux_mo_341595 in
theorem OMA.solution : type_of% @OMA.S_mo_341595.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro D T X n i
    let b := D.adj_equiv T X
    have inj : ∀ m (x y : (D.Map (D.incl T) X).obj m), b.toFun m x = b.toFun m y → x = y :=
      fun m x y h => by rw [← b.left_inv m x, ← b.left_inv m y, h]
    refine ⟨fun x y h => ?_, fun y => ⟨b.invFun n (b.toFun (n + 1) y), ?_⟩⟩
    · apply inj
      have h2 := congrArg (b.toFun (n + 1)) h
      rw [b.comm_deg, b.comm_deg] at h2
      exact h2
    · apply inj
      rw [b.comm_deg]
      exact b.right_inv n _
  · intro A K φ
    have hnil : ∀ a : A.car, IsNilpotent A a → φ.fn a = K.zero := by
      rintro a ⟨n, hn⟩
      apply dom_pow_zero K _ n
      rw [← hom_pow, hn, φ.map_zero]
    refine ⟨hnil, ⟨Quot.lift φ.fn (fun a b hab => ?_), fun a => rfl, fun ψ' hψ' => ?_⟩⟩
    · apply ring_eq_of_add_neg K.toCommRingData
      rw [← hom_neg, ← φ.map_add]
      exact hnil _ hab
    · funext q
      induction q using Quot.ind with
      | mk a => exact hψ' a
  · intro A K hK f g ⟨H⟩ n x
    cases n with
    | zero =>
      apply ab_eq_of_add_neg
      rw [H.htpy0, hK 0 ((H.s 0).fn x), (K.d 0).map_zero]
    | succ n => rw [hK n ((f.level (n + 1)).fn x), hK n ((g.level (n + 1)).fn x)]
  · intro A K hK φ hφ
    let lev : ∀ n : Nat, AbHom (A.obj n) (K.obj n) := fun n =>
      match n with
      | 0 => φ
      | n + 1 => zeroHom (A.obj (n + 1)) (K.obj (n + 1))
    refine ⟨⟨lev, fun n x => ?_⟩, fun x => rfl, fun g hg n x => ?_⟩
    · cases n with
      | zero =>
        show φ.fn ((A.d 0).fn x) = (K.d 0).fn (K.obj (0 + 1)).zero
        rw [hφ x, (K.d 0).map_zero]
      | succ n =>
        show (K.obj (n + 1)).zero = (K.d (n + 1)).fn (K.obj (n + 1 + 1)).zero
        rw [(K.d (n + 1)).map_zero]
    · cases n with
      | zero => exact hg x
      | succ n => exact (hK n _).trans (hK n _).symm
  · refine ⟨⟨fun _ => intGrp, fun _ => zeroHom intGrp intGrp⟩,
      ⟨fun _ => intGrp, fun _ => zeroHom intGrp intGrp⟩,
      ⟨fun _ => ⟨fun a => a, rfl, fun _ _ => rfl⟩, fun _ _ => rfl⟩, (1 : ℤ), ?_⟩
    show (1 : ℤ) ≠ 0
    decide
  · refine ⟨⟨Unit, fun _ _ => Bool, fun _ => false, fun f g => xor f g, fun f => f,
      fun f => by cases f <;> rfl, fun f => by cases f <;> rfl,
      fun f => by cases f <;> rfl, fun f => by cases f <;> rfl⟩, (), true,
      fun _ => rfl, ?_⟩
    decide

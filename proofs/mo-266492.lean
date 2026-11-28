import OMAStatements.S_mo_266492
import Mathlib.Algebra.Group.Basic

/-!
# Refutation of the signed pentagon characterization of 3-Engel groups

We refute `OMA.S_mo_266492.main` with the wreath product `C₂ ≀ C₂³`, realized as pairs
`(v, h)` with `v : BitVec 3 → Bool` and `h : BitVec 3` under coordinatewise XOR.
Every commutator has trivial `h`-coordinate, so `[[v, y], y] = 1` gives `engelThree G`,
while `(δ₀, 0)` and the three basis generators of `BitVec 3` violate `pentagon s = 1`
for every sign vector `s : Fin 5 → Bool`.
-/

namespace OMA.MO266492

open OMA.S_mo_266492

private structure G where
  v : BitVec 3 → Bool
  h : BitVec 3

private lemma G.ext {x y : G} (hv : x.v = y.v) (hh : x.h = y.h) : x = y := by
  cases x; cases y; cases hv; cases hh; rfl

private instance : Group G where
  one := ⟨fun _ => false, 0#3⟩
  mul x y := ⟨fun p => xor (x.v p) (y.v (x.h ^^^ p)), x.h ^^^ y.h⟩
  inv x := ⟨fun p => x.v (x.h ^^^ p), x.h⟩
  mul_assoc x y z := G.ext
    (funext fun p => by
      show xor (xor (x.v p) (y.v (x.h ^^^ p))) (z.v ((x.h ^^^ y.h) ^^^ p)) =
        xor (x.v p) (xor (y.v (x.h ^^^ p)) (z.v (y.h ^^^ (x.h ^^^ p))))
      rw [Bool.xor_assoc, BitVec.xor_comm x.h y.h, BitVec.xor_assoc])
    (BitVec.xor_assoc _ _ _)
  one_mul x := G.ext (funext fun p => by show xor false (x.v (0#3 ^^^ p)) = x.v p; simp)
    BitVec.zero_xor
  mul_one x := G.ext (funext fun p => by show xor (x.v p) false = x.v p; simp)
    BitVec.xor_zero
  inv_mul_cancel x := G.ext (funext fun p => by show xor (x.v (x.h ^^^ p)) (x.v (x.h ^^^ p)) = false; simp)
    BitVec.xor_self

private lemma bh (x y : G) : (bracket x y).h = 0#3 := by
  show ((x.h ^^^ y.h) ^^^ x.h) ^^^ y.h = 0#3
  rw [BitVec.xor_comm x.h y.h, BitVec.xor_assoc y.h x.h x.h, BitVec.xor_self,
    BitVec.xor_zero, BitVec.xor_self]

private lemma b0 (u : BitVec 3 → Bool) (y : G) :
    bracket ⟨u, 0#3⟩ y = ⟨fun p => xor (u p) (u (y.h ^^^ p)), 0#3⟩ :=
  G.ext (funext fun p => by
    show xor (xor (xor (u (0#3 ^^^ p)) (y.v (y.h ^^^ (0#3 ^^^ p)))) (u ((0#3 ^^^ y.h) ^^^ p)))
        (y.v (((0#3 ^^^ y.h) ^^^ 0#3) ^^^ p)) = xor (u p) (u (y.h ^^^ p))
    simp only [BitVec.zero_xor, BitVec.xor_zero]
    cases u p <;> cases u (y.h ^^^ p) <;> cases y.v (y.h ^^^ p) <;> rfl) (bh _ _)

private lemma eng : engelThree G := by
  intro x y
  have hc : bracket x y = ⟨(bracket x y).v, 0#3⟩ := G.ext rfl (bh x y)
  rw [hc, b0, b0]
  refine G.ext (funext fun p => ?_) rfl
  show xor (xor ((bracket x y).v p) ((bracket x y).v (y.h ^^^ p)))
    (xor ((bracket x y).v (y.h ^^^ p)) ((bracket x y).v (y.h ^^^ (y.h ^^^ p)))) = false
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  cases (bracket x y).v p <;> cases (bracket x y).v (y.h ^^^ p) <;> rfl

private lemma bcomm (a b : BitVec 3) :
    bracket (⟨fun _ => false, a⟩ : G) ⟨fun _ => false, b⟩ = 1 :=
  G.ext (funext fun _ => rfl) (bh _ _)

private lemma ne1 (s : Fin 5 → Bool) :
    pentagon s (⟨fun p => p == 0#3, 0#3⟩ : G) ⟨fun _ => false, 1#3⟩
      ⟨fun _ => false, 2#3⟩ ⟨fun _ => false, 4#3⟩ ≠ 1 := by
  unfold pentagon
  have b1 : ∀ g : G, bracket 1 g = 1 := fun g => by simp [bracket]
  have b2 : ∀ g : G, bracket g 1 = 1 := fun g => by simp [bracket]
  have s1 : ∀ b : Bool, signed b (1 : G) = 1 := fun b => by cases b <;> simp [signed]
  simp only [bcomm, b1, b2, s1, mul_one, b0]
  have hne : (⟨fun p => xor (xor (xor (p == 0#3) ((1#3 ^^^ p) == 0#3))
      (xor ((2#3 ^^^ p) == 0#3) ((1#3 ^^^ (2#3 ^^^ p)) == 0#3)))
      (xor (xor ((4#3 ^^^ p) == 0#3) ((1#3 ^^^ (4#3 ^^^ p)) == 0#3))
      (xor ((2#3 ^^^ (4#3 ^^^ p)) == 0#3) ((1#3 ^^^ (2#3 ^^^ (4#3 ^^^ p))) == 0#3))), 0#3⟩ : G) ≠ 1 := by
    intro h
    have hv := congrArg (fun g : G => g.v 0#3) h
    cases hv
  cases s 0
  · exact hne
  · simp only [signed, ↓reduceIte]
    exact fun h => hne (inv_eq_one.mp h)

end OMA.MO266492

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_266492.main) := by
  rintro ⟨s, hs⟩
  exact OMA.MO266492.ne1 s (((hs OMA.MO266492.G).mp OMA.MO266492.eng) _ _ _ _)

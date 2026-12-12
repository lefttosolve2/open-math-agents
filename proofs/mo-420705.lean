import OMAStatements.S_mo_420705
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open OMA.S_mo_420705

namespace OMA.P_mo_420705

theorem innerZero (S : IntInnerSpace) (x : S.Vec) : S.inner S.zero x = 0 := by
  have h := S.inner_add_left S.zero S.zero x
  rw [S.zero_add] at h
  omega

theorem innerAdd (S : IntInnerSpace) (x y z : S.Vec) :
    S.inner x (S.add y z) = S.inner x y + S.inner x z := by
  rw [S.inner_symm x, S.inner_add_left, S.inner_symm y x, S.inner_symm z x]

theorem mapZero (A B : IntInnerSpace) (f : A.Vec → B.Vec)
    (hf : ∀ x y, f (A.add x y) = B.add (f x) (f y)) : f A.zero = B.zero := by
  have h := hf A.zero A.zero
  rw [A.zero_add] at h
  have h' := congrArg (B.add (B.neg (f A.zero))) h
  simpa only [← B.add_assoc, B.add_left_neg, B.zero_add] using h'.symm

theorem dZero (C : IntInnerComplex) (n : Nat) : C.d n (C.Omega n).zero = (C.Omega (n + 1)).zero :=
  mapZero _ _ _ (C.d_add n)

theorem adjZero (C : IntInnerComplex) (n : Nat) :
    C.dAdj n (C.Omega (n + 1)).zero = (C.Omega n).zero :=
  mapZero _ _ _ (C.dAdj_add n)

theorem adjComp (C : IntInnerComplex) (n : Nat) (x : (C.Omega (n + 2)).Vec) :
    C.dAdj n (C.dAdj (n + 1) x) = (C.Omega n).zero := by
  let y := C.dAdj n (C.dAdj (n + 1) x)
  apply ((C.Omega n).inner_eq_zero_iff y).mp
  change (C.Omega n).inner y (C.dAdj n (C.dAdj (n + 1) x)) = 0
  rw [← C.adj n, ← C.adj (n + 1), C.d_comp_d, innerZero]

theorem innerUpper (C : IntInnerComplex) (n : Nat) (x y : (C.Omega n).Vec) :
    (C.Omega n).inner (C.dAdj n (C.d n x)) y =
      (C.Omega (n + 1)).inner (C.d n x) (C.d n y) := by
  rw [(C.Omega n).inner_symm, ← C.adj n, (C.Omega (n + 1)).inner_symm]

theorem energy (C : IntInnerComplex) (n : Nat) (x : (C.Omega (n + 1)).Vec) :
    (C.Omega (n + 1)).inner x (hodgeLap C (n + 1) x) =
      (C.Omega (n + 2)).inner (C.d (n + 1) x) (C.d (n + 1) x) +
      (C.Omega n).inner (C.dAdj n x) (C.dAdj n x) := by
  rw [hodgeLap, innerAdd, ← C.adj (n + 1), (C.Omega (n + 1)).inner_symm x (C.d n _), C.adj n]

theorem kernelSucc (C : IntInnerComplex) (n : Nat) (x : (C.Omega (n + 1)).Vec) :
    hodgeLap C (n + 1) x = (C.Omega (n + 1)).zero ↔
      C.d (n + 1) x = (C.Omega (n + 2)).zero ∧ C.dAdj n x = (C.Omega n).zero := by
  constructor
  · intro h
    have he := energy C n x
    rw [h, (C.Omega (n + 1)).inner_symm, innerZero] at he
    have h₁ := (C.Omega (n + 2)).inner_nonneg (C.d (n + 1) x)
    have h₂ := (C.Omega n).inner_nonneg (C.dAdj n x)
    exact ⟨((C.Omega (n + 2)).inner_eq_zero_iff _).mp (by omega),
      ((C.Omega n).inner_eq_zero_iff _).mp (by omega)⟩
  · rintro ⟨h₁, h₂⟩
    simp only [hodgeLap, h₁, h₂, dZero, adjZero, IntInnerSpace.zero_add]

theorem triScale (α : Fin 3 → Int) (e : Fin 3) : triLap1 α e = 3 * α e := by
  fin_cases e
  · change α 0 + α 1 + α 2 + ((α 0 - α 1) - (α 2 - α 0)) = 3 * α 0
    ring
  · change α 0 + α 1 + α 2 + ((α 1 - α 2) - (α 0 - α 1)) = 3 * α 1
    ring
  · change α 0 + α 1 + α 2 + ((α 2 - α 0) - (α 1 - α 2)) = 3 * α 2
    ring

end OMA.P_mo_420705

open OMA.P_mo_420705

theorem OMA.solution : type_of% @OMA.S_mo_420705.main := by
  constructor
  · intro C n
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · cases n with
      | zero =>
        intro x y
        rw [hodgeLap, hodgeLap, innerUpper, ← C.adj 0]
      | succ n =>
        intro x y
        rw [hodgeLap, hodgeLap, (C.Omega (n + 1)).inner_add_left, innerAdd,
          innerUpper, C.adj n, ← C.adj (n + 1),
          (C.Omega (n + 1)).inner_symm x (C.d n _), C.adj n,
          (C.Omega n).inner_symm (C.dAdj n y) (C.dAdj n x)]
    · intro x
      have he : (C.Omega 0).inner x (hodgeLap C 0 x) = (C.Omega 1).inner (C.d 0 x) (C.d 0 x) :=
        (C.adj 0 x (C.d 0 x)).symm
      refine ⟨he, he.symm ▸ (C.Omega 1).inner_nonneg _, ?_⟩
      constructor
      · intro h
        rw [h, (C.Omega 0).inner_symm, innerZero] at he
        exact ((C.Omega 1).inner_eq_zero_iff _).mp he.symm
      · intro h
        simp only [hodgeLap, h, adjZero]
    · intro x
      refine ⟨energy C n x, ?_, kernelSucc C n x⟩
      rw [energy]
      exact Int.add_nonneg ((C.Omega (n + 2)).inner_nonneg _) ((C.Omega n).inner_nonneg _)
    · intro a b h hh
      obtain ⟨hu, hd⟩ := (kernelSucc C n h).mp hh
      constructor
      · rw [← C.adj (n + 1), C.d_comp_d, innerZero]
      constructor
      · rw [C.adj n, hd, (C.Omega n).inner_symm, innerZero]
      · rw [(C.Omega (n + 1)).inner_symm, ← C.adj (n + 1), hu, innerZero]
    · cases n <;> intro x <;>
        simp only [hodgeLap, C.d_add, C.d_comp_d, adjZero, IntInnerSpace.zero_add, IntInnerSpace.add_zero]
    · cases n <;> intro y <;>
        simp only [hodgeLap, C.dAdj_add, adjComp, dZero, IntInnerSpace.zero_add, IntInnerSpace.add_zero]
  · refine ⟨?_, ?_, ?_, ?_, ?_, triScale, ?_, ?_⟩
    · intro f
      change (f 1 - f 0) + (f 2 - f 1) + (f 0 - f 2) = 0
      ring
    · intro f α
      change (f 1 - f 0) * α 0 + (f 2 - f 1) * α 1 + (f 0 - f 2) * α 2 =
        f 0 * (α 2 - α 0) + f 1 * (α 0 - α 1) + f 2 * (α 1 - α 2)
      ring
    · intro α c
      dsimp [triD1, vec3Inner, triD1Adj]
      ring
    · intro f
      refine ⟨?_, ?_, ?_⟩
      · change (f 0 - f 2) - (f 1 - f 0) = (f 0 - f 1) + (f 0 - f 2)
        ring
      · change (f 1 - f 0) - (f 2 - f 1) = (f 1 - f 0) + (f 1 - f 2)
        ring
      · change (f 2 - f 1) - (f 0 - f 2) = (f 2 - f 0) + (f 2 - f 1)
        ring
    · intro α
      refine ⟨?_, ?_, ?_, rfl, rfl, rfl⟩ <;> dsimp [triLap1Up, triD1Adj, triD1] <;> ring
    · intro α
      constructor
      · intro h
        funext e
        have he := congrFun h e
        rw [triScale] at he
        change 3 * α e = 0 at he
        change α e = 0
        omega
      · intro h
        funext e
        rw [triScale, h] <;> rfl
    · refine ⟨fun _ => 1, ?_, ?_⟩
      · intro h
        have h' := congrFun h (0 : Fin 3)
        change (1 : Int) = 0 at h'
        omega
      · funext e
        fin_cases e <;> rfl

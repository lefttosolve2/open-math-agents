import OMAStatements.S_mo_265797
import Mathlib

open OMA.S_mo_265797

theorem OMA.solution : type_of% @OMA.S_mo_265797.main := by
  constructor
  · intro R _ _ _
    have hz (x : R) (hx : x ^ 2 = 0) : x = 0 := IsNilpotent.eq_zero ⟨2, hx⟩
    constructor
    · exact ⟨fun x y => Subtype.ext ((hz x.val x.property).trans (hz y.val y.property).symm)⟩
    · have hu (u : Mu R) : u.val = 1 := by
        apply Units.ext
        have h : (u.val : R)^2 = 1 := by
          simpa using congrArg (fun a : Rˣ => (a : R)) u.property
        have hh : ((u.val : R) - 1)^2 = 0 := by grind
        exact sub_eq_zero.mp (hz _ hh)
      exact ⟨fun x y => Subtype.ext ((hu x).trans (hu y).symm)⟩
  · intro k _ _
    let e : DualNumber k := DualNumber.eps
    have he : e ^ 2 = 0 := by simpa only [pow_two] using (DualNumber.eps_mul_eps (R := k))
    have hn : e ≠ 0 := by
      intro h
      have hh := congrArg (@TrivSqZeroExt.snd k k) h
      exact one_ne_zero hh
    have h2k : (2 : k) = 0 := CharP.cast_eq_zero k 2
    have h2 : (2 : DualNumber k) = 0 := by aesop
    have hs : (1 + e)^2 = 1 := by rw [add_sq, h2, zero_mul, zero_mul, add_zero, he, add_zero, one_pow]
    let u : (DualNumber k)ˣ := Units.mkOfMulEqOne (1+e) (1+e) (by simpa only [pow_two] using hs)
    have hu : u^2 = 1 := by aesop
    refine ⟨⟨⟨⟨e, he⟩, ⟨0, by simp⟩, ?_⟩⟩, ⟨⟨⟨u, hu⟩, ⟨1, by simp⟩, ?_⟩⟩, ?_⟩
    · grind
    · intro h
      have hh : 1 + e = 1 := congrArg (fun a : Mu (DualNumber k) => (a.val : DualNumber k)) h
      grind
    · let f (b : Bool) : ConstantTwo k := if b then ⟨1, by simp⟩ else ⟨0, by simp⟩
      have hi : Function.Injective f := by
        intro a b h
        cases a <;> cases b
        · rfl
        · grind
        · grind
        · rfl
      have hsur : Function.Surjective f := by
        intro x
        have hx : x.val * (x.val - 1) = 0 := by grind
        rcases mul_eq_zero.mp hx with h | h
        · exact ⟨false, Subtype.ext h.symm⟩
        · exact ⟨true, Subtype.ext (sub_eq_zero.mp h).symm⟩
      exact ⟨(Equiv.ofBijective f ⟨hi, hsur⟩).symm⟩

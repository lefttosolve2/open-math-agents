import OMAStatements.S_mo_309781
import Mathlib

private lemma autLinear (f : MulAut (Multiplicative ℤ)) (z : Multiplicative ℤ) :
    (f z).toAdd = z.toAdd * (f (Multiplicative.ofAdd 1)).toAdd := by
  have h := MonoidHom.apply_mint _ f.toMonoidHom z
  simpa using congrArg Multiplicative.toAdd h

private lemma autSquare (f : MulAut (Multiplicative ℤ)) : f ^ 2 = 1 := by
  obtain ⟨b,hb⟩ := f.surjective (Multiplicative.ofAdd (1 : ℤ))
  have h := autLinear f b
  rw [hb] at h
  change 1 = b.toAdd * (f (Multiplicative.ofAdd 1)).toAdd at h
  have hu : IsUnit (f (Multiplicative.ofAdd 1)).toAdd := ⟨⟨_, b.toAdd, by rw [mul_comm]; exact h.symm, h.symm⟩, rfl⟩
  apply MulEquiv.ext
  intro x
  change (f (f x)).toAdd = x.toAdd
  rw [autLinear f (f x), autLinear f x]
  rcases Int.isUnit_iff.mp hu with hh | hh <;> rw [hh] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_309781.main := by
  intro N hN φ
  apply MonoidHom.ext
  intro x
  have hx : x ^ N = 1 := by
    change Multiplicative.ofAdd (N • x.toAdd) = Multiplicative.ofAdd 0
    simp
  have hm := congrArg φ hx
  rw [map_pow, map_one] at hm
  obtain ⟨k,hk⟩ := hN
  subst N
  rw [pow_add, pow_mul, autSquare, one_pow, pow_one, one_mul] at hm
  exact hm

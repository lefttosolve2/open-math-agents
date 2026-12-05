import OMAStatements.S_mo_59328
import Mathlib
open PrimeSpectrum
private theorem uniq {R : Type*} [CommRing R] {x y : R} (hx : IsIdempotentElem x) (hy : IsIdempotentElem y) (h : basicOpen x = basicOpen y) : x = y := by
  have aux {a b : R} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b) (he : basicOpen a = basicOpen b) : a * (1-b) = 0 := by
    apply (ha.mul hb.one_sub).eq_zero_of_isNilpotent
    apply (basicOpen_eq_bot_iff _).mp
    rw [basicOpen_mul, he, ← basicOpen_mul, mul_sub, mul_one, hb.eq, sub_self, basicOpen_zero]
  have h1 := aux hx hy h
  have h2 := aux hy hx h.symm
  linear_combination h1 - h2

theorem OMA.solution : type_of% @OMA.S_mo_59328.main := by
  intro k A _ _ _ _ _ U
  let f := (Unitization.fstHom k A).toRingHom
  have liftId (a : A) (ha : IsIdempotentElem a) : IsIdempotentElem (Unitization.inr a : Unitization k A) := by
    change (a : Unitization k A) * a = a
    rw [← Unitization.inr_mul, ha.eq]
  constructor
  · rintro ⟨hc, hs⟩
    obtain ⟨e, he, rfl⟩ := PrimeSpectrum.isClopen_iff.mp hc
    have hz : f e = 0 := by
      apply (he.map f).eq_zero_of_isNilpotent
      apply (basicOpen_eq_bot_iff _).mp
      apply le_antisymm _ bot_le
      intro p hp
      exact (hs p hp).elim
    have hE : (Unitization.inr e.toProd.2 : Unitization k A) = e := Unitization.ext hz.symm rfl
    refine ⟨e.toProd.2, ⟨?_, by rw [hE]⟩, ?_⟩
    · have hh := he.eq
      rw [← hE, ← Unitization.inr_mul] at hh
      exact congrArg (fun z : Unitization k A => z.toProd.2) hh
    · rintro b ⟨hb, h⟩
      have hh := uniq (liftId b hb) he (SetLike.coe_injective h.symm)
      exact congrArg (fun z : Unitization k A => z.toProd.2) hh
  · rintro ⟨a, ⟨ha, rfl⟩, _⟩
    refine ⟨PrimeSpectrum.isClopen_iff.mpr ⟨_, liftId a ha, rfl⟩, ?_⟩
    intro p hp
    exact hp (p.asIdeal.zero_mem)

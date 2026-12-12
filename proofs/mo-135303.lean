import OMAStatements.S_mo_135303
import Mathlib

/-!
All four parts are ring identities. The differential and the involution are additive, so
they commute with subtraction and negation; after expanding with the graded Leibniz rule
and the given values, each identity is closed by `noncomm_ring`. The last part is an
induction on the power of `t` followed by additivity of `d₅`.
-/

open OMA.S_mo_135303 in
theorem OMA.solution : type_of% @OMA.S_mo_135303.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ d σ hd a b hσa hda hσb hdb
    obtain ⟨hadd, _, hσadd, hσmul, _, hdσ, hdd, hleib⟩ := hd
    have dsub : ∀ x y, d (x - y) = d x - d y := fun x y =>
      map_sub (AddMonoidHom.mk' d hadd) x y
    have ssub : ∀ x y, σ (x - y) = σ x - σ y := fun x y =>
      map_sub (AddMonoidHom.mk' σ hσadd) x y
    have c33 : ∀ x y : R, superComm 3 3 x y = x * y + y * x := fun x y => if_neg (by decide)
    have c35 : ∀ x y : R, superComm 3 5 x y = x * y + y * x := fun x y => if_neg (by decide)
    have mc : ∀ x y : R, masseyCube x y = x * y + y * x := c35
    rw [c33] at hdb
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mc, hadd, hleib, hleib, hda, hdb, hσa, hσb]
      noncomm_ring
    · rw [mc]
      simp only [masseyTriple]
      rw [hσa]
      noncomm_ring
    · intro b' hb'
      rw [c33] at hb'
      constructor
      · rw [mc, mc, c35]
        noncomm_ring
      · rw [dsub, hb', hdb, sub_self]
    · intro w hw
      have hσD : σ (d w) = -d w := by
        have h := hdσ w
        rw [hw] at h
        exact (neg_eq_iff_eq_neg.mpr h).symm
      dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hσadd, hσa, hσD]
        abel
      · rw [hadd, hda, hdd, add_zero]
      · simp only [two_mul, hσadd, ssub, hσmul, hw, hσa, hσb, hσD]
        noncomm_ring
      · rw [c33]
        simp only [two_mul, hadd, dsub, hleib, hdb, hda, hdd, hw, hσa]
        noncomm_ring
      · rw [mc, mc]
        simp only [two_mul, hadd, dsub, hleib, hdb, hda, hdd, hw, hσa, hσb, hσmul]
        noncomm_ring
  · intro R _ d σ hd x y z u v hx hy hz hu hv
    obtain ⟨hadd, _, hσadd, hσmul, hσσ, hdσ, _, hleib⟩ := hd
    have dsub : ∀ x y, d (x - y) = d x - d y := fun x y =>
      map_sub (AddMonoidHom.mk' d hadd) x y
    have s0 : σ 0 = 0 := map_zero (AddMonoidHom.mk' σ hσadd)
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [masseyTriple, dsub, hleib, hdσ, hx, hσσ, hv, hu, hz, s0]
      noncomm_ring
    · intro u' v' hu' hv'
      refine ⟨?_, ?_, ?_⟩
      · simp only [masseyTriple]
        noncomm_ring
      · rw [dsub, hu', hu, sub_self]
      · rw [dsub, hv', hv, sub_self]
    · intro w
      constructor
      · rw [hadd, hleib, hu, hy, mul_zero, add_zero, add_mul]
      · simp only [masseyTriple, hσadd, hleib, hdσ, hσσ, hv]
        noncomm_ring
    · intro _ w
      constructor
      · simp only [hadd, hleib, hdσ, hy, hσσ, hv, s0]
        noncomm_ring
      · simp only [masseyTriple, hleib, hdσ, hu, hσσ, hσmul]
        noncomm_ring
  · intro R _
    have c11 : ∀ x y : R, superComm 1 1 x y = x * y + y * x := fun x y => if_neg (by decide)
    have c12 : ∀ x y : R, superComm 1 2 x y = x * y - y * x := fun x y => if_pos (by decide)
    have c21 : ∀ x y : R, superComm 2 1 x y = x * y - y * x := fun x y => if_pos (by decide)
    constructor
    · intro x y z
      simp only [c11, c12]
      noncomm_ring
    · intro d σ hd x y hx hy
      obtain ⟨hadd, _, _, _, _, _, _, hleib⟩ := hd
      rw [c11, c21, c12, hadd, hleib, hleib, hx, hy]
      noncomm_ring
  · intro R _ d₃ hd t u htu
    obtain ⟨_, hmul⟩ := hd
    have key : ∀ k : ℕ, d₃ (t ^ (k + 1)) = ((k + 1 : ℕ) : R) * t ^ k * u := by
      intro k
      induction k with
      | zero => simp [htu]
      | succ k ih =>
        rw [pow_succ, hmul, ih, htu]
        push_cast
        ring
    refine ⟨key, ?_⟩
    intro M _ d₅ hd5 k
    have h := hd5 (t ^ (k + 1))
    rw [key] at h
    rw [← map_nsmul, nsmul_eq_mul, ← mul_assoc]
    exact h

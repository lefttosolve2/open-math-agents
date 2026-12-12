-- Upstream: statements/mo-135303.lean (declaration OMA.S_mo_135303.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_135303
import Mathlib

namespace OMA.S_mo_135303

theorem sb_s35 {R : Type*} [Ring R] (x y : R) : superComm 3 5 x y = x * y + y * x := if_neg (by decide)
theorem sb_s33 {R : Type*} [Ring R] (x y : R) : superComm 3 3 x y = x * y + y * x := if_neg (by decide)
theorem sb_s11 {R : Type*} [Ring R] (x y : R) : superComm 1 1 x y = x * y + y * x := if_neg (by decide)
theorem sb_s12 {R : Type*} [Ring R] (x y : R) : superComm 1 2 x y = x * y - y * x := if_pos (by decide)
theorem sb_s21 {R : Type*} [Ring R] (x y : R) : superComm 2 1 x y = x * y - y * x := if_pos (by decide)

theorem sb_main : type_of% @main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ d σ h a b hσa hda hσb hdb
    obtain ⟨hA, -, hσA, hσM, hσσ, hdσ, hdd, hL⟩ := h
    have dsub : ∀ x y, d (x - y) = d x - d y := fun x y => (AddMonoidHom.mk' d hA).map_sub x y
    have ssub : ∀ x y, σ (x - y) = σ x - σ y := fun x y => (AddMonoidHom.mk' σ hσA).map_sub x y
    rw [sb_s33] at hdb
    simp only [masseyCube, masseyTriple, sb_s35, sb_s33]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hA, hL, hL, hda, hdb, hσa, hσb]; noncomm_ring
    · rw [hσa]; noncomm_ring
    · intro b' hb'
      exact ⟨by noncomm_ring, by rw [dsub, hb', hdb, sub_self]⟩
    · intro w hw
      have hsdw : σ (d w) = -d w := by
        have := hdσ w
        rw [hw] at this
        exact (neg_eq_iff_eq_neg.mpr this).symm
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hσA, hσa, hsdw, neg_add]
      · rw [hA, hda, hdd, add_zero]
      · simp only [two_mul, hσA, ssub, hσM, hw, hσa, hσb, hsdw]; noncomm_ring
      · simp only [two_mul, hA, dsub, hL, hw, hσa, hda, hdd, hdb]; noncomm_ring
      · simp only [two_mul, hA, dsub, hL, hσM, hw, hσa, hσb, hda, hdd, hdb]; noncomm_ring
  · intro R _ d σ h x y z u v hx hy hz hu hv
    obtain ⟨hA, -, hσA, hσM, hσσ, hdσ, hdd, hL⟩ := h
    have dsub : ∀ x y, d (x - y) = d x - d y := fun x y => (AddMonoidHom.mk' d hA).map_sub x y
    have s0 : σ 0 = 0 := (AddMonoidHom.mk' σ hσA).map_zero
    simp only [masseyTriple]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [dsub, hL, hdσ, hx, s0, hσσ, hu, hv, hz]; noncomm_ring
    · intro u' v' hu' hv'
      exact ⟨by noncomm_ring, by rw [dsub, hu', hu, sub_self], by rw [dsub, hv', hv, sub_self]⟩
    · intro w
      refine ⟨?_, ?_⟩
      · simp only [hA, hL, hy, hu]; noncomm_ring
      · simp only [hσA, hL, hdσ, hσσ, hv]; noncomm_ring
    · intro _ w
      refine ⟨?_, ?_⟩
      · simp only [hA, hL, hdσ, hσσ, hy, s0, hv]; noncomm_ring
      · simp only [hL, hdσ, hσσ, hu, hσM]; noncomm_ring
  · intro R _
    refine ⟨fun x y z => ?_, fun d σ h x y hx hy => ?_⟩
    · simp only [sb_s12, sb_s11]; noncomm_ring
    · obtain ⟨hA, -, hσA, hσM, hσσ, hdσ, hdd, hL⟩ := h
      have dsub : ∀ x y, d (x - y) = d x - d y := fun x y => (AddMonoidHom.mk' d hA).map_sub x y
      simp only [sb_s11, sb_s21, sb_s12, hA, hL, hx, hy]; noncomm_ring
  · intro R _ d₃ hd t u htu
    obtain ⟨hA, hL⟩ := hd
    have hpow : ∀ k : ℕ, d₃ (t ^ (k + 1)) = ((k + 1 : ℕ) : R) * t ^ k * u := by
      intro k
      induction k with
      | zero => simp [htu]
      | succ k ih => rw [pow_succ, hL, ih, htu]; push_cast; ring
    refine ⟨hpow, ?_⟩
    intro M _ d₅ h5 k
    rw [← map_nsmul, nsmul_eq_mul, ← mul_assoc, ← hpow k, h5]

end OMA.S_mo_135303

theorem OMA.solution : type_of% @OMA.S_mo_135303.main := OMA.S_mo_135303.sb_main

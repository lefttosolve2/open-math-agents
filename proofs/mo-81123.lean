import OMAStatements.S_mo_81123
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_81123.main := by
  intro G _ _
  haveI : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  obtain ⟨n, d, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ (MonoidAlgebra ℂ G)
  refine ⟨n, d, e, fun i => Nat.pos_of_ne_zero (hd i).out, fun a => ?_⟩
  have h1 : (Algebra.lmul ℂ (MonoidAlgebra ℂ G) a).det = 0 ↔ ¬ IsUnit a := by
    rw [← not_iff_not, not_not, ← ne_eq, ← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det]
    constructor
    · intro hu
      have hbij := (Module.End.isUnit_iff _).1 hu
      obtain ⟨b, hb⟩ := hbij.2 1
      have hab : a * b = 1 := hb
      have hba : b * a = 1 := by
        apply hbij.1
        show a * (b * a) = a * 1
        rw [← mul_assoc, hab, one_mul, mul_one]
      exact ⟨⟨a, b, hab, hba⟩, rfl⟩
    · intro hu
      exact hu.map (Algebra.lmul ℂ (MonoidAlgebra ℂ G))
  have h2 : (∃ i, (e a i).det = 0) ↔ ¬ IsUnit a := by
    rw [← not_iff_not, not_not, not_exists]
    have h3 : IsUnit a ↔ IsUnit (e a) := (isUnit_map_iff e a).symm
    rw [h3, Pi.isUnit_iff]
    refine forall_congr' fun i => ?_
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [h1, h2]

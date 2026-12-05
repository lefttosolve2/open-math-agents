import OMAStatements.S_arxiv_2610_15234
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_15234.main := by
  intro p _ a n ha
  let z : ℤ_[p] := ⟨(a : ℚ_[p]), Padic.norm_rat_le_one ha⟩
  have key : ((Ring.choose a n : ℚ) : ℚ_[p]) = ((Ring.choose z n : ℤ_[p]) : ℚ_[p]) := by
    have h1 := Ring.map_choose (Rat.castHom ℚ_[p]) a n
    have h2 := Ring.map_choose (PadicInt.Coe.ringHom (p := p)) z n
    simp only [Rat.coe_castHom] at h1
    rw [h1]
    exact h2.symm
  have hle : ‖((Ring.choose a n : ℚ) : ℚ_[p])‖ ≤ 1 := by
    rw [key]; exact (Ring.choose z n).2
  have hu := PadicInt.isUnit_den _ hle
  rw [PadicInt.isUnit_iff] at hu
  intro hd
  have : ‖(((Ring.choose a n).den : ℤ) : ℤ_[p])‖ < 1 := by
    rw [PadicInt.norm_int_lt_one_iff_dvd]; exact_mod_cast hd
  simp only [Int.cast_natCast] at this
  linarith

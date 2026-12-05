import OMAReductions.R_Erdos376_erdos_376_R2
import Mathlib

-- Credit: @wqty123

theorem OMA.solution : OMA.R_Erdos376_erdos_376_R2.H3 := by
  rintro ⟨S, hinf, hS⟩
  refine hinf.mono ?_
  intro n hn
  obtain ⟨h3d, h5d, h7d⟩ := hS n hn
  change n.centralBinom.Coprime 105
  have h3 : n.centralBinom.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr h3d).symm
  have h5 : n.centralBinom.Coprime 5 := (Nat.prime_five.coprime_iff_not_dvd.mpr h5d).symm
  have h7 : n.centralBinom.Coprime 7 := (Nat.prime_seven.coprime_iff_not_dvd.mpr h7d).symm
  rw [show 105 = 3 * (5 * 7) by norm_num, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
  exact ⟨h3, h5, h7⟩

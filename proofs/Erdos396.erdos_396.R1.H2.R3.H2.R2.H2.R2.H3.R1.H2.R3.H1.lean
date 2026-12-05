import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R2_H3_R1_H2_R3
import Mathlib

-- Credit: @wqty123

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R2_H3_R1_H2_R3.H1 := by
  intro m p hp hdiv hm
  haveI : Fact p.Prime := ⟨hp⟩
  have h := padicValNat.div (p := p) (b := m) hdiv
  have hle : 1 ≤ padicValNat p m :=
    (padicValNat_dvd_iff_le (p := p) (a := m) (n := 1) hm).mp (by simpa using hdiv)
  omega

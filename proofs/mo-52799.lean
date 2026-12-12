import OMAStatements.S_mo_52799
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_52799.main := by
  intro p v m hp hv hm hB h
  rcases h with ⟨h3,d,hd,he⟩ | ⟨t,d,ht,hd,hs,he,hf⟩
  · have hb : v*(p-2) ≤ m^2 := le_trans (mul_le_mul_of_nonneg_left hd hv.le) he
    have hh : v ≤ 6*m := by
      have hv' : v ≤ 36*(p-2) := by omega
      nlinarith [mul_le_mul_of_nonneg_left hv' hv.le]
    exact ⟨by omega,by omega,fun _ => Or.inl hb⟩
  · by_cases ht1 : t=1
    · have h1 : 1 ≤ d := by omega
      have : v = 1 := by nlinarith
      exact ⟨by omega,by omega,by omega⟩
    · have h2 : 2*(p-1) ≤ m := by
        have : 2 ≤ t := by omega
        nlinarith
      exact ⟨by omega,by omega,by omega⟩

import OMAStatements.S_mo_83889

namespace OMA.P_mo_83889

open OMA.S_mo_83889

theorem disproof : ¬ (type_of% @OMA.S_mo_83889.main) := by
  intro hmain
  have h := hmain 0 0 (by norm_num)
  have hsingle : HasSum (fun n : ℕ => L n 0 * (0 : ℝ) ^ n) 1 := by
    have hfun : (fun n : ℕ => L n 0 * (0 : ℝ) ^ n) = fun n => if n = 0 then (1 : ℝ) else 0 := by
      ext n
      cases n with
      | zero => simp [L]
      | succ n => simp
    rw [hfun]
    exact hasSum_ite_eq 0 (1 : ℝ)
  have heq : (1 : ℝ) = ((0 : ℝ) - 1)⁻¹ * Real.exp (-(0 * 0) / (0 - 1)) :=
    hsingle.unique h
  norm_num at heq

end OMA.P_mo_83889

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_83889.main) :=
  OMA.P_mo_83889.disproof

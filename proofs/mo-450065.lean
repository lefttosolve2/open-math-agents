import OMAStatements.S_mo_450065

namespace OMA.P_mo_450065
open OMA.S_mo_450065 Set

theorem solution :
    let X : ℝ → ℝ := fun t => (1/2:ℝ) - (9/4:ℝ)*t
    X 0 = 1/2 ∧ X 1 < 0 ∧ ∀ t ∈ Icc (0:ℝ) 1,
      X (max (t-1) 0) = 1/2 ∧
      HasDerivAt X (X (max (t-1) 0)*(1-X (max (t-1) 0))*(-9)) t := by
  dsimp only
  refine ⟨by norm_num, by norm_num, fun t ht => ?_⟩
  have hmax : max (t - 1) 0 = 0 := max_eq_right (by linarith [ht.2])
  rw [hmax]
  refine ⟨by norm_num, ?_⟩
  have hd : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) - (9 / 4 : ℝ) * s) (0 - (9 / 4 : ℝ) * 1) t :=
    (hasDerivAt_const t (1 / 2 : ℝ)).sub ((hasDerivAt_id t).const_mul (9 / 4 : ℝ))
  have hval : (0 : ℝ) - (9 / 4 : ℝ) * 1 =
      ((1 / 2 : ℝ) - (9 / 4 : ℝ) * 0) * (1 - ((1 / 2 : ℝ) - (9 / 4 : ℝ) * 0)) * (-9) := by
    norm_num
  rwa [hval] at hd

end OMA.P_mo_450065

theorem OMA.solution : type_of% @OMA.S_mo_450065.main := OMA.P_mo_450065.solution

import OMAReductions.R_Erdos654_erdos_654_variants_general_position_R2

/-!
Bridge for Erdős 654 (general position): if for some natural `m ≥ 1` every large admissible
set has a point with `(m + 3) n < 3 m d(x)` in the naturals, then `c = 1/m` works in the real
statement. Cast the natural inequality to the reals and divide by `3 m`, using
`(1/3 + 1/m) n = (m + 3) n / (3 m)`.
-/

namespace OMAProofErdos654GP

theorem real_of_nat {m n d : ℕ} (hm : 0 < m) (h : (m + 3) * n < 3 * m * d) :
    (1 / 3 + 1 / (m : ℝ)) * (n : ℝ) < (d : ℝ) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hR : ((m : ℝ) + 3) * n < 3 * m * d := by exact_mod_cast h
  have heq : (1 / 3 + 1 / (m : ℝ)) * (n : ℝ) = ((m : ℝ) + 3) * n / (3 * m) := by
    field_simp
  rw [heq, div_lt_iff₀ (by positivity)]
  linarith

end OMAProofErdos654GP

theorem OMA.solution : OMA.R_Erdos654_erdos_654_variants_general_position_R2.H1 := by
  rintro ⟨m, hm, hev⟩
  refine ⟨1 / (m : ℝ), by positivity, ?_⟩
  filter_upwards [hev] with n hn A hA hgp
  obtain ⟨x, hx, hlt⟩ := hn A hA hgp
  exact ⟨x, hx, OMAProofErdos654GP.real_of_nat hm hlt⟩

import OMAStatements.S_arxiv_1911_12041

open OMA.S_arxiv_1911_12041
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_12041.main := by
  intro H K _ _ _ _ _ _ A T γ hγ hγA hcut hf
  obtain ⟨z,hz⟩ := hf
  let r (x : H) := A x - T (A x)
  let d (x : H) := A.adjoint (r x)
  have hcore (x w : H) (hw : T (A w) = A w) :
      ‖r x‖^2 ≤ ⟪d x,x-w⟫_ℝ := by
    have hh := hcut.2 (A x) (A w) hw
    have he₁ : T (A x) - A x = -r x := by simp [r]
    have he₂ : T (A x) - A w = (A x - A w) - r x := by dsimp [r]; abel
    rw [he₁,he₂,inner_neg_left,inner_sub_right,real_inner_self_eq_norm_sq] at hh
    dsimp [d]
    rw [A.adjoint_inner_left, map_sub]
    linarith
  have hfix (w : H) (hw : w - γ • d w = w) : T (A w) = A w := by
    have hzero : γ • d w = 0 := by
      have h := congrArg (fun y => w - y) hw
      simpa using h
    have hd : d w = 0 := (smul_eq_zero.mp hzero).resolve_left hγ.ne'
    have hh := hcore w z hz
    simp only [hd, inner_zero_left] at hh
    have hn : ‖r w‖ = 0 := by nlinarith
    exact (sub_eq_zero.mp (norm_eq_zero.mp hn : r w = 0)).symm
  have hA : 0 < ‖A‖^2 := by
    have hne : ‖A‖ ≠ 0 := fun he => by
      simp [he] at hγA
      exact hγ.not_gt hγA
    positivity
  have hstep : γ * ‖A‖^2 ≤ 1 := ((lt_div_iff₀ hA).mp hγA).le
  have hnorm (x : H) : ‖d x‖ ≤ ‖A‖ * ‖r x‖ := by
    exact (A.adjoint.le_opNorm _).trans_eq (congrArg (fun t : ℝ => t * ‖r x‖)
      (ContinuousLinearMap.adjoint.norm_map A))
  constructor
  · refine ⟨z,?_⟩
    simp [d,r,hz]
  · intro x w hw
    change w - γ • d w = w at hw
    change ⟪(x - γ • d x) - x,(x - γ • d x) - w⟫_ℝ ≤ 0
    have hc := hcore x w (hfix w hw)
    have hdn : ‖d x‖^2 ≤ ‖A‖^2 * ‖r x‖^2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hnorm x) _
    have hs : γ * ‖d x‖^2 ≤ ‖r x‖^2 := by
      calc
        _ ≤ γ * (‖A‖^2 * ‖r x‖^2) := mul_le_mul_of_nonneg_left hdn hγ.le
        _ = (γ * ‖A‖^2) * ‖r x‖^2 := by ring
        _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hstep (sq_nonneg ‖r x‖)
    have he₁ : (x - γ • d x) - x = -(γ • d x) := by abel
    have he₂ : (x - γ • d x) - w = (x - w) - γ • d x := by abel
    rw [he₁,he₂,inner_neg_left,inner_sub_right,real_inner_smul_left,
      real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
    have hh := mul_le_mul_of_nonneg_left (hs.trans hc) hγ.le
    nlinarith only [hh]

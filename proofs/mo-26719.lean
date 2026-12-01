import OMAStatements.S_mo_26719
import Mathlib

private noncomputable def rot : ℂ := ⟨(1 : ℝ) / 2, Real.sqrt 3 / 2⟩
private noncomputable def zparam (t : ℝ) : ℂ :=
  ⟨(1 - t^2) / (1 + t^2), 2*t / (1 + t^2)⟩
private noncomputable def tri (t : ℝ) : Fin 3 → ℂ := ![0, zparam t, zparam t * rot]

private theorem rot_norm : ‖rot‖ = 1 ∧ ‖1 - rot‖ = 1 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  constructor <;> apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <;>
    rw [Complex.sq_norm, Complex.normSq_apply] <;> norm_num [rot] <;> nlinarith

private theorem zparam_norm (t : ℝ) : ‖zparam t‖ = 1 := by
  have hs : ‖zparam t‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp [zparam]
    have h : 0 < 1 + t^2 := by positivity
    field_simp
    nlinarith
  nlinarith [norm_nonneg (zparam t)]

private theorem zparam_inj : Function.Injective zparam := by
  intro x y hxy
  have hinv (t : ℝ) : t = (zparam t).im / (1 + (zparam t).re) := by
    dsimp [zparam]
    field_simp
    ring
  rw [hinv x, hinv y, hxy]

theorem OMA.solution : type_of% @OMA.S_mo_26719.main := by
  refine ⟨![2,0,0], ![2,1,1], ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · norm_num
  · norm_num
  · have hi : Function.Injective tri := by
      intro x y hxy
      apply zparam_inj
      exact congrFun hxy 1
    apply (Set.infinite_range_of_injective hi).mono
    rintro _ ⟨t, rfl⟩
    have hz := zparam_norm t
    have hd : zparam t - zparam t * rot = zparam t * (1 - rot) := by ring
    constructor
    · intro i
      fin_cases i
      · norm_num [tri, Metric.mem_sphere, Complex.dist_eq]
      · norm_num [tri, Metric.mem_sphere, Complex.dist_eq, hz]
      · norm_num [tri, Metric.mem_sphere, Complex.dist_eq, hz, norm_mul, rot_norm.1]
    · change dist 0 (zparam t) = 1 ∧ dist (zparam t) (zparam t * rot) = 1 ∧ dist (zparam t * rot) 0 = 1
      simp [Complex.dist_eq, hd, hz, norm_mul, rot_norm.1, rot_norm.2]

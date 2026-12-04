import OMAStatements.S_mo_322141

namespace OMA.X_mo_322141

open Set OMA.S_mo_322141
open scoped RealInnerProductSpace

theorem quartic_contDiff (n m : ℕ) (M : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ 1 (quartic n m M) := by
  have hc (i : Fin n) : ContDiff ℝ 1 (fun x : Space n => x i) := by
    change ContDiff ℝ 1 ⇑(EuclideanSpace.proj (𝕜 := ℝ) i)
    exact ContinuousLinearMap.contDiff _
  unfold quartic
  apply ContDiff.sum
  intro k _
  apply ContDiff.pow
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  exact ((hc i).mul contDiff_const).mul (hc j)

theorem unit_norm {n : ℕ} (x : Space n) : normSquare n x = 1 ↔ ‖x‖ = 1 := by
  unfold normSquare
  constructor
  · intro h
    have he : (‖x‖ - 1) * (‖x‖ + 1) = 0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (by linarith [norm_nonneg x]))
  · intro h
    simp [h]

theorem constraint_derivative_ne_zero {n : ℕ} {x : Space n} (hx : normSquare n x = 1) :
    fderiv ℝ (normSquare n) x ≠ 0 := by
  intro h
  have he := congrArg (fun L : Space n →L[ℝ] ℝ => L x) h
  have hn := (unit_norm x).mp hx
  change (fderiv ℝ (fun y : Space n => ‖y‖ ^ 2) x) x = 0 at he
  rw [fderiv_norm_sq_apply] at he
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_self_eq_norm_sq, hn] at he
  norm_num at he

theorem maximum_stationary {n : ℕ} {q : Space n → ℝ} {x : Space n} (hx : normSquare n x = 1)
    (ht : ContDiff ℝ 1 q) (hm : IsMaxOn q {y | normSquare n y = 1} x) :
    ∃ c : ℝ, fderiv ℝ q x = c • fderiv ℝ (normSquare n) x := by
  have hlocal : IsLocalExtrOn q {y | normSquare n y = normSquare n x} x := by
    rw [hx]
    exact Or.inr hm.localize
  have hc : HasStrictFDerivAt (normSquare n) (fderiv ℝ (normSquare n) x) x := by
    change HasStrictFDerivAt (fun y : Space n => ‖y‖ ^ 2)
      (fderiv ℝ (fun y : Space n => ‖y‖ ^ 2) x) x
    rw [fderiv_norm_sq_apply]
    exact hasStrictFDerivAt_norm_sq x
  obtain ⟨a, b, hn, hrel⟩ := hlocal.exists_multipliers_of_hasStrictFDerivAt_1d hc
    (ht.contDiffAt.hasStrictFDerivAt (by decide))
  have hb : b ≠ 0 := by
    intro hb
    have ha : a ≠ 0 := fun ha => hn (by simp [ha, hb])
    rw [hb, zero_smul, add_zero] at hrel
    exact constraint_derivative_ne_zero hx ((smul_eq_zero.mp hrel).resolve_left ha)
  refine ⟨-(a/b), ?_⟩
  ext v
  have he := congrArg (fun L : Space n →L[ℝ] ℝ => L v) hrel
  simp only [add_apply, smul_apply, smul_eq_mul, zero_apply] at he ⊢
  field_simp
  linarith

theorem best (n m : ℕ) (hn : 0 < n) (M : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    let sphere := {x : Space n | normSquare n x = 1}
    let q := quartic n m M
    ¬ Convex ℝ sphere ∧
    ∃ x ∈ sphere, IsGreatest (q '' sphere) (q x) ∧
      IsGreatest (q '' {y ∈ sphere | ∃ c : ℝ,
        fderiv ℝ q y = c • fderiv ℝ (normSquare n) y}) (q x) := by
  let sphere := {x : Space n | normSquare n x = 1}
  let q := quartic n m M
  let v : Space n := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have hv : v ∈ sphere := (unit_norm v).mpr (by simp [v])
  have hv' : -v ∈ sphere := (unit_norm (-v)).mpr (by simp [v])
  have hs : sphere = Metric.sphere (0 : Space n) 1 := by
    ext x
    simp only [sphere, mem_ofPred_eq, Metric.mem_sphere, dist_zero_right, unit_norm]
  have hcompact : IsCompact sphere := hs.symm ▸ isCompact_sphere _ _
  have hq := quartic_contDiff n m M
  obtain ⟨x, hx, hxmax⟩ := hcompact.exists_isMaxOn ⟨v, hv⟩ hq.continuous.continuousOn
  refine ⟨?_, x, hx, ⟨⟨x, hx, rfl⟩, ?_⟩, ⟨⟨x, ⟨hx, ?_⟩, rfl⟩, ?_⟩⟩
  · intro hcv
    have hz := hcv.midpoint_mem hv hv'
    have he : midpoint ℝ v (-v) = 0 := by simp [midpoint_eq_smul_add]
    rw [he] at hz
    simp [sphere, normSquare] at hz
  · rintro _ ⟨y, hy, rfl⟩
    exact hxmax hy
  · exact maximum_stationary hx hq hxmax
  · rintro _ ⟨y, hy, rfl⟩
    exact hxmax hy.1

end OMA.X_mo_322141

theorem OMA.solution : type_of% @OMA.S_mo_322141.main := by
  exact OMA.X_mo_322141.best

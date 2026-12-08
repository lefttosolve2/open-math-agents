import OMAStatements.S_mo_113979

open Matrix Filter

namespace OMA.X_mo_113979

noncomputable def detNormRep (n : ℕ) : GL (Fin n) ℂ →* ℂˣ where
  toFun A := Units.mk0 ((‖(A : Matrix (Fin n) (Fin n) ℂ).det‖ : ℝ) : ℂ)
    (by simpa using (GeneralLinearGroup.det_ne_zero A))
  map_one' := Units.ext (by simp)
  map_mul' A B := Units.ext (by
    change ((‖((A : Matrix (Fin n) (Fin n) ℂ) * (B : Matrix (Fin n) (Fin n) ℂ)).det‖ : ℝ) : ℂ) =
      ((‖(A : Matrix (Fin n) (Fin n) ℂ).det‖ : ℝ) : ℂ) *
        ((‖(B : Matrix (Fin n) (Fin n) ℂ).det‖ : ℝ) : ℂ)
    rw [Matrix.det_mul, norm_mul, Complex.ofReal_mul])

def shear (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1, z; 0, 1]

theorem shear_zero : shear 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shear]

theorem shear_mul (a b : ℂ) : shear a * shear b = shear (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shear, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

noncomputable def detLogRep (n : ℕ) : GL (Fin n) ℂ →* GL (Fin 2) ℂ where
  toFun A := GeneralLinearGroup.mkOfDetNeZero
    (shear ((Real.log ‖(A : Matrix (Fin n) (Fin n) ℂ).det‖ : ℝ) : ℂ))
    (by simp [shear, Matrix.det_fin_two])
  map_one' := Units.ext (by
    change shear ((Real.log ‖(1 : Matrix (Fin n) (Fin n) ℂ).det‖ : ℝ) : ℂ) = 1
    simp [shear_zero])
  map_mul' A B := Units.ext (by
    change shear ((Real.log ‖((A : Matrix (Fin n) (Fin n) ℂ) *
      (B : Matrix (Fin n) (Fin n) ℂ)).det‖ : ℝ) : ℂ) = shear _ * shear _
    rw [Matrix.det_mul, norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr (GeneralLinearGroup.det_ne_zero A))
        (norm_ne_zero_iff.mpr (GeneralLinearGroup.det_ne_zero B)),
      Complex.ofReal_add, shear_mul])

/-- A complex derivative of a real-valued function has zero real part, by testing the imaginary direction. -/
theorem noComplexDeriv {f : ℂ → ℂ} (hreal : ∀ z, (f z).im = 0)
    {b : ℝ} (hb : b ≠ 0) (hline : HasDerivAt (fun x : ℝ => (f x).re) b 1) :
    ¬ DifferentiableAt ℂ f 1 := by
  intro h
  let d := deriv f 1
  have hd : HasDerivAt f d 1 := h.hasDerivAt
  have heval := Complex.imCLM.hasFDerivAt.comp (1 : ℂ) hd.complexToReal_fderiv
  have hzero : Complex.imCLM ∘ f = fun _ => 0 := funext hreal
  rw [hzero] at heval
  have hzeroMap := heval.unique (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (1 : ℂ))
  have hdre := congrArg (fun m : ℂ →L[ℝ] ℝ => m Complex.I) hzeroMap
  change (d * Complex.I).im = 0 at hdre
  simp [Complex.mul_im] at hdre
  have hline' : HasDerivAt (fun x : ℝ => (f x).re) d.re 1 := hd.real_of_complex
  exact hb ((hline.unique hline').trans hdre)

theorem scalarDet_norm (n : ℕ) (t : ℂ) :
    ‖(t • (1 : Matrix (Fin n) (Fin n) ℂ)).det‖ = ‖t‖ ^ n := by
  simp [norm_pow]

theorem realLine_norm (n : ℕ) :
    HasDerivAt
      (fun x : ℝ => ‖((x : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).det‖)
      (n : ℝ) 1 := by
  have hpow : HasDerivAt (fun x : ℝ => x ^ n) (n : ℝ) 1 := by
    simpa using hasDerivAt_pow n (1 : ℝ)
  apply hpow.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds (zero_lt_one : 0 < (1 : ℝ))] with x hx
  simp [Complex.norm_real, abs_of_pos hx]

theorem realLine_log (n : ℕ) :
    HasDerivAt (fun x : ℝ =>
      Real.log ‖((x : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).det‖)
      (n : ℝ) 1 := by
  simpa [scalarDet_norm] using (realLine_norm n).log (by simp)

theorem results : ∀ n : ℕ, 1 ≤ n →
    (∃ χ : GL (Fin n) ℂ →* ℂˣ,
        ∀ A : GL (Fin n) ℂ, (χ A : ℂ) = ((‖(A : Matrix (Fin n) (Fin n) ℂ).det‖ : ℝ) : ℂ)) ∧
      (∃ ρ : GL (Fin n) ℂ →* GL (Fin 2) ℂ,
        ∀ A : GL (Fin n) ℂ, (ρ A : Matrix (Fin 2) (Fin 2) ℂ) =
          !![1, ((Real.log ‖(A : Matrix (Fin n) (Fin n) ℂ).det‖ : ℝ) : ℂ); 0, 1]) ∧
      ¬ DifferentiableAt ℂ
          (fun t : ℂ => ((‖(t • (1 : Matrix (Fin n) (Fin n) ℂ)).det‖ : ℝ) : ℂ)) 1 ∧
      ¬ DifferentiableAt ℂ
          (fun t : ℂ => ((Real.log ‖(t • (1 : Matrix (Fin n) (Fin n) ℂ)).det‖ : ℝ) : ℂ)) 1 := by
  intro n hn
  have hne : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hn)
  refine ⟨⟨detNormRep n, fun _ => rfl⟩, ⟨detLogRep n, fun _ => rfl⟩, ?_, ?_⟩
  · apply noComplexDeriv (fun _ => Complex.ofReal_im _) hne
    simpa only [Complex.ofReal_re] using realLine_norm n
  · apply noComplexDeriv (fun _ => Complex.ofReal_im _) hne
    simpa only [Complex.ofReal_re] using realLine_log n

end OMA.X_mo_113979

theorem OMA.solution : type_of% @OMA.S_mo_113979.main := by
  exact OMA.X_mo_113979.results

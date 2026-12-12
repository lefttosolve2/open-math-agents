import OMAStatements.S_mo_297439

-- Kernel-checked exact proof.
theorem OMA.solution : type_of% @OMA.S_mo_297439.main := by
  intro z w
  have hnorm : (z * star w).re ^ 2 + (z * star w).im ^ 2 =
      Complex.normSq z * Complex.normSq w := by
    calc
      _ = Complex.normSq (z * star w) := by rw [Complex.normSq_apply]; ring
      _ = Complex.normSq z * Complex.normSq w := by
        rw [Complex.normSq_mul]
        simpa using congrArg (fun t : ℝ => Complex.normSq z * t) (Complex.normSq_conj w)
  nlinarith [hnorm]



import OMAStatements.S_mo_281072
open OMA.S_mo_281072 MvPolynomial
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281072.main) := by
  classical
  intro h
  let f : Chart ℝ 2 →ₐ[ℝ] ℝ := aeval (fun _ => 0)
  let g : Chart ℝ 2 →ₐ[ℝ] ℂ := aeval (fun j => if j = 0 then Complex.I else 0)
  have hf : Function.Surjective f := fun r => ⟨C r, aeval_C _ _⟩
  have hg : Function.Surjective g := by
    intro z
    refine ⟨C z.re + C z.im * X 0, ?_⟩
    simp [g]
  have hm := RingHom.ker_isMaximal_of_surjective f hf
  have hn := RingHom.ker_isMaximal_of_surjective g hg
  let p : PrimeSpectrum (Chart ℝ 2) := ⟨RingHom.ker f, hm.isPrime⟩
  let q : PrimeSpectrum (Chart ℝ 2) := ⟨RingHom.ker g, hn.isPrime⟩
  have E := h ℝ 2 (le_refl 2) {p} {q}
    (by simpa using (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).2 hm)
    (by simpa using (PrimeSpectrum.isClosed_singleton_iff_isMaximal q).2 hn) (by simp)
  rw [show vanishing {p} = RingHom.ker f from by simp [vanishing, p],
    show vanishing {q} = RingHom.ker g from by simp [vanishing, q]] at E
  obtain ⟨a⟩ := E
  let b : ℂ ≃+* ℝ := ((RingHom.quotientKerEquivOfSurjective (f := g.toRingHom) hg).symm.trans a.symm.toRingEquiv).trans (RingHom.quotientKerEquivOfSurjective (f := f.toRingHom) hf)
  have hb := congrArg b Complex.I_mul_I
  rw [map_mul, map_neg, map_one] at hb
  nlinarith [sq_nonneg (b Complex.I)]

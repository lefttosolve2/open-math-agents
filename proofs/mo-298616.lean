import OMAStatements.S_mo_298616

theorem OMA.solution : type_of% @OMA.S_mo_298616.main := by
  intro σ μ g hσc hμc hgc hσ β a c d p q M v f
  have hσ2 : ∀ x, (σ x)^2 ≠ 0 := fun x => pow_ne_zero 2 (hσ x)
  have hp : Continuous p := Continuous.div (by fun_prop) (by fun_prop) hσ2
  have hq : Continuous q := Continuous.div (by fun_prop) (by fun_prop) hσ2
  have hI : ∀ x, HasDerivAt (fun x => ∫ t in a..x, p t) (p x) x :=
    fun x => (hp.integral_hasStrictDerivAt a x).hasDerivAt
  have hM : ∀ x, HasDerivAt M (M x * p x) x := fun x => (hI x).exp
  have hMc : Continuous M := continuous_iff_continuousAt.2 fun x => (hM x).continuousAt
  have hMpos : ∀ x, 0 < M x := fun x => Real.exp_pos _
  have hMq : Continuous (fun t => M t * q t) := hMc.mul hq
  have hJ : ∀ x, HasDerivAt (fun x => ∫ t in a..x, M t * q t) (M x * q x) x :=
    fun x => (hMq.integral_hasStrictDerivAt a x).hasDerivAt
  have hv : ∀ x, HasDerivAt v
      (((M x * q x) * M x - (d + ∫ t in a..x, M t * q t) * (M x * p x)) / (M x)^2) x :=
    fun x => ((hJ x).const_add d).div (hM x) (hMpos x).ne'
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun x => (hv x).continuousAt
  have hf : ∀ x, HasDerivAt f (v x) x := fun x =>
    ((hvc.integral_hasStrictDerivAt a x).hasDerivAt).const_add c
  have hdf : deriv f = v := funext fun x => (hf x).deriv
  have hM0 : M a = 1 := by simp [M]
  refine ⟨by simp [f], ?_, ?_⟩
  · rw [hdf]
    simp [v, hM0]
  · intro x
    rw [hdf, (hv x).deriv]
    have hMx := (hMpos x).ne'
    have hσx := hσ x
    have hvx : v x = (d + ∫ t in a..x, M t * q t) / M x := rfl
    have hpx : p x = 2 * μ x / (σ x)^2 := rfl
    have hqx : q x = 2 * (β - g x) / (σ x)^2 := rfl
    rw [hvx, hpx, hqx]
    field_simp
    ring

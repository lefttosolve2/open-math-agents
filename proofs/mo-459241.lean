import OMAStatements.S_mo_459241

/-!
# Smooth affine `k`-algebra with a faithful involution fixing an isolated `k`-point

-- Credit: @Oceanswave

Take the smooth 0-dimensional affine `k`-algebra `R = Fin 3 → k` with the involution `g` swapping
coordinates `0` and `1` and fixing coordinate `2`. Then `g ≠ 1`, `g * g = 1`, and the projection
`x : R →ₐ[k] k` onto coordinate `2` is a `g`-fixed `k`-point whose corresponding prime `p₂`
equals the entire basic open set `PrimeSpectrum.basicOpen (Pi.single 2 1)`. Every dense open
subset of `PrimeSpectrum R` meets this nonempty open singleton, hence contains `p₂`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_459241.main := by
  intro k _ _ _ _ _
  have hsmooth : Algebra.Smooth k (Fin 3 → k) :=
    ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  let σ : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1
  let g : (Fin 3 → k) ≃ₐ[k] (Fin 3 → k) :=
    { toFun := fun v i => v (σ i)
      invFun := fun v i => v (σ i)
      left_inv := fun v => by
        ext i
        fin_cases i <;> simp [σ]
      right_inv := fun v => by
        ext i
        fin_cases i <;> simp [σ]
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hg_ne : g ≠ 1 := by
    intro h
    let e0 : Fin 3 → k := Pi.single (0 : Fin 3) (1 : k)
    have hval : g e0 1 = (1 : (Fin 3 → k) ≃ₐ[k] (Fin 3 → k)) e0 1 :=
      congrFun (congrArg (fun φ : (Fin 3 → k) ≃ₐ[k] (Fin 3 → k) => φ e0) h) 1
    have hL : g e0 1 = 1 := by
      change e0 (σ 1) = 1
      have hσ1 : σ 1 = 0 := Equiv.swap_apply_right (0 : Fin 3) 1
      rw [hσ1]
      simp [e0]
    have hR : (1 : (Fin 3 → k) ≃ₐ[k] (Fin 3 → k)) e0 1 = 0 := by
      change e0 1 = 0
      simp [e0]
    rw [hL, hR] at hval
    exact one_ne_zero hval
  have hg_sq : g * g = 1 := by
    ext v i
    change v (σ (σ i)) = v i
    fin_cases i <;> simp [σ]
  let x : (Fin 3 → k) →ₐ[k] k := Pi.evalAlgHom k (fun _ : Fin 3 => k) (2 : Fin 3)
  have hxg : x.comp g.toAlgHom = x := by
    ext v
    change v (σ 2) = v 2
    have hσ2 : σ 2 = 2 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    rw [hσ2]
  refine ⟨Fin 3 → k, inferInstance, inferInstance, hsmooth, g, hg_ne, hg_sq, ?_⟩
  intro U _ hU_dense
  refine ⟨x, ?_, hxg⟩
  let p₂ : PrimeSpectrum (Fin 3 → k) := PrimeSpectrum.comap x.toRingHom ⟨⊥, Ideal.isPrime_bot⟩
  let e₂ : Fin 3 → k := Pi.single (2 : Fin 3) (1 : k)
  have hp₂_mem_iff : ∀ v : Fin 3 → k, v ∈ p₂.asIdeal ↔ v 2 = 0 := by
    intro v
    simp [p₂, x]
  have hp₂_basic : p₂ ∈ (PrimeSpectrum.basicOpen e₂ : Set (PrimeSpectrum (Fin 3 → k))) := by
    change e₂ ∉ p₂.asIdeal
    rw [hp₂_mem_iff]
    simp [e₂]
  have huniq : ∀ q : PrimeSpectrum (Fin 3 → k),
      q ∈ (PrimeSpectrum.basicOpen e₂ : Set (PrimeSpectrum (Fin 3 → k))) → q = p₂ := by
    intro q hq
    have hq_not : e₂ ∉ q.asIdeal := hq
    apply PrimeSpectrum.ext
    ext v
    rw [hp₂_mem_iff]
    constructor
    · intro hv
      by_contra hv2
      let w : Fin 3 → k := fun _ => (v 2)⁻¹
      have he2 : e₂ = (w * e₂) * v := by
        ext i
        fin_cases i
        · simp [e₂, w]
        · simp [e₂, w]
        · simp [e₂, w, inv_mul_cancel₀ hv2]
      have hmem : e₂ ∈ q.asIdeal := by
        rw [he2]
        exact q.asIdeal.mul_mem_left (w * e₂) hv
      exact hq_not hmem
    · intro hv2
      have hmul0 : e₂ * v = 0 := by
        ext i
        fin_cases i
        · simp [e₂]
        · simp [e₂]
        · simp [e₂, hv2]
      have hmem0 : e₂ * v ∈ q.asIdeal := by
        rw [hmul0]
        exact q.asIdeal.zero_mem
      exact (q.isPrime.mem_or_mem hmem0).resolve_left hq_not
  obtain ⟨q, hq_basic, hqU⟩ := hU_dense.inter_open_nonempty
    (PrimeSpectrum.basicOpen e₂ : Set (PrimeSpectrum (Fin 3 → k)))
    PrimeSpectrum.isOpen_basicOpen ⟨p₂, hp₂_basic⟩
  rwa [huniq q hq_basic] at hqU

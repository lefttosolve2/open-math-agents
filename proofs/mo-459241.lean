import OMAStatements.S_mo_459241

theorem OMA.solution : type_of% @OMA.S_mo_459241.main := by
  intro k _ _ p _ _
  let R := Fin 3 → k
  let e : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let g : R ≃ₐ[k] R := AlgEquiv.piCongrLeft' k (fun _ : Fin 3 => k) e
  let x : R →ₐ[k] k := Pi.evalAlgHom k (fun _ : Fin 3 => k) 2
  have hg (r : R) (i : Fin 3) : g r i = r (e.symm i) := rfl
  have h0 : e.symm 0 = 1 := by simp [e]
  have h2 : e.symm 2 = 2 := by decide
  refine ⟨R, inferInstance, inferInstance, inferInstance, g, ?_, ?_, ?_⟩
  · intro he
    let r : R := Pi.single 0 1
    have h := congrArg (fun a : R ≃ₐ[k] R => a r 0) he
    change g r 0 = r 0 at h
    rw [hg, h0] at h
    have h' : (0 : k) = 1 := by simpa [r] using h
    exact zero_ne_one h'
  · ext r i
    change g (g r) i = r i
    rw [hg, hg]
    congr 1
    simp [e]
  · intro U _ hU
    let q : PrimeSpectrum k := ⟨⊥, Ideal.isPrime_bot⟩
    let z : PrimeSpectrum R := PrimeSpectrum.comap x.toRingHom q
    have hopen : IsOpen ({z} : Set (PrimeSpectrum R)) := by
      have h := (PrimeSpectrum.isOpenEmbedding_sigmaToPi
        (fun _ : Fin 3 => k)).isOpenMap
      have hcomponent : IsOpen (Set.range (Sigma.mk (β := fun _ : Fin 3 => PrimeSpectrum k) 2)) :=
        isOpen_range_sigmaMk
      have himage := h _ hcomponent
      convert himage using 1
      ext y
      constructor
      · rintro rfl
        exact ⟨⟨2, q⟩, ⟨q, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
        rw [Subsingleton.elim a q]
        rfl
    have hinter := hU.inter_open_nonempty {z} hopen ⟨z, rfl⟩
    obtain ⟨y, hy, hyU⟩ := hinter
    have hyz : y = z := hy
    refine ⟨x, ?_, ?_⟩
    · change z ∈ U
      rwa [hyz] at hyU
    ·
      ext r
      change g r 2 = r 2
      rw [hg, h2]

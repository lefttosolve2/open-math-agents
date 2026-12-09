import OMAStatements.S_mo_366503

open OMA.S_mo_366503 MvPolynomial

noncomputable def ys : Fin 4 → MvPolynomial (Fin 2) ℂ :=
  ![X 0 ^ 2 - X 0 * X 1, X 0 ^ 2 - 2 * (X 0 * X 1),
    X 0 ^ 2 - 3 * (X 0 * X 1) + 2 * X 1 ^ 2, X 1 ^ 2]

noncomputable def phi : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ := aeval ys

noncomputable def qq : Fin 4 → ℂ := ![0, 0, 0, 1]

lemma ys_hom (i : Fin 4) : (ys i).IsHomogeneous 2 := by
  have hx0 : (X 0 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 1 := isHomogeneous_X ℂ 0
  have hx1 : (X 1 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 1 := isHomogeneous_X ℂ 1
  have h00 : (X 0 ^ 2 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 2 := by
    simpa using hx0.pow 2
  have h01 : (X 0 * X 1 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 2 := hx0.mul hx1
  have h11 : (X 1 ^ 2 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 2 := by
    simpa using hx1.pow 2
  have hc : ∀ (a : ℂ) (p : MvPolynomial (Fin 2) ℂ), p.IsHomogeneous 2 →
      (C a * p).IsHomogeneous 2 := by
    intro a p hp
    simpa using (isHomogeneous_C (Fin 2) a).mul hp
  have h2c : (C (2 : ℂ) : MvPolynomial (Fin 2) ℂ) = 2 := map_ofNat C 2
  have h3c : (C (3 : ℂ) : MvPolynomial (Fin 2) ℂ) = 3 := map_ofNat C 3
  have hc2 : ∀ p : MvPolynomial (Fin 2) ℂ, p.IsHomogeneous 2 → ((2 : MvPolynomial (Fin 2) ℂ) * p).IsHomogeneous 2 := by
    intro p hp
    rw [← h2c]
    exact hc 2 p hp
  have hc3 : ∀ p : MvPolynomial (Fin 2) ℂ, p.IsHomogeneous 2 → ((3 : MvPolynomial (Fin 2) ℂ) * p).IsHomogeneous 2 := by
    intro p hp
    rw [← h3c]
    exact hc 3 p hp
  fin_cases i
  · exact h00.sub h01
  · exact h00.sub (hc2 _ h01)
  · exact (h00.sub (hc3 _ h01)).add (hc2 _ h11)
  · exact h11

lemma eval_phi (f : MvPolynomial (Fin 4) ℂ) (v : Fin 2 → ℂ) :
    eval v (phi f) = eval (fun i => eval v (ys i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [phi]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp [phi] at hp ⊢; rw [hp]; exact Or.inl rfl

lemma eval_congr_vars (f : MvPolynomial (Fin 4) ℂ) (u w : Fin 4 → ℂ)
    (hu : ∀ i ∈ f.vars, u i = w i) : eval u f = eval w f :=
  eval₂Hom_congr' rfl (fun i hi _ => hu i hi) rfl

lemma phi_hom_comp (f : MvPolynomial (Fin 4) ℂ) (d : ℕ) :
    phi (homogeneousComponent d f) ∈ homogeneousSubmodule (Fin 2) ℂ (2 * d) := by
  have h := (homogeneousComponent_isHomogeneous d f)
  have := IsHomogeneous.aeval h ys ys_hom
  exact this

lemma phi_comp (f : MvPolynomial (Fin 4) ℂ) (hf : phi f = 0) (d : ℕ) :
    phi (homogeneousComponent d f) = 0 := by
  have key : homogeneousComponent (2 * d) (phi f) = phi (homogeneousComponent d f) := by
    calc homogeneousComponent (2 * d) (phi f)
        = homogeneousComponent (2 * d)
            (phi (∑ e ∈ Finset.range (f.totalDegree + 1), homogeneousComponent e f)) := by
          rw [sum_homogeneousComponent]
      _ = ∑ e ∈ Finset.range (f.totalDegree + 1),
            homogeneousComponent (2 * d) (phi (homogeneousComponent e f)) := by
          simp only [map_sum]
      _ = ∑ e ∈ Finset.range (f.totalDegree + 1),
            (if d = e then phi (homogeneousComponent e f) else 0) := by
          apply Finset.sum_congr rfl
          intro e _
          rw [homogeneousComponent_of_mem (phi_hom_comp f e)]
          by_cases h : d = e
          · simp [h]
          · have : ¬ (2 * d = 2 * e) := fun h' => h (by omega)
            simp [h, this]
      _ = phi (homogeneousComponent d f) := by
          rw [Finset.sum_ite_eq]
          split_ifs with h
          · rfl
          · have : f.totalDegree < d := by
              simp only [Finset.mem_range, not_lt] at h
              omega
            rw [homogeneousComponent_eq_zero d f this, map_zero]
  rw [← key, hf, map_zero]

noncomputable def gg : MvPolynomial (Fin 4) ℂ :=
  (X 0 - X 1) * (X 0 - X 1) - (X 0 + X 0 - X 1) * X 3

lemma gg_mem : gg ∈ RingHom.ker phi := by
  simp only [RingHom.mem_ker, gg, phi, map_add, map_sub, map_mul, aeval_X, ys]
  simp
  ring

lemma gg_supp : gg ∈ supported ℂ (({0, 1, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
  have h0 : (X 0 : MvPolynomial (Fin 4) ℂ) ∈ supported ℂ (({0, 1, 3} : Finset (Fin 4)) : Set (Fin 4)) :=
    X_mem_supported.mpr (by simp)
  have h1 : (X 1 : MvPolynomial (Fin 4) ℂ) ∈ supported ℂ (({0, 1, 3} : Finset (Fin 4)) : Set (Fin 4)) :=
    X_mem_supported.mpr (by simp)
  have h3 : (X 3 : MvPolynomial (Fin 4) ℂ) ∈ supported ℂ (({0, 1, 3} : Finset (Fin 4)) : Set (Fin 4)) :=
    X_mem_supported.mpr (by simp)
  unfold gg
  exact Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (Subalgebra.sub_mem _ h0 h1)
    (Subalgebra.sub_mem _ h0 h1)) (Subalgebra.mul_mem _
    (Subalgebra.sub_mem _ (Subalgebra.add_mem _ h0 h0) h1) h3)

lemma gg_ne : gg ≠ 0 := by
  intro h
  have := congrArg (eval (![1, 0, 0, 0] : Fin 4 → ℂ)) h
  simp [gg] at this

theorem OMA.solution : type_of% @OMA.S_mo_366503.main := by
  refine ⟨RingHom.ker phi, RingHom.ker_isPrime _, ?_, ?_⟩
  · intro f hf d
    exact phi_comp f hf d
  intro h
  have hl : (X 2 - 2 * X 1 + X 0 - 2 * X 3 : MvPolynomial (Fin 4) ℂ) ∈ RingHom.ker phi := by
    simp only [RingHom.mem_ker, phi, map_add, map_sub, map_mul, aeval_X, ys, map_ofNat]
    simp
    ring
  rw [← h] at hl
  have hle : circuitIdeal (RingHom.ker phi) ≤ RingHom.ker (eval qq) := by
    apply Ideal.span_le.mpr
    rintro f ⟨C, hC, ⟨hfP, hfs⟩, -, -⟩
    have hne : ¬ (∀ i, i ∈ C) := by
      intro hall
      have hCu : C = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
      have hsub : ({0, 1, 3} : Finset (Fin 4)) ⊂ C := by
        rw [hCu]
        decide
      exact gg_ne (hC.2 _ hsub gg ⟨gg_mem, gg_supp⟩)
    obtain ⟨k, hk⟩ : ∃ k, k ∉ C := by
      push Not at hne
      exact hne
    have hex : ∃ v : Fin 2 → ℂ, ∀ i ∈ C, eval v (ys i) = qq i := by
      fin_cases k
      · refine ⟨![2, 1], fun i hi => ?_⟩
        fin_cases i
        · exact absurd hi hk
        · (simp [ys, qq]; norm_num)
        · (simp [ys, qq]; norm_num)
        · simp [ys, qq]
      · refine ⟨![1, 1], fun i hi => ?_⟩
        fin_cases i
        · simp [ys, qq]
        · exact absurd hi hk
        · (simp [ys, qq]; norm_num)
        · simp [ys, qq]
      · refine ⟨![0, 1], fun i hi => ?_⟩
        fin_cases i
        · simp [ys, qq]
        · simp [ys, qq]
        · exact absurd hi hk
        · simp [ys, qq]
      · refine ⟨![0, 0], fun i hi => ?_⟩
        fin_cases i
        · simp [ys, qq]
        · simp [ys, qq]
        · simp [ys, qq]
        · exact absurd hi hk
    obtain ⟨v, hv⟩ := hex
    have hvars : f.vars ⊆ C := by
      have := (mem_supported.mp hfs)
      exact_mod_cast this
    have e1 := eval_phi f v
    have hp : phi f = 0 := hfP
    rw [hp, map_zero] at e1
    change eval qq f = 0
    rw [← eval_congr_vars f (fun i => eval v (ys i)) qq (fun i hi => hv i (hvars hi))]
    exact e1.symm
  have hrad : (circuitIdeal (RingHom.ker phi)).radical ≤ RingHom.ker (eval qq) :=
    (Ideal.IsPrime.radical_le_iff (RingHom.ker_isPrime _)).mpr hle
  have := hrad hl
  rw [RingHom.mem_ker] at this
  simp [qq] at this

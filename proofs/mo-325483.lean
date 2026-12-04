import OMAStatements.S_mo_325483

open OMA.S_mo_325483
open AlgebraicGeometry CategoryTheory Polynomial

lemma oma_components_homotopic (T U : Type) [TopologicalSpace T] [TopologicalSpace U]
    (g h : C(T, U)) (hh : g.Homotopic h) : components g = components h := by
  rcases hh with ⟨H⟩
  funext x
  refine Quotient.inductionOn x ?_
  intro t
  apply Quotient.sound
  change Joined (g t) (h t)
  exact ⟨H.evalAt t⟩

lemma oma_components_conjugate {A B : Type} [CommRing A] [CommRing B]
    (f : Aff A ⟶ Aff B) (x : ZerothHomotopy (Points A)) :
    components (evalPoints f) (components (conjugate A) x) =
      components (conjugate B) (components (evalPoints f) x) := by
  refine Quotient.inductionOn x ?_
  intro p
  rfl

lemma oma_transport (A B T U : Type) [CommRing A] [CommRing B]
    [TopologicalSpace T] [TopologicalSpace U]
    (g : C(T, U)) (a : ZerothHomotopy T ≃ ZerothHomotopy (Points A))
    (b : ZerothHomotopy U ≃ ZerothHomotopy (Points B))
    (h : ∃ f : Aff A ⟶ Aff B, ∀ t,
      b (components g t) = components (evalPoints f) (a t))
    (x : ZerothHomotopy (Points A)) :
    b (components g (a.symm (components (conjugate A) x))) =
      components (conjugate B) (b (components g (a.symm x))) := by
  obtain ⟨f, hf⟩ := h
  simp only [hf, Equiv.apply_symm_apply]
  exact oma_components_conjugate f x

noncomputable def oma_root : R :=
  AdjoinRoot.root (X ^ 2 + 1 : ℤ[X])

noncomputable def oma_point : Points R :=
  AdjoinRoot.lift (Int.castRingHom ℂ) Complex.I (by simp [Complex.I_sq])

lemma oma_root_sq : oma_root ^ 2 + 1 = 0 := by
  change (AdjoinRoot.mk (X ^ 2 + 1 : ℤ[X]) X) ^ 2 + 1 = 0
  rw [← map_pow, ← (AdjoinRoot.mk (X ^ 2 + 1 : ℤ[X])).map_one, ← map_add]
  exact AdjoinRoot.mk_self

lemma oma_coord_sq (p : Points R) : (p oma_root) ^ 2 + 1 = 0 := by
  simpa only [map_add, map_pow, map_one, map_zero] using congrArg p oma_root_sq

lemma oma_coord_im (p : Points R) : (p oma_root).im ≠ 0 := by
  intro hi
  have hr := congrArg Complex.re (oma_coord_sq p)
  rw [pow_two, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re, hi] at hr
  nlinarith [sq_nonneg (p oma_root).re]

lemma oma_conjugate_ne (x : ZerothHomotopy (Points R)) :
    x ≠ components (conjugate R) x := by
  refine Quotient.inductionOn x ?_
  intro p hp
  change Quotient.mk _ p = Quotient.mk _ (conjugate R p) at hp
  have hj : Joined p (conjugate R p) := Quotient.exact hp
  rcases hj with ⟨γ⟩
  let k : unitInterval → ℝ := fun t => (γ t oma_root).im
  have hk : Continuous k :=
    Complex.continuous_im.comp (((continuous_apply oma_root).comp continuous_induced_dom).comp
      γ.continuous)
  have hzero : (0 : ℝ) ∈ Set.range k := by
    have hc := isPreconnected_range hk
    have h₀ : (p oma_root).im ∈ Set.range k := ⟨0, by simp [k]⟩
    have h₁ : -(p oma_root).im ∈ Set.range k := ⟨1, by
      simp only [k, Path.target]
      change (star (p oma_root)).im = _
      exact Complex.conj_im _⟩
    rcases le_total (p oma_root).im 0 with hneg | hpos
    · exact hc.ordConnected.out h₀ h₁ ⟨hneg, by linarith⟩
    · exact hc.ordConnected.out h₁ h₀ ⟨by linarith, hpos⟩
  obtain ⟨t, ht⟩ := hzero
  exact oma_coord_im (γ t) ht

lemma oma_components_const {T U : Type} [TopologicalSpace T] [TopologicalSpace U]
    (p : U) (t : ZerothHomotopy T) :
    components (ContinuousMap.const T p) t = ZerothHomotopy.mk p := by
  refine Quotient.inductionOn t ?_
  intro x
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_325483.main := by
  refine ⟨oma_components_homotopic, oma_transport, ?_⟩
  refine ⟨oma_point, ?_⟩
  rintro ⟨a, b, f, hf⟩
  have he := oma_transport R R (Points R) (Points R) (ContinuousMap.const (Points R) oma_point)
    a b ⟨f, hf⟩ (ZerothHomotopy.mk oma_point)
  simp only [oma_components_const] at he
  exact oma_conjugate_ne _ he

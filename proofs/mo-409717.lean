import OMAStatements.S_mo_409717

-- Problem: Multivariate essential singularities (mo-409717)
-- Upstream: statements/mo-409717.lean (declaration OMA.S_mo_409717.main)
-- Credit: @eoin-or

open Filter
open scoped Topology

namespace Mo409717Proof

open OMA.S_mo_409717

private noncomputable def g0 : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0

private noncomputable def f0 : (Fin 2 → ℂ) → ℂ :=
  fun x => Complex.sin (x 1) * Complex.exp ((x 0)⁻¹)

private lemma g0_ne_zero : g0 ≠ 0 := MvPolynomial.X_ne_zero 0

private lemma g0_irreducible : Irreducible g0 := by
  let e := MvPolynomial.finSuccEquiv ℂ 1
  have he : e g0 = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
  have hirr : Irreducible (e g0) := he ▸ Polynomial.irreducible_X
  refine ⟨fun hu => hirr.not_isUnit (hu.map e.toRingHom), fun a b hab => ?_⟩
  have hmul : e g0 = e a * e b := by rw [hab, map_mul]
  rcases hirr.isUnit_or_isUnit hmul with ha | hb
  · left
    have h1 := ha.map e.symm.toRingHom
    simpa using h1
  · right
    have h1 := hb.map e.symm.toRingHom
    simpa using h1

private lemma f0_analyticOnNhd : AnalyticOnNhd ℂ f0 (offZero g0) := by
  intro x hx
  have hx0 : x 0 ≠ 0 := by
    simpa [offZero, g0] using hx
  have hproj0 : AnalyticAt ℂ (fun y : Fin 2 → ℂ => y 0) x :=
    (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)).analyticAt x
  have hproj1 : AnalyticAt ℂ (fun y : Fin 2 → ℂ => y 1) x :=
    (ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)).analyticAt x
  have hsin : AnalyticAt ℂ (fun y : Fin 2 → ℂ => Complex.sin (y 1)) x :=
    AnalyticAt.comp (f := fun y : Fin 2 → ℂ => y 1) (g := Complex.sin)
      Complex.analyticAt_sin hproj1
  have hinv : AnalyticAt ℂ (fun y : Fin 2 → ℂ => (y 0)⁻¹) x :=
    hproj0.inv hx0
  have hexp_at : AnalyticAt ℂ Complex.exp ((x 0)⁻¹) :=
    Complex.contDiff_exp.contDiffAt.analyticAt
  have hexp : AnalyticAt ℂ (fun y : Fin 2 → ℂ => Complex.exp ((y 0)⁻¹)) x :=
    AnalyticAt.comp (f := fun y : Fin 2 → ℂ => (y 0)⁻¹) (g := Complex.exp)
      hexp_at hinv
  exact hsin.mul hexp

private noncomputable def slicePoly (b : MvPolynomial (Fin 2) ℂ) : Polynomial ℂ :=
  MvPolynomial.eval₂ Polynomial.C (fun i : Fin 2 => if i = 0 then 0 else Polynomial.X) b

private lemma slicePoly_eval (b : MvPolynomial (Fin 2) ℂ) (w : ℂ) :
    (slicePoly b).eval w = MvPolynomial.eval ![0, w] b := by
  induction b using MvPolynomial.induction_on with
  | C c =>
    simp [slicePoly]
  | add p q hp hq =>
    unfold slicePoly
    rw [MvPolynomial.eval₂_add, Polynomial.eval_add, map_add]
    exact congrArg₂ (· + ·) hp hq
  | mul_X p i hp =>
    simp only [slicePoly, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
      Polynomial.eval_mul, map_mul, MvPolynomial.eval_X]
    rw [← slicePoly, hp]
    fin_cases i
    · simp
    · simp

private lemma exists_nat_eval_ne_zero (b : MvPolynomial (Fin 2) ℂ)
    (hx : ∃ x : Fin 2 → ℂ, MvPolynomial.eval x g0 = 0 ∧ x ∈ offZero b)
    (s : ℕ → ℂ) (hs : Function.Injective s) :
    ∃ m : ℕ, MvPolynomial.eval ![0, s m] b ≠ 0 := by
  obtain ⟨x₀, hx₀, hb₀⟩ := hx
  have hx₀0 : x₀ 0 = 0 := by simpa [g0] using hx₀
  have hx₀_eq : x₀ = ![0, x₀ 1] := by
    ext i
    fin_cases i
    · simpa using hx₀0
    · simp
  have hp_ne : slicePoly b ≠ 0 := by
    intro hp0
    apply hb₀
    rw [hx₀_eq, ← slicePoly_eval, hp0, Polynomial.eval_zero]
  let S : Set ℕ := {m : ℕ | (slicePoly b).eval (s m) = 0}
  have hSfin : S.Finite := by
    have hsub : s '' S ⊆ ((slicePoly b).roots.toFinset : Set ℂ) := by
      rintro _ ⟨m, hm, rfl⟩
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne,
        Polynomial.IsRoot]
      exact hm
    have himg : (s '' S).Finite := (Finset.finite_toSet _).subset hsub
    exact himg.of_finite_image hs.injOn
  have hinf : (Set.univ : Set ℕ).Infinite := Set.infinite_univ
  obtain ⟨m, _, hm⟩ := (hinf.sdiff hSfin).nonempty
  refine ⟨m, ?_⟩
  rw [← slicePoly_eval]
  exact hm

private lemma not_exists_generalOn_extendsNear :
    ¬ ∃ k : ℕ, generalOn g0 (extendsNear g0 g0 f0 k) := by
  rintro ⟨k, b, hex, hgen⟩
  let s : ℕ → ℂ := fun m => (m : ℂ) * (2 * Real.pi) + Real.pi / 2
  have hs_inj : Function.Injective s := by
    intro m₁ m₂ h
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hmul : ((m₁ : ℂ) - (m₂ : ℂ)) * (2 * (Real.pi : ℂ)) = 0 := by
      dsimp [s] at h
      linear_combination h
    have h2pi : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hpi
    have heq : (m₁ : ℂ) = (m₂ : ℂ) := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right h2pi)
    exact Nat.cast_injective heq
  obtain ⟨m, hm⟩ := exists_nat_eval_ne_zero b hex s hs_inj
  let x : Fin 2 → ℂ := ![0, s m]
  have hx_h : MvPolynomial.eval x g0 = 0 := by simp [x, g0]
  have hx_b : x ∈ offZero b := hm
  obtain ⟨F, hF_an, hF_eq⟩ := hgen x hx_h hx_b
  have hF_cont : ContinuousAt F x := hF_an.continuousAt
  have hball_eq : ∃ δ₁ > 0, ∀ y ∈ Metric.ball x δ₁, y ∈ offZero g0 →
      (MvPolynomial.eval y g0) ^ k * f0 y = F y := by
    rw [EventuallyEq, eventually_nhdsWithin_iff] at hF_eq
    obtain ⟨δ₁, hδ₁, hsub⟩ := Metric.eventually_nhds_iff.mp hF_eq
    exact ⟨δ₁, hδ₁, fun y hy hg => hsub hy hg⟩
  have hball_bd : ∃ δ₂ > 0, ∀ y ∈ Metric.ball x δ₂, ‖F y‖ ≤ ‖F x‖ + 1 := by
    have hev : ∀ᶠ y in 𝓝 x, ‖F y - F x‖ < 1 := by
      have h := hF_cont.tendsto
      rw [Metric.tendsto_nhds] at h
      simpa [dist_eq_norm] using h 1 one_pos
    obtain ⟨δ₂, hδ₂, hsub⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨δ₂, hδ₂, fun y hy => ?_⟩
    have h1 : ‖F y - F x‖ < 1 := hsub hy
    have h2 : ‖F y‖ ≤ ‖F y - F x‖ + ‖F x‖ := by
      calc ‖F y‖ = ‖(F y - F x) + F x‖ := by simp
        _ ≤ ‖F y - F x‖ + ‖F x‖ := norm_add_le _ _
    linarith
  obtain ⟨δ₁, hδ₁, heq1⟩ := hball_eq
  obtain ⟨δ₂, hδ₂, hbd2⟩ := hball_bd
  let M : ℝ := ‖F x‖ + 2
  have hM_pos : 0 < M := by positivity
  let fac : ℝ := ((k + 1).factorial : ℝ)
  have hfac_pos : 0 < fac := by positivity
  let t : ℝ := min (min (δ₁ / 2) (δ₂ / 2)) (1 / (2 * fac * M))
  have ht_pos : 0 < t := by
    apply lt_min
    · apply lt_min <;> linarith
    · positivity
  have ht_lt_δ₁ : t < δ₁ := by
    have : t ≤ δ₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have ht_lt_δ₂ : t < δ₂ := by
    have : t ≤ δ₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have ht_le_inv : t ≤ 1 / (2 * fac * M) := min_le_right _ _
  let y : Fin 2 → ℂ := ![(t : ℂ), s m]
  have hy_ball1 : y ∈ Metric.ball x δ₁ := by
    rw [Metric.mem_ball, dist_pi_lt_iff hδ₁]
    intro i
    fin_cases i
    · simpa [y, x, Complex.dist_eq, abs_of_pos ht_pos] using ht_lt_δ₁
    · simpa [y, x] using hδ₁
  have hy_ball2 : y ∈ Metric.ball x δ₂ := by
    rw [Metric.mem_ball, dist_pi_lt_iff hδ₂]
    intro i
    fin_cases i
    · simpa [y, x, Complex.dist_eq, abs_of_pos ht_pos] using ht_lt_δ₂
    · simpa [y, x] using hδ₂
  have hy_off : y ∈ offZero g0 := by
    simp [offZero, g0, y, Complex.ofReal_ne_zero.mpr ht_pos.ne']
  have hsin_one : Complex.sin (s m) = 1 := by
    dsimp [s]
    rw [add_comm, Complex.sin_add_nat_mul_two_pi, Complex.sin_pi_div_two]
  have hval : (MvPolynomial.eval y g0) ^ k * f0 y = ((t ^ k * Real.exp t⁻¹ : ℝ) : ℂ) := by
    simp only [g0, MvPolynomial.eval_X, f0, y, Matrix.cons_val_zero, Matrix.cons_val_one,
      hsin_one, one_mul]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  have hnorm_eq : ‖F y‖ = t ^ k * Real.exp t⁻¹ := by
    rw [← heq1 y hy_ball1 hy_off, hval, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  have hupper : t ^ k * Real.exp t⁻¹ ≤ ‖F x‖ + 1 := by
    rw [← hnorm_eq]
    exact hbd2 y hy_ball2
  have hexp_ge : (t⁻¹) ^ (k + 1) / fac ≤ Real.exp t⁻¹ :=
    Real.pow_div_factorial_le_exp (x := t⁻¹) (by positivity) (k + 1)
  have hlower : 1 / (fac * t) ≤ t ^ k * Real.exp t⁻¹ := by
    have h1 : t ^ k * ((t⁻¹) ^ (k + 1) / fac) ≤ t ^ k * Real.exp t⁻¹ :=
      mul_le_mul_of_nonneg_left hexp_ge (by positivity)
    have h2 : t ^ k * ((t⁻¹) ^ (k + 1) / fac) = 1 / (fac * t) := by
      have htne : t ≠ 0 := ht_pos.ne'
      have hfne : fac ≠ 0 := hfac_pos.ne'
      rw [inv_pow]
      field_simp
      ring
    linarith
  have hbig : 2 * M ≤ 1 / (fac * t) := by
    have ht_mul : fac * t ≤ 1 / (2 * M) := by
      have h1 : fac * t ≤ fac * (1 / (2 * fac * M)) :=
        mul_le_mul_of_nonneg_left ht_le_inv hfac_pos.le
      have h2 : fac * (1 / (2 * fac * M)) = 1 / (2 * M) := by
        have hfne : fac ≠ 0 := hfac_pos.ne'
        have hMne : M ≠ 0 := hM_pos.ne'
        field_simp
      linarith
    rw [le_div_iff₀ (mul_pos hfac_pos ht_pos)]
    have h3 : 2 * M * (fac * t) ≤ 2 * M * (1 / (2 * M)) :=
      mul_le_mul_of_nonneg_left ht_mul (by positivity)
    have h4 : 2 * M * (1 / (2 * M)) = 1 := by
      have hMne : M ≠ 0 := hM_pos.ne'
      field_simp
    linarith
  have : 2 * M ≤ ‖F x‖ + 1 := le_trans hbig (le_trans hlower hupper)
  dsimp [M] at this
  linarith [norm_nonneg (F x)]

theorem disproof_proof : ¬ (type_of% @OMA.S_mo_409717.main) := by
  intro hmain
  obtain ⟨b, hex, hgen⟩ := hmain 2 (by norm_num) g0 g0 g0_ne_zero g0_irreducible (dvd_refl g0)
    f0 f0_analyticOnNhd not_exists_generalOn_extendsNear
  let s : ℕ → ℂ := fun m => (m : ℂ) * Real.pi
  have hs_inj : Function.Injective s := by
    intro m₁ m₂ h
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have heq : (m₁ : ℂ) = (m₂ : ℂ) := mul_right_cancel₀ hpi h
    exact Nat.cast_injective heq
  obtain ⟨m, hm⟩ := exists_nat_eval_ne_zero b hex s hs_inj
  let x : Fin 2 → ℂ := ![0, s m]
  let v : Fin 2 → ℂ := ![1, 0]
  have hx_h : MvPolynomial.eval x g0 = 0 := by simp [x, g0]
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h0 := congrFun hv0 0
    simp [v] at h0
  have hline : ∃ t : ℂ, x + t • v ∈ offZero g0 := by
    refine ⟨1, ?_⟩
    simp [offZero, g0, x, v]
  have hnot_mero := hgen x hx_h hm v hv_ne hline
  have hzero_fun : (fun t : ℂ => f0 (x + t • v)) = fun _ : ℂ => (0 : ℂ) := by
    ext t
    have hcoord1 : (x + t • v) 1 = s m := by
      simp [x, v]
    rw [f0, hcoord1]
    have hsin0 : Complex.sin (s m) = 0 := Complex.sin_nat_mul_pi m
    rw [hsin0, zero_mul]
  apply hnot_mero
  rw [hzero_fun]
  exact MeromorphicAt.const 0 0

end Mo409717Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_409717.main) := Mo409717Proof.disproof_proof

import OMAStatements.S_mo_244453
namespace W244453
open scoped Matrix.Norms.Operator ContDiff
open OMA.S_mo_244453 Matrix Topology Filter

lemma alg {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (X : Matrix ι ι ℝ)
    (h : ∀ A B : Matrix ι ι ℝ, (A * B * X).trace = (B * A * X).trace)
    (ht : X.trace = 0) : X = 0 := by
  have hc : ∀ B : Matrix ι ι ℝ, B * X = X * B := by
    intro B
    have hM : ((B * X - X * B)ᴴ * (B * X - X * B)).trace = 0 := by
      have e := h (B * X - X * B)ᴴ B
      rw [Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e,
        Matrix.trace_mul_comm ((B * X - X * B)ᴴ * X) B, ← Matrix.mul_assoc, sub_self]
    exact sub_eq_zero.mp (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hM)
  obtain ⟨c, hcX⟩ := Matrix.mem_range_scalar_of_commute_single (M := X)
    (fun i j _ => hc (Matrix.single i j 1))
  subst hcX
  have h1 : (Fintype.card ι : ℝ) * c = 0 := by
    simpa [Matrix.scalar_apply, Matrix.trace_diagonal] using ht
  have h2 : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have h3 : c = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h h2
    · exact h
  rw [h3, map_zero]

end W244453

open scoped Matrix.Norms.Operator ContDiff RightActions in
open W244453 OMA.S_mo_244453 Matrix Topology Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_244453.main) := by
  intro hmain
  obtain ⟨form, hform⟩ := hmain 1 one_pos
  have : Nonempty (Fin (2 * 1)) := ⟨⟨0, by norm_num⟩⟩
  have : CompleteSpace (Mat 1) := FiniteDimensional.complete ℝ _
  let τ : Mat 1 →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin (2 * 1)) ℝ ℝ)
  have hτ : ∀ A : Mat 1, τ A = A.trace := fun A => rfl
  let g : Mat 1 → ℝ := fun A => A.trace
  let f : Mat 1 → ℝ := fun A => (A * A).trace
  have hg : Invariant g := ⟨τ.contDiff, fun A B => Matrix.trace_mul_comm A B⟩
  have hf : Invariant f := by
    refine ⟨τ.contDiff.comp (contDiff_id.mul contDiff_id), fun A B => ?_⟩
    show ((A * B) * (A * B)).trace = ((B * A) * (B * A)).trace
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  obtain ⟨hsm, hinv⟩ := hform f g hf hg
  let X : Mat 1 → Mat 1 := fun A => (form.equiv A).symm τ
  have hflatX : ∀ A, form.flat A (X A) = τ := fun A => (form.equiv A).apply_symm_apply τ
  have hfd : ∀ A : Mat 1, fderiv ℝ g A = τ := fun A => τ.fderiv
  have hff : ∀ A w : Mat 1, fderiv ℝ f A w = (A * w + w * A).trace := by
    intro A w
    have h1 : HasFDerivAt (fun B : Mat 1 => B * B)
        (A • (ContinuousLinearMap.id ℝ (Mat 1)) + (ContinuousLinearMap.id ℝ (Mat 1)) <• A) A :=
      (hasFDerivAt_id A).mul' (hasFDerivAt_id A)
    have h2 := τ.hasFDerivAt.comp A h1
    have h3 : fderiv ℝ f A = τ.comp
        (A • (ContinuousLinearMap.id ℝ (Mat 1)) + (ContinuousLinearMap.id ℝ (Mat 1)) <• A) :=
      h2.fderiv
    rw [h3]
    simp [hτ]
  have hh' : ∀ A, poissonBracket form f g A = 2 * (A * X A).trace := by
    intro A
    have e : poissonBracket form f g A = fderiv ℝ f A (X A) :=
      congrArg (fun L => fderiv ℝ f A ((form.equiv A).symm L)) (hfd A)
    refine e.trans ((hff A (X A)).trans ?_)
    rw [Matrix.trace_add, Matrix.trace_mul_comm (X A) A]
    ring
  have hXc : ContinuousAt X 0 := by
    have e : X = fun A => (ContinuousLinearMap.inverse (form.flat A)) τ := by
      funext A
      have h1 : form.flat A = ContinuousLinearEquiv.toContinuousLinearMap (form.equiv A) := rfl
      rw [h1, ContinuousLinearMap.inverse_equiv]
      rfl
    have c1 : ContinuousAt (fun A => ContinuousLinearMap.inverse (form.flat A)) 0 := by
      have h0 := (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) (form.equiv 0)).continuousAt
      exact ContinuousAt.comp (f := form.flat) h0 form.smooth.continuous.continuousAt
    rw [e]
    exact c1.clm_apply continuousAt_const
  have hdiff : DifferentiableAt ℝ (poissonBracket form f g) 0 :=
    (hsm.differentiable (by simp)).differentiableAt
  have hD : ∀ w : Mat 1, HasDerivAt (fun ε : ℝ => poissonBracket form f g (ε • w))
      (fderiv ℝ (poissonBracket form f g) 0 w) 0 := by
    intro w
    have h1 : HasFDerivAt (poissonBracket form f g) (fderiv ℝ (poissonBracket form f g) 0)
        ((0 : ℝ) • w) := by
      rw [zero_smul]; exact hdiff.hasFDerivAt
    have h2 : HasDerivAt (fun ε : ℝ => ε • w) w 0 := by
      have h2' := (hasDerivAt_id (0 : ℝ)).smul_const w
      rw [one_smul] at h2'
      exact h2'
    exact h1.comp_hasDerivAt 0 h2
  have hX0 : ∀ w : Mat 1, fderiv ℝ (poissonBracket form f g) 0 w = 2 * (w * X 0).trace := by
    intro w
    have hs := hasDerivAt_iff_tendsto_slope.mp (hD w)
    have ht : Tendsto (fun ε : ℝ => 2 * (w * X (ε • w)).trace) (𝓝[≠] 0)
        (𝓝 (2 * (w * X 0).trace)) := by
      have c : ContinuousAt (fun ε : ℝ => 2 * τ (w * X (ε • w))) 0 := by
        have c0 : ContinuousAt (fun ε : ℝ => ε • w) 0 :=
          (continuous_id.smul continuous_const).continuousAt
        have z : (0 : ℝ) • w = 0 := zero_smul ℝ w
        have c1 : ContinuousAt (fun ε : ℝ => X (ε • w)) 0 := by
          show ContinuousAt (X ∘ fun ε : ℝ => ε • w) 0
          exact ContinuousAt.comp (g := X) (by rw [z]; exact hXc) c0
        exact continuousAt_const.mul (τ.continuous.continuousAt.comp (continuousAt_const.mul c1))
      have h3 := c.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa [hτ] using h3
    refine tendsto_nhds_unique (hs.congr' ?_) ht
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : ε ≠ 0 := hε
    simp only [slope, vsub_eq_sub, sub_zero, smul_eq_mul, zero_smul]
    rw [hh' (ε • w), hh' 0]
    simp only [Matrix.smul_mul, Matrix.trace_smul, zero_mul, Matrix.trace_zero, smul_eq_mul,
      mul_zero, sub_zero]
    field_simp
  have hsym : ∀ A B : Mat 1, (A * B * X 0).trace = (B * A * X 0).trace := by
    intro A B
    have e : (fun ε : ℝ => poissonBracket form f g (ε • (A * B))) =
        (fun ε : ℝ => poissonBracket form f g (ε • (B * A))) := by
      funext ε
      rw [← Matrix.smul_mul, hinv (ε • A) B, Matrix.mul_smul]
    have d1 := hD (A * B)
    rw [e] at d1
    have d2 := d1.unique (hD (B * A))
    rw [hX0, hX0] at d2
    linarith
  have htr : (X 0).trace = 0 := by
    have h1 := form.alternating 0 (X 0)
    rw [hflatX 0] at h1
    exact h1
  have hzero : X 0 = 0 := alg (X 0) hsym htr
  have hτ0 : τ = 0 := by
    have e := hflatX 0
    rw [hzero, map_zero] at e
    exact e.symm
  have h1 : τ 1 = 0 := by rw [hτ0]; rfl
  rw [hτ, Matrix.trace_one] at h1
  simp at h1

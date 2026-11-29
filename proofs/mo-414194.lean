import OMAStatements.S_mo_414194

open Polynomial

noncomputable section

namespace OMA.P414194

abbrev I : Set ℝ := Set.Icc (0 : ℝ) 1

abbrev A := C(I, ℝ)

def P : Submodule ℝ A := (polynomialFunctions I).toSubmodule

def m : A := (Polynomial.X + 1 : ℝ[X]).toContinuousMapOn I

lemma m_apply (t : I) : m t = (t : ℝ) + 1 := by
  simp [m]

lemma m_mem : m ∈ P := by
  refine ⟨Polynomial.X + 1, ?_, rfl⟩
  exact Algebra.mem_top

lemma mul_mem' (f : A) (hf : f ∈ P) : m * f ∈ P :=
  (polynomialFunctions I).mul_mem m_mem hf

def Tl : P →ₗ[ℝ] P :=
  (LinearMap.mulLeft ℝ m).restrict (fun f hf => mul_mem' f hf)

lemma Tl_coe (x : P) : ((Tl x : P) : A) = m * (x : A) := rfl

def T : P →L[ℝ] P :=
  LinearMap.mkContinuous Tl ‖m‖ (fun x => by
    show ‖((Tl x : P) : A)‖ ≤ ‖m‖ * ‖(x : A)‖
    rw [Tl_coe]
    exact norm_mul_le _ _)

lemma T_coe (x : P) : ((T x : P) : A) = m * (x : A) := rfl

lemma below (x : P) : ‖x‖ ≤ 1 * ‖T x‖ := by
  rw [one_mul, Submodule.coe_norm, Submodule.coe_norm, T_coe]
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 (fun t => ?_)
  have h1 : ‖((m * (x : A) : A)) t‖ ≤ ‖m * (x : A)‖ := ContinuousMap.norm_coe_le_norm _ t
  have h2 : ‖(x : A) t‖ ≤ ‖((m * (x : A) : A)) t‖ := by
    rw [ContinuousMap.mul_apply, m_apply, norm_mul, Real.norm_eq_abs (((t : ℝ)) + 1)]
    have ht : 0 ≤ (t : ℝ) := t.2.1
    rw [abs_of_nonneg (by linarith)]
    nlinarith [norm_nonneg ((x : A) t)]
  exact h2.trans h1

lemma T_inj : Function.Injective T := by
  intro x y h
  have := below (x - y)
  rw [map_sub, h, sub_self] at this
  simp at this
  exact sub_eq_zero.mp (Subtype.ext this)

lemma T_not_surj : ¬ Function.Surjective T := by
  intro hs
  obtain ⟨q, hq⟩ := hs ⟨1, (polynomialFunctions I).one_mem⟩
  have hq' : m * (q : A) = 1 := by
    have := congrArg (fun z : P => (z : A)) hq
    simpa [T_coe] using this
  obtain ⟨Q, -, hQ⟩ := q.2
  have hR : ∀ t ∈ I, ((Polynomial.X + 1 : ℝ[X]) * Q - 1).IsRoot t := by
    intro t ht
    have := congrArg (fun f : A => f ⟨t, ht⟩) hq'
    simp only [ContinuousMap.mul_apply, ContinuousMap.one_apply] at this
    rw [m_apply] at this
    have hQt : (q : A) ⟨t, ht⟩ = Q.eval t := by
      rw [← hQ]; simp
    rw [hQt] at this
    simp [IsRoot]
    linarith
  have hzero : (Polynomial.X + 1 : ℝ[X]) * Q - 1 = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot _ (Set.Infinite.mono hR (Set.Icc_infinite zero_lt_one))
  have := congrArg (fun p : ℝ[X] => p.eval (-1)) hzero
  simp at this

lemma T_dense : DenseRange T := by
  rw [Metric.denseRange_iff]
  intro y r hr
  let h : A := ⟨fun t => (y : A) t / ((t : ℝ) + 1), by
    refine Continuous.div (map_continuous (y : A)) (by fun_prop) (fun t => ?_)
    have : 0 ≤ (t : ℝ) := t.2.1
    linarith⟩
  have hmh : m * h = (y : A) := by
    ext t
    rw [ContinuousMap.mul_apply, m_apply]
    show ((t : ℝ) + 1) * ((y : A) t / ((t : ℝ) + 1)) = (y : A) t
    have : 0 ≤ (t : ℝ) := t.2.1
    field_simp
  have hcl : h ∈ closure (P : Set A) := by
    have := polynomialFunctions_closure_eq_top (0 : ℝ) 1
    have h2 : h ∈ (polynomialFunctions I).topologicalClosure := by
      rw [this]; trivial
    exact h2
  have hpos : 0 < r / (‖m‖ + 1) := by positivity
  obtain ⟨q, hqP, hqd⟩ := Metric.mem_closure_iff.mp hcl _ hpos
  refine ⟨⟨q, hqP⟩, ?_⟩
  rw [dist_eq_norm]
  show ‖((y - T ⟨q, hqP⟩ : P) : A)‖ < r
  simp only [Submodule.coe_sub, T_coe]
  rw [← hmh, ← mul_sub]
  calc ‖m * (h - (q : A))‖ ≤ ‖m‖ * ‖h - (q : A)‖ := norm_mul_le _ _
    _ ≤ ‖m‖ * (r / (‖m‖ + 1)) := by
        gcongr
        rw [← dist_eq_norm]; exact hqd.le
    _ < r := by
        have : 0 ≤ ‖m‖ := norm_nonneg _
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith

end OMA.P414194

theorem OMA.solution : type_of% @OMA.S_mo_414194.main :=
  ⟨OMA.P414194.P, inferInstance, inferInstance, OMA.P414194.T, OMA.P414194.T_inj,
    OMA.P414194.T_dense, ⟨1, OMA.P414194.below⟩, OMA.P414194.T_not_surj⟩

import OMAStatements.S_mo_67859
import Mathlib

/-!
Proof for MathOverflow 67859: nested positive-definite matrices need not give a limit.

* `C k = I + a aᵀ` on the first `k + 1` coordinates, with `a j = (1/2)^j`; these are positive
  definite and nested.
* `μ` is the law of `z • u`, with `z` standard Gaussian and a fixed sequence `u`, so every finite
  linear combination of coordinates is a centred Gaussian.
* `u` is chosen (by telescoping) so that `Σ_{j ≤ n} a j u j` is `0` for even `n` and
  `-(1 + Σ_{j ≤ n} a j ^ 2)` for odd `n`. By Sherman-Morrison, the 0-th coordinate of
  `(C n)⁻¹ (z u)` is then `0` for even `n` and `z` for odd `n`.
* For `f y = min |y| 1` the integrals alternate between `0` and `∫ f dN(0,1) > 0`, so they do
  not converge, and no limit law exists for the coordinate `l = 0`.
-/

namespace OMA.P67859
open OMA.S_mo_67859 MeasureTheory Filter ProbabilityTheory Matrix
open scoped NNReal Topology

noncomputable def a (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ j
noncomputable def Q (n : ℕ) : ℝ := ∑ i ∈ Finset.range (n + 1), a i ^ 2
noncomputable def S (n : ℕ) : ℝ := if Even n then 0 else -(1 + Q n)
noncomputable def u (j : ℕ) : ℝ := if j = 0 then 0 else (S j - S (j - 1)) / a j
noncomputable def t (n : ℕ) : ℝ := S n / (1 + Q n)

lemma a_pos (j : ℕ) : 0 < a j := by unfold a; positivity
lemma Q_nonneg (n : ℕ) : 0 ≤ Q n := Finset.sum_nonneg (fun i _ => sq_nonneg _)

lemma sum_au (n : ℕ) : ∑ j ∈ Finset.range (n + 1), a j * u j = S n := by
  induction n with
  | zero => simp [u, S]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have := (a_pos (n + 1)).ne'
    simp only [u, if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel]
    field_simp
    ring

noncomputable def C (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) +
    vecMulVec (fun i : Fin (k + 1) => a i) (fun i : Fin (k + 1) => a i)

lemma C_posDef (k : ℕ) : (C k).PosDef := by
  unfold C
  have h := posSemidef_vecMulVec_self_star (fun i : Fin (k + 1) => a i)
  simp only [star_trivial] at h
  exact PosDef.one.add_posSemidef h

lemma C_nest (k : ℕ) (i j : Fin (k + 1)) : C (k + 1) i.castSucc j.castSucc = C k i j := by
  simp [C, Matrix.one_apply, vecMulVec_apply, Fin.castSucc_inj]

noncomputable def w (n : ℕ) : Fin (n + 1) → ℝ := fun i => u i - t n * a i

lemma C_w (n : ℕ) : C n *ᵥ w n = fun i : Fin (n + 1) => u i := by
  have hdot : (fun i : Fin (n + 1) => a i) ⬝ᵥ w n = t n := by
    unfold dotProduct w
    have e1 : ∑ i : Fin (n + 1), a i * (u i - t n * a i) =
        ∑ j ∈ Finset.range (n + 1), (a j * u j - t n * a j ^ 2) := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => a j * u j - t n * a j ^ 2)]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [e1, Finset.sum_sub_distrib, sum_au, ← Finset.mul_sum]
    change S n - t n * Q n = t n
    have hq : 0 < 1 + Q n := by linarith [Q_nonneg n]
    unfold t; field_simp; ring
  unfold C
  rw [add_mulVec, one_mulVec, vecMulVec_mulVec, hdot]
  ext i
  simp [w]

lemma Cinv_u (n : ℕ) : (C n)⁻¹ *ᵥ (fun i : Fin (n + 1) => u i) = w n := by
  rw [← C_w, mulVec_mulVec, nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (C_posDef n).isUnit), one_mulVec]

noncomputable def e (n : ℕ) : ℝ := if Even n then 0 else 1

lemma w_zero (n : ℕ) : w n 0 = e n := by
  have hq : 0 < 1 + Q n := by linarith [Q_nonneg n]
  simp only [w, Fin.val_zero, u, if_pos, a, pow_zero, mul_one, zero_sub, e, t, S]
  split_ifs with h
  · simp
  · field_simp

lemma theta_eq (n : ℕ) (z : ℝ) : theta C 0 n (fun j => z * u j) = z * e n := by
  unfold theta
  have : (fun j : Fin (n + 0 + 1) => z * u j.val) = z • (fun j : Fin (n + 1) => u j.val) := by
    ext j; simp
  rw [this, mulVec_smul, Cinv_u]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← w_zero]
  rfl

noncomputable def μ0 : Measure (ℕ → ℝ) := (gaussianReal 0 1).map (fun z : ℝ => fun j : ℕ => z * u j)

lemma emb_meas : Measurable (fun z : ℝ => fun j : ℕ => z * u j) := by
  apply measurable_pi_lambda
  intro j
  exact measurable_id.mul_const _

instance : IsProbabilityMeasure μ0 := Measure.isProbabilityMeasure_map emb_meas.aemeasurable

lemma proj (k : ℕ) (v : Fin (k + 1) → ℝ) : ∃ σ : ℝ≥0,
    μ0.map (fun x ↦ ∑ j, v j * x j.val) = gaussianReal 0 σ := by
  have hL : Measurable (fun x : ℕ → ℝ ↦ ∑ j, v j * x j.val) := by
    apply Finset.measurable_sum
    intro j _
    exact (measurable_pi_apply _).const_mul _
  refine ⟨⟨(∑ j, v j * u j.val) ^ 2, sq_nonneg _⟩ * 1, ?_⟩
  unfold μ0
  rw [Measure.map_map hL emb_meas]
  have : (fun x : ℕ → ℝ ↦ ∑ j, v j * x j.val) ∘ (fun z : ℝ => fun j : ℕ => z * u j) =
      fun z => (∑ j, v j * u j.val) * z := by
    funext z
    simp only [Function.comp_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [this, gaussianReal_map_const_mul, mul_zero]
  rfl

noncomputable def fb : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun y => min |y| 1, by fun_prop⟩ 1 (by
    intro x y
    simp only [ContinuousMap.coe_mk, Real.dist_eq]
    have h1 : 0 ≤ min |x| 1 := le_min (abs_nonneg _) zero_le_one
    have h2 : min |x| 1 ≤ 1 := min_le_right _ _
    have h3 : 0 ≤ min |y| 1 := le_min (abs_nonneg _) zero_le_one
    have h4 : min |y| 1 ≤ 1 := min_le_right _ _
    rw [abs_le]; constructor <;> linarith)

lemma fb_apply (y : ℝ) : fb y = min |y| 1 := rfl

lemma G_eq (n : ℕ) : ∫ x, fb (theta C 0 n x) ∂μ0 = ∫ z, fb (z * e n) ∂(gaussianReal 0 1) := by
  unfold μ0
  rw [integral_map emb_meas.aemeasurable]
  · simp_rw [theta_eq]
  · apply Continuous.aestronglyMeasurable
    apply fb.continuous.comp
    unfold theta
    simp only [mulVec, dotProduct]
    fun_prop

lemma cpos : 0 < ∫ z, fb z ∂(gaussianReal 0 1) := by
  rw [integral_pos_iff_support_of_nonneg (fun y => by simp [fb_apply])
    (fb.integrable _)]
  have hsupp : Function.support (fun z => fb z) = {(0 : ℝ)}ᶜ := by
    ext y
    simp only [Function.mem_support, fb_apply, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · intro h hy; apply h; rw [hy]; simp
    · intro hy
      have : 0 < min |y| 1 := lt_min (abs_pos.mpr hy) zero_lt_one
      exact this.ne'
  rw [hsupp]
  have h0 : gaussianReal 0 1 {(0 : ℝ)} = 0 :=
    gaussianReal_absolutelyContinuous 0 one_ne_zero (Real.volume_singleton)
  rw [prob_compl_eq_one_sub (measurableSet_singleton 0), h0]
  simp

lemma G_even (m : ℕ) : ∫ x, fb (theta C 0 (2 * m) x) ∂μ0 = 0 := by
  rw [G_eq]
  have : e (2 * m) = 0 := by simp [e]
  simp [this, fb_apply]

lemma G_odd (m : ℕ) : ∫ x, fb (theta C 0 (2 * m + 1) x) ∂μ0 = ∫ z, fb z ∂(gaussianReal 0 1) := by
  rw [G_eq]
  have : e (2 * m + 1) = 1 := by
    have : ¬ Even (2 * m + 1) := by rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one m
    simp [e, this]
  simp [this]

theorem sol :
    ∃ μ : Measure (ℕ → ℝ), IsProbabilityMeasure μ ∧
      (∀ (k : ℕ) (v : Fin (k+1) → ℝ), ∃ σ : ℝ≥0,
        μ.map (fun x ↦ ∑ j, v j * x j.val) = gaussianReal 0 σ) ∧
      ∃ C : (k : ℕ) → Matrix (Fin (k+1)) (Fin (k+1)) ℝ,
        (∀ k, (C k).PosDef) ∧
        (∀ k (i j : Fin (k+1)), C (k+1) i.castSucc j.castSucc = C k i j) ∧
        ∃ l : ℕ, ¬ ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
          ∀ f : BoundedContinuousFunction ℝ ℝ,
            Tendsto (fun n : ℕ ↦ ∫ x, f (theta C l n x) ∂μ)
              atTop (𝓝 (∫ y, f y ∂ν)) := by
  refine ⟨μ0, inferInstance, proj, C, C_posDef, C_nest, 0, ?_⟩
  rintro ⟨ν, _, hν⟩
  have hT := hν fb
  have t1 : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    Filter.tendsto_atTop_mono (fun m => by simp only [id]; omega) tendsto_id
  have t2 : Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop :=
    Filter.tendsto_atTop_mono (fun m => by simp only [id]; omega) tendsto_id
  have h1 := hT.comp t1
  have h2 := hT.comp t2
  have e1 : ((fun n : ℕ ↦ ∫ x, fb (theta C 0 n x) ∂μ0) ∘ fun m : ℕ => 2 * m) = fun _ => 0 := by
    funext m; exact G_even m
  have e2 : ((fun n : ℕ ↦ ∫ x, fb (theta C 0 n x) ∂μ0) ∘ fun m : ℕ => 2 * m + 1) =
      fun _ => ∫ z, fb z ∂(gaussianReal 0 1) := by
    funext m; exact G_odd m
  rw [e1] at h1
  rw [e2] at h2
  have u1 := tendsto_nhds_unique tendsto_const_nhds h1
  have u2 := tendsto_nhds_unique tendsto_const_nhds h2
  linarith [cpos]

end OMA.P67859

theorem OMA.solution : type_of% @OMA.S_mo_67859.main := OMA.P67859.sol

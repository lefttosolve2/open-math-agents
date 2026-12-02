import OMAStatements.S_mo_381009
import Mathlib

/-!
Proof for MathOverflow 381009.

First part: averaging over the signs, `∑ₛ energy Z s = 2ⁿ ∑ᵢⱼ Zᵢⱼ²` (the mixed sign products
average to zero), so by Markov `tail Z t ≤ (∑ᵢⱼ Zᵢⱼ²) / t`. With `Zᵢⱼ = max 0 ⟪xᵢ, wⱼ⟫ / √d` we have
`Zᵢⱼ² ≤ ⟪xᵢ, wⱼ⟫² / d`, and for a standard Gaussian `w` and a unit vector `x`,
`E ⟪x, w⟫² = ‖x‖² = 1`; integrating gives the bound `n k / (d t)`.

Second part: `n = ∑ᵢ sᵢ² = ∑ⱼ vⱼ (∑ᵢ sᵢ Zᵢⱼ) ≤ ‖v‖ √(energy)` by Cauchy–Schwarz.
-/

open OMA.S_mo_381009 MeasureTheory ProbabilityTheory

namespace OMA.P_mo_381009

theorem sign_sq {n : ℕ} (s : Fin n → Bool) (i : Fin n) : sign s i * sign s i = 1 := by
  unfold sign; split_ifs <;> norm_num

theorem sign_sum {n : ℕ} (i i' : Fin n) :
    ∑ s : Fin n → Bool, sign s i * sign s i' = if i = i' then (2 : ℝ) ^ n else 0 := by
  classical
  split_ifs with h
  · subst h
    simp only [sign_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    norm_cast
  · let τ : Equiv.Perm (Fin n → Bool) :=
      Function.Involutive.toPerm (fun s => Function.update s i (!s i)) (by
        intro s; funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update_of_ne hj])
    have hτ : ∀ s, sign (τ s) i * sign (τ s) i' = -(sign s i * sign s i') := by
      intro s
      show sign (Function.update s i (!s i)) i * sign (Function.update s i (!s i)) i' = _
      simp only [sign, Function.update_self, Function.update_of_ne (Ne.symm h)]
      cases s i <;> cases s i' <;> simp
    have := Equiv.sum_comp τ (fun s => sign s i * sign s i')
    simp only [hτ, Finset.sum_neg_distrib] at this
    linarith

theorem energy_sum {n k : ℕ} (Z : Fin n → Fin k → ℝ) :
    ∑ s : Fin n → Bool, energy Z s = (2 : ℝ) ^ n * ∑ j, ∑ i, Z i j ^ 2 := by
  unfold energy
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have e1 : ∀ s : Fin n → Bool, (∑ i, sign s i * Z i j) ^ 2 =
      ∑ i, ∑ i', Z i j * Z i' j * (sign s i * sign s i') := by
    intro s
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun i' _ => ?_))
    ring
  simp_rw [e1]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n → Bool))) (t := Finset.univ)]
  simp_rw [← Finset.mul_sum, sign_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_eq_single i]
  · simp; ring
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem tail_le {n k : ℕ} (Z : Fin n → Fin k → ℝ) {t : ℝ} (ht : 0 < t) :
    tail Z t ≤ (∑ j, ∑ i, Z i j ^ 2) / t := by
  unfold tail
  have hE : ∀ s, 0 ≤ energy Z s := fun s => Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have h1 : ∀ s : Fin n → Bool, (if t ≤ energy Z s then (1 : ℝ) else 0) ≤ energy Z s / t := by
    intro s
    split_ifs with h
    · rw [le_div_iff₀ ht]; linarith
    · exact div_nonneg (hE s) ht.le
  have h2 := Finset.sum_le_sum (fun s (_ : s ∈ Finset.univ) => h1 s)
  rw [← Finset.sum_div, energy_sum] at h2
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_le_iff₀ h2n]
  calc _ ≤ (2 : ℝ) ^ n * (∑ j, ∑ i, Z i j ^ 2) / t := h2
    _ = _ := by ring

theorem gauss_sq (d : ℕ) (u : Space d) :
    ∫ w, (innerSL ℝ u w) ^ 2 ∂(stdGaussian (Space d)) = ‖u‖ ^ 2 := by
  have hv := variance_dual_stdGaussian (E := Space d) (innerSL ℝ u)
  rw [variance_eq_integral (by fun_prop), integral_strongDual_stdGaussian] at hv
  simpa [innerSL_apply_norm] using hv

theorem part2 {n k d : ℕ} [NeZero n] (t : ℝ) (x : Fin n → Sphere d) (w : Fin k → Space d)
    (s : Fin n → Bool) (v : Fin k → ℝ)
    (hv : ∀ i, ∑ j, design x w i j * v j = sign s i)
    (hE : energy (design x w) s < t) : (n : ℝ) ^ 2 ≤ t * ∑ j, v j ^ 2 := by
  set Z := design x w
  have hn : (n : ℝ) = ∑ j, v j * (∑ i, sign s i * Z i j) := by
    have : (n : ℝ) = ∑ i, sign s i * sign s i := by simp [sign_sq]
    rw [this]
    calc ∑ i, sign s i * sign s i = ∑ i, sign s i * ∑ j, Z i j * v j := by
          refine Finset.sum_congr rfl (fun i _ => ?_); rw [hv i]
      _ = ∑ j, v j * (∑ i, sign s i * Z i j) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
          ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (fun j => ∑ i, sign s i * Z i j)
  rw [← hn] at hcs
  have hv0 : 0 ≤ ∑ j, v j ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  calc (n : ℝ) ^ 2 ≤ (∑ j, v j ^ 2) * energy Z s := hcs
    _ ≤ (∑ j, v j ^ 2) * t := mul_le_mul_of_nonneg_left hE.le hv0
    _ = t * ∑ j, v j ^ 2 := by ring

theorem final : ∀ (d n k : ℕ) [NeZero d] [NeZero n] [NeZero k] (t : ℝ), 0 < t →
    (∫ x, ∫ w, tail (design (n := n) (k := k) (d := d) x w) t
      ∂Measure.pi (fun _ => stdGaussian (Space d))
      ∂Measure.pi (fun _ => ((inputs d : ProbabilityMeasure _) : Measure _))) ≤
      (n : ℝ) * k / (d * t) ∧
    ∀ (x : Fin n → Sphere d) (w : Fin k → Space d) (s : Fin n → Bool) (v : Fin k → ℝ),
      (∀ i, ∑ j, design x w i j * v j = sign s i) →
      energy (design x w) s < t → (n : ℝ) ^ 2 ≤ t * ∑ j, v j ^ 2 := by
  intro d n k _ _ _ t ht
  refine ⟨?_, fun x w s v hv hE => part2 t x w s v hv hE⟩
  have hd : (0 : ℝ) < d := by have := NeZero.ne d; positivity
  set g : (Fin n → Sphere d) → (Fin k → Space d) → ℝ :=
    fun x w => ∑ j, ∑ i, (innerSL ℝ (x i).val (w j)) ^ 2 / (d * t) with hg
  have htail0 : ∀ x w, 0 ≤ tail (design (n := n) (k := k) (d := d) x w) t := by
    intro x w
    unfold tail
    exact div_nonneg (Finset.sum_nonneg (fun s _ => by split_ifs <;> norm_num)) (by positivity)
  have hle : ∀ x w, tail (design (n := n) (k := k) (d := d) x w) t ≤ g x w := by
    intro x w
    refine (tail_le _ ht).trans ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum (fun j _ => ?_)
    rw [Finset.sum_div]
    refine Finset.sum_le_sum (fun i _ => ?_)
    unfold design
    rw [div_pow, Real.sq_sqrt hd.le, div_div, div_le_div_iff_of_pos_right (by positivity)]
    · rcases le_total 0 (innerSL ℝ (x i).val (w j)) with h0 | h0
      · rw [max_eq_right h0]
      · rw [max_eq_left h0]; simpa using sq_nonneg (innerSL ℝ (x i).val (w j))
  have hgint : ∀ x, Integrable (g x) (Measure.pi (fun _ => stdGaussian (Space d))) := by
    intro x
    refine integrable_finset_sum _ (fun j _ => integrable_finset_sum _ (fun i _ => ?_))
    have h := ((IsGaussian.memLp_dual (stdGaussian (Space d)) (innerSL ℝ (x i).val) 2
      (by simp)).integrable_sq).div_const (d * t)
    exact integrable_comp_eval (μ := fun _ => stdGaussian (Space d)) (i := j) h
  have hgval : ∀ x, ∫ w, g x w ∂(Measure.pi (fun _ => stdGaussian (Space d))) =
      (n : ℝ) * k / (d * t) := by
    intro x
    simp only [hg]
    rw [integral_finset_sum _ (fun j _ => integrable_finset_sum _ (fun i _ =>
      integrable_comp_eval (μ := fun _ => stdGaussian (Space d)) (i := j)
        (((IsGaussian.memLp_dual (stdGaussian (Space d)) (innerSL ℝ (x i).val) 2
          (by simp)).integrable_sq).div_const (d * t))))]
    have hterm : ∀ j : Fin k, ∀ i : Fin n,
        ∫ w, (innerSL ℝ (x i).val (w j)) ^ 2 / (d * t)
          ∂(Measure.pi (fun _ => stdGaussian (Space d))) = 1 / (d * t) := by
      intro j i
      rw [integral_comp_eval (μ := fun _ => stdGaussian (Space d)) (i := j)
        (f := fun y => (innerSL ℝ (x i).val y) ^ 2 / (d * t)) (by fun_prop)]
      rw [integral_div, gauss_sq, norm_eq_of_mem_sphere (x i), one_pow]
    simp_rw [integral_finset_sum _ (fun i _ =>
      integrable_comp_eval (μ := fun _ => stdGaussian (Space d)) (i := _)
        (((IsGaussian.memLp_dual (stdGaussian (Space d)) (innerSL ℝ (x i).val) 2
          (by simp)).integrable_sq).div_const (d * t))), hterm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hinner : ∀ x, ∫ w, tail (design (n := n) (k := k) (d := d) x w) t
      ∂(Measure.pi (fun _ => stdGaussian (Space d))) ≤ (n : ℝ) * k / (d * t) := by
    intro x
    rw [← hgval x]
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall (htail0 x)) (hgint x)
      (Filter.Eventually.of_forall (hle x))
  calc _ ≤ ∫ x, (n : ℝ) * k / (d * t)
        ∂Measure.pi (fun _ => ((inputs d : ProbabilityMeasure _) : Measure _)) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall (fun x => integral_nonneg
          (fun w => htail0 x w))) (integrable_const _) (Filter.Eventually.of_forall hinner)
    _ = (n : ℝ) * k / (d * t) := by simp

end OMA.P_mo_381009

theorem OMA.solution : type_of% @OMA.S_mo_381009.main :=
  OMA.P_mo_381009.final

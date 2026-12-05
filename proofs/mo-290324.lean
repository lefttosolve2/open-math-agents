import OMAStatements.S_mo_290324

open MeasureTheory

namespace OMA.S_mo_290324

lemma cosineMoment_succ_succ (n : ℕ) :
    cosineMoment (n + 2) = ((n : ℝ) + 1) / ((n : ℝ) + 2) * cosineMoment n := by
  unfold cosineMoment
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · subst hk
    have h1 : (k + k + 2) % 2 = 0 := by omega
    have h2 : (k + k) % 2 = 0 := by omega
    have h3 : (k + k + 2) / 2 = k + 1 := by omega
    have h4 : (k + k) / 2 = k := by omega
    rw [if_pos h1, if_pos h2, h3, h4, Finset.prod_range_succ]
    push_cast
    ring
  · subst hk
    have h1 : (2 * k + 1 + 2) % 2 ≠ 0 := by omega
    have h2 : (2 * k + 1) % 2 ≠ 0 := by omega
    rw [if_neg h1, if_neg h2]
    ring

lemma integral_cos_pow_eq (n : ℕ) :
    ∫ x in (0:ℝ)..2 * Real.pi, Real.cos x ^ n = cosineMoment n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ =>
      simp [cosineMoment]
    | 1, _ =>
      simp [cosineMoment]
    | m + 2, ih =>
      rw [integral_cos_pow, ih m (by omega), cosineMoment_succ_succ]
      simp

noncomputable def cc (a : ℝ) (i : ℕ) : ℝ :=
  (-1) ^ i * a ^ (2 * i + 1) / (Nat.factorial (2 * i + 1) : ℝ)

lemma pointwise (a b φ : ℝ) (hb : |b| < 1) :
    HasSum (fun ij : ℕ × ℕ => cc a ij.1 * (-b) ^ ij.2 * Real.cos φ ^ (2 * ij.1 + 1 + ij.2))
      (Real.sin (a * Real.cos φ) / (1 + b * Real.cos φ)) := by
  have hr : |(-b * Real.cos φ)| < 1 := by
    rw [abs_mul, abs_neg]
    calc |b| * |Real.cos φ| ≤ |b| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one φ) (abs_nonneg b)
      _ < 1 := by linarith
  have hs1 : HasSum (fun i : ℕ => cc (a * Real.cos φ) i) (Real.sin (a * Real.cos φ)) :=
    Real.hasSum_sin (a * Real.cos φ)
  have hs2 : HasSum (fun j : ℕ => (-b * Real.cos φ) ^ j) (1 - -b * Real.cos φ)⁻¹ :=
    hasSum_geometric_of_abs_lt_one hr
  have n1 : Summable (fun i : ℕ => ‖cc (a * Real.cos φ) i‖) := hs1.summable.norm
  have n2 : Summable (fun j : ℕ => ‖(-b * Real.cos φ) ^ j‖) := hs2.summable.norm
  have hm := hs1.mul hs2 (summable_mul_of_summable_norm n1 n2)
  have e : Real.sin (a * Real.cos φ) * (1 - -b * Real.cos φ)⁻¹ =
      Real.sin (a * Real.cos φ) / (1 + b * Real.cos φ) := by
    rw [div_eq_mul_inv, sub_eq_add_neg, neg_mul, neg_neg]
  rw [e] at hm
  have e2 : ∀ ij : ℕ × ℕ, cc (a * Real.cos φ) ij.1 * (-b * Real.cos φ) ^ ij.2 =
      cc a ij.1 * (-b) ^ ij.2 * Real.cos φ ^ (2 * ij.1 + 1 + ij.2) := by
    intro ij
    simp only [cc]
    rw [mul_pow, mul_pow, pow_add, div_eq_mul_inv, div_eq_mul_inv]
    ring
  simpa only [e2] using hm

lemma bound_le (a b φ : ℝ) (ij : ℕ × ℕ) :
    ‖cc a ij.1 * (-b) ^ ij.2 * Real.cos φ ^ (2 * ij.1 + 1 + ij.2)‖ ≤ |cc a ij.1| * |b| ^ ij.2 := by
  simp only [norm_mul, norm_pow, Real.norm_eq_abs, abs_neg]
  have h1 : |Real.cos φ| ^ (2 * ij.1 + 1 + ij.2) ≤ 1 :=
    pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one φ)
  have h2 : 0 ≤ |cc a ij.1| * |b| ^ ij.2 := by positivity
  nlinarith

lemma bound_summable (a b : ℝ) (hb : |b| < 1) :
    Summable fun ij : ℕ × ℕ => |cc a ij.1| * |b| ^ ij.2 := by
  have hcs : Summable fun i => |cc a i| := (Real.hasSum_sin a).summable.abs
  have hgs : Summable fun j : ℕ => |b| ^ j :=
    summable_geometric_of_lt_one (abs_nonneg b) hb
  exact summable_mul_of_summable_norm (f := fun i => |cc a i|) (g := fun j : ℕ => |b| ^ j)
      (by simpa using hcs) (by simpa using hgs)

lemma integrated (a b : ℝ) (hb : |b| < 1) :
    HasSum (fun ij : ℕ × ℕ =>
      ∫ φ in Set.Ioc (0:ℝ) (2 * Real.pi), cc a ij.1 * (-b) ^ ij.2 * Real.cos φ ^ (2 * ij.1 + 1 + ij.2))
      (∫ φ in Set.Ioc (0:ℝ) (2 * Real.pi), Real.sin (a * Real.cos φ) / (1 + b * Real.cos φ)) :=
by
  have h := hasSum_integral_of_dominated_convergence
    (μ := volume.restrict (Set.Ioc (0:ℝ) (2 * Real.pi)))
    (F := fun (ij : ℕ × ℕ) (φ : ℝ) => cc a ij.1 * (-b) ^ ij.2 * Real.cos φ ^ (2 * ij.1 + 1 + ij.2))
    (f := fun φ => Real.sin (a * Real.cos φ) / (1 + b * Real.cos φ))
    (fun ij _ => |cc a ij.1| * |b| ^ ij.2) ?_ ?_ ?_ ?_ ?_
  · exact h
  · intro ij
    exact (by fun_prop : Continuous fun φ : ℝ =>
      cc a ij.1 * (-b) ^ ij.2 * Real.cos φ ^ (2 * ij.1 + 1 + ij.2)).aestronglyMeasurable
  · intro ij
    exact Filter.Eventually.of_forall (fun φ => bound_le a b φ ij)
  · exact Filter.Eventually.of_forall (fun _ => bound_summable a b hb)
  · exact integrable_const _
  · exact Filter.Eventually.of_forall (fun φ => pointwise a b φ hb)

theorem the_result :
    ∀ a b : ℝ, -1 < b → b < 0 →
      HasSum (fun ij : ℕ × ℕ =>
        ((-1) ^ ij.1 * a ^ (2 * ij.1 + 1) / (Nat.factorial (2 * ij.1 + 1) : ℝ)) *
          (-b) ^ ij.2 * cosineMoment (2 * ij.1 + 1 + ij.2))
        (∫ φ in (0 : ℝ)..2 * Real.pi, Real.sin (a * Real.cos φ) / (1 + b * Real.cos φ)) := by
  intro a b hb1 hb2
  have hbabs : |b| < 1 := by rw [abs_lt]; constructor <;> linarith
  have hpi : (0:ℝ) ≤ 2 * Real.pi := by positivity
  have key := integrated a b hbabs
  rw [intervalIntegral.integral_of_le hpi]
  refine key.congr_fun ?_
  intro ij
  rw [← intervalIntegral.integral_of_le hpi, intervalIntegral.integral_const_mul,
    integral_cos_pow_eq]
  rfl

end OMA.S_mo_290324

theorem OMA.solution : type_of% @OMA.S_mo_290324.main := OMA.S_mo_290324.the_result

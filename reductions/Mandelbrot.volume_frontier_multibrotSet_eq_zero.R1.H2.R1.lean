import OMAReductions.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R1

-- Reduction Mandelbrot.volume_frontier_multibrotSet_eq_zero.R1.H2.R1 of step Mandelbrot.volume_frontier_multibrotSet_eq_zero.R1.H2
-- Credit: @vovakirdan

/-!
# Parameter polynomials and the Multibrot frontier

For a fixed parameter c consider the polynomials of the critical
orbit evaluated at c+X. Interior membership is equivalent to an
exponential bound on the coefficients, uniform in the iterate number.
Parseval on a small parameter circle proves one direction. Summing
a geometric series on a smaller disk proves the other.

Consequently there are two disjoint ways for a nonescaping parameter
to lie on the frontier. Either some fixed Taylor order is unbounded,
or the bounds for the individual orders grow faster than every
exponential along a subsequence. Neither null-set assertion is assumed
in deriving this pointwise characterization.
-/

namespace OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R1_H2_R1
open Mandelbrot Set Filter Bornology MeasureTheory Metric Polynomial

lemma scale_coeff (P : ℂ[X]) (r : ℂ) (i : ℕ) :
    (P.comp (C r * X)).coeff i = P.coeff i * r^i := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp,coeff_add,hp,hq,coeff_add,add_mul]
  | monomial n a =>
    rw [monomial_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul, C_mul_X_pow_eq_monomial,
      coeff_monomial, coeff_monomial]
    split <;> simp_all

lemma disk_coeff (P : ℂ[X]) (R : ℝ) (hR : 0 ≤ R)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ R) (i : ℕ) : ‖P.coeff i‖ ≤ R := by
  by_cases hi : P.coeff i = 0
  · simpa [hi] using hR
  have hsum : ‖P.coeff i‖^2 ≤ ∑ j ∈ P.support, ‖P.coeff j‖^2 :=
    Finset.single_le_sum (f:=fun j => ‖P.coeff j‖^2) (fun j _ => sq_nonneg _)
      (Polynomial.mem_support_iff.mpr hi)
  rw [P.sum_sq_norm_coeff_eq_circleAverage] at hsum
  have hc : Continuous (fun z : ℂ => ‖P.eval z‖^2) := P.continuous.norm.pow 2
  have hav : Real.circleAverage (fun z : ℂ => ‖P.eval z‖^2) 0 1 ≤ R^2 := by
    refine Real.circleAverage_mono_on_of_le_circle
      (hc.continuousOn.circleIntegrable (by norm_num)) ?_
    intro z hz
    have hh := h z (by simpa [Metric.mem_sphere] using hz)
    exact pow_le_pow_left₀ (norm_nonneg _) hh _
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hR (by decide : (2:ℕ) ≠ 0)).mp (hsum.trans hav)

lemma inner_bound (P : ℂ[X]) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ i, ‖P.coeff i‖ ≤ B) (w : ℂ) (hw : ‖w‖ ≤ 1/2) :
    ‖P.eval w‖ ≤ 2*B := by
  rw [Polynomial.eval_eq_sum_range]
  calc
    _ ≤ ∑ i ∈ Finset.range (P.natDegree+1), ‖P.coeff i * w^i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (P.natDegree+1), B*(1/2:ℝ)^i := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul, norm_pow]
      exact mul_le_mul (h i) (pow_le_pow_left₀ (norm_nonneg _) hw i) (by positivity) hB
    _ ≤ B * (∑' i : ℕ, (1/2:ℝ)^i) := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hB
      exact (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).sum_le_tsum
        _ (fun i _ => by positivity)
    _ = _ := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring

lemma orbit_eval (n k : ℕ) (c z : ℂ) :
    (((fun P : ℂ[X] => P^n + (X+C c))^[k] 0).eval z) =
    (fun w : ℂ => w^n+(z+c))^[k] 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (fun w : ℂ => w^n+(z+c))]
    simp only [eval_add,eval_pow,eval_X,eval_C,ih]

lemma closed_locus (n : ℕ) (hn : 2 ≤ n) : IsClosed (multibrotSet n) := by
  rw [multibrotSet_eq hn, Set.ofPred_forall]
  refine isClosed_iInter fun k => isClosed_le (Continuous.norm ?_) continuous_const
  have hc (j : ℕ) : Continuous (fun c : ℂ => (fun z : ℂ => z^n+c)^[j] 0) := by
    induction j with
    | zero => simpa only [Function.iterate_zero_apply] using (continuous_const : Continuous (fun _ : ℂ => (0 : ℂ)))
    | succ j ih =>
      simp only [Function.iterate_succ_apply']
      exact (ih.pow n).add continuous_id
  exact hc k

theorem interior_criterion (n : ℕ) (hn : 2 ≤ n) (c : ℂ) :
    c ∈ interior (multibrotSet n) ↔
    ∃ r : ℝ, 0 < r ∧ ∃ B : ℝ, ∀ k i : ℕ,
      ‖((fun P : ℂ[X] => P^n + (X+C c))^[k] 0).coeff i‖ * r^i ≤ B := by
  let P (k : ℕ) := (fun Q : ℂ[X] => Q^n + (X+C c))^[k] 0
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  constructor
  · rintro ⟨ε,hε,hball⟩
    let r := ε/2
    have hr : 0 < r := half_pos hε
    let R : ℝ := 2 ^ (n - 1 : ℝ)⁻¹
    have hR : 0 ≤ R := by unfold R; positivity
    refine ⟨r,hr,R,?_⟩
    intro k i
    have hs (z : ℂ) (hz : ‖z‖ = 1) : ‖((P k).comp (C (r:ℂ)*X)).eval z‖ ≤ R := by
      rw [eval_comp,eval_mul,eval_C,eval_X]
      unfold P
      rw [orbit_eval]
      have hmem : (r:ℂ)*z+c ∈ multibrotSet n := by
        apply hball
        rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_right,norm_mul,hz,mul_one,
          Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
        exact half_lt_self hε
      rw [multibrotSet_eq hn] at hmem
      exact hmem k
    have h := disk_coeff _ R hR hs i
    rw [scale_coeff,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] at h
    exact h
  · rintro ⟨r,hr,B,hB⟩
    have hb : 0 ≤ B := le_trans (mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)) (hB 0 0)
    refine ⟨r/2, half_pos hr,?_⟩
    intro y hy
    let z := (y-c)/(r:ℂ)
    have hz : ‖z‖ ≤ 1/2 := by
      unfold z
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,div_le_iff₀ hr]
      rw [Metric.mem_ball,dist_eq_norm] at hy
      linarith
    have hr0 : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hzc : (r:ℂ)*z+c=y := by unfold z; rw [mul_div_cancel₀ _ hr0, sub_add_cancel]
    have hall (k : ℕ) : ‖(fun w : ℂ => w^n+y)^[k] 0‖ ≤ 2*B := by
      have hh (i : ℕ) : ‖((P k).comp (C (r:ℂ)*X)).coeff i‖ ≤ B := by
        rw [scale_coeff,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
        exact hB k i
      have he := inner_bound _ B hb hh z hz
      rw [eval_comp,eval_mul,eval_C,eval_X] at he
      unfold P at he
      rw [orbit_eval,hzc] at he
      exact he
    intro hesc
    have hh := hesc (isBounded_closedBall (x := (0:ℂ)) (r := 2*B))
    rw [Filter.mem_map, Filter.mem_atTop_sets] at hh
    obtain ⟨k,hk⟩ := hh
    exact not_lt_of_ge (hall k) (by simpa using hk k le_rfl)

lemma frontier_criterion (n : ℕ) (hn : 2 ≤ n) (c : ℂ) :
    c ∈ frontier (multibrotSet n) ↔ c ∈ multibrotSet n ∧
      ∀ r : ℝ, 0 < r → ∀ B : ℝ, ∃ k i : ℕ,
        B < ‖((fun P : ℂ[X] => P^n + (X+C c))^[k] 0).coeff i‖ * r^i := by
  rw [(closed_locus n hn).frontier_eq, Set.mem_sdiff, interior_criterion n hn]
  push Not
  rfl

lemma dichotomy (n : ℕ) (hn : 2 ≤ n) :
    let a := fun (c : ℂ) (k i : ℕ) =>
      ‖((fun P : ℂ[X] => P^n + (X+C c))^[k] 0).coeff i‖
    frontier (multibrotSet n) =
    {c : ℂ | c ∈ multibrotSet n ∧ ∃ i : ℕ, ∀ B : ℝ, ∃ k : ℕ, B < a c k i} ∪
    {c : ℂ | c ∈ multibrotSet n ∧ (∀ i : ℕ, ∃ B : ℝ, ∀ k : ℕ, a c k i ≤ B) ∧
        ∀ L : ℝ, 0 < L → ∀ I : ℕ, ∃ k i : ℕ, I < i ∧ L^i < a c k i} := by
  intro a
  ext c
  simp only [Set.mem_union,Set.mem_ofPred_eq]
  constructor
  · intro hc
    obtain ⟨hm,hg⟩ := (frontier_criterion n hn c).mp hc
    by_cases h : ∃ i : ℕ, ∀ B : ℝ, ∃ k : ℕ, B < a c k i
    · exact Or.inl ⟨hm,h⟩
    push Not at h
    refine Or.inr ⟨hm,h,?_⟩
    intro L hL I
    choose b hb using h
    let B := 1 + ∑ j ∈ Finset.range (I+1), |b j| * (L⁻¹)^j
    have B1 : 1 ≤ B := le_add_of_nonneg_right (by positivity)
    obtain ⟨k,i,hi⟩ := hg L⁻¹ (by positivity) B
    change B < a c k i * (L⁻¹)^i at hi
    refine ⟨k,i,?_,?_⟩
    · by_contra hlo
      have hh : a c k i * (L⁻¹)^i ≤ |b i| * (L⁻¹)^i :=
        mul_le_mul_of_nonneg_right ((hb i k).trans (le_abs_self _)) (by positivity)
      have hs := Finset.single_le_sum (f:=fun j => |b j| * (L⁻¹)^j)
        (s:=Finset.range (I+1)) (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega : i < I+1))
      unfold B at hi
      linarith
    · rw [inv_pow, ← div_eq_mul_inv, lt_div_iff₀ (by positivity)] at hi
      exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_right B1 (by positivity : 0 ≤ L^i)) hi
  · intro hc
    apply (frontier_criterion n hn c).mpr
    rcases hc with ⟨hm,i,h⟩ | ⟨hm,_,h⟩
    · refine ⟨hm,?_⟩
      intro r hr B
      obtain ⟨k,hk⟩ := h (B/r^i)
      exact ⟨k,i,(div_lt_iff₀ (by positivity)).mp hk⟩
    · refine ⟨hm,?_⟩
      intro r hr B
      let D := max 1 (B+1)
      have hD : 1 ≤ D := le_max_left _ _
      have hB : B < D := lt_of_lt_of_le (by linarith : B < B+1) (le_max_right _ _)
      have hd : 0 < D := lt_of_lt_of_le zero_lt_one hD
      obtain ⟨k,i,hi,hk⟩ := h (D/r) (by positivity) 0
      rw [div_pow, div_lt_iff₀ (by positivity)] at hk
      have hh : D ≤ D^i := by simpa using pow_le_pow_right₀ hD (show 1 ≤ i from hi)
      exact ⟨k,i,lt_trans (hB.trans_le hh) hk⟩

/-- A fixed order of the parameter Taylor expansion grows without bound. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    volume {c : ℂ | c ∈ multibrotSet n ∧ ∃ i : ℕ, ∀ B : ℝ, ∃ k : ℕ,
      B < ‖((fun P : ℂ[X] => P^n + (X+C c))^[k] 0).coeff i‖} = 0

/-- All fixed orders are bounded, but arbitrarily high orders exceed
every exponential envelope. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    let a := fun (c : ℂ) (k i : ℕ) =>
      ‖((fun P : ℂ[X] => P^n + (X+C c))^[k] 0).coeff i‖
    volume {c : ℂ | c ∈ multibrotSet n ∧ (∀ i : ℕ, ∃ B : ℝ, ∀ k : ℕ, a c k i ≤ B) ∧
        ∀ L : ℝ, 0 < L → ∀ I : ℕ, ∃ k i : ℕ, I < i ∧ L^i < a c k i} = 0

theorem necessary (h : OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro n hn
    have hh := h n hn
    rw [dichotomy n hn] at hh
    exact measure_mono_null Set.subset_union_left hh
  · intro n hn
    have hh := h n hn
    rw [dichotomy n hn] at hh
    exact measure_mono_null Set.subset_union_right hh

theorem main : H1 → H2 → OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R1.H2 := by
  intro h₁ h₂ n hn
  rw [dichotomy n hn]
  exact measure_union_null (h₁ n hn) (h₂ n hn)

end OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R1_H2_R1

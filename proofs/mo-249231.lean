import OMAStatements.S_mo_249231
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_mo_249231
open Set
open scoped BigOperators

namespace OMA.S_mo_249231

private lemma exp_unique {f : ℝ → ℝ} {u v : ℝ}
    (hu : ∃ R : ℝ, ComparableOn (Ici R) f (fun t => Real.exp (u*t)))
    (hv : ∃ R : ℝ, ComparableOn (Ici R) f (fun t => Real.exp (v*t))) : u = v := by
  have aux {i j A B R S : ℝ} (hA : 0 < A) (hB : 0 < B)
      (h : ∀ t ≥ R, S ≤ t → A * Real.exp (i*t) ≤ B * Real.exp (j*t)) : i ≤ j := by
    by_contra! hji
    let t := max (max R S) ((Real.log (B/A) + 1) / (i-j))
    have ht := h t (le_max_left R S |>.trans (le_max_left _ _))
      (le_max_right R S |>.trans (le_max_left _ _))
    have ht' : Real.exp ((i-j)*t) ≤ B/A := by
      rw [sub_mul, Real.exp_sub, le_div_iff₀ hA, div_mul_eq_mul_div,
        div_le_iff₀ (Real.exp_pos _)]
      simpa [mul_comm] using ht
    have hlog := Real.log_le_log (Real.exp_pos _) ht'
    rw [Real.log_exp] at hlog
    have hlarge := (div_le_iff₀ (sub_pos.mpr hji)).mp
      (le_max_right (max R S) ((Real.log (B/A) + 1) / (i-j)))
    linarith [show t * (i-j) = (i-j)*t from mul_comm ..]
  obtain ⟨R, l, U, hl, hU, hR⟩ := hu
  obtain ⟨S, L, V, hL, hV, hS⟩ := hv
  exact le_antisymm
    (aux hl hV fun t hRt hSt => (hR t hRt).1.trans (hS t hSt).2)
    (aux hL hU fun t hSt hRt => (hS t hSt).1.trans (hR t hRt).2)

private lemma ball_growth {m q : ℕ} {a A : ℝ} (ha : 0 < a) (hA : 0 < A) :
    HasGrowthBase m q a A (Real.exp (a * (radialDegree m q q : ℝ))) := by
  let D := radialDegree m q q
  let coeff (j : ℕ) : ℝ := ((q.choose j : ℕ) : ℝ) / (radialDegree m q j : ℝ)
  let C := ∑ j ∈ Finset.range (q+1), coeff j
  have hd (j : ℕ) : 0 < radialDegree m q j := by unfold radialDegree; omega
  have hcoef (j : ℕ) : 0 ≤ coeff j := by
    dsimp [coeff]
    exact div_nonneg (by positivity) (by exact_mod_cast (hd j).le)
  have hct : coeff q = 1 / (D : ℝ) := by simp [coeff, D]
  have hct' : 0 < coeff q := by
    rw [hct]
    exact one_div_pos.mpr (by exact_mod_cast hd q)
  have hqm : q ∈ Finset.range (q+1) := Finset.mem_range.mpr (Nat.lt_succ_self q)
  have hC : 0 < C := hct'.trans_le <| Finset.single_le_sum (fun j _ => hcoef j) hqm
  refine ⟨1/a, by positivity, (A/a) * coeff q * (1/4 : ℝ)^D, (A/a)*C,
    by positivity, by positivity, ?_⟩
  intro r hr
  have hat : 1 ≤ a*r := by
    have h := (div_le_iff₀ ha).mp hr
    linarith
  have he : 2 ≤ Real.exp (a*r) := by linarith [Real.add_one_le_exp (a*r)]
  have hinv : Real.exp (-(a*r)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hl : Real.exp (a*r)/4 ≤ Real.sinh (a*r) := by rw [Real.sinh_eq]; linarith
  have hu : Real.sinh (a*r) ≤ Real.exp (a*r) := by
    rw [Real.sinh_eq]
    linarith [Real.exp_pos (-(a*r)), Real.exp_pos (a*r)]
  have hs : 0 ≤ Real.sinh (a*r) := (by positivity : 0 ≤ Real.exp (a*r)/4).trans hl
  have hexp : (Real.exp (a * (D : ℝ))) ^ r = (Real.exp (a*r))^D := by
    rw [← Real.exp_mul, ← Real.exp_nat_mul]
    congr 1
    ring
  change ((A/a)*coeff q*(1/4 : ℝ)^D) * Real.exp (a * (D : ℝ)) ^ r ≤
      (A/a) * (∑ j ∈ Finset.range (q+1), coeff j * Real.sinh (a*r)^radialDegree m q j) ∧
    (A/a) * (∑ j ∈ Finset.range (q+1), coeff j * Real.sinh (a*r)^radialDegree m q j) ≤
      ((A/a)*C) * Real.exp (a * (D : ℝ)) ^ r
  rw [hexp]
  constructor
  · calc
      _ = (A/a) * (coeff q * (Real.exp (a*r)/4)^D) := by
        simp only [div_pow, one_pow]
        ring
      _ ≤ (A/a) * (coeff q * Real.sinh (a*r)^D) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl _) (hcoef q))
          (by positivity)
      _ ≤ _ := by
        have htop : coeff q * Real.sinh (a*r)^radialDegree m q q ≤
            ∑ j ∈ Finset.range (q+1), coeff j * Real.sinh (a*r)^radialDegree m q j :=
          Finset.single_le_sum (fun j _ => mul_nonneg (hcoef j) (pow_nonneg hs _)) hqm
        exact mul_le_mul_of_nonneg_left htop (by positivity)
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    dsimp [C]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    have hj' : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hdeg : radialDegree m q j ≤ D := by dsimp [D, radialDegree]; omega
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hs hu _).trans
      (pow_le_pow_right₀ (by linarith) hdeg)) (hcoef j)

private lemma growth_iff {m q : ℕ} {a A base : ℝ} (ha : 0 < a) (hA : 0 < A) (hbase : 0 < base) :
    HasGrowthBase m q a A base ↔ base = Real.exp (a * (radialDegree m q q : ℝ)) := by
  refine ⟨fun h => ?_, fun h => h ▸ ball_growth ha hA⟩
  rcases h with ⟨R, _, hR⟩
  obtain ⟨S, _, hS⟩ := ball_growth (m := m) (q := q) ha hA
  have hR' : ComparableOn (Ici R) (ballVolume m q a A) (fun t => Real.exp (Real.log base * t)) := by
    simpa only [Real.rpow_def_of_pos hbase] using hR
  have hS' : ComparableOn (Ici S) (ballVolume m q a A)
      (fun t => Real.exp (a * ↑(radialDegree m q q) * t)) := by
    simpa only [← Real.exp_mul] using hS
  rw [← Real.exp_log hbase, exp_unique ⟨R, hR'⟩ ⟨S, hS'⟩]

section Heisenberg

variable {ι κ : Type} [Fintype ι] [Fintype κ]

private lemma bracket_self (T : ι → ι → E κ) (x : E ι) :
    bracket T x x = 0 := by simp [bracket, mul_comm]

private lemma bracket_zero_left (T : ι → ι → E κ) (y : E ι) :
    bracket T 0 y = 0 := by simp [bracket]

private lemma bracket_zero_right (T : ι → ι → E κ) (x : E ι) :
    bracket T x 0 = 0 := by simp [bracket]

private lemma bracket_swap (T : ι → ι → E κ) (x y : E ι) :
    bracket T y x = -bracket T x y := by
  simp only [bracket, ← Finset.sum_neg_distrib, ← neg_smul]
  congr 1
  funext i
  congr 1
  funext j
  congr 1
  ring

private lemma bracket_sub_sub (T : ι → ι → E κ) (x y z : E ι) :
    bracket T (y-x) (z-y) = bracket T y z - bracket T x z + bracket T x y := by
  simp only [bracket, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  congr 1
  funext i
  congr 1
  funext j
  rw [← sub_smul, ← add_smul]
  congr 1
  simp only [Pi.sub_apply]
  ring

private lemma bracket_line (T : ι → ι → E κ) (x : E ι) (u v : ℝ) :
    bracket T (u • x) (v • x) = 0 := by
  unfold bracket
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  rw [show (u • x) i * (v • x) j - (u • x) j * (v • x) i = 0 by
    simp only [Pi.smul_apply, smul_eq_mul]
    ring, zero_smul]

private noncomputable def bracketBound (T : ι → ι → E κ) : ℝ := 1 + ∑ i, ∑ j, ‖T i j‖

private lemma bracketBound_ge (T : ι → ι → E κ) : 1 ≤ bracketBound T := by
  unfold bracketBound
  suffices 0 ≤ ∑ i, ∑ j, ‖T i j‖ by linarith
  positivity

private lemma bracket_norm (T : ι → ι → E κ) (x y : E ι) :
    ‖bracket T x y‖ ≤ 2 * bracketBound T * ‖x‖ * ‖y‖ := by
  have hpt (i j : ι) : ‖x i * y j‖ ≤ ‖x‖ * ‖y‖ := by
    rw [norm_mul]
    exact mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm y j)
      (norm_nonneg _) (norm_nonneg _)
  calc
    _ ≤ ∑ i, ∑ j, (2 * ‖x‖ * ‖y‖) * ‖T i j‖ := by
      unfold bracket
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i _
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact (norm_sub_le _ _).trans (by linarith [hpt i j, hpt j i])
    _ = (2 * ‖x‖ * ‖y‖) * (∑ i, ∑ j, ‖T i j‖) := by simp only [Finset.mul_sum]
    _ ≤ (2 * ‖x‖ * ‖y‖) * bracketBound T := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold bracketBound
      linarith
    _ = _ := by ring

private lemma central_swap (T : ι → ι → E κ) (p q : Coordinates ι κ) :
    centralDifference T q p = -centralDifference T p q := by
  simp only [centralDifference, bracket_swap T p.1 q.1]
  abel

private lemma central_triangle (T : ι → ι → E κ) (p q r : Coordinates ι κ) :
    centralDifference T p r = centralDifference T p q + centralDifference T q r +
      bracket T (q.1-p.1) (r.1-q.1) := by
  simp only [centralDifference, bracket_sub_sub]
  abel

private noncomputable def chartDistance (T : ι → ι → E κ) (p q : Coordinates ι κ) : ℝ :=
  max ‖q.1-p.1‖ (Real.sqrt (‖centralDifference T p q‖ / bracketBound T))

private lemma chart_nonneg (T : ι → ι → E κ) (p q : Coordinates ι κ) :
    0 ≤ chartDistance T p q := (norm_nonneg _).trans (le_max_left _ _)

private lemma chart_horizontal_le (T : ι → ι → E κ) (p q : Coordinates ι κ) :
    ‖q.1-p.1‖ ≤ chartDistance T p q := le_max_left _ _

private lemma chart_central_le (T : ι → ι → E κ) (p q : Coordinates ι κ) :
    ‖centralDifference T p q‖ ≤ bracketBound T * (chartDistance T p q)^2 := by
  have hM : 0 < bracketBound T := zero_lt_one.trans_le (bracketBound_ge T)
  have h : Real.sqrt (‖centralDifference T p q‖ / bracketBound T) ≤ chartDistance T p q :=
    le_max_right _ _
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt (by positivity)] at hs
  exact (div_le_iff₀' hM).mp hs

private noncomputable def chartMetric (T : ι → ι → E κ) : MetricSpace (Coordinates ι κ) where
  dist := chartDistance T
  dist_self p := by
    simp [chartDistance, centralDifference, bracket_self]
  dist_comm p q := by
    unfold chartDistance
    rw [norm_sub_rev, central_swap T p q, norm_neg]
  dist_triangle p q r := by
    let A := chartDistance T p q
    let B := chartDistance T q r
    let M := bracketBound T
    have hA : 0 ≤ A := chart_nonneg _ _ _
    have hB : 0 ≤ B := chart_nonneg _ _ _
    have hM : 0 < M := zero_lt_one.trans_le (bracketBound_ge T)
    have hpq : ‖q.1-p.1‖ ≤ A := chart_horizontal_le _ _ _
    have hqr : ‖r.1-q.1‖ ≤ B := chart_horizontal_le _ _ _
    have hc : ‖centralDifference T p r‖ ≤ M*(A+B)^2 := by
      rw [central_triangle T p q r]
      calc
        _ ≤ (‖centralDifference T p q‖ + ‖centralDifference T q r‖) +
            ‖bracket T (q.1-p.1) (r.1-q.1)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ (M*A^2 + M*B^2) + 2*M*A*B := by
          apply add_le_add (add_le_add (chart_central_le _ _ _) (chart_central_le _ _ _))
          exact (bracket_norm _ _ _).trans <|
            mul_le_mul (mul_le_mul_of_nonneg_left hpq (by positivity)) hqr
              (norm_nonneg _) (by positivity)
        _ = _ := by ring
    change chartDistance T p r ≤ A+B
    apply max_le
    · rw [show r.1 - p.1 = (q.1-p.1) + (r.1-q.1) by abel]
      exact (norm_add_le _ _).trans (add_le_add hpq hqr)
    · exact (Real.sqrt_le_iff.mpr ⟨by positivity, (div_le_iff₀' hM).mpr hc⟩)
  eq_of_dist_eq_zero {p q} h := by
    change chartDistance T p q = 0 at h
    have h₁ : q.1 = p.1 := sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm ((chart_horizontal_le T p q).trans_eq h) (norm_nonneg _)))
    have h₂ := chart_central_le T p q
    rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at h₂
    have hc : centralDifference T p q = 0 :=
      norm_eq_zero.mp (le_antisymm h₂ (norm_nonneg _))
    rw [centralDifference, h₁, bracket_self, sub_zero] at hc
    exact Prod.ext h₁.symm (sub_eq_zero.mp hc).symm

private lemma chart_compare (T : ι → ι → E κ) (p q : Coordinates ι κ) :
    chartDistance T p q ≤ heisenbergGauge T p q ∧
    heisenbergGauge T p q ≤ bracketBound T * chartDistance T p q := by
  let M := bracketBound T
  let d := chartDistance T p q
  have hM : 1 ≤ M := bracketBound_ge T
  have hM' : 0 < M := by linarith
  have hd : 0 ≤ d := chart_nonneg _ _ _
  constructor
  · apply max_le (le_max_left _ _)
    apply (Real.sqrt_le_sqrt ?_).trans (le_max_right _ _)
    exact (div_le_iff₀ hM').mpr (le_mul_of_one_le_right (norm_nonneg _) hM)
  · apply max_le ((chart_horizontal_le T p q).trans (le_mul_of_one_le_left hd hM))
    apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc
      _ ≤ M*d^2 := chart_central_le T p q
      _ ≤ (M*d)^2 := by
        calc
          _ ≤ M*(M*d^2) := le_mul_of_one_le_left (by positivity) hM
          _ = _ := by ring

end Heisenberg

section Sphericalization

variable {α : Type} [MetricSpace α]

private noncomputable def radius (o x : α) : ℝ := 1 + dist x o

private lemma radius_ge (o x : α) : 1 ≤ radius o x := by
  unfold radius
  linarith [dist_nonneg (x := x) (y := o)]

private lemma radius_pos (o x : α) : 0 < radius o x := zero_lt_one.trans_le (radius_ge o x)

private lemma radius_diff (o p q : α) : radius o q - radius o p ≤ dist p q := by
  have h := dist_triangle q p o
  rw [dist_comm q p] at h
  unfold radius
  linarith

private noncomputable def normalizedGauge (o : α) : Option α → Option α → ℝ
  | some p, some q => dist p q / (radius o p * radius o q)
  | some p, none | none, some p => 1 / radius o p
  | none, none => 0

private lemma normalized_nonneg (o : α) (p q : Option α) : 0 ≤ normalizedGauge o p q := by
  cases p <;> cases q <;> simp only [normalizedGauge]
  all_goals first | positivity | exact le_rfl |
    exact div_nonneg dist_nonneg (mul_pos (radius_pos _ _) (radius_pos _ _)).le |
    exact one_div_nonneg.mpr (radius_pos _ _).le

private lemma normalized_comm (o : α) (p q : Option α) :
    normalizedGauge o p q = normalizedGauge o q p := by
  cases p <;> cases q
  all_goals simp [normalizedGauge, dist_comm, mul_comm]

private lemma normalized_le_dist (o p q : α) :
    normalizedGauge o (some p) (some q) ≤ dist p q := by
  unfold normalizedGauge
  exact div_le_self dist_nonneg (one_le_mul_of_one_le_of_one_le (radius_ge _ _) (radius_ge _ _))

private noncomputable def cutoff (o x p : α) : ℝ :=
  max 0 (1 - dist x p / radius o x)

private lemma cutoff_nonneg (o x p : α) : 0 ≤ cutoff o x p := le_max_left _ _

private lemma cutoff_le_one (o x p : α) : cutoff o x p ≤ 1 := by
  apply max_le zero_le_one
  have := div_nonneg (dist_nonneg (x := x) (y := p)) (radius_pos o x).le
  linarith

private lemma cutoff_difference (o x p q : α) :
    |cutoff o x p - cutoff o x q| ≤ dist p q / radius o x := by
  have oneSide (p q : α) : cutoff o x p - cutoff o x q ≤ dist p q / radius o x := by
    have h := dist_triangle x p q
    have h' := div_le_div_of_nonneg_right h (radius_pos o x).le
    rw [add_div] at h'
    have hq : 1 - dist x q / radius o x ≤ cutoff o x q := le_max_right _ _
    have hz : 0 ≤ cutoff o x q := cutoff_nonneg _ _ _
    have hdiv : 0 ≤ dist p q / radius o x := div_nonneg dist_nonneg (radius_pos o x).le
    apply sub_le_iff_le_add.mpr
    apply max_le (by linarith)
    linarith
  refine abs_le.mpr ⟨?_, oneSide p q⟩
  have h := oneSide q p
  rw [dist_comm q p] at h
  linarith

private noncomputable def profile (o x : α) : Option α → ℝ
  | some p => cutoff o x p / radius o p
  | none => 0

private lemma profile_bound (o x p : α) :
    0 ≤ profile o x (some p) ∧ profile o x (some p) ≤ 1 / radius o p :=
  ⟨div_nonneg (cutoff_nonneg _ _ _) (radius_pos _ _).le,
    div_le_div_of_nonneg_right (cutoff_le_one _ _ _) (radius_pos _ _).le⟩

private lemma profile_self (o p : α) : profile o p (some p) = 1 / radius o p := by
  simp [profile, cutoff]

private lemma cutoff_support (o x p : α) (hp : cutoff o x p ≠ 0) :
    radius o p ≤ 2 * radius o x := by
  have hc : 0 < cutoff o x p := lt_of_le_of_ne (cutoff_nonneg _ _ _) (Ne.symm hp)
  have h : 0 < 1 - dist x p / radius o x := by
    simpa only [cutoff, lt_max_iff, lt_irrefl, false_or] using hc
  have hd : dist x p < radius o x :=
    (div_lt_one (radius_pos o x)).mp (by linarith)
  have htri := dist_triangle p x o
  rw [dist_comm p x] at htri
  unfold radius at *
  linarith

private lemma profile_lipschitz (o x : α) (p q : Option α) :
    |profile o x p - profile o x q| ≤ 3 * normalizedGauge o p q := by
  have finite (p q : α) (hpq : radius o p ≤ radius o q) :
      |profile o x (some p) - profile o x (some q)| ≤
        3 * normalizedGauge o (some p) (some q) := by
    by_cases hzero : cutoff o x p = 0 ∧ cutoff o x q = 0
    · simp only [profile, hzero.1, hzero.2, zero_div, sub_self, abs_zero]
      exact mul_nonneg (by norm_num) (normalized_nonneg o _ _)
    have hp : 0 < radius o p := radius_pos _ _
    have hq : 0 < radius o q := radius_pos _ _
    have hx : 0 < radius o x := radius_pos _ _
    have hrad : radius o p ≤ 2 * radius o x := by
      by_cases h : cutoff o x p = 0
      · exact hpq.trans (cutoff_support o x q (fun hq' => hzero ⟨h, hq'⟩))
      · exact cutoff_support o x p h
    have hinv : 0 ≤ 1/radius o p - 1/radius o q :=
      sub_nonneg.mpr (one_div_le_one_div_of_le hp hpq)
    have hinv' : 1/radius o p - 1/radius o q ≤ normalizedGauge o (some p) (some q) := by
      rw [normalizedGauge, show 1/radius o p - 1/radius o q =
          (radius o q - radius o p)/(radius o p * radius o q) by field_simp]
      exact div_le_div_of_nonneg_right (radius_diff o p q) (by positivity)
    have hd' : (dist p q / radius o x) / radius o q ≤
        2 * normalizedGauge o (some p) (some q) := by
      rw [normalizedGauge, div_div, ← mul_div_assoc]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have h := mul_le_mul_of_nonneg_left hrad (mul_nonneg (dist_nonneg (x := p) (y := q)) hq.le)
      nlinarith
    calc
      _ = |cutoff o x p * (1/radius o p - 1/radius o q) +
            (cutoff o x p - cutoff o x q) / radius o q| := by
          congr 1
          simp only [profile]
          ring
      _ ≤ |cutoff o x p * (1/radius o p - 1/radius o q)| +
            |(cutoff o x p - cutoff o x q) / radius o q| := abs_add_le _ _
      _ ≤ normalizedGauge o (some p) (some q) + 2 * normalizedGauge o (some p) (some q) := by
        rw [abs_of_nonneg (mul_nonneg (cutoff_nonneg _ _ _) hinv), abs_div, abs_of_pos hq]
        exact add_le_add ((mul_le_of_le_one_left hinv (cutoff_le_one _ _ _)).trans hinv')
          ((div_le_div_of_nonneg_right (cutoff_difference o x p q) hq.le).trans hd')
      _ = _ := by ring
  cases p with
  | none =>
    cases q with
    | none => simp [profile, normalizedGauge]
    | some q =>
      rw [abs_sub_comm]
      simp only [profile, sub_zero, normalizedGauge]
      have h := profile_bound o x q
      change 0 ≤ cutoff o x q / radius o q ∧ _ at h
      rw [abs_of_nonneg h.1]
      exact h.2.trans (by have := one_div_pos.mpr (radius_pos o q); linarith)
  | some p =>
    cases q with
    | none =>
      simp only [profile, sub_zero, normalizedGauge]
      have h := profile_bound o x p
      change 0 ≤ cutoff o x p / radius o p ∧ _ at h
      rw [abs_of_nonneg h.1]
      exact h.2.trans (by have := one_div_pos.mpr (radius_pos o p); linarith)
    | some q =>
      rcases le_total (radius o p) (radius o q) with h | h
      · exact finite p q h
      · rw [abs_sub_comm, normalized_comm]
        exact finite q p h

private noncomputable def sphericalDistance (o : α) (p q : Option α) : ℝ :=
  sSup (range (fun x : α => |profile o x p - profile o x q|))

private lemma profile_le_spherical (o x : α) (p q : Option α) :
    |profile o x p - profile o x q| ≤ sphericalDistance o p q :=
  le_csSup ⟨_, by
    rintro _ ⟨w, rfl⟩
    exact profile_lipschitz o w p q⟩ (mem_range_self x)

private lemma spherical_upper (o : α) (p q : Option α) :
    sphericalDistance o p q ≤ 3 * normalizedGauge o p q :=
  csSup_le ⟨_, mem_range_self o⟩ (by
    rintro _ ⟨x, rfl⟩
    exact profile_lipschitz o x p q)

private lemma spherical_comm (o : α) (p q : Option α) :
    sphericalDistance o p q = sphericalDistance o q p := by
  unfold sphericalDistance
  simp only [abs_sub_comm]

private lemma spherical_lower (o : α) (p q : Option α) :
    normalizedGauge o p q ≤ 2 * sphericalDistance o p q := by
  have hnon (p q : Option α) : 0 ≤ sphericalDistance o p q :=
    (abs_nonneg _).trans (profile_le_spherical o o p q)
  have infinite (p : α) : normalizedGauge o (some p) none ≤
      2 * sphericalDistance o (some p) none := by
    have h := profile_le_spherical o p (some p) none
    rw [profile_self, show profile o p none = 0 from rfl, sub_zero,
      abs_of_pos (one_div_pos.mpr (radius_pos _ _))] at h
    simp only [normalizedGauge]
    linarith [hnon (some p) none]
  have finite (p q : α) (hpq : radius o p ≤ radius o q) :
      normalizedGauge o (some p) (some q) ≤ 2 * sphericalDistance o (some p) (some q) := by
    have hp := radius_pos o p
    have hq := radius_pos o q
    have habs := (le_abs_self _).trans (profile_le_spherical o p (some p) (some q))
    rw [profile_self] at habs
    by_cases h : dist p q ≤ radius o p
    · have h' : cutoff o p q = 1 - dist p q / radius o p := by
        unfold cutoff
        rw [max_eq_right]
        linarith [(div_le_one hp).mpr h]
      change 1 / radius o p - cutoff o p q / radius o q ≤ _ at habs
      rw [h'] at habs
      have hinv := one_div_le_one_div_of_le hp hpq
      have hdiff : normalizedGauge o (some p) (some q) ≤
          1 / radius o p - (1 - dist p q / radius o p) / radius o q := by
        rw [sub_div, div_div, normalizedGauge]
        linarith
      linarith [hdiff.trans habs, hnon (some p) (some q)]
    · have h' : cutoff o p q = 0 := by
        unfold cutoff
        rw [max_eq_left]
        linarith [(div_le_one hp).not.mpr h]
      change 1 / radius o p - cutoff o p q / radius o q ≤ _ at habs
      rw [h', zero_div, sub_zero] at habs
      have htriangle := dist_triangle p o q
      rw [dist_comm o q] at htriangle
      have hd : dist p q ≤ 2 * radius o q := by
        unfold radius at hpq ⊢
        linarith
      have hg : normalizedGauge o (some p) (some q) ≤ 2 * (1 / radius o p) := by
        rw [normalizedGauge, mul_one_div, div_le_div_iff₀ (by positivity) hp]
        nlinarith [mul_le_mul_of_nonneg_right hd hp.le]
      linarith
  cases p with
  | none =>
    cases q with
    | none => exact mul_nonneg (by norm_num) (hnon none none)
    | some q =>
      rw [normalized_comm, spherical_comm]
      exact infinite q
  | some p =>
    cases q with
    | none => exact infinite p
    | some q =>
      rcases le_total (radius o p) (radius o q) with h | h
      · exact finite p q h
      · rw [normalized_comm, spherical_comm]
        exact finite q p h

private noncomputable def sphericalMetric (o : α) : MetricSpace (Option α) where
  dist := sphericalDistance o
  dist_self p := by
    letI : Nonempty α := ⟨o⟩
    simp [sphericalDistance]
  dist_comm := spherical_comm o
  dist_triangle p q r := by
    apply csSup_le ⟨_, mem_range_self o⟩
    rintro _ ⟨x, rfl⟩
    exact (abs_sub_le _ _ _).trans (add_le_add
      (profile_le_spherical o x p q) (profile_le_spherical o x q r))
  eq_of_dist_eq_zero {p q} h := by
    change sphericalDistance o p q = 0 at h
    have h' := spherical_lower o p q
    rw [h, mul_zero] at h'
    cases p with
    | none =>
      cases q with
      | none => rfl
      | some q => exact False.elim ((not_le_of_gt (one_div_pos.mpr (radius_pos o q))) h')
    | some p =>
      cases q with
      | none => exact False.elim ((not_le_of_gt (one_div_pos.mpr (radius_pos o p))) h')
      | some q =>
        have h'' : dist p q ≤ 0 := by
          simpa using (div_le_iff₀ (mul_pos (radius_pos o p) (radius_pos o q))).mp h'
        exact congrArg some (eq_of_dist_eq_zero (le_antisymm h'' dist_nonneg))

end Sphericalization

section VisualThreshold

private def ComparableDistances {α : Type} (f g : α → α → ℝ) : Prop :=
  ComparableOn univ (fun pq : α × α => f pq.1 pq.2) (fun pq => g pq.1 pq.2)

private lemma comparableDistances_iff {α : Type} {f g : α → α → ℝ} :
    ComparableDistances f g ↔
      ∃ l U : ℝ, 0 < l ∧ 0 < U ∧ ∀ p q, l*g p q ≤ f p q ∧ f p q ≤ U*g p q := by
  constructor
  · rintro ⟨l, U, hl, hU, h⟩
    exact ⟨l, U, hl, hU, fun p q => h (p,q) (mem_univ _)⟩
  · rintro ⟨l, U, hl, hU, h⟩
    exact ⟨l, U, hl, hU, fun pq _ => h pq.1 pq.2⟩

private lemma comparable_symm {α : Type} {f g : α → α → ℝ}
    (h : ComparableDistances f g) : ComparableDistances g f := by
  obtain ⟨l, U, hl, hU, h⟩ := comparableDistances_iff.mp h
  apply comparableDistances_iff.mpr
  refine ⟨1/U, 1/l, by positivity, by positivity, fun p q => ?_⟩
  constructor
  · rw [one_div_mul_eq_div, div_le_iff₀ hU, mul_comm]
    exact (h p q).2
  · rw [one_div_mul_eq_div, le_div_iff₀ hl, mul_comm]
    exact (h p q).1

private lemma comparable_trans {α : Type} {f g h : α → α → ℝ}
    (hf : ComparableDistances f g) (hg : ComparableDistances g h) :
    ComparableDistances f h := by
  obtain ⟨l, U, hl, hU, hf⟩ := comparableDistances_iff.mp hf
  obtain ⟨l', U', hl', hU', hg⟩ := comparableDistances_iff.mp hg
  apply comparableDistances_iff.mpr
  refine ⟨l*l', U*U', by positivity, by positivity, fun p q => ?_⟩
  simp only [mul_assoc]
  exact ⟨(mul_le_mul_of_nonneg_left (hg p q).1 hl.le).trans (hf p q).1,
    (hf p q).2.trans (mul_le_mul_of_nonneg_left (hg p q).2 hU.le)⟩

private lemma comparable_rpow {α : Type} {f g : α → α → ℝ}
    (hg : ∀ p q, 0 ≤ g p q) (h : ComparableDistances f g) {p : ℝ} (hp : 0 ≤ p) :
    ComparableDistances (fun x y => f x y ^ p) (fun x y => g x y ^ p) := by
  obtain ⟨l, U, hl, hU, h⟩ := comparableDistances_iff.mp h
  apply comparableDistances_iff.mpr
  refine ⟨l^p, U^p, by positivity, by positivity, fun x y => ?_⟩
  have hgl : 0 ≤ l*g x y := mul_nonneg hl.le (hg x y)
  have hfl : 0 ≤ f x y := hgl.trans (h x y).1
  rw [← Real.mul_rpow hl.le (hg x y), ← Real.mul_rpow hU.le (hg x y)]
  exact ⟨Real.rpow_le_rpow hgl (h x y).1 hp, Real.rpow_le_rpow hfl (h x y).2 hp⟩

private lemma rpow_subadditive {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0 < p) (hp' : p ≤ 1) : (a+b)^p ≤ a^p+b^p := by
  by_cases h : a+b = 0
  · have ha' : a = 0 := by linarith
    have hb' : b = 0 := by linarith
    simp [ha', hb', Real.zero_rpow hp.ne']
  have hpos : 0 < a+b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h)
  have haux {x : ℝ} (hx : 0 ≤ x) (hxa : x ≤ a+b) : x/(a+b) ≤ (x/(a+b))^p := by
    by_cases hz : x = 0
    · simp [hz, Real.zero_rpow hp.ne']
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge
        (div_pos (lt_of_le_of_ne hx (Ne.symm hz)) hpos) ((div_le_one hpos).mpr hxa) hp'
  have hs := add_le_add (haux ha (by linarith)) (haux hb (by linarith))
  rw [← add_div, div_self h, Real.div_rpow ha hpos.le, Real.div_rpow hb hpos.le,
    ← add_div] at hs
  simpa using (le_div_iff₀ (Real.rpow_pos_of_pos hpos p)).mp hs

private noncomputable def snowflake {α : Type} [MetricSpace α] {p : ℝ}
    (hp : 0 < p) (hp' : p ≤ 1) : MetricSpace α where
  dist x y := dist x y ^ p
  dist_self x := by rw [dist_self, Real.zero_rpow hp.ne']
  dist_comm x y := by rw [dist_comm x y]
  dist_triangle x y z :=
    (Real.rpow_le_rpow dist_nonneg (dist_triangle x y z) hp.le).trans
      (rpow_subadditive dist_nonneg dist_nonneg hp hp')
  eq_of_dist_eq_zero {x y} h := by
    apply eq_of_dist_eq_zero
    by_contra hd
    exact (Real.rpow_pos_of_pos (lt_of_le_of_ne dist_nonneg (Ne.symm hd)) p).ne' h

private lemma line_no_superlinear {α : Type} [MetricSpace α] (f : ℝ → α) {C p : ℝ}
    (hC : 0 < C) (hp : 1 < p) (hneq : f 0 ≠ f 1)
    (h : ∀ u v : ℝ, dist (f u) (f v) ≤ C * |u-v| ^ p) : False := by
  let D := dist (f 0) (f 1)
  have hD : 0 < D := dist_pos.mpr hneq
  have hp' : 0 < p - 1 := sub_pos.mpr hp
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 ((C/D) ^ (1 / (p-1))))
  have hn' : (1 : ℝ) < n := (le_max_left _ _).trans_lt hn
  let N : ℝ := n
  have hN : 0 < N := zero_lt_one.trans hn'
  have hlarge : C/D < N ^ (p-1) := by
    have hlt := (le_max_right (1 : ℝ) ((C/D) ^ (1/(p-1)))).trans_lt hn
    have hh := Real.rpow_lt_rpow (by positivity : 0 ≤ (C/D) ^ (1/(p-1))) hlt hp'
    rw [← Real.rpow_mul (by positivity : 0 ≤ C/D),
      show 1/(p-1)*(p-1)=1 by field_simp, Real.rpow_one] at hh
    exact hh
  have hpartition (k : ℕ) :
      dist (f 0) (f ((k : ℝ)/N)) ≤ (k : ℝ) * (C * (1/N)^p) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hs := h ((k : ℝ)/N) (((k+1 : ℕ) : ℝ)/N)
      have hstep : |(k : ℝ)/N-(((k+1 : ℕ) : ℝ)/N)| = 1/N := by
        rw [← sub_div, Nat.cast_add, Nat.cast_one, show (k:ℝ)-(↑k+1) = -1 by ring,
          abs_div, abs_neg, abs_one, abs_of_pos hN]
      rw [hstep] at hs
      calc
        _ ≤ dist (f 0) (f ((k : ℝ)/N)) +
            dist (f ((k : ℝ)/N)) (f (((k+1 : ℕ) : ℝ)/N)) := dist_triangle _ _ _
        _ ≤ _ := by
          push_cast
          simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using add_le_add ih hs
  have hbound := hpartition n
  change dist (f 0) (f (N/N)) ≤ N * (C * (1/N)^p) at hbound
  rw [div_self hN.ne', Real.div_rpow zero_le_one hN.le, Real.one_rpow] at hbound
  change D ≤ N * (C * (1/N^p)) at hbound
  have hbound' : D * N ^ p ≤ N*C := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hN p)).mp
    simpa only [mul_one_div, mul_div_assoc] using hbound
  have hlt : N*C < D * N^p := by
    have h' : C < N ^ (p-1)*D := (div_lt_iff₀ hD).mp hlarge
    have hl := mul_lt_mul_of_pos_left h' hN
    rw [Real.rpow_sub hN p 1, Real.rpow_one] at hl
    have heq : N * (N^p / N * D) = D*N^p := by
      calc
        _ = (N/N)*(D*N^p) := by ring
        _ = _ := by rw [div_self hN.ne', one_mul]
    exact hl.trans_eq heq
  exact (not_lt_of_ge hbound') hlt

private lemma visual_iff_of_chart {α : Type} [MetricSpace α] (o : α)
    (K : Option α → Option α → ℝ) (hK : ∀ x y, 0 ≤ K x y)
    {q e : ℝ} (hq : 0 < q) (he : 0 < e)
    (hcomp : ComparableDistances (fun x y => K x y ^ q) (normalizedGauge o))
    (line : ℝ → α) (hline : ∀ u v, dist (line u) (line v) = |u-v|) :
    (∃ d : MetricSpace (Option α),
      ComparableDistances (@dist _ d.toDist) (fun x y => K x y ^ e)) ↔ e ≤ q := by
  let p := e / q
  have hp : 0 < p := div_pos he hq
  have hp_iff : p ≤ 1 ↔ e ≤ q := div_le_one hq
  have hpow : ComparableDistances (fun x y => K x y ^ e)
      (fun x y => normalizedGauge o x y ^ p) := by
    have h := comparable_rpow (normalized_nonneg o) hcomp hp.le
    convert h using 1
    funext x y
    rw [← Real.rpow_mul (hK x y), show q*p=e by dsimp [p]; field_simp [hq.ne']]
  constructor
  · rintro ⟨d, hd⟩
    by_contra! h
    have hp' : 1 < p := lt_of_not_ge (fun hp' => h.not_ge (hp_iff.mp hp'))
    have hupper := comparable_trans hd hpow
    obtain ⟨l, U, hl, hU, hbound⟩ := comparableDistances_iff.mp hupper
    letI : MetricSpace (Option α) := d
    let f : ℝ → Option α := fun t => some (line t)
    have hneq : f 0 ≠ f 1 := by
      intro hf
      have h' : line 0 = line 1 := Option.some.inj hf
      have := hline 0 1
      rw [← h', dist_self] at this
      norm_num at this
    exact line_no_superlinear f hU hp' hneq fun u v =>
      (hbound (f u) (f v)).2.trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (normalized_nonneg o _ _)
            ((normalized_le_dist o (line u) (line v)).trans_eq (hline u v)) hp.le) hU.le)
  · intro heq
    letI : MetricSpace (Option α) := sphericalMetric o
    have hs : ComparableDistances (sphericalDistance o) (normalizedGauge o) := by
      apply comparableDistances_iff.mpr
      refine ⟨1/2, 3, by norm_num, by norm_num, fun x y => ?_⟩
      exact ⟨by linarith [spherical_lower o x y], spherical_upper o x y⟩
    refine ⟨snowflake hp (hp_iff.mpr heq), ?_⟩
    change ComparableDistances (fun x y => sphericalDistance o x y ^ p) _
    exact comparable_trans (comparable_rpow (normalized_nonneg o) hs hp.le)
      (comparable_symm hpow)

end VisualThreshold

section Comparison

variable {α : Type} [MetricSpace α]

private noncomputable def weightedGauge (g : α → α → ℝ) (W : α → ℝ) :
    Option α → Option α → ℝ
  | some p, some q => g p q / (W p * W q)
  | some p, none | none, some p => 1 / W p
  | none, none => 0

private lemma weighted_comparison (o : α) (g : α → α → ℝ) (W : α → ℝ)
    {M : ℝ} (hM : 1 ≤ M)
    (hg : ∀ p q, dist p q ≤ g p q ∧ g p q ≤ M * dist p q)
    (hW : ∀ p, radius o p ≤ W p ∧ W p ≤ M * radius o p) :
    ComparableDistances (weightedGauge g W) (normalizedGauge o) := by
  have hM' : 0 < M := zero_lt_one.trans_le hM
  have hpos (p : α) : 0 < W p := (radius_pos o p).trans_le (hW p).1
  have hprod (p q : α) : 0 < W p * W q := mul_pos (hpos p) (hpos q)
  have hrprod (p q : α) : 0 < radius o p * radius o q := mul_pos (radius_pos o p) (radius_pos o q)
  have hinf (p : α) : (1/M^2)*(1/radius o p) ≤ 1/W p ∧
      1/W p ≤ M * (1/radius o p) := by
    constructor
    · rw [one_div_mul_one_div]
      apply one_div_le_one_div_of_le (hpos p)
      exact (hW p).2.trans (mul_le_mul_of_nonneg_right
        (by nlinarith [mul_le_mul_of_nonneg_left hM hM'.le]) (radius_pos _ _).le)
    · exact (one_div_le_one_div_of_le (radius_pos o p) (hW p).1).trans
        (le_mul_of_one_le_left (one_div_pos.mpr (radius_pos o p)).le hM)
  apply comparableDistances_iff.mpr
  refine ⟨1/M^2, M, by positivity, hM', ?_⟩
  rintro (_|p) (_|q)
  · simp [weightedGauge, normalizedGauge]
  · exact hinf q
  · exact hinf p
  · simp only [weightedGauge, normalizedGauge]
    have h₁ : radius o p * radius o q ≤ W p * W q :=
      mul_le_mul (hW p).1 (hW q).1 (radius_pos _ _).le (hpos _).le
    have h₂ : W p * W q ≤ M^2*(radius o p * radius o q) := by
      calc
        _ ≤ (M * radius o p) * (M * radius o q) :=
          mul_le_mul (hW p).2 (hW q).2 (hpos q).le (mul_pos hM' (radius_pos o p)).le
        _ = _ := by ring
    constructor
    · calc
        _ = dist p q / (M^2*(radius o p * radius o q)) := by ring
        _ ≤ dist p q / (W p * W q) :=
          div_le_div_of_nonneg_left dist_nonneg (hprod p q) h₂
        _ ≤ _ := div_le_div_of_nonneg_right (hg p q).1 (hprod p q).le
    · calc
        _ ≤ (M * dist p q) / (W p * W q) :=
          div_le_div_of_nonneg_right (hg p q).2 (hprod p q).le
        _ ≤ (M * dist p q) / (radius o p * radius o q) :=
          div_le_div_of_nonneg_left (mul_nonneg hM'.le dist_nonneg) (hrprod p q) h₁
        _ = _ := by ring

end Comparison

section Models

variable {ι κ : Type} [Fintype ι] [Fintype κ]

private lemma gauge_nonneg (T : ι → ι → E κ) (p q : Coordinates ι κ) :
    0 ≤ heisenbergGauge T p q :=
  (norm_nonneg _).trans (le_max_left _ _)

private lemma kernel_nonneg (T : ι → ι → E κ) (p q : Option (Coordinates ι κ)) :
    0 ≤ boundaryKernel T p q := by
  have h (z : Coordinates ι κ) : 0 ≤ 1 + heisenbergGauge T z 0 := by
    linarith [gauge_nonneg T z 0]
  rcases p with _ | p <;> rcases q with _ | q
  · exact le_rfl
  · exact one_div_nonneg.mpr (h q)
  · exact one_div_nonneg.mpr (h p)
  · exact div_nonneg (gauge_nonneg T p q) (mul_nonneg (h p) (h q))

private lemma horizontal_model (T : ι → ι → E κ) (i : ι) {e : ℝ} (he : 0 < e) :
    (∃ d : MetricSpace (Option (Coordinates ι κ)),
      ComparableDistances (@dist _ d.toDist) (fun x y => boundaryKernel T x y ^ e)) ↔ e ≤ 1 := by
  let d := chartMetric T
  have hkernel : boundaryKernel T =
      weightedGauge (heisenbergGauge T) (fun p => 1 + heisenbergGauge T p 0) := by
    funext p q
    cases p <;> cases q <;> rfl
  have hc : ComparableDistances (boundaryKernel T) (@normalizedGauge _ d 0) := by
    rw [hkernel]
    apply @weighted_comparison _ d 0 (heisenbergGauge T) (fun p => 1 + heisenbergGauge T p 0)
      (bracketBound T) (bracketBound_ge T) (chart_compare T)
    intro p
    obtain ⟨h₁, h₂⟩ := chart_compare T p 0
    have hM := bracketBound_ge T
    change (1+chartDistance T p 0 ≤ 1+heisenbergGauge T p 0) ∧
      1+heisenbergGauge T p 0 ≤ bracketBound T * (1+chartDistance T p 0)
    constructor
    · linarith
    · linarith [show bracketBound T * (1+chartDistance T p 0) =
        bracketBound T + bracketBound T * chartDistance T p 0 by ring]
  letI : Nonempty ι := ⟨i⟩
  let x : E ι := fun _ => 1
  have hx : ‖x‖ = 1 := by simp [x]
  let line : ℝ → Coordinates ι κ := fun t => (t • x, 0)
  have hline (u v : ℝ) : @dist _ d.toDist (line u) (line v) = |u-v| := by
    change chartDistance T (line u) (line v) = _
    simp only [chartDistance, centralDifference, line, sub_self, bracket_line, norm_zero,
      zero_div, Real.sqrt_zero]
    rw [max_eq_left (norm_nonneg _), ← sub_smul, norm_smul, hx, mul_one,
      Real.norm_eq_abs, abs_sub_comm]
  apply @visual_iff_of_chart _ d 0 (boundaryKernel T) (kernel_nonneg T) 1 e zero_lt_one he _ line hline
  simpa only [Real.rpow_one] using hc

private noncomputable def centralMetric [IsEmpty ι] : MetricSpace (Coordinates ι κ) where
  dist p q := dist p.2 q.2
  dist_self p := dist_self p.2
  dist_comm p q := dist_comm p.2 q.2
  dist_triangle p q r := dist_triangle p.2 q.2 r.2
  eq_of_dist_eq_zero {p q} h := Prod.ext (Subsingleton.elim _ _) (eq_of_dist_eq_zero h)

private lemma central_model [IsEmpty ι] (T : ι → ι → E κ) (j : κ) {e : ℝ} (he : 0 < e) :
    (∃ d : MetricSpace (Option (Coordinates ι κ)),
      ComparableDistances (@dist _ d.toDist) (fun x y => boundaryKernel T x y ^ e)) ↔ e ≤ 2 := by
  let d : MetricSpace (Coordinates ι κ) := centralMetric
  have hg (p q : Coordinates ι κ) :
      heisenbergGauge T p q ^ (2 : ℕ) = @dist _ d.toDist p q := by
    have hp : p.1 = 0 := Subsingleton.elim _ _
    have hq : q.1 = 0 := Subsingleton.elim _ _
    change _ = dist p.2 q.2
    rw [dist_comm p.2 q.2, dist_eq_norm]
    simp only [heisenbergGauge, centralDifference, hp, hq, bracket_self, sub_zero, norm_zero]
    rw [max_eq_right (Real.sqrt_nonneg _), Real.sq_sqrt (norm_nonneg _)]
  let W : Coordinates ι κ → ℝ := fun p => (1+heisenbergGauge T p 0)^2
  have hW (p : Coordinates ι κ) : @radius _ d 0 p ≤ W p ∧ W p ≤ 2 * @radius _ d 0 p := by
    have h := hg p 0
    have hnon := gauge_nonneg T p 0
    change 1 + @dist _ d.toDist p 0 ≤ (1+heisenbergGauge T p 0)^2 ∧
      (1+heisenbergGauge T p 0)^2 ≤ 2*(1+ @dist _ d.toDist p 0)
    exact ⟨by nlinarith, by nlinarith [sq_nonneg (heisenbergGauge T p 0-1)]⟩
  have hc := @weighted_comparison _ d 0 (@dist _ d.toDist) W 2 (by norm_num)
    (fun p q => ⟨le_rfl, le_mul_of_one_le_left (@dist_nonneg _ d.toPseudoMetricSpace p q)
      (by norm_num)⟩) hW
  have heq (p q : Option (Coordinates ι κ)) :
      boundaryKernel T p q ^ (2 : ℝ) = weightedGauge (@dist _ d.toDist) W p q := by
    rw [Real.rpow_two]
    cases p <;> cases q <;>
      simp [boundaryKernel, weightedGauge, W, div_pow, mul_pow, hg]
  letI : Nonempty κ := ⟨j⟩
  let z : E κ := fun _ => 1
  have hz : ‖z‖ = 1 := by simp [z]
  let line : ℝ → Coordinates ι κ := fun t => (0, t • z)
  have hline (u v : ℝ) : @dist _ d.toDist (line u) (line v) = |u-v| := by
    change dist (u • z) (v • z) = _
    rw [dist_eq_norm, ← sub_smul, norm_smul, hz, mul_one, Real.norm_eq_abs]
  exact @visual_iff_of_chart _ d 0 (boundaryKernel T) (kernel_nonneg T) 2 e two_pos he
    (by simpa only [heq] using hc) line hline

end Models

end OMA.S_mo_249231

theorem OMA.solution : type_of% @OMA.S_mo_249231.main := by
  intro s a ha
  have hs : 0 < s.center := Nat.succ_pos (2 * s.centralPairs)
  constructor
  · intro A base hA hbase
    have hd : radialDegree (s.copies * (s.center + 1)) s.centralPairs s.centralPairs =
        s.copies * (s.center + 1) + 2 * s.center := by
      unfold radialDegree Space.center
      omega
    rw [← hd]
    exact growth_iff ha hA hbase
  · intro ε hε
    have he : 0 < ε/a := div_pos hε ha
    by_cases h : s.copies = 0
    · letI : IsEmpty (HorizontalIndex s) :=
        ⟨fun i => (Nat.not_lt_zero i.1.val) (h ▸ i.1.isLt)⟩
      let j : CenterIndex s := ⟨0, hs⟩
      rw [if_pos h]
      exact (central_model (tensor s) j he).trans (div_le_iff₀ ha)
    · have hn : 0 < s.copies := Nat.pos_of_ne_zero h
      let i : HorizontalIndex s := (⟨0, hn⟩, ⟨0, Nat.zero_lt_succ _⟩)
      rw [if_neg h]
      exact (horizontal_model (tensor s) i he).trans (by simp [div_le_iff₀ ha])

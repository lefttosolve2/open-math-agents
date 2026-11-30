import OMAStatements.S_mo_318829

namespace SkellamMoment

open OMA.S_mo_318829 MeasureTheory ProbabilityTheory
open scoped NNReal

lemma mass_nonneg (μ : ℝ≥0) (n : ℕ) : 0 ≤ poissonMass μ n := measureReal_nonneg

lemma summable_mass (μ : ℝ≥0) : Summable (poissonMass μ) := by
  have heq : poissonMass μ = fun n => Real.exp (-μ) * (μ : ℝ) ^ n / n.factorial :=
    funext (poissonMeasure_real_singleton μ)
  rw [heq]
  exact (hasSum_one_poissonMeasure μ).summable

lemma mass_succ (μ : ℝ≥0) (n : ℕ) :
    ((n : ℝ) + 1) * poissonMass μ (n + 1) = μ * poissonMass μ n := by
  simp only [poissonMass, poissonMeasure_real_singleton, pow_succ, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

lemma summable_weighted_mass (μ : ℝ≥0) :
    Summable (fun y : ℕ => (y : ℝ) * poissonMass μ y) := by
  apply (summable_nat_add_iff 1).mp
  simpa only [Nat.cast_add, Nat.cast_one, mass_succ] using
    (summable_mass μ).mul_left (μ : ℝ)

lemma summable_diag {f g : ℕ → ℝ} (hf : Summable f) (hg : Summable g)
    (hf₀ : 0 ≤ f) (hg₀ : 0 ≤ g) :
    (∀ k : ℕ, Summable fun y : ℕ => f (y + k) * g y) ∧
      Summable fun k : ℕ => ∑' y : ℕ, f (y + k) * g y := by
  let reindex : ℕ × ℕ → ℕ × ℕ := fun (k, y) => (y + k, y)
  have hinj : Function.Injective reindex := by
    intro ⟨k, y⟩ ⟨k', y'⟩ h
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp h
    dsimp [reindex] at h₁ h₂
    exact Prod.ext (by omega) h₂
  exact (summable_prod_of_nonneg (f := fun p : ℕ × ℕ => f (p.2 + p.1) * g p.2)
      (fun p => mul_nonneg (hf₀ _) (hg₀ _))).mp
    ((hf.mul_of_nonneg hg hf₀ hg₀).comp_injective hinj)

lemma skellam_summable (a b : ℝ≥0) : Summable (skellamMass a b) :=
  (summable_diag (summable_mass a) (summable_mass b) (mass_nonneg a) (mass_nonneg b)).2

lemma recurrence (a b : ℝ≥0) (k : ℕ) :
    ((k : ℝ) + 1) * skellamMass a b (k + 1) =
      a * skellamMass a b k - b * skellamMass a b (k + 2) := by
  have ha : Summable (fun y : ℕ => (a : ℝ) * (poissonMass a (y + k) * poissonMass b y)) :=
    ((summable_diag (summable_mass a) (summable_mass b) (mass_nonneg a) (mass_nonneg b)).1
      k).mul_left _
  have hb : Summable (fun y : ℕ =>
      poissonMass a (y + (k + 1)) * ((y : ℝ) * poissonMass b y)) :=
    (summable_diag (summable_mass a) (summable_weighted_mass b) (mass_nonneg a)
      (fun y => mul_nonneg (Nat.cast_nonneg _) (mass_nonneg b _))).1 _
  have hterm (y : ℕ) :
      ((k : ℝ) + 1) * (poissonMass a (y + (k + 1)) * poissonMass b y) =
        (a : ℝ) * (poissonMass a (y + k) * poissonMass b y) -
          poissonMass a (y + (k + 1)) * ((y : ℝ) * poissonMass b y) := by
    have h := congrArg (· * poissonMass b y) (mass_succ a (y + k))
    push_cast at h
    rw [Nat.add_assoc] at h
    linear_combination h
  have hbshift :
      (∑' y : ℕ, poissonMass a (y + (k + 1)) * ((y : ℝ) * poissonMass b y)) =
        (b : ℝ) * skellamMass a b (k + 2) := by
    rw [hb.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.cast_add, Nat.cast_one, mass_succ]
    unfold skellamMass
    rw [← tsum_mul_left]
    refine tsum_congr fun y => ?_
    rw [show y + 1 + (k + 1) = y + (k + 2) by omega]
    ring
  unfold skellamMass at *
  rw [← tsum_mul_left]
  simp_rw [hterm]
  rw [ha.tsum_sub hb, tsum_mul_left, hbshift]

lemma first_moment (a b : ℝ≥0) :
    (∑' k : ℕ, (k : ℝ) * skellamMass a b k) =
      ((a : ℝ) - b) * nonnegativeMass a b + b * (skellamMass a b 0 + skellamMass a b 1) := by
  let p := skellamMass a b
  have hp : Summable p := skellam_summable a b
  have hp₁ : Summable (fun n : ℕ => p (n + 1)) := (summable_nat_add_iff 1).mpr hp
  have hp₂ : Summable (fun n : ℕ => p (n + 2)) := (summable_nat_add_iff 2).mpr hp
  have hm : Summable (fun k : ℕ => (k : ℝ) * p k) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [Nat.cast_add, Nat.cast_one, show ∀ k : ℕ,
      ((k : ℝ) + 1) * p (k + 1) = (a : ℝ) * p k - (b : ℝ) * p (k + 2) from
        recurrence a b] using (hp.mul_left (a : ℝ)).sub (hp₂.mul_left (b : ℝ))
  have ht : (∑' k : ℕ, p k) = p 0 + p 1 + ∑' k : ℕ, p (k + 2) := by
    calc
      (∑' k : ℕ, p k) = p 0 + ∑' k : ℕ, p (k + 1) := hp.tsum_eq_zero_add
      _ = p 0 + (p 1 + ∑' k : ℕ, p (k + 2)) := by rw [hp₁.tsum_eq_zero_add]
      _ = _ := (add_assoc _ _ _).symm
  change (∑' k : ℕ, (k : ℝ) * p k) =
    ((a : ℝ) - b) * (∑' k : ℕ, p k) + b * (p 0 + p 1)
  calc
    (∑' k : ℕ, (k : ℝ) * p k) =
        (∑' k : ℕ, ((k : ℝ) + 1) * p (k + 1)) := by
      simpa only [Nat.cast_zero, Nat.cast_add, Nat.cast_one, zero_mul, zero_add]
        using hm.tsum_eq_zero_add
    _ = (a : ℝ) * (∑' k : ℕ, p k) - b * (∑' k : ℕ, p (k + 2)) := by
      have h : ∀ k : ℕ, ((k : ℝ) + 1) * p (k + 1) =
        (a : ℝ) * p k - b * p (k + 2) := recurrence a b
      simp_rw [h]
      rw [(hp.mul_left (a : ℝ)).tsum_sub (hp₂.mul_left (b : ℝ)), tsum_mul_left, tsum_mul_left]
    _ = _ := by rw [ht]; ring


lemma bessel_correction (a b : ℝ≥0) :
    let r := Real.sqrt ((a : ℝ) * b)
    (b : ℝ) * (skellamMass a b 0 + skellamMass a b 1) =
      Real.exp (-((a : ℝ) + b)) * ((b : ℝ) * besselI 0 (2 * r) + r * besselI 1 (2 * r)) := by
  dsimp only
  let r := Real.sqrt ((a : ℝ) * b)
  have hr : r ^ 2 = (a : ℝ) * b := Real.sq_sqrt (by positivity)
  have expand (y m : ℕ) :
      poissonMass a (y + m) * poissonMass b y =
        Real.exp (-((a : ℝ) + b)) *
          ((a : ℝ) ^ (y + m) * (b : ℝ) ^ y /
            ((y.factorial : ℝ) * ((y + m).factorial : ℝ))) := by
    simp only [poissonMass, poissonMeasure_real_singleton, neg_add_rev, Real.exp_add]
    ring
  have hz : 2 * r / 2 = r := by ring
  rw [mul_add, mul_add]
  congr 1
  · unfold skellamMass besselI
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun y => ?_
    change (b : ℝ) * (poissonMass a y * poissonMass b y) =
      Real.exp (-((a : ℝ) + b)) * ((b : ℝ) *
        ((2 * r / 2) ^ (2 * y) / ((y.factorial : ℝ) * (y.factorial : ℝ))))
    have heq := expand y 0
    simp only [Nat.add_zero] at heq
    rw [heq, hz, pow_mul, hr, mul_pow]
    ring
  · unfold skellamMass besselI
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun y => ?_
    change (b : ℝ) * (poissonMass a (y + 1) * poissonMass b y) =
      Real.exp (-((a : ℝ) + b)) * (r *
        ((2 * r / 2) ^ (2 * y + 1) / ((y.factorial : ℝ) * ((y + 1).factorial : ℝ))))
    rw [expand, hz, pow_add r, pow_mul, hr, mul_pow, pow_one, pow_succ (a : ℝ)]
    linear_combination -(Real.exp (-((a : ℝ) + b)) * (a : ℝ)^y * (b : ℝ)^y /
      ((y.factorial : ℝ) * ((y+1).factorial : ℝ))) * hr

end SkellamMoment

open SkellamMoment OMA.S_mo_318829

theorem OMA.solution : type_of% @OMA.S_mo_318829.main := by
  intro a b _ _
  rw [first_moment, bessel_correction]

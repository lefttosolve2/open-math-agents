import OMAStatements.S_mo_71471
import Mathlib

namespace OMA.P71471

open MeasureTheory Finset OMA.S_mo_71471

noncomputable def MS (b a : ℝ) (n k m : ℕ) : ℝ :=
  ∑ p ∈ piAntidiag (univ : Finset (Fin n)) k,
    ∑ q ∈ piAntidiag (univ : Finset (Fin n)) m,
      (Nat.multinomial univ p : ℝ) * (Nat.multinomial univ q : ℝ) * ∏ i, moment b a (2 * p i + q i)

lemma integ_cont {n : ℕ} (b a : ℝ) (f : (Fin n → ℝ) → ℝ) (hf : Continuous f) :
    Integrable f (Measure.pi fun _ : Fin n => volume.restrict (Set.Ioc b a)) := by
  rw [← Measure.restrict_pi_pi]
  exact (hf.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set
    (Set.pi_mono fun _ _ => Set.Ioc_subset_Icc_self)

lemma integ_pow (b a : ℝ) (j : ℕ) :
    Integrable (fun x : ℝ => x ^ j) (volume.restrict (Set.Ioc b a)) :=
  ((continuous_pow j).continuousOn.integrableOn_Icc (a := b) (b := a)).mono_set
    Set.Ioc_subset_Icc_self

lemma int_pow (b a : ℝ) (h : b ≤ a) (j : ℕ) :
    ∫ x, x ^ j ∂(volume.restrict (Set.Ioc b a)) = moment b a j := by
  rw [← intervalIntegral.integral_of_le h, integral_pow]
  simp [moment]

lemma moment_neg (b a : ℝ) (j : ℕ) : moment b a j = -moment a b j := by
  unfold moment; ring

lemma multi (b a : ℝ) (h : b ≤ a) (n k m : ℕ) : boxMoment b a n k m = MS b a n k m := by
  unfold boxMoment MS
  have e : ∀ x : Fin n → ℝ, (∑ i, x i ^ 2) ^ k * (∑ i, x i) ^ m =
      ∑ p ∈ piAntidiag (univ : Finset (Fin n)) k, ∑ q ∈ piAntidiag (univ : Finset (Fin n)) m,
        (Nat.multinomial univ p : ℝ) * (Nat.multinomial univ q : ℝ) *
          ∏ i, x i ^ (2 * p i + q i) := by
    intro x
    rw [sum_pow_eq_sum_piAntidiag, sum_pow_eq_sum_piAntidiag, sum_mul_sum]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    rw [show ∏ i, x i ^ (2 * p i + q i) = (∏ i, (x i ^ 2) ^ p i) * ∏ i, x i ^ q i by
      rw [← prod_mul_distrib]; exact prod_congr rfl fun i _ => by ring]
    ring
  simp_rw [e]
  have hc : ∀ (p q : Fin n → ℕ), Continuous fun x : Fin n → ℝ =>
      (Nat.multinomial univ p : ℝ) * (Nat.multinomial univ q : ℝ) * ∏ i, x i ^ (2 * p i + q i) := by
    intro p q; fun_prop
  rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _
    (fun q _ => integ_cont b a _ (hc p q)))]
  refine sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ (fun q _ => integ_cont b a _ (hc p q))]
  refine sum_congr rfl fun q _ => ?_
  rw [integral_const_mul]
  have := integral_fintype_prod_eq_prod (fun i (x : ℝ) => x ^ (2 * p i + q i))
    (μ := fun _ : Fin n => volume.restrict (Set.Ioc b a))
  beta_reduce at this
  rw [this]
  congr 1
  exact prod_congr rfl fun i _ => int_pow b a h _

lemma step (b a : ℝ) (h : b ≤ a) (n k m : ℕ) :
    boxMoment b a (n + 1) k m =
      ∑ p ∈ range (k + 1), ∑ q ∈ range (m + 1),
        (k.choose p : ℝ) * (m.choose q : ℝ) * moment b a (2 * p + q) *
          boxMoment b a n (k - p) (m - q) := by
  unfold boxMoment
  have mp := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) => volume.restrict (Set.Ioc b a)) 0).symm
  rw [← mp.integral_comp']
  have e : ∀ y : ℝ × (Fin n → ℝ),
      (∑ i, ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm y i) ^ 2) ^ k *
        (∑ i, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm y i) ^ m =
      ∑ p ∈ range (k + 1), ∑ q ∈ range (m + 1),
        ((k.choose p : ℝ) * (m.choose q : ℝ)) *
          (y.1 ^ (2 * p + q) * ((∑ i, y.2 i ^ 2) ^ (k - p) * (∑ i, y.2 i) ^ (m - q))) := by
    intro y
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply, Fin.sum_univ_succ,
      Fin.insertNth_zero', Fin.cons_zero, Fin.cons_succ]
    rw [add_pow, add_pow, sum_mul_sum]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    ring
  simp_rw [e]
  have hi : ∀ p q : ℕ, Integrable (fun y : ℝ × (Fin n → ℝ) =>
      ((k.choose p : ℝ) * (m.choose q : ℝ)) *
        (y.1 ^ (2 * p + q) * ((∑ i, y.2 i ^ 2) ^ (k - p) * (∑ i, y.2 i) ^ (m - q))))
      ((volume.restrict (Set.Ioc b a)).prod
        (Measure.pi fun _ : Fin n => volume.restrict (Set.Ioc b a))) := by
    intro p q
    refine Integrable.const_mul ?_ _
    exact Integrable.mul_prod (integ_pow b a _)
      (integ_cont b a (fun x : Fin n → ℝ => (∑ i, x i ^ 2) ^ (k - p) * (∑ i, x i) ^ (m - q))
        (by fun_prop))
  rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _ (fun q _ => hi p q))]
  refine sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ (fun q _ => hi p q)]
  refine sum_congr rfl fun q _ => ?_
  have hp := integral_prod_mul (μ := volume.restrict (Set.Ioc b a))
    (ν := Measure.pi fun _ : Fin n => volume.restrict (Set.Ioc b a))
    (fun x : ℝ => x ^ (2 * p + q))
    (fun x : Fin n → ℝ => (∑ i, x i ^ 2) ^ (k - p) * (∑ i, x i) ^ (m - q))
  beta_reduce at hp
  rw [integral_const_mul, hp, int_pow b a h]
  ring

lemma table_eq (b a : ℝ) (h : b ≤ a) (n : ℕ) :
    ∀ k m, boxMoment b a n k m = boxTable b a n k m := by
  induction n with
  | zero =>
    intro k m
    unfold boxMoment
    rw [Measure.pi_of_empty (x := Fin.elim0), integral_dirac]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, boxTable]
    rcases Nat.eq_zero_or_pos k with hk | hk <;> rcases Nat.eq_zero_or_pos m with hm | hm
    · simp [hk, hm]
    · simp [hk, hm.ne', zero_pow hm.ne']
    · simp [hk.ne', zero_pow hk.ne']
    · simp [hk.ne', zero_pow hk.ne']
  | succ n ih =>
    intro k m
    rw [step b a h, boxTable]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    rw [ih]

lemma table_sign (b a : ℝ) (n : ℕ) :
    ∀ k m, boxTable b a n k m = (-1) ^ n * boxTable a b n k m := by
  induction n with
  | zero => intro k m; simp [boxTable]
  | succ n ih =>
    intro k m
    simp only [boxTable]
    rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun q _ => ?_
    rw [ih, moment_neg b a]
    ring

lemma MS_sign (b a : ℝ) (n k m : ℕ) : MS b a n k m = (-1) ^ n * MS a b n k m := by
  unfold MS
  rw [mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun q _ => ?_
  have : ∏ i, moment b a (2 * p i + q i) = (-1) ^ n * ∏ i, moment a b (2 * p i + q i) := by
    rw [show (-1 : ℝ) ^ n = ∏ _i : Fin n, (-1 : ℝ) by simp, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by rw [moment_neg]; ring
  rw [this]; ring

end OMA.P71471

open OMA.P71471 OMA.S_mo_71471 in
theorem OMA.solution : type_of% @OMA.S_mo_71471.main := by
  intro b a n k m
  unfold orientedBoxMoment
  split_ifs with h
  · exact ⟨table_eq b a h n k m, multi b a h n k m⟩
  · have h' : a ≤ b := le_of_lt (not_le.1 h)
    refine ⟨?_, ?_⟩
    · rw [table_eq a b h' n k m, table_sign b a n k m]
    · rw [multi a b h' n k m]
      exact (MS_sign b a n k m).symm

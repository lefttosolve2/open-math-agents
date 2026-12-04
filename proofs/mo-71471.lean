import OMAStatements.S_mo_71471

open MeasureTheory Finset

namespace OMA.P_mo_71471

open OMA.S_mo_71471

noncomputable def CF (b a : ℝ) (n k m : ℕ) : ℝ :=
  ∑ p ∈ piAntidiag (univ : Finset (Fin n)) k,
    ∑ q ∈ piAntidiag (univ : Finset (Fin n)) m,
      (Nat.multinomial univ p : ℝ) * (Nat.multinomial univ q : ℝ) *
        ∏ i, moment b a (2 * p i + q i)

lemma moment_swap (b a : ℝ) (j : ℕ) : moment b a j = -moment a b j := by
  unfold moment
  ring

lemma CF_swap (b a : ℝ) (n k m : ℕ) : CF b a n k m = (-1) ^ n * CF a b n k m := by
  unfold CF
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h : ∏ i, moment b a (2 * p i + q i) = (-1) ^ n * ∏ i, moment a b (2 * p i + q i) := by
    simp_rw [moment_swap b a]
    rw [Finset.prod_neg]
    simp
  rw [h]
  ring

lemma integrable_pow_restrict (b a : ℝ) (j : ℕ) :
    Integrable (fun x : ℝ => x ^ j) (volume.restrict (Set.Ioc b a)) :=
  ((continuous_pow j).intervalIntegrable b a).1

lemma integral_pow_restrict {b a : ℝ} (hba : b ≤ a) (j : ℕ) :
    ∫ x, x ^ j ∂(volume.restrict (Set.Ioc b a)) = moment b a j := by
  rw [← intervalIntegral.integral_of_le hba, integral_pow]
  unfold moment
  ring

lemma expand {n : ℕ} (k m : ℕ) (x : Fin n → ℝ) :
    (∑ i, x i ^ 2) ^ k * (∑ i, x i) ^ m =
      ∑ p ∈ piAntidiag (univ : Finset (Fin n)) k,
        ∑ q ∈ piAntidiag (univ : Finset (Fin n)) m,
          (Nat.multinomial univ p : ℝ) * (Nat.multinomial univ q : ℝ) *
            ∏ i, x i ^ (2 * p i + q i) := by
  rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  have h : ∏ i, x i ^ (2 * p i + q i) = (∏ i, (x i ^ 2) ^ p i) * ∏ i, x i ^ q i := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    ring
  rw [h]
  ring

lemma integrable_prod_pow {n : ℕ} (b a : ℝ) (e : Fin n → ℕ) :
    Integrable (fun x : Fin n → ℝ => ∏ i, x i ^ e i)
      (Measure.pi fun _ : Fin n => volume.restrict (Set.Ioc b a)) :=
  Integrable.fintype_prod (f := fun i (t : ℝ) => t ^ e i) fun i => integrable_pow_restrict b a (e i)

lemma integrable_poly {n : ℕ} (b a : ℝ) (k m : ℕ) :
    Integrable (fun x : Fin n → ℝ => (∑ i, x i ^ 2) ^ k * (∑ i, x i) ^ m)
      (Measure.pi fun _ : Fin n => volume.restrict (Set.Ioc b a)) := by
  simp_rw [expand k m]
  refine integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => ?_
  exact (integrable_prod_pow b a _).const_mul _

lemma boxMoment_eq_CF {b a : ℝ} (hba : b ≤ a) (n k m : ℕ) :
    boxMoment b a n k m = CF b a n k m := by
  unfold boxMoment CF
  simp_rw [expand k m]
  rw [integral_finsetSum _ fun p _ =>
    integrable_finsetSum _ fun q _ => (integrable_prod_pow b a _).const_mul _]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ fun q _ => (integrable_prod_pow b a _).const_mul _]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [integral_const_mul,
    integral_fintype_prod_eq_prod (f := fun i (t : ℝ) => t ^ (2 * p i + q i))]
  simp_rw [integral_pow_restrict hba]

lemma oriented_eq_CF (b a : ℝ) (n k m : ℕ) : orientedBoxMoment b a n k m = CF b a n k m := by
  unfold orientedBoxMoment
  split_ifs with h
  · exact boxMoment_eq_CF h n k m
  · rw [boxMoment_eq_CF (not_le.mp h).le n k m, CF_swap b a n k m]

lemma boxTable_swap (b a : ℝ) (n : ℕ) :
    ∀ k m, boxTable b a n k m = (-1) ^ n * boxTable a b n k m := by
  induction n with
  | zero => intro k m; simp [boxTable]
  | succ n ih =>
    intro k m
    simp only [boxTable]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [ih, moment_swap b a]
    ring

lemma boxMoment_zero (b a : ℝ) (k m : ℕ) :
    boxMoment b a 0 k m = if k = 0 ∧ m = 0 then 1 else 0 := by
  unfold boxMoment
  have h1 : (Measure.pi fun _ : Fin 0 => volume.restrict (Set.Ioc b a)).real Set.univ = 1 := by
    rw [measureReal_def, Measure.pi_univ]
    simp
  simp only [Finset.univ_eq_empty, Finset.sum_empty, integral_const, smul_eq_mul, h1, one_mul]
  by_cases hk : k = 0 <;> by_cases hm : m = 0 <;> simp [hk, hm]

lemma boxMoment_succ {b a : ℝ} (hba : b ≤ a) (n k m : ℕ) :
    boxMoment b a (n + 1) k m =
      ∑ p ∈ range (k + 1), ∑ q ∈ range (m + 1),
        (k.choose p : ℝ) * (m.choose q : ℝ) *
          moment b a (2 * p + q) * boxMoment b a n (k - p) (m - q) := by
  set μ : Measure ℝ := volume.restrict (Set.Ioc b a) with hμ
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0
  set G : ℝ × (Fin n → ℝ) → ℝ :=
    fun z => (z.1 ^ 2 + ∑ i, z.2 i ^ 2) ^ k * (z.1 + ∑ i, z.2 i) ^ m with hG
  have key : ∀ x : Fin (n + 1) → ℝ, (∑ i, x i ^ 2) ^ k * (∑ i, x i) ^ m =
      G (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 x) := by
    intro x
    simp [hG, MeasurableEquiv.piFinSuccAbove_apply, Fin.sum_univ_succ, Fin.tail]
  have hexp : ∀ z : ℝ × (Fin n → ℝ), G z = ∑ p ∈ range (k + 1), ∑ q ∈ range (m + 1),
      ((k.choose p : ℝ) * (m.choose q : ℝ)) *
        (z.1 ^ (2 * p + q) * ((∑ i, z.2 i ^ 2) ^ (k - p) * (∑ i, z.2 i) ^ (m - q))) := by
    intro z
    simp only [hG]
    rw [add_pow, add_pow, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  have hint : ∀ (j r s : ℕ), Integrable
      (fun z : ℝ × (Fin n → ℝ) => z.1 ^ j * ((∑ i, z.2 i ^ 2) ^ r * (∑ i, z.2 i) ^ s))
      (μ.prod (Measure.pi fun _ : Fin n => μ)) := fun j r s =>
    Integrable.mul_prod (integrable_pow_restrict b a j) (integrable_poly b a r s)
  unfold boxMoment
  simp_rw [key]
  rw [hmp.integral_comp' G]
  simp_rw [hexp]
  rw [integral_finsetSum _ fun p _ =>
    integrable_finsetSum _ fun q _ => (hint _ _ _).const_mul _]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ fun q _ => (hint _ _ _).const_mul _]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [integral_const_mul, integral_prod_mul (μ := μ) (ν := Measure.pi fun _ : Fin n => μ)
    (fun t : ℝ => t ^ (2 * p + q))
    (fun y : Fin n → ℝ => (∑ i, y i ^ 2) ^ (k - p) * (∑ i, y i) ^ (m - q)),
    hμ, integral_pow_restrict hba]
  ring

lemma boxTable_eq_boxMoment {b a : ℝ} (hba : b ≤ a) (n : ℕ) :
    ∀ k m, boxTable b a n k m = boxMoment b a n k m := by
  induction n with
  | zero => intro k m; rw [boxMoment_zero]; rfl
  | succ n ih =>
    intro k m
    rw [boxMoment_succ hba]
    simp only [boxTable, ih]

end OMA.P_mo_71471

open OMA.P_mo_71471 in
theorem OMA.solution : type_of% @OMA.S_mo_71471.main := by
  intro b a n k m
  refine ⟨?_, oriented_eq_CF b a n k m⟩
  rw [oriented_eq_CF]
  by_cases h : b ≤ a
  · rw [boxTable_eq_boxMoment h, boxMoment_eq_CF h]
  · have h' : a ≤ b := (not_le.mp h).le
    rw [boxTable_swap b a n k m, boxTable_eq_boxMoment h', boxMoment_eq_CF h', CF_swap b a n k m]

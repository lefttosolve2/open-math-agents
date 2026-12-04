import OMAStatements.S_mo_71471

open MeasureTheory Finset OMA.S_mo_71471

private lemma moment_eq_integral {b a : ℝ} (hba : b ≤ a) (j : ℕ) :
    (∫ x : ℝ in Set.Ioc b a, x ^ j) = moment b a j := by
  rw [← intervalIntegral.integral_of_le hba, integral_pow]
  rfl

private lemma moment_swap (b a : ℝ) (j : ℕ) :
    moment b a j = - moment a b j := by
  dsimp only [moment]
  ring

private lemma boxMoment_eq_multinomial (b a : ℝ) (hba : b ≤ a) (n k m : ℕ) :
    boxMoment b a n k m =
      ∑ p ∈ piAntidiag (univ : Finset (Fin n)) k,
        ∑ q ∈ piAntidiag (univ : Finset (Fin n)) m,
          (Nat.multinomial univ p : ℝ) * (Nat.multinomial univ q : ℝ) *
            ∏ i : Fin n, moment b a (2 * p i + q i) := by
  dsimp only [boxMoment]
  have hfn : (fun x : Fin n → ℝ => (∑ i : Fin n, x i ^ 2) ^ k * (∑ i : Fin n, x i) ^ m) =
      fun x : Fin n → ℝ =>
        ∑ p ∈ piAntidiag (univ : Finset (Fin n)) k,
          ∑ q ∈ piAntidiag (univ : Finset (Fin n)) m,
            ((Nat.multinomial univ p : ℝ) * (Nat.multinomial univ q : ℝ)) *
              ∏ i : Fin n, x i ^ (2 * p i + q i) := by
    funext x
    rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_pow_eq_sum_piAntidiag]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hprod :
        (∏ i : Fin n, (x i ^ 2) ^ p i) * (∏ i : Fin n, x i ^ q i) =
          ∏ i : Fin n, x i ^ (2 * p i + q i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_mul, ← pow_add]
    calc
      ((Nat.multinomial univ p : ℝ) * ∏ i : Fin n, (x i ^ 2) ^ p i) *
          ((Nat.multinomial univ q : ℝ) * ∏ i : Fin n, x i ^ q i)
          = ((Nat.multinomial univ p : ℝ) * (Nat.multinomial univ q : ℝ)) *
              ((∏ i : Fin n, (x i ^ 2) ^ p i) * (∏ i : Fin n, x i ^ q i)) := by ring
      _ = ((Nat.multinomial univ p : ℝ) * (Nat.multinomial univ q : ℝ)) *
              ∏ i : Fin n, x i ^ (2 * p i + q i) := by rw [hprod]
  rw [hfn]
  have hint_prod : ∀ d : Fin n → ℕ,
      Integrable (fun x : Fin n → ℝ => ∏ i : Fin n, x i ^ d i)
        (Measure.pi (fun _ : Fin n => volume.restrict (Set.Ioc b a))) := by
    intro d
    refine Integrable.fintype_prod fun i => ?_
    have hcont : Continuous (fun t : ℝ => t ^ d i) := continuous_pow (d i)
    exact hcont.integrableOn_Ioc
  have hint_term : ∀ p q : Fin n → ℕ,
      Integrable (fun x : Fin n → ℝ =>
        ((Nat.multinomial univ p : ℝ) * (Nat.multinomial univ q : ℝ)) *
          ∏ i : Fin n, x i ^ (2 * p i + q i))
        (Measure.pi (fun _ : Fin n => volume.restrict (Set.Ioc b a))) := fun p q =>
    (hint_prod (fun i => 2 * p i + q i)).const_mul _
  rw [integral_finset_sum _ fun p _ => integrable_finset_sum _ fun q _ => hint_term p q]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finset_sum _ fun q _ => hint_term p q]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [integral_const_mul]
  rw [show (∫ x : Fin n → ℝ, ∏ i : Fin n, x i ^ (2 * p i + q i)
      ∂Measure.pi (fun _ : Fin n => volume.restrict (Set.Ioc b a))) =
      ∏ i : Fin n, ∫ t : ℝ, t ^ (2 * p i + q i) ∂volume.restrict (Set.Ioc b a) from
    MeasureTheory.integral_fintype_prod_eq_prod (f := fun i (t : ℝ) => t ^ (2 * p i + q i))]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  exact moment_eq_integral hba (2 * p i + q i)

private lemma orientedBoxMoment_eq_multinomial (b a : ℝ) (n k m : ℕ) :
    orientedBoxMoment b a n k m =
      ∑ p ∈ piAntidiag (univ : Finset (Fin n)) k,
        ∑ q ∈ piAntidiag (univ : Finset (Fin n)) m,
          (Nat.multinomial univ p : ℝ) * (Nat.multinomial univ q : ℝ) *
            ∏ i : Fin n, moment b a (2 * p i + q i) := by
  dsimp only [orientedBoxMoment]
  split_ifs with hba
  · exact boxMoment_eq_multinomial b a hba n k m
  · have hab : a ≤ b := le_of_not_ge hba
    rw [boxMoment_eq_multinomial a b hab n k m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hprod :
        ∏ i : Fin n, moment b a (2 * p i + q i) =
          (-1 : ℝ) ^ n * ∏ i : Fin n, moment a b (2 * p i + q i) := by
      have h1 : ∏ i : Fin n, moment b a (2 * p i + q i) =
          ∏ i : Fin n, ((-1 : ℝ) * moment a b (2 * p i + q i)) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [moment_swap b a, neg_one_mul]
      rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod]
    ring

private lemma boxMoment_succ (b a : ℝ) (hba : b ≤ a) (n k m : ℕ) :
    boxMoment b a (n + 1) k m =
      ∑ p ∈ range (k + 1), ∑ q ∈ range (m + 1),
        (k.choose p : ℝ) * (m.choose q : ℝ) *
          moment b a (2 * p + q) * boxMoment b a n (k - p) (m - q) := by
  dsimp only [boxMoment]
  let μ : Measure ℝ := volume.restrict (Set.Ioc b a)
  haveI : SigmaFinite μ := inferInstance
  have hpi :=
    (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm.integral_comp'
      (g := fun x : Fin (n + 1) → ℝ => (∑ i, x i ^ 2) ^ k * (∑ i, x i) ^ m)
  rw [← hpi]
  have hfun :
      (fun p : ℝ × (Fin n → ℝ) =>
        (∑ i : Fin (n + 1), (Fin.cons p.1 p.2 i) ^ 2) ^ k *
          (∑ i : Fin (n + 1), Fin.cons p.1 p.2 i) ^ m) =
      fun z : ℝ × (Fin n → ℝ) =>
        ∑ p ∈ range (k + 1), ∑ q ∈ range (m + 1),
          ((k.choose p : ℝ) * (m.choose q : ℝ)) *
            (z.1 ^ (2 * p + q) * ((∑ i : Fin n, z.2 i ^ 2) ^ (k - p) * (∑ i : Fin n, z.2 i) ^ (m - q))) := by
    funext ⟨x0, y⟩
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [add_pow, add_pow]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← pow_mul]
    have hpow : x0 ^ (2 * p) * x0 ^ q = x0 ^ (2 * p + q) := (pow_add x0 (2 * p) q).symm
    calc
      (x0 ^ (2 * p) * (∑ i : Fin n, y i ^ 2) ^ (k - p) * (k.choose p : ℝ)) *
          (x0 ^ q * (∑ i : Fin n, y i) ^ (m - q) * (m.choose q : ℝ))
          = ((k.choose p : ℝ) * (m.choose q : ℝ)) *
              ((x0 ^ (2 * p) * x0 ^ q) *
                ((∑ i : Fin n, y i ^ 2) ^ (k - p) * (∑ i : Fin n, y i) ^ (m - q))) := by ring
      _ = ((k.choose p : ℝ) * (m.choose q : ℝ)) *
              (x0 ^ (2 * p + q) *
                ((∑ i : Fin n, y i ^ 2) ^ (k - p) * (∑ i : Fin n, y i) ^ (m - q))) := by rw [hpow]
  have hmeas_eq :
      (∫ z : ℝ × (Fin n → ℝ),
        (∑ i : Fin (n + 1), (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm z i ^ 2) ^ k *
          (∑ i : Fin (n + 1), (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm z i) ^ m
        ∂μ.prod (Measure.pi fun _ : Fin n => μ)) =
      ∫ z : ℝ × (Fin n → ℝ),
        (∑ i : Fin (n + 1), (Fin.cons z.1 z.2 i) ^ 2) ^ k *
          (∑ i : Fin (n + 1), Fin.cons z.1 z.2 i) ^ m
        ∂μ.prod (Measure.pi fun _ : Fin n => μ) := by
    congr 1
    funext z
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNth_zero]
  rw [hmeas_eq, hfun]
  have hint_x : ∀ j : ℕ, Integrable (fun t : ℝ => t ^ j) μ := fun j =>
    (continuous_pow j).integrableOn_Ioc
  have hint_y : ∀ a1 a2 : ℕ,
      Integrable (fun y : Fin n → ℝ => (∑ i : Fin n, y i ^ 2) ^ a1 * (∑ i : Fin n, y i) ^ a2)
        (Measure.pi fun _ : Fin n => μ) := by
    intro a1 a2
    have hfn_y : (fun y : Fin n → ℝ => (∑ i : Fin n, y i ^ 2) ^ a1 * (∑ i : Fin n, y i) ^ a2) =
        fun y : Fin n → ℝ =>
          ∑ p ∈ piAntidiag (univ : Finset (Fin n)) a1,
            ∑ q ∈ piAntidiag (univ : Finset (Fin n)) a2,
              ((Nat.multinomial univ p : ℝ) * (Nat.multinomial univ q : ℝ)) *
                ∏ i : Fin n, y i ^ (2 * p i + q i) := by
      funext y
      rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hprod :
          (∏ i : Fin n, (y i ^ 2) ^ p i) * (∏ i : Fin n, y i ^ q i) =
            ∏ i : Fin n, y i ^ (2 * p i + q i) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => by rw [← pow_mul, ← pow_add]
      calc
        ((Nat.multinomial univ p : ℝ) * ∏ i : Fin n, (y i ^ 2) ^ p i) *
            ((Nat.multinomial univ q : ℝ) * ∏ i : Fin n, y i ^ q i)
            = ((Nat.multinomial univ p : ℝ) * (Nat.multinomial univ q : ℝ)) *
                ((∏ i : Fin n, (y i ^ 2) ^ p i) * (∏ i : Fin n, y i ^ q i)) := by ring
        _ = ((Nat.multinomial univ p : ℝ) * (Nat.multinomial univ q : ℝ)) *
                ∏ i : Fin n, y i ^ (2 * p i + q i) := by rw [hprod]
    rw [hfn_y]
    refine integrable_finset_sum _ fun p _ => integrable_finset_sum _ fun q _ => ?_
    exact (Integrable.fintype_prod fun i => hint_x (2 * p i + q i)).const_mul _
  have hint_prod : ∀ p q : ℕ,
      Integrable (fun z : ℝ × (Fin n → ℝ) =>
        ((k.choose p : ℝ) * (m.choose q : ℝ)) *
          (z.1 ^ (2 * p + q) * ((∑ i : Fin n, z.2 i ^ 2) ^ (k - p) * (∑ i : Fin n, z.2 i) ^ (m - q))))
        (μ.prod (Measure.pi fun _ : Fin n => μ)) := fun p q =>
    ((hint_x (2 * p + q)).mul_prod (hint_y (k - p) (m - q))).const_mul _
  rw [integral_finset_sum _ fun p _ => integrable_finset_sum _ fun q _ => hint_prod p q]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finset_sum _ fun q _ => hint_prod p q]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [integral_const_mul]
  rw [show (∫ z : ℝ × (Fin n → ℝ),
      z.1 ^ (2 * p + q) * ((∑ i : Fin n, z.2 i ^ 2) ^ (k - p) * (∑ i : Fin n, z.2 i) ^ (m - q))
      ∂μ.prod (Measure.pi fun _ : Fin n => μ)) =
      (∫ t : ℝ, t ^ (2 * p + q) ∂μ) *
      (∫ y : Fin n → ℝ, (∑ i : Fin n, y i ^ 2) ^ (k - p) * (∑ i : Fin n, y i) ^ (m - q)
        ∂Measure.pi fun _ : Fin n => μ) from
    MeasureTheory.integral_prod_mul (f := fun t : ℝ => t ^ (2 * p + q))
      (g := fun y : Fin n → ℝ => (∑ i : Fin n, y i ^ 2) ^ (k - p) * (∑ i : Fin n, y i) ^ (m - q))]
  rw [moment_eq_integral hba (2 * p + q)]
  ring

private lemma orientedBoxMoment_eq_boxTable (b a : ℝ) :
    ∀ (n k m : ℕ), orientedBoxMoment b a n k m = boxTable b a n k m := by
  intro n
  induction n with
  | zero =>
    intro k m
    rw [orientedBoxMoment_eq_multinomial]
    dsimp only [boxTable]
    by_cases hk : k = 0 <;> by_cases hm : m = 0
    · subst hk; subst hm
      simp [piAntidiag_zero]
    · simp [hk, hm, piAntidiag_empty]
    · simp [hk, hm, piAntidiag_empty]
    · simp [hk, hm, piAntidiag_empty]
  | succ n ih =>
    intro k m
    dsimp only [boxTable]
    dsimp only [orientedBoxMoment]
    split_ifs with hba
    · rw [boxMoment_succ b a hba n k m]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      have hih := ih (k - p) (m - q)
      dsimp only [orientedBoxMoment] at hih
      rw [if_pos hba] at hih
      rw [hih]
    · have hab : a ≤ b := le_of_not_ge hba
      rw [boxMoment_succ a b hab n k m, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hih := ih (k - p) (m - q)
      dsimp only [orientedBoxMoment] at hih
      rw [if_neg hba] at hih
      rw [← hih, moment_swap b a, pow_succ]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_71471.main := by
  intro b a n k m
  exact ⟨orientedBoxMoment_eq_boxTable b a n k m, orientedBoxMoment_eq_multinomial b a n k m⟩

import OMAStatements.S_mo_365853
open Set MeasureTheory Filter
open scoped BigOperators Topology
open OMA.S_mo_365853

private theorem q0 {ι Z : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq Z]
    (rates : Rates Z) (encode : Z → ℝ) (x : ι → Z) (m : Mark ι Z) (i : ι) :
    encode (step rates x m i) = encode (x i) + increment rates encode x m i := by
  classical
  by_cases hm : accepts rates x m
  · by_cases hi : i = m.index
    · subst i
      simp [step, increment, hm]
    · simp [step, increment, hm, hi]
  · simp [step, increment, hm]

private theorem q1 {ι Z : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq Z]
    (rates : Rates Z) (encode : Z → ℝ) (x : ι → Z) (ms : List (Mark ι Z)) (i : ι) :
    encode (ms.foldl (step rates) x i) = encode (x i) + jumpSum rates encode i x ms := by
  induction ms generalizing x with
  | nil => simp [jumpSum]
  | cons m ms ih =>
    simp only [List.foldl_cons, jumpSum]
    rw [ih, q0 rates encode x m i, add_assoc]

private theorem q2 {ι Z : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq Z]
    (rates : Rates Z) (encode : Z → ℝ) (hEncode : Function.Injective encode)
    (x y : ι → Z) (ms : List (Mark ι Z)) :
    follows rates encode ms x y ↔ ms.foldl (step rates) x = y := by
  induction ms generalizing x with
  | nil => rfl
  | cons m ms ih =>
    simp only [follows, List.foldl_cons]
    constructor
    · rintro ⟨next, hn, hy⟩
      have hEq : next = step rates x m := by
        funext i
        exact hEncode ((hn i).trans (q0 rates encode x m i).symm)
      rw [← hEq]
      exact (ih next).mp hy
    · intro hy
      exact ⟨step rates x m, q0 rates encode x m, (ih _).mpr hy⟩

private theorem q3 {ι Z : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq Z]
    (rates : Rates Z) (x : ι → Z) (f : (ι → Z) → ℝ) (t M : ℝ) (i : ι) (j : Z)
    (hl : 0 ≤ rates t (x i) j (empirical x)) (hu : rates t (x i) j (empirical x) ≤ M) :
    (∫ u in Ico 0 M, (f (step rates x ⟨t, i, j, u⟩) - f x)) =
      rates t (x i) j (empirical x) * (f (Function.update x i j) - f x) := by
  classical
  by_cases hj : x i = j
  · subst j
    simp [step, accepts, Function.update_eq_self]
  · let heightBound := rates t (x i) j (empirical x)
    let value := f (Function.update x i j) - f x
    have integrand (u : ℝ) : f (step rates x ⟨t, i, j, u⟩) - f x =
        (Ico 0 heightBound).indicator (fun _ => value) u := by
      by_cases h : u ∈ Ico 0 heightBound
      · simp [step, accepts, hj, h, heightBound, value]
      · simp [step, accepts, hj, h, heightBound, value]
    simp_rw [integrand]
    rw [setIntegral_indicator measurableSet_Ico, inter_eq_right.mpr]
    · rw [setIntegral_const, Measure.real_def, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hl]
      rfl
    · exact Ico_subset_Ico_right hu

private theorem q4 (r a : ℝ) :
    HasSum (fun k : ℕ => Real.exp (-r) * (a ^ k / (k.factorial : ℝ)))
      (Real.exp (-r) * Real.exp a) := by
  simpa only [← Real.exp_eq_exp_ℝ] using
    (NormedSpace.expSeries_div_hasSum_exp a).mul_left (Real.exp (-r))

private theorem q5 (r : ℝ) : HasSum (poissonWeight r) 1 := by
  have h := q4 r r
  rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h

private theorem q6 (r : ℝ) :
    HasSum (fun k => (-1 : ℝ) ^ k * poissonWeight r k) (Real.exp (-2 * r)) := by
  have h := q4 r (-r)
  rw [← Real.exp_add, show -r + -r = -2 * r by ring] at h
  convert h using 1
  funext k
  rw [poissonWeight, ← neg_one_mul r, mul_pow]
  ring

private theorem q7 (r : ℝ) :
    evenPoissonMass r = (1 + Real.exp (-2 * r)) / 2 := by
  have h := ((q5 r).add (q6 r)).div_const 2
  unfold evenPoissonMass
  rw [← h.tsum_eq]
  apply tsum_congr
  intro k
  rw [neg_one_pow_eq_ite]
  split <;> ring

private theorem q8 (state fast : Bool) :
    empirical (exampleConfiguration state fast) (3 : Fin 4) = if fast then 1 else 0 := by
  cases state <;> cases fast <;> decide

private theorem q9 (t : ℝ) (i j : Fin 4) (h : Fin 4 → ℕ)
    (hij : i = 2 ∨ i = 3 ∨ j = 2 ∨ j = 3) : exampleRates t i j h = 0 := by
  rcases hij with hi | hi | hj | hj
  · subst i
    simp [exampleRates]
  · subst i
    simp [exampleRates]
  · subst j
    simp [exampleRates]
  · subst j
    simp [exampleRates]

private theorem qa (x : Bool → Fin 4) (m : Mark Bool (Fin 4)) (i : Bool) :
    step exampleRates x m i = 3 ↔ x i = 3 := by
  classical
  by_cases hm : accepts exampleRates x m
  · by_cases hi : i = m.index
    · subst i
      have hOld : x m.index ≠ 3 := by
        intro h
        have hr := q9 m.time (x m.index) m.target (empirical x)
          (Or.inr (Or.inl h))
        have hBounds := hm.2
        rw [hr] at hBounds
        exact (Set.Ico_eq_empty_of_le (le_refl (0 : ℝ)) ▸ hBounds).elim
      have hNew : m.target ≠ 3 := by
        intro h
        have hr := q9 m.time (x m.index) m.target (empirical x)
          (Or.inr (Or.inr (Or.inr h)))
        have hBounds := hm.2
        rw [hr] at hBounds
        exact (Set.Ico_eq_empty_of_le (le_refl (0 : ℝ)) ▸ hBounds).elim
      simp [step, hm, hOld, hNew]
    · simp [step, hm, hi]
  · simp [step, hm]

private theorem qb (x : Bool → Fin 4) (ms : List (Mark Bool (Fin 4))) :
    empirical (ms.foldl (step exampleRates) x) 3 = empirical x 3 := by
  induction ms generalizing x with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.foldl_cons, ih]
    unfold empirical
    congr 1
    ext i
    simp only [Finset.mem_filter, qa]

private theorem qc (t : ℝ) (state fast : Bool) :
    exampleRates t (exampleConfiguration state fast false)
      (exampleConfiguration (!state) fast false) (empirical (exampleConfiguration state fast)) =
      latentRate fast ∧
    (∀ j, exampleRates t (exampleConfiguration state fast true) j
      (empirical (exampleConfiguration state fast)) = 0) := by
  constructor
  · rw [exampleRates, q8]
    cases state <;> cases fast <;> simp [exampleConfiguration]
  · intro j
    cases fast <;> simp [exampleConfiguration, exampleRates]

private theorem qd : evenPoissonMass (latentRate false) = 3 / 4 := by
  rw [q7]
  simp only [latentRate, Bool.false_eq_true, if_false]
  rw [show (-2 : ℝ) * (Real.log 2 / 2) = -Real.log 2 by ring, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

private theorem qe : evenPoissonMass (latentRate true) = 2 / 3 := by
  rw [q7]
  simp only [latentRate, if_true]
  rw [show (-2 : ℝ) * (Real.log 3 / 2) = -Real.log 3 by ring, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

private theorem qf (middle : Bool) : 0 < twoStepMass middle := by
  cases middle <;>
    norm_num [twoStepMass, Fintype.sum_bool, transition, qd, qe]

private theorem qg :
    conditionalExit false = 499 / 1740 ∧ conditionalExit true = 91 / 300 ∧
    conditionalExit false ≠ conditionalExit true := by
  have h₀ : conditionalExit false = 499 / 1740 := by
    norm_num [conditionalExit, twoStepMass, threeStepMass, Fintype.sum_bool, transition,
      qd, qe]
  have h₁ : conditionalExit true = 91 / 300 := by
    norm_num [conditionalExit, twoStepMass, threeStepMass, Fintype.sum_bool, transition,
      qd, qe]
  refine ⟨h₀, h₁, ?_⟩
  rw [h₀, h₁]
  norm_num

private theorem qh :
    ¬ ∃ p : ℝ, ∀ middle : Bool, threeStepMass middle = twoStepMass middle * p := by
  rintro ⟨p, hp⟩
  apply qg.2.2
  have eqp (middle : Bool) : conditionalExit middle = p := by
    unfold conditionalExit
    rw [hp, mul_comm, mul_div_cancel_right₀ _ (ne_of_gt (qf middle))]
  exact (eqp false).trans (eqp true).symm

private theorem qi (δ : ℝ) (hδ : 0 < δ) (t : ℝ)
    (i j : Fin 4) (hij : i ≠ j) (h : Fin 4 → ℕ) : 0 < perturbedRates δ t i j h := by
  have base_nonneg : 0 ≤ exampleRates t i j h := by
    unfold exampleRates
    split
    · unfold latentRate
      apply div_nonneg _ (by norm_num)
      apply Real.log_nonneg
      split <;> norm_num
    · exact le_rfl
  simpa [perturbedRates, hij] using add_pos_of_nonneg_of_pos base_nonneg hδ

private theorem qj
    (two three : ℝ → Bool → ℝ)
    (htwo : ∀ b, ContinuousAt (fun ε => two ε b) 0)
    (hthree : ∀ b, ContinuousAt (fun ε => three ε b) 0)
    (htwo0 : two 0 = twoStepMass) (hthree0 : three 0 = threeStepMass) :
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ,
      (∀ b, 0 < two ε b) ∧ (¬ ∃ p : ℝ, ∀ b, three ε b = two ε b * p) := by
  let difference (ε : ℝ) := three ε false * two ε true - three ε true * two ε false
  have hdiff : ContinuousAt difference 0 :=
    ((hthree false).mul (htwo true)).sub ((hthree true).mul (htwo false))
  have hdiff0 : difference 0 ≠ 0 := by
    dsimp [difference]
    rw [htwo0, hthree0]
    norm_num [twoStepMass, threeStepMass, Fintype.sum_bool, transition,
      qd, qe]
  have h1 : ∀ᶠ ε in 𝓝 0, difference ε ≠ 0 := hdiff.eventually_ne hdiff0
  have h2 (b : Bool) : ∀ᶠ ε in 𝓝 0, 0 < two ε b :=
    (htwo b).tendsto.eventually (eventually_gt_nhds (htwo0 ▸ qf b))
  have hNear : ∀ᶠ ε in 𝓝 0, (∀ b, 0 < two ε b) ∧ difference ε ≠ 0 := by
    filter_upwards [h2 false, h2 true, h1] with ε hf ht hn
    refine ⟨?_, hn⟩
    intro b
    cases b <;> assumption
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hNear
  refine ⟨δ, hδ, ?_⟩
  intro ε hε
  have ⟨hpos, hne⟩ := hball (y := ε) (by simpa [Real.dist_eq, abs_of_pos hε.1] using hε.2)
  refine ⟨hpos, ?_⟩
  rintro ⟨p, hp⟩
  apply hne
  change three ε false * two ε true - three ε true * two ε false = 0
  rw [hp false, hp true]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_365853.main := by
  refine ⟨@q1, @q2, @q3, ?_, q7,
    qb, qc, qf,
    qg, qh, qi,
    qj⟩
  intro ι Z _ _ _ _ rates x f t M hl hu
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact q3 rates x f t M i j (hl i j) (hu i j)

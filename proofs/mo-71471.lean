import OMAStatements.S_mo_71471

namespace OMA.P_mo_71471

open OMA.S_mo_71471 MeasureTheory Finset

private lemma integral_Ioc_pow {b a : ℝ} (hba : b ≤ a) (j : ℕ) :
    ∫ t in Set.Ioc b a, t ^ j = moment b a j := by
  rw [← intervalIntegral.integral_of_le hba, integral_pow]
  rfl

private lemma boxMoment_eq_sum {b a : ℝ} (hba : b ≤ a) (n k m : ℕ) :
    boxMoment b a n k m =
      ∑ p ∈ piAntidiag (univ : Finset (Fin n)) k,
        ∑ q ∈ piAntidiag (univ : Finset (Fin n)) m,
          (Nat.multinomial univ p : ℝ) * (Nat.multinomial univ q : ℝ) *
            ∏ i, moment b a (2 * p i + q i) := by
  unfold boxMoment
  let μ : Fin n → Measure ℝ := fun _ => volume.restrict (Set.Ioc b a)
  have hfin : ∀ i, IsFiniteMeasure (μ i) := fun _ =>
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hexp : ∀ x : Fin n → ℝ,
      (∑ i, x i ^ 2) ^ k * (∑ i, x i) ^ m =
        ∑ p ∈ piAntidiag (univ : Finset (Fin n)) k,
          ∑ q ∈ piAntidiag (univ : Finset (Fin n)) m,
            ((Nat.multinomial univ p : ℝ) * (Nat.multinomial univ q : ℝ)) *
              ∏ i : Fin n, x i ^ (2 * p i + q i) := by
    intro x
    rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hprod : (∏ i : Fin n, (x i ^ 2) ^ p i) * (∏ i : Fin n, x i ^ q i) =
        ∏ i : Fin n, x i ^ (2 * p i + q i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_mul, ← pow_add]
    calc ((Nat.multinomial univ p : ℝ) * ∏ i, (x i ^ 2) ^ p i) *
          ((Nat.multinomial univ q : ℝ) * ∏ i, x i ^ q i)
        = ((Nat.multinomial univ p : ℝ) * (Nat.multinomial univ q : ℝ)) *
          ((∏ i, (x i ^ 2) ^ p i) * (∏ i, x i ^ q i)) := by ring
      _ = _ := by rw [hprod]
  simp_rw [hexp]
  have hint_mon : ∀ (e : Fin n → ℕ),
      Integrable (fun x : Fin n → ℝ => ∏ i : Fin n, x i ^ e i) (Measure.pi μ) := by
    intro e
    have hcont : Continuous (fun x : Fin n → ℝ => ∏ i : Fin n, x i ^ e i) :=
      continuous_finsetProd _ fun i _ => (continuous_apply i).pow (e i)
    obtain ⟨C, hC⟩ :=
      (isCompact_univ_pi fun _ : Fin n => isCompact_Icc (a := b) (b := a)).exists_bound_of_continuousOn
        hcont.continuousOn
    have hpi_fin : IsFiniteMeasure (Measure.pi μ) := inferInstance
    refine Integrable.of_bound hcont.aestronglyMeasurable C ?_
    have hnull_coord : ∀ i : Fin n, (Measure.pi μ) {x | x i ∉ Set.Ioc b a} = 0 := by
      intro i
      have hset : {x : Fin n → ℝ | x i ∉ Set.Ioc b a} =
          Set.pi Set.univ (Function.update (fun _ : Fin n => (Set.univ : Set ℝ)) i (Set.Ioc b a)ᶜ) := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
        constructor
        · intro hi j
          by_cases hj : j = i
          · subst hj; simpa using hi
          · simp [hj]
        · intro h
          simpa using h i
      rw [hset, Measure.pi_pi]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [μ, Measure.restrict_apply measurableSet_Ioc.compl]
    have hae : ∀ᵐ x ∂(Measure.pi μ), x ∈ Set.pi Set.univ (fun _ : Fin n => Set.Icc b a) := by
      have hall : ∀ᵐ x ∂(Measure.pi μ), ∀ i : Fin n, x i ∈ Set.Ioc b a := by
        rw [ae_all_iff]
        intro i
        rw [ae_iff]
        exact hnull_coord i
      filter_upwards [hall] with x hx i _
      exact Set.Ioc_subset_Icc_self (hx i)
    filter_upwards [hae] with x hx
    exact hC x hx
  rw [integral_finsetSum _ (fun p _ =>
    integrable_finsetSum _ (fun q _ => (hint_mon _).const_mul _))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ (fun q _ => (hint_mon _).const_mul _)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [integral_const_mul]
  congr 1
  rw [integral_fintype_prod_eq_prod (f := fun i (t : ℝ) => t ^ (2 * p i + q i))]
  refine Finset.prod_congr rfl fun i _ => integral_Ioc_pow hba _

private lemma orientedBoxMoment_eq_sum (b a : ℝ) (n k m : ℕ) :
    orientedBoxMoment b a n k m =
      ∑ p ∈ piAntidiag (univ : Finset (Fin n)) k,
        ∑ q ∈ piAntidiag (univ : Finset (Fin n)) m,
          (Nat.multinomial univ p : ℝ) * (Nat.multinomial univ q : ℝ) *
            ∏ i, moment b a (2 * p i + q i) := by
  unfold orientedBoxMoment
  split_ifs with hba
  · exact boxMoment_eq_sum hba n k m
  · have hab : a ≤ b := le_of_not_ge hba
    rw [boxMoment_eq_sum hab n k m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hmom : ∀ j, moment b a j = -moment a b j := fun j => by
      unfold moment; ring
    have hprod : ∏ i : Fin n, moment b a (2 * p i + q i) =
        (-1 : ℝ) ^ n * ∏ i : Fin n, moment a b (2 * p i + q i) := by
      calc ∏ i : Fin n, moment b a (2 * p i + q i)
          = ∏ i : Fin n, (-1 : ℝ) * moment a b (2 * p i + q i) :=
            Finset.prod_congr rfl fun i _ => by rw [hmom, neg_one_mul]
        _ = (-1 : ℝ) ^ n * ∏ i : Fin n, moment a b (2 * p i + q i) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod]
    ring

private lemma multinomial_cons {n : ℕ} (r : ℕ) (p' : Fin n → ℕ) :
    Nat.multinomial (univ : Finset (Fin (n + 1))) (Fin.cons r p') =
      (r + ∑ i : Fin n, p' i).choose r * Nat.multinomial (univ : Finset (Fin n)) p' := by
  have huniv : (univ : Finset (Fin (n + 1))) = insert 0 (univ.map (Fin.succEmb n)) := by
    ext i
    simp only [mem_univ, mem_insert, mem_map, Fin.succEmb, Function.Embedding.coeFn_mk, true_and,
      true_iff]
    cases i using Fin.cases with
    | zero => left; rfl
    | succ j => right; exact ⟨j, rfl⟩
  have hnotmem : (0 : Fin (n + 1)) ∉ univ.map (Fin.succEmb n) := by
    simp [Fin.succEmb, Fin.succ_ne_zero]
  rw [huniv, Nat.multinomial_insert hnotmem]
  have hsum : ∑ i ∈ univ.map (Fin.succEmb n), (Fin.cons r p' : Fin (n + 1) → ℕ) i =
      ∑ i : Fin n, p' i := by
    rw [Finset.sum_map]
    simp [Fin.succEmb]
  have hmult : Nat.multinomial (univ.map (Fin.succEmb n)) (Fin.cons r p' : Fin (n + 1) → ℕ) =
      Nat.multinomial (univ : Finset (Fin n)) p' := by
    unfold Nat.multinomial
    rw [Finset.sum_map, Finset.prod_map]
    simp [Fin.succEmb]
  rw [hsum, hmult]
  simp

private lemma sum_piAntidiag_succ {n k : ℕ} (F : (Fin (n + 1) → ℕ) → ℝ) :
    ∑ p ∈ piAntidiag (univ : Finset (Fin (n + 1))) k, F p =
      ∑ r ∈ range (k + 1), ∑ p' ∈ piAntidiag (univ : Finset (Fin n)) (k - r),
        F (Fin.cons r p') := by
  trans ∑ x ∈ (range (k + 1)).sigma (fun r => piAntidiag (univ : Finset (Fin n)) (k - r)),
      F (Fin.cons x.1 x.2)
  swap
  · exact Finset.sum_sigma _ _ _
  refine Finset.sum_bij (fun (p : Fin (n + 1) → ℕ) _ => ⟨p 0, p ∘ Fin.succ⟩) ?_ ?_ ?_ ?_
  · intro p hp
    rw [mem_piAntidiag] at hp
    rw [Finset.mem_sigma, mem_range, mem_piAntidiag]
    dsimp only
    have hsum : p 0 + ∑ i : Fin n, p i.succ = k := by
      simpa [Fin.sum_univ_succ] using hp.1
    refine ⟨by omega, ⟨?_, fun i _ => mem_univ i⟩⟩
    change ∑ i : Fin n, p i.succ = k - p 0
    omega
  · intro p₁ _ p₂ _ heq
    have h0 : p₁ 0 = p₂ 0 := congrArg Sigma.fst heq
    have h1 : p₁ ∘ Fin.succ = p₂ ∘ Fin.succ := by
      have := Sigma.mk.inj_iff.mp heq
      exact eq_of_heq this.2
    funext i
    cases i using Fin.cases with
    | zero => exact h0
    | succ j => exact congrFun h1 j
  · rintro ⟨r, p'⟩ h
    rw [Finset.mem_sigma, mem_range, mem_piAntidiag] at h
    dsimp only at h
    refine ⟨Fin.cons r p', ?_, ?_⟩
    · rw [mem_piAntidiag]
      refine ⟨?_, fun i _ => mem_univ i⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have h2 : ∑ x, p' x = k - r := h.2.1
      omega
    · ext
      · simp
      · simp [Function.comp_def]
  · intro p _
    congr 1
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl

private lemma sum_eq_boxTable (b a : ℝ) (n : ℕ) : ∀ k m : ℕ,
    (∑ p ∈ piAntidiag (univ : Finset (Fin n)) k,
      ∑ q ∈ piAntidiag (univ : Finset (Fin n)) m,
        (Nat.multinomial univ p : ℝ) * (Nat.multinomial univ q : ℝ) *
          ∏ i, moment b a (2 * p i + q i)) = boxTable b a n k m := by
  induction n with
  | zero =>
    intro k m
    have h0 : ∀ c : ℕ, piAntidiag (univ : Finset (Fin 0)) c =
        if c = 0 then {Fin.elim0} else ∅ := by
      intro c
      ext f
      simp only [mem_piAntidiag, univ_eq_empty, sum_empty]
      split_ifs with hc
      · subst hc
        simp only [true_and, mem_singleton]
        constructor
        · intro _; funext i; exact i.elim0
        · intro _ i _; exact i.elim0
      · simp [Ne.symm hc]
    rw [h0 k, h0 m, boxTable]
    by_cases hk : k = 0 <;> by_cases hm : m = 0 <;> simp [hk, hm]
  | succ n ih =>
    intro k m
    rw [sum_piAntidiag_succ, boxTable]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr_le : r ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hr)
    have hinner : ∀ p' ∈ piAntidiag (univ : Finset (Fin n)) (k - r),
        ∑ q ∈ piAntidiag (univ : Finset (Fin (n + 1))) m,
          (Nat.multinomial univ (Fin.cons r p' : Fin (n + 1) → ℕ) : ℝ) * (Nat.multinomial univ q : ℝ) *
            ∏ i, moment b a (2 * (Fin.cons r p' : Fin (n + 1) → ℕ) i + q i) =
        ∑ s ∈ range (m + 1),
          ∑ q' ∈ piAntidiag (univ : Finset (Fin n)) (m - s),
            ((k.choose r : ℝ) * (m.choose s : ℝ) * moment b a (2 * r + s)) *
              ((Nat.multinomial univ p' : ℝ) * (Nat.multinomial univ q' : ℝ) *
                ∏ i : Fin n, moment b a (2 * p' i + q' i)) := by
      intro p' hp'
      rw [sum_piAntidiag_succ]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs_le : s ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hs)
      refine Finset.sum_congr rfl fun q' hq' => ?_
      have hp'_sum : ∑ i : Fin n, p' i = k - r := (mem_piAntidiag.mp hp').1
      have hq'_sum : ∑ i : Fin n, q' i = m - s := (mem_piAntidiag.mp hq').1
      rw [multinomial_cons, multinomial_cons, hp'_sum, hq'_sum,
        Nat.add_sub_of_le hr_le, Nat.add_sub_of_le hs_le, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Nat.cast_mul]
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← ih (k - r) (m - s), Finset.mul_sum]
    refine Finset.sum_congr rfl fun p' _ => ?_
    rw [Finset.mul_sum]

theorem solution : ∀ (b a : ℝ) (n k m : ℕ),
    orientedBoxMoment b a n k m = boxTable b a n k m ∧
    orientedBoxMoment b a n k m =
      ∑ p ∈ piAntidiag (univ : Finset (Fin n)) k,
        ∑ q ∈ piAntidiag (univ : Finset (Fin n)) m,
          (Nat.multinomial univ p : ℝ) * (Nat.multinomial univ q : ℝ) *
            ∏ i, moment b a (2 * p i + q i) := by
  intro b a n k m
  have h := orientedBoxMoment_eq_sum b a n k m
  exact ⟨h.trans (sum_eq_boxTable b a n k m), h⟩

end OMA.P_mo_71471

theorem OMA.solution : type_of% @OMA.S_mo_71471.main := OMA.P_mo_71471.solution

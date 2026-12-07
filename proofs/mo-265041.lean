import OMAStatements.S_mo_265041

open MeasureTheory

namespace OMA.S_mo_265041_Proof

private lemma sum_delta (Q : ℕ → ℝ →₀ ℝ) (l : ℕ) (x : ℝ) :
    ∑ i ∈ Finset.range (l + 1), OMA.S_mo_265041.delta Q i x = Q l x := by
  induction l with
  | zero => simp [OMA.S_mo_265041.delta]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    simp [OMA.S_mo_265041.delta]

private lemma grid_one (Q : ℕ → ℝ →₀ ℝ) (l : ℕ) (x : ℝ) :
    OMA.S_mo_265041.grid Q 1 l (fun _ => x) = Q l x := by
  simp only [OMA.S_mo_265041.grid, mul_one]
  exact sum_delta Q l x

private lemma grid_const_lt (Q : ℕ → ℝ →₀ ℝ) {r : ℕ}
    (hzero : ∀ i, 1 ≤ i → i < r → ∀ x, OMA.S_mo_265041.delta Q i x = 0)
    (n : ℕ) : ∀ k < r, ∀ x : ℝ,
    OMA.S_mo_265041.grid Q n k (fun _ => x) = (Q 0 x) ^ n := by
  induction n with
  | zero =>
    intro k _ x
    simp [OMA.S_mo_265041.grid]
  | succ m ih =>
    intro k hk x
    simp only [OMA.S_mo_265041.grid]
    rw [Finset.sum_eq_single 0]
    · simp only [OMA.S_mo_265041.delta, Nat.sub_zero, ih k hk x, pow_succ']
    · intro i hi hi0
      have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
      have hir : i < r := lt_of_lt_of_le (Finset.mem_range.mp hi) hk
      rw [hzero i hi1 hir x, zero_mul]
    · intro h0
      exact (h0 (Finset.mem_range.mpr (Nat.succ_pos k))).elim

private lemma grid_const_eq (Q : ℕ → ℝ →₀ ℝ) {r : ℕ} (hr : 1 ≤ r)
    (hzero : ∀ i, 1 ≤ i → i < r → ∀ x, OMA.S_mo_265041.delta Q i x = 0)
    (n : ℕ) (x : ℝ) :
    OMA.S_mo_265041.grid Q (n + 1) r (fun _ => x) =
      (Q 0 x) ^ n * (Q 0 x + ((n + 1 : ℕ) : ℝ) * OMA.S_mo_265041.delta Q r x) := by
  induction n with
  | zero =>
    rw [grid_one]
    have hsum : Q r x = Q 0 x + OMA.S_mo_265041.delta Q r x := by
      rw [← sum_delta Q r x]
      rw [Finset.sum_range_succ]
      have hmid : ∑ i ∈ Finset.range r, OMA.S_mo_265041.delta Q i x = Q 0 x := by
        rw [Finset.sum_eq_single 0]
        · rfl
        · intro i hi hi0
          exact hzero i (Nat.pos_of_ne_zero hi0) (Finset.mem_range.mp hi) x
        · intro h0
          exact (h0 (Finset.mem_range.mpr hr)).elim
      rw [hmid]
    rw [hsum]
    ring
  | succ m ih =>
    change ∑ i ∈ Finset.range (r + 1), OMA.S_mo_265041.delta Q i x *
      OMA.S_mo_265041.grid Q (m + 1) (r - i) (fun _ => x) = _
    rw [Finset.sum_range_succ]
    have hfirst : ∑ i ∈ Finset.range r, OMA.S_mo_265041.delta Q i x *
        OMA.S_mo_265041.grid Q (m + 1) (r - i) (fun _ => x) =
        Q 0 x * OMA.S_mo_265041.grid Q (m + 1) r (fun _ => x) := by
      rw [Finset.sum_eq_single 0]
      · simp [OMA.S_mo_265041.delta]
      · intro i hi hi0
        rw [hzero i (Nat.pos_of_ne_zero hi0) (Finset.mem_range.mp hi) x, zero_mul]
      · intro h0
        exact (h0 (Finset.mem_range.mpr hr)).elim
    rw [hfirst, Nat.sub_self, grid_const_lt Q hzero (m + 1) 0 hr x, ih]
    push_cast
    ring

private lemma exists_ne_Q0 (μ : Measure ℝ) [IsProbabilityMeasure μ] (Q : ℕ → ℝ →₀ ℝ)
    (hfin : ∀ s : Finset ℝ, μ (↑s : Set ℝ) = 0)
    (hint : ∀ p : Polynomial ℝ, Integrable (fun x => p.eval x) μ)
    (hexact : ∀ d, ∃ i, OMA.S_mo_265041.Exact μ (Q i) d) :
    ∃ k : ℕ, Q k ≠ Q 0 := by
  let S : Finset ℝ := (Q 0).support
  let p : Polynomial ℝ := ∏ a ∈ S, (Polynomial.X - Polynomial.C a) ^ 2
  obtain ⟨k, hk⟩ := hexact p.natDegree
  refine ⟨k, fun hEq => ?_⟩
  have hQk_sum : (Q k).sum (fun x w => w * p.eval x) = ∫ x, p.eval x ∂μ := hk p le_rfl
  rw [hEq] at hQk_sum
  have hQ0_zero : (Q 0).sum (fun x w => w * p.eval x) = 0 := by
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hp0 : p.eval x = 0 := by
      simp only [p, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_eq_zero hx (by simp)
    rw [hp0, mul_zero]
  have hint_zero : ∫ x, p.eval x ∂μ = 0 := hQk_sum.symm.trans hQ0_zero
  have hp_nonneg : ∀ x : ℝ, 0 ≤ p.eval x := by
    intro x
    simp only [p, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_nonneg fun a _ => sq_nonneg _
  have hae : (fun x => p.eval x) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg hp_nonneg (hint p)).mp hint_zero
  have hpos : ∀ x : ℝ, x ∉ (↑S : Set ℝ) → 0 < p.eval x := by
    intro x hx
    simp only [p, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    refine Finset.prod_pos fun a ha => ?_
    have hne : x - a ≠ 0 := sub_ne_zero.mpr (fun hxa => hx (hxa ▸ ha))
    exact sq_pos_of_ne_zero hne
  have hsub : {x : ℝ | p.eval x ≠ 0}ᶜ ⊆ (↑S : Set ℝ) := by
    intro x hx
    by_contra hxS
    exact hx (ne_of_gt (hpos x hxS))
  have hzero_ae : μ {x : ℝ | p.eval x ≠ 0} = 0 := by
    have : {x : ℝ | p.eval x ≠ 0} = {x : ℝ | ¬ (p.eval x = 0)} := rfl
    rw [this]
    exact hae
  have hcompl_zero : μ {x : ℝ | p.eval x ≠ 0}ᶜ = 0 :=
    measure_mono_null hsub (hfin S)
  have huniv : μ Set.univ = 0 := by
    apply le_antisymm _ zero_le
    calc μ Set.univ = μ ({x : ℝ | p.eval x ≠ 0} ∪ {x : ℝ | p.eval x ≠ 0}ᶜ) := by
          rw [Set.union_compl_self]
      _ ≤ μ {x : ℝ | p.eval x ≠ 0} + μ {x : ℝ | p.eval x ≠ 0}ᶜ := measure_union_le _ _
      _ = 0 := by rw [hzero_ae, hcompl_zero, add_zero]
  have h1 : μ Set.univ = 1 := measure_univ
  rw [h1] at huniv
  exact one_ne_zero huniv

private theorem main_proof :
    ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (Q : ℕ → ℝ →₀ ℝ),
      (∀ s : Finset ℝ, μ (↑s : Set ℝ) = 0) →
      (∀ p : Polynomial ℝ, Integrable (fun x => p.eval x) μ) →
      (∀ i, OMA.S_mo_265041.Exact μ (Q i) 0) → (∀ d, ∃ i, OMA.S_mo_265041.Exact μ (Q i) d) →
      ∃ (n l : ℕ) (x : Fin n → ℝ), OMA.S_mo_265041.grid Q n l x < 0 := by
  intro μ _ Q hfin hint hex0 hexd
  by_cases hneg : ∃ l x, Q l x < 0
  · obtain ⟨l, x, hlx⟩ := hneg
    refine ⟨1, l, fun _ => x, ?_⟩
    rw [grid_one]
    exact hlx
  · push Not at hneg
    have hne : ∃ k : ℕ, Q k ≠ Q 0 := exists_ne_Q0 μ Q hfin hint hexd
    classical
    let r : ℕ := Nat.find hne
    have hr_ne : Q r ≠ Q 0 := Nat.find_spec hne
    have hr_min : ∀ i < r, Q i = Q 0 := fun i hi => by
      by_contra h
      exact Nat.find_min hne hi h
    have hr_pos : 1 ≤ r := by
      rcases Nat.eq_zero_or_pos r with hr0 | hrp
      · exact (hr_ne (hr0 ▸ rfl)).elim
      · exact hrp
    have hdelta_zero : ∀ i, 1 ≤ i → i < r → ∀ x, OMA.S_mo_265041.delta Q i x = 0 := by
      intro i hi1 hir x
      cases i with
      | zero => omega
      | succ j =>
        simp only [OMA.S_mo_265041.delta]
        rw [hr_min (j + 1) hir, hr_min j (by omega), sub_self]
    have hsum_eq : ∀ i, (Q i).sum (fun _ w => w) = 1 := by
      intro i
      have h1 := hex0 i 1 (by simp)
      simp only [Polynomial.eval_one, mul_one, integral_const, smul_eq_mul,
        Measure.real_def, measure_univ, ENNReal.toReal_one] at h1
      exact h1
    have hQr_lt : ∃ x₀ : ℝ, Q r x₀ < Q 0 x₀ := by
      by_contra hge
      push Not at hge
      let U : Finset ℝ := (Q 0).support ∪ (Q r).support
      have hU0 : (Q 0).sum (fun _ w => w) = ∑ x ∈ U, Q 0 x := by
        rw [Finsupp.sum]
        exact Finset.sum_subset Finset.subset_union_left fun x _ hx =>
          Finsupp.notMem_support_iff.mp hx
      have hUr : (Q r).sum (fun _ w => w) = ∑ x ∈ U, Q r x := by
        rw [Finsupp.sum]
        exact Finset.sum_subset Finset.subset_union_right fun x _ hx =>
          Finsupp.notMem_support_iff.mp hx
      have hdiff_sum : ∑ x ∈ U, (Q r x - Q 0 x) = 0 := by
        rw [Finset.sum_sub_distrib, ← hUr, ← hU0, hsum_eq r, hsum_eq 0, sub_self]
      have hdiff_zero : ∀ x ∈ U, Q r x - Q 0 x = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sub_nonneg.mpr (hge x))).mp hdiff_sum
      apply hr_ne
      ext x
      by_cases hxU : x ∈ U
      · linarith [hdiff_zero x hxU]
      · have hx0 : Q 0 x = 0 := Finsupp.notMem_support_iff.mp (fun h => hxU (Finset.mem_union_left _ h))
        have hxr : Q r x = 0 := Finsupp.notMem_support_iff.mp (fun h => hxU (Finset.mem_union_right _ h))
        rw [hx0, hxr]
    obtain ⟨x₀, hx₀⟩ := hQr_lt
    have ha_pos : 0 < Q 0 x₀ := lt_of_le_of_lt (hneg r x₀) hx₀
    have hdelta_r : OMA.S_mo_265041.delta Q r x₀ = Q r x₀ - Q 0 x₀ := by
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      rw [hj]
      simp only [OMA.S_mo_265041.delta]
      rw [hr_min j (by omega)]
    have hb_neg : OMA.S_mo_265041.delta Q r x₀ < 0 := by linarith
    let m : ℕ := Nat.ceil (Q 0 x₀ / (-OMA.S_mo_265041.delta Q r x₀))
    refine ⟨m + 1, r, fun _ => x₀, ?_⟩
    rw [grid_const_eq Q hr_pos hdelta_zero m x₀]
    have hpow_pos : 0 < (Q 0 x₀) ^ m := pow_pos ha_pos m
    have hlin_neg : Q 0 x₀ + ((m + 1 : ℕ) : ℝ) * OMA.S_mo_265041.delta Q r x₀ < 0 := by
      have hnb : 0 < -OMA.S_mo_265041.delta Q r x₀ := by linarith
      have hm_ge : Q 0 x₀ / (-OMA.S_mo_265041.delta Q r x₀) ≤ (m : ℝ) := Nat.le_ceil _
      have hm_mul : Q 0 x₀ ≤ (m : ℝ) * (-OMA.S_mo_265041.delta Q r x₀) :=
        (div_le_iff₀ hnb).mp hm_ge
      push_cast
      nlinarith
    exact mul_neg_of_pos_of_neg hpow_pos hlin_neg

end OMA.S_mo_265041_Proof

theorem OMA.solution : type_of% @OMA.S_mo_265041.main :=
  OMA.S_mo_265041_Proof.main_proof

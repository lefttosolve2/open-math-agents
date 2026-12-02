import OMAStatements.S_mo_415025

namespace OMA.S_mo_415025_proof

def coeffAAux : ℕ → (ℕ → ℤ)
  | 0 => fun _ => 1
  | m + 1 =>
    fun k =>
      if k ≤ m then coeffAAux m k
      else ∑ j ∈ Finset.range m, (Nat.choose m j : ℤ) * (-1 : ℤ) ^ (m - j) * coeffAAux m j

def coeffA (k : ℕ) : ℤ :=
  coeffAAux k k

lemma coeffAAux_eq_of_le {j m : ℕ} (h : j ≤ m) : coeffAAux m j = coeffA j := by
  induction m with
  | zero =>
    have hj : j = 0 := Nat.le_zero.mp h
    subst hj
    rfl
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · rfl
    · have hle : j ≤ m := Nat.le_of_lt_succ hlt
      dsimp only [coeffAAux]
      rw [if_pos hle]
      exact ih hle

lemma coeffA_zero : coeffA 0 = 1 :=
  rfl

lemma coeffA_succ (k : ℕ) :
    coeffA (k + 1) =
      ∑ j ∈ Finset.range k, (Nat.choose k j : ℤ) * (-1 : ℤ) ^ (k - j) * coeffA j := by
  change coeffAAux (k + 1) (k + 1) = _
  dsimp only [coeffAAux]
  rw [if_neg (Nat.not_le.mpr (Nat.lt_succ_self k))]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [coeffAAux_eq_of_le (Nat.le_of_lt (Finset.mem_range.mp hj))]

lemma coeffA_one : coeffA 1 = 0 := by
  rw [coeffA_succ 0]
  simp

def coeffBAux : ℕ → (ℕ → ℤ)
  | 0 => fun _ => 0
  | m + 1 =>
    fun k =>
      if k ≤ m then coeffBAux m k
      else
        -((-1 : ℤ) ^ m) +
          ∑ j ∈ Finset.range m, (Nat.choose m j : ℤ) * (-1 : ℤ) ^ (m - j) * coeffBAux m j

def coeffB (k : ℕ) : ℤ :=
  coeffBAux k k

lemma coeffBAux_eq_of_le {j m : ℕ} (h : j ≤ m) : coeffBAux m j = coeffB j := by
  induction m with
  | zero =>
    have hj : j = 0 := Nat.le_zero.mp h
    subst hj
    rfl
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · rfl
    · have hle : j ≤ m := Nat.le_of_lt_succ hlt
      dsimp only [coeffBAux]
      rw [if_pos hle]
      exact ih hle

lemma coeffB_zero : coeffB 0 = 0 :=
  rfl

lemma coeffB_succ (k : ℕ) :
    coeffB (k + 1) =
      -((-1 : ℤ) ^ k) +
        ∑ j ∈ Finset.range k, (Nat.choose k j : ℤ) * (-1 : ℤ) ^ (k - j) * coeffB j := by
  change coeffBAux (k + 1) (k + 1) = _
  dsimp only [coeffBAux]
  rw [if_neg (Nat.not_le.mpr (Nat.lt_succ_self k))]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [coeffBAux_eq_of_le (Nat.le_of_lt (Finset.mem_range.mp hj))]

lemma coeffB_one : coeffB 1 = -1 := by
  rw [coeffB_succ 0]
  simp

lemma pow_dvd_factorial_mul {p : ℕ} (hp : 0 < p) (m : ℕ) :
    p ^ m ∣ (m * p).factorial := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hsplit : (m + 1) * p = (m * p + (p - 1)) + 1 := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [hsplit, Nat.factorial_succ, ← hsplit, pow_succ, mul_comm ((m + 1) * p)]
    exact mul_dvd_mul
      (dvd_trans ih (Nat.factorial_dvd_factorial (Nat.le_add_right _ _)))
      (Nat.dvd_mul_left p (m + 1))

lemma pow_div_dvd_factorial {p : ℕ} (hp : 0 < p) (n : ℕ) :
    p ^ (n / p) ∣ n.factorial :=
  dvd_trans (pow_dvd_factorial_mul hp (n / p))
    (Nat.factorial_dvd_factorial ((Nat.le_div_iff_mul_le hp).mp le_rfl))

lemma tendsto_div_const_atTop {p : ℕ} (hp : 0 < p) :
    Filter.Tendsto (fun n : ℕ => n / p) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨b * p, fun n hn => ?_⟩
  exact (Nat.le_div_iff_mul_le hp).mpr hn

noncomputable def term (p : ℕ) [Fact p.Prime] (k n : ℕ) : ℚ_[p] :=
  ((n ^ k * n.factorial : ℕ) : ℚ_[p])

noncomputable def S (p : ℕ) [Fact p.Prime] (k : ℕ) : ℚ_[p] :=
  ∑' n : ℕ, term p k n

lemma norm_factorial_le (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    ‖(n.factorial : ℚ_[p])‖ ≤ ((p : ℝ)⁻¹) ^ (n / p) := by
  obtain ⟨q, hq⟩ := pow_div_dvd_factorial hp.out.pos n
  have hq_le : ‖(q : ℚ_[p])‖ ≤ 1 := by
    simpa only [Int.cast_natCast] using Padic.norm_int_le_one (p := p) (q : ℤ)
  rw [hq, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, Padic.norm_p]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hq_le (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p)) _)

lemma norm_term_le (p : ℕ) [hp : Fact p.Prime] (k n : ℕ) :
    ‖term p k n‖ ≤ ((p : ℝ)⁻¹) ^ (n / p) := by
  unfold term
  have h1 : ‖((n ^ k : ℕ) : ℚ_[p])‖ ≤ 1 := by
    simpa only [Int.cast_natCast] using Padic.norm_int_le_one (p := p) ((n ^ k : ℕ) : ℤ)
  rw [Nat.cast_mul, norm_mul]
  have hle : ‖((n ^ k : ℕ) : ℚ_[p])‖ * ‖(n.factorial : ℚ_[p])‖ ≤ ‖(n.factorial : ℚ_[p])‖ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  exact hle.trans (norm_factorial_le p n)

lemma summable_term (p : ℕ) [hp : Fact p.Prime] (k : ℕ) :
    Summable (term p k) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop]
  have h0 : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
  have h1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.out.one_lt)
  have hpow : Filter.Tendsto (fun m : ℕ => ((p : ℝ)⁻¹) ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1
  have hcomp : Filter.Tendsto (fun n : ℕ => ((p : ℝ)⁻¹) ^ (n / p)) Filter.atTop (nhds 0) :=
    hpow.comp (tendsto_div_const_atTop hp.out.pos)
  exact squeeze_zero_norm (norm_term_le p k) hcomp

lemma term_succ_eq_sub (p : ℕ) [Fact p.Prime] (k n : ℕ) :
    term p (k + 1) n = (n : ℚ_[p]) ^ k * ((n + 1).factorial : ℚ_[p]) - term p k n := by
  unfold term
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

lemma pow_mul_factorial_succ_eq_sum (p : ℕ) [Fact p.Prime] (k n : ℕ) :
    (n : ℚ_[p]) ^ k * ((n + 1).factorial : ℚ_[p]) =
      ∑ j ∈ Finset.range (k + 1),
        ((Nat.choose k j : ℚ_[p]) * (-1 : ℚ_[p]) ^ (k - j)) * term p j (n + 1) := by
  have hn : (n : ℚ_[p]) = ((n + 1 : ℕ) : ℚ_[p]) + (-1 : ℚ_[p]) := by
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  rw [hn, add_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold term
  simp only [Nat.cast_mul, Nat.cast_pow]
  ring

lemma tsum_term_succ (p : ℕ) [Fact p.Prime] (j : ℕ) :
    (∑' n : ℕ, term p j (n + 1)) = S p j - term p j 0 := by
  have h : S p j = term p j 0 + ∑' n : ℕ, term p j (n + 1) :=
    (summable_term p j).tsum_eq_zero_add
  rw [h, add_sub_cancel_left]

lemma S_succ (p : ℕ) [Fact p.Prime] (k : ℕ) :
    S p (k + 1) =
      -((-1 : ℚ_[p]) ^ k) +
        ∑ j ∈ Finset.range k, (Nat.choose k j : ℚ_[p]) * (-1 : ℚ_[p]) ^ (k - j) * S p j := by
  have hterm :
      ∀ j ∈ Finset.range (k + 1),
        HasSum
          (fun n : ℕ =>
            ((Nat.choose k j : ℚ_[p]) * (-1 : ℚ_[p]) ^ (k - j)) * term p j (n + 1))
          (((Nat.choose k j : ℚ_[p]) * (-1 : ℚ_[p]) ^ (k - j)) *
            ∑' n : ℕ, term p j (n + 1)) := by
    intro j _
    exact (((summable_nat_add_iff 1).mpr (summable_term p j)).hasSum).mul_left
      ((Nat.choose k j : ℚ_[p]) * (-1 : ℚ_[p]) ^ (k - j))
  have hsum1 :
      HasSum
        (fun n : ℕ => (n : ℚ_[p]) ^ k * ((n + 1).factorial : ℚ_[p]))
        (∑ j ∈ Finset.range (k + 1),
          ((Nat.choose k j : ℚ_[p]) * (-1 : ℚ_[p]) ^ (k - j)) *
            ∑' n : ℕ, term p j (n + 1)) :=
    (hasSum_sum hterm).congr_fun (pow_mul_factorial_succ_eq_sum p k)
  have hsum2 :
      HasSum (term p (k + 1))
        ((∑ j ∈ Finset.range (k + 1),
          ((Nat.choose k j : ℚ_[p]) * (-1 : ℚ_[p]) ^ (k - j)) *
            ∑' n : ℕ, term p j (n + 1)) - S p k) :=
    (hsum1.sub (summable_term p k).hasSum).congr_fun (term_succ_eq_sub p k)
  have hS :
      S p (k + 1) =
        (∑ j ∈ Finset.range (k + 1),
          ((Nat.choose k j : ℚ_[p]) * (-1 : ℚ_[p]) ^ (k - j)) *
            ∑' n : ℕ, term p j (n + 1)) - S p k :=
    hsum2.tsum_eq
  have h1 :
      (∑ j ∈ Finset.range (k + 1),
          ((Nat.choose k j : ℚ_[p]) * (-1 : ℚ_[p]) ^ (k - j)) *
            ∑' n : ℕ, term p j (n + 1)) =
      (∑ j ∈ Finset.range (k + 1),
          ((Nat.choose k j : ℚ_[p]) * (-1 : ℚ_[p]) ^ (k - j)) * S p j) -
      (∑ j ∈ Finset.range (k + 1),
          ((Nat.choose k j : ℚ_[p]) * (-1 : ℚ_[p]) ^ (k - j)) * term p j 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [tsum_term_succ, mul_sub]
  have h2 :
      (∑ j ∈ Finset.range (k + 1),
          ((Nat.choose k j : ℚ_[p]) * (-1 : ℚ_[p]) ^ (k - j)) * term p j 0) =
      (-1 : ℚ_[p]) ^ k := by
    rw [Finset.sum_range_succ']
    simp [term, pow_succ]
  have h3 :
      (∑ j ∈ Finset.range (k + 1),
          ((Nat.choose k j : ℚ_[p]) * (-1 : ℚ_[p]) ^ (k - j)) * S p j) =
      (∑ j ∈ Finset.range k,
          (Nat.choose k j : ℚ_[p]) * (-1 : ℚ_[p]) ^ (k - j) * S p j) + S p k := by
    rw [Finset.sum_range_succ]
    simp
  rw [hS, h1, h2, h3]
  ring

lemma S_eq_linear_le (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ∀ j ≤ m, S p j = (coeffA j : ℚ_[p]) * S p 0 + (coeffB j : ℚ_[p]) := by
  induction m with
  | zero =>
    intro j hj
    have h0 : j = 0 := Nat.le_zero.mp hj
    subst h0
    rw [coeffA_zero, coeffB_zero]
    simp
  | succ m ih =>
    intro j hj
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · rw [S_succ p m, coeffA_succ m, coeffB_succ m]
      have h_ih :
          (∑ i ∈ Finset.range m,
              (Nat.choose m i : ℚ_[p]) * (-1 : ℚ_[p]) ^ (m - i) * S p i) =
          (∑ i ∈ Finset.range m,
              (Nat.choose m i : ℚ_[p]) * (-1 : ℚ_[p]) ^ (m - i) *
                ((coeffA i : ℚ_[p]) * S p 0 + (coeffB i : ℚ_[p]))) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [ih i (Nat.le_of_lt (Finset.mem_range.mp hi))]
      have h_split :
          (∑ i ∈ Finset.range m,
              (Nat.choose m i : ℚ_[p]) * (-1 : ℚ_[p]) ^ (m - i) *
                ((coeffA i : ℚ_[p]) * S p 0 + (coeffB i : ℚ_[p]))) =
          (∑ i ∈ Finset.range m,
              (Nat.choose m i : ℚ_[p]) * (-1 : ℚ_[p]) ^ (m - i) * (coeffA i : ℚ_[p])) * S p 0 +
          (∑ i ∈ Finset.range m,
              (Nat.choose m i : ℚ_[p]) * (-1 : ℚ_[p]) ^ (m - i) * (coeffB i : ℚ_[p])) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [h_ih, h_split]
      simp only [Int.cast_add, Int.cast_neg, Int.cast_pow, Int.cast_one, Int.cast_sum,
        Int.cast_mul, Int.cast_natCast]
      ring
    · exact ih j (Nat.le_of_lt_succ hlt)

lemma S_eq_linear (p : ℕ) [Fact p.Prime] (k : ℕ) :
    S p k = (coeffA k : ℚ_[p]) * S p 0 + (coeffB k : ℚ_[p]) :=
  S_eq_linear_le p k k le_rfl

lemma S_zero_eq (p : ℕ) [Fact p.Prime] :
    S p 0 = ∑' n : ℕ, ((n.factorial : ℕ) : ℚ_[p]) := by
  unfold S term
  refine tsum_congr fun n => ?_
  rw [pow_zero, one_mul]

end OMA.S_mo_415025_proof

theorem OMA.solution : type_of% @OMA.S_mo_415025.main := by
  refine ⟨OMA.S_mo_415025_proof.coeffA, OMA.S_mo_415025_proof.coeffB,
    OMA.S_mo_415025_proof.coeffA_zero, OMA.S_mo_415025_proof.coeffB_zero,
    OMA.S_mo_415025_proof.coeffA_one, OMA.S_mo_415025_proof.coeffB_one, ?_⟩
  intro p _ k
  have hsum :
      HasSum (fun n : ℕ => ((n ^ k * n.factorial : ℕ) : ℚ_[p]))
        (OMA.S_mo_415025_proof.S p k) :=
    (OMA.S_mo_415025_proof.summable_term p k).hasSum
  rw [OMA.S_mo_415025_proof.S_eq_linear p k, OMA.S_mo_415025_proof.S_zero_eq p] at hsum
  exact hsum

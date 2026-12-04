import OMAStatements.S_arxiv_2108_03188

namespace OMA.P_arxiv_2108_03188

open OMA.S_arxiv_2108_03188 PowerSeries Finset.HasAntidiagonal

private lemma coeff_pow_eq_zero_of_lt {R : Type} [CommRing R] {h : PowerSeries R}
    (h0 : constantCoeff h = 0) : ∀ {k n : ℕ}, n < k → coeff n (h ^ k) = 0 := by
  intro k
  induction k with
  | zero => intro n hn; omega
  | succ k ih =>
    intro n hn
    rw [pow_succ, coeff_mul]
    refine Finset.sum_eq_zero fun ij hij => ?_
    rw [mem_antidiagonal] at hij
    by_cases hj : ij.2 = 0
    · rw [hj, coeff_zero_eq_constantCoeff, h0, mul_zero]
    · have hi : ij.1 < k := by omega
      rw [ih hi, zero_mul]

private lemma coeff_subst_exp_eq_sum {R : Type} [CommRing R] [Algebra ℚ R]
    {h : PowerSeries R} (h0 : constantCoeff h = 0) (n : ℕ) :
    coeff n ((exp R).subst h) =
      ∑ k ∈ Finset.range (n + 1), algebraMap ℚ R (1 / (k.factorial : ℚ)) * coeff n (h ^ k) := by
  have hsub : HasSubst h := HasSubst.of_constantCoeff_zero h0
  rw [coeff_subst' hsub]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [coeff_exp, Algebra.smul_def, one_div]
    simp
  · intro k hk
    rw [Function.mem_support] at hk
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    have hlt : n < k := by omega
    apply hk
    rw [coeff_pow_eq_zero_of_lt h0 hlt, smul_zero]

private lemma exp_subst_add {R : Type} [CommRing R] [Algebra ℚ R]
    {f g : PowerSeries R} (hf0 : constantCoeff f = 0) (hg0 : constantCoeff g = 0) :
    (exp R).subst (f + g) = (exp R).subst f * (exp R).subst g := by
  have hfg0 : constantCoeff (f + g) = 0 := by simp [hf0, hg0]
  ext n
  rw [coeff_subst_exp_eq_sum hfg0 n]
  have htrunc : ∀ (h : PowerSeries R), constantCoeff h = 0 →
      coeff n ((exp R).subst h) =
        coeff n (∑ k ∈ Finset.range (n + 1),
          algebraMap ℚ R (1 / (k.factorial : ℚ)) • h ^ k) := by
    intro h h0
    rw [coeff_subst_exp_eq_sum h0 n, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul]
  have hmul_eq : coeff n ((exp R).subst f * (exp R).subst g) =
      coeff n ((∑ a ∈ Finset.range (n + 1), algebraMap ℚ R (1 / (a.factorial : ℚ)) • f ^ a) *
        (∑ b ∈ Finset.range (n + 1), algebraMap ℚ R (1 / (b.factorial : ℚ)) • g ^ b)) := by
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [mem_antidiagonal] at hij
    have hf_ij : coeff ij.1 ((exp R).subst f) =
        coeff ij.1 (∑ a ∈ Finset.range (n + 1), algebraMap ℚ R (1 / (a.factorial : ℚ)) • f ^ a) := by
      rw [coeff_subst_exp_eq_sum hf0 ij.1, map_sum]
      have hsub_r : Finset.range (ij.1 + 1) ⊆ Finset.range (n + 1) :=
        Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub_r]
      · refine Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul]
      · intro a ha hnot
        rw [Finset.mem_range] at ha hnot
        rw [map_smul, coeff_pow_eq_zero_of_lt hf0 (by omega), smul_zero]
    have hg_ij : coeff ij.2 ((exp R).subst g) =
        coeff ij.2 (∑ b ∈ Finset.range (n + 1), algebraMap ℚ R (1 / (b.factorial : ℚ)) • g ^ b) := by
      rw [coeff_subst_exp_eq_sum hg0 ij.2, map_sum]
      have hsub_r : Finset.range (ij.2 + 1) ⊆ Finset.range (n + 1) :=
        Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub_r]
      · refine Finset.sum_congr rfl fun b _ => by rw [map_smul, smul_eq_mul]
      · intro b hb hnot
        rw [Finset.mem_range] at hb hnot
        rw [map_smul, coeff_pow_eq_zero_of_lt hg0 (by omega), smul_zero]
    rw [hf_ij, hg_ij]
  rw [hmul_eq, Finset.sum_mul]
  simp_rw [Finset.mul_sum, map_sum]
  have hterm_ab : ∀ a b : ℕ, n < a + b → coeff n (f ^ a * g ^ b) = 0 := by
    intro a b hab
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun ij hij => ?_
    rw [mem_antidiagonal] at hij
    by_cases h1 : ij.1 < a
    · rw [coeff_pow_eq_zero_of_lt hf0 h1, zero_mul]
    · have h2 : ij.2 < b := by omega
      rw [coeff_pow_eq_zero_of_lt hg0 h2, mul_zero]
  have hrhs : ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
      coeff n (algebraMap ℚ R (1 / (a.factorial : ℚ)) • f ^ a *
        algebraMap ℚ R (1 / (b.factorial : ℚ)) • g ^ b) =
      ∑ k ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (k + 1),
        algebraMap ℚ R (1 / (a.factorial : ℚ) * (1 / ((k - a).factorial : ℚ))) *
          coeff n (f ^ a * g ^ (k - a)) := by
    have h1 : ∀ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
        coeff n (algebraMap ℚ R (1 / (a.factorial : ℚ)) • f ^ a *
          algebraMap ℚ R (1 / (b.factorial : ℚ)) • g ^ b) =
        ∑ b ∈ Finset.range (n + 1 - a),
          algebraMap ℚ R (1 / (a.factorial : ℚ) * (1 / (b.factorial : ℚ))) *
            coeff n (f ^ a * g ^ b) := by
      intro a ha
      rw [Finset.mem_range] at ha
      have hsub : Finset.range (n + 1 - a) ⊆ Finset.range (n + 1) := Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, map_smul, smul_eq_mul,
          ← map_mul (algebraMap ℚ R)]
      · intro b hb hnot
        rw [Finset.mem_range] at hb hnot
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, map_smul,
          hterm_ab a b (by omega), smul_zero]
    rw [Finset.sum_congr rfl h1]
    rw [← Finset.sum_sigma (f := fun p : Σ _ : ℕ, ℕ =>
      (algebraMap ℚ R) (1 / ↑p.1.factorial * (1 / ↑p.2.factorial)) * (coeff n) (f ^ p.1 * g ^ p.2)),
      ← Finset.sum_sigma (f := fun p : Σ _ : ℕ, ℕ =>
      (algebraMap ℚ R) (1 / ↑p.2.factorial * (1 / ↑(p.1 - p.2).factorial)) *
        (coeff n) (f ^ p.2 * g ^ (p.1 - p.2)))]
    refine Finset.sum_bij (fun p _ => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ h
      simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢
      omega
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨h1, rfl⟩
      have hb : b₁ = b₂ := by omega
      subst hb
      rfl
    · rintro ⟨k, a⟩ h
      simp only [Finset.mem_sigma, Finset.mem_range] at h
      refine ⟨⟨a, k - a⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]; omega
      · ext <;> simp; omega
    · rintro ⟨a, b⟩ _
      simp
  rw [hrhs]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [add_pow, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_range] at ha
  have ha_le : a ≤ k := by omega
  have hcoef : algebraMap ℚ R (1 / (k.factorial : ℚ)) * (k.choose a : R) =
      algebraMap ℚ R (1 / (a.factorial : ℚ) * (1 / ((k - a).factorial : ℚ))) := by
    rw [← map_natCast (algebraMap ℚ R) (k.choose a), ← map_mul]
    congr 1
    have hk_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have ha_ne : (a.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    have hka_ne : ((k - a).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hch : (k.choose a : ℚ) * (a.factorial : ℚ) * ((k - a).factorial : ℚ) = (k.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial ha_le
    field_simp [hk_ne, ha_ne, hka_ne]
    linarith
  have hmul_c : coeff n (f ^ a * g ^ (k - a) * (k.choose a : PowerSeries R)) =
      (k.choose a : R) * coeff n (f ^ a * g ^ (k - a)) := by
    rw [mul_comm, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  rw [hmul_c, ← mul_assoc, hcoef]

private lemma powerSumLog_add {R : Type} [CommRing R] [Algebra ℚ R]
    (p q : ℕ → R) (elementary : Bool) :
    powerSumLog (p + q) elementary = powerSumLog p elementary + powerSumLog q elementary := by
  ext n
  cases n with
  | zero => simp [powerSumLog]
  | succ k =>
    simp only [powerSumLog, coeff_mk, map_add, Pi.add_apply]
    ring

private lemma constantCoeff_powerSumLog {R : Type} [CommRing R] [Algebra ℚ R]
    (p : ℕ → R) (elementary : Bool) :
    constantCoeff (powerSumLog p elementary) = 0 := by
  simp [powerSumLog]

theorem solution : ∀ (R : Type) [CommRing R] [Algebra ℚ R]
    (p q : ℕ → R) (n : ℕ),
    (coeff n (symmetricSeries (p + q) true) =
      ∑ ij ∈ antidiagonal n,
        coeff ij.1 (symmetricSeries p true) * coeff ij.2 (symmetricSeries q true)) ∧
    (coeff n (symmetricSeries (p + q) false) =
      ∑ ij ∈ antidiagonal n,
        coeff ij.1 (symmetricSeries p false) * coeff ij.2 (symmetricSeries q false)) := by
  intro R _ _ p q n
  constructor
  · unfold symmetricSeries
    rw [powerSumLog_add, exp_subst_add (constantCoeff_powerSumLog p true)
      (constantCoeff_powerSumLog q true), coeff_mul]
  · unfold symmetricSeries
    rw [powerSumLog_add, exp_subst_add (constantCoeff_powerSumLog p false)
      (constantCoeff_powerSumLog q false), coeff_mul]

end OMA.P_arxiv_2108_03188

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_03188.main := OMA.P_arxiv_2108_03188.solution

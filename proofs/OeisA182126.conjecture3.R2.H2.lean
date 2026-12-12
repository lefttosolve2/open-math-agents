import OMAReductions.R_OeisA182126_conjecture3_R2
open Real
open Finset

-- Step H2 of reduction OeisA182126.conjecture3.R2 (reductions/OeisA182126.conjecture3.R2.lean)

/-! The contribution of higher prime powers in the short interval. -/

private lemma power_gap {x e p q : ℕ} (he : 1 ≤ e) (hpq : p < q)
    (hl : x < p ^ (e + 1)) (hu : q ^ (e + 1) ≤ x + Nat.sqrt (x / 2)) : False := by
  have hgap : p ^ (e + 1) + q ^ e ≤ q ^ (e + 1) := by
    calc
      p ^ (e + 1) + q ^ e = p ^ e * p + q ^ e := by rw [pow_succ]
      _ ≤ q ^ e * p + q ^ e :=
        Nat.add_le_add_right (Nat.mul_le_mul_right p (Nat.pow_le_pow_left hpq.le e)) _
      _ = q ^ e * (p + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ q ^ e * q := Nat.mul_le_mul_left _ hpq
      _ = q ^ (e + 1) := (pow_succ _ _).symm
  have hstep : Nat.sqrt (x / 2) < q ^ e := Nat.sqrt_lt'.2 (calc
    x / 2 ≤ x := Nat.div_le_self _ _
    _ < p ^ (e + 1) := hl
    _ ≤ q ^ (e + 1) := Nat.pow_le_pow_left hpq.le _
    _ ≤ (q ^ e) ^ 2 := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega))
  omega

private lemma reciprocal_sum_le_log {M : ℕ} (hM : 1 ≤ M) :
    (∑ e ∈ Finset.Ico 1 M, (1 : ℝ) / ((e + 1 : ℕ) : ℝ)) ≤ log M := by
  calc
    _ ≤ ∑ e ∈ Finset.Ico 1 M, (log ((e + 1 : ℕ) : ℝ) - log (e : ℝ)) := by
      apply sum_le_sum
      intro e he
      have he₀ : (0 : ℝ) < e := by
        exact_mod_cast (mem_Ico.1 he).1
      have he₁ : (0 : ℝ) < (e : ℝ) + 1 := by positivity
      have h := log_le_sub_one_of_pos (div_pos he₀ he₁)
      rw [log_div he₀.ne' he₁.ne'] at h
      have heq : (e : ℝ) / ((e : ℝ) + 1) - 1 = -(1 / ((e : ℝ) + 1)) := by
        field_simp
        ring
      push_cast
      rw [heq] at h
      linarith
    _ = _ := by
      rw [sum_Ico_sub (fun i : ℕ => log (i : ℝ)) hM]
      simp

private lemma log_pow_le_log_nat {p m y : ℕ} (hp : 0 < p) (h : p ^ m ≤ y) :
    (m : ℝ) * log (p : ℝ) ≤ log (y : ℝ) := by
  rw [← log_pow]
  exact log_le_log (by exact_mod_cast (pow_pos hp m)) (by exact_mod_cast h)

theorem OMA.solution : OMA.R_OeisA182126_conjecture3_R2.H2 := by
  classical
  intro x hx
  let t := (Finset.Ioc x (x + Nat.sqrt (x / 2))).filter (fun k => ¬ k.Prime)
  let s := t.filter IsPrimePow
  let M := Nat.log 2 (2 * x)
  let L := log (2 * (x : ℝ))
  have hM : 1 ≤ M := Nat.le_log_of_pow_le (by decide)
    (by simpa using (show 2 ≤ 2 * x by omega))
  have hL : 0 ≤ L := log_nonneg (by exact_mod_cast (show 1 ≤ 2 * x by omega))
  have hMlog : (M : ℝ) * log 2 ≤ L := by
    have hpow : 2 ^ M ≤ 2 * x := Nat.pow_log_le_self 2 (by omega)
    simpa only [L, Nat.cast_mul, Nat.cast_ofNat] using log_pow_le_log_nat (by decide : 0 < 2) hpow
  have hMreal : (M : ℝ) ≤ 2 * L := by
    have hhalf : (1 : ℝ) / 2 ≤ log 2 := by
      have h := one_sub_inv_le_log_of_pos (x := (2 : ℝ)) (by norm_num)
      convert h using 1
      norm_num
    have hmul := mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg M : 0 ≤ (M : ℝ))
    linarith
  have hMpos : (0 : ℝ) < M := mod_cast hM
  have hlogM : log (M : ℝ) ≤ 1 + log L := by
    calc
      _ ≤ log (2 * L) := log_le_log hMpos hMreal
      _ = log 2 + log L := log_mul (by norm_num) (by linarith)
      _ ≤ _ := by linarith [log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)]
  have hsupport : (∑ k ∈ t, ArithmeticFunction.vonMangoldt k) =
      ∑ k ∈ s, ArithmeticFunction.vonMangoldt k := by
    symm
    apply sum_subset (filter_subset _ _)
    intro k hk hks
    exact ArithmeticFunction.vonMangoldt_eq_zero_iff.2
      (fun hp => hks (mem_filter.2 ⟨hk, hp⟩))
  have hshort (k : ℕ) (hk : k ∈ s) : x < k ∧ k ≤ x + Nat.sqrt (x / 2) :=
    mem_Ioc.1 (mem_filter.1 (mem_filter.1 hk).1).1
  have hbig (k : ℕ) (hk : k ∈ s) : k ≤ 2 * x := by
    have hsqrt := Nat.sqrt_le_self (x / 2)
    have hkupper := (hshort k hk).2
    omega
  -- Index powers by one less than their exponent to telescope the reciprocal sum.
  have hrepr (k : ℕ) (hk : k ∈ s) :
      ∃ e : ℕ, 1 ≤ e ∧ ∃ p, p.Prime ∧ p ^ (e + 1) = k := by
    obtain ⟨p, m, hp, hm, heq⟩ := (isPrimePow_nat_iff k).1 (mem_filter.1 hk).2
    have hnotPrime := (mem_filter.1 (mem_filter.1 hk).1).2
    have hm₁ : m ≠ 1 := by
      rintro rfl
      rw [pow_one] at heq
      exact hnotPrime (heq ▸ hp)
    exact ⟨m - 1, by omega, p, hp,
      by simpa only [show m - 1 + 1 = m by omega] using heq⟩
  choose! e he using hrepr
  have hinj : Set.InjOn e (↑s : Set ℕ) := by
    intro a ha b hb hab
    obtain ⟨hea, p, _, hp⟩ := he a ha
    obtain ⟨_, q, _, hq⟩ := he b hb
    rw [← hab] at hq
    have hpa := hshort a ha
    have hqb := hshort b hb
    rw [← hp] at hpa
    rw [← hq] at hqb
    rcases lt_trichotomy p q with hpq | rfl | hqp
    · exact (power_gap hea hpq hpa.1 hqb.2).elim
    · exact hp.symm.trans hq
    · exact (power_gap hea hqp hqb.1 hpa.2).elim
  have himage : s.image e ⊆ Finset.Ico 1 M := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hj
    obtain ⟨he₁, p, hp, hpk⟩ := he k hk
    refine mem_Ico.2 ⟨he₁, Nat.lt_of_succ_le ?_⟩
    apply Nat.le_log_of_pow_le (by decide)
    calc
      2 ^ (e k + 1) ≤ p ^ (e k + 1) := Nat.pow_le_pow_left hp.two_le _
      _ = k := hpk
      _ ≤ 2 * x := hbig k hk
  have hterm (k : ℕ) (hk : k ∈ s) :
      ArithmeticFunction.vonMangoldt k ≤ L / ((e k + 1 : ℕ) : ℝ) := by
    obtain ⟨_, p, hp, hpk⟩ := he k hk
    have hpow : p ^ (e k + 1) ≤ 2 * x := hpk.symm ▸ hbig k hk
    have hweight : ArithmeticFunction.vonMangoldt k = log (p : ℝ) := by
      rw [← hpk, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
        ArithmeticFunction.vonMangoldt_apply_prime hp]
    rw [hweight]
    apply (le_div_iff₀ (by positivity)).2
    rw [mul_comm]
    simpa only [L, Nat.cast_mul, Nat.cast_ofNat] using log_pow_le_log_nat hp.pos hpow
  change (∑ k ∈ t, ArithmeticFunction.vonMangoldt k) ≤ L * (1 + log L)
  rw [hsupport]
  calc
    _ ≤ ∑ k ∈ s, L / ((e k + 1 : ℕ) : ℝ) := sum_le_sum hterm
    _ = ∑ j ∈ s.image e, L / ((j + 1 : ℕ) : ℝ) :=
      (sum_image (f := fun j : ℕ => L / ((j + 1 : ℕ) : ℝ)) hinj).symm
    _ ≤ ∑ j ∈ Finset.Ico 1 M, L / ((j + 1 : ℕ) : ℝ) :=
      sum_le_sum_of_subset_of_nonneg himage fun _ _ _ =>
        div_nonneg hL (Nat.cast_nonneg _)
    _ = L * ∑ j ∈ Finset.Ico 1 M, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
      rw [mul_sum]
      simp only [div_eq_mul_inv, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((reciprocal_sum_le_log hM).trans hlogM) hL

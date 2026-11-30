import OMAReductions.R_Erdos291_erdos_291_variants_shiu_heuristic_asymptotic_R1
import Mathlib

theorem Erdos291_key (n : ℕ) (hn : 1 ≤ n) : Nat.gcd (Erdos291.a n) (Erdos291.L n) = 1 ↔
    ∀ p ∈ Finset.Icc 1 n, p.Prime →
      ¬ p ∣ ∑ i ∈ Finset.Icc 1 (n / p ^ Nat.log p n), (n / p ^ Nat.log p n).factorial / i := by
  have hdvdL : ∀ i ∈ Finset.Icc 1 n, i ∣ Erdos291.L n := fun i hi => Finset.dvd_lcm (f := fun x => x) hi
  -- per-prime criterion
  have hprime : ∀ p, p.Prime → p ≤ n → (p ∣ Erdos291.a n ↔
      p ∣ ∑ i ∈ Finset.Icc 1 (n / p ^ Nat.log p n), (n / p ^ Nat.log p n).factorial / i) := by
    intro p hp hpn
    haveI := Fact.mk hp
    set k := Nat.log p n with hk
    set m := n / p ^ k with hm
    have hpk : p ^ k ≤ n := Nat.pow_log_le_self p (by omega)
    have hpk1 : n < p ^ (k + 1) := Nat.lt_pow_succ_log_self hp.one_lt n
    have hpkpos : 0 < p ^ k := pow_pos hp.pos k
    have hm1 : 1 ≤ m := (Nat.le_div_iff_mul_le hpkpos).2 (by simpa using hpk)
    have hmp : m < p := by
      rw [hm, Nat.div_lt_iff_lt_mul hpkpos, ← pow_succ']
      exact hpk1
    -- p^(k+1) does not divide Erdos291.L n
    have hnot : ¬ p ^ (k + 1) ∣ Erdos291.L n := by
      intro hdiv
      have hX : Erdos291.L n ∣ p ^ k * ∏ i ∈ Finset.Icc 1 n, (i / p ^ i.factorization p) := by
        apply Finset.lcm_dvd
        intro i hi
        have hi0 : i ≠ 0 := by have := (Finset.mem_Icc.1 hi).1; omega
        have hv : i.factorization p ≤ k := by
          have h1 : p ^ i.factorization p ≤ n :=
            le_trans (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd i p)) (Finset.mem_Icc.1 hi).2
          have h2 : p ^ i.factorization p < p ^ (k + 1) := lt_of_le_of_lt h1 hpk1
          have := (Nat.pow_lt_pow_iff_right hp.one_lt).1 h2
          omega
        have := Nat.ordProj_mul_ordCompl_eq_self i p
        calc i = p ^ i.factorization p * (i / p ^ i.factorization p) := this.symm
          _ ∣ p ^ k * ∏ i ∈ Finset.Icc 1 n, (i / p ^ i.factorization p) :=
            mul_dvd_mul (pow_dvd_pow p hv) (Finset.dvd_prod_of_mem _ hi)
      have h2 := hdiv.trans hX
      rw [pow_succ] at h2
      have h3 : p ∣ ∏ i ∈ Finset.Icc 1 n, (i / p ^ i.factorization p) :=
        Nat.dvd_of_mul_dvd_mul_left hpkpos h2
      obtain ⟨i, hi, hpi⟩ := (Prime.dvd_finset_prod_iff hp.prime _).1 h3
      have hi0 : i ≠ 0 := by have := (Finset.mem_Icc.1 hi).1; omega
      exact Nat.not_dvd_ordCompl hp hi0 hpi
    have hpkL : p ^ k ∣ Erdos291.L n := hdvdL _ (Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hpkpos.ne', hpk⟩)
    obtain ⟨M, hM⟩ := hpkL
    have hpM : ¬ p ∣ M := by
      rintro ⟨c, rfl⟩
      apply hnot
      rw [hM, pow_succ]
      exact mul_dvd_mul_left _ (dvd_mul_right _ _)
    have hMz : (M : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact hpM
    have hjz : ∀ j ∈ Finset.Icc 1 m, (j : ZMod p) ≠ 0 := by
      intro j hj
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro h
      have := Nat.le_of_dvd (by have := (Finset.mem_Icc.1 hj).1; omega) h
      have := (Finset.mem_Icc.1 hj).2
      omega
    have hfz : ((m.factorial : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff, hp.dvd_factorial]
      omega
    -- the sum a n mod p
    have hA : (Erdos291.a n : ZMod p) = (M : ZMod p) * ∑ j ∈ Finset.Icc 1 m, (j : ZMod p)⁻¹ := by
      unfold Erdos291.a
      rw [Nat.cast_sum, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun i => p ^ k ∣ i)]
      have hzero : ∑ i ∈ (Finset.Icc 1 n).filter (fun i => ¬ p ^ k ∣ i), ((Erdos291.L n / i : ℕ) : ZMod p) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [Finset.mem_filter] at hi
        obtain ⟨hi, hik⟩ := hi
        rw [ZMod.natCast_eq_zero_iff]
        have hi0 : i ≠ 0 := by have := (Finset.mem_Icc.1 hi).1; omega
        set v := i.factorization p
        have hv : v < k := by
          by_contra h
          push_neg at h
          exact hik ((pow_dvd_pow p h).trans (Nat.ordProj_dvd i p))
        have hpv : p ^ (v + 1) ∣ Erdos291.L n := by
          apply hdvdL
          refine Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 (pow_pos hp.pos _).ne', ?_⟩
          exact le_trans (Nat.pow_le_pow_right hp.pos hv) hpk
        have hiL := hdvdL i hi
        have heq : Erdos291.L n = p ^ v * (i / p ^ v) * (Erdos291.L n / i) := by
          rw [Nat.ordProj_mul_ordCompl_eq_self, Nat.mul_div_cancel' hiL]
        rw [heq, pow_succ, mul_assoc] at hpv
        have h2 := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos v) hpv
        rcases (Nat.Prime.dvd_mul hp).1 h2 with h | h
        · exact absurd h (Nat.not_dvd_ordCompl hp hi0)
        · exact h
      rw [hzero, add_zero]
      have himg : (Finset.Icc 1 n).filter (fun i => p ^ k ∣ i) =
          (Finset.Icc 1 m).image (fun j => p ^ k * j) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
        constructor
        · rintro ⟨⟨h1, h2⟩, ⟨j, rfl⟩⟩
          refine ⟨j, ⟨?_, ?_⟩, rfl⟩
          · rcases Nat.eq_zero_or_pos j with rfl | hj
            · simp at h1
            · exact hj
          · rw [hm, Nat.le_div_iff_mul_le hpkpos, mul_comm]; exact h2
        · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
          refine ⟨⟨?_, ?_⟩, dvd_mul_right _ _⟩
          · exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hpkpos.ne' (by omega))
          · rw [hm, Nat.le_div_iff_mul_le hpkpos] at h2; rw [mul_comm]; exact h2
      rw [himg, Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hpkpos h),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjM : j ∣ M := by
        have hjL : j ∣ Erdos291.L n := hdvdL j (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hj).1,
          le_trans (Finset.mem_Icc.1 hj).2 (Nat.div_le_self _ _)⟩)
        rw [hM] at hjL
        have hcop : Nat.Coprime j (p ^ k) := by
          apply Nat.Coprime.pow_right
          rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
          intro h
          have := Nat.le_of_dvd (by have := (Finset.mem_Icc.1 hj).1; omega) h
          have := (Finset.mem_Icc.1 hj).2
          omega
        exact hcop.dvd_of_dvd_mul_left hjL
      rw [hM, Nat.mul_div_mul_left _ _ hpkpos, Nat.cast_div hjM (hjz j hj), div_eq_mul_inv]
    have hS : ((∑ i ∈ Finset.Icc 1 m, m.factorial / i : ℕ) : ZMod p) =
        (m.factorial : ZMod p) * ∑ j ∈ Finset.Icc 1 m, (j : ZMod p)⁻¹ := by
      rw [Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjf : j ∣ m.factorial := Nat.dvd_factorial (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2
      rw [Nat.cast_div hjf (hjz j hj), div_eq_mul_inv]
    rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff, hA, hS, mul_eq_zero, mul_eq_zero]
    simp only [hMz, hfz, false_or]
  constructor
  · intro hg p hp hpp hdiv
    have hpn := (Finset.mem_Icc.1 hp).2
    have h1 : p ∣ Erdos291.a n := (hprime p hpp hpn).2 hdiv
    have h2 : p ∣ Erdos291.L n := hdvdL p hp
    have := Nat.dvd_gcd h1 h2
    rw [hg] at this
    exact hpp.one_lt.ne' (Nat.eq_one_of_dvd_one this)
  · intro h
    apply Nat.coprime_of_dvd
    intro p hpp hpa hpL
    have hLd : Erdos291.L n ∣ ∏ i ∈ Finset.Icc 1 n, i := Finset.lcm_dvd fun i hi => Finset.dvd_prod_of_mem _ hi
    obtain ⟨i, hi, hpi⟩ := (Prime.dvd_finset_prod_iff hpp.prime _).1 (hpL.trans hLd)
    have hpn : p ≤ n := le_trans (Nat.le_of_dvd (by have := (Finset.mem_Icc.1 hi).1; omega) hpi)
      (Finset.mem_Icc.1 hi).2
    exact h p (Finset.mem_Icc.2 ⟨hpp.one_lt.le, hpn⟩) hpp ((hprime p hpp hpn).1 hpa)

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos291_erdos_291_variants_shiu_heuristic_asymptotic_R1.H1 := by
  rintro ⟨C₁, C₂, X₀, hC₁, hC₂, hX⟩
  have hset : ∀ N : ℕ, (Finset.Icc 1 N).filter (fun n ↦ Nat.gcd (Erdos291.a n) (Erdos291.L n) = 1) =
      (Finset.Icc 1 N).filter (fun n =>
        ∀ p ∈ Finset.Icc 1 n, p.Prime →
          ¬ p ∣ ∑ i ∈ Finset.Icc 1 (n / p ^ Nat.log p n),
            (n / p ^ Nat.log p n).factorial / i) := by
    intro N
    exact Finset.filter_congr fun n hn => Erdos291_key n (Finset.mem_Icc.1 hn).1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfacts : ∀ x : ℕ, 4 ≤ x →
      0 < Real.log x ∧ (2:ℝ) ≤ (Nat.log 2 x : ℝ) ∧ (Nat.log 2 x : ℝ) * Real.log 2 ≤ Real.log x ∧
        Real.log x ≤ 2 * (Nat.log 2 x : ℝ) * Real.log 2 := by
    intro x hx
    have hxpos : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
    have hl : 0 < Real.log x := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
    have hℓ : 2 ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
    have hℓR : (2:ℝ) ≤ (Nat.log 2 x : ℝ) := by exact_mod_cast hℓ
    have h1 : (Nat.log 2 x : ℝ) ≤ Real.log x / Real.log 2 := by
      have := Real.natLog_le_logb x 2
      simpa [Real.logb] using this
    have h2 : Real.log x / Real.log 2 < (Nat.log 2 x : ℝ) + 1 := by
      have key := Real.logb_lt_iff_lt_rpow (b := 2) (x := x) (y := (Nat.log 2 x : ℝ) + 1)
        (by norm_num) hxpos
      have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) x
      have h' : (x:ℝ) < (2:ℝ) ^ (Nat.log 2 x + 1) := by exact_mod_cast h
      rw [← Real.rpow_natCast] at h'
      have := key.2 (by simpa using h')
      simpa [Real.logb] using this
    refine ⟨hl, hℓR, ?_, ?_⟩
    · rwa [le_div_iff₀ hlog2] at h1
    · rw [div_lt_iff₀ hlog2] at h2
      nlinarith
  constructor
  · rw [isBigO_iff]
    refine ⟨2 * Real.log 2 * C₂, ?_⟩
    rw [eventually_atTop]
    refine ⟨max X₀ 4, fun x hx => ?_⟩
    have hx0 : X₀ ≤ x := le_trans (le_max_left _ _) hx
    have hx4 : 4 ≤ x := le_trans (le_max_right _ _) hx
    obtain ⟨hl, hℓ, hA, hB⟩ := hfacts x hx4
    have h2 := (hX x hx0).2
    rw [← hset] at h2
    generalize ((Finset.Icc 1 x).filter (fun n ↦ Nat.gcd (Erdos291.a n) (Erdos291.L n) = 1)).card = c at h2 ⊢
    have h2' : (Nat.log 2 x : ℝ) * c ≤ C₂ * x := by exact_mod_cast h2
    have hxpos : (0:ℝ) ≤ x := Nat.cast_nonneg _
    have hc0 : (0:ℝ) ≤ c := Nat.cast_nonneg _
    rw [Real.norm_of_nonneg hc0, Real.norm_of_nonneg (by positivity), mul_div_assoc', le_div_iff₀ hl]
    have h3 : (c:ℝ) * Real.log x ≤ c * (2 * (Nat.log 2 x : ℝ) * Real.log 2) :=
      mul_le_mul_of_nonneg_left hB hc0
    nlinarith
  · rw [isBigO_iff]
    refine ⟨C₁ / Real.log 2, ?_⟩
    rw [eventually_atTop]
    refine ⟨max X₀ 4, fun x hx => ?_⟩
    have hx0 : X₀ ≤ x := le_trans (le_max_left _ _) hx
    have hx4 : 4 ≤ x := le_trans (le_max_right _ _) hx
    obtain ⟨hl, hℓ, hA, hB⟩ := hfacts x hx4
    have h1 := (hX x hx0).1
    rw [← hset] at h1
    generalize ((Finset.Icc 1 x).filter (fun n ↦ Nat.gcd (Erdos291.a n) (Erdos291.L n) = 1)).card = c at h1 ⊢
    have h1' : (x:ℝ) ≤ C₁ * (Nat.log 2 x : ℝ) * c := by exact_mod_cast h1
    have hxpos : (0:ℝ) ≤ x := Nat.cast_nonneg _
    have hc0 : (0:ℝ) ≤ c := Nat.cast_nonneg _
    have hC0 : (0:ℝ) ≤ C₁ := Nat.cast_nonneg _
    rw [Real.norm_of_nonneg hc0, Real.norm_of_nonneg (by positivity), div_le_iff₀ hl]
    have e : C₁ / Real.log 2 * c * Real.log x = C₁ * c * Real.log x / Real.log 2 := by ring
    rw [e, le_div_iff₀ hlog2]
    have h3 : C₁ * c * ((Nat.log 2 x : ℝ) * Real.log 2) ≤ C₁ * c * Real.log x :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    nlinarith

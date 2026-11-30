import OMAStatements.S_mo_356295

open OMA.S_mo_356295
open UniqueFactorizationMonoid

private def Good (a b : ℕ) : Prop :=
  0 < a ∧ a < b ∧ a.Coprime b ∧ Even (a * b) ∧ radical (a * b * (a + b)) < a + b

private def first (a b : ℕ) : ℕ := 4 * a * b
private def second (a b : ℕ) : ℕ := (b - a)^2

private lemma step_sum {a b : ℕ} (hab : a ≤ b) :
    first a b + second a b = (a + b)^2 := by
  have h : b = (b - a) + a := by omega
  unfold first second
  calc
    4 * a * b + (b - a)^2 = 4 * a * ((b - a) + a) + (b - a)^2 := by rw [← h]
    _ = (a + ((b - a) + a))^2 := by ring
    _ = (a + b)^2 := by rw [← h]

private lemma next_good {a b : ℕ} (h : Good a b) :
    Good (min (first a b) (second a b)) (max (first a b) (second a b)) := by
  rcases h with ⟨ha, hab, hcop, heven, hrad⟩
  have hb : 0 < b := ha.trans hab
  let d := b - a
  let c := a + b
  let A := first a b
  let B := second a b
  have hd : 0 < d := by dsimp [d]; omega
  have hc : 0 < c := by dsimp [c]; omega
  have hA : 0 < A := by dsimp [A, first]; positivity
  have hB : 0 < B := by change 0 < d^2; positivity
  have hsum : A + B = c^2 := step_sum hab.le
  have hAd : Even A := ⟨2 * a * b, by dsimp [A, first]; ring⟩
  have hodd : Odd d := by
    obtain ⟨w, hw⟩ := heven
    have hmod : (a % 2) * (b % 2) % 2 = 0 := by
      rw [← Nat.mul_mod, hw]
      omega
    have hnot : ¬ (2 ∣ a ∧ 2 ∣ b) :=
      fun h => Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) h.1 h.2 hcop
    rw [Nat.odd_iff]
    change (b - a) % 2 = 1
    have ha2 := Nat.mod_lt a (by decide : 0 < 2)
    have hb2 := Nat.mod_lt b (by decide : 0 < 2)
    by_cases ha₀ : a % 2 = 0 <;> by_cases hb₀ : b % 2 = 0
    · exact (hnot ⟨Nat.dvd_of_mod_eq_zero ha₀, Nat.dvd_of_mod_eq_zero hb₀⟩).elim
    · omega
    · omega
    · have ha₁ : a % 2 = 1 := by omega
      have hb₁ : b % 2 = 1 := by omega
      simp [ha₁, hb₁] at hmod
  have hBd : Odd B := by change Odd (d^2); exact hodd.pow
  have hne : A ≠ B := fun h => (Nat.not_even_iff_odd.mpr hBd) (h ▸ hAd)
  have had : a.Coprime d := (Nat.coprime_sub_self_right hab.le).2 hcop
  have hbd : b.Coprime d := by
    have hdb : d ≤ b := by dsimp [d]; omega
    have hba : b - d = a := by dsimp [d]; omega
    exact ((Nat.coprime_sub_self_right hdb).1 (hba ▸ had.symm)).symm
  have h4 : (4 : ℕ).Coprime d := by
    simpa using hodd.coprime_two_left.pow_left 2
  have hAB : A.Coprime B := ((h4.mul_left had).mul_left hbd).pow_right 2
  have hdiv : A * B * (A + B) ∣ (a * b * c * d)^3 := by
    obtain ⟨w, hw⟩ := heven
    have hw' : a * b = 2 * w := by omega
    refine ⟨w^2 * c * d, ?_⟩
    rw [hsum]
    have hA' : A = 4 * (a * b) := by dsimp [A, first]; ring
    change (a * b * c * d)^3 = A * d^2 * c^2 * (w^2 * c * d)
    rw [hA', hw']
    ring
  have hprod : 0 < a * b * c * d := by positivity
  have hr : radical (A * B * (A + B)) ≤ radical (a * b * c) * d := by
    have hrd := radical_dvd_radical hdiv (pow_ne_zero 3 (ne_of_gt hprod))
    rw [radical_pow _ (by decide : 3 ≠ 0)] at hrd
    have hdvd : radical (a * b * c * d) ∣ radical (a * b * c) * d :=
      radical_mul_dvd.trans (Nat.mul_dvd_mul_left _ radical_dvd_self)
    exact Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos _) hd) (hrd.trans hdvd)
  have hdc : d ≤ c := by dsimp [d, c]; omega
  have hrad' : radical (A * B * (A + B)) < A + B := by
    calc
      _ ≤ radical (a * b * c) * d := hr
      _ < c * d := Nat.mul_lt_mul_of_pos_right hrad hd
      _ ≤ c^2 := by rw [pow_two]; exact Nat.mul_le_mul_left c hdc
      _ = A + B := hsum.symm
  change Good (min A B) (max A B)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · simpa [min_eq_left hlt.le, max_eq_right hlt.le, Good] using
      (show Good A B from ⟨hA, hlt, hAB, hAd.mul_right _, hrad'⟩)
  · rw [min_eq_right hlt.le, max_eq_left hlt.le]
    exact ⟨hB, hlt, hAB.symm, by simpa [mul_comm] using hAd.mul_right B,
      by simpa [mul_comm A B, add_comm A B] using hrad'⟩

private def pairs : ℕ → ℕ × ℕ
  | 0 => (1, 8)
  | n + 1 =>
    (min (first (pairs n).1 (pairs n).2) (second (pairs n).1 (pairs n).2),
     max (first (pairs n).1 (pairs n).2) (second (pairs n).1 (pairs n).2))

private lemma pairs_good (n : ℕ) : Good (pairs n).1 (pairs n).2 := by
  induction n with
  | zero =>
    change Good 1 8
    unfold Good
    rw [Nat.radical_eq_prod_primeFactors]
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    change (∏ p ∈ (2^3 * 3^2 : ℕ).primeFactors, p) < 9
    rw [Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_prime_pow (by decide) Nat.prime_two,
      Nat.primeFactors_prime_pow (by decide) Nat.prime_three]
    decide
  | succ n ih => exact next_good ih

private lemma sum_bound (n : ℕ) : n < (pairs n).1 + (pairs n).2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h := pairs_good n
    have H : 1 < (pairs n).1 + (pairs n).2 := by have := h.1; have := h.2.1; omega
    simp only [pairs, min_add_max, step_sum h.2.1.le]
    rw [pow_two]
    have hlt := Nat.mul_lt_mul_of_pos_left H (by omega : 0 < (pairs n).1 + (pairs n).2)
    simp only [Nat.mul_one] at hlt
    omega

private lemma balance_grows {a b : ℕ} (h : Good a b) (hu : (a : ℝ) / b ≤ 1/10) :
    2 * ((a : ℝ) / b) ≤
      (min (first a b) (second a b) : ℕ) / (max (first a b) (second a b) : ℕ) := by
  have hb : 0 < b := h.1.trans h.2.1
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have haR : (0 : ℝ) < a := by exact_mod_cast h.1
  have huv := (div_le_iff₀ hbR).1 hu
  have hd : 0 < b - a := Nat.sub_pos_of_lt h.2.1
  have hdR : (0 : ℝ) < (b - a : ℕ) := by exact_mod_cast hd
  have hx : first a b < second a b := by
    have H : (4 * (a : ℝ) * b) < ((b : ℝ) - a)^2 := by
      nlinarith [mul_le_mul_of_nonneg_right (show 10 * (a : ℝ) ≤ b by linarith) hbR.le,
        sq_nonneg (a : ℝ), sq_pos_of_pos hbR]
    exact_mod_cast (show (first a b : ℝ) < (second a b : ℝ) by
      simpa [first, second, Nat.cast_sub h.2.1.le] using H)
  rw [min_eq_left hx.le, max_eq_right hx.le]
  have hB : (0 : ℝ) < second a b := by simp [second, hdR]
  apply (le_div_iff₀ hB).2
  rw [mul_assoc, div_mul_eq_mul_div, ← mul_div_assoc]
  apply (div_le_iff₀ hbR).2
  simp only [first, second, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub h.2.1.le]
  calc
    2 * ((a : ℝ) * ((b : ℝ) - a)^2) ≤ 2 * ((a : ℝ) * (b : ℝ)^2) := by
      gcongr <;> linarith
    _ ≤ 4 * (a : ℝ) * b * b := by nlinarith [mul_nonneg haR.le (sq_nonneg (b : ℝ))]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_356295.main) := by
  intro h
  specialize h (1/10) (by norm_num) (by norm_num)
  let triples : Set (ℕ × ℕ × ℕ) :=
    {t | IsABCTriple t.1 t.2.1 t.2.2 ∧ 1/10 < (t.1 : ℝ) / t.2.1}
  obtain ⟨N, hN⟩ := (h.image (fun t => t.2.2)).bddAbove
  let balance (n : ℕ) : ℝ := (pairs n).1 / (pairs n).2
  have hpos (n : ℕ) : 0 < balance n := by
    have H := pairs_good n
    exact div_pos (by exact_mod_cast H.1) (by exact_mod_cast H.1.trans H.2.1)
  have hsmall (n : ℕ) (hn : N ≤ n) : balance n ≤ 1/10 := by
    by_contra! hh
    have ⟨ha, hab, hc, _, hr⟩ := pairs_good n
    have ht : ((pairs n).1, (pairs n).2, (pairs n).1 + (pairs n).2) ∈ triples :=
      ⟨⟨ha, hab, rfl, hc, by simpa [rad, Nat.radical_eq_prod_primeFactors] using hr⟩, hh⟩
    exact (not_lt_of_ge (hN ⟨_, ht, rfl⟩)) (hn.trans_lt (sum_bound n))
  have hstep (n : ℕ) (hn : N ≤ n) : 2 * balance n ≤ balance (n+1) :=
    balance_grows (pairs_good n) (hsmall n hn)
  have hgrowth (k : ℕ) : ((k : ℝ) + 1) * balance N ≤ balance (N+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep' := hstep (N+k) (by omega)
      have hm : balance N ≤ balance (N+k) := by
        calc
          _ = 1 * balance N := by ring
          _ ≤ ((k : ℝ) + 1) * balance N :=
            mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) k]) (hpos N).le
          _ ≤ _ := ih
      push_cast
      rw [show N + (k+1) = N+k+1 by omega]
      linarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((1/10) / balance N)
  have hk' := (div_lt_iff₀ (hpos N)).1 hk
  have hupper := hsmall (N+k) (by omega)
  nlinarith [hgrowth k, hpos N]

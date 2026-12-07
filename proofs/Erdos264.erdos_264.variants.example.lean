import FormalConjectures.ErdosProblems.«264»

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @Erdos264.erdos_264.variants.example := by
  intro b ⟨Bu, hBu⟩ ⟨Bl, hBl⟩ h0 _
  have hc n : (2 : ℤ) ^ (2 ^ n) + b n ≠ 0 := by tauto
  let A (n : ℕ) : ℝ := (2 : ℝ) ^ (2 ^ n)
  have Asuc n : A (n + 1) = A n ^ 2 := by dsimp [A]; rw [pow_succ, pow_mul]
  have Age2 n : 2 ≤ A n := by simpa [A] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.one_le_two_pow (n := n))
  have Apos n : 0 < A n := by linarith [Age2 n]
  have Aadd N k : A N * 2 ^ k ≤ A (N + k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [← add_assoc, Asuc, pow_succ]; nlinarith [Age2 (N + k), Apos (N + k)]
  have Alin (n : ℕ) : 2 * (n : ℝ) ≤ A n := by
    have := Aadd 0 n; simp only [A, pow_zero, pow_one, zero_add] at this
    have : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
    linarith
  have prodA N : ∏ n ∈ Finset.range N, A n = A N / 2 := by
    induction N with | zero => simp [A] | succ N ih => rw [Finset.prod_range_succ, ih, Asuc]; ring
  let cZ (n : ℕ) : ℤ := 2 ^ (2 ^ n) + b n
  let D (N : ℕ) : ℤ := ∏ n ∈ Finset.range N, cZ n
  let P (N : ℕ) : ℤ := Nat.rec 0 (fun N p => cZ N * p + D N) N
  have cZc n : (cZ n : ℝ) = A n + b n := by simp [cZ, A]
  have Pc (N : ℕ) : (Int.cast (P N) : ℝ) = (D N : ℝ) * ∑ n ∈ Finset.range N, 1 / (cZ n : ℝ) := by
    induction N with
    | zero => simp [P]
    | succ N ih =>
      have hN : (cZ N : ℝ) ≠ 0 := by exact_mod_cast hc N
      simp only [P, D, Finset.prod_range_succ, Finset.sum_range_succ, Int.cast_add, Int.cast_mul, Int.cast_prod] at ih ⊢
      rw [ih]; field_simp
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ n, |(b n : ℝ)| ≤ B := ⟨(max Bu (-Bl)).toNat, fun n => by
    have := hBu ⟨n, rfl⟩; have := hBl ⟨n, rfl⟩; have := Int.self_le_toNat (max Bu (-Bl))
    exact_mod_cast (abs_le.2 ⟨by linarith [le_max_right Bu (-Bl)], by linarith [le_max_left Bu (-Bl)]⟩ : |b n| ≤ ((max Bu (-Bl)).toNat : ℤ))⟩
  let f (n : ℕ) : ℝ := 1 / (A n + b n)
  have hlg n (hn : B ≤ n) : A n / 2 ≤ A n + b n := by
    have := Alin n; have := (abs_le.1 (hB n)).1; have : (B : ℝ) ≤ n := Nat.cast_le.2 hn; linarith
  have hfpos n (hn : B ≤ n) : 0 < f n := div_pos one_pos (by linarith [hlg n hn, Apos n])
  have hfle N (hN : B ≤ N) k : f (k + N) ≤ (2 / A N) * (1 / 2) ^ k := by
    have h1 := hlg (k + N) (by omega); have h2 := Aadd N k; have h3 := Apos N; have h4 := Apos (k + N)
    rw [add_comm k N] at h1 h4 ⊢; dsimp [f]; rw [div_le_iff₀ (by linarith)]
    have : (2 / A N) * (1 / 2) ^ k * (A N * 2 ^ k) = 2 := by
      rw [show (2 / A N) * (1 / 2) ^ k * (A N * 2 ^ k) = 2 * (((1 : ℝ) / 2) ^ k * 2 ^ k) * (A N / A N) by ring,
        div_self h3.ne', mul_one, ← mul_pow]; norm_num
    nlinarith [show 0 ≤ (2 / A N) * (1 / 2) ^ k by positivity]
  have hsum : Summable f := (summable_nat_add_iff B).1 <|
    Summable.of_nonneg_of_le (fun k => (hfpos (k + B) (by omega)).le) (hfle B le_rfl) (summable_geometric_two.mul_left _)
  let T (N : ℕ) : ℝ := ∑' k, f (k + N)
  have hTr N : T N = f N + T (N + 1) := by
    simpa [T, add_assoc, add_comm 1] using ((summable_nat_add_iff N).2 hsum).tsum_eq_zero_add
  have hTle N (hN : B ≤ N) : T N ≤ 4 / A N := by
    have := Summable.tsum_le_tsum (hfle N hN) ((summable_nat_add_iff N).2 hsum) (summable_geometric_two.mul_left _)
    rw [tsum_mul_left, tsum_geometric_two] at this; exact this.trans_eq (by ring)
  have hS N : ∑' n, f n = ∑ n ∈ Finset.range N, f n + T N := by
    induction N with | zero => simp [T] | succ N ih => rw [ih, Finset.sum_range_succ, hTr N]; ring
  rintro ⟨q, hq⟩
  set p := q.num; set d := q.den
  have hd : (0 : ℝ) < d := by exact_mod_cast q.den_pos
  have hDne N : D N ≠ 0 := Finset.prod_ne_zero_iff.2 fun n _ => hc n
  let I (N : ℕ) : ℤ := p * D N - d * P N
  have hIr N : (I N : ℝ) = d * D N * T N := by
    have h1 := hS N; rw [← show (q : ℝ) = ∑' n, f n by simpa [f, A] using hq, Rat.cast_def] at h1
    have h3 : ∑ n ∈ Finset.range N, f n = ∑ n ∈ Finset.range N, 1 / (cZ n : ℝ) := Finset.sum_congr rfl fun n _ => by simp only [f, cZc]
    have h1' : (p : ℝ) = d * (∑ n ∈ Finset.range N, 1 / (cZ n : ℝ) + T N) := by rw [← h3, ← h1]; field_simp [hd.ne']; dsimp [p, d]; ring
    simp only [I, Int.cast_sub, Int.cast_mul, Int.cast_natCast]; linear_combination (D N : ℝ) * h1' - d * Pc N
  have hDabs N : |(D N : ℝ)| ≤ ((B : ℝ) + 1) ^ N * (A N / 2) := by
    simp only [D, Int.cast_prod, Finset.abs_prod]
    rw [← prodA N, show ((B : ℝ) + 1) ^ N = ∏ _ ∈ Finset.range N, ((B : ℝ) + 1) by simp, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun n _ => by
      rw [cZc]; have := Age2 n; have := hB n
      exact (abs_add_le _ _).trans (by rw [abs_of_pos (Apos n)]; nlinarith)
  let M : ℝ := 16 * ((B : ℝ) + 1) ^ 2 + 8
  let N0 := d * (16 * (B + 1) ^ 2 + 8) + (B + 1) + 4
  have hgr N (hN : N0 ≤ N) : (d : ℝ) * M * ((B : ℝ) + 1) ^ N ≤ A N := by
    have hsq : ∀ m, 4 ≤ m → m * m ≤ 2 ^ m := fun m hm => by
      induction m, hm using Nat.le_induction with | base => norm_num | succ k _ ih => rw [pow_succ]; nlinarith
    have hnat : d * (16 * (B + 1) ^ 2 + 8) * (B + 1) ^ N ≤ 2 ^ (2 ^ N) := calc
      _ ≤ 2 ^ N * (2 ^ (B + 1)) ^ N := Nat.mul_le_mul (le_trans (by omega) Nat.lt_two_pow_self.le) (Nat.pow_le_pow_left Nat.lt_two_pow_self.le N)
      _ = 2 ^ (N + (B + 1) * N) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ (N * N) := Nat.pow_le_pow_right (by norm_num) (by have hBN : B + 2 ≤ N := by dsimp [N0] at hN; omega
                                                                nlinarith)
      _ ≤ 2 ^ (2 ^ N) := Nat.pow_le_pow_right (by norm_num) (hsq N (by omega))
    have : ((d * (16 * (B + 1) ^ 2 + 8) * (B + 1) ^ N : ℕ) : ℝ) ≤ ((2 ^ (2 ^ N) : ℕ) : ℝ) := by exact_mod_cast hnat
    simp only [M, A]; push_cast at this; linarith
  let N1 := N0 + B + 1
  have hkey N (hN : N1 ≤ N) : (A N + b N - 1) * T N = 1 := by
    have hAv := Age2 N; have hAp := Apos N
    have hAB : 2 * (B : ℝ) ≤ A N := by
      have := Alin N
      have : (B : ℝ) ≤ N := by exact_mod_cast (show B ≤ N by omega)
      linarith
    obtain ⟨hb0l, hb0u⟩ := abs_le.1 (hB N); obtain ⟨hb1l, hb1u⟩ := abs_le.1 (hB (N + 1))
    set Av := A N; set c0 := Av + b N; set c1 := Av ^ 2 + b (N + 1); set t := T (N + 2)
    have hc0 : Av / 2 ≤ c0 := by dsimp [c0]; linarith
    have hc1 : Av ^ 2 / 2 ≤ c1 := by dsimp [c1]; nlinarith
    have hc0p : 0 < c0 := by linarith
    have ht0 : 0 ≤ t := tsum_nonneg fun k => (hfpos (k + (N + 2)) (by omega)).le
    have ht1 : t ≤ 4 / Av ^ 4 := by have := hTle (N + 2) (by omega); rw [Asuc, Asuc] at this; exact this.trans_eq (by ring)
    have hTN : T N = 1 / c0 + 1 / c1 + t := by rw [hTr N, hTr (N + 1)]; dsimp [f, c0, c1, Av, t]; rw [Asuc]; ring
    have hc1p : 0 < c1 := by linarith [sq_pos_of_pos hAp]
    have hx : |(c0 - 1) * T N - 1| ≤ M / Av ^ 2 := by
      rw [hTN, show (c0 - 1) * (1 / c0 + 1 / c1 + t) - 1 = (c0 ^ 2 - c0 - c1) / (c0 * c1) + (c0 - 1) * t by field_simp [hc0p.ne', hc1p.ne']; ring]
      have hnum : |c0 ^ 2 - c0 - c1| ≤ 4 * ((B : ℝ) + 1) ^ 2 * Av := by
        rw [abs_le, show c0 ^ 2 - c0 - c1 = 2 * Av * b N + (b N : ℝ) ^ 2 - Av - b N - b (N + 1) by dsimp [c0, c1]; ring]
        have hBn : (0 : ℝ) ≤ B := by positivity
        constructor <;> nlinarith [mul_le_mul_of_nonneg_left hb0u hAp.le, mul_le_mul_of_nonneg_left hb0l hAp.le,
          show (b N : ℝ) ^ 2 ≤ (B : ℝ) ^ 2 by nlinarith, show (B : ℝ) ≤ B * Av by nlinarith, show (B : ℝ) ^ 2 ≤ B ^ 2 * Av by nlinarith]
      have hden : Av ^ 3 / 4 ≤ c0 * c1 := by have := mul_le_mul hc0 hc1 (by positivity) hc0p.le; linarith [show Av / 2 * (Av ^ 2 / 2) = Av ^ 3 / 4 by ring]
      have ht1' : |(c0 ^ 2 - c0 - c1) / (c0 * c1)| ≤ 16 * ((B : ℝ) + 1) ^ 2 / Av ^ 2 := by
        rw [abs_div, abs_of_pos (mul_pos hc0p hc1p), div_le_div_iff₀ (mul_pos hc0p hc1p) (by positivity)]
        calc _ ≤ 4 * ((B : ℝ) + 1) ^ 2 * Av * Av ^ 2 := by gcongr
          _ = 16 * ((B : ℝ) + 1) ^ 2 * (Av ^ 3 / 4) := by ring
          _ ≤ _ := by gcongr
      have ht2' : |(c0 - 1) * t| ≤ 8 / Av ^ 2 := by
        rw [abs_of_nonneg (mul_nonneg (by linarith) ht0)]
        refine (mul_le_mul (show c0 - 1 ≤ 2 * Av by dsimp [c0]; linarith) ht1 ht0 (by positivity)).trans ?_
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [pow_nonneg hAp.le 3]
      exact (abs_add_le _ _).trans ((add_le_add ht1' ht2').trans_eq (by dsimp [M]; ring))
    have hdiff : ((I (N + 1) - I N : ℤ) : ℝ) = d * D N * ((c0 - 1) * T N - 1) := by
      have : I (N + 1) = cZ N * I N - d * D N := by simp only [I, P, D, Finset.prod_range_succ]; ring
      rw [this]; push_cast; rw [hIr N, cZc]; ring
    have hlt : |((I (N + 1) - I N : ℤ) : ℝ)| < 1 := by
      rw [hdiff, abs_mul, abs_mul, abs_of_pos hd]
      calc _ ≤ d * (((B : ℝ) + 1) ^ N * (Av / 2)) * (M / Av ^ 2) := mul_le_mul (mul_le_mul_of_nonneg_left (hDabs N) hd.le) hx (abs_nonneg _) (by positivity)
        _ = (d * M * ((B : ℝ) + 1) ^ N) / Av / 2 := by field_simp
        _ ≤ Av / Av / 2 := by gcongr; exact hgr N (by omega)
        _ < 1 := by rw [div_self hAp.ne']; norm_num
    have hz : I (N + 1) - I N = 0 := by
      have : |I (N + 1) - I N| < 1 := by exact_mod_cast (by push_cast; simpa using hlt : ((|I (N + 1) - I N| : ℤ) : ℝ) < ((1 : ℤ) : ℝ))
      rw [abs_lt] at this; omega
    have h0' : (d : ℝ) * D N * ((c0 - 1) * T N - 1) = 0 := by rw [← hdiff, hz]; simp
    linarith [(mul_eq_zero.1 h0').resolve_left (mul_ne_zero hd.ne' (by exact_mod_cast hDne N))]
  have k0 := hkey N1 le_rfl; have k1 := hkey (N1 + 1) (by omega); have hr := hTr N1
  have hc0' : A N1 + b N1 - 1 ≠ 0 := fun h => by rw [h] at k0; simp at k0
  have hc1' : A (N1 + 1) + b (N1 + 1) - 1 ≠ 0 := fun h => by rw [h] at k1; simp at k1
  have hcn0 : A N1 + b N1 ≠ 0 := by rw [← cZc]; exact_mod_cast hc N1
  rw [show T N1 = 1 / (A N1 + b N1 - 1) by field_simp; linarith,
      show T (N1 + 1) = 1 / (A (N1 + 1) + b (N1 + 1) - 1) by field_simp; linarith] at hr
  dsimp [f] at hr; field_simp at hr; rw [Asuc] at hr
  have key : A N1 * (2 * b N1 - 1) = b (N1 + 1) - 1 - (b N1) ^ 2 + b N1 := by linear_combination -hr
  have hMbig : M ≤ A N1 := by
    have hpow : (1 : ℝ) ≤ ((B : ℝ) + 1) ^ N1 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) B])
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast q.den_pos
    have : M ≤ (d : ℝ) * M * ((B : ℝ) + 1) ^ N1 := by nlinarith [mul_le_mul hd1 hpow zero_le_one (by linarith), show 0 ≤ M by positivity]
    linarith [hgr N1 (by omega)]
  have h1 : (1 : ℝ) ≤ |2 * (b N1 : ℝ) - 1| := by exact_mod_cast (show (1 : ℤ) ≤ |2 * b N1 - 1| by rw [le_abs]; omega)
  have h2 : A N1 ≤ |b (N1 + 1) - 1 - (b N1 : ℝ) ^ 2 + b N1| := by
    calc A N1 ≤ A N1 * |2 * (b N1 : ℝ) - 1| := le_mul_of_one_le_right (Apos N1).le h1
      _ = |A N1 * (2 * b N1 - 1)| := by rw [abs_mul, abs_of_pos (Apos N1)]
      _ = _ := by rw [key]
  have hb0 := abs_le.1 (hB N1); have hb1 := abs_le.1 (hB (N1 + 1))
  rw [le_abs] at h2
  rcases h2 with h2 | h2 <;> nlinarith [show (b N1 : ℝ) ^ 2 ≤ (B : ℝ) ^ 2 by nlinarith, show (0 : ℝ) ≤ B by positivity, show M = 16 * ((B : ℝ) + 1) ^ 2 + 8 from rfl]

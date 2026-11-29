import OMAStatements.S_oeis_a273980

namespace OMA.A273980Proof
open OMA.S_oeis_a273980

private def pq : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | k + 1 => ((pq k).1 + 2 * (pq k).2, (pq k).1 + (pq k).2)

private abbrev p (k : ℕ) := (pq k).1
private abbrev q (k : ℕ) := (pq k).2

private theorem step (k : ℕ) :
    p (k + 1) = p k + 2 * q k ∧ q (k + 1) = p k + q k := ⟨rfl, rfl⟩

private theorem pos (k : ℕ) : 0 < p k ∧ 0 < q k := by
  induction k with
  | zero => decide
  | succ k ih => obtain ⟨hp, hq⟩ := step k; omega

private theorem large {k : ℕ} (hk : 1 ≤ k) : 1 < p k ∧ 1 < q k := by
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨hp, hq⟩ := step k
    have := pos k
    omega

private theorem cop (k : ℕ) : (p k).Coprime (q k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨hp, hq⟩ := step k
    rw [hp, hq, show p k + 2 * q k = q k + (p k + q k) by omega,
      Nat.coprime_add_self_left]
    exact Nat.coprime_add_self_right.mpr ih.symm

private theorem frac (k : ℕ) : convergent k = (p k : ℚ) / q k := by
  induction k with
  | zero => norm_num [convergent, p, q, pq]
  | succ k ih =>
    obtain ⟨hp, hq⟩ := step k
    have hP : (0 : ℚ) < p k := by exact_mod_cast (pos k).1
    have hQ : (0 : ℚ) < q k := by exact_mod_cast (pos k).2
    rw [convergent, ih, hp, hq]
    push_cast
    have hS : (0 : ℚ) < p k + q k := by positivity
    have hT : (0 : ℚ) < 1 + (p k : ℚ) / q k := by positivity
    field_simp
    ring

private theorem reduced (k : ℕ) :
    (convergent k).num.natAbs = p k ∧ (convergent k).den = q k := by
  have hq : (0 : ℤ) < (q k : ℤ) := by exact_mod_cast (pos k).2
  have hc : ((p k : ℤ).natAbs).Coprime ((q k : ℤ).natAbs) := by simpa using cop k
  have H : convergent k = ((p k : ℤ) : ℚ) / ((q k : ℤ) : ℚ) := by simpa using frac k
  rw [H, Rat.num_div_eq_of_coprime hq hc]
  exact ⟨by simp, Int.ofNat.inj (Rat.den_div_eq_of_coprime hq hc)⟩

private theorem parity (k : ℕ) : p k % 2 = 1 ∧ q k % 2 = (k + 1)%2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨hp, hq⟩ := step k
    omega

private noncomputable abbrev r : ℝ := Real.sqrt 2

private theorem rsq : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
private theorem rb : 1 < r ∧ r < 2 := by
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  constructor <;> nlinarith [rsq]

private theorem expansion (k : ℕ) (a : ℝ) (ha : a^2 = 2) :
    (1+a)^(k + 1) = (p k : ℝ) + a*q k := by
  induction k with
  | zero => norm_num [p, q, pq]
  | succ k ih =>
    obtain ⟨hp, hq⟩ := step k
    rw [pow_succ, ih, hp, hq]
    push_cast
    linear_combination (q k : ℝ) * ha

-- An error smaller than one preserves comparisons at integral thresholds,
-- with equality at the integer approximant handled explicitly.
private theorem round_threshold {u N : ℕ} {x : ℝ}
    (hl : (u : ℝ) - 1 < x) (hu : x < (u : ℝ) + 1)
    (he : N = u → (N : ℝ) < x) :
    ((N : ℝ) < x ↔ N ≤ u) ∧ (x < (N : ℝ) ↔ u < N) := by
  rcases lt_trichotomy N u with h | h | h
  · have hc : (N : ℝ) + 1 ≤ u := by exact_mod_cast h
    constructor <;> constructor <;> intro H
    · omega
    · linarith
    · linarith
    · omega
  · have := he h
    subst N
    simp [this, this.not_gt]
  · have hc : (u : ℝ) + 1 ≤ N := by exact_mod_cast h
    constructor <;> constructor <;> intro H
    · linarith
    · omega
    · omega
    · linarith

private theorem thresholds {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    ((10 : ℝ)^j < s k ↔ 10^j ≤ p k) ∧
    (s k < (10 : ℝ)^j ↔ p k < 10^j) ∧
    (s k / r < (10 : ℝ)^j ↔ q k < 10^j) ∧
    s k / r ≠ (10 : ℝ)^j := by
  let c : ℝ := (1 - r)^(k + 1)
  have hp := expansion k r rsq
  have hq := expansion k (-r) (by rw [neg_sq, rsq])
  have hc : c = (p k : ℝ) - r * q k := by dsimp [c]; rw [sub_eq_add_neg, hq]; ring
  have hx : s k = (p k : ℝ) - c / 2 := by unfold s; change (1+r)^(k + 1)/2 = _; rw [hp,hc]; ring
  have hy : s k / r = (q k : ℝ) + c / (2 * r) := by
    rw [hx,hc]
    have hr := rb.1
    field_simp
    ring
  have hb : |c| < 1 := by
    dsimp [c]
    rw [abs_pow, abs_of_neg (by linarith [rb.1] : 1 - r < 0)]
    exact pow_lt_one₀ (by linarith [rb.1]) (by linarith [rb.2]) (by omega)
  obtain ⟨hcl,hcu⟩ := abs_lt.mp hb
  have hr := rb.1
  have hyl : (q k : ℝ) - 1 < s k / r := by
    have H : -1 < c / (2 * r) := (lt_div_iff₀ (by positivity : 0 < 2*r)).2 (by linarith)
    rw [hy]
    linarith
  have hyu : s k / r < (q k : ℝ) + 1 := by
    rw [hy, add_lt_add_iff_left]
    apply (div_lt_iff₀ (by positivity : 0 < 2*r)).2
    linarith
  -- The numerator is odd. If the denominator equals a positive power of ten,
  -- its even parity makes the conjugate correction to s k / r positive.
  have hpne : 10^j ≠ p k := by
    cases j with
    | zero => simpa using (large hk).1.ne
    | succ j =>
      intro he
      rw [pow_succ] at he
      have := (parity k).1
      omega
  have hqe : (10:ℕ)^j = q k → ((10^j : ℕ) : ℝ) < s k / r := by
    intro he
    cases j with
    | zero => have := (large hk).2; simp at he; omega
    | succ j =>
      rw [hy, he]
      have hn : (k + 1)%2 = 0 := by
        rw [pow_succ] at he
        have := (parity k).2
        omega
      have hev : Even (k + 1) := ⟨(k + 1)/2, by omega⟩
      have hcp : 0 < c := by
        dsimp [c]
        obtain ⟨m,hm⟩ := hev
        rw [hm, ← two_mul, pow_mul]
        have hn : 1 - r ≠ 0 := by linarith
        exact pow_pos (sq_pos_of_ne_zero hn) _
      have : 0 < c / (2 * r) := by positivity
      linarith
  have A := round_threshold (N := (10:ℕ)^j) (u := p k) (x := s k)
    (by rw [hx]; linarith) (by rw [hx]; linarith) (fun h => (hpne h).elim)
  have B := round_threshold hyl hyu hqe
  push_cast at A B
  refine ⟨A.1, A.2, B.2, ?_⟩
  intro h
  rcases le_or_gt (10^j : ℕ) (q k) with hh | hh
  · exact (B.1.mpr hh).ne h.symm
  · exact (B.2.mpr hh).ne h

private theorem target : Statement := by
  intro k hk
  let j := Nat.log 10 (p k)
  have hj : 10^j ≤ p k := Nat.pow_log_le_self 10 (pos k).1.ne'
  have hj' : p k < 10^(j+1) := Nat.lt_pow_succ_log_self (b := 10) (by decide) (p k)
  have hx := (thresholds hk j).1.mpr hj
  have hx' := (thresholds hk (j+1)).2.1.mpr hj'
  have hN : (0 : ℝ) < 10^j := by positivity
  have hs : 0 < s k := hN.trans hx
  have hf : ⌊Real.logb 10 (s k)⌋ = (j : ℤ) := by
    apply Int.floor_eq_iff.mpr
    constructor
    · rw [Real.le_logb_iff_rpow_le (by norm_num) hs, Real.rpow_intCast, zpow_natCast]
      exact hx.le
    · rw [Real.logb_lt_iff_lt_rpow (by norm_num) hs]
      rw [Int.cast_natCast, ← Nat.cast_one (R := ℝ), ← Nat.cast_add, Real.rpow_natCast]
      exact hx'
  have hm : mantissa k = s k / (10 : ℝ)^j := by
    rw [mantissa, hf, zpow_natCast]
  have hm1 : 1 < mantissa k := by rwa [hm, lt_div_iff₀ hN, one_mul]
  have hr : 0 < r := zero_lt_one.trans rb.1
  have hne : mantissa k ≠ r := by
    intro he
    apply (thresholds hk j).2.2.2
    rw [hm, div_eq_iff hN.ne'] at he
    apply (div_eq_iff hr.ne').2
    simpa [mul_comm] using he
  refine ⟨?_, hm1, hne⟩
  rw [extraDigit, (reduced k).1, (reduced k).2,
    Nat.length_digits 10 (p k) (by decide) (pos k).1.ne']
  change (Nat.digits 10 (q k)).length < j+1 ↔ _
  rw [Nat.lt_succ_iff, Nat.digits_length_le_iff (by decide), and_iff_right hm1.le,
    ← (thresholds hk j).2.2.1, hm, div_le_iff₀ hN]
  have H := (thresholds hk j).2.2.2
  have H' : s k ≠ (10 : ℝ)^j * r := fun h => H ((div_eq_iff hr.ne').2 h)
  rw [div_lt_iff₀ hr] 
  rw [mul_comm ((10 : ℝ)^j) r] at H' ⊢
  exact ⟨le_of_lt, fun h => lt_of_le_of_ne h H'⟩

end OMA.A273980Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a273980.main :=
  OMA.A273980Proof.target

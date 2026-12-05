import OMAReductions.R_oeis_a228143_R1

namespace OMA.P_oeis_a228143_R1_H2

open OMA.S_oeis_a228143

private lemma choose_mul_add_choose (n k : ℕ) :
    n.choose k * (n + k).choose k = (n + k).choose (2 * k) * (2 * k).choose k := by
  by_cases hkn : k ≤ n
  · have h1 : 2 * k ≤ n + k := by omega
    have h2 : k ≤ 2 * k := by omega
    have h := Nat.choose_mul (n := n + k) (k := 2 * k) (s := k) h2
    have hsub1 : n + k - k = n := by omega
    have hsub2 : 2 * k - k = k := by omega
    rw [hsub1, hsub2] at h
    rw [mul_comm (n.choose k)]
    exact h.symm
  · have h1 : n < k := by omega
    have h2 : n + k < 2 * k := by omega
    rw [Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt h2, zero_mul, zero_mul]

private lemma choose_lucas_zmod {p : ℕ} [Fact p.Prime] (n k : ℕ) :
    ((n.choose k : ℕ) : ZMod p) =
      (((n / p).choose (k / p) : ℕ) : ZMod p) * (((n % p).choose (k % p) : ℕ) : ZMod p) := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := n) (k := k)
  rw [← ZMod.natCast_eq_natCast_iff] at h
  push_cast at h
  rw [h, mul_comm]

private lemma apery_lucas_step {p : ℕ} [Fact p.Prime] (e : ℕ) (q r : ℕ) (hr : r < p) :
    ((∑ k ∈ Finset.range (p * q + r + 1),
        (p * q + r).choose k ^ 2 * (p * q + r + k).choose k ^ e : ℕ) : ZMod p) =
      ((∑ j ∈ Finset.range (q + 1), q.choose j ^ 2 * (q + j).choose j ^ e : ℕ) : ZMod p) *
      ((∑ s ∈ Finset.range (r + 1), r.choose s ^ 2 * (r + s).choose s ^ e : ℕ) : ZMod p) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hterm : ∀ j s : ℕ, s < p →
      (((p * q + r).choose (p * j + s) ^ 2 *
          (p * q + r + (p * j + s)).choose (p * j + s) ^ e : ℕ) : ZMod p) =
        (((q.choose j ^ 2 * (q + j).choose j ^ e : ℕ) : ZMod p)) *
        (((r.choose s ^ 2 * (r + s).choose s ^ e : ℕ) : ZMod p)) := by
    intro j s hs
    have hdiv1 : (p * q + r) / p = q := by
      rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hr, add_zero]
    have hmod1 : (p * q + r) % p = r := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    have hdiv2 : (p * j + s) / p = j := by
      rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hs, add_zero]
    have hmod2 : (p * j + s) % p = s := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
    have hchoose1 : (((p * q + r).choose (p * j + s) : ℕ) : ZMod p) =
        ((q.choose j : ℕ) : ZMod p) * ((r.choose s : ℕ) : ZMod p) := by
      rw [choose_lucas_zmod, hdiv1, hmod1, hdiv2, hmod2]
    have hadd : p * q + r + (p * j + s) = p * (q + j) + (r + s) := by ring
    by_cases hrs : r + s < p
    · have hdiv3 : (p * (q + j) + (r + s)) / p = q + j := by
        rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hrs, add_zero]
      have hmod3 : (p * (q + j) + (r + s)) % p = r + s := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrs]
      have hchoose2 : (((p * q + r + (p * j + s)).choose (p * j + s) : ℕ) : ZMod p) =
          (((q + j).choose j : ℕ) : ZMod p) * (((r + s).choose s : ℕ) : ZMod p) := by
        rw [hadd, choose_lucas_zmod, hdiv3, hmod3, hdiv2, hmod2]
      push_cast
      rw [hchoose1, hchoose2]
      ring
    · have hrs_ge : p ≤ r + s := by omega
      have hlt_p : r + s - p < p := by omega
      have hlt_s : r + s - p < s := by omega
      have hadd2 : p * (q + j) + (r + s) = p * (q + j + 1) + (r + s - p) := by
        have hmul : p * (q + j + 1) = p * (q + j) + p := by ring
        omega
      have hmod3 : (p * (q + j) + (r + s)) % p = r + s - p := by
        rw [hadd2, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_p]
      have hchoose2 : (((p * q + r + (p * j + s)).choose (p * j + s) : ℕ) : ZMod p) = 0 := by
        rw [hadd, choose_lucas_zmod, hmod3, hmod2, Nat.choose_eq_zero_of_lt hlt_s]
        simp
      have hchoose_rs : (((r + s).choose s : ℕ) : ZMod p) = 0 := by
        have hmod_rs : (r + s) % p = r + s - p := by
          have hrs_eq : r + s = p * 1 + (r + s - p) := by omega
          conv_lhs => rw [hrs_eq]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_p]
        rw [choose_lucas_zmod, hmod_rs, Nat.mod_eq_of_lt hs, Nat.choose_eq_zero_of_lt hlt_s]
        simp
      by_cases he : e = 0
      · subst he
        push_cast
        rw [hchoose1]
        ring
      · push_cast
        rw [hchoose2, hchoose_rs, zero_pow he]
        ring
  push_cast
  have hlhs :
      ∑ k ∈ Finset.range (p * q + r + 1),
        (((p * q + r).choose k : ZMod p) ^ 2 * ((p * q + r + k).choose k : ZMod p) ^ e) =
      ∑ k ∈ Finset.range (p * (q + 1)),
        (((p * q + r).choose k : ZMod p) ^ 2 * ((p * q + r + k).choose k : ZMod p) ^ e) := by
    apply Finset.sum_subset
    · intro k hk
      rw [Finset.mem_range] at hk ⊢
      nlinarith
    · intro k hk hnot
      rw [Finset.mem_range] at hk hnot
      have hlt : p * q + r < k := by omega
      rw [Nat.choose_eq_zero_of_lt hlt]
      simp
  rw [hlhs]
  have hsplit : ∀ f : ℕ → ZMod p,
      ∑ k ∈ Finset.range (p * (q + 1)), f k =
      ∑ j ∈ Finset.range (q + 1), ∑ s ∈ Finset.range p, f (p * j + s) := by
    intro f
    induction (q + 1) with
    | zero => simp
    | succ m ih =>
      rw [mul_add, mul_one, Finset.sum_range_add, ih, Finset.sum_range_succ]
  rw [hsplit]
  have hinner :
      ∑ j ∈ Finset.range (q + 1), ∑ s ∈ Finset.range p,
        (((p * q + r).choose (p * j + s) : ZMod p) ^ 2 *
          ((p * q + r + (p * j + s)).choose (p * j + s) : ZMod p) ^ e) =
      ∑ j ∈ Finset.range (q + 1), ∑ s ∈ Finset.range p,
        (((q.choose j : ZMod p) ^ 2 * ((q + j).choose j : ZMod p) ^ e) *
          ((r.choose s : ZMod p) ^ 2 * ((r + s).choose s : ZMod p) ^ e)) := by
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro s hs
    have hs' : s < p := Finset.mem_range.mp hs
    simpa [Nat.cast_mul, Nat.cast_pow] using hterm j s hs'
  rw [hinner]
  have hfactor :
      ∑ j ∈ Finset.range (q + 1), ∑ s ∈ Finset.range p,
        (((q.choose j : ZMod p) ^ 2 * ((q + j).choose j : ZMod p) ^ e) *
          ((r.choose s : ZMod p) ^ 2 * ((r + s).choose s : ZMod p) ^ e)) =
      (∑ j ∈ Finset.range (q + 1),
        ((q.choose j : ZMod p) ^ 2 * ((q + j).choose j : ZMod p) ^ e)) *
      (∑ s ∈ Finset.range p,
        ((r.choose s : ZMod p) ^ 2 * ((r + s).choose s : ZMod p) ^ e)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.mul_sum]
  rw [hfactor]
  congr 1
  apply (Finset.sum_subset _ _).symm
  · intro s hs
    rw [Finset.mem_range] at hs ⊢
    omega
  · intro s hs hnot
    rw [Finset.mem_range] at hs hnot
    have hlt : r < s := by omega
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp

private lemma apery_mod3 (n : ℕ) : (apery n : ZMod 3) = (5 : ZMod 3) ^ n := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 3
    · interval_cases n <;> decide
    · set q := n / 3
      set r := n % 3
      have hq : q < n := Nat.div_lt_self (by omega) (by decide)
      have hr : r < 3 := Nat.mod_lt n (by decide)
      have hnr : n = 3 * q + r := (Nat.div_add_mod n 3).symm
      have hstep := apery_lucas_step (p := 3) 2 q r hr
      change (apery (3 * q + r) : ZMod 3) = (apery q : ZMod 3) * (apery r : ZMod 3) at hstep
      rw [hnr, hstep, ih q hq, ih r (by omega), pow_add, pow_mul]
      have h53 : (5 : ZMod 3) ^ 3 = 5 := rfl
      rw [h53]

private lemma apery'_mod2 (n : ℕ) : (apery' n : ZMod 2) = (3 : ZMod 2) ^ n := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 2
    · interval_cases n <;> decide
    · set q := n / 2
      set r := n % 2
      have hq : q < n := Nat.div_lt_self (by omega) (by decide)
      have hr : r < 2 := Nat.mod_lt n (by decide)
      have hnr : n = 2 * q + r := (Nat.div_add_mod n 2).symm
      have hstep := apery_lucas_step (p := 2) 1 q r hr
      simp only [pow_one] at hstep
      change (apery' (2 * q + r) : ZMod 2) = (apery' q : ZMod 2) * (apery' r : ZMod 2) at hstep
      rw [hnr, hstep, ih q hq, ih r (by omega), pow_add, pow_mul]
      have h32 : (3 : ZMod 2) ^ 2 = 3 := rfl
      rw [h32]

private lemma apery'_mod5 (n : ℕ) : (apery' n : ZMod 5) = (3 : ZMod 5) ^ n := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 5
    · interval_cases n <;> decide
    · set q := n / 5
      set r := n % 5
      have hq : q < n := Nat.div_lt_self (by omega) (by decide)
      have hr : r < 5 := Nat.mod_lt n (by decide)
      have hnr : n = 5 * q + r := (Nat.div_add_mod n 5).symm
      have hstep := apery_lucas_step (p := 5) 1 q r hr
      simp only [pow_one] at hstep
      change (apery' (5 * q + r) : ZMod 5) = (apery' q : ZMod 5) * (apery' r : ZMod 5) at hstep
      rw [hnr, hstep, ih q hq, ih r (by omega), pow_add, pow_mul]
      have h35 : (3 : ZMod 5) ^ 5 = 3 := rfl
      rw [h35]

private lemma centralBinom_eq_two_mul {k : ℕ} (hk : 1 ≤ k) :
    (2 * k).choose k = 2 * (2 * k - 1).choose k := by
  have h1 : 2 * k = (2 * k - 1) + 1 := by omega
  have h2 : k = (k - 1) + 1 := by omega
  conv_lhs => rw [h1, h2, Nat.choose_succ_succ]
  have hsymm : (2 * k - 1).choose (k - 1) = (2 * k - 1).choose k := by
    have hle : k - 1 ≤ 2 * k - 1 := by omega
    rw [← Nat.choose_symm hle]
    congr 1
    omega
  simp only [Nat.succ_eq_add_one, ← h2, hsymm]
  ring

open Classical in
private lemma choose_two_mul_sub_one_mod2 :
    ∀ k : ℕ, 1 ≤ k →
      (((2 * k - 1).choose k : ℕ) : ZMod 2) = if ∃ m : ℕ, k = 2 ^ m then 1 else 0 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases h1 : k = 1
    · subst h1
      have hex : ∃ m : ℕ, (1 : ℕ) = 2 ^ m := ⟨0, rfl⟩
      simp [hex]
    · by_cases heven : k % 2 = 0
      · set q := k / 2
        have hkq : k = 2 * q := by omega
        have hq1 : 1 ≤ q := by omega
        have hqlt : q < k := by omega
        have hdiv : (2 * k - 1) / 2 = 2 * q - 1 := by omega
        have hmod : (2 * k - 1) % 2 = 1 := by omega
        have hluc := choose_lucas_zmod (p := 2) (2 * k - 1) k
        rw [hdiv, hmod, show k / 2 = q from rfl, heven] at hluc
        simp only [Nat.choose_zero_right, Nat.cast_one, mul_one] at hluc
        rw [hluc, ih q hqlt hq1]
        have hiff : (∃ m : ℕ, q = 2 ^ m) ↔ (∃ m : ℕ, k = 2 ^ m) := by
          constructor
          · rintro ⟨m, hm⟩
            exact ⟨m + 1, by rw [hkq, hm, pow_succ']⟩
          · rintro ⟨m, hm⟩
            cases m with
            | zero => omega
            | succ m' =>
              exact ⟨m', by rw [pow_succ'] at hm; omega⟩
        simp [hiff]
      · set q := k / 2
        have hkq : k = 2 * q + 1 := by omega
        have hq1 : 1 ≤ q := by omega
        have hdiv : (2 * k - 1) / 2 = 2 * q := by omega
        have hmod : (2 * k - 1) % 2 = 1 := by omega
        have hluc := choose_lucas_zmod (p := 2) (2 * k - 1) k
        rw [hdiv, hmod, show k / 2 = q from rfl, show k % 2 = 1 by omega] at hluc
        simp only [Nat.choose_self, Nat.cast_one, mul_one] at hluc
        rw [hluc, centralBinom_eq_two_mul hq1]
        have hnotpow : ¬ ∃ m : ℕ, k = 2 ^ m := by
          rintro ⟨m, hm⟩
          cases m with
          | zero => omega
          | succ m' =>
            rw [pow_succ'] at hm
            omega
        simp [hnotpow]
        left; rfl

private lemma choose_pow_two_mod2 :
    ∀ m a : ℕ, ((a.choose (2 ^ m) : ℕ) : ZMod 2) = ((a / 2 ^ m : ℕ) : ZMod 2) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  intro m
  induction m with
  | zero =>
    intro a
    simp
  | succ m ih =>
    intro a
    rw [choose_lucas_zmod (p := 2) a (2 ^ (m + 1))]
    have hdiv : 2 ^ (m + 1) / 2 = 2 ^ m := by
      rw [pow_succ, Nat.mul_div_cancel _ (by decide)]
    have hmod : 2 ^ (m + 1) % 2 = 0 := by
      rw [pow_succ, Nat.mul_mod_left]
    rw [hdiv, hmod]
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one]
    rw [ih (a / 2), Nat.div_div_eq_div_mul, ← pow_succ']

private lemma four_mul_zmod8 (x : ℕ) :
    ((4 * x ^ 2 : ℕ) : ZMod 8) = if (x : ZMod 2) = 1 then 4 else 0 := by
  have hx : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
  rcases hx with h0 | h1
  · have hxz : (x : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff x 2).mpr (Nat.dvd_of_mod_eq_zero h0)
    rw [hxz]
    simp only [zero_ne_one, ↓reduceIte]
    have hd : 2 ∣ x := Nat.dvd_of_mod_eq_zero h0
    obtain ⟨t, rfl⟩ := hd
    have h8 : 8 ∣ 4 * (2 * t) ^ 2 := ⟨2 * t ^ 2, by ring⟩
    exact (ZMod.natCast_eq_zero_iff _ 8).mpr h8
  · have hxz : (x : ZMod 2) = 1 := by
      have : ((x % 2 : ℕ) : ZMod 2) = (x : ZMod 2) := ZMod.natCast_mod x 2
      rw [← this, h1]
      simp
    rw [hxz]
    simp only [↓reduceIte]
    obtain ⟨t, ht⟩ : ∃ t, x = 2 * t + 1 := ⟨x / 2, by omega⟩
    rw [ht]
    have hmod : (4 * (2 * t + 1) ^ 2 : ℕ) = 8 * (2 * t ^ 2 + 2 * t) + 4 := by ring
    rw [hmod]
    push_cast
    have h80 : (8 : ZMod 8) = 0 := by decide
    rw [h80, zero_mul, zero_add]

open Classical in
private lemma apery_mod8 (n : ℕ) : (apery n : ZMod 8) = (5 : ZMod 8) ^ n := by
  have hterm : ∀ k : ℕ, 1 ≤ k →
      ((n.choose k ^ 2 * (n + k).choose k ^ 2 : ℕ) : ZMod 8) =
        if (∃ m : ℕ, k = 2 ^ m) ∧ (((n + k) / (2 * k) : ℕ) : ZMod 2) = 1 then 4 else 0 := by
    intro k hk
    have hmul : n.choose k ^ 2 * (n + k).choose k ^ 2 =
        4 * ((n + k).choose (2 * k) * (2 * k - 1).choose k) ^ 2 := by
      have h1 := choose_mul_add_choose n k
      have h2 := centralBinom_eq_two_mul hk
      calc n.choose k ^ 2 * (n + k).choose k ^ 2
          = (n.choose k * (n + k).choose k) ^ 2 := by ring
        _ = ((n + k).choose (2 * k) * (2 * k).choose k) ^ 2 := by rw [h1]
        _ = ((n + k).choose (2 * k) * (2 * (2 * k - 1).choose k)) ^ 2 := by rw [h2]
        _ = 4 * ((n + k).choose (2 * k) * (2 * k - 1).choose k) ^ 2 := by ring
    rw [hmul, four_mul_zmod8]
    push_cast
    rw [choose_two_mul_sub_one_mod2 k hk]
    by_cases hpow : ∃ m : ℕ, k = 2 ^ m
    · obtain ⟨m, hm⟩ := hpow
      have hpow' : ∃ m : ℕ, k = 2 ^ m := ⟨m, hm⟩
      simp only [hpow', ↓reduceIte, mul_one, true_and]
      have h2k : 2 * k = 2 ^ (m + 1) := by rw [hm, pow_succ']
      rw [h2k, choose_pow_two_mod2 (m + 1) (n + k)]
    · simp [hpow]
  have hsplit : (apery n : ZMod 8) =
      1 + ∑ k ∈ Finset.Icc 1 n, ((n.choose k ^ 2 * (n + k).choose k ^ 2 : ℕ) : ZMod 8) := by
    unfold apery
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, one_pow, mul_one, Nat.cast_add, Nat.cast_one, add_comm]
    congr 1
    rw [Nat.cast_sum]
    apply Finset.sum_bij (fun x _ => x + 1)
    · intro x hx; rw [Finset.mem_range] at hx; rw [Finset.mem_Icc]; omega
    · intro x1 _ x2 _ h; omega
    · intro k hk; rw [Finset.mem_Icc] at hk; exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro x _; rfl
  rw [hsplit]
  have hsum_eq :
      ∑ k ∈ Finset.Icc 1 n, ((n.choose k ^ 2 * (n + k).choose k ^ 2 : ℕ) : ZMod 8) =
      ∑ m ∈ Finset.range (n + 1),
        if (((n + 2 ^ m) / 2 ^ (m + 1) : ℕ) : ZMod 2) = 1 then (4 : ZMod 8) else 0 := by
    have h1 :
        ∑ k ∈ Finset.Icc 1 n, ((n.choose k ^ 2 * (n + k).choose k ^ 2 : ℕ) : ZMod 8) =
        ∑ k ∈ (Finset.Icc 1 n).filter (fun k => ∃ m : ℕ, k = 2 ^ m),
          if (((n + k) / (2 * k) : ℕ) : ZMod 2) = 1 then (4 : ZMod 8) else 0 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [hterm k hk1]
      by_cases hp : ∃ m : ℕ, k = 2 ^ m <;> simp [hp]
    rw [h1]
    have h2 :
        ∑ m ∈ Finset.range (n + 1),
          (if (((n + 2 ^ m) / 2 ^ (m + 1) : ℕ) : ZMod 2) = 1 then (4 : ZMod 8) else 0) =
        ∑ m ∈ (Finset.range (n + 1)).filter (fun m => 2 ^ m ≤ n),
          (if (((n + 2 ^ m) / 2 ^ (m + 1) : ℕ) : ZMod 2) = 1 then (4 : ZMod 8) else 0) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro m hm hnot
      simp only [Finset.mem_filter, hm, true_and, not_le] at hnot
      have hlt : n + 2 ^ m < 2 ^ (m + 1) := by rw [pow_succ']; omega
      rw [Nat.div_eq_of_lt hlt]
      simp
    rw [h2]
    apply Finset.sum_bij (fun k _ => Nat.log 2 k)
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      obtain ⟨⟨hk1, hkn⟩, m, rfl⟩ := hk
      have hlog : Nat.log 2 (2 ^ m) = m := Nat.log_pow (by decide) m
      rw [hlog, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, hkn⟩
      have hmlt : m < 2 ^ m := Nat.lt_two_pow_self
      omega
    · intro k1 hk1 k2 hk2 heq
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk1 hk2
      obtain ⟨_, m1, rfl⟩ := hk1
      obtain ⟨_, m2, rfl⟩ := hk2
      rw [Nat.log_pow (by decide), Nat.log_pow (by decide)] at heq
      rw [heq]
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      refine ⟨2 ^ m, ?_, Nat.log_pow (by decide) m⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨Nat.one_le_two_pow, hm.2⟩, m, rfl⟩
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      obtain ⟨_, m, rfl⟩ := hk
      rw [Nat.log_pow (by decide), pow_succ']
  rw [hsum_eq]
  have hcast4 : ∀ (s : Finset ℕ) (f : ℕ → ZMod 2),
      (∑ m ∈ s, if f m = 1 then (4 : ZMod 8) else 0) =
      if (∑ m ∈ s, f m) = 1 then (4 : ZMod 8) else 0 := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
      have haux : ∀ x y : ZMod 2,
          (if x = 1 then (4 : ZMod 8) else 0) + (if y = 1 then 4 else 0) =
            if x + y = 1 then 4 else 0 := by decide
      exact haux (f a) (∑ m ∈ s, f m)
  rw [hcast4]
  have htel :
      (∑ m ∈ Finset.range (n + 1), (((n + 2 ^ m) / 2 ^ (m + 1) : ℕ) : ZMod 2)) = (n : ZMod 2) := by
    have hstep : ∀ m : ℕ,
        (((n + 2 ^ m) / 2 ^ (m + 1) : ℕ) : ZMod 2) =
          ((n / 2 ^ (m + 1) : ℕ) : ZMod 2) - ((n / 2 ^ m : ℕ) : ZMod 2) := by
      intro m
      have hdiv : (n + 2 ^ m) / 2 ^ (m + 1) = (n / 2 ^ m + 1) / 2 := by
        rw [pow_succ, ← Nat.div_div_eq_div_mul, Nat.add_div_right _ (by positivity)]
      have hdiv2 : n / 2 ^ (m + 1) = (n / 2 ^ m) / 2 := by
        rw [pow_succ, ← Nat.div_div_eq_div_mul]
      rw [hdiv, hdiv2]
      set q := n / 2 ^ m
      rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
      · have hq1 : (q + 1) / 2 = q / 2 := by omega
        have hqz : (q : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff q 2).mpr (Nat.dvd_of_mod_eq_zero h0)
        rw [hq1, hqz, sub_zero]
      · have hq1 : (q + 1) / 2 = q / 2 + 1 := by omega
        have hqz : (q : ZMod 2) = 1 := by
          have := ZMod.natCast_mod q 2
          rw [← this, h1]; simp
        rw [hq1, hqz]
        push_cast
        have hsub : ∀ x : ZMod 2, x + 1 = x - 1 := by decide
        exact hsub _
    simp_rw [hstep]
    rw [Finset.sum_range_sub (fun m => ((n / 2 ^ m : ℕ) : ZMod 2)) (n + 1)]
    have hlt : n < 2 ^ (n + 1) := lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by decide) (by omega))
    rw [Nat.div_eq_of_lt hlt, pow_zero, Nat.div_one]
    simp only [Nat.cast_zero, zero_sub]
    have hneg : ∀ x : ZMod 2, -x = x := by decide
    exact hneg _
  rw [htel]
  have h5pow : (5 : ZMod 8) ^ n = if (n : ZMod 2) = 1 then 5 else 1 := by
    have h5sq : (5 : ZMod 8) ^ 2 = 1 := by decide
    have hmod : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
    conv_lhs => rw [hmod, pow_add, pow_mul, h5sq, one_pow, one_mul]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · have hnz : (n : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff n 2).mpr (Nat.dvd_of_mod_eq_zero h0)
      rw [h0, hnz]; decide
    · have hnz : (n : ZMod 2) = 1 := by
        have := ZMod.natCast_mod n 2
        rw [← this, h1]; simp
      rw [h1, hnz]; decide
  rw [h5pow]
  have haux : ∀ x : ZMod 2,
      (1 : ZMod 8) + (if x = 1 then 4 else 0) = if x = 1 then 5 else 1 := by decide
  exact haux (n : ZMod 2)

lemma apery_mod24 (n : ℕ) : (apery n : ZMod 24) = (5 : ZMod 24) ^ n := by
  have h3 : 3 ∣ (apery n : ℤ) - (5 : ℤ) ^ n := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    push_cast
    rw [apery_mod3, sub_self]
  have h8 : 8 ∣ (apery n : ℤ) - (5 : ℤ) ^ n := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp
    push_cast
    rw [apery_mod8, sub_self]
  have h24 : (24 : ℤ) ∣ (apery n : ℤ) - (5 : ℤ) ^ n := by
    have hcop : IsCoprime (3 : ℤ) 8 := by decide
    simpa [show (3 : ℤ) * 8 = 24 by norm_num] using hcop.mul_dvd h3 h8
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 24).mpr h24
  push_cast at hz
  exact sub_eq_zero.mp hz

lemma apery'_mod10 (n : ℕ) : (apery' n : ZMod 10) = (3 : ZMod 10) ^ n := by
  have h2 : 2 ∣ (apery' n : ℤ) - (3 : ℤ) ^ n := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    push_cast
    rw [apery'_mod2, sub_self]
  have h5 : 5 ∣ (apery' n : ℤ) - (3 : ℤ) ^ n := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
    push_cast
    rw [apery'_mod5, sub_self]
  have h10 : (10 : ℤ) ∣ (apery' n : ℤ) - (3 : ℤ) ^ n := by
    have hcop : IsCoprime (2 : ℤ) 5 := by decide
    simpa [show (2 : ℤ) * 5 = 10 by norm_num] using hcop.mul_dvd h2 h5
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 10).mpr h10
  push_cast at hz
  exact sub_eq_zero.mp hz

end OMA.P_oeis_a228143_R1_H2

theorem OMA.solution : OMA.R_oeis_a228143_R1.H2 := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 24).mp
    push_cast
    rw [OMA.P_oeis_a228143_R1_H2.apery_mod24 (k + 1), OMA.P_oeis_a228143_R1_H2.apery_mod24 k, pow_succ']
    ring
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 10).mp
    push_cast
    rw [OMA.P_oeis_a228143_R1_H2.apery'_mod10 (k + 1), OMA.P_oeis_a228143_R1_H2.apery'_mod10 k, pow_succ']
    ring

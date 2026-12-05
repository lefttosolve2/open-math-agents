import OMAReductions.R_oeis_a113910_R1

/-!
Integer ratios and lesser twin primes.

Uses the Lucas recurrence and necklace identity from the merged
reduction oeis-a113910.R1 by classicluna, under Apache-2.0.

The finite certificate is separated from the proof using Good.
The unbounded argument uses growth estimates and signed Lucas sums.
-/

open OMA.S_oeis_a113910
open OMA.R_oeis_a113910_R1
open Finset
open scoped BigOperators

namespace A113910Aux

private def L (n : ℕ) : ℤ :=
  lucas n

private lemma lrec (n : ℕ) :
    L (n + 2) = L n + L (n + 1) := by
  unfold L
  exact_mod_cast lucas_add_two n

private lemma lnonneg (n : ℕ) : 0 ≤ L n := by
  unfold L
  positivity

private lemma lmono_step (n : ℕ) (hn : 1 ≤ n) :
    L n ≤ L (n + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 :=
    ⟨n - 1, by omega⟩
  unfold L
  exact_mod_cast lucas_le_succ k

private lemma lmono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    L a ≤ L b := by
  have haux : ∀ t : ℕ, L a ≤ L (a + t) := by
    intro t
    induction t with
    | zero =>
        exact le_rfl
    | succ t ih =>
        exact ih.trans (lmono_step (a + t) (by omega))
  have he : a + (b - a) = b := by omega
  simpa only [he] using haux (b - a)

private lemma lpos (n : ℕ) (hn : 1 ≤ n) : 0 < L n := by
  have h := lmono (a := 1) (b := n) (by omega) hn
  have h1 : L 1 = 1 := by decide
  omega

private lemma lstrict_step (n : ℕ) (hn : 2 ≤ n) :
    L n < L (n + 1) := by
  have h := lrec (n - 1)
  rw [show n - 1 + 2 = n + 1 by omega,
    show n - 1 + 1 = n by omega] at h
  have hp := lpos (n - 1) (by omega)
  omega

private lemma lupper_step (n : ℕ) (hn : 2 ≤ n) :
    L (n + 1) ≤ 2 * L n := by
  have h := lrec (n - 1)
  rw [show n - 1 + 2 = n + 1 by omega,
    show n - 1 + 1 = n by omega] at h
  have hm := lmono (a := n - 1) (b := n) (by omega) (by omega)
  omega

private lemma llower_two (n : ℕ) (hn : 3 ≤ n) :
    5 * L n ≤ 2 * L (n + 2) := by
  have h := lrec (n - 1)
  rw [show n - 1 + 2 = n + 1 by omega,
    show n - 1 + 1 = n by omega] at h
  have hu := lupper_step (n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega] at hu
  have hr := lrec n
  omega

private def lucasIter : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, a, b => (a, b)
  | n + 1, a, b => lucasIter n b (a + b)

private lemma lucasIter_correct (n k : ℕ) :
    lucasIter n (lucas k) (lucas (k + 1)) =
      (lucas (k + n), lucas (k + n + 1)) := by
  induction n generalizing k with
  | zero =>
      simp [lucasIter]
  | succ n ih =>
      change
        lucasIter n (lucas (k + 1))
          (lucas k + lucas (k + 1)) =
          (lucas (k + (n + 1)), lucas (k + (n + 1) + 1))
      rw [← lucas_add_two k]
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        using ih (k + 1)

private def fastLucas (n : ℕ) : ℕ :=
  (lucasIter n 2 1).1

private lemma fastLucas_correct (n : ℕ) :
    fastLucas n = lucas n := by
  have h := congrArg Prod.fst (lucasIter_correct n 0)
  change
    (lucasIter n (lucas 0) (lucas (0 + 1))).1 =
      lucas (0 + n) at h
  have hz : lucas 0 = 2 := by decide
  have ho : lucas (0 + 1) = 1 := by decide
  rw [hz, ho, Nat.zero_add] at h
  exact h

set_option maxHeartbeats 1000000 in
private lemma lucas_growth (k : ℕ) (hk : 16 ≤ k) :
    8 * (2 * (k : ℤ) + 3) * L (k + 3) <
      L (2 * k + 1) := by
  have hbase :
      8 * (2 * (16 : ℤ) + 3) * L (16 + 3) <
        L (2 * 16 + 1) := by
    simp only [L, ← fastLucas_correct]
    decide +kernel
  induction k with
  | zero =>
      omega
  | succ j ih =>
      by_cases hj : 16 ≤ j
      · have hprev := ih hj
        have hs := llower_two (2 * j + 1) (by omega)
        rw [show 2 * j + 1 + 2 =
          2 * (j + 1) + 1 by omega] at hs
        have hu := lupper_step (j + 3) (by omega)
        have hu' : L (j + 1 + 3) ≤ 2 * L (j + 3) := by
          simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
            using hu
        have hc : (0 : ℤ) ≤
            8 * (2 * ((j : ℤ) + 1) + 3) := by
          positivity
        have hm := mul_le_mul_of_nonneg_left hu' hc
        have hc' : (32 : ℤ) * (2 * (j : ℤ) + 5) ≤
            40 * (2 * (j : ℤ) + 3) := by
          omega
        have hm' :=
          mul_le_mul_of_nonneg_right hc' (lnonneg (j + 3))
        change
          8 * (2 * ((j + 1 : ℕ) : ℤ) + 3) * L (j + 1 + 3) <
            L (2 * (j + 1) + 1)
        push_cast
        nlinarith only [hprev, hs, hm, hm']
      · have he : j + 1 = 16 := by omega
        change
          8 * (2 * ((j + 1 : ℕ) : ℤ) + 3) * L (j + 1 + 3) <
            L (2 * (j + 1) + 1)
        rw [he]
        exact hbase

private def C (n d : ℕ) : ℤ :=
  if d ∈ n.properDivisors then
    ArithmeticFunction.moebius (n / d)
  else 0

private def S (n : ℕ) : ℤ :=
  ∑ d ∈ n.properDivisors,
    (ArithmeticFunction.moebius (n / d) : ℤ) * L d

private def pref (c : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ d ∈ Finset.range k, c d * L d

private lemma pref_zero (c : ℕ → ℤ) : pref c 0 = 0 := by
  simp [pref]

private lemma pref_succ (c : ℕ → ℤ) (k : ℕ) :
    pref c (k + 1) = pref c k + c k * L k := by
  simp [pref, Finset.sum_range_succ]

private lemma coeff_zero (n : ℕ) : C n 0 = 0 := by
  have hnot : 0 ∉ n.properDivisors := by
    intro h
    obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp h
    obtain ⟨t, ht⟩ := hdvd
    omega
  simp [C, hnot]

private lemma coeff_abs (n d : ℕ) : |C n d| ≤ 1 := by
  unfold C
  split
  · exact ArithmeticFunction.abs_moebius_le_one
  · norm_num

private lemma proper_quotient {n d : ℕ}
    (hd : d ∈ n.properDivisors) : 2 ≤ n / d := by
  obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
  have hm := Nat.mul_div_cancel' hdvd
  have hpos : 0 < n / d := by
    rcases Nat.eq_zero_or_pos (n / d) with hz | hp
    · have he := hm
      rw [hz, Nat.mul_zero] at he
      omega
    · exact hp
  have hne : n / d ≠ 1 := by
    intro he
    have hh := hm
    rw [he, Nat.mul_one] at hh
    omega
  have hone : 1 ≤ n / d :=
    Nat.succ_le_of_lt hpos
  have hlt' : 1 < n / d :=
    lt_of_le_of_ne hone (Ne.symm hne)
  exact Nat.succ_le_of_lt hlt'

private lemma proper_half {n d : ℕ}
    (hd : d ∈ n.properDivisors) : d ≤ n / 2 := by
  have h := Nat.mul_le_mul_left d (proper_quotient hd)
  rw [Nat.mul_div_cancel' (Nat.mem_properDivisors.mp hd).1] at h
  exact (Nat.le_div_iff_mul_le (by decide : 0 < (2 : ℕ))).2 h

private lemma proper_third {n d : ℕ}
    (hd : d ∈ n.properDivisors) (hne : d ≠ n / 2) :
    d ≤ n / 3 := by
  have hv := Nat.mem_properDivisors.mp hd
  have hq := proper_quotient hd
  have hmul := Nat.mul_div_cancel' hv.1
  have hqne : n / d ≠ 2 := by
    intro he
    have hh := hmul
    rw [he] at hh
    omega
  have hq' : 3 ≤ n / d :=
    Nat.succ_le_of_lt (lt_of_le_of_ne hq (Ne.symm hqne))
  have h := Nat.mul_le_mul_left d hq'
  rw [hmul] at h
  exact (Nat.le_div_iff_mul_le (by decide : 0 < (3 : ℕ))).2 h

private lemma S_eq_pref {n k : ℕ} (hk : n / 2 < k) :
    S n = pref (C n) k := by
  unfold S pref
  calc
    (∑ d ∈ n.properDivisors,
      (ArithmeticFunction.moebius (n / d) : ℤ) * L d) =
        ∑ d ∈ n.properDivisors, C n d * L d := by
          apply Finset.sum_congr rfl
          intro d hd
          simp [C, hd]
    _ = ∑ d ∈ Finset.range k, C n d * L d := by
          apply Finset.sum_subset
          · intro d hd
            exact Finset.mem_range.mpr
              (lt_of_le_of_lt (proper_half hd) hk)
          · intro d _ hd
            simp [C, hd]

private lemma pref_bound (c : ℕ → ℤ) (A : ℤ)
    (hzero : c 0 = 0) (hc : ∀ d, |c d| ≤ A) (m : ℕ) :
    |pref c (m + 1)| ≤ A * (L (m + 2) - 3) := by
  induction m with
  | zero =>
      simp [pref, hzero, show L 2 = 3 by decide]
  | succ m ih =>
      rw [pref_succ c (m + 1)]
      have ht : |c (m + 1) * L (m + 1)| ≤ A * L (m + 1) := by
        rw [abs_mul, abs_of_nonneg (lnonneg _)]
        exact mul_le_mul_of_nonneg_right (hc _) (lnonneg _)
      calc
        |pref c (m + 1) + c (m + 1) * L (m + 1)| ≤
            |pref c (m + 1)| + |c (m + 1) * L (m + 1)| :=
          abs_add_le _ _
        _ ≤ A * (L (m + 2) - 3) + A * L (m + 1) :=
          add_le_add ih ht
        _ = A * (L ((m + 1) + 2) - 3) := by
          rw [lrec (m + 1)]
          ring

private lemma coeff_pref_bound (n m : ℕ) :
    |pref (C n) (m + 1)| ≤ L (m + 2) - 3 := by
  simpa only [one_mul] using
    pref_bound (C n) 1 (coeff_zero n) (coeff_abs n) m

private lemma S_bound (n m : ℕ) (hm : n / 2 ≤ m) :
    |S n| ≤ L (m + 2) - 3 := by
  rw [S_eq_pref (n := n) (k := m + 1) (by omega)]
  exact coeff_pref_bound n m

private lemma neck_formula (n : ℕ) (hn : 0 < n) :
    neck n = ((L n : ℚ) + (S n : ℚ)) / (n : ℚ) := by
  have hnot : n ∉ n.properDivisors := by
    simp [Nat.mem_properDivisors]
  have hsum :
      (∑ d ∈ n.divisors,
        (ArithmeticFunction.moebius (n / d) : ℤ) *
          (lucas d : ℤ)) = L n + S n := by
    rw [← Nat.insert_self_properDivisors hn.ne',
      Finset.sum_insert hnot,
      Nat.div_self hn, ArithmeticFunction.moebius_apply_one,
      one_mul] <;> rfl
  rw [neck_eq, hsum, Int.cast_add]

set_option maxHeartbeats 2000000 in
private lemma large_gap (i : ℕ) (hi : 32 ≤ i) :
    |(S i : ℚ) - (S (i + 2) : ℚ)| <
      neck (i + 2) - neck i := by
  let k := i / 2
  have hk : 16 ≤ k := by
    dsimp [k]
    omega
  have hiL : 2 * k + 1 ≤ i + 1 := by
    dsimp [k]
    omega
  have hiU : i ≤ 2 * k + 1 := by
    dsimp [k]
    omega
  have hg := lucas_growth k hk
  have hm := lmono (a := 2 * k + 1) (b := i + 1)
    (by omega) hiL
  have hcoef : (8 : ℤ) * ((i : ℤ) + 2) ≤
      8 * (2 * (k : ℤ) + 3) := by
    omega
  have hcoef' :=
    mul_le_mul_of_nonneg_right hcoef (lnonneg (k + 3))
  have hbigZ : 8 * ((i : ℤ) + 2) * L (k + 3) <
      L (i + 1) :=
    lt_of_le_of_lt hcoef' (lt_of_lt_of_le hg hm)
  have hindex : k + 1 + 2 = k + 3 := by omega
  have hS1 : |S i| ≤ L (k + 3) := by
    have h := S_bound i (k + 1) (by dsimp [k]; omega)
    rw [hindex] at h
    exact le_trans h (by omega)
  have hS2 : |S (i + 2)| ≤ L (k + 3) := by
    have h := S_bound (i + 2) (k + 1) (by dsimp [k]; omega)
    rw [hindex] at h
    exact le_trans h (by omega)
  let x : ℚ := i
  let b : ℚ := (L (k + 3) : ℚ)
  let u : ℚ := (L i : ℚ)
  let v : ℚ := (L (i + 1) : ℚ)
  let a : ℚ := (S i : ℚ)
  let c : ℚ := (S (i + 2) : ℚ)
  let D : ℚ := neck (i + 2) - neck i
  have hx : 32 ≤ x := by
    dsimp only [x]
    exact_mod_cast hi
  have hb : 0 ≤ b := by
    dsimp only [b]
    exact_mod_cast lnonneg (k + 3)
  have hv : 0 ≤ v := by
    dsimp only [v]
    exact_mod_cast lnonneg (i + 1)
  have huv : u ≤ v := by
    dsimp only [u, v]
    exact_mod_cast lmono_step i (by omega)
  have hbig : 8 * (x + 2) * b < v := by
    dsimp only [x, b, v]
    exact_mod_cast hbigZ
  have ha : -b ≤ a ∧ a ≤ b := by
    constructor
    · dsimp only [a, b]
      exact_mod_cast (abs_le.mp hS1).1
    · dsimp only [a, b]
      exact_mod_cast (abs_le.mp hS1).2
  have hc : -b ≤ c ∧ c ≤ b := by
    constructor
    · dsimp only [c, b]
      exact_mod_cast (abs_le.mp hS2).1
    · dsimp only [c, b]
      exact_mod_cast (abs_le.mp hS2).2
  have hDE : D * x * (x + 2) =
      x * v - 2 * u + x * c - (x + 2) * a := by
    dsimp only [D, x, u, v, a, c]
    rw [neck_formula (i + 2) (by omega),
      neck_formula i (by omega)]
    push_cast
    have hr : (L (i + 2) : ℚ) =
        (L i : ℚ) + (L (i + 1) : ℚ) := by
      exact_mod_cast lrec i
    rw [hr]
    have hi0 : (i : ℚ) ≠ 0 := by
      exact_mod_cast (show i ≠ 0 by omega)
    have hi2 : (i : ℚ) + 2 ≠ 0 := by positivity
    field_simp [hi0, hi2] <;> ring
  have hA : (x / 2) * v ≤ x * v - 2 * u := by
    have h :=
      mul_nonneg (show 0 ≤ x / 2 - 2 by linarith only [hx]) hv
    nlinarith only [h, huv]
  have hB : 4 * x * (x + 2) * b < (x / 2) * v := by
    have h := mul_lt_mul_of_pos_left hbig
      (show 0 < x / 2 by linarith only [hx])
    nlinarith only [h]
  have hC : (2 * x + 2) * b ≤ 2 * x * (x + 2) * b := by
    have hcoef : 2 * x + 2 ≤ 2 * x * (x + 2) := by
      nlinarith only [hx, sq_nonneg x]
    have h := mul_le_mul_of_nonneg_right hcoef hb
    nlinarith only [h]
  have hx0 : 0 ≤ x := by linarith only [hx]
  have hx2 : 0 ≤ x + 2 := by linarith only [hx]
  have hC1 := mul_le_mul_of_nonneg_left hc.1 hx0
  have hA2 := mul_le_mul_of_nonneg_left ha.2 hx2
  have hmul : (2 * b) * (x * (x + 2)) <
      D * (x * (x + 2)) := by
    nlinarith only [hDE, hA, hB, hC, hC1, hA2]
  have hD : 2 * b < D := by
    by_contra! hle
    have hnonneg : 0 ≤ x * (x + 2) :=
      mul_nonneg hx0 hx2
    have hbad := mul_le_mul_of_nonneg_right hle hnonneg
    exact (not_lt_of_ge hbad) hmul
  have hdiff : |a - c| ≤ 2 * b := by
    apply abs_le.mpr
    constructor
    · linarith only [ha.1, hc.2]
    · linarith only [ha.2, hc.1]
  exact lt_of_le_of_lt hdiff hD

set_option maxHeartbeats 1000000 in
private lemma good_S_eq (i : ℕ) (hi : 32 ≤ i) (hg : Good i) :
    S i = S (i + 2) := by
  obtain ⟨_, hd, z, hz⟩ := hg
  have hgap := large_gap i hi
  have hDpos : 0 < neck (i + 2) - neck i :=
    lt_of_le_of_lt (abs_nonneg _) hgap
  have hbounds := abs_lt.mp hgap
  unfold ratio at hz
  have hr : (z : ℚ) * (neck (i + 2) - neck i) =
      (lucas (i + 1) : ℚ) - 2 * neck (i + 2) :=
    ((div_eq_iff hd).mp hz).symm
  have hi0 : (i : ℚ) ≠ 0 := by
    exact_mod_cast (show i ≠ 0 by omega)
  have hi2 : (i : ℚ) + 2 ≠ 0 := by positivity
  have hN1 : (i : ℚ) * neck i =
      (L i : ℚ) + (S i : ℚ) := by
    rw [neck_formula i (by omega)]
    field_simp [hi0]
  have hN2 : ((i : ℚ) + 2) * neck (i + 2) =
      (L (i + 2) : ℚ) + (S (i + 2) : ℚ) := by
    rw [neck_formula (i + 2) (by omega)]
    push_cast
    field_simp [hi2]
  have hrec : (L (i + 2) : ℚ) =
      (L i : ℚ) + (L (i + 1) : ℚ) := by
    exact_mod_cast lrec i
  have hcast : (L (i + 1) : ℚ) = (lucas (i + 1) : ℚ) := by
    simp [L]
  rw [← hcast] at hr
  have he :
      ((z - (i : ℤ) : ℤ) : ℚ) *
        (neck (i + 2) - neck i) =
          (S i : ℚ) - (S (i + 2) : ℚ) := by
    push_cast
    nlinarith only [hr, hN1, hN2, hrec]
  have hzero : z - (i : ℤ) = 0 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hneg | hpos
    · have hq : ((z - (i : ℤ) : ℤ) : ℚ) ≤ -1 := by
        exact_mod_cast (show z - (i : ℤ) ≤ -1 by omega)
      have hmul := mul_le_mul_of_nonneg_right hq hDpos.le
      nlinarith only [hmul, he, hbounds.1]
    · have hq : (1 : ℚ) ≤ ((z - (i : ℤ) : ℤ) : ℚ) := by
        exact_mod_cast (show 1 ≤ z - (i : ℤ) by omega)
      have hmul := mul_le_mul_of_nonneg_right hq hDpos.le
      nlinarith only [hmul, he, hbounds.2]
  have hs : (S i : ℚ) - (S (i + 2) : ℚ) = 0 := by
    simpa only [hzero, Int.cast_zero, zero_mul] using he.symm
  exact_mod_cast (sub_eq_zero.mp hs)

private lemma even_S (k m : ℕ)
    (hk : 3 ≤ k) (hm : (2 * k) / 3 ≤ m) (hmk : m < k) :
    S (2 * k) = -L k + pref (C (2 * k)) (m + 1) := by
  have hhalf : (2 * k) / 2 = k := by omega
  have hmem : k ∈ (2 * k).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨⟨2, by omega⟩, by omega⟩
  have htop : C (2 * k) k = -1 := by
    have hdiv : 2 * k / k = 2 :=
      Nat.mul_div_cancel 2 (by omega)
    simp [C, hmem, hdiv,
      ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 2)]
  have hsub : insert k (Finset.range (m + 1)) ⊆
      Finset.range (k + 1) := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_range] at hd ⊢
    omega
  have hsum :
      (∑ d ∈ insert k (Finset.range (m + 1)),
        C (2 * k) d * L d) =
          pref (C (2 * k)) (k + 1) := by
    unfold pref
    apply Finset.sum_subset hsub
    intro d _ hd
    have hnot : d ≠ k ∧ ¬ d < m + 1 := by
      simpa only [Finset.mem_insert, Finset.mem_range, not_or] using hd
    by_cases hp : d ∈ (2 * k).properDivisors
    · have hne : d ≠ (2 * k) / 2 := by
        simpa only [hhalf] using hnot.1
      have hthird := proper_third hp hne
      omega
    · simp [C, hp]
  have hnotk : k ∉ Finset.range (m + 1) := by
    simp only [Finset.mem_range]
    omega
  rw [S_eq_pref (n := 2 * k) (k := k + 1) (by omega),
    ← hsum, Finset.sum_insert hnotk, htop, neg_one_mul] <;> rfl

private lemma even_S_ne (k : ℕ) (hk : 16 ≤ k) :
    S (2 * k) ≠ S (2 * (k + 1)) := by
  let m := (2 * k + 2) / 3
  have hm : m + 4 ≤ k - 1 := by
    dsimp [m]
    omega
  have h1 := even_S k m (by omega)
    (by dsimp [m]; omega) (by omega)
  have h2 := even_S (k + 1) m (by omega)
    (by dsimp [m]; omega) (by omega)
  have hb1 := abs_le.mp (coeff_pref_bound (2 * k) m)
  have hb2 := abs_le.mp (coeff_pref_bound (2 * (k + 1)) m)
  have hr := lrec (k - 1)
  rw [show k - 1 + 2 = k + 1 by omega,
    show k - 1 + 1 = k by omega] at hr
  have hmono := lmono (a := m + 4) (b := k - 1)
    (by omega) hm
  have hstep := lmono_step (m + 2) (by omega)
  have hrec := lrec (m + 2)
  have hbig : 2 * L (m + 2) ≤ L (k - 1) := by
    linarith only [hmono, hstep, hrec]
  intro he
  linarith only [h1, h2, hb1.1, hb2.2, hr, hbig, he]

private def diff (n d : ℕ) : ℤ :=
  C n d - C (n + 2) d

private lemma pref_diff (n k : ℕ) :
    pref (diff n) k = pref (C n) k - pref (C (n + 2)) k := by
  simp only [pref, diff, sub_mul, Finset.sum_sub_distrib]

private lemma disjoint_proper {n d : ℕ} (hd : 3 ≤ d)
    (h1 : d ∈ n.properDivisors)
    (h2 : d ∈ (n + 2).properDivisors) : False := by
  have h := Nat.dvd_sub
    (Nat.mem_properDivisors.mp h2).1
    (Nat.mem_properDivisors.mp h1).1
  have he : n + 2 - n = 2 := by omega
  rw [he] at h
  have hle := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) h
  omega

private lemma diff_abs_two (n d : ℕ) : |diff n d| ≤ 2 := by
  have h1 := abs_le.mp (coeff_abs n d)
  have h2 := abs_le.mp (coeff_abs (n + 2) d)
  unfold diff
  apply abs_le.mpr
  constructor <;> omega

private lemma diff_abs_one (n d : ℕ) (hd : 3 ≤ d) :
    |diff n d| ≤ 1 := by
  by_cases h1 : d ∈ n.properDivisors
  · have h2 : d ∉ (n + 2).properDivisors :=
      fun h => disjoint_proper hd h1 h
    have hz : C (n + 2) d = 0 := by simp [C, h2]
    simpa [diff, hz] using coeff_abs n d
  · have hz : C n d = 0 := by simp [C, h1]
    simpa [diff, hz] using coeff_abs (n + 2) d

private lemma odd_coeff_even_zero (n j : ℕ)
    (hn : n % 2 = 1) : C n (2 * j) = 0 := by
  by_cases hd : 2 * j ∈ n.properDivisors
  · have hv : 2 ∣ n :=
      dvd_trans ⟨j, rfl⟩ (Nat.mem_properDivisors.mp hd).1
    obtain ⟨t, ht⟩ := hv
    omega
  · simp [C, hd]

private lemma odd_diff_even_zero (n j : ℕ)
    (hn : n % 2 = 1) : diff n (2 * j) = 0 := by
  unfold diff
  rw [odd_coeff_even_zero n j hn,
    odd_coeff_even_zero (n + 2) j (by omega), sub_self]

private lemma odd_pref_step (c : ℕ → ℤ)
    (he : ∀ j, c (2 * j) = 0) (k : ℕ) :
    pref c (2 * (k + 1) + 1) =
      pref c (2 * k + 1) + c (2 * k + 1) * L (2 * k + 1) := by
  calc
    pref c (2 * (k + 1) + 1) =
        pref c ((2 * k + 1) + 1 + 1) := by
          congr 1 <;> omega
    _ = _ := by
      rw [pref_succ c (2 * k + 1 + 1),
        pref_succ c (2 * k + 1)]
      have hz : c (2 * k + 1 + 1) = 0 := by
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
        exact he (k + 1)
      simp [hz]

private lemma odd_pref_bound (c : ℕ → ℤ)
    (he : ∀ j, c (2 * j) = 0)
    (h1 : |c 1| ≤ 2)
    (hc : ∀ d, 3 ≤ d → |c d| ≤ 1)
    (k : ℕ) (hk : 1 ≤ k) :
    |pref c (2 * k + 1)| ≤ L (2 * k) := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 1 :=
    ⟨k - 1, by omega⟩
  clear hk
  induction j with
  | zero =>
      change |pref c 3| ≤ L 2
      have hz : c 0 = 0 := by simpa using he 0
      have ht : c 2 = 0 := by simpa using he 1
      rw [pref_succ c 2, pref_succ c 1, pref_succ c 0]
      simp only [pref_zero, hz, ht, zero_mul, zero_add, add_zero,
        show L 1 = 1 by decide, mul_one, show L 2 = 3 by decide]
      omega
  | succ j ih =>
      change
        |pref c (2 * ((j + 1) + 1) + 1)| ≤
          L (2 * ((j + 1) + 1))
      rw [odd_pref_step c he (j + 1)]
      have ht :
          |c (2 * (j + 1) + 1) * L (2 * (j + 1) + 1)| ≤
            L (2 * (j + 1) + 1) := by
        rw [abs_mul, abs_of_nonneg (lnonneg _)]
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right
            (hc (2 * (j + 1) + 1) (by omega))
            (lnonneg (2 * (j + 1) + 1))
      calc
        |pref c (2 * (j + 1) + 1) +
            c (2 * (j + 1) + 1) * L (2 * (j + 1) + 1)| ≤
              |pref c (2 * (j + 1) + 1)| +
              |c (2 * (j + 1) + 1) * L (2 * (j + 1) + 1)| :=
          abs_add_le _ _
        _ ≤ L (2 * (j + 1)) + L (2 * (j + 1) + 1) :=
          add_le_add ih ht
        _ = L (2 * ((j + 1) + 1)) := by
          rw [← lrec (2 * (j + 1))]
          congr 1 <;> omega

private lemma odd_pref_vanish (c : ℕ → ℤ)
    (he : ∀ j, c (2 * j) = 0)
    (h1 : |c 1| ≤ 2)
    (hc : ∀ d, 3 ≤ d → |c d| ≤ 1)
    (k : ℕ) :
    pref c (2 * k + 1) = 0 →
      ∀ d, 3 ≤ d → d < 2 * k + 1 → c d = 0 := by
  induction k with
  | zero =>
      intro hs d hd hlt
      omega
  | succ k ih =>
      intro hs d hd hlt
      by_cases hk : k = 0
      · omega
      · change pref c (2 * (k + 1) + 1) = 0 at hs
        rw [odd_pref_step c he k] at hs
        have hb := abs_le.mp
          (odd_pref_bound c he h1 hc k (by omega))
        have hcoeff := abs_le.mp (hc (2 * k + 1) (by omega))
        have hstrict := lstrict_step (2 * k) (by omega)
        have hz : c (2 * k + 1) = 0 := by
          have hcases : c (2 * k + 1) = -1 ∨
              c (2 * k + 1) = 0 ∨
                c (2 * k + 1) = 1 := by
            omega
          rcases hcases with h | h | h
          · rw [h, neg_one_mul] at hs
            linarith only [hs, hb.2, hstrict]
          · exact h
          · rw [h, one_mul] at hs
            linarith only [hs, hb.1, hstrict]
        have hprev : pref c (2 * k + 1) = 0 := by
          simpa only [hz, zero_mul, add_zero] using hs
        by_cases hsmall : d < 2 * k + 1
        · exact ih hprev d hd hsmall
        · have hcases : d = 2 * k + 1 ∨ d = 2 * (k + 1) := by
            omega
          rcases hcases with h | h
          · rw [h]
            exact hz
          · rw [h]
            exact he (k + 1)

private lemma composite_coeff {n : ℕ} (hn : 3 ≤ n)
    (ho : n % 2 = 1) (hp : ¬ n.Prime) :
    ∃ d, 3 ≤ d ∧ d ∈ n.properDivisors ∧ C n d = -1 := by
  obtain ⟨p, hprime, hpdiv⟩ :=
    Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  obtain ⟨d, hd⟩ := hpdiv
  have hptwo := hprime.two_le
  have hd2 : 2 ≤ d := by
    by_contra! h
    have hcases : d = 0 ∨ d = 1 := by omega
    rcases hcases with h | h
    · simp [h] at hd
      omega
    · have he : n = p := by simpa [h] using hd
      apply hp
      rw [he]
      exact hprime
  have hd3 : 3 ≤ d := by
    by_contra! h
    have he : d = 2 := by omega
    rw [he] at hd
    omega
  have hdlt : d < n := by
    have h := Nat.mul_le_mul_right d hptwo
    omega
  have hmem : d ∈ n.properDivisors := by
    apply Nat.mem_properDivisors.mpr
    refine ⟨⟨p, ?_⟩, hdlt⟩
    rw [hd]
    ring
  have hdiv : n / d = p := by
    rw [hd, Nat.mul_div_cancel p (by omega)]
  refine ⟨d, hd3, hmem, ?_⟩
  simp [C, hmem, hdiv, ArithmeticFunction.moebius_apply_prime hprime]

set_option maxHeartbeats 1000000 in
private lemma odd_S_eq_primes (i : ℕ) (hi : 3 ≤ i)
    (ho : i % 2 = 1) (hs : S i = S (i + 2)) :
    i.Prime ∧ (i + 2).Prime := by
  have hz : pref (diff i) (2 * (i + 2) + 1) = 0 := by
    rw [pref_diff,
      ← S_eq_pref (n := i) (k := 2 * (i + 2) + 1) (by omega),
      ← S_eq_pref (n := i + 2) (k := 2 * (i + 2) + 1) (by omega),
      hs, sub_self]
  have hv := odd_pref_vanish
    (diff i)
    (fun j => odd_diff_even_zero i j ho)
    (diff_abs_two i 1)
    (diff_abs_one i)
    (i + 2) hz
  constructor
  · by_contra hp
    obtain ⟨d, hd3, hmem, hC⟩ := composite_coeff hi ho hp
    have hdlt := (Nat.mem_properDivisors.mp hmem).2
    have hnot : d ∉ (i + 2).properDivisors :=
      fun h => disjoint_proper hd3 hmem h
    have hC0 : C (i + 2) d = 0 := by simp [C, hnot]
    have h := hv d hd3 (by omega)
    norm_num [diff, hC, hC0] at h
  · by_contra hp
    obtain ⟨d, hd3, hmem, hC⟩ :=
      composite_coeff (n := i + 2) (by omega) (by omega) hp
    have hdlt := (Nat.mem_properDivisors.mp hmem).2
    have hnot : d ∉ i.properDivisors :=
      fun h => disjoint_proper hd3 h hmem
    have hC0 : C i d = 0 := by simp [C, hnot]
    have h := hv d hd3 (by omega)
    norm_num [diff, hC, hC0] at h

private def fastNeck (n : ℕ) : ℚ :=
  ((∑ d ∈ n.divisors,
    (ArithmeticFunction.moebius (n / d) : ℤ) *
      (fastLucas d : ℤ) : ℤ) : ℚ) / (n : ℚ)

private lemma fastNeck_correct (n : ℕ) :
    neck n = fastNeck n := by
  rw [neck_eq]
  unfold fastNeck
  simp only [fastLucas_correct]

private def fastRatio (i : ℕ) : ℚ :=
  ((fastLucas (i + 1) : ℚ) - 2 * fastNeck (i + 2)) /
    (fastNeck (i + 2) - fastNeck i)

private lemma fastRatio_correct (i : ℕ) :
    ratio i = fastRatio i := by
  unfold ratio fastRatio
  simp only [fastLucas_correct, fastNeck_correct]

/-!
Closed finite certificate for the interval from 9 to 31.
The only integer ratios in this interval occur at 11, 17 and 29.
-/

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private lemma small_certificate (i : ℕ)
    (hi : 9 ≤ i) (hj : i < 32) :
    i = 11 ∨ i = 17 ∨ i = 29 ∨
      (fastRatio i).den ≠ 1 := by
  interval_cases i <;> decide +kernel

private lemma small_good (i : ℕ) (hi : 9 ≤ i) (hj : i < 32)
    (hg : Good i) : i.Prime ∧ (i + 2).Prime := by
  obtain ⟨_, _, z, hz⟩ := hg
  have hden : (fastRatio i).den = 1 := by
    rw [← fastRatio_correct, hz]
    exact Rat.den_intCast z
  rcases small_certificate i hi hj with h11 | h17 | h29 | hbad
  · subst i
    constructor <;> norm_num
  · subst i
    constructor <;> norm_num
  · subst i
    constructor <;> norm_num
  · exact False.elim (hbad hden)

theorem solve : OMA.R_oeis_a113910_R1.H2 := by
  intro i hi hg
  by_cases hsmall : i < 32
  · exact small_good i hi hsmall hg
  · have hlarge : 32 ≤ i := by omega
    have hs := good_S_eq i hlarge hg
    by_cases ho : i % 2 = 1
    · exact odd_S_eq_primes i (by omega) ho hs
    · let k := i / 2
      have hk : 16 ≤ k := by
        dsimp [k]
        omega
      have he : i = 2 * k := by
        dsimp [k]
        omega
      have he' : i + 2 = 2 * (k + 1) := by omega
      have hf : S (2 * k) = S (2 * (k + 1)) := by
        calc
          S (2 * k) = S i := congrArg S he.symm
          _ = S (i + 2) := hs
          _ = S (2 * (k + 1)) := congrArg S he'
      exact False.elim (even_S_ne k hk hf)

end A113910Aux

theorem OMA.solution : OMA.R_oeis_a113910_R1.H2 := by
  exact A113910Aux.solve

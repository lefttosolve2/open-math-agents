import OMAReductions.R_Erdos396_erdos_396_R2
import Mathlib

/-!
# Small-prime smooth progression bound for `Erdos396.erdos_396.R2.H1`

Choosing `M = (B.factorial) ^ (k + 2)` ensures every prime divisor of `M` is at most `B`,
and for every prime `p ≤ B` and `n = M * (t + 1) - 1`:
- each factor `n - i` (`0 ≤ i ≤ k`) has the same `p`-adic valuation as `i + 1`, so
  `(n.descFactorial (k + 1)).factorization p = ((k + 1).factorial).factorization p ≤ k + 1`;
- `p ^ j ∣ M * (t + 1)` for all `1 ≤ j ≤ k + 2`, forcing `n % p ^ j = p ^ j - 1` and hence at
  least `k + 2` carries in Kummer's theorem for `n.centralBinom`.
-/

private lemma kummer_carry_le_centralBinom {p n : ℕ} (hp : p.Prime) :
    ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card ≤
      n.centralBinom.factorization p := by
  have hchoose := Nat.factorization_choose' (p := p) (n := n) (k := n)
    (b := Nat.log p (n + n) + 1) hp (Nat.lt_succ_self _)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, hchoose]
  have hset : (Finset.Icc 1 (Nat.log p (n + n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) =
      (Finset.Ico 1 (Nat.log p (n + n) + 1)).filter (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, two_mul]
    omega
  rw [hset]

private lemma descFactorial_ne_zero_of_le {n m : ℕ} (h : m ≤ n) :
    n.descFactorial m ≠ 0 := by
  rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
  omega

private lemma factorization_descFactorial_eq_sum {n m : ℕ} (h : m ≤ n) (p : ℕ) :
    (n.descFactorial m).factorization p = ∑ i ∈ Finset.range m, (n - i).factorization p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ,
      Nat.factorization_mul (by omega) (descFactorial_ne_zero_of_le (by omega)),
      Finsupp.coe_add, Pi.add_apply, Finset.sum_range_succ, ih (by omega), add_comm]

private lemma factorization_factorial_eq_sum (m p : ℕ) :
    (m.factorial).factorization p = ∑ i ∈ Finset.range m, (i + 1).factorization p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ,
      Nat.factorization_mul (by omega) (Nat.factorial_ne_zero m),
      Finsupp.coe_add, Pi.add_apply, Finset.sum_range_succ, ih, add_comm]

private lemma factorization_eq_of_pow_dvd_add {a b p L : ℕ} (hp : p.Prime)
    (ha : a ≠ 0) (hb : 0 < b) (hbL : b < p ^ L) (hdvd : p ^ L ∣ a + b) :
    a.factorization p = b.factorization p := by
  have hnot_b : ¬ p ^ L ∣ b := fun h => (Nat.le_of_dvd hb h).not_gt hbL
  have hnot_a : ¬ p ^ L ∣ a := fun h => hnot_b ((Nat.dvd_add_right h).mp hdvd)
  have hiff : ∀ r : ℕ, r ≤ a.factorization p ↔ r ≤ b.factorization p := by
    intro r
    rw [← hp.pow_dvd_iff_le_factorization ha, ← hp.pow_dvd_iff_le_factorization hb.ne']
    by_cases hrL : r ≤ L
    · have hr : p ^ r ∣ a + b := (Nat.pow_dvd_pow p hrL).trans hdvd
      exact ⟨fun h => (Nat.dvd_add_right h).mp hr, fun h => (Nat.dvd_add_left h).mp hr⟩
    · have hLr : L ≤ r := by omega
      exact ⟨fun h => False.elim (hnot_a ((Nat.pow_dvd_pow p hLr).trans h)),
             fun h => False.elim (hnot_b ((Nat.pow_dvd_pow p hLr).trans h))⟩
  exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

private lemma mod_pred_of_dvd {q A : ℕ} (hq : 0 < q) (hA : 0 < A) (hdvd : q ∣ A) :
    (A - 1) % q = q - 1 := by
  obtain ⟨c, rfl⟩ := hdvd
  have hc : 0 < c := Nat.pos_of_mul_pos_left hA
  have heq : q * c - 1 = (q - 1) + q * (c - 1) := by
    have : q * c = q * (c - 1) + q := by
      conv_lhs => rw [← Nat.sub_add_cancel (Nat.succ_le_of_lt hc)]
      ring
    omega
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private lemma lt_two_pow_add_two (k : ℕ) : k + 1 < 2 ^ (k + 2) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ]
    omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2.H1 := by
  intro k B hB2 hkB
  let L := k + 2
  let M := (B.factorial) ^ L
  have hBfact2 : 2 ≤ B.factorial := by
    simpa using Nat.factorial_le hB2
  have hkM : k + 1 < M :=
    (lt_two_pow_add_two k).trans_le (Nat.pow_le_pow_left hBfact2 L)
  refine ⟨M, hkM, ?_, ?_⟩
  · intro p hp hdvd
    exact (Nat.Prime.dvd_factorial hp).mp (hp.dvd_of_dvd_pow hdvd)
  · intro t p hp hpB
    dsimp only
    let A := M * (t + 1)
    let n := A - 1
    change (n.descFactorial (k + 1)).factorization p ≤ n.centralBinom.factorization p
    have hp_dvd_Bfact : p ∣ B.factorial := (Nat.Prime.dvd_factorial hp).mpr hpB
    have hpL_dvd_M : p ^ L ∣ M := pow_dvd_pow_of_dvd hp_dvd_Bfact L
    have hpL_dvd_A : p ^ L ∣ A := dvd_mul_of_dvd_left hpL_dvd_M (t + 1)
    have hk_lt_pL : k + 1 < p ^ L :=
      (lt_two_pow_add_two k).trans_le (Nat.pow_le_pow_left hp.two_le L)
    have hA_gt : k + 1 < A := hkM.trans_le (Nat.le_mul_of_pos_right M (Nat.succ_pos t))
    have hkn : k + 1 ≤ n := by dsimp [n]; omega
    have hlhs : (n.descFactorial (k + 1)).factorization p ≤ k + 1 := by
      rw [factorization_descFactorial_eq_sum hkn p]
      have hsum_eq : ∑ i ∈ Finset.range (k + 1), (n - i).factorization p =
          ∑ i ∈ Finset.range (k + 1), (i + 1).factorization p := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i < k + 1 := Finset.mem_range.mp hi
        have hadd : (n - i) + (i + 1) = A := by dsimp [n]; omega
        exact factorization_eq_of_pow_dvd_add hp (by omega) (by omega) (by omega)
          (hadd.symm ▸ hpL_dvd_A)
      rw [hsum_eq, ← factorization_factorial_eq_sum (k + 1) p]
      exact (Nat.factorization_factorial_le_div_pred hp (k + 1)).trans (Nat.div_le_self _ _)
    have hrhs : L ≤ n.centralBinom.factorization p := by
      have hsub : Finset.Icc 1 L ⊆
          (Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
        intro j hj
        obtain ⟨hj1, hjL⟩ := Finset.mem_Icc.mp hj
        have hpj_ge2 : 2 ≤ p ^ j :=
          (show 2 ≤ p ^ 1 by simpa using hp.two_le).trans (Nat.pow_le_pow_right hp.pos hj1)
        have hpj_le_pL : p ^ j ≤ p ^ L := Nat.pow_le_pow_right hp.pos hjL
        have hpL_le_A : p ^ L ≤ A := Nat.le_of_dvd (by omega) hpL_dvd_A
        have hA_le_2n : A ≤ 2 * n := by dsimp [n]; omega
        have hj_log : j ≤ Nat.log p (2 * n) :=
          Nat.le_log_of_pow_le hp.one_lt (hpj_le_pL.trans (hpL_le_A.trans hA_le_2n))
        have hpj_dvd_A : p ^ j ∣ A := (Nat.pow_dvd_pow p hjL).trans hpL_dvd_A
        have hmod : n % p ^ j = p ^ j - 1 :=
          mod_pred_of_dvd (by omega) (by omega) hpj_dvd_A
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hj_log⟩, ?_⟩
        rw [hmod]
        omega
      calc
        L = (Finset.Icc 1 L).card := by simp [L]
        _ ≤ ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card :=
            Finset.card_le_card hsub
        _ ≤ n.centralBinom.factorization p := kummer_carry_le_centralBinom hp
    exact hlhs.trans ((show k + 1 ≤ L by dsimp [L]; omega).trans hrhs)

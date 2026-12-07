import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R2.H2.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R2.H2.R1.H2.R2.H2.R1
-- Credit: @poyih
-- For p ≤ k + 1, (k + 1)! ^ 2 ∣ n + 1 forces v_p(n - i) = v_p(i + 1),
-- so the falling factorial has valuation v_p((k + 1)!). Every r ≤ v_p(n + 1)
-- is a carry index n % p ^ r = p ^ r - 1, and there are at least that many.

private lemma oma396_le_pow {p r : ℕ} (hp : 2 ≤ p) : r ≤ p ^ r := by
  induction r with
  | zero => exact Nat.zero_le _
  | succ r ih =>
      have hp0 : 0 < p := by omega
      have h1 : 1 ≤ p ^ r := Nat.one_le_pow r p hp0
      calc
        r + 1 ≤ p ^ r + 1 := Nat.add_le_add_right ih 1
        _ ≤ p ^ r + p ^ r := Nat.add_le_add_left h1 (p ^ r)
        _ = 2 * p ^ r := (Nat.two_mul (p ^ r)).symm
        _ ≤ p * p ^ r := Nat.mul_le_mul_right (p ^ r) hp
        _ = p ^ (r + 1) := (Nat.pow_succ').symm

private lemma oma396_le_two_mul_pred {m : ℕ} (hm : 2 ≤ m) : m ≤ 2 * (m - 1) := by
  have h1 : 1 ≤ m := Nat.le_trans (Nat.le_succ 1) hm
  calc
    m = 1 + (m - 1) := (Nat.add_sub_of_le h1).symm
    _ ≤ (m - 1) + (m - 1) := Nat.add_le_add_right (Nat.le_sub_of_add_le hm) (m - 1)
    _ = 2 * (m - 1) := (Nat.two_mul (m - 1)).symm

private lemma oma396_mod_sub_one {m n : ℕ} (hm : 0 < m) (hdvd : m ∣ n + 1) : n % m = m - 1 := by
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : 0 < q := by
    have hpos : 0 < m * q := by rw [← hq]; exact Nat.succ_pos n
    exact Nat.pos_of_mul_pos_left hpos
  have hq1 : (q - 1) + 1 = q := Nat.succ_pred_eq_of_pos hq0
  have hn : n = (m - 1) + m * (q - 1) := by
    calc
      n = n + 1 - 1 := (Nat.add_sub_cancel n 1).symm
      _ = m * q - 1 := by rw [hq]
      _ = m * ((q - 1) + 1) - 1 := by conv_lhs => rw [← hq1]
      _ = (m * (q - 1) + m) - 1 := by rw [Nat.mul_add, Nat.mul_one]
      _ = m * (q - 1) + (m - 1) := Nat.add_sub_assoc hm _
      _ = (m - 1) + m * (q - 1) := Nat.add_comm _ _
  have hlt : m - 1 < m := Nat.sub_lt hm (Nat.succ_pos 0)
  rw [hn, mul_comm m (q - 1), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

private lemma oma396_factorization_sub {p a b : ℕ} (hp : p.Prime) (hb : b ≠ 0) (hba : b ≤ a)
    (hlt : b.factorization p < a.factorization p) : (a - b).factorization p = b.factorization p := by
  set t := b.factorization p
  have ha_ne : a ≠ 0 := by
    intro ha
    subst ha
    exact hb (Nat.eq_zero_of_le_zero hba)
  have hsub_ne : a - b ≠ 0 := by
    intro h0
    have hab : a = b := le_antisymm ((Nat.sub_eq_zero_iff_le).mp h0) hba
    subst hab
    exact lt_irrefl _ hlt
  have hnot_b : ¬ p ^ (t + 1) ∣ b := by
    intro hdivb
    exact Nat.not_add_one_le_self t ((hp.pow_dvd_iff_le_factorization hb).mp hdivb)
  have hdiv_t : p ^ t ∣ a - b := by
    have hpt_a : p ^ t ∣ a := (hp.pow_dvd_iff_le_factorization ha_ne).mpr (Nat.le_of_lt hlt)
    have hpt_b : p ^ t ∣ b := (hp.pow_dvd_iff_le_factorization hb).mpr le_rfl
    obtain ⟨a', ha'⟩ := hpt_a
    obtain ⟨b', hb'⟩ := hpt_b
    rw [ha', hb', ← Nat.mul_sub_left_distrib]
    exact Nat.dvd_mul_right _ _
  have hnot : ¬ p ^ (t + 1) ∣ a - b := by
    intro hdiv
    have hpt : p ^ (t + 1) ∣ a :=
      (hp.pow_dvd_iff_le_factorization ha_ne).mpr (Nat.succ_le_of_lt hlt)
    obtain ⟨c, hc⟩ := hdiv
    obtain ⟨d, hd⟩ := hpt
    apply hnot_b
    rw [← Nat.sub_sub_self hba, hc, hd, ← Nat.mul_sub_left_distrib]
    exact Nat.dvd_mul_right _ _
  have hle_t : t ≤ (a - b).factorization p :=
    (hp.pow_dvd_iff_le_factorization hsub_ne).mp hdiv_t
  have hlt_succ : ¬ t + 1 ≤ (a - b).factorization p := by
    intro hle
    exact hnot ((hp.pow_dvd_iff_le_factorization hsub_ne).mpr hle)
  exact le_antisymm
    (Nat.le_of_lt_succ (Nat.not_le.mp hlt_succ))
    hle_t

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1.H1 := by
  intro p k n hp hpk hkn hdiv
  have h2p : 2 ≤ p := hp.two_le
  have hfact_ne : (k + 1).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hnp : n + 1 ≠ 0 := Nat.succ_ne_zero n
  set e := ((k + 1).factorial).factorization p
  have he_pos : 1 ≤ e := by
    have hd : p ∣ (k + 1).factorial := Nat.dvd_factorial hp.pos hpk
    exact (hp.dvd_iff_one_le_factorization hfact_ne).mp hd
  have hsq : ((k + 1).factorial ^ 2).factorization p = 2 * e := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul]
    rfl
  have htwo : 2 * e ≤ (n + 1).factorization p := by
    have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hfact_ne) hnp).mpr hdiv
    have hpt := (Finsupp.le_def.mp hle) p
    rw [hsq] at hpt
    exact hpt
  have hleft : (Nat.descFactorial n (k + 1)).factorization p = e := by
    have hne : ∀ i ∈ Finset.range (k + 1), n - i ≠ 0 := by
      intro i hi
      have hi' : i < k + 1 := Finset.mem_range.mp hi
      exact ne_of_gt (Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le hi' (Nat.succ_le_of_lt hkn)))
    rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod_apply hne]
    have hterms :
        Finset.sum (Finset.range (k + 1)) (fun i => (n - i).factorization p) =
          Finset.sum (Finset.range (k + 1)) (fun i => (i + 1).factorization p) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < k + 1 := Finset.mem_range.mp hi
      have hsub_eq : n - i = (n + 1) - (i + 1) := by omega
      have hvj : (i + 1).factorization p ≤ e := by
        have hdvd : i + 1 ∣ (k + 1).factorial :=
          Nat.dvd_factorial (Nat.succ_pos i) (Nat.succ_le_of_lt hi')
        exact ((Finsupp.le_def.mp
          ((Nat.factorization_le_iff_dvd (Nat.succ_ne_zero i) hfact_ne).mpr hdvd)) p)
      have hlt : (i + 1).factorization p < (n + 1).factorization p :=
        lt_of_le_of_lt hvj (lt_of_lt_of_le (by omega : e < 2 * e) htwo)
      rw [hsub_eq]
      exact oma396_factorization_sub hp (Nat.succ_ne_zero i) (by omega) hlt
    rw [hterms, ← Nat.factorization_prod_apply (fun i _ => Nat.succ_ne_zero i),
      ← Nat.factorial_eq_prod_range_add_one]
  have hcard : (n + 1).factorization p ≤
      ((Finset.Ico 1 (2 * n + 1)).filter fun r => p ^ r ≤ 2 * (n % p ^ r)).card := by
    set e' := (n + 1).factorization p
    have hsub : Finset.Ico 1 (e' + 1) ⊆
        (Finset.Ico 1 (2 * n + 1)).filter (fun r => p ^ r ≤ 2 * (n % p ^ r)) := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := Finset.mem_Ico.mp hr
      have hre : r ≤ e' := by omega
      have hdv : p ^ r ∣ n + 1 := (hp.pow_dvd_iff_le_factorization hnp).mpr hre
      have hpr_pos : 0 < p ^ r := Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.one_le_pow r p hp.pos)
      have hmod : n % p ^ r = p ^ r - 1 := oma396_mod_sub_one hpr_pos hdv
      have hpr2 : 2 ≤ p ^ r := by
        calc
          2 ≤ p := hp.two_le
          _ = p ^ 1 := (Nat.pow_one p).symm
          _ ≤ p ^ r := Nat.pow_le_pow_right hp.pos hr1
      have hineq : p ^ r ≤ 2 * (n % p ^ r) := by
        rw [hmod]
        exact oma396_le_two_mul_pred hpr2
      have hrI : r < 2 * n + 1 := by
        have hpown : p ^ r ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hdv
        have hrpow : r ≤ p ^ r := oma396_le_pow hp.two_le
        have hn2 : n + 1 ≤ 2 * n := by omega
        exact lt_of_le_of_lt (Nat.le_trans (Nat.le_trans hrpow hpown) hn2) (Nat.lt_succ_self _)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hr1, hrI⟩, hineq⟩
    have hcount : (Finset.Ico 1 (e' + 1)).card = e' := by
      simp [Nat.card_Ico]
    rw [← hcount]
    exact Finset.card_le_card hsub
  calc
    (Nat.descFactorial n (k + 1)).factorization p = e := hleft
    _ ≤ 2 * e := by omega
    _ ≤ (n + 1).factorization p := htwo
    _ ≤ ((Finset.Ico 1 (2 * n + 1)).filter fun r => p ^ r ≤ 2 * (n % p ^ r)).card := hcard

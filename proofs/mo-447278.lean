import OMAStatements.S_mo_447278

namespace OMA.S_mo_447278_Proof

open OMA.S_mo_447278
open Polynomial

section LcmIdentity

private def L (n : ℕ) : ℕ :=
  (Finset.range (n + 1)).lcm fun j => n.choose j

private def M (n : ℕ) : ℕ :=
  (Finset.range (n + 1)).lcm fun k => k + 1

private lemma lcm_pos_of_pos (s : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ x ∈ s, 0 < f x) :
    0 < s.lcm f := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.lcm_insert]
    have ha_pos := hf a (Finset.mem_insert_self a s)
    have hs_pos := ih fun x hx => hf x (Finset.mem_insert_of_mem hx)
    exact Nat.pos_of_ne_zero (by simp [ha_pos.ne', hs_pos.ne'])

private lemma L_pos (n : ℕ) : 0 < L n :=
  lcm_pos_of_pos (Finset.range (n + 1)) (fun j => n.choose j) fun _ hj =>
    Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

private lemma M_pos (n : ℕ) : 0 < M n :=
  lcm_pos_of_pos (Finset.range (n + 1)) (fun k => k + 1) fun _ _ => Nat.succ_pos _

private lemma div_sub_div_pow (p i m : ℕ) (hp : 0 < p ^ i) :
    (m + 1) / p ^ i - m / p ^ i = if p ^ i ∣ m + 1 then 1 else 0 := by
  by_cases hd : p ^ i ∣ m + 1
  · rw [if_pos hd]
    rcases hd with ⟨q, hq⟩
    have hqpos : 0 < q := by
      rcases q with _ | q
      · simp at hq
      · omega
    have hm : m = (q - 1) * p ^ i + (p ^ i - 1) := by
      have hsub1 : (q - 1) * p ^ i + p ^ i = q * p ^ i := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left (p ^ i) hqpos)]
      have hmul : q * p ^ i = m + 1 := by rw [hq, mul_comm]
      omega
    have hdiv1 : (m + 1) / p ^ i = q := by
      rw [hq, Nat.mul_div_right _ hp]
    have hdiv2 : m / p ^ i = q - 1 := by
      rw [hm, mul_comm (q - 1), Nat.mul_add_div hp, Nat.div_eq_of_lt (Nat.sub_lt hp Nat.one_pos),
        add_zero]
    rw [hdiv1, hdiv2]
    omega
  · rw [if_neg hd]
    have hmod : (m + 1) % p ^ i ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
    have hpos_mod : 0 < (m + 1) % p ^ i := Nat.pos_of_ne_zero hmod
    have hm : m = ((m + 1) / p ^ i) * p ^ i + ((m + 1) % p ^ i - 1) := by
      have hda := Nat.div_add_mod (m + 1) (p ^ i)
      rw [mul_comm (p ^ i)] at hda
      omega
    have hlt : (m + 1) % p ^ i - 1 < p ^ i :=
      lt_of_le_of_lt (Nat.sub_le _ 1) (Nat.mod_lt _ hp)
    have hdiv : m / p ^ i = (m + 1) / p ^ i := by
      conv_lhs => rw [hm]
      rw [mul_comm ((m + 1) / p ^ i), Nat.mul_add_div hp, Nat.div_eq_of_lt hlt, add_zero]
    rw [hdiv, Nat.sub_self]

private lemma sum_sub_of_le (s : Finset ℕ) (f g : ℕ → ℕ) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∑ i ∈ s, (g i - f i) = ∑ i ∈ s, g i - ∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have h2 : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i :=
      Finset.sum_le_sum fun x hx => hfg x (Finset.mem_insert_of_mem hx)
    have ihs := ih fun x hx => hfg x (Finset.mem_insert_of_mem hx)
    omega

private lemma factorization_factorial_eq_sum (p B : ℕ) (hp : p.Prime) :
    ∀ m : ℕ, m < p ^ (B + 1) →
      m.factorial.factorization p = ∑ i ∈ Finset.Ico 1 (B + 1), m / p ^ i := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have hm' : m < p ^ (B + 1) := lt_trans (Nat.lt_succ_self m) hm
    rw [Nat.factorial_succ,
      Nat.factorization_mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m),
      Finsupp.coe_add, Pi.add_apply, ih hm']
    have hv_le : (m + 1).factorization p ≤ B := by
      by_contra hgt
      have hge : B + 1 ≤ (m + 1).factorization p := Nat.lt_of_not_le hgt
      have hdvd : p ^ (B + 1) ∣ m + 1 :=
        (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero m)).mpr hge
      have hle : p ^ (B + 1) ≤ m + 1 := Nat.le_of_dvd (Nat.succ_pos m) hdvd
      omega
    have hind : ∀ i ∈ Finset.Ico 1 (B + 1),
        (m + 1) / p ^ i - m / p ^ i = if i ≤ (m + 1).factorization p then 1 else 0 := by
      intro i _
      rw [div_sub_div_pow p i m (pow_pos hp.pos i)]
      congr 1
      exact propext (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero m))
    have hmono : ∀ i ∈ Finset.Ico 1 (B + 1), m / p ^ i ≤ (m + 1) / p ^ i :=
      fun i _ => Nat.div_le_div_right (Nat.le_succ m)
    have hsum_sub := sum_sub_of_le (Finset.Ico 1 (B + 1)) (fun i => m / p ^ i)
      (fun i => (m + 1) / p ^ i) hmono
    have hcount :
        ∑ i ∈ Finset.Ico 1 (B + 1), (if i ≤ (m + 1).factorization p then 1 else 0) =
          (m + 1).factorization p := by
      rw [Finset.sum_boole, Nat.cast_id]
      have hflt : Finset.filter (fun i => i ≤ (m + 1).factorization p) (Finset.Ico 1 (B + 1)) =
          Finset.Ico 1 ((m + 1).factorization p + 1) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_Ico]
        omega
      rw [hflt, Nat.card_Ico]
      omega
    have hdiff :
        ∑ i ∈ Finset.Ico 1 (B + 1), (m + 1) / p ^ i -
          ∑ i ∈ Finset.Ico 1 (B + 1), m / p ^ i = (m + 1).factorization p := by
      rw [← hsum_sub, Finset.sum_congr rfl hind, hcount]
    have hsum_le : ∑ i ∈ Finset.Ico 1 (B + 1), m / p ^ i ≤
        ∑ i ∈ Finset.Ico 1 (B + 1), (m + 1) / p ^ i :=
      Finset.sum_le_sum hmono
    have hadd : (m + 1).factorization p + ∑ i ∈ Finset.Ico 1 (B + 1), m / p ^ i =
        ∑ i ∈ Finset.Ico 1 (B + 1), (m + 1) / p ^ i := by
      rw [← hdiff, Nat.sub_add_cancel hsum_le]
    rw [Nat.succ_eq_add_one]
    exact hadd

private lemma mul_choose_dvd_M (n k : ℕ) (hk : k ≤ n) :
    (n + 1) * n.choose k ∣ M n := by
  have hposA : 0 < (n + 1) * n.choose k := Nat.mul_pos (Nat.succ_pos n) (Nat.choose_pos hk)
  have hposM : 0 < M n := M_pos n
  rw [← Nat.factorization_le_iff_dvd hposA.ne' hposM.ne']
  intro p
  by_cases hp : p.Prime
  · let B := n + 1
    have hB : n + 1 < p ^ (B + 1) := by
      have hp2 : 2 ≤ p := hp.two_le
      have h2B : B < 2 ^ B := Nat.lt_two_pow_self
      have h2p : 2 ^ B ≤ p ^ B := Nat.pow_le_pow_left hp2 B
      have hlt : p ^ B < p ^ (B + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self B)
      omega
    have hkB : k < p ^ (B + 1) := lt_of_le_of_lt (Nat.le_succ_of_le hk) hB
    have hnkB : n - k < p ^ (B + 1) := lt_of_le_of_lt (Nat.le_succ_of_le (Nat.sub_le n k)) hB
    have hfact_id : (n + 1).factorial = k.factorial * (n - k).factorial * ((n + 1) * n.choose k) := by
      rw [Nat.factorial_succ, ← Nat.choose_mul_factorial_mul_factorial hk]
      ring
    have hmul_ne : k.factorial * (n - k).factorial ≠ 0 :=
      Nat.mul_ne_zero (Nat.factorial_ne_zero k) (Nat.factorial_ne_zero (n - k))
    have hval_fact := congrArg (fun x : ℕ => x.factorization p) hfact_id
    rw [Nat.factorization_mul hmul_ne hposA.ne',
      Nat.factorization_mul (Nat.factorial_ne_zero k) (Nat.factorial_ne_zero (n - k)),
      Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply,
      factorization_factorial_eq_sum p B hp (n + 1) hB,
      factorization_factorial_eq_sum p B hp k hkB,
      factorization_factorial_eq_sum p B hp (n - k) hnkB] at hval_fact
    have hterm_le : ∀ i ∈ Finset.Ico 1 (B + 1),
        (n + 1) / p ^ i ≤ k / p ^ i + (n - k) / p ^ i + if p ^ i ≤ n + 1 then 1 else 0 := by
      intro i _
      by_cases hpi : p ^ i ≤ n + 1
      · rw [if_pos hpi]
        have hppos : 0 < p ^ i := pow_pos hp.pos i
        have hk_div := Nat.div_add_mod k (p ^ i)
        have hnk_div := Nat.div_add_mod (n - k) (p ^ i)
        have hk_mod : k % p ^ i < p ^ i := Nat.mod_lt _ hppos
        have hnk_mod : (n - k) % p ^ i < p ^ i := Nat.mod_lt _ hppos
        have hsum_eq : n + 1 =
            (k / p ^ i + (n - k) / p ^ i) * p ^ i + (k % p ^ i + (n - k) % p ^ i + 1) := by
          have : k + (n - k) = n := Nat.add_sub_cancel' hk
          nlinarith
        have hrem_lt : k % p ^ i + (n - k) % p ^ i + 1 < 2 * p ^ i := by omega
        have hn_lt : n + 1 < (k / p ^ i + (n - k) / p ^ i + 2) * p ^ i := by nlinarith
        exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hppos).mpr hn_lt)
      · rw [if_neg hpi, Nat.div_eq_of_lt (Nat.lt_of_not_le hpi)]
        exact Nat.zero_le _
    have hval_le : ((n + 1) * n.choose k).factorization p ≤
        ∑ i ∈ Finset.Ico 1 (B + 1), if p ^ i ≤ n + 1 then 1 else 0 := by
      have hsum := Finset.sum_le_sum hterm_le
      simp only [Finset.sum_add_distrib] at hsum
      omega
    let r := Nat.log p (n + 1)
    have hr_le : p ^ r ≤ n + 1 := Nat.pow_log_le_self p (Nat.succ_ne_zero n)
    have hr_lt : n + 1 < p ^ (r + 1) := Nat.lt_pow_succ_log_self hp.one_lt (n + 1)
    have hr_B : r ≤ B := by
      by_contra hgt
      have : B + 1 ≤ r := Nat.lt_of_not_le hgt
      have : p ^ (B + 1) ≤ p ^ r := Nat.pow_le_pow_right hp.pos this
      omega
    have hsum_r : ∑ i ∈ Finset.Ico 1 (B + 1), (if p ^ i ≤ n + 1 then 1 else 0) = r := by
      have hcongr : ∀ i ∈ Finset.Ico 1 (B + 1),
          (if p ^ i ≤ n + 1 then 1 else 0) = if i ≤ r then 1 else 0 := by
        intro i _
        by_cases hi : i ≤ r
        · rw [if_pos hi, if_pos (le_trans (Nat.pow_le_pow_right hp.pos hi) hr_le)]
        · rw [if_neg hi]
          have hge : r + 1 ≤ i := Nat.lt_of_not_le hi
          have hpow : p ^ (r + 1) ≤ p ^ i := Nat.pow_le_pow_right hp.pos hge
          rw [if_neg (by omega)]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_boole, Nat.cast_id]
      have hflt : Finset.filter (fun i => i ≤ r) (Finset.Ico 1 (B + 1)) = Finset.Ico 1 (r + 1) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_Ico]
        omega
      rw [hflt, Nat.card_Ico]
      omega
    have hpr_pos : 0 < p ^ r := pow_pos hp.pos r
    have hpr_mem : p ^ r - 1 ∈ Finset.range (n + 1) := by
      rw [Finset.mem_range]
      omega
    have hpr_dvd_M : p ^ r ∣ M n := by
      have h : (p ^ r - 1) + 1 ∣ M n := Finset.dvd_lcm hpr_mem
      rwa [Nat.sub_add_cancel hpr_pos] at h
    have hr_le_valM : r ≤ (M n).factorization p :=
      (hp.pow_dvd_iff_le_factorization hposM.ne').mp hpr_dvd_M
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma M_eq_succ_mul_L (n : ℕ) : M n = (n + 1) * L n := by
  refine Nat.dvd_antisymm ?_ ?_
  · refine Finset.lcm_dvd fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hmul : (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) :=
      Nat.add_one_mul_choose_eq n k
    have hd1 : k + 1 ∣ (n + 1) * n.choose k := ⟨(n + 1).choose (k + 1), by linarith⟩
    have hd2 : n.choose k ∣ L n := Finset.dvd_lcm (Finset.mem_range.mpr hk)
    exact dvd_trans hd1 (Nat.mul_dvd_mul_left (n + 1) hd2)
  · have hn_dvd : n + 1 ∣ M n :=
      Finset.dvd_lcm (f := fun k => k + 1) (Finset.mem_range.mpr (Nat.lt_succ_self n))
    rcases hn_dvd with ⟨q, hq⟩
    rw [hq]
    refine Nat.mul_dvd_mul_left (n + 1) ?_
    refine Finset.lcm_dvd fun k hk => ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hk
    have hd := mul_choose_dvd_M n k hk
    rw [hq] at hd
    exact (Nat.mul_dvd_mul_iff_left (Nat.succ_pos n)).mp hd

end LcmIdentity

section Worpitzky

private lemma eulerian_eq_zero_of_le :
    ∀ n k : ℕ, 1 ≤ n → n ≤ k → eulerian n k = 0 := by
  intro n
  induction n with
  | zero => intro _ h1; omega
  | succ n ih =>
    intro k h1 hnk
    rcases k with _ | k
    · omega
    · rcases n with _ | n
      · simp [eulerian]
      · have hnk' : n + 1 ≤ k := by omega
        have hzero : n + 1 - k = 0 := Nat.sub_eq_zero_of_le hnk'
        have ih1 := ih (k + 1) (by omega) (by omega)
        change (k + 2) * eulerian (n + 1) (k + 1) + (n + 1 - k) * eulerian (n + 1) k = 0
        rw [ih1, hzero]
        simp

private noncomputable def cpoly (n k : ℕ) : Polynomial ℚ :=
  ((n.factorial : ℚ)⁻¹) •
    ∏ i ∈ Finset.range n, (Polynomial.X + Polynomial.C (k : ℚ) - Polynomial.C (i : ℚ))

private lemma cpoly_zero (k : ℕ) : cpoly 0 k = 1 := by
  simp [cpoly]

private lemma cpoly_one (k : ℕ) : cpoly 1 k = Polynomial.X + Polynomial.C (k : ℚ) := by
  simp [cpoly]

private lemma cpoly_rec (n k : ℕ) (hk : k ≤ n) :
    ((n - k : ℕ) : ℚ) • cpoly (n + 1) (k + 1) + ((k + 1 : ℕ) : ℚ) • cpoly (n + 1) k =
      Polynomial.X * cpoly n k := by
  let P : Polynomial ℚ :=
    ∏ i ∈ Finset.range n, (Polynomial.X + Polynomial.C (k : ℚ) - Polynomial.C (i : ℚ))
  have hP1 : ∏ i ∈ Finset.range (n + 1),
      (Polynomial.X + Polynomial.C ((k + 1 : ℕ) : ℚ) - Polynomial.C (i : ℚ)) =
      (Polynomial.X + Polynomial.C ((k + 1 : ℕ) : ℚ)) * P := by
    rw [Finset.prod_range_succ']
    simp only [Nat.cast_zero, map_zero, sub_zero]
    rw [mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring
  have hP0 : ∏ i ∈ Finset.range (n + 1),
      (Polynomial.X + Polynomial.C (k : ℚ) - Polynomial.C (i : ℚ)) =
      P * (Polynomial.X + Polynomial.C (k : ℚ) - Polynomial.C (n : ℚ)) :=
    Finset.prod_range_succ _ n
  have hsub : ((n - k : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) := Nat.cast_sub hk
  have hfact : (((n + 1).factorial : ℕ) : ℚ) = ((n + 1 : ℕ) : ℚ) * (n.factorial : ℚ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  simp only [cpoly, hP1, hP0]
  rw [smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul,
    hsub, hfact, mul_inv, map_mul]
  have hcomb :
      Polynomial.C ((n : ℚ) - (k : ℚ)) * (Polynomial.X + Polynomial.C ((k + 1 : ℕ) : ℚ)) +
        Polynomial.C ((k + 1 : ℕ) : ℚ) *
          (Polynomial.X + Polynomial.C (k : ℚ) - Polynomial.C (n : ℚ)) =
      Polynomial.C ((n + 1 : ℕ) : ℚ) * Polynomial.X := by
    simp only [Nat.cast_add, Nat.cast_one, map_sub, map_add, map_one]
    ring
  calc
    Polynomial.C ((n : ℚ) - (k : ℚ)) *
          (Polynomial.C ((n + 1 : ℕ) : ℚ)⁻¹ * Polynomial.C (n.factorial : ℚ)⁻¹ *
            ((Polynomial.X + Polynomial.C ((k + 1 : ℕ) : ℚ)) * P)) +
        Polynomial.C ((k + 1 : ℕ) : ℚ) *
          (Polynomial.C ((n + 1 : ℕ) : ℚ)⁻¹ * Polynomial.C (n.factorial : ℚ)⁻¹ *
            (P * (Polynomial.X + Polynomial.C (k : ℚ) - Polynomial.C (n : ℚ))))
        = Polynomial.C ((n + 1 : ℕ) : ℚ)⁻¹ * (Polynomial.C (n.factorial : ℚ)⁻¹ * P) *
            (Polynomial.C ((n : ℚ) - (k : ℚ)) * (Polynomial.X + Polynomial.C ((k + 1 : ℕ) : ℚ)) +
              Polynomial.C ((k + 1 : ℕ) : ℚ) *
                (Polynomial.X + Polynomial.C (k : ℚ) - Polynomial.C (n : ℚ))) := by ring
    _ = Polynomial.C ((n + 1 : ℕ) : ℚ)⁻¹ * (Polynomial.C (n.factorial : ℚ)⁻¹ * P) *
          (Polynomial.C ((n + 1 : ℕ) : ℚ) * Polynomial.X) := by rw [hcomb]
    _ = (Polynomial.C ((n + 1 : ℕ) : ℚ)⁻¹ * Polynomial.C ((n + 1 : ℕ) : ℚ)) *
          (Polynomial.X * (Polynomial.C (n.factorial : ℚ)⁻¹ * P)) := by ring
    _ = 1 * (Polynomial.X * (Polynomial.C (n.factorial : ℚ)⁻¹ * P)) := by
          rw [← map_mul, inv_mul_cancel₀ hn1, map_one]
    _ = Polynomial.X * (Polynomial.C (n.factorial : ℚ)⁻¹ * P) := one_mul _

private lemma worpitzky (n : ℕ) :
    (Polynomial.X : Polynomial ℚ) ^ n =
      ∑ k ∈ Finset.range (n + 1), (eulerian n k : ℚ) • cpoly n k := by
  induction n with
  | zero => simp [eulerian, cpoly_zero]
  | succ n ih =>
    rw [pow_succ', ih, Finset.mul_sum]
    have hlhs :
        ∑ k ∈ Finset.range (n + 1), Polynomial.X * ((eulerian n k : ℚ) • cpoly n k) =
          ∑ k ∈ Finset.range (n + 1),
            ((eulerian n k * (n - k) : ℕ) : ℚ) • cpoly (n + 1) (k + 1) +
          ∑ k ∈ Finset.range (n + 1),
            ((eulerian n k * (k + 1) : ℕ) : ℚ) • cpoly (n + 1) k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range, Nat.lt_succ_iff] at hk
      rw [Algebra.mul_smul_comm, ← cpoly_rec n k hk, smul_add, smul_smul, smul_smul]
      push_cast
      ring
    rw [hlhs]
    have hsplit1 :
        ∑ k ∈ Finset.range (n + 1),
            ((eulerian n k * (n - k) : ℕ) : ℚ) • cpoly (n + 1) (k + 1) =
          ∑ k ∈ Finset.range n,
            ((eulerian n k * (n - k) : ℕ) : ℚ) • cpoly (n + 1) (k + 1) := by
      rw [Finset.sum_range_succ]
      simp
    have hsplit2 :
        ∑ k ∈ Finset.range (n + 1),
            ((eulerian n k * (k + 1) : ℕ) : ℚ) • cpoly (n + 1) k =
          (eulerian (n + 1) 0 : ℚ) • cpoly (n + 1) 0 +
            ∑ k ∈ Finset.range n,
              ((eulerian n (k + 1) * (k + 2) : ℕ) : ℚ) • cpoly (n + 1) (k + 1) := by
      rw [Finset.sum_range_succ', add_comm]
      congr 1
      simp [eulerian]
    have hrhs :
        ∑ k ∈ Finset.range (n + 2), (eulerian (n + 1) k : ℚ) • cpoly (n + 1) k =
          (eulerian (n + 1) 0 : ℚ) • cpoly (n + 1) 0 +
            ∑ k ∈ Finset.range n, (eulerian (n + 1) (k + 1) : ℚ) • cpoly (n + 1) (k + 1) := by
      rw [Finset.sum_range_succ', add_comm]
      congr 1
      rw [Finset.sum_range_succ, eulerian_eq_zero_of_le (n + 1) (n + 1) (Nat.succ_pos n) le_rfl]
      simp
    rw [hsplit1, hsplit2, hrhs]
    calc
      ∑ k ∈ Finset.range n, ((eulerian n k * (n - k) : ℕ) : ℚ) • cpoly (n + 1) (k + 1) +
          ((eulerian (n + 1) 0 : ℚ) • cpoly (n + 1) 0 +
            ∑ k ∈ Finset.range n,
              ((eulerian n (k + 1) * (k + 2) : ℕ) : ℚ) • cpoly (n + 1) (k + 1))
          = (eulerian (n + 1) 0 : ℚ) • cpoly (n + 1) 0 +
              (∑ k ∈ Finset.range n, ((eulerian n k * (n - k) : ℕ) : ℚ) • cpoly (n + 1) (k + 1) +
                ∑ k ∈ Finset.range n,
                  ((eulerian n (k + 1) * (k + 2) : ℕ) : ℚ) • cpoly (n + 1) (k + 1)) := by
            rw [add_left_comm]
      _ = (eulerian (n + 1) 0 : ℚ) • cpoly (n + 1) 0 +
            ∑ k ∈ Finset.range n,
              (((eulerian n k * (n - k) : ℕ) : ℚ) +
                ((eulerian n (k + 1) * (k + 2) : ℕ) : ℚ)) • cpoly (n + 1) (k + 1) := by
            rw [← Finset.sum_add_distrib]
            congr 1
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← add_smul]
      _ = (eulerian (n + 1) 0 : ℚ) • cpoly (n + 1) 0 +
            ∑ k ∈ Finset.range n, (eulerian (n + 1) (k + 1) : ℚ) • cpoly (n + 1) (k + 1) := by
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          simp only [eulerian]
          push_cast
          ring

end Worpitzky

section PowSumPoly

private lemma coeff_finsetSum {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → Polynomial ℚ) (k : ℕ) :
    (∑ x ∈ s, f x).coeff k = ∑ x ∈ s, (f x).coeff k := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma coeff_zero_eq_eval_zero_rat (P : Polynomial ℚ) : P.coeff 0 = P.eval 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => rcases n <;> simp

private lemma prod_sub_nat_eq_descFactorial (n a : ℕ) :
    (∏ i ∈ Finset.range n, ((a : ℚ) - (i : ℚ))) = (a.descFactorial n : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    by_cases hna : n ≤ a
    · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hna]
      ring
    · have han : a < n := Nat.lt_of_not_le hna
      have ha0 : a.descFactorial n = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr han
      have ha0' : a.descFactorial (n + 1) = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_succ_of_lt han)
      rw [ha0, ha0']
      simp

private lemma eval_cpoly_nat (n k m : ℕ) :
    (cpoly n k).eval (m : ℚ) = ((m + k).choose n : ℚ) := by
  simp only [cpoly, Polynomial.eval_smul, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, smul_eq_mul]
  have hprod : (∏ x ∈ Finset.range n, ((m : ℚ) + (k : ℚ) - (x : ℚ))) =
      (((m + k).descFactorial n : ℕ) : ℚ) := by
    have := prod_sub_nat_eq_descFactorial n (m + k)
    push_cast at this ⊢
    exact this
  rw [hprod, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  have hne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

private lemma sum_range_choose_add (N k n : ℕ) :
    ∑ m ∈ Finset.range N, (m + k).choose n = (N + k).choose (n + 1) - k.choose (n + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hle : k.choose (n + 1) ≤ (N + k).choose (n + 1) :=
      Nat.choose_le_choose (n + 1) (Nat.le_add_left k N)
    rw [show N + 1 + k = (N + k) + 1 by omega, Nat.choose_succ_succ (N + k) n]
    dsimp only [Nat.succ_eq_add_one] at *
    omega

private noncomputable def polyPowSum (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (n + 1), (eulerian n k : ℚ) • cpoly (n + 1) k

private lemma eval_polyPowSum (n N : ℕ) :
    (polyPowSum n).eval (N : ℚ) = ∑ m ∈ Finset.range N, (m : ℚ) ^ n := by
  rcases n with _ | n
  · simp [polyPowSum, eulerian, cpoly_one]
  · simp only [polyPowSum, Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul,
      eval_cpoly_nat]
    have hworp : ∀ m : ℕ, (m : ℚ) ^ (n + 1) =
        ∑ k ∈ Finset.range (n + 2), (eulerian (n + 1) k : ℚ) * ((m + k).choose (n + 1) : ℚ) := by
      intro m
      have h := congrArg (Polynomial.eval (m : ℚ)) (worpitzky (n + 1))
      simpa [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum,
        Polynomial.eval_smul, smul_eq_mul, eval_cpoly_nat] using h
    calc
      ∑ k ∈ Finset.range (n + 2), (eulerian (n + 1) k : ℚ) * ((N + k).choose (n + 2) : ℚ)
          = ∑ k ∈ Finset.range (n + 2), (eulerian (n + 1) k : ℚ) *
              (((N + k).choose (n + 2) - k.choose (n + 2) : ℕ) : ℚ) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [Finset.mem_range, Nat.lt_succ_iff] at hk
            by_cases hkn : k = n + 1
            · subst hkn
              simp [eulerian_eq_zero_of_le (n + 1) (n + 1) (Nat.succ_pos n) le_rfl]
            · have hklt : k < n + 2 := by omega
              rw [Nat.choose_eq_zero_of_lt hklt, Nat.sub_zero]
      _ = ∑ k ∈ Finset.range (n + 2), (eulerian (n + 1) k : ℚ) *
            ∑ m ∈ Finset.range N, ((m + k).choose (n + 1) : ℚ) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          rw [← Nat.cast_sum, sum_range_choose_add N k (n + 1)]
      _ = ∑ m ∈ Finset.range N,
            ∑ k ∈ Finset.range (n + 2),
              (eulerian (n + 1) k : ℚ) * ((m + k).choose (n + 1) : ℚ) := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
      _ = ∑ m ∈ Finset.range N, (m : ℚ) ^ (n + 1) := by
          refine Finset.sum_congr rfl fun m _ => (hworp m).symm

private lemma eq_of_eval_nat {P Q : Polynomial ℚ}
    (h : ∀ N : ℕ, P.eval (N : ℚ) = Q.eval (N : ℚ)) : P = Q := by
  by_contra hne
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hinj : Set.Infinite (Set.range (Nat.cast : ℕ → ℚ)) :=
    Set.infinite_range_of_injective Nat.cast_injective
  have hsub_roots : Set.range (Nat.cast : ℕ → ℚ) ⊆ (P - Q).roots.toFinset := by
    rintro x ⟨N, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hsub, Polynomial.IsRoot,
      Polynomial.eval_sub, h N, sub_self]
  exact hinj ((P - Q).roots.toFinset.finite_toSet.subset hsub_roots)

private lemma polyPowSum_comp_succ (n : ℕ) :
    (polyPowSum n).comp (Polynomial.X + 1) - polyPowSum n = Polynomial.X ^ n := by
  refine eq_of_eval_nat fun N => ?_
  rw [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
    show (N : ℚ) + 1 = ((N + 1 : ℕ) : ℚ) from by push_cast; ring,
    eval_polyPowSum, eval_polyPowSum, Finset.sum_range_succ, add_sub_cancel_left]

private lemma sum_choose_polyPowSum_comp_succ (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
        ((n + 1).choose j : ℚ) • (polyPowSum j).comp (Polynomial.X + 1) =
      (Polynomial.X + 1) ^ (n + 1) := by
  refine eq_of_eval_nat fun N => ?_
  rw [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, show (N : ℚ) + 1 = ((N + 1 : ℕ) : ℚ) from by push_cast; ring]
  simp only [Polynomial.eval_smul, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, smul_eq_mul,
    show (N : ℚ) + 1 = ((N + 1 : ℕ) : ℚ) from by push_cast; ring, eval_polyPowSum]
  have hsum_comm :
      ∑ j ∈ Finset.range (n + 1),
          ((n + 1).choose j : ℚ) * ∑ m ∈ Finset.range (N + 1), (m : ℚ) ^ j =
        ∑ m ∈ Finset.range (N + 1),
          ∑ j ∈ Finset.range (n + 1), ((n + 1).choose j : ℚ) * (m : ℚ) ^ j := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hsum_comm]
  have hstep : ∀ m : ℕ,
      ∑ j ∈ Finset.range (n + 1), ((n + 1).choose j : ℚ) * (m : ℚ) ^ j =
        ((m + 1 : ℕ) : ℚ) ^ (n + 1) - (m : ℚ) ^ (n + 1) := by
    intro m
    have hbin := add_pow (m : ℚ) (1 : ℚ) (n + 1)
    simp only [one_pow, mul_one] at hbin
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one] at hbin
    simp_rw [mul_comm ((m : ℚ) ^ _)] at hbin
    push_cast at hbin ⊢
    linarith
  simp_rw [hstep]
  simpa using Finset.sum_range_sub (fun m => (m : ℚ) ^ (n + 1)) (N + 1)

private lemma polyPowSum_comp_succ_eq_neg (j : ℕ) (hj : 1 ≤ j) :
    (polyPowSum j).comp (Polynomial.X + 1) +
        (-1 : ℚ) ^ j • (polyPowSum j).comp (-Polynomial.X) = 0 := by
  let E := (polyPowSum j).comp (Polynomial.X + 1) +
      (-1 : ℚ) ^ j • (polyPowSum j).comp (-Polynomial.X)
  change E = 0
  have hE_per : ∀ N : ℕ, E.eval (N : ℚ) = E.eval 0 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [← ih]
      have h1 : (polyPowSum j).eval ((N + 1 + 1 : ℕ) : ℚ) -
          (polyPowSum j).eval ((N + 1 : ℕ) : ℚ) = ((N + 1 : ℕ) : ℚ) ^ j := by
        rw [eval_polyPowSum, eval_polyPowSum, Finset.sum_range_succ, add_sub_cancel_left]
      have h2' := congrArg (Polynomial.eval (-((N + 1 : ℕ) : ℚ))) (polyPowSum_comp_succ j)
      simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow] at h2'
      have heq_neg : (-((N + 1 : ℕ) : ℚ) + 1) = -((N : ℚ)) := by
        push_cast
        ring
      rw [heq_neg] at h2'
      have h2 : (-1 : ℚ) ^ j * (polyPowSum j).eval (-((N + 1 : ℕ) : ℚ)) -
          (-1 : ℚ) ^ j * (polyPowSum j).eval (-(N : ℚ)) = -((N + 1 : ℕ) : ℚ) ^ j := by
        have hnegpow : (-((N + 1 : ℕ) : ℚ)) ^ j = (-1 : ℚ) ^ j * ((N + 1 : ℕ) : ℚ) ^ j := by
          rw [← mul_pow, neg_one_mul]
        have hsq : (-1 : ℚ) ^ j * (-1 : ℚ) ^ j = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]
          norm_num
        calc
          (-1 : ℚ) ^ j * (polyPowSum j).eval (-((N + 1 : ℕ) : ℚ)) -
              (-1 : ℚ) ^ j * (polyPowSum j).eval (-(N : ℚ))
              = -((-1 : ℚ) ^ j * ((polyPowSum j).eval (-(N : ℚ)) -
                  (polyPowSum j).eval (-((N + 1 : ℕ) : ℚ)))) := by ring
          _ = -((-1 : ℚ) ^ j * ((-((N + 1 : ℕ) : ℚ)) ^ j)) := by rw [h2']
          _ = -(((-1 : ℚ) ^ j * (-1 : ℚ) ^ j) * ((N + 1 : ℕ) : ℚ) ^ j) := by
                rw [hnegpow]; ring
          _ = -((N + 1 : ℕ) : ℚ) ^ j := by rw [hsq, one_mul]
      simp only [E, Polynomial.eval_add, Polynomial.eval_smul, Polynomial.eval_comp,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_neg, smul_eq_mul]
      have cast_eq1 : ((N + 1 : ℕ) : ℚ) + 1 = ((N + 1 + 1 : ℕ) : ℚ) := by push_cast; ring
      have cast_eq2 : (N : ℚ) + 1 = ((N + 1 : ℕ) : ℚ) := by push_cast; ring
      rw [cast_eq1, cast_eq2]
      linarith
  have hE0 : E.eval 0 = 0 := by
    simp only [E, Polynomial.eval_add, Polynomial.eval_smul, Polynomial.eval_comp,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_neg, zero_add, neg_zero, smul_eq_mul]
    rw [show (1 : ℚ) = ((1 : ℕ) : ℚ) from by norm_num,
      show (0 : ℚ) = ((0 : ℕ) : ℚ) from by norm_num,
      eval_polyPowSum, eval_polyPowSum, Finset.sum_range_one,
      Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_pow (Nat.ne_of_gt hj)]
    ring
  refine eq_of_eval_nat fun N => ?_
  rw [hE_per N, hE0, Polynomial.eval_zero]

private lemma comp_neg_X_coeff_one (P : Polynomial ℚ) :
    (P.comp (-Polynomial.X)).coeff 1 = - P.coeff 1 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [Polynomial.add_comp, hp, hq]
    ring
  | monomial n a =>
    rw [Polynomial.monomial_comp,
      show (-Polynomial.X : Polynomial ℚ) = Polynomial.C (-1 : ℚ) * Polynomial.X by simp,
      mul_pow, ← map_pow, ← mul_assoc, ← map_mul]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
    by_cases hn : n = 1
    · subst hn; simp
    · simp [hn, Ne.symm hn]

private lemma coeff_one_polyPowSum_comp_succ (n : ℕ) :
    ((polyPowSum n).comp (Polynomial.X + 1)).coeff 1 = bernoulli' n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hsum := congrArg (fun p : Polynomial ℚ => p.coeff 1) (sum_choose_polyPowSum_comp_succ n)
    simp only [coeff_finsetSum, Polynomial.coeff_smul, smul_eq_mul] at hsum
    have hrhs : (((Polynomial.X + 1 : Polynomial ℚ) ^ (n + 1)).coeff 1) = ((n + 1 : ℕ) : ℚ) := by
      have hbin := add_pow (Polynomial.X : Polynomial ℚ) (1 : Polynomial ℚ) (n + 1)
      simp only [one_pow, mul_one] at hbin
      rw [hbin, coeff_finsetSum]
      have hterm : ∀ k ∈ Finset.range (n + 2),
          ((Polynomial.X ^ k * (↑((n + 1).choose k) : Polynomial ℚ)).coeff 1) =
            if k = 1 then ((n + 1 : ℕ) : ℚ) else 0 := by
        intro k _
        rw [show (↑((n + 1).choose k) : Polynomial ℚ) = Polynomial.C ((n + 1).choose k : ℚ) from rfl,
          mul_comm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases hk : k = 1
        · subst hk; simp
        · rw [if_neg hk]
          simp [Ne.symm hk]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp
    rw [hrhs, Finset.sum_range_succ, Nat.choose_succ_self_right] at hsum
    have hbern := sum_bernoulli' (n + 1)
    rw [Finset.sum_range_succ, Nat.choose_succ_self_right] at hbern
    have hprev :
        ∑ k ∈ Finset.range n, ((n + 1).choose k : ℚ) * ((polyPowSum k).comp (Polynomial.X + 1)).coeff 1 =
          ∑ k ∈ Finset.range n, ((n + 1).choose k : ℚ) * bernoulli' k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [ih k (Finset.mem_range.mp hk)]
    have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hmul_eq : ((n + 1 : ℕ) : ℚ) * ((polyPowSum n).comp (Polynomial.X + 1)).coeff 1 =
        ((n + 1 : ℕ) : ℚ) * bernoulli' n := by
      push_cast at hsum hbern ⊢
      linarith
    exact mul_left_cancel₀ hn1 hmul_eq

private lemma coeff_one_cpoly (j k : ℕ) (hk : k ≤ j) :
    (cpoly (j + 1) k).coeff 1 = (-1 : ℚ) ^ (j - k) / (((j + 1 : ℕ) : ℚ) * (j.choose k : ℚ)) := by
  have hk_mem : k ∈ Finset.range (j + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  let Q : Polynomial ℚ :=
    ∏ i ∈ (Finset.range (j + 1)).erase k, (Polynomial.X + Polynomial.C (k : ℚ) - Polynomial.C (i : ℚ))
  have hsplit : ∏ i ∈ Finset.range (j + 1),
      (Polynomial.X + Polynomial.C (k : ℚ) - Polynomial.C (i : ℚ)) =
      Polynomial.X * Q := by
    rw [← Finset.mul_prod_erase _ _ hk_mem]
    simp [Q]
  rw [cpoly, hsplit, Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_X_mul,
    coeff_zero_eq_eval_zero_rat]
  have hQ0 : Q.eval 0 =
      (k.factorial : ℚ) * ((-1 : ℚ) ^ (j - k) * ((j - k).factorial : ℚ)) := by
    let Slo := Finset.range k
    let emb : ℕ ↪ ℕ := ⟨fun t => k + 1 + t, fun _ _ h => by dsimp at h; omega⟩
    have hemb : ∀ t, emb t = k + 1 + t := fun _ => rfl
    let Shi := (Finset.range (j - k)).map emb
    have hdisj : Disjoint Slo Shi := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Slo, Shi, Finset.mem_range, Finset.mem_map, hemb] at hx1 hx2
      rcases hx2 with ⟨t, _, rfl⟩
      omega
    have heq : (Finset.range (j + 1)).erase k = Slo ∪ Shi := by
      ext i
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Slo, Shi, Finset.mem_map, hemb]
      constructor
      · rintro ⟨hne, hilt⟩
        by_cases hlt : i < k
        · exact Or.inl hlt
        · right
          refine ⟨i - (k + 1), by omega, by omega⟩
      · rintro (hlt | ⟨t, ht, rfl⟩)
        · exact ⟨by omega, by omega⟩
        · exact ⟨by omega, by omega⟩
    rw [show Q.eval 0 = ∏ i ∈ (Finset.range (j + 1)).erase k, ((k : ℚ) - (i : ℚ)) by
      simp [Q, Polynomial.eval_prod]]
    rw [heq, Finset.prod_union hdisj]
    have hlo : ∏ i ∈ Slo, ((k : ℚ) - (i : ℚ)) = (k.factorial : ℚ) := by
      simpa [Slo, Nat.descFactorial_self] using prod_sub_nat_eq_descFactorial k k
    have hhi : ∏ i ∈ Shi, ((k : ℚ) - (i : ℚ)) =
        (-1 : ℚ) ^ (j - k) * ((j - k).factorial : ℚ) := by
      rw [Finset.prod_map]
      have hterm : ∀ t ∈ Finset.range (j - k),
          (k : ℚ) - ((emb t : ℕ) : ℚ) = (-1 : ℚ) * ((t + 1 : ℕ) : ℚ) := by
        intro t _
        change (k : ℚ) - ((k + 1 + t : ℕ) : ℚ) = (-1 : ℚ) * ((t + 1 : ℕ) : ℚ)
        push_cast
        ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_range]
      congr 1
      clear hdisj heq hlo hterm
      induction (j - k) with
      | zero => simp
      | succ m ihm =>
        rw [Finset.prod_range_succ, ihm, Nat.factorial_succ]
        push_cast
        ring
    rw [hlo, hhi]
  rw [hQ0]
  have hfact_j1 : (((j + 1).factorial : ℕ) : ℚ) = ((j + 1 : ℕ) : ℚ) * (j.factorial : ℚ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hchoose := congrArg (Nat.cast (R := ℚ)) (Nat.choose_mul_factorial_mul_factorial hk)
  push_cast at hchoose
  have hpos1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  have hpos2 : (j.choose k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  have hpos3 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [hfact_j1]
  field_simp
  rw [← hchoose]
  ring

private lemma bernoulli'_eq_sum (n : ℕ) :
    bernoulli' n =
      ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℚ) ^ k * (eulerian n k : ℚ)) / (((n + 1 : ℕ) : ℚ) * (n.choose k : ℚ)) := by
  rcases n with _ | j
  · simp [bernoulli'_zero, eulerian]
  · rw [← coeff_one_polyPowSum_comp_succ (j + 1)]
    have hsym := congrArg (fun p : Polynomial ℚ => p.coeff 1)
      (polyPowSum_comp_succ_eq_neg (j + 1) (Nat.succ_pos j))
    simp only [Polynomial.coeff_add, Polynomial.coeff_smul, Polynomial.coeff_zero, smul_eq_mul,
      comp_neg_X_coeff_one] at hsym
    have hcoef_eq :
        ((polyPowSum (j + 1)).comp (Polynomial.X + 1)).coeff 1 =
          (-1 : ℚ) ^ (j + 1) * (polyPowSum (j + 1)).coeff 1 := by
      linarith
    rw [hcoef_eq]
    simp only [polyPowSum, coeff_finsetSum, Polynomial.coeff_smul, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hk
    rw [coeff_one_cpoly (j + 1) k hk]
    have hpow : (-1 : ℚ) ^ (j + 1) * (-1 : ℚ) ^ (j + 1 - k) = (-1 : ℚ) ^ k := by
      have hsum : (j + 1) + (j + 1 - k) = 2 * (j + 1 - k) + k := by omega
      rw [← pow_add, hsum, pow_add, pow_mul]
      norm_num
    calc
      (-1 : ℚ) ^ (j + 1) *
          ((eulerian (j + 1) k : ℚ) *
            ((-1 : ℚ) ^ (j + 1 - k) / (((j + 1 + 1 : ℕ) : ℚ) * ((j + 1).choose k : ℚ))))
          = (((-1 : ℚ) ^ (j + 1) * (-1 : ℚ) ^ (j + 1 - k)) * (eulerian (j + 1) k : ℚ)) /
              (((j + 1 + 1 : ℕ) : ℚ) * ((j + 1).choose k : ℚ)) := by ring
      _ = ((-1 : ℚ) ^ k * (eulerian (j + 1) k : ℚ)) /
            (((j + 1 + 1 : ℕ) : ℚ) * ((j + 1).choose k : ℚ)) := by rw [hpow]

end PowSumPoly

end OMA.S_mo_447278_Proof

/-- Proof of `OMA.S_mo_447278.main` via the combinatorial LCM identity
`lcm_{k=0..n} (k+1) = (n+1) * lcm_{j=0..n} C(n,j)` and Worpitzky's polynomial expansion for power sums. -/
theorem OMA.solution : type_of% @OMA.S_mo_447278.main := by
  intro n _
  rw [OMA.S_mo_447278_Proof.bernoulli'_eq_sum n]
  change ∑ k ∈ Finset.range (n + 1),
      ((-1 : ℚ) ^ k * (OMA.S_mo_447278.eulerian n k : ℚ)) /
        (((n + 1 : ℕ) : ℚ) * (n.choose k : ℚ)) =
      ((∑ k ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ k * (OMA.S_mo_447278.T n k : ℤ) : ℤ) : ℚ) /
        ((OMA.S_mo_447278_Proof.M n : ℕ) : ℚ)
  rw [OMA.S_mo_447278_Proof.M_eq_succ_mul_L n, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hk
  have hdvd : n.choose k ∣ OMA.S_mo_447278_Proof.L n :=
    Finset.dvd_lcm (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hbr : (OMA.S_mo_447278.bracket n k : ℚ) =
      (OMA.S_mo_447278_Proof.L n : ℚ) / (n.choose k : ℚ) := by
    change ((OMA.S_mo_447278_Proof.L n / n.choose k : ℕ) : ℚ) =
      (OMA.S_mo_447278_Proof.L n : ℚ) / (n.choose k : ℚ)
    exact Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne')
  have hT : (OMA.S_mo_447278.T n k : ℚ) =
      (OMA.S_mo_447278_Proof.L n : ℚ) / (n.choose k : ℚ) * (OMA.S_mo_447278.eulerian n k : ℚ) := by
    rw [OMA.S_mo_447278.T, Nat.cast_mul, hbr]
  have hLpos : (OMA.S_mo_447278_Proof.L n : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (OMA.S_mo_447278_Proof.L_pos n).ne'
  have hCpos : (n.choose k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  have hnpos : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  push_cast
  rw [hT]
  field_simp

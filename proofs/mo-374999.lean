import OMAStatements.S_mo_374999
import Mathlib

open OMA.S_mo_374999
noncomputable section

private def P (t : ℝ) (n : ℕ) : ℝ := (convergent t n).1
private def Q (t : ℝ) (n : ℕ) : ℝ := (convergent t n).2
private def A (t : ℝ) (n : ℕ) : ℝ := ((1 + ⌈Q t (n+1) ^ (t-2)⌉₊ : ℕ) : ℝ)

private lemma recs (t : ℝ) (n : ℕ) :
    P t (n+2) = A t n * P t (n+1) + P t n ∧
    Q t (n+2) = A t n * Q t (n+1) + Q t n := by
  simp [P, Q, A, convergent, Nat.cast_add, Nat.cast_mul]

private lemma qbase (t : ℝ) : Q t 0 = 1 ∧ Q t 1 = 2 := by norm_num [Q, convergent]
private lemma pbase (t : ℝ) : P t 0 = 0 ∧ P t 1 = 1 := by norm_num [P, convergent]

private lemma grow (t : ℝ) (ht : 2 < t) (n : ℕ) :
    1 ≤ Q t n ∧ 2 * Q t n ≤ Q t (n+1) := by
  induction n with
  | zero => rw [(qbase t).1, (qbase t).2]; norm_num
  | succ n ih =>
    have hn : 1 ≤ Q t (n+1) := by linarith [ih.1, ih.2]
    have ha : 2 ≤ A t n := by
      have h := Nat.le_ceil (Q t (n+1) ^ (t-2))
      have h' := Real.one_le_rpow hn (by linarith : 0 ≤ t-2)
      simp only [A, Nat.cast_add, Nat.cast_one]
      linarith
    refine ⟨hn, ?_⟩
    rw [(recs t n).2]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ Q t (n+1) by linarith), ih.1]

private lemma qunb (t : ℝ) (ht : 2 < t) (n : ℕ) : (n : ℝ) + 1 ≤ Q t n := by
  induction n with
  | zero => simp [(qbase t).1]
  | succ n ih => push_cast; linarith [(grow t ht n).1, (grow t ht n).2]

private lemma qbounds (t : ℝ) (ht : 2 < t) (n : ℕ) :
    Q t n ^ (t-1) ≤ Q t (n+1) ∧ Q t (n+1) ≤ 4 * Q t n ^ (t-1) := by
  cases n with
  | zero => rw [(qbase t).1, (qbase t).2, Real.one_rpow]; norm_num
  | succ n =>
    let q := Q t (n+1)
    let b := q ^ (t-2)
    have hq : 1 ≤ q := (grow t ht (n+1)).1
    have hb : 1 ≤ b := Real.one_le_rpow hq (by linarith)
    have hlo : b ≤ A t n := by
      have h := Nat.le_ceil b
      change b ≤ ((1 + ⌈b⌉₊ : ℕ) : ℝ)
      push_cast
      linarith
    have hhi : A t n ≤ 3 * b := by
      have h := Nat.ceil_lt_add_one (show 0 ≤ b by linarith)
      change ((1 + ⌈b⌉₊ : ℕ) : ℝ) ≤ 3 * b
      push_cast
      linarith
    have hp : q ^ (t-1) = b*q := by
      rw [show t-1 = (t-2)+1 by ring, Real.rpow_add (by linarith), Real.rpow_one]
    change q ^ (t-1) ≤ Q t (n+2) ∧ Q t (n+2) ≤ 4 * q ^ (t-1)
    rw [(recs t n).2, hp]
    change b*q ≤ A t n*q + Q t n ∧ A t n*q + Q t n ≤ 4*(b*q)
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (show 0 ≤ q by linarith), (grow t ht n).1]
    · have hprev : Q t n ≤ q := by linarith [(grow t ht n).1, (grow t ht n).2]
      nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (show 0 ≤ q by linarith), mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ q by linarith)]

private lemma det (t : ℝ) (n : ℕ) :
    |P t (n+1) * Q t n - P t n * Q t (n+1)| = 1 := by
  induction n with
  | zero => rw [(pbase t).1, (pbase t).2, (qbase t).1, (qbase t).2]; norm_num
  | succ n ih =>
    rw [(recs t n).1, (recs t n).2]
    convert (abs_neg (P t (n+1) * Q t n - P t n * Q t (n+1))).trans ih using 1 <;> ring_nf

private lemma gap (t : ℝ) (ht : 2 < t) (n : ℕ) :
    |fraction t (n+1) - fraction t n| = 1 / (Q t n * Q t (n+1)) := by
  have h0 : 0 < Q t n := by linarith [(grow t ht n).1]
  have h1 : 0 < Q t (n+1) := by linarith [(grow t ht (n+1)).1]
  change |P t (n+1) / Q t (n+1) - P t n / Q t n| = _
  rw [show P t (n+1) / Q t (n+1) - P t n / Q t n =
       (P t (n+1)*Q t n-P t n*Q t (n+1))/(Q t n*Q t (n+1)) by field_simp <;> ring,
      abs_div, det, abs_of_pos (mul_pos h0 h1)]

private lemma nested (t : ℝ) (ht : 2 < t) (n : ℕ) :
    min (fraction t n) (fraction t (n+1)) ≤ min (fraction t (n+1)) (fraction t (n+2)) ∧
    max (fraction t (n+1)) (fraction t (n+2)) ≤ max (fraction t n) (fraction t (n+1)) := by
  let x := fraction t n
  let y := fraction t (n+1)
  let z := fraction t (n+2)
  let u := Q t n
  let v := A t n * Q t (n+1)
  have hu : 0 < u := by dsimp [u]; linarith [(grow t ht n).1]
  have ha : 0 ≤ A t n := by unfold A; positivity
  have hv : 0 ≤ v := by dsimp [v]; exact mul_nonneg ha (by linarith [(grow t ht (n+1)).1])
  have hd : 0 < v+u := by linarith
  have hq : Q t (n+2) = v+u := (recs t n).2
  have hz : z = (v*y+u*x)/(v+u) := by
    change P t (n+2) / Q t (n+2) = _
    rw [(recs t n).1, hq]
    congr 1
    change A t n * P t (n+1) + P t n = A t n * Q t (n+1) * (P t (n+1) / Q t (n+1)) + Q t n * (P t n / Q t n)
    have h0 : Q t n ≠ 0 := ne_of_gt hu
    have h1p : 0 < Q t (n+1) := by linarith [(grow t ht (n+1)).1]
    field_simp [h0, h1p.ne'] <;> ring
  change min x y ≤ min y z ∧ max y z ≤ max x y
  refine ⟨le_min (min_le_right _ _) ?_, max_le (le_max_right _ _) ?_⟩ <;> rw [hz]
  · apply (le_div_iff₀ hd).2
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left x y) hu.le, mul_le_mul_of_nonneg_left (min_le_right x y) hv]
  · apply (div_le_iff₀ hd).2
    nlinarith [mul_le_mul_of_nonneg_left (le_max_left x y) hu.le, mul_le_mul_of_nonneg_left (le_max_right x y) hv]

private lemma inbox (t : ℝ) (ht : 2 < t) (n : ℕ) :
    min (fraction t n) (fraction t (n+1)) ≤ constructed t ∧
    constructed t ≤ max (fraction t n) (fraction t (n+1)) := by
  let l := fun n => min (fraction t n) (fraction t (n+1))
  let r := fun n => max (fraction t n) (fraction t (n+1))
  have hl : Monotone l := monotone_nat_of_le_succ fun n => (nested t ht n).1
  have hr : Antitone r := antitone_nat_of_succ_le fun n => (nested t ht n).2
  have h : ∀ i j, l i ≤ r j := by
    intro i j
    have hm : l (max i j) ≤ r (max i j) := le_trans (min_le_left _ _) (le_max_left _ _)
    exact (hl (le_max_left i j)).trans (hm.trans (hr (le_max_right i j)))
  change l n ≤ sSup (Set.range l) ∧ sSup (Set.range l) ≤ r n
  exact ⟨le_csSup ⟨r n, by rintro _ ⟨i,rfl⟩; exact h i n⟩ ⟨n,rfl⟩,
    csSup_le ⟨l n, ⟨n,rfl⟩⟩ (by rintro _ ⟨i,rfl⟩; exact h i n)⟩

private lemma err (t : ℝ) (ht : 2 < t) (n : ℕ) :
    1 / (2 * (Q t n * Q t (n+1))) ≤ |constructed t - fraction t n| ∧
    |constructed t - fraction t n| ≤ 1 / (Q t n * Q t (n+1)) := by
  have upper (i : ℕ) : |constructed t - fraction t i| ≤ 1 / (Q t i * Q t (i+1)) := by
    rw [← gap t ht i]
    obtain ⟨hl,hr⟩ := inbox t ht i
    rcases le_total (fraction t i) (fraction t (i+1)) with h|h
    · rw [min_eq_left h] at hl
      rw [max_eq_right h] at hr
      rw [abs_of_nonneg (sub_nonneg.mpr hl), abs_of_nonneg (sub_nonneg.mpr h)]
      linarith
    · rw [min_eq_right h] at hl
      rw [max_eq_left h] at hr
      rw [abs_of_nonpos (sub_nonpos.mpr hr), abs_of_nonpos (sub_nonpos.mpr h)]
      linarith
  refine ⟨?_, upper n⟩
  have h0 : 0 < Q t n := by linarith [(grow t ht n).1]
  have h1 : 0 < Q t (n+1) := by linarith [(grow t ht (n+1)).1]
  have h2 : 0 < Q t (n+2) := by linarith [(grow t ht (n+2)).1]
  have hg : 2 * Q t n ≤ Q t (n+2) := by linarith [(grow t ht n).2, (grow t ht (n+1)).2]
  have hh : 1 / (Q t (n+1)*Q t (n+2)) ≤ 1 / (2*(Q t n*Q t (n+1))) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hg h1.le]
  have htri := abs_add_le (fraction t (n+1) - constructed t) (constructed t - fraction t n)
  rw [show fraction t (n+1) - constructed t + (constructed t - fraction t n) = fraction t (n+1) - fraction t n by ring, gap t ht n,
    abs_sub_comm (fraction t (n+1)) (constructed t)] at htri
  have he : 1 / (Q t n*Q t (n+1)) = 2 * (1 / (2*(Q t n*Q t (n+1)))) := by ring
  linarith [upper (n+1)]

private lemma errpow (t : ℝ) (ht : 2 < t) (n : ℕ) :
    (1/8 : ℝ) * Q t n ^ (-t) ≤ |constructed t - fraction t n| ∧
    |constructed t - fraction t n| ≤ Q t n ^ (-t) := by
  have hq : 0 < Q t n := by linarith [(grow t ht n).1]
  have h1 : 0 < Q t (n+1) := by linarith [(grow t ht (n+1)).1]
  have hp : Q t n ^ t = Q t n * Q t n ^ (t-1) := calc
    Q t n ^ t = Q t n ^ ((1 : ℝ) + (t-1)) := by congr 1; ring
    _ = Q t n * Q t n ^ (t-1) := by rw [Real.rpow_add hq, Real.rpow_one]
  have hb := qbounds t ht n
  have he := err t ht n
  rw [Real.rpow_neg hq.le, ← one_div]
  constructor
  · refine le_trans ?_ he.1
    calc
      (1/8 : ℝ) * (1 / Q t n ^ t) = 1 / (8 * Q t n ^ t) := by ring
      _ ≤ 1 / (2 * (Q t n * Q t (n+1))) := by
        apply one_div_le_one_div_of_le (by positivity)
        rw [hp]
        nlinarith [mul_le_mul_of_nonneg_left hb.2 hq.le]
  · apply le_trans he.2
    apply one_div_le_one_div_of_le (Real.rpow_pos_of_pos hq _)
    rw [hp]
    exact mul_le_mul_of_nonneg_left hb.1 hq.le

theorem OMA.solution : type_of% @OMA.S_mo_374999.main := by
  classical
  intro t ht
  let c : ℝ := (1/16) * 2 ^ (-t)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, 2, hc, by norm_num, ?_, ?_⟩
  · intro N
    refine ⟨(convergent t N).1, (convergent t N).2, ?_, ?_⟩
    · have h := qunb t ht N
      have h' : (N : ℝ) < Q t N := by linarith
      unfold Q at h'
      exact_mod_cast h'
    · push_cast
      change |constructed t - fraction t N| < 2 * Q t N ^ (-t)
      have h := (errpow t ht N).2
      have hq : 0 < Q t N := by linarith [(grow t ht N).1]
      have hp : 0 < Q t N ^ (-t) := by positivity
      linarith
  · have poscase (p q : ℤ) (hq : 0 < q) :
        c * |(q : ℝ)| ^ (-t) < |constructed t - (p : ℝ) / (q : ℝ)| := by
      have hqr : (0 : ℝ) < q := by exact_mod_cast hq
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show (1 : ℤ) ≤ q by omega)
      rw [abs_of_pos hqr]
      have hex : ∃ k, 2 * (q : ℝ) < Q t k := by
        obtain ⟨k,hk⟩ := exists_nat_ge (2 * (q : ℝ))
        exact ⟨k, by linarith [qunb t ht k]⟩
      let k := Nat.find hex
      have hk : 2 * (q : ℝ) < Q t k := Nat.find_spec hex
      have hk0 : k ≠ 0 := by intro h; rw [h, (qbase t).1] at hk; linarith
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hl : Q t n ≤ 2 * (q : ℝ) := by
        by_contra! h
        have hh : k ≤ n := Nat.find_min' hex h
        omega
      have hh : 2 * (q : ℝ) < Q t (n+1) := by simpa [hn] using hk
      have h0 : 0 < Q t n := by linarith [(grow t ht n).1]
      have h1 : 0 < Q t (n+1) := by linarith
      by_cases he : (p : ℝ) / (q : ℝ) = fraction t n
      · rw [he]
        apply lt_of_lt_of_le _ (errpow t ht n).1
        have hm : (2 * (q : ℝ)) ^ (-t) ≤ Q t n ^ (-t) := Real.rpow_le_rpow_of_nonpos h0 hl (by linarith)
        rw [Real.mul_rpow (by norm_num) hqr.le] at hm
        dsimp [c]
        have hp : 0 < (2 : ℝ) ^ (-t) * (q : ℝ) ^ (-t) := by positivity
        nlinarith
      · have hcross : (p : ℝ)*Q t n - P t n*(q : ℝ) ≠ 0 := by
          intro h
          apply he
          change (p : ℝ) / (q : ℝ) = P t n / Q t n
          exact (div_eq_div_iff hqr.ne' h0.ne').2 (sub_eq_zero.mp h)
        have hint : (1 : ℝ) ≤ |(p : ℝ)*Q t n - P t n*(q : ℝ)| := by
          let d : ℤ := p * (convergent t n).2 - (convergent t n).1 * q
          have hd : (d : ℝ) = (p : ℝ)*Q t n - P t n*(q : ℝ) := by simp [d, P, Q]
          have hd0 : d ≠ 0 := by intro h; apply hcross; rw [← hd, h]; norm_num
          rw [← hd, ← Int.cast_abs]
          exact_mod_cast Int.one_le_abs hd0
        have hsep : 1 / ((q : ℝ)*Q t n) ≤ |(p : ℝ)/(q : ℝ) - fraction t n| := by
          change _ ≤ |(p : ℝ)/(q : ℝ) - P t n / Q t n|
          rw [show (p : ℝ)/(q : ℝ) - P t n / Q t n = ((p : ℝ)*Q t n-P t n*(q : ℝ))/((q : ℝ)*Q t n) by field_simp,
              abs_div, abs_of_pos (mul_pos hqr h0)]
          exact div_le_div_of_nonneg_right hint (by positivity)
        have hsmall : 1 / (Q t n * Q t (n+1)) ≤ 1 / (2 * ((q : ℝ)*Q t n)) := by
          apply one_div_le_one_div_of_le (by positivity)
          nlinarith [mul_le_mul_of_nonneg_left hh.le h0.le]
        have htri := abs_add_le ((p : ℝ)/(q : ℝ) - constructed t) (constructed t - fraction t n)
        rw [show (p : ℝ)/(q : ℝ) - constructed t + (constructed t - fraction t n) = (p : ℝ)/(q : ℝ) - fraction t n by ring,
          abs_sub_comm ((p : ℝ)/(q : ℝ)) (constructed t)] at htri
        have hhalf : 1 / ((q : ℝ)*Q t n) = 2 * (1 / (2 * ((q : ℝ)*Q t n))) := by ring
        have herr : 1 / (2 * ((q : ℝ)*Q t n)) ≤ |constructed t - (p : ℝ)/(q : ℝ)| := by linarith [(err t ht n).2]
        apply lt_of_lt_of_le _ herr
        have hfour : 1 / (4 * (q : ℝ)^2) ≤ 1 / (2 * ((q : ℝ)*Q t n)) := by
          apply one_div_le_one_div_of_le (by positivity)
          nlinarith [mul_le_mul_of_nonneg_left hl hqr.le]
        apply lt_of_lt_of_le _ hfour
        have hp : (q : ℝ) ^ (-t) ≤ (q : ℝ) ^ (-(2:ℝ)) := Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
        rw [Real.rpow_neg hqr.le (2 : ℝ), Real.rpow_two] at hp
        have htwo : (2 : ℝ) ^ (-t) ≤ 1 := by
          simpa using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num) (show -t ≤ 0 by linarith)
        have hcc : c ≤ 1/16 := by dsimp [c]; linarith
        calc
          c * (q : ℝ) ^ (-t) ≤ (1/16) * ((q : ℝ)^2)⁻¹ := mul_le_mul hcc hp (by positivity) (by norm_num)
          _ < (1/4) * ((q : ℝ)^2)⁻¹ := mul_lt_mul_of_pos_right (by norm_num) (by positivity)
          _ = 1 / (4 * (q : ℝ)^2) := by ring
    intro p q hq
    rcases lt_or_gt_of_ne hq with h|h
    · simpa using poscase (-p) (-q) (neg_pos.mpr h)
    · exact poscase p q h

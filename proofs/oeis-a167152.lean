import OMAStatements.S_oeis_a167152

namespace OMA.P_oeis_a167152
open OMA.S_oeis_a167152
open scoped Classical

/-- The least natural number with decimal digit sum `n`. -/
private def d (n : ℕ) : ℕ := (n % 9 + 1) * 10 ^ (n / 9) - 1

private theorem d_small {n : ℕ} (h : n < 9) : d n = n := by
  simp [d, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]

private theorem d_shift (n : ℕ) : d (n + 9) = 10 * d n + 9 := by
  unfold d
  have hp : 0 < (10 : ℕ) ^ (n / 9) := by positivity
  rw [show (n + 9) % 9 = n % 9 by omega, show (n + 9) / 9 = n / 9 + 1 by omega,
    pow_succ, ← Nat.mul_assoc]
  have : 0 < (n % 9 + 1) * 10 ^ (n / 9) := by positivity
  omega

private theorem ds_step (m : ℕ) (hm : m ≠ 0) :
    digitSum m = m % 10 + digitSum (m / 10) := by
  unfold digitSum
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hm, List.sum_cons]

private theorem ds_small {m : ℕ} (hm : m < 10) : digitSum m = m := by
  by_cases h : m = 0
  · subst m
    decide
  · simp [digitSum, Nat.digits_of_lt 10 m h hm]

private theorem ds_bound (m : ℕ) : digitSum m ≤ m :=
  Nat.digit_sum_le 10 m

private theorem ds_gap {m : ℕ} (hm : 10 ≤ m) : digitSum m + 9 ≤ m := by
  rw [ds_step m (by omega)]
  have := ds_bound (m / 10)
  omega

private theorem ds_d (n : ℕ) : digitSum (d n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 9
    · rw [d_small hn, ds_small (by omega)]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n-9, by omega⟩
      rw [d_shift, ds_step _ (by omega)]
      rw [show (10 * d k + 9) % 10 = 9 by omega,
        show (10 * d k + 9) / 10 = d k by omega, ih k (by omega)]
      omega

private theorem d_step (n : ℕ) : d n + (if 9 ≤ n then 10 else 1) ≤ d (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 9
    · by_cases hh : n + 1 < 9
      · simp [d_small hn, d_small hh, show ¬ 9 ≤ n by omega]
      · have : n = 8 := by omega
        subst n
        decide
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n-9, by omega⟩
      rw [if_pos (by omega), show k + 9 + 1 = (k + 1) + 9 by omega, d_shift, d_shift]
      have h := ih k (by omega)
      split at h <;> omega

private theorem d_strict : StrictMono d :=
  strictMono_nat_of_lt_succ fun n => by
    have h := d_step n
    split at h <;> omega

private theorem d_gap {n : ℕ} (hn : 10 ≤ n) : n + 3 ≤ d n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 10 + k := ⟨n-10, by omega⟩
  induction k with
  | zero => decide
  | succ k ih =>
    have h := d_strict (show 10 + k < 10 + (k + 1) by omega)
    omega

private theorem d_pack (s r : ℕ) (hr : r ≤ 9) : d (s + r) ≤ 10 * d s + r := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases hs : s < 9
    · rw [d_small hs]
      by_cases hsr : s+r < 9
      · rw [d_small hsr]
        omega
      · have he : s+r = (s+r-9)+9 := by omega
        rw [he, d_shift, d_small (by omega : s+r-9 < 9)]
        omega
    · obtain ⟨k, rfl⟩ : ∃ k, s = k + 9 := ⟨s-9, by omega⟩
      rw [show k+9+r = (k+r)+9 by omega, d_shift, d_shift]
      have h := ih k (by omega)
      omega

private theorem d_min (m : ℕ) : d (digitSum m) ≤ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m = 0
    · subst m
      decide
    · rw [ds_step m hm, Nat.add_comm]
      have h := d_pack (digitSum (m / 10)) (m % 10) (by omega)
      have hh := ih (m / 10) (by omega)
      omega

/-- An index already used as a value requires a prescribed digit sum.
At a fresh index from 10 onward, try the next two integers in order. -/
private noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact if n < 10 ∨ (∃ i : {i : ℕ // 1 ≤ i ∧ i < n}, a i = n) then d n
    else if (∃ i : {i : ℕ // 1 ≤ i ∧ i < n}, a i = n + 1) then n + 2 else n + 1
termination_by n
decreasing_by all_goals exact i.property.2

private def past (n m : ℕ) : Prop := ∃ i, 1 ≤ i ∧ i < n ∧ a i = m

private theorem past_iff (n m : ℕ) :
    (∃ i : {i : ℕ // 1 ≤ i ∧ i < n}, a i = m) ↔ past n m := by
  constructor
  · rintro ⟨⟨i, hi, hin⟩, he⟩
    exact ⟨i, hi, hin, he⟩
  · rintro ⟨i, hi, hin, he⟩
    exact ⟨⟨i, hi, hin⟩, he⟩

private theorem forced {n : ℕ} (h : n < 10 ∨ past n n) : a n = d n := by
  rw [a, past_iff, if_pos h]

private theorem free {n : ℕ} (hn : 10 ≤ n) (h : ¬ past n n) :
    a n = if past n (n + 1) then n + 2 else n + 1 := by
  classical
  conv_lhs => rw [a]
  simp only [past_iff]
  rw [if_neg (not_or_intro (show ¬ n < 10 by omega) h)]

private theorem a_small {n : ℕ} (hn : n < 10) : a n = n := by
  rw [forced (Or.inl hn)]
  by_cases h : n < 9
  · exact d_small h
  · have : n = 9 := by omega
    subst n
    decide

private theorem free_bounds {n : ℕ} (hn : 10 ≤ n) (h : ¬ past n n) :
    n + 1 ≤ a n ∧ a n ≤ n + 2 := by
  rw [free hn h]
  split <;> omega

private theorem a_ge (n : ℕ) : n ≤ a n := by
  by_cases hn : n < 10
  · rw [a_small hn]
  · by_cases h : past n n
    · rw [forced (Or.inr h)]
      have := d_gap (n := n) (by omega)
      omega
    · have := (free_bounds (by omega) h).1
      omega

private theorem a_fresh {n : ℕ} (hn : 1 ≤ n) : ¬ past n (a n) := by
  intro ⟨i, hi, hin, hie⟩
  by_cases hnsmall : n < 10
  · rw [a_small hnsmall, a_small (show i < 10 by omega)] at hie
    omega
  have hn10 : 10 ≤ n := by omega
  by_cases hnused : past n n
  · rw [forced (Or.inr hnused)] at hie
    by_cases hiused : i < 10 ∨ past i i
    · rw [forced hiused] at hie
      have := d_strict hin
      omega
    · have hb := (free_bounds (n := i) (by omega) (fun h => hiused (Or.inr h))).2
      have hg := d_gap hn10
      omega
  · rw [free hn10 hnused] at hie
    split at hie
    next hnext =>
      -- Earlier occurrences of both consecutive values would have to come
      -- from forced indices. Those outputs are at least ten apart.
      obtain ⟨j, hj, hjn, hje⟩ := hnext
      have hi10 : 10 ≤ i := by
        by_contra! hh
        rw [a_small hh] at hie
        omega
      have hj10 : 10 ≤ j := by
        by_contra! hh
        rw [a_small hh] at hje
        omega
      have hiused : past i i := by
        by_contra hh
        have := (free_bounds hi10 hh).2
        omega
      have hjused : past j j := by
        by_contra hh
        have hb := (free_bounds hj10 hh).2
        have hji : j + 1 = n := by omega
        have hp : past j (j + 1) := by
          by_contra h
          rw [free hj10 hh, if_neg h] at hje
          omega
        rw [hji] at hp
        obtain ⟨k, hk, hkj, hke⟩ := hp
        exact hnused ⟨k, hk, by omega, hke⟩
      rw [forced (Or.inr hiused)] at hie
      rw [forced (Or.inr hjused)] at hje
      have hji : j < i := d_strict.lt_iff_lt.mp (by omega)
      have hs := d_step j
      rw [if_pos (by omega)] at hs
      have hm := d_strict.monotone (show j + 1 ≤ i by omega)
      omega
    next hnext =>
      exact hnext ⟨i, hi, hin, hie⟩

private theorem a_valid : Valid a := by
  refine ⟨fun n hn => hn.trans (a_ge n), ?_, ?_⟩
  · intro i hi j hj he
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim (a_fresh hj ⟨i, hi, h, he⟩)
    · exact h
    · exact False.elim (a_fresh hi ⟨j, hj, h, he.symm⟩)
  · intro n hn
    rcases eq_or_lt_of_le (a_ge n) with h | h
    · have hh : a n < 10 := by
        by_contra! hlarge
        have hnlarge : 10 ≤ n := by omega
        by_cases hp : past n n
        · have hf := forced (Or.inr hp)
          have hd := d_gap hnlarge
          omega
        · have hb := (free_bounds hnlarge hp).1
          omega
      rw [a_small hh, ds_small hh]
    · rw [forced (Or.inr ⟨n, hn, h, rfl⟩), ds_d]

private theorem a_earliest : IsLexEarliest a := by
  refine ⟨a_valid, ?_⟩
  intro b hb n hn hagree
  by_cases hs : n < 10
  · rw [a_small hs]
    by_contra! h
    have hk := hb.1 n hn
    have he := hagree (b n) hk h
    rw [a_small (show b n < 10 by omega)] at he
    exact (Nat.ne_of_lt h) (hb.2.1 hk hn he)
  · by_cases hp : past n n
    · obtain ⟨i, hi, hin, hie⟩ := hp
      have hbi := hb.2.2 i hi
      rw [hagree i hi hin, hie] at hbi
      calc
        a n = d n := forced (Or.inr ⟨i, hi, hin, hie⟩)
        _ = d (digitSum (b n)) := congrArg d hbi
        _ ≤ b n := d_min _
    · -- A smaller value would refer back to an index already determined
      -- by the common prefix, or require a fixed point of the digit sum.
      have hge : n + 1 ≤ b n := by
        by_contra! h
        have hk := hb.1 n hn
        rcases eq_or_lt_of_le (show b n ≤ n by omega) with he | he
        · have hd := hb.2.2 n hn
          simp only [he] at hd
          have hg := ds_gap (m := n) (by omega)
          omega
        · have hc := hb.2.2 n hn
          rw [hagree (b n) hk he] at hc
          by_cases hsmall : b n < 10
          · have ha := a_small hsmall
            have hbad : b (b n) = b n := (hagree (b n) hk he).trans ha
            exact (Nat.ne_of_lt he) (hb.2.1 hk hn hbad)
          · by_cases hused : past (b n) (b n)
            · obtain ⟨j, hj, hjk, hje⟩ := hused
              have hbad := (hagree j hj (by omega)).trans hje
              exact (Nat.ne_of_lt (show j < n by omega)) (hb.2.1 hj hn hbad)
            · have hh := free_bounds (by omega) hused
              have hg := ds_gap (m := a (b n)) (by omega)
              omega
      rw [free (by omega) hp]
      split
      next hnext =>
        obtain ⟨i, hi, hin, hie⟩ := hnext
        have hne : b n ≠ n + 1 := by
          intro he
          have hbad := (hagree i hi hin).trans (hie.trans he.symm)
          exact (Nat.ne_of_lt hin) (hb.2.1 hi hn hbad)
        omega
      next => exact hge

end OMA.P_oeis_a167152

theorem OMA.solution : type_of% @OMA.S_oeis_a167152.main := by
  intro b hb
  have he (n : ℕ) (hn : 1 ≤ n) : b n = P_oeis_a167152.a n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hh i (hi : 1 ≤ i) (hin : i < n) := ih i hin hi
      exact le_antisymm
        (hb.2 _ P_oeis_a167152.a_valid n hn fun i hi hin => (hh i hi hin).symm)
        (P_oeis_a167152.a_earliest.2 _ hb.1 n hn hh)
  intro n hn hup
  have hp : ¬ P_oeis_a167152.past n n := by
    rintro ⟨i, hi, hin, hie⟩
    exact hup i hi hin ((he i hi).trans hie)
  rw [he n (by omega), P_oeis_a167152.free hn hp]
  constructor
  · intro h
    rw [if_neg]
    rintro ⟨i, hi, hin, hie⟩
    exact h i hi hin ((he i hi).trans hie)
  · rintro ⟨i, hi, hin, hie⟩
    rw [if_pos]
    exact ⟨i, hi, hin, (he i hi).symm.trans hie⟩

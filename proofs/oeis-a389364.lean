import OMAStatements.S_oeis_a389364

namespace OMA.S_oeis_a389364

def seeds : List ℕ := [19,28,37,46,55,64,73,82,91]

def fastSum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f+1, n => n % 10 + fastSum f (n / 10)

lemma sum_rec (n : ℕ) : digitSum n = n % 10 + digitSum (n / 10) := by
  by_cases h : n = 0
  · subst n
    simp [digitSum]
  · unfold digitSum
    rw [Nat.digits_eq_cons_digits_div (by decide) h, List.sum_cons]

lemma fastSum_eq (k n : ℕ) (h : n < 10 ^ k) : fastSum k n = digitSum n := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    subst n
    simp [fastSum, digitSum]
  | succ k ih =>
    have hq : n / 10 < 10 ^ k :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).2 (by simpa only [pow_succ] using h)
    rw [fastSum, ih _ hq, ← sum_rec]

lemma fastSum_bound (k n : ℕ) : fastSum k n ≤ 9*k := by
  induction k generalizing n with
  | zero => simp [fastSum]
  | succ k ih =>
    rw [fastSum]
    have := Nat.mod_lt n (by decide : 0 < 10)
    have := ih (n/10)
    omega

lemma value_bound (k n : ℕ) (h : n < 10 ^ (k + 1)) :
    n ≤ digitSum n * 10 ^ k := by
  induction k generalizing n with
  | zero =>
    norm_num at h ⊢
    rw [sum_rec n, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    omega
  | succ k ih =>
    have hq : n / 10 < 10 ^ (k+1) :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).2 (by simpa only [pow_succ] using h)
    have hb := Nat.mul_le_mul_right 10 (ih _ hq)
    have hp : 0 < (10:ℕ) ^ (k+1) := by positivity
    have hm := Nat.mul_le_mul_left (n%10) (show 1 ≤ 10 ^ (k+1) by omega)
    calc
      n = n%10 + n/10*10 := by omega
      _ ≤ (n%10) * 10^(k+1) + (digitSum (n/10) * 10^k)*10 :=
        Nat.add_le_add (by simpa using hm) hb
      _ = digitSum n * 10^(k+1) := by rw [sum_rec n, pow_succ 10 k]; ring

lemma sum_shift (n : ℕ) : digitSum (n*10) = digitSum n := by
  rw [sum_rec, Nat.mul_mod_left, Nat.mul_div_cancel _ (by decide : 0 < 10), zero_add]

lemma sum_pow (k : ℕ) : digitSum (10^k) = 1 := by
  induction k with
  | zero => simp [digitSum]
  | succ k ih => rw [pow_succ, sum_shift, ih]

lemma count_eq_len {n : ℕ} (hn : n ≠ 0) : digitCount n = (Nat.digits 10 n).length := by
  unfold digitCount
  apply max_eq_right
  exact Nat.succ_le_of_lt (List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hn))

lemma count_of_bounds {n k : ℕ} (hl : 10^(k+1) ≤ n) (hu : n < 10^(k+2)) :
    digitCount n = k+2 := by
  have hp : 0 < (10:ℕ)^(k+1) := by positivity
  rw [count_eq_len (by omega : n ≠ 0)]
  have h₁ := (Nat.lt_digits_length_iff (by decide : 1 < 10) n).2 hl
  have h₂ := (Nat.digits_length_le_iff (by decide : 1 < 10) n).2 hu
  omega

lemma seed_of_count {n : ℕ} (hc : digitCount n = 2) (hs : digitSum n = 10) : n ∈ seeds := by
  have hn : n ≠ 0 := by rintro rfl; simp [digitCount] at hc
  rw [count_eq_len hn] at hc
  have hlo := (Nat.lt_digits_length_iff (b:=10) (k:=1) (by decide) n).1 (by omega)
  have hhi := (Nat.digits_length_le_iff (b:=10) (k:=2) (by decide) n).1 (by omega)
  have hr : digitSum n = n%10+n/10 := by
    rw [sum_rec n, sum_rec (n/10)]
    have hh : n/10 < 10 := by omega
    rw [Nat.mod_eq_of_lt hh, Nat.div_eq_of_lt hh]
    simp [digitSum]
  simp [seeds]
  omega

lemma seed_basic {n : ℕ} (h : n ∈ seeds) : 10 < n ∧ n < 100 ∧ ¬10 ∣ n ∧ fastSum 2 n = 10 := by
  simp [seeds] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

lemma seed_sum {n : ℕ} (h : n ∈ seeds) : digitSum n = 10 := by
  have b := seed_basic h
  rw [← fastSum_eq 2 n b.2.1]
  exact b.2.2.2

inductive Reach (restricted : Bool) : ℕ → ℕ → Prop
  | base {n} : n ∈ seeds → Reach restricted 0 n
  | step {k n s} : Reach restricted k n → 1 < s → (restricted = true → s ≠ 10) →
      digitSum (n*s) = s → n*s < 10^(k+3) → Reach restricted (k+1) (n*s)

lemma reach_upper {b k n} (h : Reach b k n) : n < 10^(k+2) := by
  cases h with
  | base hn => exact (seed_basic hn).2.1
  | step _ _ _ _ hu => exact hu

lemma reach_lower {b k n} (h : Reach b k n) : 10^(k+1) < n := by
  induction h with
  | base hn => exact (seed_basic hn).1
  | @step k n s hn hs hr hd hu ih =>
    by_contra! hh
    have hne : n*s ≠ 10^(k+1+1) := by
      intro he
      rw [he, sum_pow] at hd
      omega
    have hv := value_bound (k+1) (n*s) (show n*s < 10^(k+1+1) by omega)
    rw [hd, mul_comm s] at hv
    have := Nat.mul_lt_mul_of_pos_right ih (by omega : 0 < s)
    omega

lemma iteration_pow (k : ℕ) : harshadIteration (10^k) = (0,10^k) := by
  rw [harshadIteration, dif_neg]
  intro h
  have hs := h.2
  rw [sum_pow] at hs
  omega

lemma reconstruct {n k r : ℕ} (hi : harshadIteration n = (k,r))
    (hr : r ∈ seeds) (hu : n < 10^(k+2)) : Reach false k n := by
  induction k generalizing n with
  | zero =>
    rw [harshadIteration] at hi
    split at hi
    · have hf := congrArg Prod.fst hi
      change (harshadIteration (n / digitSum n)).1 + 1 = 0 at hf
      omega
    · have he : n = r := congrArg Prod.snd hi
      rw [he]
      exact .base hr
  | succ k ih =>
    rw [harshadIteration] at hi
    split at hi
    next hc =>
      have hf := congrArg Prod.fst hi
      change (harshadIteration (n / digitSum n)).1 + 1 = k+1 at hf
      have hsnd := congrArg Prod.snd hi
      change (harshadIteration (n / digitSum n)).2 = r at hsnd
      have hq : harshadIteration (n / digitSum n) = (k,r) :=
        Prod.ext (by change (harshadIteration (n / digitSum n)).1 = k; omega) hsnd
      have he : (n / digitSum n) * digitSum n = n := Nat.div_mul_cancel hc.1.2
      have hv : (n / digitSum n) * digitSum n ≤ 10^(k+2) * digitSum n := by
        rw [he, mul_comm]
        exact value_bound (k+2) n hu
      have hb : n / digitSum n ≤ 10^(k+2) :=
        Nat.le_of_mul_le_mul_right hv (by have := hc.2; omega)
      have hl : n / digitSum n < 10^(k+2) := by
        by_contra! hh
        have he' : n / digitSum n = 10^(k+2) := by omega
        rw [he', iteration_pow] at hq
        have hqr : 10^(k+2) = r := congrArg Prod.snd hq
        have hs := seed_sum hr
        rw [← hqr, sum_pow] at hs
        omega
      have ht : Reach false (k+1) ((n / digitSum n) * digitSum n) :=
        .step (ih hq hl) hc.2 (by simp) (by rw [he]) (by rw [he]; exact hu)
      rwa [he] at ht
    · have hf := congrArg Prod.fst hi
      change 0 = k+1 at hf
      omega

lemma iteration_step {n s : ℕ} (hn : 0 < n) (hs : 1 < s) (hd : digitSum (n*s) = s) :
    harshadIteration (n*s) = ((harshadIteration n).1+1, (harshadIteration n).2) := by
  have ht : IsHarshad (n*s) ∧ 1 < digitSum (n*s) := by
    refine ⟨⟨Nat.mul_pos hn (by omega), ?_⟩, ?_⟩
    · rw [hd]; exact dvd_mul_left s n
    · rwa [hd]
  rw [harshadIteration, dif_pos ht, hd, Nat.mul_div_cancel _ (by omega : 0 < s)]

lemma reach_iteration {b k n} (h : Reach b k n) :
    ∃ r, harshadIteration n = (k,r) ∧ r ∈ seeds := by
  induction h with
  | base hn =>
    refine ⟨_, ?_, hn⟩
    rw [harshadIteration, dif_neg]
    intro ht
    have hv := ht.1.2
    rw [seed_sum hn] at hv
    exact (seed_basic hn).2.2.1 hv
  | step hn hs hr hd hu ih =>
    obtain ⟨r, hir, hm⟩ := ih
    have hp : 0 < _ := Nat.lt_trans (by positivity) (reach_lower hn)
    exact ⟨r, by rw [iteration_step hp hs hd, hir], hm⟩

lemma reach_term {b k n} (h : Reach b k n) (hk : 0 < k) : IsTerm n := by
  obtain ⟨r, he, hr⟩ := reach_iteration h
  have hc := count_of_bounds (Nat.le_of_lt (reach_lower h)) (reach_upper h)
  have hn : IsHarshad n := by
    cases h with
    | base _ => omega
    | step h hs _ hd _ =>
      have hp : 0 < _ := Nat.lt_trans (by positivity) (reach_lower h)
      refine ⟨Nat.mul_pos hp (by omega), ?_⟩
      rw [hd]
      exact dvd_mul_left _ _
  unfold IsTerm
  rw [he, hc]
  exact ⟨hn, rfl, count_of_bounds (Nat.le_of_lt (seed_basic hr).1) (seed_basic hr).2.1, seed_sum hr⟩

lemma remove_or_restricted {k n} (h : Reach false k n) :
    Reach true k n ∨ ∃ j m, k = j+1 ∧ Reach false j m ∧ n = m*10 := by
  induction h with
  | base hn => exact Or.inl (.base hn)
  | @step k n s h hs hr hd hu ih =>
    by_cases e : s = 10
    · subst s
      exact Or.inr ⟨k,n,rfl,h,rfl⟩
    rcases ih with hn | ⟨j,m,rfl,hm,rfl⟩
    · exact Or.inl (.step hn hs (fun _ => e) hd hu)
    · have he : m*10*s = (m*s)*10 := by ring
      rw [he, sum_shift] at hd
      rw [he, show j+1+3 = (j+3)+1 by omega, pow_succ] at hu
      have hb : m*s < 10^(j+3) := Nat.lt_of_mul_lt_mul_right hu
      exact Or.inr ⟨j+1,m*s,rfl,.step hm hs (by simp) hd hb,he⟩

def prev (k n : ℕ) : List ℕ :=
  (List.range (9*(k+3)+1)).filterMap fun s =>
    let m := n*s
    if 1 < s && s != 10 && m < 10^(k+3) && fastSum (k+3) m == s then some m else none

def levels : ℕ → List ℕ
  | 0 => seeds
  | k+1 => (levels k).flatMap (prev k)

lemma levels_cover {k n} (h : Reach true k n) : n ∈ levels k := by
  induction h with
  | base h => exact h
  | @step k n s h hs hr hd hu ih =>
    have hf := fastSum_eq _ _ hu
    have hb := fastSum_bound (k+3) (n*s)
    rw [hf, hd] at hb
    rw [levels]
    apply List.mem_flatMap.mpr
    refine ⟨n, ih, ?_⟩
    apply List.mem_filterMap.mpr
    refine ⟨s, List.mem_range.mpr (by omega), ?_⟩
    simp [hs, hr rfl, hu, hf, hd]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem levels6 : levels 6 = [74401740] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem levels7 : levels 7 = [] := by
  rw [levels, levels6]
  decide +kernel

lemma restricted_depth {k n} (h : Reach true k n) : k < 7 := by
  induction k generalizing n with
  | zero => decide
  | succ k ih =>
    by_cases e : k+1 = 7
    · have hh := levels_cover h
      rw [e, levels7] at hh
      simp at hh
    · cases h with
      | step hn _ _ _ _ =>
        have := ih hn
        omega

lemma restricted_bound {k n} (h : Reach true k n) : n ≤ 74401740 := by
  have hk := restricted_depth h
  by_cases e : k = 6
  · have hh := levels_cover h
    rw [e, levels6] at hh
    simp at hh
    omega
  · have hu := reach_upper h
    interval_cases k <;> norm_num at hu ⊢ <;> omega

end OMA.S_oeis_a389364

open OMA.S_oeis_a389364

theorem OMA.solution : type_of% @OMA.S_oeis_a389364.main := by
  intro n hn ht
  obtain ⟨hp, hc, hdc, hds⟩ := ht
  have hr := seed_of_count hdc hds
  have hu : n < 10^((harshadIteration n).1+2) := by
    rw [hc, count_eq_len (ne_of_gt hp.1)]
    exact Nat.lt_base_pow_length_digits (by decide)
  have hh := reconstruct (Prod.eta (harshadIteration n)).symm hr hu
  rcases remove_or_restricted hh with h | ⟨j,m,hj,hm,he⟩
  · exact False.elim (Nat.not_lt_of_ge (restricted_bound h) hn)
  · have hmp : 0 < m := Nat.lt_trans (by positivity) (reach_lower hm)
    have hjp : 0 < j := by
      by_contra! hzero
      have hb := reach_upper hm
      rw [show j = 0 by omega] at hb
      norm_num at hb
      omega
    refine ⟨m,1,?_,reach_term hm hjp,by decide,he⟩
    omega

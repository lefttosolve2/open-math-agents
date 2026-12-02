import OMAStatements.S_oeis_a340347

/-!
# Proof of OEIS A340347 Surjectivity

Every lexicographically earliest valid sequence takes every positive integer value.
The proof maintains the invariant that the sown digit prefix has length at most that of the
sequence itself, and constructs a strictly lexicographically smaller valid sequence whenever a
positive integer is omitted.
-/

namespace OMA.S_oeis_a340347.Proof

open OMA.S_oeis_a340347

/-- Decimal digits of a natural number, most significant digit first. -/
private def q0 (n : ℕ) : List ℕ :=
  (Nat.digits 10 n).reverse

/-- Natural number represented by a most-significant-first list of decimal digits. -/
private def q1 (ds : List ℕ) : ℕ :=
  Nat.ofDigits 10 ds.reverse

/-- A non-empty list of base-10 digits with a nonzero leading digit. -/
private def q2 (ds : List ℕ) : Prop :=
  ds ≠ [] ∧ (∀ d ∈ ds, d < 10) ∧ ds.getD 0 0 ≠ 0

/-- Repeat a digit block `t` times. -/
private def q3 (R : List ℕ) : ℕ → List ℕ
  | 0 => []
  | t + 1 => R ++ q3 R t

private lemma q4 {ds₁ ds₂ : List ℕ} {i d : ℕ} (hi : i < ds₁.length) :
    (ds₁ ++ ds₂).getD i d = ds₁.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma q5 {ds₁ ds₂ : List ℕ} {i d : ℕ} (hi : ds₁.length ≤ i) :
    (ds₁ ++ ds₂).getD i d = ds₂.getD (i - ds₁.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private lemma q6 {n : ℕ} (hn : 0 < n) : q2 (q0 n) := by
  have hne : Nat.digits 10 n ≠ [] :=
    Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.ne_of_gt hn)
  have hrev_ne : q0 n ≠ [] := by
    simpa [q0] using hne
  have hlt : ∀ d ∈ q0 n, d < 10 := by
    intro d hd
    simp only [q0, List.mem_reverse] at hd
    exact Nat.digits_lt_base (by norm_num) hd
  have hlast : (Nat.digits 10 n).getLast hne ≠ 0 :=
    Nat.getLast_digit_ne_zero 10 (Nat.ne_of_gt hn)
  have hhead : (q0 n).getD 0 0 ≠ 0 := by
    cases hrev : (Nat.digits 10 n).reverse with
    | nil => exact absurd hrev hrev_ne
    | cons a l =>
      have hlast_eq : (Nat.digits 10 n).getLast hne = a := by
        have h1 : (Nat.digits 10 n).reverse.head (by simp [hrev]) = a := by simp [hrev]
        rw [List.head_reverse] at h1
        exact h1
      simpa [q0, hrev, hlast_eq] using hlast
  exact ⟨hrev_ne, hlt, hhead⟩

private lemma q7 (n : ℕ) : q1 (q0 n) = n := by
  simp [q1, q0, Nat.ofDigits_digits]

private lemma q8 {ds : List ℕ} (h : q2 ds) :
    q0 (q1 ds) = ds := by
  obtain ⟨hne, hlt, hhead⟩ := h
  have hrev_ne : ds.reverse ≠ [] := by simpa using hne
  have hlt_rev : ∀ d ∈ ds.reverse, d < 10 := by
    intro d hd
    exact hlt d (List.mem_reverse.mp hd)
  have hlast : ∀ h' : ds.reverse ≠ [], ds.reverse.getLast h' ≠ 0 := by
    intro h'
    rcases List.exists_cons_of_ne_nil hne with ⟨a, l, rfl⟩
    have hget : (a :: l).reverse.getLast h' = a := by
      simp
    rw [hget]
    simpa using hhead
  have hdig : Nat.digits 10 (Nat.ofDigits 10 ds.reverse) = ds.reverse :=
    Nat.digits_ofDigits 10 (by norm_num) ds.reverse hlt_rev hlast
  simp [q0, q1, hdig]

private lemma q9 (ds₁ ds₂ : List ℕ) :
    q1 (ds₁ ++ ds₂) = q1 ds₁ * 10 ^ ds₂.length + q1 ds₂ := by
  simp only [q1, List.reverse_append, Nat.ofDigits_append, List.length_reverse]
  ring

private lemma q10 {ds : List ℕ} (h : ∀ d ∈ ds, d < 10) :
    q1 ds < 10 ^ ds.length := by
  have hrev : ∀ d ∈ ds.reverse, d < 10 := fun d hd => h d (List.mem_reverse.mp hd)
  simpa [q1, List.length_reverse] using
    Nat.ofDigits_lt_base_pow_length (b := 10) (by norm_num) hrev

private lemma q11 {ds : List ℕ} (h : q2 ds) :
    10 ^ (ds.length - 1) ≤ q1 ds := by
  obtain ⟨hne, _, hhead⟩ := h
  cases hds : ds with
  | nil => exact absurd hds hne
  | cons a l =>
    have ha : 1 ≤ a := by
      have ha0 : a ≠ 0 := by simpa [hds] using hhead
      omega
    have hcalc : q1 (a :: l) = a * 10 ^ l.length + q1 l := by
      have h1 := q9 [a] l
      simpa [q1, Nat.ofDigits_singleton] using h1
    rw [hcalc]
    simp only [List.length_cons, Nat.add_sub_cancel]
    calc
      10 ^ l.length = 1 * 10 ^ l.length := by ring
      _ ≤ a * 10 ^ l.length := Nat.mul_le_mul_right _ ha
      _ ≤ a * 10 ^ l.length + q1 l := Nat.le_add_right _ _

private lemma q12 (k : ℕ) :
    q1 (List.replicate k 0) = 0 := by
  induction k with
  | zero => simp [q1]
  | succ k ih =>
    have h : List.replicate (k + 1) 0 = [0] ++ List.replicate k 0 := rfl
    rw [h, q9, ih]
    simp [q1]

private lemma q13 (k : ℕ) :
    q1 (List.replicate k 9) + 1 = 10 ^ k := by
  induction k with
  | zero => simp [q1]
  | succ k ih =>
    have h : List.replicate (k + 1) 9 = [9] ++ List.replicate k 9 := rfl
    rw [h, q9]
    simp only [List.length_replicate]
    have h9 : q1 [9] = 9 := by simp [q1]
    rw [h9]
    omega

private lemma q14 {n k : ℕ} (hn : 0 < n) (h : n < 10 ^ k) :
    (q0 n).length ≤ k := by
  by_contra hgt
  push Not at hgt
  have h1 : 10 ^ k ≤ 10 ^ ((q0 n).length - 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 10 ^ ((q0 n).length - 1) ≤ q1 (q0 n) :=
    q11 (q6 hn)
  rw [q7] at h2
  omega

private lemma q15 {n k : ℕ} (h : 10 ^ k ≤ n) :
    k + 1 ≤ (q0 n).length := by
  have hn : 0 < n := lt_of_lt_of_le (pow_pos (by norm_num) k) h
  have hlt : n < 10 ^ (q0 n).length := by
    have h1 := q10 (q6 hn).2.1
    simpa [q7] using h1
  by_contra hle
  push Not at hle
  have hpow : 10 ^ (q0 n).length ≤ 10 ^ k :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

private lemma q16 {n : ℕ} (hn : 0 < n) :
    (q0 (n + 1)).length ≤ (q0 n).length + 1 := by
  have hlt : n < 10 ^ (q0 n).length := by
    have h1 := q10 (q6 hn).2.1
    simpa [q7] using h1
  have hlt2 : n + 1 < 10 ^ ((q0 n).length + 1) := by
    have hpow : 10 ^ (q0 n).length + 1 ≤ 10 ^ ((q0 n).length + 1) := by
      have : 10 ^ (q0 n).length * 10 = 10 ^ ((q0 n).length + 1) := by
        rw [pow_succ]
      have hpos : 0 < 10 ^ (q0 n).length := pow_pos (by norm_num) _
      omega
    omega
  exact q14 (Nat.succ_pos n) hlt2

private lemma q17 {n : ℕ} (hn : 0 < n)
    (hhead : (q0 n).getD 0 0 = (q0 (n + 1)).getD 0 0) :
    (q0 (n + 1)).length = (q0 n).length := by
  set L := (q0 n).length
  have hL_pos : 0 < L := List.length_pos_of_ne_nil (q6 hn).1
  have hlt : n < 10 ^ L := by
    have h1 := q10 (q6 hn).2.1
    simpa [q7, L] using h1
  by_cases hlt1 : n + 1 < 10 ^ L
  · have hle : (q0 (n + 1)).length ≤ L :=
      q14 (Nat.succ_pos n) hlt1
    have hge : L ≤ (q0 (n + 1)).length := by
      have hpow : 10 ^ (L - 1) ≤ n := by
        have h1 := q11 (q6 hn)
        simpa [q7, L] using h1
      have h2 := q15 (n := n + 1) (le_trans hpow (Nat.le_succ n))
      omega
    omega
  · have heq : n + 1 = 10 ^ L := by omega
    have h10 : q0 (n + 1) = 1 :: List.replicate L 0 := by
      have hv : q2 (1 :: List.replicate L 0) := by
        refine ⟨by simp, ?_, by simp⟩
        intro d hd
        simp only [List.mem_cons, List.mem_replicate] at hd
        rcases hd with rfl | ⟨_, rfl⟩ <;> norm_num
      have hval : q1 (1 :: List.replicate L 0) = n + 1 := by
        have h1 : 1 :: List.replicate L 0 = [1] ++ List.replicate L 0 := rfl
        rw [h1, q9, q12]
        simp [q1, heq]
      simpa [hval] using q8 hv
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hL_pos)
    have hn9 : q0 n = List.replicate L 9 := by
      have hv : q2 (List.replicate L 9) := by
        refine ⟨?_, ?_, ?_⟩
        · simp [Nat.ne_of_gt hL_pos]
        · intro d hd
          simp only [List.mem_replicate] at hd
          rcases hd with ⟨_, rfl⟩
          norm_num
        · simp [hk]
      have hval : q1 (List.replicate L 9) = n := by
        have h9 := q13 L
        omega
      simpa [hval] using q8 hv
    rw [hn9, h10, hk] at hhead
    simp at hhead

private lemma q18 (R : List ℕ) (t : ℕ) :
    R ++ q3 R t = q3 R t ++ R := by
  induction t with
  | zero => simp [q3]
  | succ t ih =>
    simp only [q3]
    calc
      R ++ (R ++ q3 R t) = R ++ (q3 R t ++ R) := by rw [ih]
      _ = (R ++ q3 R t) ++ R := by rw [List.append_assoc]

private lemma q19 (R : List ℕ) (t : ℕ) :
    (q3 R t).length = t * R.length := by
  induction t with
  | zero => simp [q3]
  | succ t ih =>
    simp only [q3, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

private lemma q20 {ds₁ ds₂ : List ℕ}
    (h₁ : q2 ds₁) (h₂ : ∀ d ∈ ds₂, d < 10) :
    q2 (ds₁ ++ ds₂) := by
  refine ⟨by simp [h₁.1], ?_, ?_⟩
  · intro d hd
    rcases List.mem_append.mp hd with hd₁ | hd₂
    · exact h₁.2.1 d hd₁
    · exact h₂ d hd₂
  · rw [q4 (List.length_pos_of_ne_nil h₁.1)]
    exact h₁.2.2

private lemma q21 {R : List ℕ} (hR : q2 R) :
    ∀ {t : ℕ}, 0 < t → q2 (q3 R t)
  | 0, ht => by omega
  | 1, _ => by simpa [q3] using hR
  | t + 2, _ => by
    have ih : q2 (q3 R (t + 1)) :=
      q21 hR (Nat.succ_pos t)
    have hlt : ∀ d ∈ q3 R (t + 1), d < 10 := ih.2.1
    simpa [q3] using q20 hR hlt

/-- Given a valid digit buffer `R` and bound `B`, returns `(x, R')` with `B < x`, `q2 R'`,
and `R ++ q0 x = q0 (x + 1) ++ R'`. -/
private def q22 (R : List ℕ) (B : ℕ) : ℕ × List ℕ :=
  let L := R.length
  let r := q1 R
  let P := q3 R (B + 1)
  if 10 ^ (L - 1) < r then
    let R' := q0 (r - 1)
    (q1 (P ++ R'), R')
  else
    let R' := List.replicate L 9
    (q1 (P ++ (0 :: R')), R')

private lemma q23 {R : List ℕ} (hR : q2 R) (B : ℕ) :
    let res := q22 R B
    B < res.1 ∧ q2 res.2 ∧ R ++ q0 res.1 = q0 (res.1 + 1) ++ res.2 := by
  dsimp only [q22]
  set L := R.length
  set r := q1 R
  set P := q3 R (B + 1)
  have hL_pos : 0 < L := List.length_pos_of_ne_nil hR.1
  have hr_ge : 10 ^ (L - 1) ≤ r := q11 hR
  have hr_lt : r < 10 ^ L := q10 hR.2.1
  have hP_valid : q2 P := q21 hR (Nat.succ_pos B)
  have hP_len : P.length = (B + 1) * L := q19 R (B + 1)
  have hB_lt_pow : B < 10 ^ B := Nat.lt_pow_self (by norm_num : 1 < 10)
  have hB_le_P : B ≤ P.length - 1 := by
    have h1 : B + 1 ≤ (B + 1) * L := Nat.le_mul_of_pos_right (B + 1) hL_pos
    omega
  by_cases hgt : 10 ^ (L - 1) < r
  · simp only [hgt, ↓reduceIte]
    set R' := q0 (r - 1)
    have hr1_pos : 0 < r - 1 :=
      lt_of_lt_of_le (pow_pos (by norm_num : 0 < 10) (L - 1)) (by omega)
    have hR'_valid : q2 R' := q6 hr1_pos
    have hR'_len : R'.length = L := by
      have hle : R'.length ≤ L := q14 hr1_pos (by omega)
      have hge : L ≤ R'.length := by
        have h2 := q15 (n := r - 1) (k := L - 1) (by omega)
        dsimp only [R'] at h2 ⊢
        omega
      omega
    have hR'_val : q1 R' = r - 1 := q7 (r - 1)
    have hPR'_valid : q2 (P ++ R') := q20 hP_valid hR'_valid.2.1
    have hPR_valid : q2 (P ++ R) := q20 hP_valid hR.2.1
    have hx_digits : q0 (q1 (P ++ R')) = P ++ R' := q8 hPR'_valid
    have hx_gt : B < q1 (P ++ R') := by
      have h1 : 10 ^ B ≤ 10 ^ ((P ++ R').length - 1) := by
        apply Nat.pow_le_pow_right (by norm_num)
        simp only [List.length_append]
        omega
      exact lt_of_lt_of_le hB_lt_pow (le_trans h1 (q11 hPR'_valid))
    have hx1_val : q1 (P ++ R') + 1 = q1 (P ++ R) := by
      rw [q9, q9, hR'_len, hR'_val]
      change q1 P * 10 ^ L + (r - 1) + 1 = q1 P * 10 ^ L + r
      omega
    have hx1_digits : q0 (q1 (P ++ R') + 1) = P ++ R := by
      rw [hx1_val]
      exact q8 hPR_valid
    refine ⟨hx_gt, hR'_valid, ?_⟩
    rw [hx_digits, hx1_digits]
    have hcomm : R ++ P = P ++ R := q18 R (B + 1)
    calc
      R ++ (P ++ R') = (R ++ P) ++ R' := by rw [List.append_assoc]
      _ = (P ++ R) ++ R' := by rw [hcomm]
  · simp only [hgt, ↓reduceIte]
    set R' := List.replicate L 9
    have hR'_valid : q2 R' := by
      refine ⟨?_, ?_, ?_⟩
      · simp [R', Nat.ne_of_gt hL_pos]
      · intro d hd
        simp only [R', List.mem_replicate] at hd
        rcases hd with ⟨_, rfl⟩
        norm_num
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hL_pos)
        simp [R', hk]
    have h0R'_lt : ∀ d ∈ 0 :: R', d < 10 := by
      intro d hd
      simp only [List.mem_cons] at hd
      rcases hd with rfl | hd'
      · norm_num
      · exact hR'_valid.2.1 d hd'
    have hP0R'_valid : q2 (P ++ (0 :: R')) := q20 hP_valid h0R'_lt
    have hPR0_valid : q2 ((P ++ R) ++ [0]) := by
      have hPR_valid : q2 (P ++ R) := q20 hP_valid hR.2.1
      exact q20 hPR_valid (by intro d hd; simp only [List.mem_singleton] at hd; subst hd; norm_num)
    have hx_digits : q0 (q1 (P ++ (0 :: R'))) = P ++ (0 :: R') :=
      q8 hP0R'_valid
    have hx_gt : B < q1 (P ++ (0 :: R')) := by
      have h1 : 10 ^ B ≤ 10 ^ ((P ++ (0 :: R')).length - 1) := by
        apply Nat.pow_le_pow_right (by norm_num)
        simp only [List.length_append, List.length_cons]
        omega
      exact lt_of_lt_of_le hB_lt_pow (le_trans h1 (q11 hP0R'_valid))
    have h0R'_val : q1 (0 :: R') + 1 = 10 ^ L := by
      have h1 : 0 :: R' = [0] ++ R' := rfl
      rw [h1, q9]
      have h0 : q1 [0] = 0 := by simp [q1]
      rw [h0, zero_mul, zero_add]
      simpa [R'] using q13 L
    have hr_eq : r = 10 ^ (L - 1) := by omega
    have hpowL : 10 ^ (L - 1) * 10 = 10 ^ L := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hL_pos)
      rw [hk, Nat.succ_sub_one, pow_succ]
    have hx1_val : q1 (P ++ (0 :: R')) + 1 = q1 ((P ++ R) ++ [0]) := by
      have hlen0R' : (0 :: R').length = L + 1 := by simp [R']
      have h1 : q1 (P ++ (0 :: R')) + 1 = q1 P * 10 ^ (L + 1) + 10 ^ L := by
        rw [q9, hlen0R']
        omega
      have h2 : q1 ((P ++ R) ++ [0]) = (q1 P * 10 ^ L + r) * 10 := by
        rw [q9, q9]
        have h0 : q1 [0] = 0 := by simp [q1]
        simp [h0, L, r]
      rw [h1, h2, hr_eq, pow_succ]
      nlinarith [hpowL]
    have hx1_digits : q0 (q1 (P ++ (0 :: R')) + 1) = (P ++ R) ++ [0] := by
      rw [hx1_val]
      exact q8 hPR0_valid
    refine ⟨hx_gt, hR'_valid, ?_⟩
    rw [hx_digits, hx1_digits]
    have hcomm : R ++ P = P ++ R := q18 R (B + 1)
    have h0R' : 0 :: R' = [0] ++ R' := rfl
    rw [h0R']
    simp only [← List.append_assoc, hcomm]

/-- Predicate characterizing non-pit indices of `a`. -/
private def q24 (a : ℕ → ℕ) (i : ℕ) : Prop :=
  ∀ k, pit a k ≠ i

/-- Number of non-pit indices strictly below `N`. -/
private noncomputable def q25 (a : ℕ → ℕ) (N : ℕ) : ℕ :=
  @Nat.count (q24 a) (Classical.decPred _) N

private lemma q26 {a : ℕ → ℕ} (ha : ∀ n, 0 < a n) : StrictMono (pit a) := by
  refine strictMono_nat_of_lt_succ ?_
  intro k
  have hk := ha (pit a k)
  simp only [pit]
  omega

private lemma q27 {a : ℕ → ℕ} (ha : ∀ n, 0 < a n) (k : ℕ) :
    q24 a (pit a k + 1) := by
  intro j hjk
  have hmono := q26 ha
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · have : pit a j < pit a k := hmono hlt
    omega
  · omega
  · have hle : pit a (k + 1) ≤ pit a j := hmono.monotone hgt
    have hk_pos : 0 < a (pit a k) := ha (pit a k)
    simp only [pit] at hle
    omega

private lemma q28 {a : ℕ → ℕ} (ha : ∀ n, 0 < a n) :
    {i | q24 a i}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k => pit a k + 1) ?_ ?_
  · intro j k hjk
    dsimp only at hjk
    exact (q26 ha).injective (by omega)
  · intro k
    exact q27 ha k

private lemma q29 (a : ℕ → ℕ) : q25 a 0 = 0 := by
  simp [q25, Nat.count_zero]

private lemma q30 {a : ℕ → ℕ} {N : ℕ} (h : q24 a N) :
    q25 a (N + 1) = q25 a N + 1 := by
  let _ := Classical.decPred (q24 a)
  change Nat.count (q24 a) (N + 1) = Nat.count (q24 a) N + 1
  rw [Nat.count_succ, if_pos h]

private lemma q31 {a : ℕ → ℕ} {N : ℕ} (h : ¬ q24 a N) :
    q25 a (N + 1) = q25 a N := by
  let _ := Classical.decPred (q24 a)
  change Nat.count (q24 a) (N + 1) = Nat.count (q24 a) N
  simp [Nat.count_succ, h]

private lemma q32 (a : ℕ → ℕ) : Monotone (q25 a) := by
  let _ := Classical.decPred (q24 a)
  exact Nat.count_monotone (q24 a)

private lemma q33 (a : ℕ → ℕ) (n : ℕ) : 0 < sown a n := by
  simp [sown]

private lemma q34 {a : ℕ → ℕ} {N : ℕ} (h : q24 a N) :
    sown a (q25 a N) = a N + 1 := by
  let _ := Classical.decPred (q24 a)
  change a (Nat.nth (q24 a) (Nat.count (q24 a) N)) + 1 = a N + 1
  rw [Nat.nth_count h]

private lemma q35 {a : ℕ → ℕ} (ha : ∀ n, 0 < a n) (k : ℕ) :
    q25 a (Nat.nth (q24 a) k + 1) = k + 1 := by
  let _ := Classical.decPred (q24 a)
  have hmem : q24 a (Nat.nth (q24 a) k) :=
    Nat.nth_mem_of_infinite (q28 ha) k
  rw [q30 hmem]
  change Nat.count (q24 a) (Nat.nth (q24 a) k) + 1 = k + 1
  rw [Nat.count_nth_of_infinite (q28 ha) k]

private lemma q36 (f : ℕ → ℕ) : digitList f 0 = [] := by
  simp [digitList]

private lemma q37 (f : ℕ → ℕ) (N : ℕ) :
    digitList f (N + 1) = digitList f N ++ q0 (f N) := by
  simp [digitList, List.range_succ, List.flatMap_append, q0]

private lemma q38 {f : ℕ → ℕ} (hf : ∀ n, 0 < f n) (N : ℕ) :
    ∀ d ∈ digitList f N, d < 10 := by
  induction N with
  | zero => simp [q36]
  | succ N ih =>
    intro d hd
    rw [q37, List.mem_append] at hd
    rcases hd with h1 | h2
    · exact ih d h1
    · exact (q6 (hf N)).2.1 d h2

private lemma q39 {f : ℕ → ℕ} (hf : ∀ n, 0 < f n) :
    ∀ N, N ≤ (digitList f N).length
  | 0 => by simp [q36]
  | N + 1 => by
    have ih := q39 hf N
    have hpos : 0 < (q0 (f N)).length :=
      List.length_pos_of_ne_nil (q6 (hf N)).1
    rw [q37, List.length_append]
    omega

private lemma q40 (f : ℕ → ℕ) {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    ∃ suf, digitList f N₂ = digitList f N₁ ++ suf := by
  induction N₂ with
  | zero =>
    have h0 : N₁ = 0 := by omega
    subst h0
    exact ⟨[], by simp⟩
  | succ N₂ ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact ⟨[], by simp⟩
    · obtain ⟨suf, hsuf⟩ := ih (Nat.lt_succ_iff.mp hlt)
      exact ⟨suf ++ q0 (f N₂), by rw [q37, hsuf, List.append_assoc]⟩

private lemma q41 {f : ℕ → ℕ} (hf : ∀ n, 0 < f n) {k N : ℕ}
    (hk : k < (digitList f N).length) :
    (digitList f N).getD k 0 = digitAt f k := by
  simp only [digitAt]
  have hle_N : N ≤ (digitList f N).length := q39 hf N
  by_cases h : N ≤ k + 1
  · obtain ⟨suf, hsuf⟩ := q40 f h
    rw [hsuf, q4 hk]
  · have hle : k + 1 ≤ N := by omega
    have hk_len : k < (digitList f (k + 1)).length := by
      have := q39 hf (k + 1)
      omega
    obtain ⟨suf, hsuf⟩ := q40 f hle
    rw [hsuf, q4 hk_len]

private lemma q42 {f : ℕ → ℕ} (hf : ∀ n, 0 < f n) (N : ℕ) :
    digitAt f (digitList f N).length = (q0 (f N)).getD 0 0 := by
  set k := (digitList f N).length
  have hk_lt : k < (digitList f (N + 1)).length := by
    have hpos : 0 < (q0 (f N)).length :=
      List.length_pos_of_ne_nil (q6 (hf N)).1
    rw [q37, List.length_append]
    omega
  rw [← q41 hf hk_lt, q37, q5 (le_refl k)]
  simp [k]

private lemma q43 {f g : ℕ → ℕ} (hf : ∀ n, 0 < f n)
    (hg : ∀ n, 0 < g n) (hdig : ∀ k, digitAt f k = digitAt g k) {N M : ℕ}
    (hlen : (digitList g M).length ≤ (digitList f N).length) :
    ∃ R, digitList f N = digitList g M ++ R := by
  refine ⟨(digitList f N).drop (digitList g M).length, ?_⟩
  refine List.ext_getElem ?_ ?_
  · simp [hlen]
  · intro i hi₁ hi₂
    have hi_f : i < (digitList f N).length := hi₁
    by_cases him : i < (digitList g M).length
    · have hget_r :
          (digitList g M ++ (digitList f N).drop (digitList g M).length)[i] =
            (digitList g M)[i] :=
        List.getElem_append_left him
      rw [hget_r]
      have h1 : (digitList f N)[i] = (digitList f N).getD i 0 :=
        (List.getD_eq_getElem (digitList f N) 0 hi_f).symm
      have h2 : (digitList g M)[i] = (digitList g M).getD i 0 :=
        (List.getD_eq_getElem (digitList g M) 0 him).symm
      rw [h1, h2, q41 hf hi_f, q41 hg him, hdig]
    · have him_le : (digitList g M).length ≤ i := by omega
      rw [List.getElem_append_right him_le, List.getElem_drop]
      congr 1
      omega

private lemma q44 (a : ℕ → ℕ) (k : ℕ) : pit a k < pit a (k + 1) := by
  simp only [pit]
  omega

private lemma q45 (a : ℕ → ℕ) : Monotone (pit a) := by
  intro j k hjk
  induction hjk with
  | refl => exact le_refl _
  | step _ ih => exact le_trans ih (le_of_lt (q44 a _))

private lemma q46 {a c : ℕ → ℕ} {K : ℕ}
    (hagree : ∀ i < pit a K, c i = a i) :
    ∀ {k : ℕ}, k ≤ K → pit c k = pit a k
  | 0, _ => rfl
  | k + 1, hk => by
    have hk_le : k ≤ K := by omega
    have ih : pit c k = pit a k := q46 hagree hk_le
    have hlt : pit a k < pit a K :=
      lt_of_lt_of_le (q44 a k) (q45 a hk)
    simp only [pit, ih, hagree (pit a k) hlt]

private lemma q47 {a c : ℕ → ℕ} {K : ℕ}
    (ha : ∀ n, 0 < a n) (hc : ∀ n, 0 < c n)
    (hagree : ∀ i < pit a K, c i = a i) {i : ℕ} (hi : i < pit a K) :
    q24 c i ↔ q24 a i := by
  constructor
  · intro hci k hki
    by_cases hk : k ≤ K
    · exact hci k (by rw [q46 hagree hk]; exact hki)
    · have hle : pit a K ≤ pit a k := (q26 ha).monotone (by omega)
      omega
  · intro hai k hki
    by_cases hk : k ≤ K
    · exact hai k (by rw [← q46 hagree hk]; exact hki)
    · have hle : pit c K ≤ pit c k := (q26 hc).monotone (by omega)
      rw [q46 hagree (le_refl K)] at hle
      omega

private lemma q48 {a c : ℕ → ℕ} {K : ℕ}
    (ha : ∀ n, 0 < a n) (hc : ∀ n, 0 < c n)
    (hagree : ∀ i < pit a K, c i = a i) :
    ∀ {N : ℕ}, N ≤ pit a K → q25 c N = q25 a N
  | 0, _ => by simp [q29]
  | N + 1, hN => by
    have ih := q48 ha hc hagree (by omega : N ≤ pit a K)
    have hiff := q47 ha hc hagree (by omega : N < pit a K)
    by_cases h : q24 a N
    · rw [q30 (hiff.mpr h), q30 h, ih]
    · rw [q31 (fun hcN => h (hiff.mp hcN)),
        q31 h, ih]

private lemma q49 {a : ℕ → ℕ} (ha : ∀ n, 0 < a n) {N j : ℕ}
    (hj : j < q25 a N) : Nat.nth (q24 a) j < N := by
  let _ := Classical.decPred (q24 a)
  by_contra hge
  push Not at hge
  have hle : j + 1 ≤ Nat.count (q24 a) (Nat.nth (q24 a) j + 1) := by
    change j + 1 ≤ q25 a (Nat.nth (q24 a) j + 1)
    rw [q35 ha j]
  have hle2 : Nat.count (q24 a) (Nat.nth (q24 a) j) = j :=
    Nat.count_nth_of_infinite (q28 ha) j
  have hle3 : Nat.count (q24 a) N ≤ Nat.count (q24 a) (Nat.nth (q24 a) j) :=
    Nat.count_monotone (q24 a) hge
  change j < Nat.count (q24 a) N at hj
  omega

private lemma q50 {a c : ℕ → ℕ} {K : ℕ}
    (ha : ∀ n, 0 < a n) (hc : ∀ n, 0 < c n)
    (hagree : ∀ i < pit a K, c i = a i) {j : ℕ}
    (hj : j < q25 a (pit a K)) : sown c j = sown a j := by
  have hi_lt : Nat.nth (q24 a) j < pit a K :=
    q49 ha hj
  have hnth_eq : Nat.nth (q24 c) j = Nat.nth (q24 a) j := by
    let _ := Classical.decPred (q24 a)
    let _ := Classical.decPred (q24 c)
    have hmem_a : q24 a (Nat.nth (q24 a) j) :=
      Nat.nth_mem_of_infinite (q28 ha) j
    have hmem_c : q24 c (Nat.nth (q24 a) j) :=
      (q47 ha hc hagree hi_lt).mpr hmem_a
    have hcount_c : Nat.count (q24 c) (Nat.nth (q24 a) j) = j := by
      change q25 c (Nat.nth (q24 a) j) = j
      rw [q48 ha hc hagree (le_of_lt hi_lt)]
      exact Nat.count_nth_of_infinite (q28 ha) j
    have hnth_c := Nat.nth_count hmem_c
    rw [hcount_c] at hnth_c
    exact hnth_c
  change c (Nat.nth (q24 c) j) + 1 = a (Nat.nth (q24 a) j) + 1
  rw [hnth_eq, hagree _ hi_lt]

private lemma q51 {f g : ℕ → ℕ} :
    ∀ {N : ℕ}, (∀ i < N, f i = g i) → digitList f N = digitList g N
  | 0, _ => by simp [q36]
  | N + 1, h => by
    have ih := q51 (fun i hi => h i (Nat.lt_succ_of_lt hi))
    rw [q37, q37, ih, h N (Nat.lt_succ_self N)]

private lemma q52 {a : ℕ → ℕ} (ha : Valid a) :
    ∀ N : ℕ, (digitList (sown a) (q25 a N)).length ≤ (digitList a N).length
  | 0 => by simp [q29, q36]
  | N + 1 => by
    have ih := q52 ha N
    by_cases hnp : q24 a N
    · rw [q30 hnp, q37, q37,
        List.length_append, List.length_append, q34 hnp]
      rcases lt_or_eq_of_le ih with hlt | heq
      · have hlen := q16 (ha.1 N)
        omega
      · have hhead_a : digitAt a (digitList a N).length = (q0 (a N)).getD 0 0 :=
          q42 ha.1 N
        have hhead_b :
            digitAt (sown a) (digitList (sown a) (q25 a N)).length =
              (q0 (a N + 1)).getD 0 0 := by
          simpa [q34 hnp] using q42 (q33 a) (q25 a N)
        have hhead_eq : (q0 (a N)).getD 0 0 = (q0 (a N + 1)).getD 0 0 := by
          rw [← hhead_a, ← hhead_b, heq, ha.2.2]
        have hlen := q17 (ha.1 N) hhead_eq
        omega
    · rw [q31 hnp, q37, List.length_append]
      omega

private lemma q53 {a : ℕ → ℕ} (ha : Valid a) (m : ℕ) :
    ∃ K, m < a (pit a K) := by
  by_contra hle
  push Not at hle
  have hinj : Set.InjOn (fun k => a (pit a k)) (Finset.range (m + 2) : Set ℕ) := by
    intro x _ y _ hxy
    exact (q26 ha.1).injective (ha.2.1 hxy)
  have himage : (Finset.range (m + 2)).image (fun k => a (pit a k)) ⊆ Finset.range (m + 1) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hle k))
  have hcard1 : ((Finset.range (m + 2)).image (fun k => a (pit a k))).card = m + 2 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hcard2 := Finset.card_le_card himage
  rw [hcard1, Finset.card_range] at hcard2
  omega

private lemma q54 {a : ℕ → ℕ} (ha : Valid a) (p : ℕ) {m : ℕ} (hm : 0 < m) :
    ∃ R, q2 R ∧
      digitList a p ++ q0 m = digitList (sown a) (q25 a p) ++ R := by
  have hlen : (digitList (sown a) (q25 a p)).length ≤ (digitList a p).length :=
    q52 ha p
  obtain ⟨R₀, hR₀⟩ := q43 ha.1 (q33 a) ha.2.2 hlen
  refine ⟨R₀ ++ q0 m, ?_, ?_⟩
  · have hm_valid : q2 (q0 m) := q6 hm
    have hne : R₀ ++ q0 m ≠ [] := by simp [hm_valid.1]
    have hlt : ∀ d ∈ R₀ ++ q0 m, d < 10 := by
      intro d hd
      rcases List.mem_append.mp hd with hd₀ | hdm
      · have hd_a : d ∈ digitList a p := by rw [hR₀]; exact List.mem_append_right _ hd₀
        exact q38 ha.1 p d hd_a
      · exact hm_valid.2.1 d hdm
    have hhead : (R₀ ++ q0 m).getD 0 0 ≠ 0 := by
      cases hR₀_eq : R₀ with
      | nil =>
        simpa using hm_valid.2.2
      | cons d rest =>
        rw [q4 (by simp)]
        have hpos_len : (digitList (sown a) (q25 a p)).length < (digitList a p).length := by
          rw [hR₀, hR₀_eq, List.length_append]
          simp
        have hget_a :
            (digitList a p).getD (digitList (sown a) (q25 a p)).length 0 = d := by
          rw [hR₀, hR₀_eq, q5 (le_refl _)]
          simp
        have hdig_a :
            digitAt a (digitList (sown a) (q25 a p)).length = d := by
          rw [← q41 ha.1 hpos_len, hget_a]
        have hdig_b :
            digitAt (sown a) (digitList (sown a) (q25 a p)).length =
              (q0 (sown a (q25 a p))).getD 0 0 :=
          q42 (q33 a) (q25 a p)
        have hd_eq : (q0 (sown a (q25 a p))).getD 0 0 = d := by
          rw [← hdig_b, ← ha.2.2, hdig_a]
        have hd_ne : d ≠ 0 := by
          rw [← hd_eq]
          exact (q6 (q33 a (q25 a p))).2.2
        simpa using hd_ne
    exact ⟨hne, hlt, hhead⟩
  · rw [hR₀, List.append_assoc]

/-- State for extending a modified prefix into a valid strictly increasing tail. -/
private structure q55 where
  rem : ℕ
  bound : ℕ
  buf : List ℕ

/-- One step of the extension state machine. -/
private def q56 (st : q55) : ℕ × q55 :=
  match st.rem with
  | 0 =>
    let x := st.bound + 1
    (x, ⟨x, x, st.buf ++ q0 x⟩)
  | _ + 1 =>
    let res := q22 st.buf st.bound
    (res.1, ⟨st.rem - 1, res.1, res.2⟩)

private def q57 (init : q55) : ℕ → q55
  | 0 => init
  | s + 1 => (q56 (q57 init s)).2

private def q58 (init : q55) (s : ℕ) : ℕ :=
  (q56 (q57 init s)).1

private lemma q59 {init : q55} (hinit : q2 init.buf) :
    ∀ s, q2 (q57 init s).buf
  | 0 => hinit
  | s + 1 => by
    have ih := q59 hinit s
    change q2 (q56 (q57 init s)).2.buf
    cases hrem : (q57 init s).rem with
    | zero =>
      simp only [q56, hrem]
      exact q20 ih (q6 (Nat.succ_pos _)).2.1
    | succ r =>
      simp only [q56, hrem]
      exact (q23 ih (q57 init s).bound).2.1

private lemma q60 {init : q55} (hinit : q2 init.buf) (s : ℕ) :
    (q57 init s).bound < q58 init s := by
  have hbuf := q59 hinit s
  change (q57 init s).bound < (q56 (q57 init s)).1
  cases hrem : (q57 init s).rem with
  | zero =>
    simp only [q56, hrem]
    omega
  | succ r =>
    simp only [q56, hrem]
    exact (q23 hbuf (q57 init s).bound).1

private lemma q61 (init : q55) (s : ℕ) :
    (q57 init (s + 1)).bound = q58 init s := by
  change (q56 (q57 init s)).2.bound = (q56 (q57 init s)).1
  cases hrem : (q57 init s).rem with
  | zero => simp [q56, hrem]
  | succ r => simp [q56, hrem]

private lemma q62 {init : q55} (hinit : q2 init.buf) :
    StrictMono (fun s => (q57 init s).bound) := by
  refine strictMono_nat_of_lt_succ ?_
  intro s
  rw [q61]
  exact q60 hinit s

private lemma q63 {init : q55} (hinit : q2 init.buf) :
    StrictMono (q58 init) := by
  intro s₁ s₂ hs
  have h1 : q58 init s₁ = (q57 init (s₁ + 1)).bound := (q61 init s₁).symm
  have h2 : (q57 init (s₁ + 1)).bound ≤ (q57 init s₂).bound :=
    (q62 hinit).monotone hs
  exact lt_of_le_of_lt (by rw [h1]; exact h2) (q60 hinit s₂)

private lemma q64 (init : q55) (hinit : q2 init.buf) (s : ℕ) :
    init.bound < q58 init s := by
  have hle : init.bound ≤ (q57 init s).bound :=
    (q62 hinit).monotone (Nat.zero_le s)
  exact lt_of_le_of_lt hle (q60 hinit s)

theorem surjectivity_proof : ∀ a : ℕ → ℕ, IsLexEarliest a → ∀ m : ℕ, 0 < m → ∃ n, a n = m := by
  intro a ha_lex m hm
  by_contra hmiss
  push Not at hmiss
  obtain ⟨K, hK⟩ := q53 ha_lex.1 m
  set p := pit a K
  obtain ⟨R, hR_valid, hR_eq⟩ := q54 ha_lex.1 p hm
  set B₀ := max m ((Finset.range p).sup a)
  set init : q55 := ⟨m, B₀, R⟩
  let c : ℕ → ℕ := fun n =>
    if n < p then a n else if n = p then m else q58 init (n - (p + 1))
  have hc_agree : ∀ i < p, c i = a i := fun i hi => if_pos hi
  have hc_p : c p = m := by simp [c]
  have hc_gt : ∀ s : ℕ, c (p + 1 + s) = q58 init s := by
    intro s
    have h1 : ¬ (p + 1 + s < p) := by omega
    have h2 : p + 1 + s ≠ p := by omega
    simp only [c, h1, ↓reduceIte, h2]
    congr 1
    omega
  have hm_le_B₀ : m ≤ B₀ := le_max_left _ _
  have ha_le_B₀ : ∀ i < p, a i ≤ B₀ := fun i hi =>
    le_trans (Finset.le_sup (f := a) (Finset.mem_range.mpr hi)) (le_max_right _ _)
  have hc_pos : ∀ n, 0 < c n := by
    intro n
    by_cases hlt : n < p
    · rw [hc_agree n hlt]; exact ha_lex.1.1 n
    · by_cases heq : n = p
      · subst heq; rw [hc_p]; exact hm
      · have hs : n = p + 1 + (n - (p + 1)) := by omega
        rw [hs, hc_gt]
        exact lt_of_le_of_lt (Nat.zero_le _) (q64 init hR_valid _)
  have hc_inj : Function.Injective c := by
    intro n₁ n₂ hn
    rcases lt_trichotomy n₁ p with h₁ | rfl | h₁ <;>
      rcases lt_trichotomy n₂ p with h₂ | rfl | h₂
    · rw [hc_agree n₁ h₁, hc_agree n₂ h₂] at hn
      exact ha_lex.1.2.1 hn
    · rw [hc_agree n₁ h₁, hc_p] at hn
      exact absurd hn (hmiss n₁)
    · have hs₂ : n₂ = p + 1 + (n₂ - (p + 1)) := by omega
      rw [hc_agree n₁ h₁, hs₂, hc_gt] at hn
      have hB : B₀ < q58 init (n₂ - (p + 1)) := q64 init hR_valid (n₂ - (p + 1))
      have hlt := lt_of_le_of_lt (ha_le_B₀ n₁ h₁) hB
      omega
    · rw [hc_p, hc_agree n₂ h₂] at hn
      exact absurd hn.symm (hmiss n₂)
    · rfl
    · have hs₂ : n₂ = p + 1 + (n₂ - (p + 1)) := by omega
      rw [hc_p, hs₂, hc_gt] at hn
      have hB : B₀ < q58 init (n₂ - (p + 1)) := q64 init hR_valid (n₂ - (p + 1))
      have hlt := lt_of_le_of_lt hm_le_B₀ hB
      omega
    · have hs₁ : n₁ = p + 1 + (n₁ - (p + 1)) := by omega
      rw [hs₁, hc_gt, hc_agree n₂ h₂] at hn
      have hB : B₀ < q58 init (n₁ - (p + 1)) := q64 init hR_valid (n₁ - (p + 1))
      have hlt := lt_of_le_of_lt (ha_le_B₀ n₂ h₂) hB
      omega
    · have hs₁ : n₁ = p + 1 + (n₁ - (p + 1)) := by omega
      rw [hs₁, hc_gt, hc_p] at hn
      have hB : B₀ < q58 init (n₁ - (p + 1)) := q64 init hR_valid (n₁ - (p + 1))
      have hlt := lt_of_le_of_lt hm_le_B₀ hB
      omega
    · have hs₁ : n₁ = p + 1 + (n₁ - (p + 1)) := by omega
      have hs₂ : n₂ = p + 1 + (n₂ - (p + 1)) := by omega
      rw [hs₁, hs₂, hc_gt, hc_gt] at hn
      have hsub := (q63 hR_valid).injective hn
      omega
  have hc_pit_K : pit c K = p := q46 hc_agree (le_refl K)
  have hc_rem_inv :
      ∀ s : ℕ, ∃ j, pit c j < p + 1 + s ∧ p + 1 + s + (q57 init s).rem = pit c (j + 1) := by
    intro s
    induction s with
    | zero =>
      refine ⟨K, by rw [hc_pit_K]; omega, ?_⟩
      change p + 1 + 0 + m = pit c (K + 1)
      simp only [pit, hc_pit_K, hc_p]
      omega
    | succ s ih =>
      obtain ⟨j, hj_lt, hj_eq⟩ := ih
      cases hrem : (q57 init s).rem with
      | zero =>
        have hpit : pit c (j + 1) = p + 1 + s := by omega
        refine ⟨j + 1, by omega, ?_⟩
        have hrem1 : (q57 init (s + 1)).rem = q58 init s := by
          change (q56 (q57 init s)).2.rem = (q56 (q57 init s)).1
          simp [q56, hrem]
        rw [hrem1]
        have hsucc : pit c (j + 2) = pit c (j + 1) + c (pit c (j + 1)) + 1 := rfl
        rw [hsucc, hpit, hc_gt]
        omega
      | succ r =>
        refine ⟨j, by omega, ?_⟩
        have hrem1 : (q57 init (s + 1)).rem = r := by
          change (q56 (q57 init s)).2.rem = r
          simp [q56, hrem]
        rw [hrem1]
        omega
  have hc_isNonPit_iff : ∀ s : ℕ, q24 c (p + 1 + s) ↔ (q57 init s).rem ≠ 0 := by
    intro s
    obtain ⟨j, hj_lt, hj_eq⟩ := hc_rem_inv s
    have hmono := q26 hc_pos
    constructor
    · intro hnp hrem0
      rw [hrem0, add_zero] at hj_eq
      exact hnp (j + 1) hj_eq.symm
    · intro hrem_ne k hkc
      have hlt_pit : pit c j < pit c k := by omega
      have hjk : j < k := hmono.lt_iff_lt.mp hlt_pit
      have hle_pit : pit c (j + 1) ≤ pit c k := hmono.monotone hjk
      omega
  have hc_digitList_inv : ∀ s : ℕ,
      digitList c (p + 1 + s) =
        digitList (sown c) (q25 c (p + 1 + s)) ++ (q57 init s).buf := by
    intro s
    induction s with
    | zero =>
      have hp_not_np : ¬ q24 c p := fun h => h K hc_pit_K
      have hcount0 : q25 c (p + 1) = q25 a p := by
        rw [q31 hp_not_np,
          q48 ha_lex.1.1 hc_pos hc_agree (le_refl p)]
      have hdl_c : digitList c (p + 1) = digitList a p ++ q0 m := by
        rw [q37, hc_p, q51 hc_agree]
      have hdl_sown :
          digitList (sown c) (q25 c (p + 1)) = digitList (sown a) (q25 a p) := by
        rw [hcount0]
        exact q51 (fun j hj => q50 ha_lex.1.1 hc_pos hc_agree hj)
      rw [add_zero, hdl_c, hdl_sown]
      exact hR_eq
    | succ s ih =>
      have hbuf := q59 (init := init) hR_valid s
      have hdl_c : digitList c (p + 1 + (s + 1)) =
          digitList c (p + 1 + s) ++ q0 (q58 init s) := by
        have heq : p + 1 + (s + 1) = (p + 1 + s) + 1 := by omega
        rw [heq, q37, hc_gt]
      rw [hdl_c, ih]
      cases hrem : (q57 init s).rem with
      | zero =>
        have hnot : ¬ q24 c (p + 1 + s) := by
          rw [hc_isNonPit_iff s]
          simp [hrem]
        have heq : p + 1 + (s + 1) = (p + 1 + s) + 1 := by omega
        rw [heq, q31 hnot]
        have hbuf1 : (q57 init (s + 1)).buf = (q57 init s).buf ++ q0 (q58 init s) := by
          change (q56 (q57 init s)).2.buf = (q57 init s).buf ++ q0 (q56 (q57 init s)).1
          simp [q56, hrem]
        rw [hbuf1, List.append_assoc]
      | succ r =>
        have hnp : q24 c (p + 1 + s) := by
          rw [hc_isNonPit_iff s]
          simp [hrem]
        have heq : p + 1 + (s + 1) = (p + 1 + s) + 1 := by omega
        rw [heq, q30 hnp, q37, q34 hnp, hc_gt]
        have hspec := q23 hbuf (q57 init s).bound
        dsimp only at hspec
        have hval_eq : q58 init s = (q22 (q57 init s).buf (q57 init s).bound).1 := by
          change (q56 (q57 init s)).1 = _
          simp [q56, hrem]
        have hbuf_eq : (q57 init (s + 1)).buf = (q22 (q57 init s).buf (q57 init s).bound).2 := by
          change (q56 (q57 init s)).2.buf = _
          simp [q56, hrem]
        rw [← hval_eq, ← hbuf_eq] at hspec
        rw [List.append_assoc, hspec.2.2, ← List.append_assoc]
  have hc_digitAt : ∀ k, digitAt c k = digitAt (sown c) k := by
    intro k
    set s := Nat.nth (q24 c) k + 1
    set N := p + 1 + s
    have hk_count : k + 1 ≤ q25 c N := by
      have h1 : k + 1 = q25 c s := (q35 hc_pos k).symm
      rw [h1]
      exact q32 c (by omega)
    have hk_sown : k < (digitList (sown c) (q25 c N)).length := by
      have := q39 (q33 c) (q25 c N)
      omega
    have hk_c : k < (digitList c N).length := by
      dsimp only [N]
      rw [hc_digitList_inv s, List.length_append]
      dsimp only [N] at hk_sown
      omega
    rw [← q41 hc_pos hk_c,
      ← q41 (q33 c) hk_sown]
    dsimp only [N] at hk_sown ⊢
    rw [hc_digitList_inv s, q4 hk_sown]
  have hc_valid : Valid c := ⟨hc_pos, hc_inj, hc_digitAt⟩
  have hle : a p ≤ c p := ha_lex.2 c hc_valid p hc_agree
  rw [hc_p] at hle
  exact absurd hle (not_le_of_gt hK)

end OMA.S_oeis_a340347.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a340347.main :=
  OMA.S_oeis_a340347.Proof.surjectivity_proof

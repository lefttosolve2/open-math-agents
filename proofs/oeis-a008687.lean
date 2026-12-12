import OMAStatements.S_oeis_a008687
import Mathlib
namespace OMA.S_oeis_a008687

private def q0 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 => (if (n + 2) % 2 = 0 then 1 else 0) + q0 ((n + 2) / 2)
termination_by n => n

private lemma q1 (k : ℕ) (hk : 1 ≤ k) :
    q0 (2 * k) = 1 + q0 k := by
  obtain ⟨j, hj⟩ : ∃ j, 2 * k = j + 2 := ⟨2 * k - 2, by omega⟩
  rw [hj, q0]
  have hmod : (j + 2) % 2 = 0 := by omega
  have hdiv : (j + 2) / 2 = k := by omega
  simp [hmod, hdiv]

private lemma q2 (k : ℕ) (hk : 1 ≤ k) :
    q0 (2 * k + 1) = q0 k := by
  obtain ⟨j, hj⟩ : ∃ j, 2 * k + 1 = j + 2 := ⟨2 * k - 1, by omega⟩
  rw [hj, q0]
  have hmod : (j + 2) % 2 = 1 := by omega
  have hdiv : (j + 2) / 2 = k := by omega
  simp [hmod, hdiv]

private lemma q3 (m : ℕ) (hm : 1 ≤ m) :
    a008687 (m + 1) = q0 m + 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · subst hm1; simp [a008687, q0]
    have hm2 : 2 ≤ m := by omega
    obtain ⟨j, hj⟩ : ∃ j, m + 1 = j + 2 := ⟨m - 1, by omega⟩
    rw [hj, a008687]
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk1 : 1 ≤ k := by omega
      have hmod : (j + 2) % 2 = 1 := by omega
      have hdiv : 1 + (j + 2) / 2 = k + 1 := by omega
      rw [hmod, hdiv, ih k (by omega) hk1]
      have h2k : m = 2 * k := by omega
      rw [h2k, q1 k hk1]; omega
    · have hk1 : 1 ≤ k := by omega
      have hmod : (j + 2) % 2 = 0 := by omega
      have hdiv : 0 + (j + 2) / 2 = k + 1 := by omega
      rw [hmod, hdiv, ih k (by omega) hk1]
      rw [hk, q2 k hk1]; omega

private lemma q4 (p q : ℕ) (hq : 1 ≤ q) :
    hirzLen (p + q) q = hirzLen p q := by
  have hq0 : q ≠ 0 := by omega
  conv_lhs => rw [hirzLen]
  conv_rhs => rw [hirzLen]
  simp only [hq0, ↓reduceDIte]
  have hdvd : q ∣ p + q ↔ q ∣ p := Nat.dvd_add_self_right
  by_cases h : q ∣ p
  · rw [if_pos (hdvd.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hdvd.mp h')), if_neg h]
    have hdiv : (p + q) / q = p / q + 1 := Nat.add_div_right p (by omega)
    rw [hdiv]
    congr 2
    have h1 : (p / q + 1) * q ≥ p := by
      have := Nat.div_add_mod p q
      have := Nat.mod_lt p (by omega : 0 < q)
      nlinarith
    have h2 : (p / q + 1 + 1) * q = (p / q + 1) * q + q := by ring
    omega

private lemma q5 (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    hirzLen p (p + q) = 1 + hirzLen p q := by
  have hpq0 : p + q ≠ 0 := by omega
  have hndvd : ¬ (p + q ∣ p) := by
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  rw [hirzLen]
  simp only [hpq0, ↓reduceDIte, hndvd, ↓reduceIte]
  have hdiv : p / (p + q) = 0 := Nat.div_eq_of_lt (by omega)
  rw [hdiv, zero_add, one_mul, Nat.add_sub_cancel_left, q4 p q hq]

private def q6 (M : (ℕ × ℕ) × (ℕ × ℕ)) : (ℕ × ℕ) × (ℕ × ℕ) :=
  let ((a, b), (c, d)) := M
  ((a, b), (a + c, b + d))

private def q7 (M : (ℕ × ℕ) × (ℕ × ℕ)) : (ℕ × ℕ) × (ℕ × ℕ) :=
  let ((a, b), (c, d)) := M
  ((a + c, b + d), (c, d))

private def q8 : (ℕ × ℕ) × (ℕ × ℕ) → List Bool → (ℕ × ℕ) × (ℕ × ℕ)
  | M, [] => M
  | M, false :: bs => q8 (q6 M) bs
  | M, true :: bs => q8 (q7 M) bs

private def q9 : ℕ → List Bool
  | 0 => []
  | 1 => []
  | n + 2 => q9 ((n + 2) / 2) ++ [decide ((n + 2) % 2 = 1)]
termination_by n => n

private lemma qa (M : (ℕ × ℕ) × (ℕ × ℕ)) (bs₁ bs₂ : List Bool) :
    q8 M (bs₁ ++ bs₂) = q8 (q8 M bs₁) bs₂ := by
  induction bs₁ generalizing M with
  | nil => rfl
  | cons b bs ih =>
      cases b <;> simp [q8, ih]

private lemma qb (m : ℕ) (hm : 1 ≤ m) :
    sbInterval m = q8 ((0, 1), (1, 1)) (q9 m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · subst hm1; simp [sbInterval, q9, q8]
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
    rw [sbInterval, q9, qa, ← ih ((j + 2) / 2) (by omega) (by omega)]
    rcases Nat.mod_two_eq_zero_or_one (j + 2) with hmod | hmod
    · simp [hmod, q8, q6]
    · simp [hmod, q8, q7]

private lemma qc (m : ℕ) (hm : 1 ≤ m) :
    q0 m = (q9 m).count false := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · subst hm1; simp [q0, q9]
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
    rw [q0, q9, List.count_append, ih ((j + 2) / 2) (by omega) (by omega)]
    rcases Nat.mod_two_eq_zero_or_one (j + 2) with hmod | hmod
    · simp [hmod]; omega
    · simp [hmod]

private def leftR (M : (ℕ × ℕ) × (ℕ × ℕ)) : (ℕ × ℕ) × (ℕ × ℕ) :=
  let ((a, b), (c, d)) := M
  ((a, a + b), (c, c + d))

private def leftL (M : (ℕ × ℕ) × (ℕ × ℕ)) : (ℕ × ℕ) × (ℕ × ℕ) :=
  let ((a, b), (c, d)) := M
  ((a + b, b), (c + d, d))

private lemma qd (M : (ℕ × ℕ) × (ℕ × ℕ)) (bs : List Bool) :
    q8 (leftR M) bs = leftR (q8 M bs) := by
  induction bs generalizing M with
  | nil => rfl
  | cons b bs ih =>
      rcases M with ⟨⟨a, b'⟩, ⟨c, d⟩⟩
      cases b
      · simp only [q8]
        have h : q6 (leftR ((a, b'), (c, d))) = leftR (q6 ((a, b'), (c, d))) := by
          simp only [leftR, q6]; congr 2; omega
        rw [h, ih]
      · simp only [q8]
        have h : q7 (leftR ((a, b'), (c, d))) = leftR (q7 ((a, b'), (c, d))) := by
          simp only [leftR, q7]; congr 2; omega
        rw [h, ih]

private lemma qe (M : (ℕ × ℕ) × (ℕ × ℕ)) (bs : List Bool) :
    q8 (leftL M) bs = leftL (q8 M bs) := by
  induction bs generalizing M with
  | nil => rfl
  | cons b bs ih =>
      rcases M with ⟨⟨a, b'⟩, ⟨c, d⟩⟩
      cases b
      · simp only [q8]
        have h : q6 (leftL ((a, b'), (c, d))) = leftL (q6 ((a, b'), (c, d))) := by
          simp only [leftL, q6]; congr 2; omega
        rw [h, ih]
      · simp only [q8]
        have h : q7 (leftL ((a, b'), (c, d))) = leftL (q7 ((a, b'), (c, d))) := by
          simp only [leftL, q7]; congr 2; omega
        rw [h, ih]

private lemma qf (bs : List Bool) :
    let ((a, b), (c, d)) := q8 ((0, 1), (1, 0)) bs
    1 ≤ a + c ∧ 1 ≤ b + d ∧ hirzLen (a + c) (b + d) = 1 + bs.count false := by
  induction bs with
  | nil =>
      refine ⟨by norm_num, by norm_num, ?_⟩
      rw [hirzLen]; simp
  | cons b bs ih =>
      rcases hM : q8 ((0, 1), (1, 0)) bs with ⟨⟨a, b'⟩, ⟨c, d⟩⟩
      rw [hM] at ih
      obtain ⟨hac, hbd, hlen⟩ := ih
      cases b
      ·
        have hstep : q8 ((0, 1), (1, 0)) (false :: bs) = leftR (q8 ((0, 1), (1, 0)) bs) := by
          simp only [q8, q6]
          exact qd ((0, 1), (1, 0)) bs
        rw [hstep, hM, leftR]
        refine ⟨by omega, by omega, ?_⟩
        rw [show a + b' + (c + d) = (a + c) + (b' + d) by omega,
            q5 (a + c) (b' + d) hac hbd, hlen]
        simp; omega
      ·
        have hstep : q8 ((0, 1), (1, 0)) (true :: bs) = leftL (q8 ((0, 1), (1, 0)) bs) := by
          simp only [q8, q7]
          exact qe ((0, 1), (1, 0)) bs
        rw [hstep, hM, leftL]
        refine ⟨by omega, by omega, ?_⟩
        rw [show a + b' + (c + d) = (a + c) + (b' + d) by omega,
            q4 (a + c) (b' + d) hbd, hlen]
        simp

theorem main_proof :
    ∀ n : ℕ, 2 ≤ n → hirzLen (sbFrac n).1 (sbFrac n).2 = a008687 n + 1 := by
  intro n hn
  have hm : 1 ≤ n - 1 := by omega
  have h1 : sbInterval (n - 1) = leftR (q8 ((0, 1), (1, 0)) (q9 (n - 1))) := by
    rw [qb (n - 1) hm]
    exact qd ((0, 1), (1, 0)) (q9 (n - 1))
  have hpos := qf (q9 (n - 1))
  rcases hM : q8 ((0, 1), (1, 0)) (q9 (n - 1)) with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  rw [hM] at hpos h1
  obtain ⟨hac, hbd, hlen⟩ := hpos
  simp only [sbFrac, h1, leftR]
  rw [show a + b + (c + d) = (a + c) + (b + d) by omega,
      q5 (a + c) (b + d) hac hbd, hlen,
      ← qc (n - 1) hm]
  have ha := q3 (n - 1) hm
  rw [show n - 1 + 1 = n by omega] at ha
  omega

end OMA.S_oeis_a008687

theorem OMA.solution : type_of% @OMA.S_oeis_a008687.main :=
  OMA.S_oeis_a008687.main_proof

import OMAStatements.S_oeis_a244475

/-! Proof outline. Row `n` of the triangle lists the first entries of the pairs `(T n k, T n (k+1))`,
which arise from `(1, 1)` by `n` steps `(a, b) ↦ (a, a + b)` or `(a + b, b)`. Sorted as `(M, m)` with
`M ≥ m`, the steps are `A : (M, m) ↦ (M + m, M)` and `B : (M, m) ↦ (M + m, m)` (relation `Q`). The
potential `f t (M, m) = F(t+1) M + F(t) m` bounds every first entry reachable in `t` more steps,
`f t ∘ A = f (t+1)` and `f t ∘ B ≤ f (t+1)`, so only pairs whose potential reaches the threshold
`F(N+2) - 21 F(N-9)` can lead to one of the five largest values of row `N`.
* Levels 0..9: such pairs are among five explicit ones (`good`), checked as linear inequalities in
  `F(r)`, `F(r+1)` (`chk`).
* Levels 9..N-9: a step `B` at level `n ≥ 9` loses `F(n) F(t-1) = 21 F(n+t-9) + F(n-8) F(t-9)`,
  more than allowed, so only `A` steps occur.
* Last nine levels: pairs are linear forms in `F(k)`, `F(k+1)` with `N = k + 18`; a pruned search on
  the coefficients (`LL`) leaves exactly five values, the smallest being `3740 F(k) + 6051 F(k+1)`.
Rows 3..17 are handled by the same pruned search on numbers (`prs`), rows 3 and 4 directly, and the
generating function follows by comparing coefficients. -/

namespace OMA.H244475
open OMA.S_oeis_a244475

lemma T_zero (n : ℕ) : T n 0 = 1 := by
  cases n <;> simp [T]

lemma T_pow (n : ℕ) : T n (2 ^ n) = 1 := by
  induction n with
  | zero => simp [T]
  | succ n ih =>
    have h1 : 2 ^ (n + 1) ≠ 0 := by positivity
    have h2 : 2 ^ (n + 1) ≠ 2 ^ (n + 1) - 1 := by omega
    have h3 : 2 ^ (n + 1) % 2 = 0 := by rw [pow_succ]; simp
    have h4 : 2 ^ (n + 1) / 2 = 2 ^ n := by rw [pow_succ]; simp
    rw [T, if_neg h1, if_neg h2, if_pos h3, h4, ih]

lemma T_last (n : ℕ) : T n (2 ^ n - 1) = n + 1 := by
  cases n with
  | zero => simp [T]
  | succ n =>
    have h1 : 2 ^ (n + 1) - 1 ≠ 0 := by
      have : 2 ≤ 2 ^ (n + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [T, if_neg h1, if_pos rfl]

lemma T_even (n k : ℕ) : T (n + 1) (2 * k) = T n k := by
  have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  have hpos : 0 < 2 ^ n := by positivity
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [T_zero]
  · rw [T, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    congr 1; omega

lemma T_odd (n k : ℕ) (hk : k < 2 ^ n) : T (n + 1) (2 * k + 1) = T n k + T n (k + 1) := by
  have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  by_cases hl : 2 * k + 1 = 2 ^ (n + 1) - 1
  · have hk' : k = 2 ^ n - 1 := by omega
    have hk1 : k + 1 = 2 ^ n := by omega
    rw [T, if_neg (by omega), if_pos hl, hk1, T_pow, hk', T_last]
  · rw [T, if_neg (by omega), if_neg hl, if_neg (by omega)]
    congr 2 <;> omega

inductive R : ℕ → ℕ → ℕ → Prop
  | base : R 0 1 1
  | left {n a b : ℕ} : R n a b → R (n + 1) a (a + b)
  | right {n a b : ℕ} : R n a b → R (n + 1) (a + b) b

lemma R_of_T (n : ℕ) : ∀ k < 2 ^ n, R n (T n k) (T n (k + 1)) := by
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by simpa using hk
    subst this; simpa [T] using R.base
  | succ n ih =>
    intro k hk
    have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
    obtain ⟨j, rfl | rfl⟩ : ∃ j, k = 2 * j ∨ k = 2 * j + 1 := ⟨k / 2, by omega⟩
    · have hj : j < 2 ^ n := by omega
      rw [T_even, show 2 * j + 1 = 2 * j + 1 from rfl, T_odd n j hj]
      exact R.left (ih j hj)
    · have hj : j < 2 ^ n := by omega
      rw [T_odd n j hj, show 2 * j + 1 + 1 = 2 * (j + 1) by ring, T_even]
      exact R.right (ih j hj)

lemma T_of_R {n a b : ℕ} (h : R n a b) : ∃ k < 2 ^ n, T n k = a ∧ T n (k + 1) = b := by
  induction h with
  | base => exact ⟨0, by simp, by simp [T], by simp [T]⟩
  | @left n a b _ ih =>
    obtain ⟨k, hk, h1, h2⟩ := ih
    refine ⟨2 * k, by rw [pow_succ]; omega, by rw [T_even, h1], ?_⟩
    rw [T_odd n k hk, h1, h2]
  | @right n a b _ ih =>
    obtain ⟨k, hk, h1, h2⟩ := ih
    refine ⟨2 * k + 1, by rw [pow_succ]; omega, by rw [T_odd n k hk, h1, h2], ?_⟩
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, T_even, h2]

lemma mem_row (n v : ℕ) : v ∈ (Finset.range (2 ^ n)).image (T n) ↔ ∃ b, R n v b := by
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨_, R_of_T n k hk⟩
  · rintro ⟨b, hb⟩
    obtain ⟨k, hk, h1, -⟩ := T_of_R hb
    exact ⟨k, hk, h1⟩

def opA (x : ℕ × ℕ) : ℕ × ℕ := (x.1 + x.2, x.1)
def opB (x : ℕ × ℕ) : ℕ × ℕ := (x.1 + x.2, x.2)

inductive Q : ℕ → ℕ × ℕ → Prop
  | base : Q 0 (1, 1)
  | a {n : ℕ} {x : ℕ × ℕ} : Q n x → Q (n + 1) (opA x)
  | b {n : ℕ} {x : ℕ × ℕ} : Q n x → Q (n + 1) (opB x)

lemma Q_of_R {n a b : ℕ} (h : R n a b) : Q n (max a b, min a b) := by
  induction h with
  | base => simpa using Q.base
  | @left n a b _ ih =>
    rcases le_total b a with hab | hab
    · have := Q.a ih
      simp only [opA, max_eq_left hab, min_eq_right hab] at this
      rw [max_eq_right (by omega), min_eq_left (by omega)]; simpa only [Nat.add_comm] using this
    · have := Q.b ih
      simp only [opB, max_eq_right hab, min_eq_left hab] at this
      rw [max_eq_right (by omega), min_eq_left (by omega)]; simpa only [Nat.add_comm] using this
  | @right n a b _ ih =>
    rcases le_total b a with hab | hab
    · have := Q.b ih
      simp only [opB, max_eq_left hab, min_eq_right hab] at this
      rwa [max_eq_left (by omega), min_eq_right (by omega)]
    · have := Q.a ih
      simp only [opA, max_eq_right hab, min_eq_left hab] at this
      rw [max_eq_left (by omega), min_eq_right (by omega)]; simpa only [Nat.add_comm] using this

lemma R_of_Q {n : ℕ} {x : ℕ × ℕ} (h : Q n x) : R n x.1 x.2 ∧ R n x.2 x.1 := by
  induction h with
  | base => exact ⟨R.base, R.base⟩
  | @a n x _ ih =>
    simp only [opA]
    exact ⟨by simpa only [Nat.add_comm] using R.right ih.2, R.left ih.1⟩
  | @b n x _ ih =>
    simp only [opB]
    exact ⟨R.right ih.1, by simpa only [Nat.add_comm] using R.left ih.2⟩

lemma mem_row_Q (n v : ℕ) :
    v ∈ (Finset.range (2 ^ n)).image (T n) ↔ ∃ x, Q n x ∧ (v = x.1 ∨ v = x.2) := by
  rw [mem_row]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨_, Q_of_R hb, ?_⟩
    rcases le_total b v with h | h
    · left; simp [max_eq_left h]
    · right; simp [min_eq_left h]
  · rintro ⟨x, hx, rfl | rfl⟩
    · exact ⟨_, (R_of_Q hx).1⟩
    · exact ⟨_, (R_of_Q hx).2⟩

lemma Q_bound {n : ℕ} {x : ℕ × ℕ} (h : Q n x) :
    x.2 ≤ x.1 ∧ x.1 ≤ Nat.fib (n + 2) ∧ x.2 ≤ Nat.fib (n + 1) := by
  induction h with
  | base => simp [Nat.fib_two]
  | @a n x _ ih =>
    simp only [opA]
    show _ ∧ _ ≤ Nat.fib (n + 3) ∧ _ ≤ Nat.fib (n + 2)
    have : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
    have : Nat.fib (n + 1) ≤ Nat.fib (n + 2) := Nat.fib_le_fib_succ
    omega
  | @b n x _ ih =>
    simp only [opB]
    show _ ∧ _ ≤ Nat.fib (n + 3) ∧ _ ≤ Nat.fib (n + 2)
    have : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
    have : Nat.fib (n + 1) ≤ Nat.fib (n + 2) := Nat.fib_le_fib_succ
    omega

lemma getD4 (S : Finset ℕ) (v1 v2 v3 v4 v5 : ℕ) (h12 : v2 < v1) (h23 : v3 < v2) (h34 : v4 < v3)
    (h45 : v5 < v4) (m1 : v1 ∈ S) (m2 : v2 ∈ S) (m3 : v3 ∈ S) (m4 : v4 ∈ S) (m5 : v5 ∈ S)
    (hlow : ∀ v ∈ S, v5 ≤ v → v = v1 ∨ v = v2 ∨ v = v3 ∨ v = v4 ∨ v = v5) :
    ((S.sort (· ≤ ·)).reverse).getD 4 0 = v5 := by
  have key : S.sort (· ≤ ·) = (S.filter (· < v5)).sort (· ≤ ·) ++ [v5, v4, v3, v2, v1] := by
    apply List.Perm.eq_of_pairwise' (Finset.pairwise_sort _ _)
    · rw [List.pairwise_append]
      refine ⟨Finset.pairwise_sort _ _, ?_, ?_⟩
      · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff,
          implies_true]
        omega
      · intro a ha b hb
        rw [Finset.mem_sort, Finset.mem_filter] at ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        omega
    · rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)]
      · intro x
        simp only [Finset.mem_sort, List.mem_append, Finset.mem_filter, List.mem_cons,
          List.not_mem_nil, or_false]
        constructor
        · intro hx
          by_cases h : x < v5
          · exact Or.inl ⟨hx, h⟩
          · right; have := hlow x hx (by omega); omega
        · rintro (⟨hx, _⟩ | rfl | rfl | rfl | rfl | rfl) <;> assumption
      · rw [List.nodup_append]
        refine ⟨Finset.sort_nodup _ _, ?_, ?_⟩
        · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
            and_true, not_false_eq_true]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
        · intro a ha b hb
          rw [Finset.mem_sort, Finset.mem_filter] at ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          omega
  rw [key]
  simp

/-! ## Potential -/

def f (t : ℕ) (x : ℕ × ℕ) : ℕ := Nat.fib (t + 1) * x.1 + Nat.fib t * x.2

lemma f_opA (t : ℕ) (x : ℕ × ℕ) : f t (opA x) = f (t + 1) x := by
  simp only [f, opA, show t + 1 + 1 = t + 2 from rfl, Nat.fib_add_two]; ring

lemma f_opB (t : ℕ) (x : ℕ × ℕ) (h : x.2 ≤ x.1) : f t (opB x) ≤ f (t + 1) x := by
  simp only [f, opB, show t + 1 + 1 = t + 2 from rfl, Nat.fib_add_two]
  nlinarith [Nat.mul_le_mul_left (Nat.fib t) h]

lemma Q_pred {n : ℕ} {x : ℕ × ℕ} (h : Q (n + 1) x) : ∃ y, Q n y ∧ (x = opA y ∨ x = opB y) := by
  cases h with
  | a h => exact ⟨_, h, Or.inl rfl⟩
  | b h => exact ⟨_, h, Or.inr rfl⟩

lemma Q_zero {x : ℕ × ℕ} (h : Q 0 x) : x = (1, 1) := by
  cases h; rfl

/-! ## Linear forms in two consecutive Fibonacci numbers -/

def cm (K : ℕ) : ℕ := Nat.fib (K + 1) - Nat.fib K

lemma fib_lin (r K : ℕ) : Nat.fib (r + K) = Nat.fib r * cm K + Nat.fib (r + 1) * Nat.fib K := by
  cases K with
  | zero => simp [cm]
  | succ m =>
    have h1 := Nat.fib_add r m
    have h2 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
    simp only [cm, show m + 1 + 1 = m + 2 from rfl, h2, Nat.add_sub_cancel]
    rw [← h1]; rfl

lemma lin_lt (a1 b1 a2 b2 r : ℕ) (h1 : b2 < b1) (h2 : a2 + b2 < a1 + b1) :
    a2 * Nat.fib r + b2 * Nat.fib (r + 1) < a1 * Nat.fib r + b1 * Nat.fib (r + 1) := by
  obtain ⟨e, he⟩ : ∃ e, Nat.fib (r + 1) = Nat.fib r + e :=
    ⟨Nat.fib (r + 1) - Nat.fib r, by have := Nat.fib_le_fib_succ (n := r); omega⟩
  have hpos : 0 < Nat.fib (r + 1) := Nat.fib_pos.2 (by omega)
  rw [he] at hpos ⊢
  rcases Nat.eq_zero_or_pos (Nat.fib r) with h0 | h0
  · rw [h0] at hpos ⊢; simp at hpos ⊢; nlinarith
  · have : (a2 + b2) * Nat.fib r < (a1 + b1) * Nat.fib r := Nat.mul_lt_mul_of_pos_right h2 h0
    have : b2 * e ≤ b1 * e := Nat.mul_le_mul_right e h1.le
    nlinarith

/-! ## The first nine levels -/

def cond (n r : ℕ) (x : ℕ × ℕ) : Prop :=
  Nat.fib (n + r + 11) ≤ f (r + 9) x + 21 * Nat.fib (n + r)

def chk (n : ℕ) (x : ℕ × ℕ) : Bool :=
  decide (Nat.fib 10 * x.1 + Nat.fib 9 * x.2 + 21 * Nat.fib n < Nat.fib (n + 11) ∧
    cm 10 * x.1 + cm 9 * x.2 + 21 * cm n + (Nat.fib 10 * x.1 + Nat.fib 9 * x.2 + 21 * Nat.fib n) <
      cm (n + 11) + Nat.fib (n + 11))

lemma chk_sound (n : ℕ) (x : ℕ × ℕ) (h : chk n x = true) (r : ℕ) : ¬ cond n r x := by
  simp only [chk, decide_eq_true_eq] at h
  have key := lin_lt (cm (n + 11)) (Nat.fib (n + 11)) (cm 10 * x.1 + cm 9 * x.2 + 21 * cm n)
    (Nat.fib 10 * x.1 + Nat.fib 9 * x.2 + 21 * Nat.fib n) r h.1 h.2
  have e1 := fib_lin r (n + 11)
  have e2 := fib_lin r 10
  have e3 := fib_lin r 9
  have e4 := fib_lin r n
  rw [show r + (n + 11) = n + r + 11 by ring] at e1
  rw [show r + 10 = r + 9 + 1 by ring] at e2
  rw [show r + n = n + r by ring] at e4
  unfold cond f
  rw [e1, e2, e3, e4]
  intro hc
  nlinarith

def good : ℕ → List (ℕ × ℕ)
  | 0 => [(1, 1)]
  | n + 1 => (good n).map opA ++
      (if n = 2 ∨ n = 4 ∨ n = 6 ∨ n = 8 then ((good n).take 1).map opB else [])

lemma good_Q : ∀ n, ∀ x ∈ good n, Q n x := by
  intro n
  induction n with
  | zero => intro x hx; simp [good] at hx; subst hx; exact Q.base
  | succ n ih =>
    intro x hx
    simp only [good, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩ | hx
    · exact Q.a (ih y hy)
    · split_ifs at hx
      · simp only [List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        exact Q.b (ih y (List.mem_of_mem_take hy))
      · simp at hx

lemma good_step : ∀ n < 9, ∀ y ∈ good n, opB y ∈ good (n + 1) ∨ chk (n + 1) (opB y) = true := by
  decide

lemma cond_pred {n r : ℕ} {x y : ℕ × ℕ} (hy : Q n y) (hxy : x = opA y ∨ x = opB y)
    (h : cond (n + 1) r x) : cond n (r + 1) y := by
  unfold cond at h ⊢
  have hb := (Q_bound hy).1
  have hf : f (r + 9) x ≤ f (r + 1 + 9) y := by
    rcases hxy with rfl | rfl
    · rw [f_opA]
    · exact f_opB _ _ hb
  rw [show n + (r + 1) + 11 = n + 1 + r + 11 by ring, show n + (r + 1) = n + 1 + r by ring]
  omega

lemma early : ∀ n ≤ 9, ∀ r x, Q n x → cond n r x → x ∈ good n := by
  intro n
  induction n with
  | zero => intro _ r x hx _; rw [Q_zero hx]; simp [good]
  | succ n ih =>
    intro hn r x hx hc
    obtain ⟨y, hy, hxy⟩ := Q_pred hx
    have hyg := ih (by omega) (r + 1) y hy (cond_pred hy hxy hc)
    rcases hxy with rfl | rfl
    · simp only [good, List.mem_append, List.mem_map]
      exact Or.inl ⟨y, hyg, rfl⟩
    · rcases good_step n (by omega) y hyg with h | h
      · exact h
      · exact absurd hc (chk_sound _ _ h r)


/-! ## The middle levels: a late B always loses too much -/

lemma fib_identity (p q : ℕ) :
    Nat.fib (8 + p) * Nat.fib (8 + q) = 21 * Nat.fib (8 + p + q) + Nat.fib p * Nat.fib q := by
  have e1 := fib_lin p 8
  have e2 := fib_lin q 8
  have e3 := fib_lin (p + q) 8
  have h1 := Nat.fib_add p q
  have h2 := Nat.fib_add (p + 1) q
  have h3 : Nat.fib (p + 2) = Nat.fib p + Nat.fib (p + 1) := Nat.fib_add_two
  have h4 : Nat.fib (p + q + 2) = Nat.fib (p + q) + Nat.fib (p + q + 1) := Nat.fib_add_two
  rw [show p + 1 + q + 1 = p + q + 2 by ring, show p + 1 + 1 = p + 2 by ring] at h2
  rw [show 8 + p + q = p + q + 8 by ring, show 8 + p = p + 8 by ring, show 8 + q = q + 8 by ring,
    e1, e2, e3]
  simp only [cm, show Nat.fib 9 = 34 from rfl, show Nat.fib 8 = 21 from rfl] at *
  nlinarith

lemma midB (n r : ℕ) (hn : 9 ≤ n) (y : ℕ × ℕ) (hy : Q n y) : ¬ cond (n + 1) r (opB y) := by
  obtain ⟨hb0, hb1, hb2⟩ := Q_bound hy
  obtain ⟨p, rfl⟩ : ∃ p, n = 8 + p := ⟨n - 8, by omega⟩
  have hid := fib_identity p (r + 1)
  have hp : 0 < Nat.fib p := Nat.fib_pos.2 (by omega)
  have hq : 0 < Nat.fib (r + 1) := Nat.fib_pos.2 (by omega)
  have e1 := Nat.fib_add (8 + p + 2) (r + 9)
  have e2 : Nat.fib (8 + p + 3) = Nat.fib (8 + p + 1) + Nat.fib (8 + p + 2) := Nat.fib_add_two
  have e3 : Nat.fib (8 + p + 2) = Nat.fib (8 + p) + Nat.fib (8 + p + 1) := Nat.fib_add_two
  rw [show 8 + p + 2 + (r + 9) + 1 = 8 + p + 1 + r + 11 by ring,
    show 8 + p + 2 + 1 = 8 + p + 3 by ring, show r + 9 + 1 = r + 10 by ring] at e1
  rw [show 8 + (r + 1) = r + 9 by ring, show 8 + p + (r + 1) = 8 + p + 1 + r by ring] at hid
  unfold cond f opB
  simp only
  rw [show r + 9 + 1 = r + 10 by ring, e1]
  intro hc
  have m1 : Nat.fib (r + 10) * (y.1 + y.2) ≤ Nat.fib (r + 10) * (Nat.fib (8 + p + 2) +
      Nat.fib (8 + p + 1)) := Nat.mul_le_mul_left _ (by omega)
  have m2 : Nat.fib (r + 9) * y.2 ≤ Nat.fib (r + 9) * Nat.fib (8 + p + 1) :=
    Nat.mul_le_mul_left _ hb2
  have m3 : 0 < Nat.fib p * Nat.fib (r + 1) := Nat.mul_pos hp hq
  rw [e2] at hc
  nlinarith

lemma Q_iterA {n : ℕ} {y : ℕ × ℕ} (h : Q n y) : ∀ k, Q (n + k) (opA^[k] y)
  | 0 => h
  | k + 1 => by rw [Function.iterate_succ_apply']; exact Q.a (Q_iterA h k)

lemma mid : ∀ k r x, Q (9 + k) x → cond (9 + k) r x → ∃ y ∈ good 9, x = opA^[k] y := by
  intro k
  induction k with
  | zero => intro r x hx hc; exact ⟨x, early 9 le_rfl r x hx hc, rfl⟩
  | succ k ih =>
    intro r x hx hc
    obtain ⟨y, hy, hxy⟩ := Q_pred hx
    have hc' := cond_pred hy hxy hc
    rcases hxy with rfl | rfl
    · obtain ⟨z, hz, rfl⟩ := ih (r + 1) y hy hc'
      exact ⟨z, hz, by rw [Function.iterate_succ_apply']⟩
    · exact absurd hc (midB (9 + k) r (by omega) y hy)

/-! ## The last nine levels, as linear forms in `fib k` and `fib (k + 1)` -/

def ev (u v : ℕ) (s : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ :=
  (s.1 * u + s.2.1 * v, s.2.2.1 * u + s.2.2.2 * v)

def fA (s : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ := (s.1 + s.2.2.1, s.2.1 + s.2.2.2, s.1, s.2.1)
def fB (s : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ := (s.1 + s.2.2.1, s.2.1 + s.2.2.2, s.2.2.1, s.2.2.2)

lemma ev_fA (u v : ℕ) (s : ℕ × ℕ × ℕ × ℕ) : ev u v (fA s) = opA (ev u v s) := by
  simp only [ev, fA, opA, Prod.mk.injEq]
  exact ⟨by ring, trivial⟩

lemma ev_fB (u v : ℕ) (s : ℕ × ℕ × ℕ × ℕ) : ev u v (fB s) = opB (ev u v s) := by
  simp only [ev, fB, opB, Prod.mk.injEq]
  exact ⟨by ring, trivial⟩

def toF (y : ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ := (y.2, y.1, y.1 - y.2, y.2)

lemma iterA (a b : ℕ) (h : b ≤ a) :
    ∀ k, opA^[k] (a, b) = ev (Nat.fib k) (Nat.fib (k + 1)) (toF (a, b))
  | 0 => by simp [ev, toF]
  | k + 1 => by
    rw [Function.iterate_succ_apply', iterA a b h k]
    obtain ⟨d, rfl⟩ : ∃ d, a = b + d := ⟨a - b, by omega⟩
    have e : Nat.fib (k + 1 + 1) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
    simp only [ev, toF, opA, e, Nat.add_sub_cancel_left, Prod.mk.injEq]
    constructor <;> ring

def badL (i : ℕ) (s : ℕ × ℕ × ℕ × ℕ) : Bool :=
  decide (Nat.fib (9 - i + 1) * s.2.1 + Nat.fib (9 - i) * s.2.2.2 + 21 * Nat.fib 9 < Nat.fib 20 ∧
    Nat.fib (9 - i + 1) * s.1 + Nat.fib (9 - i) * s.2.2.1 + 21 * Nat.fib 8 +
      (Nat.fib (9 - i + 1) * s.2.1 + Nat.fib (9 - i) * s.2.2.2 + 21 * Nat.fib 9) <
        Nat.fib 19 + Nat.fib 20)

def condL (k i : ℕ) (x : ℕ × ℕ) : Prop :=
  Nat.fib (k + 20) ≤ f (9 - i) x + 21 * Nat.fib (k + 9)

lemma fib_k20 (k : ℕ) : Nat.fib (k + 20) = Nat.fib k * Nat.fib 19 + Nat.fib (k + 1) * Nat.fib 20 :=
  Nat.fib_add k 19

lemma fib_k9 (k : ℕ) : Nat.fib (k + 9) = Nat.fib k * Nat.fib 8 + Nat.fib (k + 1) * Nat.fib 9 :=
  Nat.fib_add k 8

lemma badL_sound (k i : ℕ) (s : ℕ × ℕ × ℕ × ℕ) (h : badL i s = true) :
    ¬ condL k i (ev (Nat.fib k) (Nat.fib (k + 1)) s) := by
  simp only [badL, decide_eq_true_eq] at h
  have key := lin_lt (Nat.fib 19) (Nat.fib 20)
    (Nat.fib (9 - i + 1) * s.1 + Nat.fib (9 - i) * s.2.2.1 + 21 * Nat.fib 8)
    (Nat.fib (9 - i + 1) * s.2.1 + Nat.fib (9 - i) * s.2.2.2 + 21 * Nat.fib 9) k h.1 h.2
  unfold condL f ev
  simp only
  rw [fib_k20 k, fib_k9 k]
  intro hc
  nlinarith

def LL : ℕ → List (ℕ × ℕ × ℕ × ℕ)
  | 0 => (good 9).map toF
  | i + 1 => ((LL i).flatMap (fun s => [fA s, fB s])).filter (fun s => !badL (i + 1) s)

lemma good9_le : ∀ y ∈ good 9, y.2 ≤ y.1 := by decide

lemma late_sound (k : ℕ) : ∀ i, ∀ s ∈ LL i, Q (9 + k + i) (ev (Nat.fib k) (Nat.fib (k + 1)) s) := by
  intro i
  induction i with
  | zero =>
    intro s hs
    simp only [LL, List.mem_map] at hs
    obtain ⟨⟨a, b⟩, hy, rfl⟩ := hs
    rw [← iterA a b (good9_le _ hy) k]
    simpa using Q_iterA (good_Q 9 _ hy) k
  | succ i ih =>
    intro s hs
    simp only [LL, List.mem_filter, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false] at hs
    obtain ⟨⟨t, ht, rfl | rfl⟩, -⟩ := hs
    · rw [ev_fA]; exact Q.a (ih t ht)
    · rw [ev_fB]; exact Q.b (ih t ht)

lemma late (k : ℕ) : ∀ i ≤ 9, ∀ x, Q (9 + k + i) x → condL k i x →
    ∃ s ∈ LL i, x = ev (Nat.fib k) (Nat.fib (k + 1)) s := by
  intro i
  induction i with
  | zero =>
    intro _ x hx hc
    have hc' : cond (9 + k) 0 x := by
      unfold cond; unfold condL at hc
      rw [show 9 + k + 0 + 11 = k + 20 by ring, show 9 + k + 0 = k + 9 by ring]; exact hc
    obtain ⟨⟨a, b⟩, hy, rfl⟩ := mid k 0 x hx hc'
    refine ⟨toF (a, b), List.mem_map.2 ⟨_, hy, rfl⟩, iterA a b (good9_le _ hy) k⟩
  | succ i ih =>
    intro hi x hx hc
    obtain ⟨y, hy, hxy⟩ := Q_pred hx
    have hb := (Q_bound hy).1
    have hcy : condL k i y := by
      unfold condL at hc ⊢
      have : f (9 - (i + 1)) x ≤ f (9 - i) y := by
        rw [show 9 - i = 9 - (i + 1) + 1 by omega]
        rcases hxy with rfl | rfl
        · rw [f_opA]
        · exact f_opB _ _ hb
      omega
    obtain ⟨t, ht, rfl⟩ := ih (by omega) y hy hcy
    rcases hxy with rfl | rfl
    · rw [← ev_fA] at hc ⊢
      refine ⟨fA t, ?_, rfl⟩
      simp only [LL, List.mem_filter, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨⟨t, ht, Or.inl rfl⟩, ?_⟩
      cases hbad : badL (i + 1) (fA t)
      · rfl
      · exact absurd hc (badL_sound k (i + 1) _ hbad)
    · rw [← ev_fB] at hc ⊢
      refine ⟨fB t, ?_, rfl⟩
      simp only [LL, List.mem_filter, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨⟨t, ht, Or.inr rfl⟩, ?_⟩
      cases hbad : badL (i + 1) (fB t)
      · rfl
      · exact absurd hc (badL_sound k (i + 1) _ hbad)

def tg : List (ℕ × ℕ) := [(4181, 6765), (3804, 6155), (3749, 6066), (3741, 6053), (3740, 6051)]

lemma LL9_tg : ∀ s ∈ LL 9, (s.1, s.2.1) ∈ tg := by decide

lemma LL9_has : ∀ p ∈ tg, ∃ s ∈ LL 9, (s.1, s.2.1) = p := by decide


lemma f_zero (x : ℕ × ℕ) : f 0 x = x.1 := by simp [f]

theorem a_big (k : ℕ) : a (k + 18) = 3740 * Nat.fib k + 6051 * Nat.fib (k + 1) := by
  set u := Nat.fib k with hu
  set v := Nat.fib (k + 1) with hv
  have hv1 : 1 ≤ v := Nat.fib_pos.2 (by omega)
  have hN : 9 + k + 9 = k + 18 := by ring
  have hmem : ∀ p ∈ tg, p.1 * u + p.2 * v ∈ (Finset.range (2 ^ (k + 18))).image (T (k + 18)) := by
    intro p hp
    obtain ⟨s, hs, hsp⟩ := LL9_has p hp
    rw [mem_row_Q]
    refine ⟨ev u v s, hN ▸ late_sound k 9 s hs, Or.inl ?_⟩
    rw [← hsp]; rfl
  unfold a
  apply getD4 _ (4181 * u + 6765 * v) (3804 * u + 6155 * v) (3749 * u + 6066 * v)
    (3741 * u + 6053 * v)
  · omega
  · omega
  · omega
  · omega
  · exact hmem (4181, 6765) (by simp [tg])
  · exact hmem (3804, 6155) (by simp [tg])
  · exact hmem (3749, 6066) (by simp [tg])
  · exact hmem (3741, 6053) (by simp [tg])
  · exact hmem (3740, 6051) (by simp [tg])
  · intro w hw hθ
    rw [mem_row_Q] at hw
    obtain ⟨x, hx, rfl | rfl⟩ := hw
    · have hc : condL k 9 x := by
        unfold condL
        rw [show 9 - 9 = 0 from rfl, f_zero, fib_k20 k, fib_k9 k]
        simp only [show Nat.fib 19 = 4181 from rfl, show Nat.fib 20 = 6765 from rfl,
          show Nat.fib 8 = 21 from rfl, show Nat.fib 9 = 34 from rfl]
        rw [← hu, ← hv]
        omega
      obtain ⟨s, hs, rfl⟩ := late k 9 le_rfl x (hN ▸ hx) hc
      have := LL9_tg s hs
      simp only [tg, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
      simp only [ev]
      rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rw [h1, h2, ← hu, ← hv] <;> omega
    · exfalso
      have hb := (Q_bound hx).2.2
      have e : Nat.fib (k + 18 + 1) = u * Nat.fib 18 + v * Nat.fib 19 := Nat.fib_add k 18
      simp only [show Nat.fib 18 = 2584 from rfl, show Nat.fib 19 = 4181 from rfl] at e
      omega

/-! ## Small rows, by a pruned search -/

def prs (N θ : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => [(1, 1)]
  | n + 1 => ((prs N θ n).flatMap (fun x => [opA x, opB x])).filter
      (fun y => decide (θ ≤ f (N - (n + 1)) y))

lemma prs_sound (N θ : ℕ) : ∀ n, ∀ x ∈ prs N θ n, Q n x := by
  intro n
  induction n with
  | zero => intro x hx; simp [prs] at hx; subst hx; exact Q.base
  | succ n ih =>
    intro x hx
    simp only [prs, List.mem_filter, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    obtain ⟨⟨y, hy, rfl | rfl⟩, -⟩ := hx
    · exact Q.a (ih y hy)
    · exact Q.b (ih y hy)

lemma prs_complete (N θ : ℕ) : ∀ n ≤ N, ∀ x, Q n x → θ ≤ f (N - n) x → x ∈ prs N θ n := by
  intro n
  induction n with
  | zero => intro _ x hx _; rw [Q_zero hx]; simp [prs]
  | succ n ih =>
    intro hn x hx hθ
    obtain ⟨y, hy, hxy⟩ := Q_pred hx
    have hb := (Q_bound hy).1
    have hfy : f (N - (n + 1)) x ≤ f (N - n) y := by
      rw [show N - n = N - (n + 1) + 1 by omega]
      rcases hxy with rfl | rfl
      · rw [f_opA]
      · exact f_opB _ _ hb
    have hy' := ih (by omega) y hy (le_trans hθ hfy)
    simp only [prs, List.mem_filter, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false, decide_eq_true_eq]
    exact ⟨⟨y, hy', hxy⟩, hθ⟩

def chkN (N v1 v2 v3 v4 v5 : ℕ) : Bool :=
  decide (v2 < v1 ∧ v3 < v2 ∧ v4 < v3 ∧ v5 < v4 ∧ Nat.fib (N + 1) < v5 ∧
    (∀ y ∈ prs N v5 N, v5 ≤ y.1 → y.1 = v1 ∨ y.1 = v2 ∨ y.1 = v3 ∨ y.1 = v4 ∨ y.1 = v5) ∧
    v1 ∈ (prs N v5 N).map Prod.fst ∧ v2 ∈ (prs N v5 N).map Prod.fst ∧
    v3 ∈ (prs N v5 N).map Prod.fst ∧ v4 ∈ (prs N v5 N).map Prod.fst ∧
    v5 ∈ (prs N v5 N).map Prod.fst)

lemma a_of_chkN (N v1 v2 v3 v4 v5 : ℕ) (h : chkN N v1 v2 v3 v4 v5 = true) : a N = v5 := by
  simp only [chkN, decide_eq_true_eq] at h
  obtain ⟨h12, h23, h34, h45, hF, hall, m1, m2, m3, m4, m5⟩ := h
  have hmem : ∀ w ∈ (prs N v5 N).map Prod.fst, w ∈ (Finset.range (2 ^ N)).image (T N) := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
    exact (mem_row_Q N _).2 ⟨x, prs_sound N v5 N x hx, Or.inl rfl⟩
  unfold a
  apply getD4 _ v1 v2 v3 v4 v5 h12 h23 h34 h45 (hmem _ m1) (hmem _ m2) (hmem _ m3) (hmem _ m4)
    (hmem _ m5)
  intro w hw hθ
  rw [mem_row_Q] at hw
  obtain ⟨x, hx, rfl | rfl⟩ := hw
  · have hx' := prs_complete N v5 N le_rfl x hx (by rw [Nat.sub_self, f_zero]; exact hθ)
    exact hall x hx' hθ
  · have := (Q_bound hx).2.2
    omega

lemma a3 : a 3 = 1 := by
  unfold a
  apply getD4 _ 5 4 3 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) <;> decide

lemma a4 : a 4 = 3 := by
  unfold a
  apply getD4 _ 8 7 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) <;> decide

lemma a5 : a 5 = 9 := a_of_chkN 5 13 12 11 10 9 (by decide)
lemma a6 : a 6 = 16 := a_of_chkN 6 21 19 18 17 16 (by decide)
lemma a7 : a 7 = 27 := a_of_chkN 7 34 31 30 29 27 (by decide)
lemma a8 : a 8 = 46 := a_of_chkN 8 55 50 49 47 46 (by decide)
lemma a9 : a 9 = 76 := a_of_chkN 9 89 81 80 79 76 (by decide)
lemma a10 : a 10 = 123 := a_of_chkN 10 144 131 129 128 123 (by decide)
lemma a11 : a 11 = 207 := a_of_chkN 11 233 212 209 208 207 (by decide)
lemma a12 : a 12 = 335 := a_of_chkN 12 377 343 338 337 335 (by decide)
lemma a13 : a 13 = 545 := a_of_chkN 13 610 555 547 546 545 (by decide)
lemma a14 : a 14 = 882 := a_of_chkN 14 987 898 885 883 882 (by decide)
lemma a15 : a 15 = 1428 := a_of_chkN 15 1597 1453 1432 1429 1428 (by decide)
lemma a16 : a 16 = 2311 := a_of_chkN 16 2584 2351 2317 2312 2311 (by decide)
lemma a17 : a 17 = 3740 := a_of_chkN 17 4181 3804 3749 3741 3740 (by decide)


lemma a18 : a 18 = 6051 := by rw [a_big 0]; simp
lemma a19 : a 19 = 9791 := by rw [a_big 1]; simp

lemma arec (t : ℕ) : a (t + 20) = a (t + 19) + a (t + 18) := by
  rw [show t + 20 = (t + 2) + 18 by ring, show t + 19 = (t + 1) + 18 by ring, a_big, a_big, a_big]
  have h1 : Nat.fib (t + 2) = Nat.fib t + Nat.fib (t + 1) := Nat.fib_add_two
  have h2 : Nat.fib (t + 2 + 1) = Nat.fib (t + 1) + Nat.fib (t + 2) := Nat.fib_add_two
  rw [show t + 1 + 1 = t + 2 by ring, h2, h1]
  ring

open PowerSeries in
theorem result : type_of% @OMA.S_oeis_a244475.main := by
  set A : PowerSeries ℚ := PowerSeries.mk (fun n => if n < 3 then (0 : ℚ) else (a n : ℚ)) with hA
  have hD : A * (1 - X - X ^ 2) = A - A * X ^ 1 - A * X ^ 2 := by ring
  have hN : (X ^ 3 * (X ^ 14 + X ^ 13 + X ^ 12 + 2 * X ^ 11 + 3 * X ^ 10 + 5 * X ^ 9 + 8 * X ^ 8 +
      X ^ 7 + 3 * X ^ 6 + 3 * X ^ 5 + 2 * X ^ 4 + 4 * X ^ 3 + 5 * X ^ 2 + 2 * X + 1) :
        PowerSeries ℚ) =
      X ^ 17 + X ^ 16 + X ^ 15 + C (2 : ℚ) * X ^ 14 + C (3 : ℚ) * X ^ 13 + C (5 : ℚ) * X ^ 12 +
        C (8 : ℚ) * X ^ 11 + X ^ 10 + C (3 : ℚ) * X ^ 9 + C (3 : ℚ) * X ^ 8 + C (2 : ℚ) * X ^ 7 +
        C (4 : ℚ) * X ^ 6 + C (5 : ℚ) * X ^ 5 + C (2 : ℚ) * X ^ 4 + X ^ 3 := by
    simp only [map_ofNat]; ring
  rw [hD, hN]
  ext n
  simp only [map_sub, map_add, coeff_mul_X_pow', coeff_X_pow, hA, coeff_mk]
  rcases Nat.lt_or_ge n 20 with h | h
  · interval_cases n <;>
      simp [a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19] <;>
      norm_num
  · obtain ⟨t, rfl⟩ : ∃ t, n = t + 20 := ⟨n - 20, by omega⟩
    have e := arec t
    have e' : ((a (t + 20) : ℕ) : ℚ) = (a (t + 19) : ℚ) + (a (t + 18) : ℚ) := by exact_mod_cast e
    rw [show t + 20 - 1 = t + 19 by omega, show t + 20 - 2 = t + 18 by omega]
    simp (disch := omega) only [coeff_C, if_pos, if_neg, add_zero]
    rw [e']; ring

end OMA.H244475

theorem OMA.solution : type_of% @OMA.S_oeis_a244475.main := OMA.H244475.result

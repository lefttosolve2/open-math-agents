import OMAStatements.S_oeis_a288217

namespace OMA.S_oeis_a288217

open Filter Topology





/-! ### One pass -/

/-- Induction along the cases of `step`. -/
theorem q1 {P : List ℕ → Prop} (h0 : P []) (h00 : ∀ l, P l → P (0 :: 0 :: l))
    (h10 : ∀ l, P l → P (1 :: 0 :: l)) (hz : P [0]) (ho : P [1])
    (hzy : ∀ y l, P ((y + 1) :: l) → P (0 :: (y + 1) :: l))
    (hoy : ∀ y l, P ((y + 1) :: l) → P (1 :: (y + 1) :: l))
    (hx : ∀ x l, P l → P ((x + 2) :: l)) : ∀ u, P u := by
  have key : ∀ n, ∀ u : List ℕ, u.length ≤ n → P u := by
    intro n
    induction n with
    | zero =>
      intro u hu
      cases u with
      | nil => exact h0
      | cons x l => simp at hu
    | succ n ih =>
      intro u hu
      rcases u with _ | ⟨x, l⟩
      · exact h0
      · simp only [List.length_cons] at hu
        rcases x with _ | _ | x
        · rcases l with _ | ⟨y, l⟩
          · exact hz
          · rcases y with _ | y
            · exact h00 l (ih l (by simp at hu; omega))
            · exact hzy y l (ih _ (by simpa using hu))
        · rcases l with _ | ⟨y, l⟩
          · exact ho
          · rcases y with _ | y
            · exact h10 l (ih l (by simp at hu; omega))
            · exact hoy y l (ih _ (by simpa using hu))
        · exact hx x l (ih l (by omega))
  exact fun u => key u.length u le_rfl

/-- A pass reads a final 10 as one pair, so the pass over x 1 0 w is the pass over x 1 0
followed by the pass over w. -/
lemma q2 (u : List ℕ) : ∀ w, step (u ++ 1 :: 0 :: w) = step (u ++ [1, 0]) ++ step w := by
  refine q1 (P := fun u => ∀ w, step (u ++ 1 :: 0 :: w) = step (u ++ [1, 0]) ++ step w)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ u
  · intro w
    rfl
  · intro l ih w
    show 1 :: 0 :: 0 :: 0 :: step (l ++ 1 :: 0 :: w) =
      1 :: 0 :: 0 :: 0 :: step (l ++ [1, 0]) ++ step w
    rw [ih]
    rfl
  · intro l ih w
    show 0 :: 1 :: 0 :: step (l ++ 1 :: 0 :: w) = 0 :: 1 :: 0 :: step (l ++ [1, 0]) ++ step w
    rw [ih]
    rfl
  · intro w
    rfl
  · intro w
    rfl
  · intro y l ih w
    show 0 :: step ((y + 1) :: l ++ 1 :: 0 :: w) = 0 :: step ((y + 1) :: l ++ [1, 0]) ++ step w
    rw [ih]
    rfl
  · intro y l ih w
    show 1 :: step ((y + 1) :: l ++ 1 :: 0 :: w) = 1 :: step ((y + 1) :: l ++ [1, 0]) ++ step w
    rw [ih]
    rfl
  · intro x l ih w
    show (x + 2) :: step (l ++ 1 :: 0 :: w) = (x + 2) :: step (l ++ [1, 0]) ++ step w
    rw [ih]
    rfl

/-! ### Tokens -/

/-- The token j is the word 0^j 1 0. -/
def tok (j : ℕ) : List ℕ := List.replicate j 0 ++ [1, 0]

/-- The word of a list of tokens. -/
def q3 (s : List ℕ) : List ℕ := s.flatMap tok

/-- The images of the tokens: 10 -> 010, 010 -> 0010, 0010 -> 10.00010, 00010 -> 10.000010,
000010 -> 10.0010.00010. -/
def q4 : ℕ → List ℕ
  | 0 => [1]
  | 1 => [2]
  | 2 => [0, 3]
  | 3 => [0, 4]
  | _ => [0, 2, 3]

/-- The token morphism. -/
def tau (s : List ℕ) : List ℕ := s.flatMap q4

/-- All tokens are 0, 1, 2, 3 or 4. -/
def q5 (s : List ℕ) : Prop := ∀ k ∈ s, k ≤ 4

lemma q6 (k : ℕ) (s : List ℕ) : q3 (k :: s) = tok k ++ q3 s := by
  simp [q3]

lemma q7 (u v : List ℕ) : q3 (u ++ v) = q3 u ++ q3 v := by
  simp [q3]

lemma q8 (k : ℕ) (s : List ℕ) : tau (k :: s) = q4 k ++ tau s := by
  simp [tau]

lemma q9 (u v : List ℕ) : tau (u ++ v) = tau u ++ tau v := by
  simp [tau]

lemma q10 (k : ℕ) : tau [k] = q4 k := by
  simp [tau]

lemma q11 (k : ℕ) : q5 (q4 k) := by
  intro x hx
  rcases k with _ | _ | _ | _ | k <;> simp [q4] at hx <;> omega

lemma q12 (s : List ℕ) : q5 (tau s) := by
  intro x hx
  simp only [tau, List.mem_flatMap] at hx
  obtain ⟨k, -, hk⟩ := hx
  exact q11 k x hk

lemma q13 {k : ℕ} {s : List ℕ} (h : q5 (k :: s)) : k ≤ 4 ∧ q5 s :=
  ⟨h k (by simp), fun x hx => h x (by simp [hx])⟩

lemma q14 {x : ℕ} (hx : x ≤ 4) : q5 [x] := by
  intro y hy
  simp at hy
  omega

lemma q15 (s w : List ℕ) : step (q3 s ++ w) = step (q3 s) ++ step w := by
  induction s with
  | nil => rfl
  | cons k s ih =>
    have e1 : q3 (k :: s) ++ w = List.replicate k 0 ++ 1 :: 0 :: (q3 s ++ w) := by
      simp [q6, tok]
    have e2 : q3 (k :: s) = List.replicate k 0 ++ 1 :: 0 :: q3 s := by
      simp [q6, tok]
    rw [e1, q2 (List.replicate k 0) (q3 s ++ w), ih, e2,
      q2 (List.replicate k 0) (q3 s)]
    simp only [List.append_assoc]

lemma q16 (k : ℕ) (hk : k ≤ 4) : step (tok k) = q3 (q4 k) := by
  interval_cases k <;> rfl

lemma q17 (s : List ℕ) (hs : q5 s) : step (q3 s) = q3 (tau s) := by
  induction s with
  | nil => rfl
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := q13 hs
    have e : q3 (k :: s) = q3 [k] ++ q3 s := by simp [q3]
    rw [e, q15, show q3 [k] = tok k by simp [q3], q16 k hk, ih hs',
      q8, q7]

lemma q18 (n : ℕ) (u v : List ℕ) : tau^[n] (u ++ v) = tau^[n] u ++ tau^[n] v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, q9, ih]

lemma q19 (n : ℕ) (s : List ℕ) (hs : q5 s) : q5 (tau^[n] s) := by
  cases n with
  | zero => exact hs
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact q12 _

/-! ### The iterates -/

/-- X n: the tokens of iterate n before its last two letters 00. -/
def X : ℕ → List ℕ
  | 0 => []
  | n + 1 => tau (X n) ++ [0]

lemma q20 (n : ℕ) : q5 (X n) := by
  induction n with
  | zero => intro x hx; simp [X] at hx
  | succ n ih =>
    intro x hx
    simp only [X, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | hx
    · exact q12 _ x hx
    · omega

lemma q21 (n : ℕ) : iter n = q3 (X n) ++ [0, 0] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show iter (n + 1) = step (iter n) from rfl, ih, q15,
      q17 _ (q20 n), X, q7, List.append_assoc]
    rfl

lemma q22 (n : ℕ) : X (n + 1) = tau^[n] [0] ++ X n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : X (n + 1 + 1) = tau (X (n + 1)) ++ [0] := rfl
    rw [h1]
    conv_lhs => rw [ih]
    rw [q9, Function.iterate_succ_apply', List.append_assoc]
    rfl

/-- The first part of iterate n + 1 is the word of the tokens tau^n(0). -/
lemma q23 (n : ℕ) : q3 (tau^[n] [0]) <+: iter (n + 1) := by
  rw [q21, q22, q7, List.append_assoc]
  exact List.prefix_append _ _

/-! ### The limiting word -/

/-- Q m: the word of the tokens tau^(3m)(2). -/
def Q (m : ℕ) : List ℕ := q3 (tau^[3 * m] [2])

lemma q24 : tau^[3] [2] = [2] ++ [1, 0, 2, 3] := rfl

lemma q25 (m : ℕ) : Q m <+: Q (m + 1) := by
  unfold Q
  rw [show 3 * (m + 1) = 3 * m + 3 by ring, Function.iterate_add_apply, q24,
    q18, q7]
  exact List.prefix_append _ _

lemma q26 {m n : ℕ} (h : m ≤ n) : Q m <+: Q n := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n _ ih => exact ih.trans (q25 n)

lemma q27 (s : List ℕ) (hs : s ≠ []) : 1 ≤ (q3 s).length := by
  rcases s with _ | ⟨k, s⟩
  · exact absurd rfl hs
  · rw [q6, List.length_append]
    simp [tok]
    omega

lemma q28 (k : ℕ) : q4 k ≠ [] := by
  rcases k with _ | _ | _ | _ | k <;> simp [q4]

lemma q29 (s : List ℕ) (hs : s ≠ []) : tau s ≠ [] := by
  rcases s with _ | ⟨k, s⟩
  · exact absurd rfl hs
  · rw [q8]
    intro h
    exact q28 k (List.append_eq_nil_iff.mp h).1

lemma q30 (n : ℕ) (s : List ℕ) (hs : s ≠ []) : tau^[n] s ≠ [] := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (q29 s hs)

lemma q31 (n : ℕ) : tau^[n] [] = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

lemma q32 (m : ℕ) : (Q m).length + 1 ≤ (Q (m + 1)).length := by
  unfold Q
  rw [show 3 * (m + 1) = 3 * m + 3 by ring, Function.iterate_add_apply, q24,
    q18, q7, List.length_append]
  have := q27 _ (q30 (3 * m) [1, 0, 2, 3] (by simp))
  omega

lemma q33 (m : ℕ) : m + 4 ≤ (Q m).length := by
  induction m with
  | zero => decide
  | succ m ih =>
    have := q32 m
    omega

/-- Q m begins iterate 3k for every k >= m + 1. -/
lemma q34 (m k : ℕ) (h : m ≤ k) : Q m <+: iter (3 * (k + 1)) := by
  have e : 3 * (k + 1) = (3 * k + 2) + 1 := by ring
  rw [e]
  refine (q26 h).trans ?_
  have hq : Q k = q3 (tau^[3 * k + 2] [0]) := by
    unfold Q
    rw [Function.iterate_add_apply]
    rfl
  rw [hq]
  exact q23 _

lemma q35 {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) {i : ℕ} (hi : i < l₁.length) :
    l₁.getD i 0 = l₂.getD i 0 := by
  obtain ⟨s, rfl⟩ := h
  rw [List.getD_append _ _ _ _ hi]

lemma q36 (m i : ℕ) (hi : i < (Q m).length) : W i = (Q m).getD i 0 := by
  unfold W
  have hi' : i < (Q i).length := by have := q33 i; omega
  rw [← q35 (q34 i i le_rfl) hi']
  rcases le_total i m with h | h
  · exact q35 (q26 h) hi'
  · exact (q35 (q26 h) hi).symm

/-! ### The golden ratio -/

lemma q37 : ∃ x : ℝ, 1.618 ≤ x ∧ x ≤ 1.6181 ∧ x ^ 2 - x - 1 = 0 := by
  have hc : ContinuousOn (fun x : ℝ => x ^ 2 - x - 1) (Set.Icc 1.618 1.6181) := by
    fun_prop
  have h := intermediate_value_Icc (show (1.618 : ℝ) ≤ 1.6181 by norm_num) hc
  have h0 : (0 : ℝ) ∈ Set.Icc ((fun x : ℝ => x ^ 2 - x - 1) 1.618)
      ((fun x : ℝ => x ^ 2 - x - 1) 1.6181) := by
    constructor <;> norm_num
  obtain ⟨x, ⟨hx1, hx2⟩, hx⟩ := h h0
  exact ⟨x, hx1, hx2, hx⟩

/-- The golden ratio, the Perron root of the token morphism. -/
noncomputable def phi : ℝ := Classical.choose q37

lemma q38 : 1.618 ≤ phi ∧ phi ≤ 1.6181 ∧ phi ^ 2 - phi - 1 = 0 :=
  Classical.choose_spec q37

/-- The limiting number of letters 0 per letter 1, phi^2 = phi + 1. -/
noncomputable def cc : ℝ := phi + 1

lemma q39 : 2.618 ≤ cc ∧ cc ≤ 2.6181 := by
  obtain ⟨h1, h2, -⟩ := q38
  unfold cc
  constructor <;> linarith

/-! ### Deviation of token lists -/

/-- For a list of tokens, the number of letters 0 minus c times the number of letters 1. -/
noncomputable def g (s : List ℕ) : ℝ := (s.sum : ℝ) + (s.length : ℝ) - cc * (s.length : ℝ)

lemma q40 (u v : List ℕ) : g (u ++ v) = g u + g v := by
  simp only [g, List.sum_append, List.length_append]
  push_cast
  ring

lemma q41 (k : ℕ) : g [k] = k + 1 - cc := by
  simp [g]

lemma q42 (s : List ℕ) (hs : q5 s) :
    s.sum = s.count 1 + 2 * s.count 2 + 3 * s.count 3 + 4 * s.count 4 ∧
      s.length = s.count 0 + s.count 1 + s.count 2 + s.count 3 + s.count 4 := by
  induction s with
  | nil => simp
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := q13 hs
    obtain ⟨h1, h2⟩ := ih hs'
    interval_cases k <;> simp [List.count_cons] <;> omega

lemma q43 (s : List ℕ) (hs : q5 s) :
    (tau s).count 0 = s.count 2 + s.count 3 + s.count 4 ∧ (tau s).count 1 = s.count 0 ∧
      (tau s).count 2 = s.count 1 + s.count 4 ∧ (tau s).count 3 = s.count 2 + s.count 4 ∧
      (tau s).count 4 = s.count 3 := by
  induction s with
  | nil => simp [tau]
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := q13 hs
    obtain ⟨h0, h1, h2, h3, h4⟩ := ih hs'
    rw [q8, List.count_append, List.count_append, List.count_append, List.count_append,
      List.count_append]
    interval_cases k <;> simp [q4, List.count_cons] <;> omega

lemma q44 (s : List ℕ) (hs : q5 s) :
    g s = (1 - cc) * (s.count 0 : ℝ) + (2 - cc) * (s.count 1 : ℝ) + (3 - cc) * (s.count 2 : ℝ) +
      (4 - cc) * (s.count 3 : ℝ) + (5 - cc) * (s.count 4 : ℝ) := by
  obtain ⟨h1, h2⟩ := q42 s hs
  unfold g
  rw [h1, h2]
  push_cast
  ring

/-- After one step the deviation is multiplied by 1 - phi = -1/phi at every step. -/
lemma q45 (s : List ℕ) (hs : q5 s) : g (tau (tau s)) = (1 - phi) * g (tau s) := by
  obtain ⟨-, -, hp⟩ := q38
  have hv := q12 s
  obtain ⟨a0, a1, a2, a3, a4⟩ := q43 s hs
  obtain ⟨b0, b1, b2, b3, b4⟩ := q43 (tau s) hv
  rw [q44 _ (q12 _), q44 _ hv, b0, b1, b2, b3, b4, a0, a1, a2, a3, a4]
  unfold cc
  push_cast
  linear_combination (-(s.count 0 : ℝ) - (s.count 1 : ℝ) - 2 * (s.count 2 : ℝ) -
    2 * (s.count 3 : ℝ) - 3 * (s.count 4 : ℝ)) * hp

lemma q46 (x : ℕ) (hx : x ≤ 4) : |g (tau [x])| ≤ 0.77 := by
  obtain ⟨h1, h2⟩ := q39
  have e0 : g [1] = 2 - cc := by simp [g] <;> ring
  have e1 : g [2] = 3 - cc := by simp [g] <;> ring
  have e2 : g [0, 3] = 5 - 2 * cc := by simp [g] <;> ring
  have e3 : g [0, 4] = 6 - 2 * cc := by simp [g] <;> ring
  have e4 : g [0, 2, 3] = 8 - 3 * cc := by simp [g] <;> ring
  rw [q10]
  interval_cases x
  · rw [show q4 0 = [1] from rfl, e0, abs_le]; constructor <;> linarith
  · rw [show q4 1 = [2] from rfl, e1, abs_le]; constructor <;> linarith
  · rw [show q4 2 = [0, 3] from rfl, e2, abs_le]; constructor <;> linarith
  · rw [show q4 3 = [0, 4] from rfl, e3, abs_le]; constructor <;> linarith
  · rw [show q4 4 = [0, 2, 3] from rfl, e4, abs_le]; constructor <;> linarith

lemma q47 (j x : ℕ) (hx : x ≤ 4) : |g (tau^[j + 1] [x])| ≤ 0.77 * 0.62 ^ j := by
  obtain ⟨hp1, hp2, -⟩ := q38
  induction j with
  | zero =>
    simp only [zero_add, Function.iterate_one, pow_zero, mul_one]
    exact q46 x hx
  | succ j ih =>
    have hv : q5 (tau^[j] [x]) := q19 j _ (q14 hx)
    have e : tau^[j + 1 + 1] [x] = tau (tau (tau^[j] [x])) := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have e1 : tau^[j + 1] [x] = tau (tau^[j] [x]) := Function.iterate_succ_apply' _ _ _
    rw [e, q45 _ hv, ← e1, abs_mul, abs_of_neg (by linarith : 1 - phi < 0), neg_sub, pow_succ]
    have hp : 0 ≤ (0.62 : ℝ) ^ j := by positivity
    have h := mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ phi - 1)
    have h2 : (phi - 1) * (0.77 * 0.62 ^ j) ≤ 0.62 * (0.77 * 0.62 ^ j) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith

lemma q48 (j x : ℕ) (hx : x ≤ 4) : |g (tau^[j] [x])| ≤ 2.4 := by
  obtain ⟨h1, h2⟩ := q39
  rcases j with _ | j
  · simp only [Function.iterate_zero, id, q41]
    have : (x : ℝ) ≤ 4 := by exact_mod_cast hx
    have h0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
    rw [abs_le]
    constructor <;> linarith
  · have h := q47 j x hx
    have : (0.62 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith

/-! ### Prefixes of token lists -/

lemma q49 (j : ℕ) : ∀ u v, tau^[j] (u ++ v) = tau^[j] u ++ tau^[j] v :=
  q18 j

/-- Splitting a prefix of the image of a token list along its tokens. -/
lemma q50 (T : List ℕ → List ℕ) (hT : ∀ u v, T (u ++ v) = T u ++ T v) (b : ℝ)
    (hb0 : 0 ≤ b)
    (hb : ∀ y, y ≤ 4 → ∀ i ≤ (T [y]).length, |g ((T [y]).take i)| ≤ b) :
    ∀ ys : List ℕ, q5 ys → ∀ i ≤ (T ys).length,
      ∃ q ≤ ys.length, |g ((T ys).take i) - g (T (ys.take q))| ≤ b := by
  have hnil : T [] = [] := by
    have h := hT [] []
    simp only [List.append_nil] at h
    have hl := congrArg List.length h
    rw [List.length_append] at hl
    exact List.eq_nil_of_length_eq_zero (by omega)
  intro ys
  induction ys with
  | nil =>
    intro _ i hi
    rw [hnil] at hi ⊢
    simp at hi
    subst hi
    exact ⟨0, le_rfl, by simp [hnil, g, hb0]⟩
  | cons y ys ih =>
    intro hv i hi
    obtain ⟨hy, hv'⟩ := q13 hv
    have e : T (y :: ys) = T [y] ++ T ys := by rw [← hT]; rfl
    rw [e] at hi ⊢
    rw [List.length_append] at hi
    rcases le_or_gt i (T [y]).length with h | h
    · refine ⟨0, by omega, ?_⟩
      rw [List.take_append_of_le_length h, List.take_zero, hnil]
      simpa [g] using hb y hy i h
    · obtain ⟨q, hq, hq'⟩ := ih hv' (i - (T [y]).length) (by omega)
      refine ⟨q + 1, by simp; omega, ?_⟩
      rw [List.take_append, List.take_of_length_le h.le, q40,
        show (y :: ys).take (q + 1) = [y] ++ ys.take q from rfl, hT, q40]
      have : g (T [y]) + g ((T ys).take (i - (T [y]).length)) - (g (T [y]) + g (T (ys.take q)))
          = g ((T ys).take (i - (T [y]).length)) - g (T (ys.take q)) := by ring
      rw [this]
      exact hq'

/-- The deviation of the image of a short token list under tau^(J+1). -/
lemma q51 (J : ℕ) : ∀ u : List ℕ, q5 u →
    |g (tau^[J + 1] u)| ≤ u.length * (0.77 * 0.62 ^ J) := by
  intro u
  induction u with
  | nil =>
    intro _
    rw [q31]
    simp [g]
  | cons y u ih =>
    intro hu
    obtain ⟨hy, hu'⟩ := q13 hu
    rw [show y :: u = [y] ++ u from rfl, q18, q40, List.length_append]
    have a1 := q47 J y hy
    have a2 := ih hu'
    have a3 := abs_add_le (g (tau^[J + 1] [y])) (g (tau^[J + 1] u))
    push_cast
    simp only [List.length_singleton, Nat.cast_one]
    linarith

lemma q52 (x : ℕ) : (q4 x).length ≤ 3 := by
  rcases x with _ | _ | _ | _ | x <;> simp [q4]

/-- |g| over the prefixes of tau^(J+1)(x). -/
lemma q53 (J : ℕ) : ∀ x, x ≤ 4 → ∀ i ≤ (tau^[J + 1] [x]).length,
    |g ((tau^[J + 1] [x]).take i)| ≤ 16 - 9.9 * 0.62 ^ (J + 1) := by
  obtain ⟨hc1, hc2⟩ := q39
  induction J with
  | zero =>
    intro x hx i hi
    simp only [zero_add, Function.iterate_one, q10] at hi ⊢
    have hv : q5 ((q4 x).take i) := fun y hy => q11 x y (List.mem_of_mem_take hy)
    have hl : ((q4 x).take i).length ≤ 3 := by
      rw [List.length_take]; have := q52 x; omega
    have key : ∀ u : List ℕ, q5 u → |g u| ≤ u.length * 2.4 := by
      intro u
      induction u with
      | nil => intro _; simp [g]
      | cons y u ih =>
        intro hu
        obtain ⟨hy, hu'⟩ := q13 hu
        rw [show y :: u = [y] ++ u from rfl, q40, List.length_append]
        have b1 := q48 0 y hy
        simp only [Function.iterate_zero, id] at b1
        have b2 := ih hu'
        have b3 := abs_add_le (g [y]) (g u)
        push_cast
        simp only [List.length_singleton, Nat.cast_one]
        linarith
    have h := key _ hv
    have hl' : (((q4 x).take i).length : ℝ) ≤ 3 := by exact_mod_cast hl
    norm_num
    nlinarith
  | succ J ih =>
    intro x hx i hi
    have hp : 0 ≤ (0.62 : ℝ) ^ J := by positivity
    have e : tau^[J + 1 + 1] [x] = tau^[J + 1] (q4 x) := by
      rw [Function.iterate_succ_apply, q10]
    rw [e] at hi ⊢
    have hb0 : (0 : ℝ) ≤ 16 - 9.9 * 0.62 ^ (J + 1) := by
      have : (0.62 : ℝ) ^ (J + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    obtain ⟨q, hq, hq'⟩ := q50 (tau^[J + 1]) (q49 (J + 1)) _ hb0 ih (q4 x)
      (q11 x) i hi
    have hvq : q5 ((q4 x).take q) := fun y hy => q11 x y (List.mem_of_mem_take hy)
    have hfirst : |g (tau^[J + 1] ((q4 x).take q))| ≤ 3 * (0.77 * 0.62 ^ J) := by
      have h := q51 J _ hvq
      have hl : (((q4 x).take q).length : ℝ) ≤ 3 := by
        have : ((q4 x).take q).length ≤ 3 := by
          rw [List.length_take]; have := q52 x; omega
        exact_mod_cast this
      have hpos : 0 ≤ 0.77 * (0.62 : ℝ) ^ J := by positivity
      nlinarith
    have htri : |g ((tau^[J + 1] (q4 x)).take i)| ≤
        |g (tau^[J + 1] ((q4 x).take q))| + (16 - 9.9 * 0.62 ^ (J + 1)) := by
      have := abs_sub_abs_le_abs_sub (g ((tau^[J + 1] (q4 x)).take i))
        (g (tau^[J + 1] ((q4 x).take q)))
      linarith
    have e1 : (0.62 : ℝ) ^ (J + 1) = 0.62 ^ J * 0.62 := pow_succ _ _
    have e2 : (0.62 : ℝ) ^ (J + 1 + 1) = 0.62 ^ J * 0.62 * 0.62 := by rw [pow_succ, pow_succ]
    rw [e2]
    rw [e1] at htri
    linarith

/-- |g| <= 16 over the prefixes of tau^J(x). -/
lemma q54 (J x : ℕ) (hx : x ≤ 4) (i : ℕ) (hi : i ≤ (tau^[J] [x]).length) :
    |g ((tau^[J] [x]).take i)| ≤ 16 := by
  rcases J with _ | J
  · obtain ⟨hc1, hc2⟩ := q39
    simp only [Function.iterate_zero, id, List.length_cons, List.length_nil] at hi ⊢
    interval_cases i
    · simp [g]
    · simp only [List.take_succ_cons, List.take_zero, q41]
      have : (x : ℝ) ≤ 4 := by exact_mod_cast hx
      have h0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
      rw [abs_le]
      constructor <;> linarith
  · have h := q53 J x hx i hi
    have : (0 : ℝ) ≤ 0.62 ^ (J + 1) := by positivity
    linarith

/-! ### Letters -/

/-- For a word, the number of letters 0 minus c times the number of letters 1. -/
noncomputable def gL (L : List ℕ) : ℝ := (L.count 0 : ℝ) - cc * (L.count 1 : ℝ)

lemma q55 (u v : List ℕ) : gL (u ++ v) = gL u + gL v := by
  simp only [gL, List.count_append]
  push_cast
  ring

lemma q56 (k : ℕ) : gL (tok k) = g [k] := by
  simp [gL, g, tok, List.count_replicate, List.count_cons] <;> ring

lemma q57 (k : ℕ) (hk : k ≤ 4) (r : ℕ) : |gL ((tok k).take r)| ≤ 5 := by
  obtain ⟨hc1, hc2⟩ := q39
  have hz : ((tok k).take r).count 0 ≤ 5 := by
    calc ((tok k).take r).count 0 ≤ (tok k).count 0 := List.Sublist.count_le _ (List.take_sublist _ _)
      _ ≤ 5 := by simp [tok, List.count_replicate]; omega
  have ho : ((tok k).take r).count 1 ≤ 1 := by
    calc ((tok k).take r).count 1 ≤ (tok k).count 1 := List.Sublist.count_le _ (List.take_sublist _ _)
      _ ≤ 1 := by simp [tok, List.count_replicate]
  have hz' : (((tok k).take r).count 0 : ℝ) ≤ 5 := by exact_mod_cast hz
  have ho' : (((tok k).take r).count 1 : ℝ) ≤ 1 := by exact_mod_cast ho
  have hz0 : (0 : ℝ) ≤ ((tok k).take r).count 0 := Nat.cast_nonneg _
  have ho0 : (0 : ℝ) ≤ ((tok k).take r).count 1 := Nat.cast_nonneg _
  unfold gL
  rw [abs_le]
  constructor <;> nlinarith

lemma q58 : ∀ S : List ℕ, q5 S → ∀ t ≤ (q3 S).length,
    ∃ i ≤ S.length, |gL ((q3 S).take t) - g (S.take i)| ≤ 5 := by
  intro S
  induction S with
  | nil =>
    intro _ t ht
    simp [q3] at ht
    subst ht
    exact ⟨0, le_rfl, by simp [gL, g]⟩
  | cons k S ih =>
    intro hv t ht
    obtain ⟨hk, hv'⟩ := q13 hv
    rw [q6] at ht ⊢
    rw [List.length_append] at ht
    rcases le_or_gt t (tok k).length with h | h
    · refine ⟨0, by omega, ?_⟩
      rw [List.take_append_of_le_length h]
      simpa [g] using q57 k hk t
    · obtain ⟨i, hi, hi'⟩ := ih hv' (t - (tok k).length) (by omega)
      refine ⟨i + 1, by simp; omega, ?_⟩
      rw [List.take_append, List.take_of_length_le h.le, q55, q56,
        show (k :: S).take (i + 1) = [k] ++ S.take i from rfl, q40]
      have : g [k] + gL ((q3 S).take (t - (tok k).length)) - (g [k] + g (S.take i)) =
          gL ((q3 S).take (t - (tok k).length)) - g (S.take i) := by ring
      rw [this]
      exact hi'

/-- Over the prefixes of Q m, |g| <= 21. -/
lemma q59 (m N : ℕ) (hN : N ≤ (Q m).length) : |gL ((Q m).take N)| ≤ 21 := by
  unfold Q at hN ⊢
  obtain ⟨i, hi, hi'⟩ := q58 _ (q19 _ _ (q14 (by norm_num))) N hN
  have h := q54 (3 * m) 2 (by norm_num) i hi
  have := abs_sub_abs_le_abs_sub (gL ((q3 (tau^[3 * m] [2])).take N))
    (g ((tau^[3 * m] [2]).take i))
  linarith

/-! ### Counting along the limiting word -/

lemma q60 (m : ℕ) : ∀ x ∈ Q m, x ≤ 1 := by
  intro x hx
  simp only [Q, q3, List.mem_flatMap, tok] at hx
  obtain ⟨k, -, hk⟩ := hx
  simp at hk
  omega

lemma q61 (i : ℕ) : W i ≤ 1 := by
  have hi : i < (Q i).length := by have := q33 i; omega
  rw [q36 i i hi, List.getD_eq_getElem _ _ hi]
  exact q60 _ _ (List.getElem_mem hi)

/-- Z(N): the number of letters 0 among the first N letters of W. -/
noncomputable def Z (N : ℕ) : ℕ := Nat.count (fun i => W i = 0) N

/-- O(N): the number of letters 1 among the first N letters of W. -/
noncomputable def O (N : ℕ) : ℕ := Nat.count (fun i => W i = 1) N

lemma q62 (N : ℕ) : Z (N + 1) = Z N + if W N = 0 then 1 else 0 := Nat.count_succ _ _

lemma q63 (N : ℕ) : O (N + 1) = O N + if W N = 1 then 1 else 0 := Nat.count_succ _ _

lemma q64 (m N : ℕ) (hN : N ≤ (Q m).length) :
    Z N = ((Q m).take N).count 0 ∧ O N = ((Q m).take N).count 1 := by
  induction N with
  | zero => simp [Z, O]
  | succ N ih =>
    have hN' : N < (Q m).length := by omega
    have hW : W N = (Q m)[N] := by rw [q36 m N hN', List.getD_eq_getElem _ _ hN']
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [q62, q63, h1, h2, List.take_add_one, List.getElem?_eq_getElem hN',
      List.count_append, List.count_append, hW]
    constructor <;> simp [List.count_singleton]

/-- D(N) = Z(N) - c O(N) is the deviation over the first N letters of W. -/
noncomputable def D (N : ℕ) : ℝ := (Z N : ℝ) - cc * (O N : ℝ)

lemma q65 (N : ℕ) : |D N| ≤ 21 := by
  have hN : N ≤ (Q N).length := by have := q33 N; omega
  obtain ⟨h1, h2⟩ := q64 N N hN
  have e : D N = gL ((Q N).take N) := by simp [D, gL, h1, h2]
  rw [e]
  exact q59 N N hN

lemma q66 (N : ℕ) : O N + Z N = N := by
  induction N with
  | zero => simp [O, Z]
  | succ N ih =>
    rw [q63, q62]
    have := q61 N
    split_ifs <;> omega

/-! ### The positions of 0 -/

/-- The limit, (1 + c)/c = 3 - phi = 1.38196... -/
noncomputable def m0 : ℝ := (1 + cc) / cc

lemma q67 : 1.3819 ≤ m0 ∧ m0 ≤ 1.3821 := by
  obtain ⟨hc1, hc2⟩ := q39
  have hc : 0 < cc := by linarith
  unfold m0
  constructor
  · rw [le_div_iff₀ hc]
    linarith
  · rw [div_le_iff₀ hc]
    linarith

lemma q68 : (setOf (fun i => W i = 0)).Infinite := by
  obtain ⟨hc1, hc2⟩ := q39
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  have hconst : ∀ j, Z (B + 1 + j) = Z (B + 1) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      have hno : ¬ W (B + 1 + j) = 0 := fun h => by
        have := hB h
        omega
      rw [show B + 1 + (j + 1) = B + 1 + j + 1 by ring, q62, if_neg hno, ih, add_zero]
  have h := q65 (B + 1 + (2 * Z (B + 1) + 20))
  have hs := q66 (B + 1 + (2 * Z (B + 1) + 20))
  rw [hconst] at hs
  unfold D at h
  rw [hconst, abs_le] at h
  obtain ⟨h1, -⟩ := h
  have hO : (O (B + 1 + (2 * Z (B + 1) + 20)) : ℝ) =
      ((B + 1 + (2 * Z (B + 1) + 20) : ℕ) : ℝ) - Z (B + 1) := by
    have : (O (B + 1 + (2 * Z (B + 1) + 20)) : ℝ) + Z (B + 1) =
        ((B + 1 + (2 * Z (B + 1) + 20) : ℕ) : ℝ) := by exact_mod_cast hs
    linarith
  rw [hO] at h1
  generalize hz : (Z (B + 1) : ℝ) = z at h1
  have hz0 : 0 ≤ z := by rw [← hz]; exact Nat.cast_nonneg _
  have hz' : ((B + 1 + (2 * Z (B + 1) + 20) : ℕ) : ℝ) = (B : ℝ) + 1 + (2 * z + 20) := by
    rw [← hz]; push_cast; ring
  rw [hz'] at h1
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hR : (2.618 : ℝ) * (B + 21 + z) ≤ cc * (B + 21 + z) :=
    mul_le_mul_of_nonneg_right hc1 (by linarith)
  have e : (B : ℝ) + 1 + (2 * z + 20) - z = B + 21 + z := by ring
  rw [e] at h1
  clear hconst hs hO hz hz' hB
  nlinarith [hR]

lemma q69 (n : ℕ) (hn : 1 ≤ n) : Z (a n) = n ∧ O (a n) = a n - n := by
  have hinf := q68
  have hZp : Z (Nat.nth (fun i => W i = 0) (n - 1)) = n - 1 :=
    Nat.count_nth_of_infinite hinf (n - 1)
  have hWp : W (Nat.nth (fun i => W i = 0) (n - 1)) = 0 := Nat.nth_mem_of_infinite hinf (n - 1)
  have hZ1 : Z (a n) = n := by
    unfold a
    rw [q62, if_pos hWp, hZp]
    omega
  refine ⟨hZ1, ?_⟩
  have := q66 (a n)
  omega

/-- At the n-th 0, m n - a(n) = D/c. -/
lemma q70 (n : ℕ) (hn : 1 ≤ n) : m0 * n - a n = D (a n) / cc := by
  obtain ⟨hc1, -⟩ := q39
  have hc : cc ≠ 0 := by linarith
  obtain ⟨hZ, hO⟩ := q69 n hn
  have hle : n ≤ a n := by have := q66 (a n); omega
  unfold D m0
  rw [hZ, hO]
  push_cast [hle]
  field_simp
  ring

/-- A linear scan of a word, checking 10000 (t + 1) < 23819 Z(t + 1) at each letter 0. -/
def chk : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | x :: l, t, z =>
    if x = 0 then decide (10000 * (t + 1) < 23819 * (z + 1)) && chk l (t + 1) (z + 1)
    else chk l (t + 1) z

lemma q71 : ∀ (L : List ℕ) (t z : ℕ), chk L t z = true →
    ∀ i < L.length, L.getD i 0 = 0 →
      10000 * (t + i + 1) < 23819 * (z + (L.take (i + 1)).count 0) := by
  intro L
  induction L with
  | nil =>
    intro t z _ i hi
    simp at hi
  | cons x l ih =>
    intro t z h i hi hx
    by_cases h0 : x = 0
    · subst h0
      have h' : 10000 * (t + 1) < 23819 * (z + 1) ∧ chk l (t + 1) (z + 1) = true := by
        simpa [chk] using h
      rcases i with _ | i
      · simpa using h'.1
      · have := ih (t + 1) (z + 1) h'.2 i (by simp at hi; omega) (by simpa using hx)
        have e : ((0 :: l).take (i + 1 + 1)).count 0 = (l.take (i + 1)).count 0 + 1 := by
          simp [List.take_succ_cons, List.count_cons]
        rw [e]
        omega
    · have h' : chk l (t + 1) z = true := by simpa [chk, h0] using h
      rcases i with _ | i
      · simp at hx
        exact absurd hx h0
      · have := ih (t + 1) z h' i (by simp at hi; omega) (by simpa using hx)
        have e : ((x :: l).take (i + 1 + 1)).count 0 = (l.take (i + 1)).count 0 := by
          simp [List.take_succ_cons, List.count_cons, h0]
        rw [e]
        omega

lemma q72 : (Q 2).length = 76 := by decide +kernel

lemma q73 : chk (Q 2) 0 0 = true := by decide +kernel

lemma q74 (n : ℕ) (hn : 1 ≤ n) (ha : a n ≤ 76) :
    -1 < m0 - (a n : ℝ) / n ∧ m0 - (a n : ℝ) / n < 1 := by
  obtain ⟨hm1, hm2⟩ := q67
  obtain ⟨hZ, hO⟩ := q69 n hn
  have hinf := q68
  have hWp : W (Nat.nth (fun i => W i = 0) (n - 1)) = 0 := Nat.nth_mem_of_infinite hinf (n - 1)
  have ha' : a n = Nat.nth (fun i => W i = 0) (n - 1) + 1 := rfl
  set t := Nat.nth (fun i => W i = 0) (n - 1) with ht
  have hlen := q72
  have hW : (Q 2).getD t 0 = 0 := by rw [← q36 2 t (by omega)]; exact hWp
  have hc := q71 (Q 2) 0 0 q73 t (by omega) hW
  have hZ' : ((Q 2).take (t + 1)).count 0 = n := by
    rw [← (q64 2 (t + 1) (by omega)).1, ← ha', hZ]
  rw [hZ'] at hc
  simp only [zero_add] at hc
  have hle : n ≤ a n := by have := q66 (a n); omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hc' : (10000 : ℝ) * (a n) < 23819 * n := by
    rw [ha']
    exact_mod_cast hc
  have hle' : (n : ℝ) ≤ a n := by exact_mod_cast hle
  have h1 : (a n : ℝ) / n < 2.3819 := by
    rw [div_lt_iff₀ hnpos]
    linarith
  have h2 : 1 ≤ (a n : ℝ) / n := by
    rw [le_div_iff₀ hnpos]
    linarith
  constructor <;> linarith

lemma q75 (n : ℕ) (hn : 1 ≤ n) (ha : 76 < a n) :
    -1 < m0 - (a n : ℝ) / n ∧ m0 - (a n : ℝ) / n < 1 := by
  obtain ⟨hc1, hc2⟩ := q39
  have hc : 0 < cc := by linarith
  have hD := abs_le.mp (q65 (a n))
  obtain ⟨hZ, hO⟩ := q69 n hn
  have hle : n ≤ a n := by have := q66 (a n); omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have ha' : (76 : ℝ) < a n := by exact_mod_cast ha
  have hle' : (n : ℝ) ≤ a n := by exact_mod_cast hle
  have hDdef : D (a n) = (n : ℝ) - cc * ((a n : ℝ) - n) := by
    unfold D
    rw [hZ, hO]
    push_cast [hle]
    ring
  have hdev := q70 n hn
  have e : m0 - (a n : ℝ) / n = (m0 * n - a n) / n := by field_simp
  rw [e, hdev, hDdef]
  rw [hDdef] at hD
  have hA0 : (0 : ℝ) ≤ a n := Nat.cast_nonneg _
  have hP : 2.618 * (a n : ℝ) ≤ cc * a n := mul_le_mul_of_nonneg_right hc1 hA0
  have hQ1 : 2.618 * (n : ℝ) ≤ cc * n := mul_le_mul_of_nonneg_right hc1 hnpos.le
  have hQ2 : cc * (n : ℝ) ≤ 2.6181 * n := mul_le_mul_of_nonneg_right hc2 hnpos.le
  have hE : cc * ((a n : ℝ) - n) = cc * a n - cc * n := by ring
  rw [hE] at hD ⊢
  obtain ⟨hD1, hD2⟩ := hD
  constructor
  · rw [lt_div_iff₀ hnpos, lt_div_iff₀ hc]
    linarith
  · rw [div_lt_iff₀ hnpos, div_lt_iff₀ hc]
    linarith

/-- Kimberling's conjecture: a(n)/n tends to a number m = 1.38..., and -1 < m - a(n)/n < 1
for n >= 1. -/
theorem conjecture : ∃ m : ℝ, (1.38 ≤ m ∧ m < 1.39) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 m) ∧
    ∀ n : ℕ, 1 ≤ n → -1 < m - (a n : ℝ) / n ∧ m - (a n : ℝ) / n < 1 := by
  obtain ⟨hm1, hm2⟩ := q67
  obtain ⟨hc1, hc2⟩ := q39
  have hc : 0 < cc := by linarith
  refine ⟨m0, ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun n : ℕ => 21 / cc / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (21 / cc)
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hdev := q70 n hn
    have hD := q65 (a n)
    have e : (a n : ℝ) / n - m0 = -(D (a n) / cc) / n := by
      rw [← hdev]
      field_simp
      ring
    rw [Real.norm_eq_abs, e, abs_div, abs_neg, abs_div, abs_of_pos hc, abs_of_pos hnpos]
    gcongr
  · intro n hn
    rcases le_or_gt (a n) 76 with h | h
    · exact q74 n hn h
    · exact q75 n hn h

end OMA.S_oeis_a288217

theorem OMA.solution : type_of% @OMA.S_oeis_a288217.main :=
  OMA.S_oeis_a288217.conjecture

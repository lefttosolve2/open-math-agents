import OMAStatements.S_mo_506738

/-!
The Cantor-square argument is due to Kan Jiang, Nero Ziyu Li, and Lifeng Xi.
In a suitable pair of cylinders, every square whose corner values bracket the
circle level contains a point of the intersection. An isolated point would
have an eventually periodic paired ternary expansion of period dividing four.
-/

open Set Filter
open scoped Topology

namespace OMA.CantorCircle

private noncomputable def digitA (i : Fin 4) : ℝ := if i.val < 2 then 0 else 2
private noncomputable def digitB (i : Fin 4) : ℝ := if i.val % 2 = 0 then 0 else 2

private lemma digit_bounds (i : Fin 4) :
    (0 ≤ digitA i ∧ digitA i ≤ 2) ∧ (0 ≤ digitB i ∧ digitB i ≤ 2) := by
  fin_cases i <;> norm_num [digitA, digitB]

private lemma digitA_cases (i : Fin 4) : digitA i = 0 ∨ digitA i = 2 := by
  fin_cases i <;> norm_num [digitA]

private lemma digitB_cases (i : Fin 4) : digitB i = 0 ∨ digitB i = 2 := by
  fin_cases i <;> norm_num [digitB]

private lemma pre_insert {n : ℕ} {d x : ℝ} (hd : d = 0 ∨ d = 2)
    (hx : x ∈ preCantorSet n) : (d + x) / 3 ∈ preCantorSet (n + 1) := by
  rw [preCantorSet_succ]
  rcases hd with rfl | rfl
  · exact Or.inl ⟨x, hx, by simp⟩
  · exact Or.inr ⟨x, hx, rfl⟩

private lemma cantor_left {x : ℝ} (hx : x ∈ cantorSet) : x / 3 ∈ cantorSet := by
  rw [cantorSet_eq_union_halves]
  exact Or.inl ⟨x, hx, rfl⟩

private lemma cantor_right {x : ℝ} (hx : x ∈ cantorSet) : (2 + x) / 3 ∈ cantorSet := by
  rw [cantorSet_eq_union_halves]
  exact Or.inr ⟨x, hx, rfl⟩

private lemma cantor_prefix_x {b : ℝ} (hb : b ∈ cantorSet) :
    (566 + b) / 3 ^ 7 ∈ cantorSet := by
  have h := cantor_left (cantor_right (cantor_left
    (cantor_right (cantor_right (cantor_right (cantor_right hb))))))
  convert h using 1; ring

private lemma cantor_prefix_y {a : ℝ} (ha : a ∈ cantorSet) :
    (6336 + a) / 3 ^ 8 ∈ cantorSet := by
  have h := cantor_right (cantor_right (cantor_right (cantor_left
    (cantor_left (cantor_right (cantor_left (cantor_left ha)))))))
  convert h using 1; ring

private noncomputable def level (a b : ℝ) : ℝ := (6336 + a) ^ 2 + 9 * (566 + b) ^ 2
private noncomputable def target : ℝ := 3 ^ 16

private lemma circle_eq {a b : ℝ} (h : level a b = target) :
    ((566 + b) / 3 ^ 7) ^ 2 + ((6336 + a) / 3 ^ 8) ^ 2 = (1 : ℝ) := by
  norm_num [level, target] at h ⊢
  linear_combination h / 43046721

private structure Square where
  a : ℝ
  b : ℝ
  w : ℝ
  w_pos : 0 < w
  a_nonneg : 0 ≤ a
  b_nonneg : 0 ≤ b
  a_top : a + w ≤ 1
  b_top : b + w ≤ 1

private noncomputable def Square.child (q : Square) (i : Fin 4) : Square where
  a := q.a + q.w / 3 * digitA i
  b := q.b + q.w / 3 * digitB i
  w := q.w / 3
  w_pos := by linarith [q.w_pos]
  a_nonneg := add_nonneg q.a_nonneg (mul_nonneg (by linarith [q.w_pos]) (digit_bounds i).1.1)
  b_nonneg := add_nonneg q.b_nonneg (mul_nonneg (by linarith [q.w_pos]) (digit_bounds i).2.1)
  a_top := by
    have h := mul_le_mul_of_nonneg_left (digit_bounds i).1.2 (show 0 ≤ q.w / 3 by linarith [q.w_pos])
    linarith [q.a_top]
  b_top := by
    have h := mul_le_mul_of_nonneg_left (digit_bounds i).2.2 (show 0 ≤ q.w / 3 by linarith [q.w_pos])
    linarith [q.b_top]

private noncomputable def Square.x (q : Square) (s : ℝ) : ℝ := q.a + q.w * s
private noncomputable def Square.y (q : Square) (t : ℝ) : ℝ := q.b + q.w * t

private def Square.brackets (q : Square) : Prop :=
  level q.a q.b ≤ target ∧ target ≤ level (q.a + q.w) (q.b + q.w)

private lemma Square.child_brackets (q : Square) (hq : q.brackets) :
    ∃ i : Fin 4, (q.child i).brackets := by
  let a := q.a
  let b := q.b
  let h := q.w / 3
  have hh : 0 < h := by dsimp [h]; linarith [q.w_pos]
  have ha : 0 ≤ a := q.a_nonneg
  have hb : 0 ≤ b := q.b_nonneg
  have ha' : a + 3 * h ≤ 1 := by dsimp [a, h]; linarith [q.a_top]
  have hb' : b + 3 * h ≤ 1 := by dsimp [b, h]; linarith [q.b_top]
  have h01 : level a (b + h * 2) ≤ level (a + h) (b + h) := by
    have he : level (a + h) (b + h) - level a (b + h * 2) =
        h * (12672 + 2 * a + h - 9 * (1132 + 2 * b + 3 * h)) := by unfold level; ring
    linarith only [he, mul_nonneg hh.le (show
        0 ≤ 12672 + 2 * a + h - 9 * (1132 + 2 * b + 3 * h) by linarith)]
  have h12 : level (a + h * 2) b ≤ level (a + h) (b + h * 2 + h) := by
    have he : level (a + h) (b + h * 2 + h) - level (a + h * 2) b =
        h * (27 * (1132 + 2 * b + 3 * h) - (12672 + 2 * a + 3 * h)) := by unfold level; ring
    linarith only [he, mul_nonneg hh.le (show
      0 ≤ 27 * (1132 + 2 * b + 3 * h) - (12672 + 2 * a + 3 * h) by linarith)]
  have h23 : level (a + h * 2) (b + h * 2) ≤ level (a + h * 2 + h) (b + h) := by
    have he : level (a + h * 2 + h) (b + h) - level (a + h * 2) (b + h * 2) =
        h * (12672 + 2 * a + 5 * h - 9 * (1132 + 2 * b + 3 * h)) := by unfold level; ring
    linarith only [he, mul_nonneg hh.le (show
      0 ≤ 12672 + 2 * a + 5 * h - 9 * (1132 + 2 * b + 3 * h) by linarith)]
  change level a b ≤ target ∧ target ≤ level (a + q.w) (b + q.w) at hq
  by_cases h0 : target ≤ level (a + h) (b + h)
  · exact ⟨0, by simpa [Square.brackets, Square.child, digitA, digitB, a, b, h]
                        using And.intro hq.1 h0⟩
  by_cases h1 : target ≤ level (a + h) (b + h * 2 + h)
  · exact ⟨1, by simpa [Square.brackets, Square.child, digitA, digitB, a, b, h]
                        using And.intro (h01.trans (le_of_not_ge h0)) h1⟩
  by_cases h2 : target ≤ level (a + h * 2 + h) (b + h)
  · exact ⟨2, by simpa [Square.brackets, Square.child, digitA, digitB, a, b, h]
                        using And.intro (h12.trans (le_of_not_ge h1)) h2⟩
  refine ⟨3, ?_⟩
  have he : h * 2 + h = q.w := by dsimp [h]; ring
  have h3 : target ≤ level (a + h * 2 + h) (b + h * 2 + h) := by
    convert hq.2 using 2 <;> ring
  simpa [Square.brackets, Square.child, digitA, digitB, a, b, h] using
    And.intro (h23.trans (le_of_not_ge h2)) h3

private lemma Square.crossing (q : Square) (hq : q.brackets) :
    ∃ s ∈ cantorSet, ∃ t ∈ cantorSet, level (q.x s) (q.y t) = target := by
  let K (n : ℕ) : Set (ℝ × ℝ) :=
    (preCantorSet n ×ˢ preCantorSet n) ∩ {p | level (q.x p.1) (q.y p.2) = target}
  have hclosed : ∀ n, IsClosed (K n) := by
    intro n
    apply ((isClosed_preCantorSet n).prod (isClosed_preCantorSet n)).inter
    apply isClosed_eq _ continuous_const
    unfold Square.x Square.y level
    fun_prop
  have hfin (n : ℕ) (Q : Square) (hQ : Q.brackets) :
      ∃ s ∈ preCantorSet n, ∃ t ∈ preCantorSet n, level (Q.x s) (Q.y t) = target := by
    induction n generalizing Q with
    | zero =>
      let f (z : ℝ) := level (Q.x z) (Q.y z)
      have hcont : Continuous f := by
        unfold f Square.x Square.y level
        fun_prop
      have ht : target ∈ Icc (f 0) (f 1) := by
        simpa [f, Square.x, Square.y, Square.brackets] using hQ
      obtain ⟨z, hz, hval⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
        hcont.continuousOn ht
      exact ⟨z, hz, z, hz, hval⟩
    | succ n ih =>
      obtain ⟨i, hi⟩ := Q.child_brackets hQ
      obtain ⟨s, hs, t, ht, hst⟩ := ih (Q.child i) hi
      refine ⟨(digitA i + s) / 3, ?_, (digitB i + t) / 3, ?_, ?_⟩
      · exact pre_insert (digitA_cases i) hs
      · exact pre_insert (digitB_cases i) ht
      · convert hst using 2 <;> simp only [Square.x, Square.y, Square.child] <;> ring
  have hnest (n : ℕ) : K (n + 1) ⊆ K n := by
    intro p hp
    have hsub := preCantorSet_antitone (Nat.le_succ n)
    exact ⟨⟨hsub hp.1.1, hsub hp.1.2⟩, hp.2⟩
  have hnonempty (n : ℕ) : (K n).Nonempty := by
    obtain ⟨s, hs, t, ht, he⟩ := hfin n q hq
    exact ⟨(s, t), ⟨hs, ht⟩, he⟩
  have hcompact : IsCompact (K 0) :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (hclosed 0) inter_subset_left
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K hnest hnonempty hcompact hclosed
  have hp' := Set.mem_iInter.mp hp
  exact ⟨p.1, Set.mem_iInter.mpr (fun n => (hp' n).1.1),
    p.2, Set.mem_iInter.mpr (fun n => (hp' n).1.2), (hp' 0).2⟩

private def localIntersection : Set (ℝ × ℝ) :=
  (cantorSet ×ˢ cantorSet) ∩ {p | level p.1 p.2 = target}

private lemma local_closed : IsClosed localIntersection := by
  apply (isClosed_cantorSet.prod isClosed_cantorSet).inter
  apply isClosed_eq _ continuous_const
  unfold level
  fun_prop

private lemma local_nonempty : localIntersection.Nonempty := by
  let q : Square := ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hq : q.brackets := by norm_num [q, Square.brackets, level, target]
  obtain ⟨a, ha, b, hb, h⟩ := q.crossing hq
  exact ⟨(a, b), ⟨ha, hb⟩, by simpa [Square.x, Square.y, q] using h⟩

private noncomputable def linear (r a b : ℝ) : ℝ := (r * a + b) / 2
private noncomputable def weight (r : ℝ) (i : Fin 4) : ℝ := linear r (digitA i) (digitB i)

private noncomputable def tol : ℝ := 1 / 1000000

private noncomputable def lower (r : ℝ) (i : Fin 4) : ℝ :=
  if i.val = 0 then 0 else if i.val = 1 then (r + 1) / 6
  else if i.val = 2 then (r + 3) / 6 else (3 * r + 1) / 6

private noncomputable def upper (r : ℝ) (i : Fin 4) : ℝ :=
  if i.val = 0 then 1 / 3 else if i.val = 1 then r / 3
  else if i.val = 2 then (r + 1) / 3 else (r + 1) / 2

private lemma four_values (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> decide

private lemma exclusive_bounds {r t : ℝ} (hr : 31 / 25 ≤ r) (i : Fin 4)
    (hcur : weight r i / 3 ≤ t ∧ t ≤ weight r i / 3 + (r + 1) / 6)
    (hno : ∀ j : Fin 4, j ≠ i →
      ¬ (weight r j / 3 + tol < t ∧ t < weight r j / 3 + (r + 1) / 6 - tol)) :
    lower r i - tol ≤ t ∧ t ≤ upper r i + tol := by
  fin_cases i <;> norm_num [lower, upper, tol, weight, linear, digitA, digitB] at hcur ⊢
  · refine ⟨by linarith only [hcur.1], ?_⟩
    by_contra! h
    apply hno 1 (by decide)
    norm_num [tol, weight, linear, digitA, digitB]
    constructor <;> linarith only [h, hcur.2]
  · constructor
    · by_contra! h
      apply hno 0 (by decide)
      norm_num [tol, weight, linear, digitA, digitB]
      constructor <;> linarith only [h, hcur.1]
    · by_contra! h
      apply hno 2 (by decide)
      norm_num [tol, weight, linear, digitA, digitB]
      constructor <;> linarith only [h, hcur.2, hr]
  · constructor
    · by_contra! h
      apply hno 1 (by decide)
      norm_num [tol, weight, linear, digitA, digitB]
      constructor <;> linarith only [h, hcur.1, hr]
    · by_contra! h
      apply hno 3 (by decide)
      norm_num [tol, weight, linear, digitA, digitB]
      constructor <;> linarith only [h, hcur.2]
  · refine ⟨?_, by linarith only [hcur.2]⟩
    by_contra! h
    apply hno 2 (by decide)
    norm_num [tol, weight, linear, digitA, digitB]
    constructor <;> linarith only [h, hcur.1]

/-- A binary sequence that forbids both words of the form `abb`, with distinct
    symbols `a` and `b`, is eventually constant or alternating. -/
private lemma binary_eventually_two {α : Type*} {s : ℕ → α} {a b : α}
    (hs : ∀ n, s n = a ∨ s n = b)
    (ha : ∀ n, s n = a → s (n + 1) = b → s (n + 2) ≠ b)
    (hb : ∀ n, s n = b → s (n + 1) = a → s (n + 2) ≠ a) :
    ∃ m, ∀ n ≥ m, s (n + 2) = s n := by
  have change_step (n : ℕ) (h : s n ≠ s (n + 1)) : s (n + 2) = s n := by
    rcases hs n with h0 | h0
    · have h1 := (hs (n + 1)).resolve_left (fun h1 => h (h0.trans h1.symm))
      exact ((hs (n + 2)).resolve_right (ha n h0 h1)).trans h0.symm
    · have h1 := (hs (n + 1)).resolve_right (fun h1 => h (h0.trans h1.symm))
      exact ((hs (n + 2)).resolve_left (hb n h0 h1)).trans h0.symm
  by_cases h : ∃ m, s m ≠ s (m + 1)
  · obtain ⟨m, hm⟩ := h
    have hchange : ∀ n ≥ m, s n ≠ s (n + 1) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact hm
      | succ n hn ih =>
        rw [show n.succ + 1 = n + 2 by omega, change_step n ih]
        exact Ne.symm ih
    exact ⟨m, fun n hn => change_step n (hchange n hn)⟩
  · push Not at h
    exact ⟨0, fun n _ => ((h n).trans (h (n + 1))).symm⟩

/-- If every sufficiently deep square has only one child crossing the level,
    the four paired ternary digits eventually repeat with period dividing four. -/
private lemma digits_eventually_four {r : ℝ} (hrl : 31 / 25 ≤ r) (hru : r ≤ 249 / 200)
    (d : ℕ → Fin 4) (T : ℕ → ℝ)
    (hT : ∀ n, T (n + 1) = 3 * T n - weight r (d n))
    (hunit : ∀ n, 0 ≤ T n ∧ T n ≤ (r + 1) / 2)
    (hI : ∀ n, lower r (d n) - tol ≤ T n ∧ T n ≤ upper r (d n) + tol) :
    ∃ m, ∀ n ≥ m, d (n + 4) = d n := by
  have step1 (n) (h : d n = 1) : d (n + 1) = 0 := by
    have u := (hI n).2
    have l := (hI (n + 1)).1
    have e := hT n
    rw [h] at u e
    rcases four_values (d (n + 1)) with hd | hd | hd | hd
    · exact hd
    all_goals
      exfalso
      rw [hd] at l
      norm_num [lower, upper, tol, weight, linear, digitA, digitB] at u l e
      linarith only [hrl, hru, u, l, e]
  have step2 (n) (h : d n = 2) : d (n + 1) = 3 := by
    have l := (hI n).1
    have u := (hI (n + 1)).2
    have e := hT n
    rw [h] at l e
    rcases four_values (d (n + 1)) with hd | hd | hd | hd
    case inr.inr.inr => exact hd
    all_goals
      exfalso
      rw [hd] at u
      norm_num [lower, upper, tol, weight, linear, digitA, digitB] at u l e
      linarith only [hrl, hru, u, l, e]
  have step10 (n) (h : d n = 1) (h' : d (n + 1) = 0) :
      d (n + 2) = 1 ∨ d (n + 2) = 2 := by
    have I0 := hI n
    have I2 := hI (n + 2)
    have e0 := hT n
    have e1 := hT (n + 1)
    rw [h] at I0 e0
    rw [h'] at e1
    rcases four_values (d (n + 2)) with hd | hd | hd | hd
    case inr.inl => exact Or.inl hd
    case inr.inr.inl => exact Or.inr hd
    all_goals
      exfalso
      rw [hd] at I2
      norm_num [lower, upper, tol, weight, linear, digitA, digitB] at I0 I2 e0 e1
      linarith only [hrl, hru, I0.1, I0.2, I2.1, I2.2, e0, e1]
  have step23 (n) (h : d n = 2) (h' : d (n + 1) = 3) :
      d (n + 2) = 1 ∨ d (n + 2) = 2 := by
    have I0 := hI n
    have I2 := hI (n + 2)
    have e0 := hT n
    have e1 := hT (n + 1)
    rw [h] at I0 e0
    rw [h'] at e1
    rcases four_values (d (n + 2)) with hd | hd | hd | hd
    case inr.inl => exact Or.inl hd
    case inr.inr.inl => exact Or.inr hd
    all_goals
      exfalso
      rw [hd] at I2
      norm_num [lower, upper, tol, weight, linear, digitA, digitB] at I0 I2 e0 e1
      linarith only [hrl, hru, I0.1, I0.2, I2.1, I2.2, e0, e1]
  by_cases hm : ∃ m, d m = 1 ∨ d m = 2
  · obtain ⟨m, hm⟩ := hm
    let s (k : ℕ) := d (m + 2 * k)
    have hs (k) : s k = 1 ∨ s k = 2 := by
      induction k with
      | zero => simpa [s] using hm
      | succ k ih =>
        change d (m + 2 * (k + 1)) = 1 ∨ d (m + 2 * (k + 1)) = 2
        rw [show m + 2 * (k + 1) = (m + 2 * k) + 2 by omega]
        rcases ih with h | h
        · exact step10 _ h (step1 _ h)
        · exact step23 _ h (step2 _ h)
    have block122 (n) (h0 : d n = 1) (h2 : d (n + 2) = 2) (h4 : d (n + 4) = 2) :
        False := by
      have e0 := hT n
      have e1 := hT (n + 1)
      have e2 := hT (n + 2)
      have e3 := hT (n + 3)
      have e4 := hT (n + 4)
      have e5 := hT (n + 5)
      have u := (hI n).2
      rw [h0] at u e0
      rw [step1 n h0] at e1
      rw [h2] at e2
      rw [step2 (n + 2) h2] at e3
      rw [h4] at e4
      rw [step2 (n + 4) h4] at e5
      norm_num [upper, tol, weight, linear, digitA, digitB] at u e0 e1 e2 e3 e4 e5
      linarith only [hru, u, e0, e1, e2, e3, e4, e5, (hunit (n + 6)).1]
    have block211 (n) (h0 : d n = 2) (h2 : d (n + 2) = 1) (h4 : d (n + 4) = 1) :
        False := by
      have e0 := hT n
      have e1 := hT (n + 1)
      have e2 := hT (n + 2)
      have e3 := hT (n + 3)
      have e4 := hT (n + 4)
      have e5 := hT (n + 5)
      have l := (hI n).1
      rw [h0] at l e0
      rw [step2 n h0] at e1
      rw [h2] at e2
      rw [step1 (n + 2) h2] at e3
      rw [h4] at e4
      rw [step1 (n + 4) h4] at e5
      norm_num [lower, tol, weight, linear, digitA, digitB] at l e0 e1 e2 e3 e4 e5
      linarith only [hru, l, e0, e1, e2, e3, e4, e5, (hunit (n + 6)).2]
    obtain ⟨k, hk⟩ := binary_eventually_two hs
      (by
        intro j h0 h1 h2
        apply block122 (m + 2 * j) h0
        · simpa only [s, show m + 2 * (j + 1) = (m + 2 * j) + 2 by omega] using h1
        · simpa only [s, show m + 2 * (j + 2) = (m + 2 * j) + 4 by omega] using h2)
      (by
        intro j h0 h1 h2
        apply block211 (m + 2 * j) h0
        · simpa only [s, show m + 2 * (j + 1) = (m + 2 * j) + 2 by omega] using h1
        · simpa only [s, show m + 2 * (j + 2) = (m + 2 * j) + 4 by omega] using h2)
    refine ⟨m + 2 * k, fun n hn => ?_⟩
    let j := (n - m) / 2
    have hj : k ≤ j := by dsimp [j]; omega
    have he : d (m + 2 * j + 4) = d (m + 2 * j) := by
      simpa only [s, show m + 2 * (j + 2) = (m + 2 * j) + 4 by omega] using hk j hj
    have hsplit : n = m + 2 * j ∨ n = m + 2 * j + 1 := by dsimp [j]; omega
    rcases hsplit with h | h
    · rw [h]
      exact he
    · rw [h]
      have ht := hs j
      change d (m + 2 * j) = 1 ∨ d (m + 2 * j) = 2 at ht
      rw [show m + 2 * j + 1 + 4 = m + 2 * j + 4 + 1 by omega]
      rcases ht with h | h
      · rw [step1 _ (he.trans h), step1 _ h]
      · rw [step2 _ (he.trans h), step2 _ h]
  · push Not at hm
    have hs (n) : d n = 0 ∨ d n = 3 := by
      rcases four_values (d n) with h | h | h | h
      · exact Or.inl h
      · exact False.elim ((hm n).1 h)
      · exact False.elim ((hm n).2 h)
      · exact Or.inr h
    have word033 (n) (h0 : d n = 0) (h1 : d (n + 1) = 3) (h2 : d (n + 2) = 3) :
        False := by
      have u := (hI n).2
      have l := (hI (n + 2)).1
      have e0 := hT n
      have e1 := hT (n + 1)
      rw [h0] at u e0
      rw [h1] at e1
      rw [h2] at l
      norm_num [lower, upper, tol, weight, linear, digitA, digitB] at u l e0 e1
      linarith only [hrl, u, l, e0, e1]
    have word300 (n) (h0 : d n = 3) (h1 : d (n + 1) = 0) (h2 : d (n + 2) = 0) :
        False := by
      have l := (hI n).1
      have u := (hI (n + 2)).2
      have e0 := hT n
      have e1 := hT (n + 1)
      rw [h0] at l e0
      rw [h1] at e1
      rw [h2] at u
      norm_num [lower, upper, tol, weight, linear, digitA, digitB] at u l e0 e1
      linarith only [hrl, u, l, e0, e1]
    obtain ⟨m, hm⟩ := binary_eventually_two hs word033 word300
    exact ⟨m, fun n hn => (hm (n + 2) (by omega)).trans (hm n hn)⟩

private lemma integer_of_digit {x : ℝ} (hx : x = 0 ∨ x = 2) :
    ∃ z : ℤ, (z : ℝ) = x := by
  rcases hx with rfl | rfl
  · exact ⟨0, by norm_num⟩
  · exact ⟨2, by norm_num⟩

private lemma prefix_integer (A D : ℕ → ℝ)
    (hD : ∀ n, ∃ z : ℤ, (z : ℝ) = D n)
    (hA : ∀ n, A (n + 1) = 3 * A n - D n) (m k : ℕ) :
    ∃ z : ℤ, (z : ℝ) = (3 : ℝ) ^ k * A m - A (m + k) := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨v, hv⟩ := hD (m + k)
    refine ⟨3 * z + v, ?_⟩
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, pow_succ]
    linear_combination 3 * hz + hv + hA (m + k)

private lemma periodic_tail (A D : ℕ → ℝ) (m : ℕ)
    (hunit : ∀ n, A n ∈ Icc (0 : ℝ) 1)
    (hA : ∀ n, A (n + 1) = 3 * A n - D n)
    (hD : ∀ n ≥ m, D (n + 4) = D n) :
    A (m + 4) = A m := by
  have hdiff (k : ℕ) : A (m + k + 4) - A (m + k) =
      (3 : ℝ) ^ k * (A (m + 4) - A m) := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        _ = 3 * (A (m + k + 4) - A (m + k)) := by
          rw [show m + (k + 1) + 4 = (m + k + 4) + 1 by omega,
            show m + (k + 1) = (m + k) + 1 by omega,
            hA (m + k + 4), hA (m + k), hD (m + k) (by omega)]
          ring
        _ = _ := by rw [ih, pow_succ]; ring
  by_contra hne
  have hpos : 0 < |A (m + 4) - A m| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / |A (m + 4) - A m|)
    (by norm_num : (1 : ℝ) < 3)
  have hb : |A (m + k + 4) - A (m + k)| ≤ 1 := by
    apply abs_le.mpr
    constructor <;>
      linarith only [(hunit (m + k)).1, (hunit (m + k)).2,
        (hunit (m + k + 4)).1, (hunit (m + k + 4)).2]
  rw [hdiff k, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (3 : ℝ) ^ k)] at hb
  exact (not_lt_of_ge hb) ((div_lt_iff₀ hpos).mp hk)

private lemma periodic_integer (A D : ℕ → ℝ) (m : ℕ)
    (hunit : ∀ n, A n ∈ Icc (0 : ℝ) 1)
    (hA : ∀ n, A (n + 1) = 3 * A n - D n)
    (hD : ∀ n ≥ m, D (n + 4) = D n)
    (hDi : ∀ n, ∃ z : ℤ, (z : ℝ) = D n) :
    ∃ z : ℤ, (z : ℝ) = 80 * (3 : ℝ) ^ m * A 0 := by
  obtain ⟨u, hu⟩ := prefix_integer A D hDi hA 0 m
  obtain ⟨v, hv⟩ := prefix_integer A D hDi hA m 4
  rw [periodic_tail A D m hunit hA hD] at hv
  refine ⟨80 * u + v, ?_⟩
  norm_num at hu hv ⊢
  linear_combination 80 * hu + hv

private lemma squares_mod_three {p q k : ℤ} (h : p ^ 2 + q ^ 2 = (3 * k) ^ 2) :
    (3 : ℤ) ∣ p ∧ (3 : ℤ) ∣ q := by
  have hzero : ∀ a b : ZMod 3, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by decide
  have hmod := congrArg (Int.castRingHom (ZMod 3)) h
  simp only [map_add, map_pow, map_mul, map_ofNat, show (3 : ZMod 3) = 0 by decide,
    zero_mul, zero_pow (by decide : 2 ≠ 0)] at hmod
  obtain ⟨hp, hq⟩ := hzero _ _ hmod
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd p 3).mp hp,
    (ZMod.intCast_zmod_eq_zero_iff_dvd q 3).mp hq⟩

private lemma cancel_three {x y : ℝ} (hxy : x ^ 2 + y ^ 2 = 1) (n : ℕ)
    (hx : ∃ p : ℤ, (p : ℝ) = 80 * (3 : ℝ) ^ n * x)
    (hy : ∃ q : ℤ, (q : ℝ) = 80 * (3 : ℝ) ^ n * y) :
    (∃ p : ℤ, (p : ℝ) = 80 * x) ∧ (∃ q : ℤ, (q : ℝ) = 80 * y) := by
  induction n with
  | zero => simpa using And.intro hx hy
  | succ n ih =>
    let D : ℤ := 80 * 3 ^ n
    have hD : (D : ℝ) = 80 * (3 : ℝ) ^ n := by simp [D]
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    have hpx : (p : ℝ) = 3 * (D : ℝ) * x := by rw [hp, hD, pow_succ]; ring
    have hqy : (q : ℝ) = 3 * (D : ℝ) * y := by rw [hq, hD, pow_succ]; ring
    have he : (p : ℝ) ^ 2 + (q : ℝ) ^ 2 = (3 * (D : ℝ)) ^ 2 := by
      rw [hpx, hqy]
      linear_combination (3 * (D : ℝ)) ^ 2 * hxy
    have he' : p ^ 2 + q ^ 2 = (3 * D) ^ 2 := by exact_mod_cast he
    obtain ⟨⟨p', ep⟩, ⟨q', eq⟩⟩ := squares_mod_three he'
    apply ih
    · refine ⟨p', ?_⟩
      have ep' : (p : ℝ) = 3 * (p' : ℝ) := by exact_mod_cast ep
      rw [hD] at hpx
      linarith only [hpx, ep']
    · refine ⟨q', ?_⟩
      have eq' : (q : ℝ) = 3 * (q' : ℝ) := by exact_mod_cast eq
      rw [hD] at hqy
      linarith only [hqy, eq']

/-- In the selected cylinder a denominator of the form `80 * 3^n` is impossible. -/
private lemma exclude_periodic {a b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1)
    (h : level a b = target) {m : ℕ}
    (haInt : ∃ u : ℤ, (u : ℝ) = 80 * (3 : ℝ) ^ m * a)
    (hbInt : ∃ v : ℤ, (v : ℝ) = 80 * (3 : ℝ) ^ m * b) :
    False := by
  let x : ℝ := (566 + b) / 3 ^ 7
  let y : ℝ := (6336 + a) / 3 ^ 8
  obtain ⟨u, hu⟩ := haInt
  obtain ⟨v, hv⟩ := hbInt
  have hx : ∃ z : ℤ, (z : ℝ) = 80 * (3 : ℝ) ^ (m + 8) * x := by
    refine ⟨3 * (80 * 3 ^ m * 566 + v), ?_⟩
    push_cast
    dsimp [x]
    rw [pow_add]
    norm_num
    linear_combination 3 * hv
  have hy : ∃ z : ℤ, (z : ℝ) = 80 * (3 : ℝ) ^ (m + 8) * y := by
    refine ⟨80 * 3 ^ m * 6336 + u, ?_⟩
    push_cast
    dsimp [y]
    rw [pow_add]
    norm_num
    linear_combination hu
  obtain ⟨⟨p, hp⟩, _⟩ := cancel_three (circle_eq h) (m + 8) hx hy
  have h1 : (20 : ℝ) < (p : ℝ) := by rw [hp]; norm_num; linarith only [hb.1]
  have h2 : (p : ℝ) < (21 : ℝ) := by rw [hp]; norm_num; linarith only [hb.2]
  have h1' : (20 : ℤ) < p := by exact_mod_cast h1
  have h2' : p < (21 : ℤ) := by exact_mod_cast h2
  omega

private lemma cantor_insert {d x : ℝ} (hd : d = 0 ∨ d = 2) (hx : x ∈ cantorSet) :
    (d + x) / 3 ∈ cantorSet := by
  rcases hd with rfl | rfl
  · simpa only [zero_add] using cantor_left hx
  · exact cantor_right hx

private lemma unit_insert {d x : ℝ} (hd : 0 ≤ d ∧ d ≤ 2) (hx : x ∈ Icc (0 : ℝ) 1) :
    (d + x) / 3 ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith only [hd.1, hx.1], by linarith only [hd.2, hx.2]⟩

private lemma step_as_digit {x : ℝ} (hx : x ∈ cantorSet) :
    cantorStep x = 3 * x - (if x ≤ 1 / 3 then 0 else 2) := by
  have hx0 := (cantorSet_subset_unitInterval hx).1
  simp [cantorStep, Set.mem_Icc, hx0]
  split_ifs <;> simp

private noncomputable def pairDigit (a b : ℝ) : Fin 4 :=
  if a ≤ 1 / 3 then
    if b ≤ 1 / 3 then 0 else 1
  else
    if b ≤ 1 / 3 then 2 else 3

private lemma pair_step {a b : ℝ} (ha : a ∈ cantorSet) (hb : b ∈ cantorSet) :
    cantorStep a = 3 * a - digitA (pairDigit a b) ∧
      cantorStep b = 3 * b - digitB (pairDigit a b) := by
  rw [step_as_digit ha, step_as_digit hb]
  by_cases h₁ : a ≤ 1 / 3 <;> by_cases h₂ : b ≤ 1 / 3 <;>
    norm_num [pairDigit, digitA, digitB, h₁, h₂]

private lemma Square.child_x (q : Square) (i : Fin 4) (s : ℝ) :
    (q.child i).x s = q.x ((digitA i + s) / 3) := by
  simp only [Square.x, Square.child]
  ring

private lemma Square.child_y (q : Square) (i : Fin 4) (t : ℝ) :
    (q.child i).y t = q.y ((digitB i + t) / 3) := by
  simp only [Square.y, Square.child]
  ring

private noncomputable def descend (d : ℕ → Fin 4) : ℕ → Square
  | 0 => ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  | n + 1 => (descend d n).child (d n)

private lemma descend_mem (d : ℕ → Fin 4) (n : ℕ) {s t : ℝ}
    (hs : s ∈ cantorSet) (ht : t ∈ cantorSet) :
    (descend d n).x s ∈ cantorSet ∧ (descend d n).y t ∈ cantorSet := by
  induction n generalizing s t with
  | zero => simpa [descend, Square.x, Square.y] using And.intro hs ht
  | succ n ih =>
    rw [descend, Square.child_x, Square.child_y]
    exact ih (cantor_insert (digitA_cases _) hs) (cantor_insert (digitB_cases _) ht)

private lemma descend_width (d : ℕ → Fin 4) (n : ℕ) :
    (descend d n).w = (1 / 3 : ℝ) ^ n := by
  induction n with
  | zero => simp [descend]
  | succ n ih =>
    change (descend d n).w / 3 = (1 / 3 : ℝ) ^ (n + 1)
    rw [ih, pow_succ]
    ring

private lemma separate_children {i j : Fin 4} {s t u v : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (ha : digitA i + s = digitA j + u) (hb : digitB i + t = digitB j + v) :
    i = j := by
  fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | exfalso
      norm_num [digitA, digitB] at ha hb
      linarith only [hs.1, hs.2, ht.1, ht.2, hu.1, hu.2, hv.1, hv.2, ha, hb]

private lemma Square.dist_le (q : Square) {s t u v : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    dist (q.x s, q.y t) (q.x u, q.y v) ≤ q.w := by
  have hcoord (a c d : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1) :
      dist (a + q.w * c) (a + q.w * d) ≤ q.w := by
    rw [Real.dist_eq, show a + q.w * c - (a + q.w * d) = q.w * (c - d) by ring,
      abs_mul, abs_of_pos q.w_pos]
    apply mul_le_of_le_one_right q.w_pos.le
    exact abs_le.mpr ⟨by linarith only [hc.1, hd.2], by linarith only [hc.2, hd.1]⟩
  exact max_le (hcoord q.a s u hs hu) (hcoord q.b t v ht hv)

private lemma linear_unit {r s t : ℝ} (hr : 0 ≤ r)
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ linear r s t ∧ linear r s t ≤ (r + 1) / 2 := by
  unfold linear
  have h₁ := mul_nonneg hr hs.1
  have h₂ : r * s ≤ r := by simpa using mul_le_mul_of_nonneg_left hs.2 hr
  exact ⟨by linarith only [h₁, ht.1], by linarith only [h₂, ht.2]⟩

/-- A quadratic on a small square lies within a uniform error of its linear
    approximation at the point on the level curve. -/
private lemma square_error (q : Square) {a b r A B s t : ℝ}
    (hqa : q.x A = a) (hqb : q.y B = b) (hb : 0 ≤ b)
    (hr : r * (9 * (566 + b)) = 6336 + a) (hw : q.w ≤ 1 / 1000)
    (hA : A ∈ Icc (0 : ℝ) 1) (hB : B ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    let K := 36 * (566 + b) * q.w
    K * (linear r s t - linear r A B) ≤ level (q.x s) (q.y t) - level a b ∧
      level (q.x s) (q.y t) - level a b ≤ K * (linear r s t - linear r A B + tol) := by
  let K := 36 * (566 + b) * q.w
  let E := (s - A) ^ 2 + 9 * (t - B) ^ 2
  have hea : q.x s = a + q.w * (s - A) := by rw [← hqa]; unfold Square.x; ring
  have heb : q.y t = b + q.w * (t - B) := by rw [← hqb]; unfold Square.y; ring
  have he : level (q.x s) (q.y t) - level a b =
      K * (linear r s t - linear r A B) + q.w ^ 2 * E := by
    rw [hea, heb]
    unfold level linear K E
    linear_combination -2 * q.w * (s - A) * hr
  have hd (c d : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1) :
      (c - d) ^ 2 ≤ 1 := by
    have h₁ : 0 ≤ 1 - (c - d) := by linarith only [hc.2, hd.1]
    have h₂ : 0 ≤ 1 + (c - d) := by linarith only [hc.1, hd.2]
    nlinarith only [mul_nonneg h₁ h₂]
  have hE : E ≤ 10 := by dsimp [E]; linarith only [hd s A hs hA, hd t B ht hB]
  have hnonneg : 0 ≤ q.w ^ 2 * E := by dsimp [E]; positivity
  have hle : q.w ^ 2 * E ≤ K * tol := by
    calc
      _ ≤ q.w ^ 2 * 10 := mul_le_mul_of_nonneg_left hE (sq_nonneg _)
      _ = q.w * (10 * q.w) := by ring
      _ ≤ q.w * (36 * (566 + b) * tol) := by
        apply mul_le_mul_of_nonneg_left _ q.w_pos.le
        unfold tol
        linarith only [hb, hw]
      _ = _ := by unfold K; ring
  change K * (linear r s t - linear r A B) ≤ _ ∧ _ ≤
    K * (linear r s t - linear r A B + tol)
  rw [mul_add]
  exact ⟨by linarith only [he, hnonneg], by linarith only [he, hle]⟩

private lemma interior_child (q : Square) {a b r A B : ℝ}
    (hqa : q.x A = a) (hqb : q.y B = b) (hb : 0 ≤ b) (h : level a b = target)
    (hr : r * (9 * (566 + b)) = 6336 + a) (hw : q.w ≤ 1 / 1000)
    (hA : A ∈ Icc (0 : ℝ) 1) (hB : B ∈ Icc (0 : ℝ) 1) (i : Fin 4)
    (hl : weight r i / 3 + tol < linear r A B)
    (hu : linear r A B < weight r i / 3 + (r + 1) / 6 - tol) :
    (q.child i).brackets := by
  let K := 36 * (566 + b) * q.w
  have hK : 0 ≤ K := by
    unfold K
    have := q.w_pos
    positivity
  have hlin (z : ℝ) :
      linear r ((digitA i + z) / 3) ((digitB i + z) / 3) =
        weight r i / 3 + (r + 1) * z / 6 := by
    unfold weight linear
    ring
  have herr {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) := square_error q hqa hqb hb hr hw hA hB
    (unit_insert (digit_bounds i).1 hz) (unit_insert (digit_bounds i).2 hz)
  have h₀ := (herr (show (0 : ℝ) ∈ Icc 0 1 by norm_num)).2
  have h₁ := (herr (show (1 : ℝ) ∈ Icc 0 1 by norm_num)).1
  rw [← q.child_x i 0, ← q.child_y i 0, h, hlin] at h₀
  rw [← q.child_x i 1, ← q.child_y i 1, h, hlin] at h₁
  simp only [Square.x, Square.y, mul_zero, mul_one, zero_div, add_zero] at h₀ h₁
  have hsign₀ := mul_nonpos_of_nonneg_of_nonpos hK
    (show weight r i / 3 - linear r A B + tol ≤ 0 by linarith only [hl])
  have hsign₁ := mul_nonneg hK (show 0 ≤ weight r i / 3 + (r + 1) / 6 - linear r A B by
    have htol : 0 ≤ tol := by norm_num [tol]
    linarith only [hu, htol])
  exact ⟨by linarith only [h₀, hsign₀], by linarith only [h₁, hsign₁]⟩

private lemma local_no_isolation {a b ε : ℝ} (hε : 0 < ε)
    (ha : a ∈ cantorSet) (hb : b ∈ cantorSet) (hlevel : level a b = target)
    (hisol : ∀ p ∈ localIntersection, dist p (a, b) < ε → p = (a, b)) :
    False := by
  let A (n : ℕ) := (cantorSequence a).get n
  let B (n : ℕ) := (cantorSequence b).get n
  let d (n : ℕ) := pairDigit (A n) (B n)
  let Q := descend d
  have hAc (n) : A n ∈ cantorSet := cantorSequence_mem_cantorSet ha n
  have hBc (n) : B n ∈ cantorSet := cantorSequence_mem_cantorSet hb n
  have hAu (n) : A n ∈ Icc (0 : ℝ) 1 := cantorSet_subset_unitInterval (hAc n)
  have hBu (n) : B n ∈ Icc (0 : ℝ) 1 := cantorSet_subset_unitInterval (hBc n)
  have ha₀ := cantorSet_subset_unitInterval ha
  have hb₀ := cantorSet_subset_unitInterval hb
  have hA (n) : A (n + 1) = 3 * A n - digitA (d n) := by
    calc
      _ = cantorStep (A n) := by simp [A, cantorSequence, Stream'.get_succ_iterate']
      _ = _ := (pair_step (hAc n) (hBc n)).1
  have hB (n) : B (n + 1) = 3 * B n - digitB (d n) := by
    calc
      _ = cantorStep (B n) := by simp [B, cantorSequence, Stream'.get_succ_iterate']
      _ = _ := (pair_step (hAc n) (hBc n)).2
  have hcoord (n) : (Q n).x (A n) = a ∧ (Q n).y (B n) = b := by
    induction n with
    | zero => simp [Q, descend, Square.x, Square.y, A, B, cantorSequence]
    | succ n ih =>
      have hQ : Q (n + 1) = (Q n).child (d n) := rfl
      have eA : (digitA (d n) + A (n + 1)) / 3 = A n := by linarith only [hA n]
      have eB : (digitB (d n) + B (n + 1)) / 3 = B n := by linarith only [hB n]
      rw [hQ, Square.child_x, Square.child_y, eA, eB]
      exact ih
  have hlim : Tendsto (fun n => (Q n).w) atTop (𝓝 0) := by
    simp_rw [Q, descend_width]
    exact tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_order.mp hlim).2 _ (lt_min hε (by norm_num : (0 : ℝ) < 1 / 1000)))
  let r := (6336 + a) / (9 * (566 + b))
  have hden : 0 < 9 * (566 + b) := by linarith only [hb₀.1]
  have hr : r * (9 * (566 + b)) = 6336 + a := div_mul_cancel₀ _ hden.ne'
  have hrl : 31 / 25 ≤ r := by
    apply (le_div_iff₀ hden).mpr
    linarith only [ha₀.1, hb₀.2]
  have hru : r ≤ 249 / 200 := by
    apply (div_le_iff₀ hden).mpr
    linarith only [ha₀.2, hb₀.1]
  have hrpos : 0 ≤ r := by linarith only [hrl]
  let T (n : ℕ) := linear r (A n) (B n)
  have hT (n) : T (n + 1) = 3 * T n - weight r (d n) := by
    unfold T weight linear
    linear_combination (r / 2) * hA n + (1 / 2) * hB n
  have hTu (n) : 0 ≤ T n ∧ T n ≤ (r + 1) / 2 := linear_unit hrpos (hAu n) (hBu n)
  have hI (n) (hn : N ≤ n) :
      lower r (d n) - tol ≤ T n ∧ T n ≤ upper r (d n) + tol := by
    have hcur : weight r (d n) / 3 ≤ T n ∧ T n ≤ weight r (d n) / 3 + (r + 1) / 6 :=
      ⟨by linarith only [hT n, (hTu (n + 1)).1], by linarith only [hT n, (hTu (n + 1)).2]⟩
    apply exclusive_bounds hrl (d n) hcur
    intro j hj hjt
    have hw : (Q n).w ≤ 1 / 1000 := (hN n hn).le.trans (min_le_right _ _)
    have hbr := interior_child (Q n) (hcoord n).1 (hcoord n).2 hb₀.1 hlevel hr hw
      (hAu n) (hBu n) j hjt.1 hjt.2
    obtain ⟨s, hs, t, ht, hst⟩ := ((Q n).child j).crossing hbr
    let p := (((Q n).child j).x s, ((Q n).child j).y t)
    have hpC : p ∈ localIntersection := by
      refine ⟨?_, hst⟩
      change ((Q n).child j).x s ∈ cantorSet ∧ ((Q n).child j).y t ∈ cantorSet
      rw [Square.child_x, Square.child_y]
      exact descend_mem d n (cantor_insert (digitA_cases j) hs)
        (cantor_insert (digitB_cases j) ht)
    have hsu := cantorSet_subset_unitInterval hs
    have htu := cantorSet_subset_unitInterval ht
    have hdist : dist p (a, b) ≤ (Q n).w := by
      dsimp only [p]
      rw [Square.child_x, Square.child_y, ← (hcoord n).1, ← (hcoord n).2]
      exact (Q n).dist_le (unit_insert (digit_bounds j).1 hsu)
        (unit_insert (digit_bounds j).2 htu) (hAu n) (hBu n)
    have hsame := hisol p hpC (hdist.trans_lt ((hN n hn).trans_le (min_le_left _ _)))
    have hpA : ((Q n).child j).x s = ((Q n).child (d n)).x (A (n + 1)) :=
      (congrArg Prod.fst hsame).trans (hcoord (n + 1)).1.symm
    have hpB : ((Q n).child j).y t = ((Q n).child (d n)).y (B (n + 1)) :=
      (congrArg Prod.snd hsame).trans (hcoord (n + 1)).2.symm
    rw [Square.child_x, Square.child_x] at hpA
    rw [Square.child_y, Square.child_y] at hpB
    simp only [Square.x, Square.y] at hpA hpB
    have es := mul_left_cancel₀ (Q n).w_pos.ne' (add_left_cancel hpA)
    have et := mul_left_cancel₀ (Q n).w_pos.ne' (add_left_cancel hpB)
    exact hj (separate_children hsu htu (hAu (n + 1)) (hBu (n + 1))
      (by linarith only [es]) (by linarith only [et]))
  obtain ⟨m, hm⟩ := digits_eventually_four hrl hru (fun n => d (N + n)) (fun n => T (N + n))
    (fun n => hT (N + n)) (fun n => hTu (N + n)) (fun n => hI (N + n) (by omega))
  have hper (n) (hn : N + m ≤ n) : d (n + 4) = d n := by
    have e := hm (n - N) (by omega)
    change d (N + (n - N + 4)) = d (N + (n - N)) at e
    rwa [show N + (n - N + 4) = n + 4 by omega, show N + (n - N) = n by omega] at e
  have hpa := periodic_integer A (fun n => digitA (d n)) (N + m) hAu hA
    (fun n hn => congrArg digitA (hper n hn)) (fun n => integer_of_digit (digitA_cases (d n)))
  have hpb := periodic_integer B (fun n => digitB (d n)) (N + m) hBu hB
    (fun n hn => congrArg digitB (hper n hn)) (fun n => integer_of_digit (digitB_cases (d n)))
  exact exclude_periodic hb₀ hlevel (by simpa [A, cantorSequence] using hpa)
    (by simpa [B, cantorSequence] using hpb)

private lemma local_perfect : Perfect localIntersection := by
  refine ⟨local_closed, ?_⟩
  rw [preperfect_iff_nhds]
  rintro ⟨a, b⟩ hp U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  by_contra h
  apply local_no_isolation hε hp.1.1 hp.1.2 hp.2
  intro p hp' hdist
  by_contra hneq
  exact h ⟨p, ⟨hball hdist, hp'⟩, hneq⟩

/-- Countability of the real algebraic numbers and the binary diagonal argument
    are adapted from `countable_isAlgebraic_rat` and `exists_transcendental_cantorPt` in
    Equidistribution.isEquidistributedModuloOne_transcendental_three_halves_pow.lean. -/
private lemma countable_isAlgebraic_rat : Set.Countable {x : ℝ | IsAlgebraic ℚ x} := by simp

private lemma exists_transcendental_of_injective (f : (ℕ → Bool) → ℝ)
    (hf : Function.Injective f) : ∃ w, Transcendental ℚ (f w) := by
  by_contra hall
  push Not at hall
  have hrange : range f ⊆ {x : ℝ | IsAlgebraic ℚ x} := by
    rintro _ ⟨w, rfl⟩
    exact not_not.mp (hall w)
  have hc : (range f).Countable := countable_isAlgebraic_rat.mono hrange
  have : Countable (range f) := hc.to_subtype
  have : Countable (ℕ → Bool) := Function.Injective.countable
    (f := fun w => (⟨f w, mem_range_self w⟩ : range f))
    (fun _ _ h => hf (congrArg Subtype.val h))
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  let s : ℕ → Bool := fun n => !(g n n)
  obtain ⟨n, hn⟩ := hg s
  have hd := congr_fun hn n
  simp only [s] at hd
  cases h : g n n <;> simp [h] at hd

private theorem circle_exists :
    ∃ x y : ℝ, x ∈ cantorSet ∧ y ∈ cantorSet ∧ Transcendental ℚ x ∧ Transcendental ℚ y ∧
      x ^ 2 + y ^ 2 = 1 := by
  obtain ⟨f, hf, _, hfinj⟩ := local_perfect.exists_nat_bool_injection local_nonempty
  have hfmem (w : ℕ → Bool) : f w ∈ localIntersection := hf (mem_range_self w)
  let g (w : ℕ → Bool) := (6336 + (f w).1) / (3 : ℝ) ^ 8
  have hginj : Function.Injective g := by
    intro u v huv
    have eA : (f u).1 = (f v).1 := by unfold g at huv; linarith only [huv]
    have eu : level (f u).1 (f u).2 = target := (hfmem u).2
    have ev : level (f v).1 (f v).2 = target := (hfmem v).2
    rw [eA] at eu
    unfold level at eu ev
    have hsq : (566 + (f u).2) ^ 2 = (566 + (f v).2) ^ 2 := by linarith only [eu, ev]
    have hp (w : ℕ → Bool) : 0 ≤ 566 + (f w).2 :=
      add_nonneg (by norm_num) (cantorSet_subset_unitInterval (hfmem w).1.2).1
    have hB := (sq_eq_sq₀ (hp u) (hp v)).mp hsq
    exact hfinj (Prod.ext eA (add_left_cancel hB))
  obtain ⟨w, hy⟩ := exists_transcendental_of_injective g hginj
  let x := (566 + (f w).2) / (3 : ℝ) ^ 7
  have he : x ^ 2 + g w ^ 2 = 1 := circle_eq (hfmem w).2
  have hx : Transcendental ℚ x := by
    intro halg
    apply hy
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [show g w ^ 2 = 1 - x ^ 2 by linarith only [he]]
    exact (isAlgebraic_one (R := ℚ) (A := ℝ)).sub (halg.pow 2)
  exact ⟨x, g w, cantor_prefix_x (hfmem w).1.2, cantor_prefix_y (hfmem w).1.1, hx, hy, he⟩

end OMA.CantorCircle

theorem OMA.solution : type_of% @OMA.S_mo_506738.main :=
  OMA.CantorCircle.circle_exists

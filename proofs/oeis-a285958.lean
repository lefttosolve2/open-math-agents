import OMAStatements.S_oeis_a285958

namespace TMLib

def tm (i : ℕ) : ℕ := (Nat.digits 2 i).sum % 2

theorem tm_le (i : ℕ) : tm i ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))

theorem tm_two_mul (i : ℕ) : tm (2 * i) = tm i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rfl
  · unfold tm
    rw [Nat.digits_def' (by norm_num) (by omega)]
    have h1 : 2 * i % 2 = 0 := by omega
    have h2 : 2 * i / 2 = i := by omega
    rw [h1, h2, List.sum_cons, zero_add]

theorem tm_two_mul_add_one (i : ℕ) : tm (2 * i + 1) = 1 - tm i := by
  have hl := tm_le i
  unfold tm at hl ⊢
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have h1 : (2 * i + 1) % 2 = 1 := by omega
  have h2 : (2 * i + 1) / 2 = i := by omega
  rw [h1, h2, List.sum_cons]
  omega

theorem tm_two_mul_add_two (i : ℕ) : tm (2 * i + 2) = tm (i + 1) := by
  rw [show 2 * i + 2 = 2 * (i + 1) by ring, tm_two_mul]

/-- Two aligned letters differ, so no three consecutive letters agree. -/
theorem no_cube (i : ℕ) : ¬ (tm i = tm (i + 1) ∧ tm (i + 1) = tm (i + 2)) := by
  rintro ⟨h1, h2⟩
  rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
  · rw [tm_two_mul, tm_two_mul_add_one] at h1; have := tm_le m; omega
  · rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring, show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by ring,
      tm_two_mul_add_two, tm_two_mul_add_one] at h2
    have := tm_le (m + 1); omega

/-- 10101 is not a factor (Thue-Morse is overlap-free). -/
theorem no_10101 (i : ℕ) :
    ¬ (tm i = 1 ∧ tm (i + 1) = 0 ∧ tm (i + 2) = 1 ∧ tm (i + 3) = 0 ∧ tm (i + 4) = 1) := by
  rintro ⟨h0, h1, h2, h3, h4⟩
  rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
  · apply no_cube m
    rw [tm_two_mul] at h0
    rw [show 2 * m + 2 = 2 * (m + 1) by ring, tm_two_mul] at h2
    rw [show 2 * m + 4 = 2 * (m + 2) by ring, tm_two_mul] at h4
    omega
  · apply no_cube m
    rw [tm_two_mul_add_one] at h0
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, tm_two_mul] at h1
    rw [show 2 * m + 1 + 3 = 2 * (m + 2) by ring, tm_two_mul] at h3
    have := tm_le m; omega

/-! ### Counts of factors -/

def c1 (b N : ℕ) : ℕ := Nat.count (fun i => tm i = b) N
def c2 (x y N : ℕ) : ℕ := Nat.count (fun i => tm i = x ∧ tm (i + 1) = y) N
def c3 (x y z N : ℕ) : ℕ := Nat.count (fun i => tm i = x ∧ tm (i + 1) = y ∧ tm (i + 2) = z) N

theorem c1_succ (b N : ℕ) : c1 b (N + 1) = c1 b N + if tm N = b then 1 else 0 := Nat.count_succ _ _
theorem c2_succ (x y N : ℕ) :
    c2 x y (N + 1) = c2 x y N + if tm N = x ∧ tm (N + 1) = y then 1 else 0 := Nat.count_succ _ _
theorem c3_succ (x y z N : ℕ) : c3 x y z (N + 1) = c3 x y z N +
    if tm N = x ∧ tm (N + 1) = y ∧ tm (N + 2) = z then 1 else 0 := Nat.count_succ _ _

theorem c1_le (b N : ℕ) : c1 b N ≤ N := Nat.count_le _
theorem c2_le (x y N : ℕ) : c2 x y N ≤ N := Nat.count_le _
theorem c3_le (x y z N : ℕ) : c3 x y z N ≤ N := Nat.count_le _

theorem c1_double (M : ℕ) : c1 0 (2 * M) = M ∧ c1 1 (2 * M) = M := by
  induction M with
  | zero => simp [c1]
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, c1_succ, c1_succ, c1_succ, c1_succ,
      tm_two_mul_add_one, tm_two_mul]
    have := tm_le M
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp this with h | h <;> simp [h] <;> omega

theorem c2_double (M : ℕ) :
    c2 0 0 (2 * M) = c2 1 0 M ∧ c2 1 1 (2 * M) = c2 0 1 M ∧
    c2 0 1 (2 * M) = c1 0 M + c2 1 1 M ∧ c2 1 0 (2 * M) = c1 1 M + c2 0 0 M := by
  induction M with
  | zero => simp [c1, c2]
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring]
    simp only [c2_succ, c1_succ]
    rw [show 2 * M + 1 + 1 = 2 * M + 2 by ring, tm_two_mul_add_two, tm_two_mul_add_one, tm_two_mul]
    have h1 := tm_le M
    have h2 := tm_le (M + 1)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h | h <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with h' | h' <;> simp [h, h'] <;> omega

theorem c3_double (M : ℕ) :
    c3 0 1 1 (2 * M) = c2 0 1 M ∧ c3 1 1 0 (2 * M) = c2 0 1 M ∧
    c3 1 0 1 (2 * M) = c2 1 1 M + c2 0 0 M := by
  induction M with
  | zero => simp [c2, c3]
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring]
    simp only [c3_succ, c2_succ]
    rw [show 2 * M + 1 + 1 = 2 * M + 2 by ring, show 2 * M + 1 + 2 = 2 * (M + 1) + 1 by ring]
    simp only [tm_two_mul_add_two, tm_two_mul_add_one, tm_two_mul]
    have h1 := tm_le M
    have h2 := tm_le (M + 1)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h | h <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with h' | h' <;> simp [h, h'] <;> omega

/-! ### Logarithmic discrepancy -/

def ℓ (N : ℕ) : ℕ := (Nat.digits 2 N).length

theorem ℓ_half (N : ℕ) (hN : 0 < N) : ℓ N = ℓ (N / 2) + 1 := by
  unfold ℓ; rw [Nat.digits_def' (by norm_num) hN, List.length_cons]

theorem ℓ_sq (N : ℕ) : ℓ N * ℓ N ≤ 4 * N ∧ ℓ N ≤ N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [ℓ]
    · rw [ℓ_half N hN]
      rcases Nat.eq_zero_or_pos (N / 2) with h0 | h0
      · rw [h0]; simp [ℓ]; omega
      · obtain ⟨h1, h2⟩ := ih (N / 2) (by omega)
        have h3 : 2 * (N / 2) ≤ N := Nat.mul_div_le N 2
        constructor
        · nlinarith
        · omega

/-- Deviations of the pair counts. -/
theorem pair_dev (N : ℕ) :
    |(6 * c2 0 0 N : ℤ) - N| ≤ 9 * ℓ N ∧ |(6 * c2 1 1 N : ℤ) - N| ≤ 9 * ℓ N ∧
    |(6 * c2 0 1 N : ℤ) - 2 * N| ≤ 9 * ℓ N ∧ |(6 * c2 1 0 N : ℤ) - 2 * N| ≤ 9 * ℓ N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [c2, ℓ]
    · obtain ⟨i1, i2, i3, i4⟩ := ih (N / 2) (by omega)
      obtain ⟨d1, d2, d3, d4⟩ := c2_double (N / 2)
      obtain ⟨e1, e2⟩ := c1_double (N / 4)
      have hl := ℓ_half N hN
      -- letters: c1 b (N/2) is within 1 of (N/2)/2
      have hc0 : |(2 * c1 0 (N / 2) : ℤ) - (N / 2 : ℕ)| ≤ 1 := by
        rcases Nat.even_or_odd' (N / 2) with ⟨k, hk | hk⟩
        · rw [hk, (c1_double k).1]; push_cast; simp
        · rw [hk, c1_succ, (c1_double k).1, tm_two_mul]
          split_ifs <;> push_cast <;> simp [abs_le] <;> omega
      have hc1 : |(2 * c1 1 (N / 2) : ℤ) - (N / 2 : ℕ)| ≤ 1 := by
        rcases Nat.even_or_odd' (N / 2) with ⟨k, hk | hk⟩
        · rw [hk, (c1_double k).2]; push_cast; simp
        · rw [hk, c1_succ, (c1_double k).2, tm_two_mul]
          split_ifs <;> push_cast <;> simp [abs_le] <;> omega
      rcases Nat.even_or_odd' N with ⟨M, hM | hM⟩
      · have hM2 : N / 2 = M := by omega
        rw [hM2] at i1 i2 i3 i4 d1 d2 d3 d4 hc0 hc1 hl
        subst hM
        rw [d1, d2, d3, d4, hl]
        push_cast
        refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] at * <;> constructor <;> omega
      · have hM2 : N / 2 = M := by omega
        rw [hM2] at i1 i2 i3 i4 d1 d2 d3 d4 hc0 hc1 hl
        subst hM
        simp only [c2_succ]
        rw [d1, d2, d3, d4, hl]
        push_cast
        refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> push_cast <;> rw [abs_le] at * <;>
          constructor <;> omega

theorem triple_dev (N : ℕ) :
    |(6 * c3 0 1 1 N : ℤ) - N| ≤ 9 * ℓ N + 12 ∧ |(6 * c3 1 1 0 N : ℤ) - N| ≤ 9 * ℓ N + 12 ∧
    |(6 * c3 1 0 1 N : ℤ) - N| ≤ 18 * ℓ N + 12 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [c3, ℓ]
  obtain ⟨i1, i2, i3, i4⟩ := pair_dev (N / 2)
  obtain ⟨d1, d2, d3⟩ := c3_double (N / 2)
  have hl := ℓ_half N hN
  have hle : ℓ (N / 2) ≤ ℓ N := by omega
  rcases Nat.even_or_odd' N with ⟨M, hM | hM⟩
  · have hM2 : N / 2 = M := by omega
    rw [hM2] at i1 i2 i3 i4 d1 d2 d3 hl hle
    subst hM
    rw [d1, d2, d3]
    push_cast
    refine ⟨?_, ?_, ?_⟩ <;> rw [abs_le] at * <;> constructor <;> omega
  · have hM2 : N / 2 = M := by omega
    rw [hM2] at i1 i2 i3 i4 d1 d2 d3 hl hle
    subst hM
    simp only [c3_succ]
    rw [d1, d2, d3]
    push_cast
    refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> push_cast <;> rw [abs_le] at * <;> constructor <;> omega



/-! ### Left-to-right replacement of a pattern -/

section Scan
variable (P : List ℕ) (c : ℕ)

/-- An occurrence of `P` at the start of `x`. -/
def St (x : List ℕ) : Prop := 0 < P.length ∧ x.take P.length = P

instance (x : List ℕ) : Decidable (St P x) := by unfold St; infer_instance

/-- Replace each occurrence of `P` by the letter `c`, scanning from the left. -/
def srep : List ℕ → List ℕ
  | [] => []
  | a :: w =>
    if St P (a :: w) then c :: srep ((a :: w).drop P.length) else a :: srep w
termination_by x => x.length
decreasing_by
  · rename_i h
    have := h.1
    simp only [List.length_drop, List.length_cons]
    omega
  · simp

variable {P c}

theorem srep_nil : srep P c [] = [] := by rw [srep]

theorem srep_St {x : List ℕ} (hx : x ≠ []) (h : St P x) : srep P c x = c :: srep P c (x.drop P.length) := by
  obtain ⟨a, w, rfl⟩ := List.exists_cons_of_ne_nil hx
  rw [srep, if_pos h]

theorem srep_not {a : ℕ} {w : List ℕ} (h : ¬ St P (a :: w)) : srep P c (a :: w) = a :: srep P c w := by
  rw [srep, if_neg h]

theorem St_length {x : List ℕ} (h : St P x) : P.length ≤ x.length := by
  have := congrArg List.length h.2
  rw [List.length_take] at this
  omega

theorem St_ne_nil {x : List ℕ} (h : St P x) : x ≠ [] := by
  rintro rfl
  have h1 := h.1
  have h2 := h.2
  rw [List.take_nil] at h2
  rw [← h2] at h1
  simp at h1

theorem srep_short : ∀ (x : List ℕ), x.length < P.length → srep P c x = x
  | [] , _ => srep_nil
  | a :: w, h => by
    have hn : ¬ St P (a :: w) := fun h' => by have := St_length h'; omega
    rw [srep_not hn, srep_short w (by simp at h; omega)]

theorem srep_length_le (x : List ℕ) : (srep P c x).length ≤ x.length := by
  induction x using srep.induct P with
  | case1 => simp [srep_nil]
  | case2 a w h ih =>
    rw [srep_St (List.cons_ne_nil a w) h]; simp only [List.length_cons, List.length_drop] at ih ⊢
    have := h.1; omega
  | case3 a w h ih => rw [srep_not h]; simp only [List.length_cons]; omega

theorem srep_length_ge (hP : 0 < P.length) (x : List ℕ) : x.length ≤ P.length * (srep P c x).length := by
  induction x using srep.induct P with
  | case1 => simp [srep_nil]
  | case2 a w h ih =>
    rw [srep_St (List.cons_ne_nil a w) h]; simp only [List.length_cons, List.length_drop] at ih ⊢
    have := h.1
    have := St_length h; simp only [List.length_cons] at this
    rw [Nat.mul_succ]; omega
  | case3 a w h ih =>
    rw [srep_not h]; simp only [List.length_cons]
    rw [Nat.mul_succ]; omega

/-- Number of occurrences of `P` in `x` (all of them, overlapping or not). -/
def occ (P : List ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: w => (if (a :: w).take P.length = P then 1 else 0) + occ P w

theorem occ_eq_count (P : List ℕ) : ∀ x : List ℕ,
    occ P x = Nat.count (fun i => (x.drop i).take P.length = P) x.length
  | [] => by simp [occ]
  | a :: w => by
    rw [occ, occ_eq_count P w, List.length_cons, Nat.count_succ']
    simp only [List.drop_succ_cons, List.drop_zero]
    omega

/-- No two occurrences of `P` in `x` overlap. -/
def NoOv (P x : List ℕ) : Prop :=
  ∀ i j, i < j → j < i + P.length → (x.drop i).take P.length = P → (x.drop j).take P.length = P → False

theorem NoOv_drop {P x : List ℕ} (h : NoOv P x) (k : ℕ) : NoOv P (x.drop k) := by
  intro i j hij hj hi hj'
  rw [List.drop_drop] at hi hj'
  exact h (k + i) (k + j) (by omega) (by omega) hi hj'

theorem count_zero_of {F : ℕ → Prop} [DecidablePred F] (n : ℕ) (h : ∀ i < n, ¬ F i) :
    Nat.count F n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.count_succ, ih (fun i hi => h i (by omega)), if_neg (h n (by omega))]

theorem srep_count (hP : 0 < P.length) (b : ℕ) : ∀ x : List ℕ, NoOv P x →
    (srep P c x).length + (P.length - 1) * occ P x = x.length ∧
    (srep P c x).count b + P.count b * occ P x = x.count b + (if c = b then occ P x else 0) := by
  intro x
  induction x using srep.induct P with
  | case1 => intro _; simp [srep_nil, occ]
  | case2 a w h ih =>
    intro hno
    have hlen := St_length h
    obtain ⟨ih1, ih2⟩ := ih (NoOv_drop hno _)
    have hx : a :: w = P ++ (a :: w).drop P.length := by
      conv_lhs => rw [← List.take_append_drop P.length (a :: w)]
      rw [h.2]
    have hocc : occ P (a :: w) = 1 + occ P ((a :: w).drop P.length) := by
      rw [occ_eq_count, occ_eq_count, List.length_drop]
      have hl : (a :: w).length = P.length + ((a :: w).length - P.length) := by omega
      rw [hl, Nat.count_add]
      have h1 : Nat.count (fun i => ((a :: w).drop i).take P.length = P) P.length = 1 := by
        obtain ⟨p, hp⟩ : ∃ p, P.length = p + 1 := ⟨P.length - 1, by have := h.1; omega⟩
        rw [hp, Nat.count_succ', count_zero_of]
        · simp only [List.drop_zero]; rw [← hp, if_pos h.2]
        · intro i hi hocc'
          exact hno 0 (i + 1) (by omega) (by omega) (by simpa using h.2) (by rwa [hp])
      rw [h1]
      have e : (fun k => ((a :: w).drop (P.length + k)).take P.length = P) =
          (fun i => (((a :: w).drop P.length).drop i).take P.length = P) := by
        funext k; rw [List.drop_drop]
      simp only [e]
      rw [Nat.add_sub_cancel_left]
    rw [srep_St (List.cons_ne_nil a w) h, hocc]
    have hc : (a :: w).count b = P.count b + ((a :: w).drop P.length).count b := by
      conv_lhs => rw [hx]
      rw [List.count_append]
    have hl2 : (a :: w).length = P.length + ((a :: w).drop P.length).length := by
      simp only [List.length_drop]; omega
    have e1 : (c :: srep P c ((a :: w).drop P.length)).count b =
        (srep P c ((a :: w).drop P.length)).count b + (if c = b then 1 else 0) := by
      rw [List.count_cons]; by_cases hcb : c = b <;> simp [hcb]
    rw [hc, hl2, e1, List.length_cons]
    have hp1 := h.1
    generalize occ P ((a :: w).drop P.length) = t at *
    generalize (srep P c ((a :: w).drop P.length)) = r at *
    constructor
    · rw [Nat.mul_add, mul_one]
      generalize (P.length - 1) * t = q at *
      omega
    · by_cases hcb : c = b
      · simp only [hcb, if_true] at ih2 ⊢
        rw [Nat.mul_add, mul_one]
        generalize P.count b * t = q at *
        omega
      · simp only [hcb, if_false] at ih2 ⊢
        rw [Nat.mul_add, mul_one]
        generalize P.count b * t = q at *
        omega
  | case3 a w h ih =>
    intro hno
    have hno' : NoOv P w := by simpa using NoOv_drop hno 1
    obtain ⟨ih1, ih2⟩ := ih hno'
    have hocc : occ P (a :: w) = occ P w := by
      rw [occ, if_neg (fun h' => h ⟨hP, h'⟩)]; simp
    rw [srep_not h, hocc, List.length_cons, List.length_cons]
    have e1 : ∀ l : List ℕ, (a :: l).count b = l.count b + (if a = b then 1 else 0) := by
      intro l; rw [List.count_cons]; by_cases hab : a = b <;> simp [hab]
    rw [e1, e1]
    generalize occ P w = t at *
    constructor
    · generalize (P.length - 1) * t = q at *
      omega
    · generalize P.count b * t = q at *
      split_ifs at ih2 ⊢ <;> omega

/-- Appending letters changes only the last `P.length - 1` letters of the output. -/
theorem srep_append_getD (hP : 0 < P.length) : ∀ (u v : List ℕ) (i : ℕ),
    i + (P.length - 1) < (srep P c u).length →
    (srep P c (u ++ v)).getD i 0 = (srep P c u).getD i 0 := by
  intro u
  induction u using srep.induct P with
  | case1 => intro v i hi; simp [srep_nil] at hi
  | case2 a w h ih =>
    intro v i hi
    have hlen := St_length h
    have h' : St P ((a :: w) ++ v) := ⟨hP, by rw [List.take_append_of_le_length hlen, h.2]⟩
    rw [srep_St (List.cons_ne_nil a w) h] at hi ⊢
    rw [srep_St (by simp) h', List.drop_append_of_le_length hlen]
    rcases i with _ | i
    · rfl
    · simp only [List.getD_cons_succ]
      exact ih v i (by simp only [List.length_cons] at hi; omega)
  | case3 a w h ih =>
    intro v i hi
    by_cases hs : (a :: w).length < P.length
    · have := srep_length_le (P := P) (c := c) (a :: w); omega
    · have h' : ¬ St P ((a :: w) ++ v) := by
        rintro ⟨_, h2⟩
        exact h ⟨hP, by rw [List.take_append_of_le_length (by omega)] at h2; exact h2⟩
      rw [srep_not h] at hi ⊢
      rw [List.cons_append, srep_not (by simpa using h')]
      rcases i with _ | i
      · rfl
      · simp only [List.getD_cons_succ]
        exact ih v i (by simp only [List.length_cons] at hi; omega)

theorem srep_append_one (a : ℕ) : ∀ x : List ℕ,
    (srep P c (x ++ [a])).length ≤ (srep P c x).length + 1 := by
  intro x
  induction x using srep.induct P with
  | case1 => simp only [List.nil_append, srep_nil, List.length_nil]; exact srep_length_le _
  | case2 b w h ih =>
    have hlen := St_length h
    have h' : St P ((b :: w) ++ [a]) := ⟨h.1, by rw [List.take_append_of_le_length hlen, h.2]⟩
    rw [srep_St (List.cons_ne_nil b w) h, srep_St (by simp) h', List.drop_append_of_le_length hlen]
    simp only [List.length_cons]; exact Nat.succ_le_succ ih
  | case3 b w h ih =>
    by_cases hs : (b :: w).length < P.length
    · rw [srep_short _ hs]
      have := srep_length_le (P := P) (c := c) ((b :: w) ++ [a]); simpa using this
    · have h' : ¬ St P ((b :: w) ++ [a]) := by
        rintro ⟨h1, h2⟩
        exact h ⟨h1, by rw [List.take_append_of_le_length (by omega)] at h2; exact h2⟩
      rw [srep_not h, List.cons_append, srep_not (by simpa using h')]
      simp only [List.length_cons]; exact Nat.succ_le_succ ih

end Scan

/-! ### Windows of the Thue-Morse word -/

def tmWord (L : ℕ) : List ℕ := (List.range L).map tm

theorem tmWord_length (L : ℕ) : (tmWord L).length = L := by simp [tmWord]

theorem tmWord_succ (L : ℕ) : tmWord (L + 1) = tmWord L ++ [tm L] := by
  simp [tmWord, List.range_succ]

theorem tmWord_ext {L L' : ℕ} (h : L ≤ L') : ∃ v, tmWord L' = tmWord L ++ v := by
  induction L' with
  | zero => exact ⟨[], by rw [Nat.le_zero.mp h]; simp⟩
  | succ L' ih =>
    rcases Nat.lt_or_ge L (L' + 1) with h1 | h1
    · obtain ⟨v, hv⟩ := ih (by omega)
      exact ⟨v ++ [tm L'], by rw [tmWord_succ, hv, List.append_assoc]⟩
    · exact ⟨[], by rw [show L = L' + 1 by omega]; simp⟩

theorem tmWord_count (b L : ℕ) : (tmWord L).count b = c1 b L := by
  induction L with
  | zero => simp [tmWord, c1]
  | succ L ih =>
    rw [tmWord_succ, List.count_append, ih, c1_succ, List.count_singleton]
    rcases eq_or_ne (tm L) b with h | h
    · rw [h]; simp
    · simp [Ne.symm h]

theorem count_mono_imp {F G : ℕ → Prop} [DecidablePred F] [DecidablePred G] (n : ℕ)
    (h : ∀ i < n, F i → G i) : Nat.count F n ≤ Nat.count G n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ, Nat.count_succ]
    have := ih (fun i hi => h i (by omega))
    by_cases hF : F n
    · rw [if_pos hF, if_pos (h n (by omega) hF)]; omega
    · rw [if_neg hF]; split_ifs <;> omega

theorem window_take (L i p : ℕ) (h : i + p ≤ L) :
    ((tmWord L).drop i).take p = (List.range' i p).map tm := by
  rw [tmWord, List.range_eq_range', ← List.map_drop, ← List.map_take, List.drop_range',
    List.take_range'_of_length_ge (by omega)]
  simp

theorem window_short (L i : ℕ) (P : List ℕ) (hP : 0 < P.length) (h : L < i + P.length) :
    ((tmWord L).drop i).take P.length ≠ P := by
  intro h'
  have := congrArg List.length h'
  rw [List.length_take, List.length_drop, tmWord_length] at this
  omega

/-- The Thue-Morse factor `P` at position `i`. -/
def Fac (P : List ℕ) (i : ℕ) : Prop := (List.range' i P.length).map tm = P

instance (P : List ℕ) (i : ℕ) : Decidable (Fac P i) := by unfold Fac; infer_instance

theorem occ_window (P : List ℕ) (hP : 0 < P.length) (L : ℕ) :
    occ P (tmWord L) ≤ Nat.count (Fac P) L ∧
    Nat.count (Fac P) L ≤ occ P (tmWord L) + (P.length - 1) := by
  rw [occ_eq_count, tmWord_length]
  constructor
  · apply count_mono_imp
    intro i _ hi
    by_cases hL : i + P.length ≤ L
    · rw [window_take L i _ hL] at hi; exact hi
    · exact absurd hi (window_short L i P hP (by omega))
  · by_cases hL : L + 1 ≤ P.length
    · have := Nat.count_le (Fac P) (n := L); omega
    · have hsplit : L = (L + 1 - P.length) + (P.length - 1) := by omega
      have h1 : Nat.count (Fac P) L ≤ Nat.count (Fac P) (L + 1 - P.length) + (P.length - 1) := by
        conv_lhs => rw [hsplit]
        rw [Nat.count_add]
        have := Nat.count_le (fun k => Fac P (L + 1 - P.length + k)) (n := P.length - 1)
        omega
      have h2 : Nat.count (Fac P) (L + 1 - P.length) ≤
          Nat.count (fun i => ((tmWord L).drop i).take P.length = P) (L + 1 - P.length) := by
        apply count_mono_imp
        intro i hi hF
        rw [window_take L i _ (by omega)]; exact hF
      have h3 := Nat.count_monotone (fun i => ((tmWord L).drop i).take P.length = P)
        (show L + 1 - P.length ≤ L by omega)
      omega

theorem NoOv_tm (P : List ℕ) (hP : 0 < P.length) (h : ∀ i d, 0 < d → d < P.length → Fac P i → Fac P (i + d) → False)
    (L : ℕ) : NoOv P (tmWord L) := by
  intro i j hij hj hi hj'
  have hiL : i + P.length ≤ L := by
    by_contra hc; exact window_short L i P hP (by omega) hi
  have hjL : j + P.length ≤ L := by
    by_contra hc; exact window_short L j P hP (by omega) hj'
  rw [window_take L i _ hiL] at hi
  rw [window_take L j _ hjL] at hj'
  exact h i (j - i) (by omega) (by omega) hi (by rw [show i + (j - i) = j by omega]; exact hj')


theorem fac2 (x y i : ℕ) : Fac [x, y] i ↔ tm i = x ∧ tm (i + 1) = y := by
  simp [Fac, List.range'_succ]

theorem fac3 (x y z i : ℕ) : Fac [x, y, z] i ↔ tm i = x ∧ tm (i + 1) = y ∧ tm (i + 2) = z := by
  simp [Fac, List.range'_succ, add_assoc]

def NoSelf (P : List ℕ) : Prop := ∀ i d, 0 < d → d < P.length → Fac P i → Fac P (i + d) → False

theorem noself_01 : NoSelf [0, 1] := by
  intro i d hd hd2 h1 h2
  simp at hd2
  obtain rfl : d = 1 := by omega
  rw [fac2] at h1 h2; omega

theorem noself_10 : NoSelf [1, 0] := by
  intro i d hd hd2 h1 h2
  simp at hd2
  obtain rfl : d = 1 := by omega
  rw [fac2] at h1 h2; omega

theorem noself_00 : NoSelf [0, 0] := by
  intro i d hd hd2 h1 h2
  simp at hd2
  obtain rfl : d = 1 := by omega
  rw [fac2] at h1 h2
  simp only [add_assoc, Nat.reduceAdd] at h2
  exact no_cube i ⟨by omega, by omega⟩

theorem noself_11 : NoSelf [1, 1] := by
  intro i d hd hd2 h1 h2
  simp at hd2
  obtain rfl : d = 1 := by omega
  rw [fac2] at h1 h2
  simp only [add_assoc, Nat.reduceAdd] at h2
  exact no_cube i ⟨by omega, by omega⟩

theorem noself_011 : NoSelf [0, 1, 1] := by
  intro i d hd hd2 h1 h2
  simp at hd2
  rw [fac3] at h1 h2
  interval_cases d
  · simp only [add_assoc, Nat.reduceAdd] at h2; omega
  · simp only [add_assoc, Nat.reduceAdd] at h2; omega

theorem noself_101 : NoSelf [1, 0, 1] := by
  intro i d hd hd2 h1 h2
  simp at hd2
  rw [fac3] at h1 h2
  interval_cases d
  · simp only [add_assoc, Nat.reduceAdd] at h2; omega
  · simp only [add_assoc, Nat.reduceAdd] at h2
    exact no_10101 i ⟨h1.1, h1.2.1, h1.2.2, by simpa using h2.2.1, by simpa using h2.2.2⟩

theorem c1_dev (b L : ℕ) (hb : b ≤ 1) : |(2 * c1 b L : ℤ) - L| ≤ 1 := by
  rcases Nat.even_or_odd' L with ⟨k, rfl | rfl⟩
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
    · rw [(c1_double k).1]; push_cast; simp
    · rw [(c1_double k).2]; push_cast; simp
  · rw [c1_succ]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
    · rw [(c1_double k).1]; split_ifs <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith
    · rw [(c1_double k).2]; split_ifs <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

/-! ### From a logarithmic discrepancy to the limit of the positions -/

noncomputable def E (r : ℝ) (b : ℕ) (u : List ℕ) : ℝ := r * (u.count b : ℝ) - u.length

theorem E_append (r : ℝ) (b : ℕ) (u v : List ℕ) : E r b (u ++ v) = E r b u + E r b v := by
  simp only [E, List.count_append, List.length_append]; push_cast; ring

theorem abs_E_le (r : ℝ) (hr : 0 ≤ r) (b : ℕ) (u : List ℕ) : |E r b u| ≤ (r + 1) * u.length := by
  have h1 : (u.count b : ℝ) ≤ u.length := by exact_mod_cast List.count_le_length
  have h2 : (0 : ℝ) ≤ u.count b := by positivity
  rw [abs_le, E]; constructor <;> nlinarith

theorem small_o_of_log (K D : ℝ) (f : ℕ → ℝ) (hK : 0 ≤ K) (h : ∀ L, |f L| ≤ K * ℓ L + D) :
    ∀ ε > 0, ∃ B, ∀ L, |f L| ≤ ε * L + B := by
  intro ε hε
  refine ⟨K * K / ε + D, fun L => ?_⟩
  have h1 := h L
  have hsq : ((ℓ L : ℝ)) * ℓ L ≤ 4 * L := by exact_mod_cast (ℓ_sq L).1
  have hx : K * ℓ L ≤ ε * L + K * K / ε := by
    have h3 : 0 ≤ (ε * ℓ L / 2 - K) ^ 2 := sq_nonneg _
    have h4 : K * ℓ L * ε ≤ ε * ε * L + K * K := by nlinarith
    have h5 : K * ℓ L ≤ (ε * ε * L + K * K) / ε := by rw [le_div_iff₀ hε]; linarith
    calc K * ℓ L ≤ (ε * ε * L + K * K) / ε := h5
      _ = ε * L + K * K / ε := by field_simp
  linarith

section Pos
variable (A : ℕ → ℕ)

def pre (k : ℕ) : List ℕ := (List.range k).map (fun j => A (j + 1))

theorem pre_succ (k : ℕ) : pre A (k + 1) = pre A k ++ [A (k + 1)] := by
  simp [pre, List.range_succ]

theorem pre_length (k : ℕ) : (pre A k).length = k := by simp [pre]

theorem count_pre (b : ℕ) (q : ℕ) :
    Nat.count (fun i => 1 ≤ i ∧ A i = b) (q + 1) = (pre A q).count b := by
  induction q with
  | zero => simp [Nat.count_succ, pre]
  | succ q ih =>
    rw [Nat.count_succ, ih, pre_succ, List.count_append, List.count_singleton]
    by_cases hq : A (q + 1) = b <;> simp [hq]

theorem infinite_of_growth (r : ℝ) (b : ℕ) (c B : ℝ) (hc : 0 < c)
    (hg : ∀ k, c * k - B ≤ r * (pre A k).count b) :
    (Set.ofPred (fun i => 1 ≤ i ∧ A i = b)).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro m
  by_contra hne
  push_neg at hne
  have hbd : ∀ k, (pre A k).count b ≤ m + 1 := by
    intro k
    rw [← count_pre, Nat.count_eq_card_filter_range]
    calc ((Finset.range (k + 1)).filter (fun i => 1 ≤ i ∧ A i = b)).card
        ≤ (Finset.range (m + 1)).card := by
          apply Finset.card_le_card
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
          by_contra hlt
          exact absurd (hne i hi.2) (by omega)
      _ = m + 1 := Finset.card_range _
  obtain ⟨k, hk⟩ := exists_nat_gt ((B + |r| * (m + 1)) / c)
  have h1 := hg k
  have h2 : r * ((pre A k).count b : ℝ) ≤ |r| * (m + 1) := by
    have : ((pre A k).count b : ℝ) ≤ m + 1 := by exact_mod_cast hbd k
    calc r * ((pre A k).count b : ℝ) ≤ |r| * ((pre A k).count b : ℝ) := by
          gcongr; exact le_abs_self r
      _ ≤ |r| * (m + 1) := by gcongr
  rw [div_lt_iff₀ hc] at hk
  linarith

theorem pos_facts (b : ℕ) (hinf : (Set.ofPred (fun i => 1 ≤ i ∧ A i = b)).Infinite) (n : ℕ)
    (hn : 1 ≤ n) :
    ∃ q, Nat.nth (fun i => 1 ≤ i ∧ A i = b) (n - 1) = q + 1 ∧ (pre A q).count b = n - 1 := by
  set Q := Nat.nth (fun i => 1 ≤ i ∧ A i = b) (n - 1)
  have hQ : 1 ≤ Q ∧ A Q = b := Nat.nth_mem_of_infinite hinf _
  have hc : Nat.count (fun i => 1 ≤ i ∧ A i = b) Q = n - 1 := Nat.count_nth_of_infinite hinf _
  refine ⟨Q - 1, by omega, ?_⟩
  rw [← count_pre, Nat.sub_add_cancel hQ.1, hc]

theorem tendsto_of_small_o (r : ℝ) (hr : 0 < r) (b : ℕ)
    (ho : ∀ ε > 0, ∃ B, ∀ k, |E r b (pre A k)| ≤ ε * k + B) :
    Filter.Tendsto (fun n : ℕ => (Nat.nth (fun i => 1 ≤ i ∧ A i = b) (n - 1) : ℝ) / n)
      Filter.atTop (nhds r) := by
  have hinf : (Set.ofPred (fun i => 1 ≤ i ∧ A i = b)).Infinite := by
    obtain ⟨B, hB⟩ := ho (1 / 2) (by norm_num)
    refine infinite_of_growth A r b (1 / 2) B (by norm_num) (fun k => ?_)
    have := hB k
    rw [abs_le, E, pre_length] at this
    linarith [this.1]
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set ε := min (1 / 2) (δ / (8 * r)) with hεdef
  have hε : 0 < ε := by positivity
  have hε2 : ε ≤ 1 / 2 := min_le_left _ _
  have hε3 : ε ≤ δ / (8 * r) := min_le_right _ _
  obtain ⟨B, hB⟩ := ho ε hε
  have hB0 : 0 ≤ B := by have := hB 0; simp [pre, E] at this; linarith
  set K := 2 * ε * B + B + |1 - r| + 1
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * K / δ)
  refine ⟨N + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  obtain ⟨q, hq, hc⟩ := pos_facts A b hinf n hn1
  have hE := hB q
  rw [Real.dist_eq]
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn1
  have hqe : (Nat.nth (fun i => 1 ≤ i ∧ A i = b) (n - 1) : ℝ) = q + 1 := by exact_mod_cast hq
  rw [hqe]
  have hE' : |((n : ℝ) - 1) * r - q| ≤ ε * q + B := by
    have : E r b (pre A q) = ((n : ℝ) - 1) * r - q := by
      rw [E, hc, pre_length]
      have : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub hn1]; simp
      rw [this]; ring
    rw [← this]; exact hE
  rw [abs_le] at hE'
  have hq0 : (0 : ℝ) ≤ q := by positivity
  have hqb : (q : ℝ) ≤ 2 * n * r + 2 * B := by nlinarith
  have hdiff : |(q : ℝ) + 1 - n * r| ≤ ε * (2 * n * r + 2 * B) + B + |1 - r| := by
    have : (q : ℝ) + 1 - n * r = (q - ((n : ℝ) - 1) * r) + (1 - r) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    have : |(q : ℝ) - ((n : ℝ) - 1) * r| ≤ ε * q + B := by rw [abs_le]; constructor <;> linarith
    have := mul_le_mul_of_nonneg_left hqb hε.le
    linarith
  have hNn : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
  rw [show ((q : ℝ) + 1) / n - r = ((q : ℝ) + 1 - n * r) / n by field_simp, abs_div,
    abs_of_pos hnr, div_lt_iff₀ hnr]
  have h8 : ε * (2 * n * r) ≤ δ / 4 * n := by
    have : ε * (8 * r) ≤ δ := by rwa [le_div_iff₀ (by positivity)] at hε3
    nlinarith
  have hK : K < δ / 2 * n := by
    rw [div_lt_iff₀ hδ] at hN; nlinarith
  have : ε * (2 * n * r + 2 * B) + B + |1 - r| = ε * (2 * n * r) + (K - 1) := by
    simp only [K]; ring
  have := mul_pos hδ hnr
  linarith

end Pos

/-- Assembly: the statements' letters are read from windows of `p (i + 2)` letters. -/
theorem limit_of_windows (P : List ℕ) (c b : ℕ) (hP2 : 2 ≤ P.length) (hP3 : P.length ≤ 3)
    (A : ℕ → ℕ) (hA : ∀ j, A (j + 1) = (srep P c (tmWord (P.length * (j + 3)))).getD j 0)
    (r : ℝ) (hr : 0 < r)
    (hlin : ∀ ε > 0, ∃ B, ∀ L, |E r b (srep P c (tmWord L))| ≤ ε * L + B) :
    Filter.Tendsto (fun n : ℕ => (Nat.nth (fun i => 1 ≤ i ∧ A i = b) (n - 1) : ℝ) / n)
      Filter.atTop (nhds r) := by
  have hP : 0 < P.length := by omega
  set p := P.length with hp
  -- consistency of windows
  have hcons : ∀ L L' j, L ≤ L' → j + (p - 1) < (srep P c (tmWord L)).length →
      (srep P c (tmWord L')).getD j 0 = (srep P c (tmWord L)).getD j 0 := by
    intro L L' j hL hj
    obtain ⟨v, hv⟩ := tmWord_ext hL
    rw [hv]; exact srep_append_getD hP _ v j hj
  have hlong : ∀ L, L ≤ p * (srep P c (tmWord L)).length := by
    intro L; have := srep_length_ge (c := c) hP (tmWord L); rwa [tmWord_length] at this
  apply tendsto_of_small_o A r hr b
  intro ε hε
  obtain ⟨B, hB⟩ := hlin (ε / p) (by positivity)
  refine ⟨B + ε * p + (r + 1) * p, fun k => ?_⟩
  have hex : ∃ L, k + (p - 1) ≤ (srep P c (tmWord L)).length :=
    ⟨p * (k + p), by have := Nat.le_of_mul_le_mul_left (hlong (p * (k + p))) hP; omega⟩
  set L0 := Nat.find hex with hL0
  have hL0s : k + (p - 1) ≤ (srep P c (tmWord L0)).length := Nat.find_spec hex
  have hL0le : L0 ≤ p * (k + p) := Nat.find_min' hex
    (by have := Nat.le_of_mul_le_mul_left (hlong (p * (k + p))) hP; omega)
  have hL0eq : (srep P c (tmWord L0)).length = k + (p - 1) := by
    rcases Nat.eq_zero_or_pos L0 with h0 | h0
    · rw [h0] at hL0s; simp [tmWord] at hL0s; rw [srep_nil] at hL0s; simp at hL0s; omega
    · have hmin := Nat.find_min hex (show L0 - 1 < L0 by omega)
      have hstep := srep_append_one (P := P) (c := c) (tm (L0 - 1)) (tmWord (L0 - 1))
      rw [← tmWord_succ, Nat.sub_add_cancel h0] at hstep
      omega
  -- the prefix of the letters is the window's output up to its last p - 1 letters
  have hpre : pre A k = (srep P c (tmWord L0)).take k := by
    apply List.ext_getElem
    · simp only [pre_length, List.length_take, hL0eq]; omega
    · intro j h1 h2
      rw [pre_length] at h1
      simp only [pre, List.getElem_map, List.getElem_range]
      rw [hA j, List.getElem_take]
      have hj1 : j + (p - 1) < (srep P c (tmWord (p * (j + 3)))).length := by
        have := Nat.le_of_mul_le_mul_left (hlong (p * (j + 3))) hP; omega
      have hj2 : j + (p - 1) < (srep P c (tmWord L0)).length := by omega
      set M := max (p * (j + 3)) L0
      rw [← hcons _ M j (le_max_left _ _) hj1, hcons _ M j (le_max_right _ _) hj2,
        List.getD_eq_getElem _ _ (by omega)]
  have hsplit := E_append r b ((srep P c (tmWord L0)).take k) ((srep P c (tmWord L0)).drop k)
  rw [List.take_append_drop, ← hpre] at hsplit
  have hdrop := abs_E_le r hr.le b ((srep P c (tmWord L0)).drop k)
  rw [List.length_drop, hL0eq] at hdrop
  have hBL := hB L0
  have hL0r : (L0 : ℝ) ≤ p * (k + p) := by exact_mod_cast hL0le
  have hpr : (0 : ℝ) < p := by exact_mod_cast hP
  have h1 : ε / p * L0 ≤ ε * k + ε * p := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hpr]; nlinarith
  have h2 : ((k + (p - 1) - k : ℕ) : ℝ) ≤ p := by
    have : k + (p - 1) - k ≤ p := by omega
    exact_mod_cast this
  have h3 : (r + 1) * ((k + (p - 1) - k : ℕ) : ℝ) ≤ (r + 1) * p := by gcongr
  rw [abs_le] at hBL hdrop ⊢
  constructor <;> linarith

end TMLib

namespace OMA.S_oeis_a285958

theorem rep_eq (x : List ℕ) : rep01 x = TMLib.srep [0, 1] 0 x := by
  induction x using rep01.induct with
  | case1 w ih =>
    rw [rep01, TMLib.srep_St (by simp) ⟨by simp, by simp⟩, ih]; rfl
  | case2 c w h ih =>
    have hn : ¬ TMLib.St [0, 1] (c :: w) := by
      rintro ⟨-, h2⟩
      rcases w with _ | ⟨d, w'⟩ <;> simp at h2
      obtain ⟨rfl, rfl⟩ := h2; exact h w' rfl rfl
    rw [rep01.eq_def, TMLib.srep_not hn, ← ih]
    split
    · rename_i w1 heq; simp at heq; exact absurd (h w1 heq.1 heq.2) id
    · rename_i c' w1 _ heq; simp at heq; obtain ⟨rfl, rfl⟩ := heq; rfl
    · simp at *
  | case3 => rw [rep01, TMLib.srep_nil]

theorem limit : Filter.Tendsto (fun n : ℕ => (a n : ℝ) / n) Filter.atTop (nhds (4 / 3)) := by
  have hA : ∀ j, A285957 (j + 1) =
      (TMLib.srep [0, 1] 0 (TMLib.tmWord ([0, 1].length * (j + 3)))).getD j 0 := by
    intro j
    simp only [A285957, rep_eq]
    have : 2 * (j + 1) + 4 = [0, 1].length * (j + 3) := by simp; ring
    rw [this, Nat.add_sub_cancel]; rfl
  have hno : ∀ L, TMLib.NoOv [0, 1] (TMLib.tmWord L) := TMLib.NoOv_tm _ (by simp) TMLib.noself_01
  have hfac : ∀ L, Nat.count (TMLib.Fac [0, 1]) L = TMLib.c2 0 1 L := by
    intro L
    apply le_antisymm
    · apply TMLib.count_mono_imp; intro i _ h; simpa [TMLib.Fac, List.range'_succ] using h
    · apply TMLib.count_mono_imp; intro i _ h; simpa [TMLib.Fac, List.range'_succ] using h
  have key := TMLib.limit_of_windows [0, 1] 0 0 (by simp) (by simp) A285957 hA (4 / 3)
    (by norm_num) (TMLib.small_o_of_log 3 4 _ (by norm_num) (fun L => by
      obtain ⟨h1, h2⟩ := TMLib.srep_count (P := [0, 1]) (c := 0) (by simp) 0 _ (hno L)
      obtain ⟨o1, o2⟩ := TMLib.occ_window [0, 1] (by simp) L
      rw [hfac] at o1 o2
      obtain ⟨-, -, dv, -⟩ := TMLib.pair_dev L
      have d0 := TMLib.c1_dev 0 L (by norm_num)
      rw [TMLib.tmWord_length] at h1
      rw [TMLib.tmWord_count] at h2
      simp only [List.length_cons, List.length_nil, List.count_cons, List.count_nil] at h1 h2 o2
      norm_num at h1 h2 o2
      rw [abs_le] at dv d0
      have n1 : (TMLib.srep [0, 1] 0 (TMLib.tmWord L)).length +
          1 * TMLib.occ [0, 1] (TMLib.tmWord L) = L := by omega
      have n2 : (TMLib.srep [0, 1] 0 (TMLib.tmWord L)).count 0 +
          1 * TMLib.occ [0, 1] (TMLib.tmWord L) =
          TMLib.c1 0 L + 1 * TMLib.occ [0, 1] (TMLib.tmWord L) := by omega
      have r1 : ((TMLib.srep [0, 1] 0 (TMLib.tmWord L)).length : ℝ) +
          1 * (TMLib.occ [0, 1] (TMLib.tmWord L) : ℝ) = L := by exact_mod_cast n1
      have r2 : ((TMLib.srep [0, 1] 0 (TMLib.tmWord L)).count 0 : ℝ) +
          1 * (TMLib.occ [0, 1] (TMLib.tmWord L) : ℝ) =
          TMLib.c1 0 L + 1 * (TMLib.occ [0, 1] (TMLib.tmWord L) : ℝ) := by exact_mod_cast n2
      have r3 : (TMLib.occ [0, 1] (TMLib.tmWord L) : ℝ) ≤ TMLib.c2 0 1 L := by exact_mod_cast o1
      have r4 : (TMLib.c2 0 1 L : ℝ) ≤ TMLib.occ [0, 1] (TMLib.tmWord L) + 1 := by exact_mod_cast o2
      have r5 : -(9 * (TMLib.ℓ L : ℝ)) ≤ 6 * (TMLib.c2 0 1 L : ℝ) - 2 * (L : ℝ) := by exact_mod_cast dv.1
      have r6 : 6 * (TMLib.c2 0 1 L : ℝ) - 2 * (L : ℝ) ≤ 9 * (TMLib.ℓ L : ℝ) := by exact_mod_cast dv.2
      have r7 : -1 ≤ 2 * (TMLib.c1 0 L : ℝ) - L := by exact_mod_cast d0.1
      have r8 : 2 * (TMLib.c1 0 L : ℝ) - L ≤ 1 := by exact_mod_cast d0.2
      unfold TMLib.E
      rw [abs_le]
      constructor <;> linarith))
  simpa [a] using key

end OMA.S_oeis_a285958

theorem OMA.solution : type_of% @OMA.S_oeis_a285958.main :=
  OMA.S_oeis_a285958.limit

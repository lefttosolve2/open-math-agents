import OMAReductions.R_oeis_a240821_R2

-- Step oeis-a240821.R2.H2: hypothesis H2 of reduction oeis-a240821.R2
-- Credit: @zepedroc
-- H2 := ∀ k : ℕ, 1 ≤ k → Immortal (4 * k) k

/-!
The pair (4,1) gives the sequence `V` of Balamohan, Kuznetsov and Tanny
(J. Integer Seq. 10 (2007), Article 07.7.1) shifted by three places. Their Theorem 1
(successive terms differ by 0 or 1, and terms three apart differ by 1 or 2) is proved
here by the same simultaneous induction, which makes every lookup legal.
For the pair (4k,k) the solution is `F (k*m - j) = k * g m - j * (g (m+1) - g m)`
for `0 ≤ j < k`: both parent lookups of `F` are again of this shape, at the parent
spots of `m` and `m+1`, so the recurrence for `F` is the recurrence for `g` at `m`
and at `m+1`.
-/

namespace HofstadterV
open OMA.S_oeis_a240821

/-- The sequence for the pair (4,1). The lookups are guarded so that the recursion is
well founded. The guards disappear once the terms are known to be positive. -/
def g (n : ℕ) : ℕ :=
  if _h : n ≤ 4 then n
  else g (n - 1 - (g (n - 1) - 1)) + g (n - 1 - (g (n - 4) - 1))
termination_by n
decreasing_by all_goals omega

theorem g_small {n : ℕ} (h : n ≤ 4) : g n = n := by
  rw [g.eq_1 n, dif_pos h]

theorem g_step {n p q x y : ℕ} (h : 4 < n) (hp : p + 1 = n) (hq : q + 4 = n)
    (hx : x + g p = n) (hy : y + g q = n) (hp0 : 0 < g p) (hq0 : 0 < g q) :
    g n = g x + g y := by
  have e1 : n - 1 = p := by omega
  have e4 : n - 4 = q := by omega
  have ex : p - (g p - 1) = x := by omega
  have ey : p - (g q - 1) = y := by omega
  rw [g.eq_1 n, dif_neg (by omega), e1, e4, ex, ey]

private theorem g1 : g 1 = 1 := g_small (by norm_num)
private theorem g2 : g 2 = 2 := g_small (by norm_num)
private theorem g3 : g 3 = 3 := g_small (by norm_num)
private theorem g4 : g 4 = 4 := g_small (by norm_num)
private theorem g5 : g 5 = 5 := by
  rw [g_step (n := 5) (p := 4) (q := 1) (x := 1) (y := 4) (by norm_num) rfl rfl
    (by rw [g4]) (by rw [g1]) (by rw [g4]; norm_num) (by rw [g1]; norm_num), g1, g4]
private theorem g6 : g 6 = 5 := by
  rw [g_step (n := 6) (p := 5) (q := 2) (x := 1) (y := 4) (by norm_num) rfl rfl
    (by rw [g5]) (by rw [g2]) (by rw [g5]; norm_num) (by rw [g2]; norm_num), g1, g4]
private theorem g7 : g 7 = 6 := by
  rw [g_step (n := 7) (p := 6) (q := 3) (x := 2) (y := 4) (by norm_num) rfl rfl
    (by rw [g6]) (by rw [g3]) (by rw [g6]; norm_num) (by rw [g3]; norm_num), g2, g4]
private theorem g8 : g 8 = 6 := by
  rw [g_step (n := 8) (p := 7) (q := 4) (x := 2) (y := 4) (by norm_num) rfl rfl
    (by rw [g7]) (by rw [g4]) (by rw [g7]; norm_num) (by rw [g4]; norm_num), g2, g4]
private theorem g9 : g 9 = 7 := by
  rw [g_step (n := 9) (p := 8) (q := 5) (x := 3) (y := 4) (by norm_num) rfl rfl
    (by rw [g8]) (by rw [g5]) (by rw [g8]; norm_num) (by rw [g5]; norm_num), g3, g4]
private theorem g10 : g 10 = 8 := by
  rw [g_step (n := 10) (p := 9) (q := 6) (x := 3) (y := 5) (by norm_num) rfl rfl
    (by rw [g9]) (by rw [g6]) (by rw [g9]; norm_num) (by rw [g6]; norm_num), g3, g5]
private theorem g11 : g 11 = 8 := by
  rw [g_step (n := 11) (p := 10) (q := 7) (x := 3) (y := 5) (by norm_num) rfl rfl
    (by rw [g10]) (by rw [g7]) (by rw [g10]; norm_num) (by rw [g7]; norm_num), g3, g5]
private theorem g12 : g 12 = 9 := by
  rw [g_step (n := 12) (p := 11) (q := 8) (x := 4) (y := 6) (by norm_num) rfl rfl
    (by rw [g11]) (by rw [g8]) (by rw [g11]; norm_num) (by rw [g8]; norm_num), g4, g6]
private theorem g13 : g 13 = 9 := by
  rw [g_step (n := 13) (p := 12) (q := 9) (x := 4) (y := 6) (by norm_num) rfl rfl
    (by rw [g12]) (by rw [g9]) (by rw [g12]; norm_num) (by rw [g9]; norm_num), g4, g6]
private theorem g14 : g 14 = 10 := by
  rw [g_step (n := 14) (p := 13) (q := 10) (x := 5) (y := 6) (by norm_num) rfl rfl
    (by rw [g13]) (by rw [g10]) (by rw [g13]; norm_num) (by rw [g10]; norm_num), g5, g6]
private theorem g15 : g 15 = 11 := by
  rw [g_step (n := 15) (p := 14) (q := 11) (x := 5) (y := 7) (by norm_num) rfl rfl
    (by rw [g14]) (by rw [g11]) (by rw [g14]; norm_num) (by rw [g11]; norm_num), g5, g7]
private theorem g16 : g 16 = 11 := by
  rw [g_step (n := 16) (p := 15) (q := 12) (x := 5) (y := 7) (by norm_num) rfl rfl
    (by rw [g15]) (by rw [g12]) (by rw [g15]; norm_num) (by rw [g12]; norm_num), g5, g7]
private theorem g17 : g 17 = 11 := by
  rw [g_step (n := 17) (p := 16) (q := 13) (x := 6) (y := 8) (by norm_num) rfl rfl
    (by rw [g16]) (by rw [g13]) (by rw [g16]; norm_num) (by rw [g13]; norm_num), g6, g8]
private theorem g18 : g 18 = 12 := by
  rw [g_step (n := 18) (p := 17) (q := 14) (x := 7) (y := 8) (by norm_num) rfl rfl
    (by rw [g17]) (by rw [g14]) (by rw [g17]; norm_num) (by rw [g14]; norm_num), g7, g8]
private theorem g19 : g 19 = 12 := by
  rw [g_step (n := 19) (p := 18) (q := 15) (x := 7) (y := 8) (by norm_num) rfl rfl
    (by rw [g18]) (by rw [g15]) (by rw [g18]; norm_num) (by rw [g15]; norm_num), g7, g8]
private theorem g20 : g 20 = 13 := by
  rw [g_step (n := 20) (p := 19) (q := 16) (x := 8) (y := 9) (by norm_num) rfl rfl
    (by rw [g19]) (by rw [g16]) (by rw [g19]; norm_num) (by rw [g16]; norm_num), g8, g9]

/-- What is known about a sequence below the index `n`: it is positive, slow,
three steps gain 1 or 2, it stays well below the diagonal, and the recurrence holds
up to `n` itself. -/
structure Below (v : ℕ → ℕ) (n : ℕ) : Prop where
  pos : ∀ i, 1 ≤ i → i < n → 1 ≤ v i
  le : ∀ i, i < n → v i ≤ i
  slow : ∀ x y, 1 ≤ x → x ≤ y → y < n → v x ≤ v y ∧ v y ≤ v x + (y - x)
  three : ∀ i j, 3 ≤ i → j = i + 3 → j < n → v i + 1 ≤ v j ∧ v j ≤ v i + 2
  bound : ∀ i, 17 ≤ i → i < n → v i + 6 ≤ i
  recur : ∀ i p q x y, 4 < i → i ≤ n → p + 1 = i → q + 4 = i → x + v p = i → y + v q = i →
    v i = v x + v y

/-- Statement (4) of Theorem 1 of Balamohan, Kuznetsov and Tanny at the index `t + 9`. -/
theorem step_one (v : ℕ → ℕ) (t : ℕ) (ht : 12 ≤ t) (H : Below v (t + 9)) :
    v (t + 8) ≤ v (t + 9) ∧ v (t + 9) ≤ v (t + 8) + 1 := by
  obtain ⟨hpos, hle, hslow, h3, hb, hR⟩ := H
  have s1 := hslow (t + 1) (t + 2) (by omega) (by omega) (by omega)
  have s2 := hslow (t + 2) (t + 3) (by omega) (by omega) (by omega)
  have s3 := hslow (t + 3) (t + 4) (by omega) (by omega) (by omega)
  have s4 := hslow (t + 4) (t + 5) (by omega) (by omega) (by omega)
  have s5 := hslow (t + 5) (t + 6) (by omega) (by omega) (by omega)
  have s6 := hslow (t + 6) (t + 7) (by omega) (by omega) (by omega)
  have s7 := hslow (t + 7) (t + 8) (by omega) (by omega) (by omega)
  have q1 := h3 (t + 1) (t + 4) (by omega) (by omega) (by omega)
  have q2 := h3 (t + 2) (t + 5) (by omega) (by omega) (by omega)
  have q3 := h3 (t + 3) (t + 6) (by omega) (by omega) (by omega)
  have q4 := h3 (t + 4) (t + 7) (by omega) (by omega) (by omega)
  have q5 := h3 (t + 5) (t + 8) (by omega) (by omega) (by omega)
  have b1 := hb (t + 5) (by omega) (by omega)
  have b2 := hb (t + 6) (by omega) (by omega)
  have b3 := hb (t + 7) (by omega) (by omega)
  have b4 := hb (t + 8) (by omega) (by omega)
  have p1 := hpos (t + 1) (by omega) (by omega)
  obtain ⟨m, hm⟩ : ∃ m, m + v (t + 8) = t + 9 := ⟨t + 9 - v (t + 8), by omega⟩
  obtain ⟨p, hp⟩ : ∃ p, p + v (t + 5) = t + 9 := ⟨t + 9 - v (t + 5), by omega⟩
  obtain ⟨m', hm'⟩ : ∃ m', m' + v (t + 7) = t + 8 := ⟨t + 8 - v (t + 7), by omega⟩
  obtain ⟨p', hp'⟩ : ∃ p', p' + v (t + 4) = t + 8 := ⟨t + 8 - v (t + 4), by omega⟩
  have R0 := hR (t + 9) (t + 8) (t + 5) m p (by omega) (by omega) (by omega) (by omega) hm hp
  have R1 := hR (t + 8) (t + 7) (t + 4) m' p' (by omega) (by omega) (by omega) (by omega) hm' hp'
  have sm := hslow m' m (by omega) (by omega) (by omega)
  have sp := hslow p' p (by omega) (by omega) (by omega)
  refine ⟨by omega, ?_⟩
  by_contra hcon
  have e1 : v (t + 8) = v (t + 7) := by omega
  have e2 : v (t + 5) = v (t + 4) := by omega
  have e3 : v m = v m' + 1 := by omega
  have e4 : v p = v p' + 1 := by omega
  have e5 : m = m' + 1 := by omega
  have e6 : p = p' + 1 := by omega
  rcases (by omega : v (t + 8) = v (t + 5) + 2 ∨ v (t + 8) = v (t + 5) + 1) with c | c
  · -- the father spot of `n - 1` is two places after its mother spot
    have e7 : p' = m' + 2 := by omega
    obtain ⟨y, hy⟩ : ∃ y, y + v (t + 3) = t + 7 := ⟨t + 7 - v (t + 3), by omega⟩
    have R2 := hR (t + 7) (t + 6) (t + 3) m' y (by omega) (by omega) (by omega) (by omega)
      (by omega) hy
    by_cases c2 : v (t + 3) = v (t + 2)
    · have e8 : y = p' := by omega
      subst e8
      have R3 := hR (t + 6) (t + 5) (t + 2) m' m (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
      have h3m := h3 m' p (by omega) (by omega) (by omega)
      omega
    · have R3 := hR (t + 6) (t + 5) (t + 2) m' y (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
      omega
  · -- the father spot of `n - 1` is the place after its mother spot
    have e7 : p' = m := by omega
    subst e7
    obtain ⟨a, ha⟩ : ∃ a, a + 3 = m' := ⟨m' - 3, by omega⟩
    obtain ⟨b, hb'⟩ : ∃ b, b + 2 = m' := ⟨m' - 2, by omega⟩
    obtain ⟨y, hy⟩ : ∃ y, y + v (t + 1) = t + 5 := ⟨t + 5 - v (t + 1), by omega⟩
    have R4 := hR (t + 5) (t + 4) (t + 1) b y (by omega) (by omega) (by omega) (by omega)
      (by omega) hy
    have sy := hslow y m' (by omega) (by omega) (by omega)
    have sb := hslow b m' (by omega) (by omega) (by omega)
    have sa := hslow a b (by omega) (by omega) (by omega)
    have h3a := h3 a m' (by omega) (by omega) (by omega)
    have lm := hle p' (by omega)
    have lb := hle b (by omega)
    obtain ⟨x1, hx1⟩ : ∃ x1, x1 + v p' = p := ⟨p - v p', by omega⟩
    obtain ⟨y1, hy1⟩ : ∃ y1, y1 + v b = p := ⟨p - v b, by omega⟩
    have R5 := hR p p' b x1 y1 (by omega) (by omega) (by omega) (by omega) hx1 hy1
    have R6 := hR p' m' a x1 y1 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    omega

/-- Statement (5) of Theorem 1 of Balamohan, Kuznetsov and Tanny at the index `t + 9`. -/
theorem step_three (v : ℕ → ℕ) (t : ℕ) (ht : 12 ≤ t) (H : Below v (t + 9))
    (h1 : v (t + 8) ≤ v (t + 9) ∧ v (t + 9) ≤ v (t + 8) + 1) :
    v (t + 6) + 1 ≤ v (t + 9) ∧ v (t + 9) ≤ v (t + 6) + 2 := by
  obtain ⟨hpos, hle, hslow, h3, hb, hR⟩ := H
  have s2 := hslow (t + 2) (t + 3) (by omega) (by omega) (by omega)
  have s3 := hslow (t + 3) (t + 4) (by omega) (by omega) (by omega)
  have s4 := hslow (t + 4) (t + 5) (by omega) (by omega) (by omega)
  have s5 := hslow (t + 5) (t + 6) (by omega) (by omega) (by omega)
  have s6 := hslow (t + 6) (t + 7) (by omega) (by omega) (by omega)
  have s7 := hslow (t + 7) (t + 8) (by omega) (by omega) (by omega)
  have q2 := h3 (t + 2) (t + 5) (by omega) (by omega) (by omega)
  have q3 := h3 (t + 3) (t + 6) (by omega) (by omega) (by omega)
  have q4 := h3 (t + 4) (t + 7) (by omega) (by omega) (by omega)
  have q5 := h3 (t + 5) (t + 8) (by omega) (by omega) (by omega)
  have b1 := hb (t + 5) (by omega) (by omega)
  have b2 := hb (t + 6) (by omega) (by omega)
  have b3 := hb (t + 7) (by omega) (by omega)
  have b4 := hb (t + 8) (by omega) (by omega)
  have p2 := hpos (t + 2) (by omega) (by omega)
  rcases (by omega : v (t + 8) = v (t + 6) + 1 ∨ v (t + 8) = v (t + 6) + 2 ∨
      v (t + 8) = v (t + 6)) with c | c | c
  · omega
  · obtain ⟨x, hx⟩ : ∃ x, x + v (t + 7) = t + 8 := ⟨t + 8 - v (t + 7), by omega⟩
    obtain ⟨y, hy⟩ : ∃ y, y + v (t + 4) = t + 8 := ⟨t + 8 - v (t + 4), by omega⟩
    have R1 := hR (t + 8) (t + 7) (t + 4) x y (by omega) (by omega) (by omega) (by omega) hx hy
    by_cases c2 : v (t + 4) = v (t + 3)
    · have R0 := hR (t + 9) (t + 8) (t + 5) x y (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
      omega
    · have R2 := hR (t + 7) (t + 6) (t + 3) x y (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
      omega
  · obtain ⟨u, hu⟩ : ∃ u, u + 2 + v (t + 8) = t + 9 := ⟨t + 7 - v (t + 8), by omega⟩
    have R0 := hR (t + 9) (t + 8) (t + 5) (u + 2) (u + 3) (by omega) (by omega) (by omega)
      (by omega) hu (by omega)
    obtain ⟨y, hy⟩ : ∃ y, y + v (t + 2) = t + 6 := ⟨t + 6 - v (t + 2), by omega⟩
    have R3 := hR (t + 6) (t + 5) (t + 2) u y (by omega) (by omega) (by omega) (by omega)
      (by omega) hy
    have sy := hslow y (u + 2) (by omega) (by omega) (by omega)
    have h3u := h3 u (u + 3) (by omega) (by omega) (by omega)
    omega


/-- Theorem 1 of Balamohan, Kuznetsov and Tanny for all indices up to `N`. -/
def Good (N : ℕ) : Prop :=
  (∀ i, 1 ≤ i → i < N → g i ≤ g (i + 1) ∧ g (i + 1) ≤ g i + 1) ∧
  (∀ i, 3 ≤ i → i + 3 ≤ N → g i + 1 ≤ g (i + 3) ∧ g (i + 3) ≤ g i + 2) ∧
  (∀ i, 17 ≤ i → i ≤ N → g i + 6 ≤ i)

theorem good_range {N : ℕ} (h : Good N) : ∀ i, 1 ≤ i → i ≤ N → 1 ≤ g i ∧ g i ≤ i := by
  intro i
  induction i with
  | zero => intro h0; omega
  | succ i ih =>
    intro _ hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [show (0 + 1 : ℕ) = 1 from rfl, g1]; omega
    · have := ih hpos (by omega)
      have := h.1 i hpos (by omega)
      omega

theorem good_slow {N : ℕ} (h : Good N) (x : ℕ) (hx : 1 ≤ x) :
    ∀ d, x + d ≤ N → g x ≤ g (x + d) ∧ g (x + d) ≤ g x + d := by
  intro d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hd
    have := ih (by omega)
    have := h.1 (x + d) (by omega) (by omega)
    rw [← Nat.add_assoc]
    omega

theorem below_of_good {N : ℕ} (h : Good N) : Below g (N + 1) where
  pos := fun i h1 h2 => (good_range h i h1 (by omega)).1
  le := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [g_small (by norm_num)]
    · exact (good_range h i hpos (by omega)).2
  slow := by
    intro x y hx hxy hy
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
    have := good_slow h x hx d (by omega)
    rw [Nat.add_sub_cancel_left]
    exact this
  three := by
    intro i j hi hj hjn
    subst hj
    exact h.2.1 i hi (by omega)
  bound := fun i h1 h2 => h.2.2 i h1 (by omega)
  recur := by
    intro i p q x y hi hin hp hq hx hy
    exact g_step hi hp hq hx hy (good_range h p (by omega) (by omega)).1
      (good_range h q (by omega) (by omega)).1

theorem good_twenty : Good 20 := by
  have v1 := g1
  have v2 := g2
  have v3 := g3
  have v4 := g4
  have v5 := g5
  have v6 := g6
  have v7 := g7
  have v8 := g8
  have v9 := g9
  have v10 := g10
  have v11 := g11
  have v12 := g12
  have v13 := g13
  have v14 := g14
  have v15 := g15
  have v16 := g16
  have v17 := g17
  have v18 := g18
  have v19 := g19
  have v20 := g20
  refine ⟨?_, ?_, ?_⟩
  · intro i h1 h2
    interval_cases i <;> simp only [Nat.reduceAdd] <;> omega
  · intro i h1 h2
    have h3 : i ≤ 17 := by omega
    interval_cases i <;> simp only [Nat.reduceAdd] <;> omega
  · intro i h1 h2
    interval_cases i <;> omega

theorem good_succ {N : ℕ} (hN : 20 ≤ N) (h : Good N) : Good (N + 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, N = t + 8 := ⟨N - 8, by omega⟩
  have hB := below_of_good h
  have h1 := step_one g t (by omega) hB
  have h3 := step_three g t (by omega) hB h1
  have hb := h.2.2 (t + 6) (by omega) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro i hi1 hi2
    rcases Nat.lt_or_ge i (t + 8) with hlt | hge
    · exact h.1 i hi1 hlt
    · have : i = t + 8 := by omega
      subst this
      exact h1
  · intro i hi1 hi2
    rcases Nat.lt_or_ge (i + 3) (t + 9) with hlt | hge
    · exact h.2.1 i hi1 (by omega)
    · have : i = t + 6 := by omega
      subst this
      exact h3
  · intro i hi1 hi2
    rcases Nat.lt_or_ge i (t + 9) with hlt | hge
    · exact h.2.2 i hi1 (by omega)
    · have : i = t + 9 := by omega
      subst this
      omega

theorem good_all (N : ℕ) : Good (N + 20) := by
  induction N with
  | zero => exact good_twenty
  | succ N ih => exact good_succ (by omega) ih

theorem g_below (n : ℕ) : Below g (n + 21) := below_of_good (good_all n)

theorem g_pos {i : ℕ} (hi : 1 ≤ i) : 1 ≤ g i := (g_below i).pos i hi (by omega)

theorem g_le (i : ℕ) : g i ≤ i := (g_below i).le i (by omega)

theorem g_mono {x y : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y) : g x ≤ g y ∧ g y ≤ g x + (y - x) :=
  (g_below y).slow x y hx hxy (by omega)

theorem g_recur {i p q x y : ℕ} (hi : 4 < i) (hp : p + 1 = i) (hq : q + 4 = i)
    (hx : x + g p = i) (hy : y + g q = i) : g i = g x + g y :=
  (g_below i).recur i p q x y hi (by omega) hp hq hx hy


/-- The sequence for the pair (4k,k): on the block `k*(m-1) < i ≤ k*m` it is affine,
ending at `k * g m`, with slope `g (m+1) - g m`. -/
def F (k i : ℕ) : ℕ :=
  k * g ((i + k - 1) / k) -
    (k * ((i + k - 1) / k) - i) * (g ((i + k - 1) / k + 1) - g ((i + k - 1) / k))

theorem F_eq {k m j i : ℕ} (hj : j < k) (h : i + j = k * m) :
    F k i = k * g m - j * (g (m + 1) - g m) := by
  have hm : (i + k - 1) / k = m := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm]; omega
    · rw [Nat.add_mul, Nat.mul_comm m k, Nat.one_mul]; omega
  unfold F
  rw [hm, show k * m - i = j by omega]

theorem exists_block {k : ℕ} (hk : 0 < k) (i : ℕ) : ∃ m j, j < k ∧ i + j = k * m := by
  have h1 := Nat.div_add_mod (i + k - 1) k
  have h2 := Nat.mod_lt (i + k - 1) hk
  exact ⟨(i + k - 1) / k, k * ((i + k - 1) / k) - i, by omega, by omega⟩

/-- A parent lookup of `F`: with `q = m - a` the lagged block and `x`, `x'` the
corresponding parent spots of `m` and `m + 1`. -/
theorem parent {k m j i a q q' L x x' : ℕ} (hk : 0 < k) (hj : j < k) (h : i + j = k * m)
    (ha : 1 ≤ a) (hq1 : 1 ≤ q) (hq : q + a = m) (hq' : q' = q + 1) (hL : L = k * a)
    (hx : x + g q = m) (hx' : x' + g q' = m + 1) :
    F k (i - L) < i ∧ F k (i - F k (i - L)) = k * g x - j * (g x' - g x) := by
  subst hq' hL
  have hgq := g_mono (x := q) (y := q + 1) hq1 (by omega)
  have hpos := g_pos hq1
  have hle := g_le q
  have e0 : k * m = k * q + k * a := by rw [← hq, Nat.mul_add]
  have e1 : k ≤ k * a := Nat.le_mul_of_pos_right k ha
  have e2 : k * g q ≤ k * q := Nat.mul_le_mul_left k hle
  have e3 : k ≤ k * g q := Nat.le_mul_of_pos_right k hpos
  have e4 : k * m = k * x + k * g q := by rw [← hx, Nat.mul_add]
  have hF : F k (i - k * a) = k * g q - j * (g (q + 1) - g q) := F_eq hj (by omega)
  rcases (by omega : g (q + 1) = g q + 1 ∨ g (q + 1) = g q) with c | c
  · have hF' : F k (i - k * a) = k * g q - j := by
      rw [hF, c, Nat.add_sub_cancel_left, Nat.mul_one]
    have hx2 : x' = x := by omega
    subst hx2
    refine ⟨by omega, ?_⟩
    rw [hF', F_eq (m := x') (j := 0) hk (by omega), Nat.zero_mul, Nat.sub_self, Nat.mul_zero]
  · have hF' : F k (i - k * a) = k * g q := by
      rw [hF, c, Nat.sub_self, Nat.mul_zero, Nat.sub_zero]
    have hx2 : x' = x + 1 := by omega
    subst hx2
    refine ⟨by omega, ?_⟩
    rw [hF', F_eq (m := x) (j := j) hj (by omega)]

theorem combine (k j A A' B B' : ℕ) (hj : j < k) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hA' : A ≤ A' ∧ A' ≤ A + 1) (hB' : B ≤ B' ∧ B' ≤ B + 1) :
    k * (A + B) - j * (A' + B' - (A + B)) = (k * A - j * (A' - A)) + (k * B - j * (B' - B)) := by
  have h1 : k ≤ k * A := Nat.le_mul_of_pos_right k hA
  have h2 : k ≤ k * B := Nat.le_mul_of_pos_right k hB
  rw [Nat.mul_add]
  rcases (by omega : A' = A ∨ A' = A + 1) with rfl | rfl <;>
    rcases (by omega : B' = B ∨ B' = B + 1) with rfl | rfl
  · rw [Nat.sub_self, Nat.sub_self, Nat.sub_self]; omega
  · rw [show A' + (B + 1) - (A' + B) = 1 by omega, show B + 1 - B = 1 by omega, Nat.sub_self]
    omega
  · rw [show A + 1 + B' - (A + B') = 1 by omega, show A + 1 - A = 1 by omega, Nat.sub_self]
    omega
  · rw [show A + 1 + (B + 1) - (A + B) = 2 by omega, show A + 1 - A = 1 by omega,
      show B + 1 - B = 1 by omega]
    omega

theorem F_seed {k i : ℕ} (hk : 0 < k) (h1 : 1 ≤ i) (h2 : i ≤ 4 * k) : F k i = i := by
  obtain ⟨m, j, hj, h⟩ := exists_block hk i
  have hm4 : m ≤ 4 := by
    by_contra hc
    have : k * 5 ≤ k * m := Nat.mul_le_mul_left k (by omega)
    omega
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · rw [Nat.mul_zero] at h; omega
    · exact hpos
  have e1 : g m = m := g_small hm4
  have e2 : g (m + 1) = m + 1 := by
    rcases Nat.lt_or_ge m 4 with hlt | hge
    · exact g_small (by omega)
    · have : m = 4 := by omega
      subst this
      exact g5
  rw [F_eq hj h, e1, e2, Nat.add_sub_cancel_left, Nat.mul_one]
  omega

theorem F_step {k i : ℕ} (hk : 0 < k) (hi : 4 * k < i) :
    F k (i - k) < i ∧ F k (i - 4 * k) < i ∧
      F k i = F k (i - F k (i - k)) + F k (i - F k (i - 4 * k)) := by
  obtain ⟨m, j, hj, h⟩ := exists_block hk i
  have hm : 5 ≤ m := by
    by_contra hc
    have : k * m ≤ k * 4 := Nat.mul_le_mul_left k (by omega)
    omega
  have l0 := g_le m
  have l1 := g_le (m - 1)
  have l3 := g_le (m - 3)
  have l4 := g_le (m - 4)
  obtain ⟨x, hx⟩ : ∃ x, x + g (m - 1) = m := ⟨m - g (m - 1), by omega⟩
  obtain ⟨y, hy⟩ : ∃ y, y + g (m - 4) = m := ⟨m - g (m - 4), by omega⟩
  obtain ⟨x', hx'⟩ : ∃ x', x' + g m = m + 1 := ⟨m + 1 - g m, by omega⟩
  obtain ⟨y', hy'⟩ : ∃ y', y' + g (m - 3) = m + 1 := ⟨m + 1 - g (m - 3), by omega⟩
  have P1 := parent (a := 1) (q := m - 1) (q' := m) (L := k) hk hj h (Nat.le_refl 1) (by omega)
    (by omega) (by omega) (Nat.mul_one k).symm hx hx'
  have P4 := parent (a := 4) (q := m - 4) (q' := m - 3) (L := 4 * k) hk hj h (by norm_num)
    (by omega) (by omega) (by omega) (Nat.mul_comm 4 k) hy hy'
  have R0 : g m = g x + g y := g_recur (by omega) (by omega) (by omega) hx hy
  have R1 : g (m + 1) = g x' + g y' :=
    g_recur (p := m) (q := m - 3) (by omega) rfl (by omega) hx' hy'
  have d1 := g_mono (x := m - 1) (y := m) (by omega) (by omega)
  have d4 := g_mono (x := m - 4) (y := m - 3) (by omega) (by omega)
  have mx := g_mono (x := x) (y := x') (by omega) (by omega)
  have my := g_mono (x := y) (y := y') (by omega) (by omega)
  have px := g_pos (i := x) (by omega)
  have py := g_pos (i := y) (by omega)
  refine ⟨P1.1, P4.1, ?_⟩
  rw [F_eq hj h, P1.2, P4.2, R0, R1]
  exact combine k j (g x) (g x') (g y) (g y') hj px py (by omega) (by omega)

end HofstadterV

theorem OMA.solution : OMA.R_oeis_a240821_R2.H2 := by
  intro k hk
  exact ⟨HofstadterV.F k, fun i h1 h2 => HofstadterV.F_seed hk h1 h2,
    fun i hi => HofstadterV.F_step hk hi⟩

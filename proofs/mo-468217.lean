import OMAStatements.S_mo_468217
/- References:
MathOverflow, Interesting conjecture by Sequence Machine (2024), https://mathoverflow.net/questions/468217
Clark Kimberling and Rémy Sigrist, OEIS A344962 (2021), https://oeis.org/A344962
Mikhail Kurkov, OEIS A353654, https://oeis.org/A353654
Left to Solve, Lean proof of OEIS A344962, https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a344962.lean
Left to Solve, Lean proof of OEIS A344960, https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a344960.lean
Left to Solve, Lean proof of OEIS A353654, https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a353654.lean
-/
import Mathlib

-- Problem: Interesting conjecture by Sequence Machine
-- Upstream: formal-conjectures statements/mo-468217.lean:0 (declaration OMA.S_mo_468217.main)

namespace OMA.P_mo_468217

open OMA.S_mo_468217

lemma g_sq : Real.goldenRatio * Real.goldenRatio = Real.goldenRatio + 1 := by
  have h := Real.goldenRatio_sq
  rw [sq] at h
  exact h

lemma g_gt : (1 : ℝ) < Real.goldenRatio := Real.one_lt_goldenRatio

lemma g_lt : Real.goldenRatio < 2 := Real.goldenRatio_lt_two

lemma g_irr (a b : ℕ) (ha : 0 < a) : (a : ℝ) * Real.goldenRatio ≠ b := by
  intro h
  apply Real.goldenRatio_irrational
  refine ⟨(b : ℚ) / (a : ℚ), ?_⟩
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  push_cast
  rw [div_eq_iff (ne_of_gt ha')]
  linarith

/-! ### The Wythoff sequences -/

lemma s_floor (n : ℕ) : s n = ⌊(n : ℝ) * Real.goldenRatio⌋₊ := by
  let m := Nat.sqrt (5 * n * n)
  have hlo : (m : ℝ)^2 ≤ (5 : ℝ) * n * n := by
    simp only [pow_two]; exact_mod_cast Nat.sqrt_le (5 * n * n)
  have hhi : (5 : ℝ) * n * n < ((m : ℝ) + 1)^2 := by
    simp only [pow_two]; exact_mod_cast Nat.lt_succ_sqrt (5 * n * n)
  have hsqrt (h : (Real.sqrt 5)^2 = 5) : ((n : ℝ) * Real.sqrt 5)^2 = 5 * n * n := by
    rw [mul_pow, h]
    ring
  have hnn : 0 ≤ (n : ℝ) * Real.sqrt 5 := by positivity
  rw [← hsqrt (Real.sq_sqrt (by norm_num))] at hlo hhi
  have hleft : (m : ℝ) ≤ n * Real.sqrt 5 := by
    nlinarith [sq_nonneg ((m : ℝ) - n * Real.sqrt 5)]
  have hright : (n : ℝ) * Real.sqrt 5 < m + 1 := by
    nlinarith [sq_nonneg ((m : ℝ) + 1 - n * Real.sqrt 5)]
  have h1 : 2 * s n ≤ n + m := by unfold s; dsimp [m]; omega
  have h2 : n + m + 1 ≤ 2 * s n + 2 := by unfold s; dsimp [m]; omega
  have h1' : 2 * (s n : ℝ) ≤ n + m := by exact_mod_cast h1
  have h2' : (n : ℝ) + m + 1 ≤ 2 * s n + 2 := by exact_mod_cast h2
  symm
  apply (Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg n) Real.goldenRatio_pos.le)).2
  rw [Real.goldenRatio]
  constructor <;> nlinarith only [hleft, hright, h1', h2']

lemma s_le (m : ℕ) : (s m : ℝ) ≤ m * Real.goldenRatio :=
  s_floor m ▸ Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) (le_of_lt Real.goldenRatio_pos))

lemma lt_s (m : ℕ) : (m : ℝ) * Real.goldenRatio < s m + 1 := by rw [s_floor]; exact Nat.lt_floor_add_one _

lemma s_lt (m : ℕ) (hm : 0 < m) : (s m : ℝ) < m * Real.goldenRatio :=
  lt_of_le_of_ne (s_le m) (fun h => g_irr m (s m) hm h.symm)

lemma s_eq (m n : ℕ) (h1 : (n : ℝ) ≤ m * Real.goldenRatio)
    (h2 : (m : ℝ) * Real.goldenRatio < n + 1) : s m = n :=
  (s_floor m).trans ((Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg m) (le_of_lt Real.goldenRatio_pos))).2 ⟨h1, h2⟩)

lemma le_s (m n : ℕ) (h : (n : ℝ) ≤ m * Real.goldenRatio) : n ≤ s m := by rw [s_floor]; exact Nat.le_floor h

lemma s_strictMono : StrictMono s := by
  intro a b h
  have h1 : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
  have h2 := s_le a
  have h3 := g_gt
  have h4 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have h5 : s a + 1 ≤ s b := by
    apply le_s
    push_cast
    nlinarith
  omega

lemma self_le_s (m : ℕ) : m ≤ s m := by
  apply le_s
  have h3 := g_gt
  have h4 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

lemma s_one : s 1 = 1 := by
  apply s_eq
  · have := g_gt
    push_cast
    linarith
  · have := g_lt
    push_cast
    linarith

lemma t_one : t 1 = 2 := by
  unfold t
  rw [s_one]

lemma s_s_lt_t (n : ℕ) (hn : 0 < n) : s (s n) < t n := by
  have h1 := s_le (s n)
  have h2 := s_lt n hn
  have h3 := g_gt
  have h4 := g_sq
  have h5 := mul_pos (sub_pos.2 h3) (sub_pos.2 h2)
  have h6 : (s (s n) : ℝ) < ((s n + n : ℕ) : ℝ) := by
    push_cast
    nlinarith
  unfold t
  exact_mod_cast h6

lemma t_lt_s_s (n : ℕ) : t n < s (s n + 1) := by
  have h2 := lt_s n
  have h3 := g_gt
  have h4 := g_sq
  have h5 := mul_pos (sub_pos.2 h3) (sub_pos.2 h2)
  have h6 : s n + n + 1 ≤ s (s n + 1) := by
    apply le_s
    push_cast
    nlinarith
  unfold t
  omega

lemma t_ne_s (n m : ℕ) (hn : 0 < n) : t n ≠ s m := by
  intro h
  rcases Nat.lt_or_ge (s n) m with h1 | h1
  · have h2 := s_strictMono.monotone (show s n + 1 ≤ m from h1)
    have h3 := t_lt_s_s n
    omega
  · have h2 := s_strictMono.monotone h1
    have h3 := s_s_lt_t n hn
    omega

lemma cover (n : ℕ) (hn : 1 ≤ n) : ∃ k, n = s (k + 1) ∨ n = t (k + 1) := by
  by_cases h : s (⌊(n : ℝ) / Real.goldenRatio⌋₊ + 1) = n
  · exact ⟨_, Or.inl h.symm⟩
  · have hg := g_gt
    have hg0 : (0 : ℝ) < Real.goldenRatio := Real.goldenRatio_pos
    have hsq := g_sq
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    obtain ⟨m, hm⟩ : ∃ m, m = ⌊(n : ℝ) / Real.goldenRatio⌋₊ := ⟨_, rfl⟩
    rw [← hm] at h
    have h1 : (m : ℝ) ≤ n / Real.goldenRatio := by
      rw [hm]
      exact Nat.floor_le (by positivity)
    have h2 : (n : ℝ) / Real.goldenRatio < m + 1 := by
      rw [hm]
      exact Nat.lt_floor_add_one _
    rw [le_div_iff₀ hg0] at h1
    rw [div_lt_iff₀ hg0] at h2
    have h3 : n ≤ s (m + 1) := by
      apply le_s
      push_cast
      linarith
    have h4 : n + 1 ≤ s (m + 1) := by
      rcases Nat.lt_or_ge n (s (m + 1)) with h5 | h5
      · exact h5
      · exact absurd (le_antisymm h5 h3) h
    have h5 := s_lt (m + 1) (Nat.succ_pos m)
    have h6 : (n : ℝ) + 1 ≤ s (m + 1) := by exact_mod_cast h4
    push_cast at h5
    have h7 : (m : ℝ) < n := by
      have h8 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    have h8 : m < n := by exact_mod_cast h7
    obtain ⟨j, hj⟩ : ∃ j, n = m + (j + 1) := ⟨n - m - 1, by omega⟩
    refine ⟨j, Or.inr ?_⟩
    have h9 : (n : ℝ) = m + (j + 1) := by exact_mod_cast hj
    have h10 : s (j + 1) = m := by
      apply s_eq
      · push_cast
        nlinarith
      · push_cast
        nlinarith
    unfold t
    omega


lemma count_input (f : ℕ → ℕ) (hf : StrictMono f) (hle : ∀ i, i ≤ f i) (k : ℕ) :
    ((Finset.Icc 1 (f (k+1) - 1)).filter (fun i => f i ≤ f (k+1) - 1)).card = k := by
  have hpos : 0 < f (k+1) := by have := hle (k+1); omega
  have heq : (Finset.Icc 1 (f (k+1) - 1)).filter (fun i => f i ≤ f (k+1) - 1) =
      Finset.Icc 1 k := by
    ext i
    have hi := hle i
    have hh := hf.lt_iff_lt (a := i) (b := k + 1)
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  simp [heq]

lemma sCount_s (k : ℕ) : sCount (s (k+1)) = k :=
  count_input s s_strictMono self_le_s k

lemma tCount_t (k : ℕ) : tCount (t (k+1)) = k :=
  count_input t (fun i j hij => Nat.add_lt_add (s_strictMono hij) hij)
    (fun i => by unfold t; omega) k

lemma w_zero : w 0 = [] := by rw [w]; simp

lemma w_s (k : ℕ) : w (s (k + 1)) = false :: w k := by
  have h1 := self_le_s (k + 1)
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst k
    rw [show (0 : ℕ) + 1 = 1 from rfl, s_one, w_zero, w]
    simp
  · have h2 : s (k + 1) ≠ 2 := by
      intro h
      exact t_ne_s 1 (k + 1) Nat.one_pos (by rw [t_one, h])
    have h3 : s (k + 1) ≠ 0 := by omega
    have h4 : s (k + 1) ≠ 1 := by omega
    have h5 : ∃ i ≤ s (k+1), 1 ≤ i ∧ s i = s (k+1) := ⟨k+1, h1, by omega, rfl⟩
    rw [w]
    simp [h2, h3, h4, h5, sCount_s]

lemma w_t (k : ℕ) : w (t (k + 1)) = true :: w k := by
  have h1 := self_le_s (k + 1)
  have h0 : t (k + 1) = s (k + 1) + (k + 1) := rfl
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst k
    rw [show (0 : ℕ) + 1 = 1 from rfl, t_one, w_zero, w]
    simp
  · have h2 : t (k + 1) ≠ 2 := by omega
    have h3 : t (k + 1) ≠ 0 := by omega
    have h4 : t (k + 1) ≠ 1 := by omega
    have h5 : ¬ ∃ i ≤ t (k+1), 1 ≤ i ∧ s i = t (k+1) := by
      rintro ⟨i, -, -, hi⟩
      exact t_ne_s (k+1) i (by omega) hi.symm
    rw [w]
    simp [h2, h3, h4, h5, tCount_t]

def P : List Bool → ℕ
  | [] => 0
  | false :: u => s (P u + 1)
  | true :: u => t (P u + 1)

lemma w_P (u : List Bool) : w (P u) = u := by
  induction u with
  | nil => simp [P, w_zero]
  | cons b u ih =>
    cases b
    · simp [P, w_s, ih]
    · simp [P, w_t, ih]


lemma P_surj (n : ℕ) : ∃ u, P u = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with hn | hn
    · exact ⟨[], by rw [hn]; rfl⟩
    · obtain ⟨k, hk | hk⟩ := cover n hn
      · have h1 := self_le_s (k + 1)
        obtain ⟨u, hu⟩ := ih k (by omega)
        exact ⟨false :: u, by rw [hk, ← hu]; rfl⟩
      · have h1 : t (k + 1) = s (k + 1) + (k + 1) := rfl
        obtain ⟨u, hu⟩ := ih k (by omega)
        exact ⟨true :: u, by rw [hk, ← hu]; rfl⟩

/-- The word at position `n`, as a list of booleans. -/

lemma P_w (n : ℕ) : P (w n) = n := by
  obtain ⟨u, rfl⟩ := P_surj n
  rw [w_P]

lemma P_pos (u : List Bool) (hu : u ≠ []) : 1 ≤ P u := by
  cases u with
  | nil => exact absurd rfl hu
  | cons b u =>
    cases b
    · have := self_le_s (P u + 1)
      simp only [P]
      omega
    · have := self_le_s (P u + 1)
      simp only [P, t]
      omega


lemma a_rank (n : ℕ) (hn : 1 ≤ n) : a n = P ((w n).map Bool.not) := by
  let u := (w n).map Bool.not
  have hu : u ≠ [] := by
    intro h
    have hw : w n = [] := List.map_eq_nil_iff.mp h
    have hh := P_w n
    rw [hw] at hh
    change 0 = n at hh
    omega
  have hset : {k : ℕ | 1 ≤ k ∧ w k = u} = {P u} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨-, hk⟩
      rw [← hk, P_w]
    · rintro rfl
      exact ⟨P_pos _ hu, w_P _⟩
  unfold a
  change sInf {k : ℕ | 1 ≤ k ∧ w k = u} = P u
  rw [hset, csInf_singleton]

def ev : List ℕ → ℕ → ℕ
  | [], _ => 0
  | d :: c, j => d * Nat.fib j + ev c (j + 1)

lemma ev_add (c : List ℕ) (j : ℕ) : ev c (j + 2) = ev c j + ev c (j + 1) := by
  induction c generalizing j with
  | nil => rfl
  | cons d c ih =>
    simp only [ev]
    rw [ih (j + 1), Nat.fib_add_two]
    ring

lemma shift_real (c : List ℕ) (hc : ∀ d ∈ c, d ≤ 1) :
    (ev c 3 : ℝ) + 1 < Real.goldenRatio * (ev c 2 + 1) ∧
      Real.goldenRatio * (ev c 2 + 1) < ev c 3 + 2 := by
  induction c with
  | nil =>
    have h1 := g_gt
    have h2 := g_lt
    simp only [ev]
    push_cast
    constructor <;> linarith
  | cons d c ih =>
    obtain ⟨i1, i2⟩ := ih (fun e he => hc e (List.mem_cons_of_mem d he))
    have hd : d ≤ 1 := hc d List.mem_cons_self
    have h1 := g_gt
    have h2 := g_lt
    have e2 : ev (d :: c) 2 = d + ev c 3 := by simp [ev]
    have e3 : ev (d :: c) 3 = 2 * d + ev c 2 + ev c 3 := by
      have f3 : Nat.fib 3 = 2 := rfl
      simp only [ev, f3]
      rw [ev_add c 2]
      ring
    rw [e2, e3]
    push_cast
    have hid : Real.goldenRatio * ((d : ℝ) + ev c 3 + 1) - (2 * d + ev c 2 + ev c 3 + 1) =
        d * (Real.goldenRatio - 2) + 1 -
          (Real.goldenRatio - 1) * (Real.goldenRatio * (ev c 2 + 1) - (ev c 3 + 1)) := by
      linear_combination ((ev c 2 : ℝ) + 1) * g_sq
    have hu1 : 0 < Real.goldenRatio * ((ev c 2 : ℝ) + 1) - (ev c 3 + 1) := by linarith
    have hu2 : 0 < 1 - (Real.goldenRatio * ((ev c 2 : ℝ) + 1) - (ev c 3 + 1)) := by linarith
    have p1 := mul_pos (sub_pos.2 h1) hu1
    have p2 := mul_pos (sub_pos.2 h2) hu1
    have p3 := mul_pos (sub_pos.2 h1) hu2
    have p4 := mul_pos (sub_pos.2 h2) hu2
    interval_cases d
    · push_cast at hid ⊢
      constructor <;> nlinarith
    · push_cast at hid ⊢
      constructor <;> nlinarith

lemma shift (c : List ℕ) (hc : ∀ d ∈ c, d ≤ 1) : s (ev c 2 + 1) = ev c 3 + 1 := by
  obtain ⟨i1, i2⟩ := shift_real c hc
  apply s_eq
  · push_cast
    linarith
  · push_cast
    linarith

/-! ### The binary code of a word -/

/-- Binary digits (least significant first) of the code of a word. -/
def cd : List Bool → List ℕ
  | [] => []
  | false :: u => 1 :: cd u
  | true :: u => 0 :: 1 :: cd u

/-- The code of a word, as a number. -/
def cN : List Bool → ℕ
  | [] => 0
  | false :: u => 2 * cN u + 1
  | true :: u => 4 * cN u + 2

lemma cd_le (u : List Bool) : ∀ d ∈ cd u, d ≤ 1 := by
  induction u with
  | nil => simp [cd]
  | cons b u ih =>
    intro d hd
    cases b
    · simp only [cd, List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact le_rfl
      · exact ih d hd
    · simp only [cd, List.mem_cons] at hd
      rcases hd with rfl | rfl | hd
      · exact Nat.zero_le 1
      · exact le_rfl
      · exact ih d hd

lemma ev_cd (u : List Bool) : ev (cd u) 2 = P u := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    have h1 := shift (cd u) (cd_le u)
    have f3 : Nat.fib 3 = 2 := rfl
    have f2 : Nat.fib 2 = 1 := rfl
    cases b
    · simp only [cd, ev, P, f2]
      rw [← ih, h1]
      ring
    · simp only [cd, ev, P, t, f2, f3]
      rw [← ih, h1, ev_add (cd u) 2]
      ring

def compressed (n : ℕ) : ℕ := cN (w n)

lemma compressed_zero : compressed 0 = 0 := by rw [compressed, w_zero]; rfl
lemma compressed_s (k : ℕ) : compressed (s (k+1)) = 2 * compressed k + 1 := by
  unfold compressed
  rw [w_s]
  rfl
lemma compressed_t (k : ℕ) : compressed (t (k+1)) = 4 * compressed k + 2 := by
  unfold compressed
  rw [w_t]
  rfl

lemma compressed_lt (m : ℕ) : ∀ n, n < m → compressed n < compressed m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro n hnm
    have hb1 : ∀ b, b < s (b + 1) := fun b => by
      have := self_le_s (b + 1)
      omega
    have hb2 : ∀ b, s (b + 1) < t (b + 1) := fun b => by
      have : t (b + 1) = s (b + 1) + (b + 1) := rfl
      omega
    obtain ⟨b, hb | hb⟩ := cover m (by omega)
    · rcases Nat.eq_zero_or_pos n with hn | hn
      · rw [hn, compressed_zero, hb, compressed_s]
        omega
      · obtain ⟨a', ha | ha⟩ := cover n hn
        · have h1 : a' < b := by
            by_contra h
            have := s_strictMono.monotone (show b + 1 ≤ a' + 1 by omega)
            omega
          have h2 := ih b (by have := hb1 b; omega) a' h1
          rw [ha, hb, compressed_s, compressed_s]
          omega
        · have h1 : s (a' + 1) ≤ b := by
            by_contra h
            have h3 := s_strictMono.monotone (show b + 1 ≤ s (a' + 1) by omega)
            have h4 := s_s_lt_t (a' + 1) (Nat.succ_pos a')
            omega
          have h2 : 2 * compressed a' + 1 ≤ compressed b := by
            rcases Nat.eq_or_lt_of_le h1 with h3 | h3
            · rw [← h3, compressed_s]
            · have := ih b (by have := hb1 b; omega) _ h3
              rw [compressed_s] at this
              omega
          rw [ha, hb, compressed_s, compressed_t]
          omega
    · rcases Nat.eq_zero_or_pos n with hn | hn
      · rw [hn, compressed_zero, hb, compressed_t]
        omega
      · obtain ⟨a', ha | ha⟩ := cover n hn
        · have h1 : a' < s (b + 1) := by
            by_contra h
            have h3 := s_strictMono.monotone (show s (b + 1) + 1 ≤ a' + 1 by omega)
            have h4 := t_lt_s_s (b + 1)
            omega
          have h2 := ih (s (b + 1)) (by have := hb2 b; omega) a' h1
          rw [compressed_s] at h2
          rw [ha, hb, compressed_s, compressed_t]
          omega
        · have h1 : a' < b := by
            by_contra h
            have h3 := s_strictMono.monotone (show b + 1 ≤ a' + 1 by omega)
            have h4 : t (a' + 1) = s (a' + 1) + (a' + 1) := rfl
            have h5 : t (b + 1) = s (b + 1) + (b + 1) := rfl
            omega
          have h2 := ih b (by have := hb1 b; have := hb2 b; omega) a' h1
          rw [ha, hb, compressed_t, compressed_t]
          omega

lemma compressed_strictMono : StrictMono compressed := fun n m h => compressed_lt m n h


lemma cd_append (u v : List Bool) : cd (u ++ v) = cd u ++ cd v := by
  induction u with
  | nil => rfl
  | cons bit u ih => cases bit <;> simp [cd, ih]

lemma ev_append (u v : List ℕ) (k : ℕ) :
    ev (u ++ v) k = ev u k + ev v (k + u.length) := by
  induction u generalizing k with
  | nil => simp [ev]
  | cons h u ih =>
    simp only [List.cons_append, ev, ih, List.length_cons]
    rw [show k + (u.length + 1) = k + 1 + u.length by omega]
    omega

lemma rank_snoc (u : List Bool) (bit : Bool) :
    P (u ++ [bit]) + 1 = (P u + 1) + Nat.fib ((cd u).length + 2 + bit.toNat) := by
  rw [← ev_cd, ← ev_cd u, cd_append, ev_append]
  cases bit <;> simp [cd, ev, Nat.add_comm 2 (cd u).length] <;> omega

lemma length_cd_snoc (u : List Bool) (bit : Bool) :
    (cd (u ++ [bit])).length = (cd u).length + 1 + bit.toNat := by
  rw [cd_append, List.length_append]
  cases bit <;> simp [cd, Nat.add_assoc]

lemma rank_bounds (u : List Bool) :
    Nat.fib ((cd u).length + 2) ≤ P u + 1 ∧ P u + 1 < Nat.fib ((cd u).length + 3) := by
  induction u using List.reverseRecOn with
  | nil => decide
  | append_singleton u bit ih =>
    rw [rank_snoc, length_cd_snoc]
    let k := (cd u).length
    change Nat.fib (k+2) ≤ P u+1 ∧ P u+1 < Nat.fib (k+3) at ih
    change Nat.fib (k+1+bit.toNat+2) ≤ P u+1 + Nat.fib (k+2+bit.toNat) ∧
      P u+1 + Nat.fib (k+2+bit.toNat) < Nat.fib (k+1+bit.toNat+3)
    have h1 : Nat.fib (k+3) = Nat.fib (k+1) + Nat.fib (k+2) := Nat.fib_add_two
    have h2 : Nat.fib (k+4) = Nat.fib (k+2) + Nat.fib (k+3) := Nat.fib_add_two
    have h3 : Nat.fib (k+5) = Nat.fib (k+3) + Nat.fib (k+4) := Nat.fib_add_two
    have hm : Nat.fib (k+1) ≤ Nat.fib (k+2) := Nat.fib_le_fib_succ
    cases bit <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.add_assoc, Nat.reduceAdd,
      Nat.add_zero] <;> omega

lemma finv_rank (u : List Bool) : finv (P u + 1) = (cd u).length + 2 := by
  obtain ⟨hlo, hhi⟩ := rank_bounds u
  let S := {k : ℕ | P u + 1 < Nat.fib (k + 1)}
  have hm : (cd u).length + 2 ∈ S := hhi
  have hle := Nat.sInf_le hm
  have hh : P u + 1 < Nat.fib (sInf S + 1) := Nat.sInf_mem ⟨_, hm⟩
  change sInf S = (cd u).length + 2
  apply le_antisymm hle
  by_contra! h
  have hmono := Nat.fib_mono (show sInf S + 1 ≤ (cd u).length + 2 by omega)
  omega

def bits : ℕ → List Bool → ℕ
  | p, [] => p
  | p, bit :: u => bits (2*p + bit.toNat) u

lemma bits_append (p : ℕ) (u v : List Bool) :
    bits p (u ++ v) = bits (bits p u) v := by
  induction u generalizing p with
  | nil => rfl
  | cons bit u ih => exact ih _

lemma b_heap (u : List Bool) : b (bits 1 u) = P u + 1 := by
  have hpos (u : List Bool) (p : ℕ) (hp : 0 < p) : 0 < bits p u := by
    induction u generalizing p with
    | nil => exact hp
    | cons bit u ih => exact ih _ (by omega)
  induction u using List.reverseRecOn with
  | nil => rw [bits, b]; norm_num [P]
  | append_singleton u bit ih =>
    have hb : bit.toNat ≤ 1 := by cases bit <;> decide
    have hp := hpos u 1 (by decide)
    rw [bits_append, bits, bits, b, if_neg (by omega), show (2 * bits 1 u + bit.toNat) / 2 =
      bits 1 u by omega]
    dsimp only
    rw [ih, finv_rank, rank_snoc]
    cases bit <;> simp [Nat.add_mod]

def pack : List Bool → List Bool
  | [] => []
  | true :: u => true :: pack u
  | false :: u => false :: true :: pack u

def padded (u : List Bool) (z : ℕ) : List Bool :=
  u ++ true :: List.replicate (u.count false + z) false

lemma pack_length (u : List Bool) : (pack u).length = u.length + u.count false := by
  induction u with
  | nil => rfl
  | cons bit u ih => cases bit <;> simp [pack, ih] <;> omega

lemma padded_length (u : List Bool) (z : ℕ) :
    (padded u z).length = (pack u).length + 1 + z := by
  simp only [padded, List.length_append, List.length_cons, List.length_replicate, pack_length]
  omega

lemma bits_bounds (u : List Bool) (p : ℕ) :
    p * 2^u.length ≤ bits p u ∧ bits p u < (p+1)*2^u.length := by
  induction u generalizing p with
  | nil => simp [bits]
  | cons bit u ih =>
    have h := ih (2*p+bit.toNat)
    have hp := Nat.two_pow_pos u.length
    cases bit <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.add_zero] at h
      <;> simp only [bits, List.length_cons, pow_succ, Bool.toNat_false, Bool.toNat_true, Nat.add_zero]
      <;> constructor <;> nlinarith [h.1,h.2]

lemma bits_by_length {u v : List Bool} (h : u.length < v.length) : bits 1 u < bits 1 v := by
  have hp := (bits_bounds u 1).2
  have hq := (bits_bounds v 1).1
  have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt h)
  rw [pow_succ] at hh
  omega

lemma bits_by_head (p : ℕ) {u v : List Bool} (h : u.length = v.length) :
    bits p (false :: u) < bits p (true :: v) := by
  have hp := (bits_bounds u (2*p)).2
  have hq := (bits_bounds v (2*p+1)).1
  rw [h] at hp
  simpa [bits] using hp.trans_le hq

lemma pack_first_diff (u v : List Bool) (p q z : ℕ)
    (h : (pack (false :: u)).length = (pack (true :: v)).length) :
    bits p (pack (false :: u)) < bits p (pack (true :: v)) ∧
    bits q (padded (false :: u) z) < bits q (padded (true :: v) z) := by
  constructor
  · apply bits_by_head
    simpa [pack] using h
  · apply bits_by_head
    have h' := congrArg (· + 1 + z) h
    rw [← padded_length, ← padded_length] at h'
    simpa [padded] using h'

lemma pack_same_length (u v : List Bool) (p q z : ℕ)
    (h : (pack u).length = (pack v).length) :
    bits p (pack u) < bits p (pack v) ↔ bits q (padded u z) < bits q (padded v z) := by
  induction u generalizing v p q z with
  | nil =>
    cases v with
    | nil => simp
    | cons bit v => cases bit <;> simp [pack] at h
  | cons bit u ih =>
    cases v with
    | nil => cases bit <;> simp [pack] at h
    | cons next v =>
      cases bit <;> cases next
      · have h' : (pack u).length = (pack v).length := by simpa [pack] using h
        simpa [pack, padded, bits, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          ih v (2*(2*p)+1) (2*q) (z+1) h'
      · obtain ⟨h₁,h₂⟩ := pack_first_diff u v p q z h
        exact iff_of_true h₁ h₂
      · obtain ⟨h₁,h₂⟩ := pack_first_diff v u p q z h.symm
        exact iff_of_false (not_lt_of_gt h₁) (not_lt_of_gt h₂)
      · have h' : (pack u).length = (pack v).length := by simpa [pack] using h
        simpa [pack, padded, bits] using ih v (2*p+1) (2*q+1) z h'

lemma pack_order (u v : List Bool) :
    bits 1 (pack u) < bits 1 (pack v) ↔ bits 1 (padded u 0) < bits 1 (padded v 0) := by
  rcases lt_trichotomy (pack u).length (pack v).length with h | h | h
  · exact iff_of_true (bits_by_length h) (bits_by_length (by simpa [padded_length] using h))
  · exact pack_same_length u v 1 1 0 h
  · exact iff_of_false (not_lt_of_gt (bits_by_length h))
      (not_lt_of_gt (bits_by_length (by simpa [padded_length] using h)))

lemma pack_append (u v : List Bool) : pack (u ++ v) = pack u ++ pack v := by
  induction u with
  | nil => rfl
  | cons bit u ih => cases bit <;> simp [pack, ih]

lemma bits_pack (u : List Bool) :
    bits 1 (pack (u.map Bool.not).reverse) = 2 * cN u + 1 := by
  induction u with
  | nil => rfl
  | cons bit u ih =>
    rw [List.map_cons, List.reverse_cons, pack_append, bits_append, ih]
    cases bit <;> simp [cN, pack, bits] <;> omega

def listing : ℕ → ℕ
  | 0 => 1
  | n+1 => bits 1 (padded ((w n).map Bool.not).reverse 0)

lemma listing_increasing : StrictMono listing := by
  apply strictMono_nat_of_lt_succ
  intro n
  cases n with
  | zero =>
    change bits 1 [] < bits 1 (padded ((w 0).map Bool.not).reverse 0)
    apply bits_by_length
    simp [w_zero, padded]
  | succ n =>
    apply (pack_order _ _).mp
    rw [bits_pack, bits_pack]
    have h := compressed_strictMono (Nat.lt_succ_self n)
    simpa only [compressed, Nat.succ_eq_add_one] using
      (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h (by decide : 0 < 2)) 1)

lemma digits_bits (u : List Bool) :
    Nat.digits 2 (bits 1 u) = u.reverse.map Bool.toNat ++ [1] := by
  induction u using List.reverseRecOn with
  | nil => decide
  | append_singleton u bit ih =>
    rw [bits_append]
    change Nat.digits 2 (2 * bits 1 u + bit.toNat) = _
    have hb : bit.toNat ≤ 1 := by cases bit <;> decide
    have hp : 0 < bits 1 u := (Nat.two_pow_pos u.length).trans_le (by simpa using (bits_bounds u 1).1)
    rw [Nat.digits_def' (by decide) (by omega), show (2 * bits 1 u + bit.toNat) % 2 =
      bit.toNat by omega, show (2 * bits 1 u + bit.toNat) / 2 = bits 1 u by omega, ih]
    simp

lemma digits_balanced_code (u : List Bool) :
    Nat.digits 2 (bits 1 (padded u 0)) =
      List.replicate (u.count false) 0 ++ 1 :: (u.reverse.map Bool.toNat ++ [1]) := by
  rw [digits_bits]
  simp [padded, List.append_assoc]

lemma takeZeros (z : ℕ) (u : List ℕ) :
    ( (List.replicate z 0 ++ 1 :: u).takeWhile (· == 0)).length = z := by
  induction z with
  | zero => simp
  | succ z ih => simp [List.replicate_succ, List.takeWhile]

lemma dropZeros (z : ℕ) (u : List ℕ) :
    (List.replicate z 0 ++ 1 :: u).dropWhile (· == 0) = 1 :: u := by
  induction z with
  | zero => simp
  | succ z ih => simp [List.replicate_succ, ih]

lemma countZeros_bits (u : List Bool) :
    (u.map Bool.toNat).count 0 = u.count false := by
  induction u with
  | nil => rfl
  | cons bit u ih => cases bit <;> simp [ih]

lemma zeros_split (l : List ℕ) (hl : ∀ d ∈ l, d < 2) :
    (∃ z, l = List.replicate z 0) ∨ ∃ z u, l = List.replicate z 0 ++ 1 :: u := by
  induction l with
  | nil => exact Or.inl ⟨0, rfl⟩
  | cons bit u ih =>
    have hb := hl bit (by simp)
    by_cases h : bit = 0
    · subst bit
      obtain ⟨z, hz⟩ | ⟨z, v, hz⟩ := ih (fun d hd => hl d (by simp [hd]))
      · exact Or.inl ⟨z+1, by simp [List.replicate_succ, ← hz]⟩
      · exact Or.inr ⟨z+1, v, by simp [List.replicate_succ, ← hz]⟩
    · have hb' : bit = 1 := by omega
      subst bit
      exact Or.inr ⟨0, u, rfl⟩

lemma bool_digits (l : List ℕ) (hl : ∀ d ∈ l, d < 2) :
    ((l.map (fun x => decide (x = 1))).map Bool.toNat) = l := by
  induction l with
  | nil => rfl
  | cons bit u ih =>
    have hb := hl bit (by simp)
    have hi := ih (fun d hd => hl d (by simp [hd]))
    interval_cases bit <;> simp [hi]

lemma isBalancedZeros_code (u : List Bool) : isBalancedZeros (bits 1 (padded u 0)) = true := by
  have hp : 1 ≤ bits 1 (padded u 0) := (Nat.two_pow_pos _).trans_le
    (by simpa using (bits_bounds (padded u 0) 1).1)
  simp only [isBalancedZeros, Bool.and_eq_true, decide_eq_true_eq]
  rw [digits_balanced_code, takeZeros, dropZeros]
  exact ⟨hp, by simp [List.count_append, countZeros_bits]⟩

lemma balanced_repr {k : ℕ} (hk : isBalancedZeros k = true) :
    k = 1 ∨ ∃ u : List Bool, k = bits 1 (padded u 0) := by
  simp only [isBalancedZeros, Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨hp, hz⟩ := hk
  have hn : Nat.digits 2 k ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  have hlast := Nat.getLast_digit_ne_zero 2 (by omega : k ≠ 0)
  have hlt := Nat.digits_lt_base (by decide : 1 < 2) (List.getLast_mem hn)
  have h1 : (Nat.digits 2 k).getLast hn = 1 := by omega
  let l := (Nat.digits 2 k).dropLast
  have hl : Nat.digits 2 k = l ++ [1] := by
    have h := List.dropLast_append_getLast hn
    rw [h1] at h
    exact h.symm
  have hall : ∀ d ∈ l, d < 2 := by
    intro d hd
    apply Nat.digits_lt_base (by decide : 1 < 2)
    rw [hl]
    exact List.mem_append_left _ hd
  have eval := Nat.ofDigits_digits 2 k
  obtain ⟨z, he⟩ | ⟨z, mid, he⟩ := zeros_split l hall
  · simp only [hl, he, takeZeros, dropZeros] at hz
    have h0 : z = 0 := by simpa using hz
    rw [hl, he, h0] at eval
    exact Or.inl (by simpa using eval.symm)
  · have hm : ∀ d ∈ mid, d < 2 := by
      intro d hd
      apply hall
      rw [he]
      simp [hd]
    let u := (mid.map (fun x => decide (x = 1))).reverse
    have hu : u.reverse.map Bool.toNat = mid := by
      simpa [u] using bool_digits mid hm
    have hh : Nat.digits 2 k = List.replicate z 0 ++ 1 :: (mid ++ [1]) := by
      simp [hl, he, List.append_assoc]
    rw [hh, takeZeros, dropZeros, ← hu] at hz
    have hc : z = u.count false := by simpa [List.count_append, countZeros_bits] using hz
    have hd : Nat.digits 2 k = Nat.digits 2 (bits 1 (padded u 0)) := by
      rw [hh, digits_balanced_code, hc, hu]
    refine Or.inr ⟨u, ?_⟩
    exact (Nat.ofDigits_digits 2 k).symm.trans
      ((congrArg (Nat.ofDigits 2) hd).trans (Nat.ofDigits_digits 2 _))

lemma listing_pos (n : ℕ) : 1 ≤ listing n :=
  listing_increasing.monotone (Nat.zero_le n)

lemma listing_balanced (n : ℕ) : isBalancedZeros (listing n) = true := by
  cases n with
  | zero => decide
  | succ n => exact isBalancedZeros_code _

lemma balanced_is_listing (k : ℕ) (hk : isBalancedZeros k = true) : ∃ i, listing i = k := by
  obtain rfl | ⟨u, rfl⟩ := balanced_repr hk
  · exact ⟨0, rfl⟩
  · refine ⟨P ((u.reverse).map Bool.not) + 1, ?_⟩
    simp only [listing, w_P, List.map_map]
    have h : (Bool.not ∘ Bool.not) = id := by funext bit; cases bit <;> rfl
    rw [h, List.map_id, List.reverse_reverse]

lemma listing_count (n : ℕ) :
    ((Finset.Icc 1 (listing n)).filter (fun j => isBalancedZeros j = true)).card = n + 1 := by
  have he :
      (Finset.Icc 1 (listing n)).filter (fun j => isBalancedZeros j = true) =
        (Finset.range (n+1)).image listing := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨-, hk⟩, hb⟩
      obtain ⟨i, rfl⟩ := balanced_is_listing k hb
      have hle := listing_increasing.le_iff_le.mp hk
      exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨listing_pos i, listing_increasing.monotone (by omega)⟩, listing_balanced i⟩
  rw [he, Finset.card_image_of_injective _ listing_increasing.injective, Finset.card_range]

lemma c_listing (n : ℕ) : c (n+1) = listing n := by
  have he : {k : ℕ | isBalancedZeros k = true ∧
      ((Finset.Icc 1 k).filter (fun j => isBalancedZeros j = true)).card = n+1} = {listing n} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hb, hc⟩
      obtain ⟨i, rfl⟩ := balanced_is_listing k hb
      rw [listing_count] at hc
      exact congrArg listing (Nat.add_right_cancel hc)
    · rintro rfl
      exact ⟨listing_balanced n, listing_count n⟩
  rw [c, he, csInf_singleton]

lemma d_code (u : List Bool) : d (bits 1 (padded u 0)) = bits 1 u.reverse := by
  have hd : (Nat.digits 2 (bits 1 (padded u 0))).reverse =
      Nat.digits 2 (bits 1 (u.reverse ++ [true])) ++ List.replicate (u.count false) 0 := by
    rw [digits_balanced_code, digits_bits]
    simp [List.reverse_append, List.append_assoc]
  rw [d, hd, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits, bits_append]
  simp only [bits, Bool.toNat_true]
  omega

end OMA.P_mo_468217

open OMA.S_mo_468217 OMA.P_mo_468217 in
theorem OMA.solution : type_of% @OMA.S_mo_468217.main := by
  intro n hn
  rw [a_rank n hn, c_listing (n+1)]
  change P ((w n).map Bool.not) = b (d (bits 1 (padded ((w n).map Bool.not).reverse 0))) - 1
  rw [d_code, List.reverse_reverse, b_heap, Nat.add_sub_cancel]

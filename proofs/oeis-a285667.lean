import OMAStatements.S_oeis_a285667
import Mathlib

/-!
# A285667: positions of 0 in the fixed point of 00 -> 001, 1 -> 010

The machinery for the 1s is that of the companion proof of A286058:
* **Tokens.** Cut the word after its leading 00 before every 1. The pieces are A = 10, B = 100
  and C = 1000. A pass followed by moving one 0 to the front acts on them as τ : A ↦ C, B ↦ CA,
  C ↦ CB.
* **Discrepancy.** `g(s) = |flat s| - λ² |s|` is bounded by 10.62 on all prefixes, through a
  quadratic form for the tribonacci recurrence and the digits [] / [C] of τ.
* **Bound for the 1s.** The n-th 1, `aOne n`, satisfies `|aOne n - λ² n| ≤ 11.1`.

**The 0s.** If the n-th 0 sits at position b and k 1s precede it, then b = n + k. The k-th 1
lies at or before b and the (k+1)-th after it, so `λ²(b - n) - 11.1 ≤ b ≤ λ²(b - n + 1) + 10.1`.
With z = λ²/(λ² - 1) = 1.41964…, this gives `|b - z n| ≤ 5.7`. That yields the limit and, for
n ≥ 6, the band. a(1), …, a(5) = 1, 2, 4, 6, 7 are computed.
-/

namespace OMA.P285667

open OMA.S_oeis_a285667 Filter Topology

/-! ### One pass -/

lemma scan_mono : ∀ (u t : List Bool), scan u <+: scan (u ++ t)
  | [], _ => List.nil_prefix
  | [false], t => by
      rcases t with _ | ⟨b, t⟩
      · exact List.prefix_refl _
      · cases b
        · exact ⟨[false, true] ++ scan t, rfl⟩
        · exact ⟨scan (true :: t), rfl⟩
  | false :: false :: l, t => by
      obtain ⟨r, hr⟩ := scan_mono l t
      exact ⟨r, by
        show false :: false :: true :: (scan l ++ r) = false :: false :: true :: scan (l ++ t)
        rw [hr]⟩
  | false :: true :: l, t => by
      obtain ⟨r, hr⟩ := scan_mono (true :: l) t
      exact ⟨r, by
        show false :: (scan (true :: l) ++ r) = false :: scan ((true :: l) ++ t)
        rw [hr]⟩
  | true :: l, t => by
      obtain ⟨r, hr⟩ := scan_mono l t
      exact ⟨r, by
        show false :: true :: false :: (scan l ++ r) = false :: true :: false :: scan (l ++ t)
        rw [hr]⟩

lemma scan_length : ∀ u : List Bool, u.length ≤ (scan u).length
  | [] => le_rfl
  | [false] => le_rfl
  | false :: false :: l => by
      have := scan_length l
      show l.length + 1 + 1 ≤ (scan l).length + 1 + 1 + 1
      omega
  | false :: true :: l => by
      have := scan_length (true :: l)
      show (true :: l).length + 1 ≤ (scan (true :: l)).length + 1
      omega
  | true :: l => by
      have := scan_length l
      show l.length + 1 ≤ (scan l).length + 1 + 1 + 1
      omega

lemma word_head (n : ℕ) : ∃ l, word n = false :: false :: l := by
  induction n with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨true :: scan l, by show scan (word n) = _; rw [hl]; rfl⟩

lemma word_length (n : ℕ) : n + 2 ≤ (word n).length := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨l, hl⟩ := word_head n
    have h1 := scan_length l
    have h2 : (word (n + 1)).length = (scan l).length + 3 := by
      show (scan (word n)).length = _
      rw [hl]; rfl
    have h3 : (word n).length = l.length + 2 := by rw [hl]; rfl
    omega

/-! ### Tokens -/

/-- The tokens A = 10, B = 100, C = 1000 (codes 0, 1, 2). -/
def tok : ℕ → List Bool
  | 0 => [true, false]
  | 1 => [true, false, false]
  | _ => [true, false, false, false]

/-- The pass over a token that is followed by a 1 or by nothing. -/
def img : ℕ → List Bool
  | 0 => [false, true, false, false]
  | 1 => [false, true, false, false, false, true]
  | _ => [false, true, false, false, false, true, false]

/-- The token morphism τ : A ↦ C, B ↦ CA, C ↦ CB. -/
def tauT : ℕ → List ℕ
  | 0 => [2]
  | 1 => [2, 0]
  | _ => [2, 1]

def flat (s : List ℕ) : List Bool := s.flatMap tok

def tau (s : List ℕ) : List ℕ := s.flatMap tauT

lemma flat_cons (k : ℕ) (s : List ℕ) : flat (k :: s) = tok k ++ flat s := by
  simp [flat]

lemma flat_append (u v : List ℕ) : flat (u ++ v) = flat u ++ flat v := by
  simp [flat]

lemma tau_cons (k : ℕ) (s : List ℕ) : tau (k :: s) = tauT k ++ tau s := by
  simp [tau]

lemma tau_append (u v : List ℕ) : tau (u ++ v) = tau u ++ tau v := by
  simp [tau]

lemma tau_single (k : ℕ) : tau [k] = tauT k := by
  simp [tau]

lemma flat_head (s : List ℕ) : flat s = [] ∨ ∃ y, flat s = true :: y := by
  rcases s with _ | ⟨k, s⟩
  · left; rfl
  · right
    rw [flat_cons]
    rcases k with _ | _ | k
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

lemma scan_tok (k : ℕ) (y : List Bool) (hy : y = [] ∨ ∃ y', y = true :: y') :
    scan (tok k ++ y) = img k ++ scan y := by
  rcases hy with rfl | ⟨y', rfl⟩
  · rcases k with _ | _ | k <;> rfl
  · rcases k with _ | _ | k <;> rfl

lemma scan_flat (s : List ℕ) : scan (flat s) = s.flatMap img := by
  induction s with
  | nil => rfl
  | cons k s ih => rw [flat_cons, scan_tok k _ (flat_head s), ih, List.flatMap_cons]

lemma img_shift (k : ℕ) : img k ++ [false] = false :: flat (tauT k) := by
  rcases k with _ | _ | k <;> rfl

lemma shift (s : List ℕ) : s.flatMap img ++ [false] = false :: flat (tau s) := by
  induction s with
  | nil => rfl
  | cons k s ih =>
    rw [List.flatMap_cons, List.append_assoc, ih, tau_cons, flat_append,
      show img k ++ false :: flat (tau s) = (img k ++ [false]) ++ flat (tau s) by simp,
      img_shift]
    rfl

lemma tok_count (k : ℕ) : (tok k).count true = 1 := by
  rcases k with _ | _ | k <;> rfl

lemma count_flat (s : List ℕ) : (flat s).count true = s.length := by
  induction s with
  | nil => rfl
  | cons k s ih => rw [flat_cons, List.count_append, tok_count, ih, List.length_cons]; omega

lemma tok_length_pos (k : ℕ) : 1 ≤ (tok k).length := by
  rcases k with _ | _ | k <;> simp [tok]

lemma flat_length_ge (s : List ℕ) : s.length ≤ (flat s).length := by
  induction s with
  | nil => simp [flat]
  | cons k s ih =>
    rw [flat_cons, List.length_append, List.length_cons]
    have := tok_length_pos k
    omega

lemma tau_length_ge (s : List ℕ) : s.length ≤ (tau s).length := by
  induction s with
  | nil => simp [tau]
  | cons k s ih =>
    rw [tau_cons, List.length_append, List.length_cons]
    have : 1 ≤ (tauT k).length := by rcases k with _ | _ | k <;> simp [tauT]
    omega

lemma tauIter_append (n : ℕ) (u v : List ℕ) : tau^[n] (u ++ v) = tau^[n] u ++ tau^[n] v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, tau_append, ih]

/-! ### The iterates -/

/-- R k: the tokens A τ(A) … τ^(k-1)(A). -/
def R : ℕ → List ℕ
  | 0 => []
  | k + 1 => 0 :: tau (R k)

/-- V k: 00 followed by the word of the tokens R k. -/
def V (k : ℕ) : List Bool := false :: false :: flat (R k)

lemma V_succ (k : ℕ) : scan (V k) ++ [false] = V (k + 1) := by
  show (false :: false :: true :: scan (flat (R k))) ++ [false] =
    false :: false :: flat (0 :: tau (R k))
  rw [scan_flat, flat_cons]
  show false :: false :: true :: ((R k).flatMap img ++ [false]) =
    false :: false :: (tok 0 ++ flat (tau (R k)))
  rw [shift]
  rfl

lemma word_prefix_V (k : ℕ) : word k <+: V k := by
  induction k with
  | zero => exact List.prefix_refl _
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    show scan (word k) <+: V (k + 1)
    rw [← V_succ, ← ht]
    exact (scan_mono _ t).trans (List.prefix_append _ _)

lemma R_succ' (k : ℕ) : R (k + 1) = R k ++ tau^[k] [0] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    calc R (k + 1 + 1) = 0 :: tau (R k ++ tau^[k] [0]) := by rw [← ih]; rfl
      _ = (0 :: tau (R k)) ++ tau^[k + 1] [0] := by
        rw [tau_append, Function.iterate_succ_apply' tau k, List.cons_append]
      _ = R (k + 1) ++ tau^[k + 1] [0] := rfl

lemma V_prefix_succ (k : ℕ) : V k <+: V (k + 1) := by
  refine ⟨flat (tau^[k] [0]), ?_⟩
  simp only [V, R_succ', flat_append, List.cons_append]

lemma V_prefix {k k' : ℕ} (h : k ≤ k') : V k <+: V k' := by
  induction k', h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ k' _ ih => exact ih.trans (V_prefix_succ k')

lemma R_length (k : ℕ) : k ≤ (R k).length := by
  induction k with
  | zero => simp [R]
  | succ k ih =>
    have := tau_length_ge (R k)
    show k + 1 ≤ (tau (R k)).length + 1
    omega

lemma getD_prefix {l₁ l₂ : List Bool} (h : l₁ <+: l₂) {i : ℕ} (hi : i < l₁.length) :
    l₁.getD i false = l₂.getD i false := by
  obtain ⟨s, rfl⟩ := h
  rw [List.getD_append _ _ _ _ hi]

lemma W_eq (k i : ℕ) (hi : i < (V k).length) : W i = (V k).getD i false := by
  have hl : i < (word (i + 1)).length := by have := word_length (i + 1); omega
  have hp := word_prefix_V (i + 1)
  have hl' : i < (V (i + 1)).length := lt_of_lt_of_le hl hp.length_le
  unfold W
  rw [getD_prefix hp hl]
  rcases le_total (i + 1) k with h | h
  · exact getD_prefix (V_prefix h) hl'
  · exact (getD_prefix (V_prefix h) hi).symm

lemma count_W (k N : ℕ) (hN : N ≤ (V k).length) :
    Nat.count (fun i => W i = true) N = ((V k).take N).count true := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hN' : N < (V k).length := by omega
    rw [Nat.count_succ, ih (by omega), List.take_add_one, List.count_append,
      W_eq k N hN', List.getElem?_eq_getElem hN', List.getD_eq_getElem _ _ hN']
    cases (V k)[N] <;> simp

lemma nth_eq (k j : ℕ) (hj : j < (R k).length) :
    Nat.nth (fun i => W i = true) j = 2 + (flat ((R k).take j)).length := by
  obtain ⟨y, rest, hyr⟩ : ∃ y rest, (R k).drop j = y :: rest := by
    rcases h : (R k).drop j with _ | ⟨y, rest⟩
    · rw [List.drop_eq_nil_iff] at h; omega
    · exact ⟨y, rest, rfl⟩
  have hsplit : V k = (false :: false :: flat ((R k).take j)) ++ (tok y ++ flat rest) := by
    rw [← flat_cons, ← hyr]
    simp only [V, List.cons_append, ← flat_append, List.take_append_drop]
  have hfirst : (false :: false :: flat ((R k).take j)).length =
      2 + (flat ((R k).take j)).length := by
    simp only [List.length_cons]; omega
  have hlen : 2 + (flat ((R k).take j)).length < (V k).length := by
    rw [hsplit, List.length_append, hfirst, List.length_append]
    have := tok_length_pos y
    omega
  have hWp : W (2 + (flat ((R k).take j)).length) = true := by
    rw [W_eq k _ hlen, hsplit, List.getD_append_right _ _ _ _ (by rw [hfirst]), hfirst,
      Nat.sub_self]
    rcases y with _ | _ | y <;> rfl
  have hcount : Nat.count (fun i => W i = true) (2 + (flat ((R k).take j)).length) = j := by
    rw [count_W k _ hlen.le, hsplit, List.take_left' hfirst, List.count_cons, List.count_cons,
      count_flat, List.length_take, min_eq_left hj.le]
    simp
  conv_lhs => rw [← hcount]
  exact Nat.nth_count (p := fun i => W i = true) hWp

/-- The position, counted from 1, of the n-th 1 of the word (A286058). -/
noncomputable def aOne (n : ℕ) : ℕ := Nat.nth (fun i => W i = true) (n - 1) + 1

lemma aOne_eq (n k : ℕ) (_hn : 1 ≤ n) (hk : n - 1 < (R k).length) :
    aOne n = 3 + (flat ((R k).take (n - 1))).length := by
  unfold aOne
  rw [nth_eq k (n - 1) hk]
  omega

/-! ### The tribonacci root -/

lemma lam_exists : ∃ x : ℝ, 1.839286 ≤ x ∧ x ≤ 1.839287 ∧ x ^ 3 - x ^ 2 - x - 1 = 0 := by
  have hc : ContinuousOn (fun x : ℝ => x ^ 3 - x ^ 2 - x - 1) (Set.Icc 1.839286 1.839287) := by
    fun_prop
  have h := intermediate_value_Icc (show (1.839286 : ℝ) ≤ 1.839287 by norm_num) hc
  have h0 : (0 : ℝ) ∈ Set.Icc ((fun x : ℝ => x ^ 3 - x ^ 2 - x - 1) 1.839286)
      ((fun x : ℝ => x ^ 3 - x ^ 2 - x - 1) 1.839287) := by
    constructor <;> norm_num
  obtain ⟨x, ⟨hx1, hx2⟩, hx⟩ := h h0
  exact ⟨x, hx1, hx2, hx⟩

/-- The tribonacci root 1.83928…, the growth rate of the token morphism. -/
noncomputable def lam : ℝ := Classical.choose lam_exists

lemma lam_spec : 1.839286 ≤ lam ∧ lam ≤ 1.839287 ∧ lam ^ 3 - lam ^ 2 - lam - 1 = 0 :=
  Classical.choose_spec lam_exists

/-- The limit, λ² = 3.38297… -/
noncomputable def mm : ℝ := lam ^ 2

lemma mm_bounds : 3.382 ≤ mm ∧ mm ≤ 3.383 := by
  obtain ⟨h1, h2, -⟩ := lam_spec
  unfold mm
  constructor <;> nlinarith

/-! ### Discrepancy -/

/-- The discrepancy of a list of tokens. -/
noncomputable def g (s : List ℕ) : ℝ := ((flat s).length : ℝ) - mm * s.length

lemma g_append (u v : List ℕ) : g (u ++ v) = g u + g v := by
  simp only [g, flat_append, List.length_append]
  push_cast
  ring

lemma g_nil : g [] = 0 := by simp [g, flat]

/-- `G x j = g (τʲ [x])`. -/
noncomputable def G (x j : ℕ) : ℝ := g (tau^[j] [x])

lemma G_zero (x : ℕ) : G x 0 = (tok x).length - mm := by
  simp [G, g, flat]

lemma G0_succ (j : ℕ) : G 0 (j + 1) = G 2 j := by
  unfold G
  rw [Function.iterate_succ_apply, tau_single]
  rfl

lemma G1_succ (j : ℕ) : G 1 (j + 1) = G 2 j + G 0 j := by
  unfold G
  rw [Function.iterate_succ_apply, tau_single, show tauT 1 = [2] ++ [0] from rfl,
    tauIter_append, g_append]

lemma G2_succ (j : ℕ) : G 2 (j + 1) = G 2 j + G 1 j := by
  unfold G
  rw [Function.iterate_succ_apply, tau_single, show tauT 2 = [2] ++ [1] from rfl,
    tauIter_append, g_append]

lemma G2_rec (j : ℕ) : G 2 (j + 3) = G 2 (j + 2) + G 2 (j + 1) + G 2 j := by
  rw [show j + 3 = (j + 2) + 1 from rfl, G2_succ (j + 2), show j + 2 = (j + 1) + 1 from rfl,
    G1_succ (j + 1), G0_succ j]
  ring

lemma G2_0 : G 2 0 = 4 - mm := by rw [G_zero]; norm_num [tok]

lemma G2_1 : G 2 1 = 7 - 2 * mm := by
  rw [G2_succ, G2_0, G_zero]; norm_num [tok]; ring

lemma G2_2 : G 2 2 = 13 - 4 * mm := by
  rw [G2_succ, G2_1, G1_succ, G2_0, G_zero]; norm_num [tok]; ring

/-- `p = λ - 1` and `q = λ² - λ - 1 = 1/λ`. -/
noncomputable def pp : ℝ := lam - 1
noncomputable def qq : ℝ := lam ^ 2 - lam - 1

/-- The λ-component of `G 2`, which vanishes. -/
noncomputable def hh (j : ℕ) : ℝ := G 2 (j + 2) + pp * G 2 (j + 1) + qq * G 2 j

lemma hh_succ (j : ℕ) : hh (j + 1) = lam * hh j := by
  have hE := lam_spec.2.2
  unfold hh pp qq
  rw [show j + 1 + 2 = j + 3 from rfl, show j + 1 + 1 = j + 2 from rfl, G2_rec]
  linear_combination (-G 2 j) * hE

lemma hh_zero : hh 0 = 0 := by
  have hE := lam_spec.2.2
  unfold hh pp qq
  rw [show (0 : ℕ) + 2 = 2 from rfl, show (0 : ℕ) + 1 = 1 from rfl, G2_2, G2_1, G2_0]
  unfold mm
  linear_combination (-lam - 2) * hE

lemma hh_eq (j : ℕ) : hh j = 0 := by
  induction j with
  | zero => exact hh_zero
  | succ j ih => rw [hh_succ, ih, mul_zero]

lemma G2_rec2 (j : ℕ) : G 2 (j + 2) = -pp * G 2 (j + 1) - qq * G 2 j := by
  have := hh_eq j
  unfold hh at this
  linarith

/-- The quadratic form, which scales by `q = 1/λ`. -/
noncomputable def QF (j : ℕ) : ℝ :=
  G 2 (j + 1) ^ 2 + pp * G 2 (j + 1) * G 2 j + qq * G 2 j ^ 2

lemma QF_succ (j : ℕ) : QF (j + 1) = qq * QF j := by
  unfold QF
  rw [show j + 1 + 1 = j + 2 from rfl, G2_rec2]
  ring

lemma QF_eq (j : ℕ) : QF j = qq ^ j * QF 0 := by
  induction j with
  | zero => simp
  | succ j ih => rw [QF_succ, ih, pow_succ]; ring

lemma QF_zero : QF 0 = lam ^ 2 - 3 := by
  have hE := lam_spec.2.2
  unfold QF pp qq
  rw [show (0 : ℕ) + 1 = 1 from rfl, G2_1, G2_0]
  unfold mm
  linear_combination (lam ^ 3 + 2 * lam ^ 2 - 4 * lam - 8) * hE

lemma qq_bounds : 0 ≤ qq ∧ qq ≤ 0.7374 ^ 2 := by
  obtain ⟨h1, h2, -⟩ := lam_spec
  unfold qq
  constructor <;> nlinarith

lemma G2_bound (j : ℕ) : |G 2 j| ≤ 1.025 * 0.7374 ^ j := by
  obtain ⟨h1, h2, -⟩ := lam_spec
  obtain ⟨hq0, hq1⟩ := qq_bounds
  have hd : 0.3675 ≤ qq - pp ^ 2 / 4 := by unfold qq pp; nlinarith
  have hsq : 0 ≤ (G 2 (j + 1) + pp / 2 * G 2 j) ^ 2 := sq_nonneg _
  have hQ : (qq - pp ^ 2 / 4) * G 2 j ^ 2 ≤ QF j := by
    unfold QF; nlinarith
  have hQ0 : QF 0 ≤ 0.383 := by rw [QF_zero]; nlinarith
  have hpow : qq ^ j ≤ (0.7374 ^ 2) ^ j := pow_le_pow_left₀ hq0 hq1 j
  have hqj : 0 ≤ qq ^ j := pow_nonneg hq0 j
  have hQj : QF j ≤ (0.7374 ^ 2) ^ j * 0.383 := by
    rw [QF_eq]
    have h0 : 0 ≤ QF 0 := by
      have := QF_zero; have : (0 : ℝ) ≤ lam ^ 2 - 3 := by nlinarith
      linarith
    calc qq ^ j * QF 0 ≤ (0.7374 ^ 2) ^ j * QF 0 := mul_le_mul_of_nonneg_right hpow h0
      _ ≤ (0.7374 ^ 2) ^ j * 0.383 := mul_le_mul_of_nonneg_left hQ0 (by positivity)
  have hG : G 2 j ^ 2 ≤ (1.025 * 0.7374 ^ j) ^ 2 := by
    have hg0 : 0 ≤ G 2 j ^ 2 := sq_nonneg _
    have hr : (1.025 * 0.7374 ^ j : ℝ) ^ 2 = 1.050625 * (0.7374 ^ 2) ^ j := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j 2]; norm_num
    rw [hr]
    have hpos : (0 : ℝ) ≤ (0.7374 ^ 2) ^ j := by positivity
    nlinarith
  exact abs_le_of_sq_le_sq hG (by positivity)

/-! ### Prefixes -/

lemma prefix_append_cases {p U V : List ℕ} (h : p <+: U ++ V) :
    p <+: U ∨ ∃ p', p = U ++ p' ∧ p' <+: V := by
  rcases List.prefix_or_prefix_of_prefix h (List.prefix_append U V) with h1 | h1
  · exact Or.inl h1
  · obtain ⟨p', rfl⟩ := h1
    exact Or.inr ⟨p', rfl, (List.prefix_append_right_inj U).1 h⟩

lemma tok_g_bound (x : ℕ) : |((tok x).length : ℝ) - mm| ≤ 1.4 := by
  obtain ⟨h1, h2⟩ := mm_bounds
  rw [abs_le]
  rcases x with _ | _ | x <;> norm_num [tok] <;> constructor <;> linarith

lemma step_ineq (j : ℕ) (B : ℝ) (hB : B ≤ 1.4 + 3.91 - 3.91 * 0.7374 ^ j) :
    1.025 * 0.7374 ^ j + B ≤ 1.4 + 3.91 - 3.91 * 0.7374 ^ (j + 1) := by
  have : (0 : ℝ) ≤ 0.7374 ^ j := by positivity
  rw [pow_succ]
  nlinarith

lemma pre_bound (j : ℕ) : ∀ (x : ℕ) (p : List ℕ), p <+: tau^[j] [x] →
    |g p| ≤ 1.4 + 3.91 - 3.91 * 0.7374 ^ j := by
  induction j with
  | zero =>
    intro x p hp
    obtain ⟨t, ht⟩ := hp
    rcases List.append_eq_singleton_iff.1 ht with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rw [g_nil]; norm_num
    · have := tok_g_bound x
      simp only [g, flat, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.length_singleton, Nat.cast_one, mul_one] at this ⊢
      norm_num
      linarith
  | succ j ih =>
    intro x p hp
    rw [Function.iterate_succ_apply, tau_single] at hp
    have hmono : (1.4 : ℝ) + 3.91 - 3.91 * 0.7374 ^ j ≤ 1.4 + 3.91 - 3.91 * 0.7374 ^ (j + 1) := by
      have : (0 : ℝ) ≤ 0.7374 ^ j := by positivity
      rw [pow_succ]; nlinarith
    have two : ∀ y, p <+: tau^[j] ([2] ++ [y]) → |g p| ≤ 1.4 + 3.91 - 3.91 * 0.7374 ^ (j + 1) := by
      intro y hy
      rw [tauIter_append] at hy
      rcases prefix_append_cases hy with h1 | ⟨p', rfl, h2⟩
      · exact (ih 2 p h1).trans hmono
      · rw [g_append]
        have hC := G2_bound j
        have hp' := ih y p' h2
        unfold G at hC
        calc |g (tau^[j] [2]) + g p'| ≤ |g (tau^[j] [2])| + |g p'| := abs_add_le _ _
          _ ≤ 1.025 * 0.7374 ^ j + (1.4 + 3.91 - 3.91 * 0.7374 ^ j) := add_le_add hC hp'
          _ ≤ _ := step_ineq j _ le_rfl
    rcases x with _ | _ | x
    · exact (ih 2 p hp).trans hmono
    · exact two 0 hp
    · exact two 1 hp

lemma R_bound (k : ℕ) : |g (R (k + 1))| ≤ 1.4 + 3.91 - 3.91 * 0.7374 ^ k := by
  induction k with
  | zero =>
    have := tok_g_bound 0
    simp only [R, tau, List.flatMap_nil, g, flat, List.flatMap_cons, List.append_nil,
      List.length_singleton, Nat.cast_one, mul_one] at this ⊢
    norm_num
    linarith
  | succ k ih =>
    rw [R_succ' (k + 1), g_append]
    have h0 : g (tau^[k + 1] [0]) = G 2 k := by rw [← G0_succ]; rfl
    rw [h0]
    calc |g (R (k + 1)) + G 2 k| ≤ |g (R (k + 1))| + |G 2 k| := abs_add_le _ _
      _ ≤ (1.4 + 3.91 - 3.91 * 0.7374 ^ k) + 1.025 * 0.7374 ^ k := add_le_add ih (G2_bound k)
      _ ≤ _ := by rw [add_comm]; exact step_ineq k _ le_rfl

lemma R_bound' (k : ℕ) : |g (R k)| ≤ 5.31 := by
  rcases k with _ | k
  · rw [show R 0 = [] from rfl, g_nil]; norm_num
  · have := R_bound k
    have : (0 : ℝ) ≤ 0.7374 ^ k := by positivity
    linarith

lemma pre_bound' (j x : ℕ) (p : List ℕ) (hp : p <+: tau^[j] [x]) : |g p| ≤ 5.31 := by
  have := pre_bound j x p hp
  have : (0 : ℝ) ≤ 0.7374 ^ j := by positivity
  linarith

lemma R_pre_bound (k : ℕ) : ∀ p, p <+: R k → |g p| ≤ 10.62 := by
  induction k with
  | zero =>
    intro p hp
    rw [show R 0 = [] from rfl, List.prefix_nil] at hp
    subst hp
    rw [g_nil]; norm_num
  | succ k ih =>
    intro p hp
    rw [R_succ'] at hp
    rcases prefix_append_cases hp with h1 | ⟨p', rfl, h2⟩
    · exact ih p h1
    · rw [g_append]
      calc |g (R k) + g p'| ≤ |g (R k)| + |g p'| := abs_add_le _ _
        _ ≤ 5.31 + 5.31 := add_le_add (R_bound' k) (pre_bound' k 0 p' h2)
        _ = 10.62 := by norm_num

/-! ### The conjecture -/

lemma key (n : ℕ) (hn : 1 ≤ n) : |(aOne n : ℝ) - mm * n| ≤ 11.1 := by
  have hk : n - 1 < (R n).length := by have := R_length n; omega
  rw [aOne_eq n n hn hk]
  have hb := R_pre_bound n _ (List.take_prefix (n - 1) (R n))
  have hlen : ((R n).take (n - 1)).length = n - 1 := by
    rw [List.length_take]; omega
  have he : (((3 + (flat ((R n).take (n - 1))).length : ℕ) : ℝ) - mm * n) =
      3 - mm + g ((R n).take (n - 1)) := by
    simp only [g, hlen]
    rw [Nat.cast_sub hn]
    push_cast
    ring
  rw [he]
  obtain ⟨h1, h2⟩ := mm_bounds
  have h3 : |3 - mm| ≤ 0.39 := by rw [abs_le]; constructor <;> linarith
  calc |3 - mm + g ((R n).take (n - 1))| ≤ |3 - mm| + |g ((R n).take (n - 1))| := abs_add_le _ _
    _ ≤ 0.39 + 10.62 := add_le_add h3 hb
    _ ≤ 11.1 := by norm_num


/-! ### The 0s -/

lemma split (k j : ℕ) (hj : j < (R k).length) :
    ∃ y rest, V k = (false :: false :: flat ((R k).take j)) ++ (tok y ++ flat rest) := by
  obtain ⟨y, rest, hyr⟩ : ∃ y rest, (R k).drop j = y :: rest := by
    rcases h : (R k).drop j with _ | ⟨y, rest⟩
    · rw [List.drop_eq_nil_iff] at h; omega
    · exact ⟨y, rest, rfl⟩
  refine ⟨y, rest, ?_⟩
  rw [← flat_cons, ← hyr]
  simp only [V, List.cons_append, ← flat_append, List.take_append_drop]

lemma tok_length_two (y : ℕ) : 2 ≤ (tok y).length := by
  rcases y with _ | _ | y <;> simp [tok]

lemma W_at_one (k j : ℕ) (hj : j < (R k).length) :
    W (2 + (flat ((R k).take j)).length) = true := by
  obtain ⟨y, rest, hs⟩ := split k j hj
  have hfirst : (false :: false :: flat ((R k).take j)).length =
      2 + (flat ((R k).take j)).length := by
    simp only [List.length_cons]; omega
  have hlen : 2 + (flat ((R k).take j)).length < (V k).length := by
    rw [hs, List.length_append, hfirst, List.length_append]
    have := tok_length_two y
    omega
  rw [W_eq k _ hlen, hs, List.getD_append_right _ _ _ _ (by rw [hfirst]), hfirst, Nat.sub_self]
  rcases y with _ | _ | y <;> rfl

lemma W_after_one (k j : ℕ) (hj : j < (R k).length) :
    W (3 + (flat ((R k).take j)).length) = false := by
  obtain ⟨y, rest, hs⟩ := split k j hj
  have hfirst : (false :: false :: flat ((R k).take j)).length =
      2 + (flat ((R k).take j)).length := by
    simp only [List.length_cons]; omega
  have hlen : 3 + (flat ((R k).take j)).length < (V k).length := by
    rw [hs, List.length_append, hfirst, List.length_append]
    have := tok_length_two y
    omega
  rw [W_eq k _ hlen, hs, List.getD_append_right _ _ _ _ (by rw [hfirst]; omega), hfirst,
    show 3 + (flat ((R k).take j)).length - (2 + (flat ((R k).take j)).length) = 1 by omega]
  rcases y with _ | _ | y <;> rfl

lemma zeros_infinite : (Set.ofPred (fun i => W i = false)).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  have hk : B + 1 < (R (B + 2)).length := by have := R_length (B + 2); omega
  have hmem : 3 + (flat ((R (B + 2)).take (B + 1))).length ∈
      Set.ofPred (fun i => W i = false) := W_after_one (B + 2) (B + 1) hk
  have h1 := hB hmem
  have h2 := flat_length_ge ((R (B + 2)).take (B + 1))
  rw [List.length_take, min_eq_left hk.le] at h2
  omega

lemma count_tf (N : ℕ) :
    Nat.count (fun i => W i = true) N + Nat.count (fun i => W i = false) N = N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.count_succ, Nat.count_succ]
    cases h : W N <;> simp <;> omega

lemma zero_bound (n : ℕ) (hn : 1 ≤ n) : |(a n : ℝ) - mm / (mm - 1) * n| ≤ 5.7 := by
  have hqW : W (Nat.nth (fun i => W i = false) (n - 1)) = false :=
    Nat.nth_mem_of_infinite zeros_infinite (n - 1)
  have hqc : Nat.count (fun i => W i = false) (Nat.nth (fun i => W i = false) (n - 1)) = n - 1 :=
    Nat.count_nth_of_infinite zeros_infinite (n - 1)
  set q := Nat.nth (fun i => W i = false) (n - 1) with hq
  have hc0 : Nat.count (fun i => W i = false) (q + 1) = n := by
    rw [Nat.count_succ, hqc]; simp [hqW]; omega
  set k := Nat.count (fun i => W i = true) (q + 1) with hk
  have hsum : k + n = q + 1 := by
    have := count_tf (q + 1); rw [hc0] at this; exact this
  have ha : a n = q + 1 := rfl
  have hlow : mm * k - 11.1 ≤ ((q + 1 : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0]
      have : (0 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      push_cast at this ⊢
      linarith
    · have hlt : Nat.nth (fun i => W i = true) (k - 1) < q + 1 :=
        Nat.nth_lt_of_lt_count (by omega)
      have hk1 := key k hpos
      have h1 : aOne k ≤ q + 1 := by unfold aOne; omega
      have h2 : (aOne k : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast h1
      rw [abs_le] at hk1
      linarith [hk1.1]
  have hup : ((q + 1 : ℕ) : ℝ) ≤ mm * ((k : ℝ) + 1) + 10.1 := by
    have hex : ∃ i, (fun i => W i = true) i ∧ q + 1 ≤ i := by
      have hj : q + 1 < (R (q + 2)).length := by have := R_length (q + 2); omega
      refine ⟨_, W_at_one (q + 2) (q + 1) hj, ?_⟩
      have h2 := flat_length_ge ((R (q + 2)).take (q + 1))
      rw [List.length_take, min_eq_left hj.le] at h2
      omega
    have hle : q + 1 ≤ Nat.nth (fun i => W i = true) k := Nat.le_nth_count' hex
    have hk1 := key (k + 1) (by omega)
    have h3 : aOne (k + 1) = Nat.nth (fun i => W i = true) k + 1 := by
      unfold aOne; simp
    have h4 : q + 1 + 1 ≤ aOne (k + 1) := by rw [h3]; omega
    have h5 : ((q + 1 : ℕ) : ℝ) + 1 ≤ (aOne (k + 1) : ℝ) := by exact_mod_cast h4
    rw [abs_le] at hk1
    push_cast at hk1 h5 ⊢
    linarith [hk1.2]
  have hsumR : (k : ℝ) = ((q + 1 : ℕ) : ℝ) - n := by
    have : ((k + n : ℕ) : ℝ) = ((q + 1 : ℕ) : ℝ) := by rw [hsum]
    push_cast at this ⊢
    linarith
  rw [ha]
  obtain ⟨hm1, hm2⟩ := mm_bounds
  have hpos : 0 < mm - 1 := by linarith
  set b : ℝ := ((q + 1 : ℕ) : ℝ) with hb
  rw [hsumR] at hlow hup
  have hX : (mm - 1) * (b - mm / (mm - 1) * n) = (mm - 1) * b - mm * n := by
    field_simp
  have hXu : (mm - 1) * (b - mm / (mm - 1) * n) ≤ 11.1 := by rw [hX]; nlinarith
  have hXl : -mm - 10.1 ≤ (mm - 1) * (b - mm / (mm - 1) * n) := by rw [hX]; nlinarith
  rw [abs_le]
  constructor
  · by_contra hc
    push Not at hc
    nlinarith
  · by_contra hc
    push Not at hc
    nlinarith

lemma nth0 (i c : ℕ) (hW : W i = false) (hc : Nat.count (fun i => W i = false) i = c) :
    Nat.nth (fun i => W i = false) c = i := by
  have := Nat.nth_count (p := fun i => W i = false) hW
  rwa [hc] at this

lemma a_small : a 1 = 1 ∧ a 2 = 2 ∧ a 3 = 4 ∧ a 4 = 6 ∧ a 5 = 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> unfold a
  · rw [show 1 - 1 = 0 from rfl, nth0 0 0 (by decide) (by decide)]
  · rw [show 2 - 1 = 1 from rfl, nth0 1 1 (by decide) (by decide)]
  · rw [show 3 - 1 = 2 from rfl, nth0 3 2 (by decide) (by decide)]
  · rw [show 4 - 1 = 3 from rfl, nth0 5 3 (by decide) (by decide)]
  · rw [show 5 - 1 = 4 from rfl, nth0 6 4 (by decide) (by decide)]

theorem main' : ∃ m : ℝ, (1.41 ≤ m ∧ m < 1.42) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 m) ∧
    ∀ n : ℕ, 1 ≤ n → -1 < (a n : ℝ) / n - m ∧ (a n : ℝ) / n - m < 1 := by
  obtain ⟨hm1, hm2⟩ := mm_bounds
  have hpos : 0 < mm - 1 := by linarith
  have hz1 : 1.41 ≤ mm / (mm - 1) := by rw [le_div_iff₀ hpos]; linarith
  have hz2 : mm / (mm - 1) < 1.42 := by rw [div_lt_iff₀ hpos]; linarith
  have hdiv : ∀ n : ℕ, 1 ≤ n → |(a n : ℝ) / n - mm / (mm - 1)| ≤ 5.7 / n := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [show (a n : ℝ) / n - mm / (mm - 1) = ((a n : ℝ) - mm / (mm - 1) * n) / n by
      field_simp, abs_div, abs_of_pos hn']
    exact div_le_div_of_nonneg_right (zero_bound n hn) hn'.le
  refine ⟨mm / (mm - 1), ⟨hz1, hz2⟩, ?_, ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_
      (tendsto_const_div_atTop_nhds_zero_nat 5.7)
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_eq_abs]
    exact hdiv n hn
  · intro n hn
    rcases le_or_gt n 5 with hs | hl
    · obtain ⟨a1, a2, a3, a4, a5⟩ := a_small
      interval_cases n
      · rw [a1]; norm_num; constructor <;> linarith
      · rw [a2]; norm_num; constructor <;> linarith
      · rw [a3]; norm_num; constructor <;> linarith
      · rw [a4]; norm_num; constructor <;> linarith
      · rw [a5]; norm_num; constructor <;> linarith
    · have h := hdiv n hn
      have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hl
      have : 5.7 / (n : ℝ) < 1 := by
        rw [div_lt_one (by linarith)]; linarith
      rw [abs_le] at h
      constructor <;> linarith [h.1, h.2]

end OMA.P285667

theorem OMA.solution : type_of% @OMA.S_oeis_a285667.main := OMA.P285667.main'

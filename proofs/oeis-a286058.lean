import OMAStatements.S_oeis_a286058
import Mathlib

section

open OMA.S_oeis_a286058 Filter Topology

private lemma scan_mono : ∀ (u t : List Bool), scan u <+: scan (u ++ t)
  | [], _ => List.nil_prefix
  | [false], [] => List.prefix_refl _
  | [false], false :: t => ⟨[false, true] ++ scan t, rfl⟩
  | [false], true :: t => ⟨scan (true :: t), rfl⟩
  | false :: false :: l, t => by obtain ⟨r, hr⟩ := scan_mono l t; exact ⟨r, by change false :: false :: true :: (scan l ++ r) = _; rw [hr]; rfl⟩
  | false :: true :: l, t => by obtain ⟨r, hr⟩ := scan_mono (true :: l) t; exact ⟨r, by change false :: (scan (true :: l) ++ r) = _; rw [hr]; rfl⟩
  | true :: l, t => by obtain ⟨r, hr⟩ := scan_mono l t; exact ⟨r, by change false :: true :: false :: (scan l ++ r) = _; rw [hr]; rfl⟩

private lemma scan_length : ∀ u : List Bool, u.length ≤ (scan u).length
  | [] => le_rfl
  | [false] => le_rfl
  | false :: false :: l => by have := scan_length l; change l.length + 2 ≤ (scan l).length + 3; omega
  | false :: true :: l => by have := scan_length (true :: l); change (true :: l).length + 1 ≤ (scan (true :: l)).length + 1; omega
  | true :: l => by have := scan_length l; change l.length + 1 ≤ (scan l).length + 3; omega

private lemma word_head (n : ℕ) : ∃ l, word n = false :: false :: l := by
  induction n with
  | zero => exact ⟨[], rfl⟩
  | succ n ih => obtain ⟨l, hl⟩ := ih; exact ⟨true :: scan l, by change scan (word n) = _; rw [hl]; rfl⟩

private lemma word_length (n : ℕ) : n + 2 ≤ (word n).length := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨l, hl⟩ := word_head n
    have := scan_length l
    have h2 : (word (n + 1)).length = (scan l).length + 3 := by change (scan (word n)).length = _; rw [hl]; rfl
    have h3 : (word n).length = l.length + 2 := by rw [hl]; rfl
    omega

private def tok : ℕ → List Bool | 0 => [true, false] | 1 => [true, false, false] | _ => [true, false, false, false]
private def img : ℕ → List Bool | 0 => [false, true, false, false] | 1 => [false, true, false, false, false, true] | _ => [false, true, false, false, false, true, false]
private def tauT : ℕ → List ℕ | 0 => [2] | 1 => [2, 0] | _ => [2, 1]
private def flat (s : List ℕ) : List Bool := s.flatMap tok
private def tau (s : List ℕ) : List ℕ := s.flatMap tauT

private lemma scan_flat (s : List ℕ) : scan (flat s) = s.flatMap img := by
  induction s with
  | nil => rfl
  | cons k s ih =>
    have hhd : flat s = [] ∨ ∃ y, flat s = true :: y := by
      rcases s with _ | ⟨a, s⟩
      · exact Or.inl rfl
      · rcases a with _ | _ | a <;> exact Or.inr ⟨_, rfl⟩
    have hst : scan (tok k ++ flat s) = img k ++ scan (flat s) := by
      rcases hhd with h | ⟨y, h⟩ <;> rw [h] <;> rcases k with _ | _ | k <;> rfl
    change scan (tok k ++ flat s) = img k ++ s.flatMap img
    rw [hst, ih]

private lemma shift (s : List ℕ) : s.flatMap img ++ [false] = false :: flat (tau s) := by
  induction s with
  | nil => rfl
  | cons k s ih =>
    have himg : img k ++ [false] = false :: flat (tauT k) := by rcases k with _ | _ | k <;> rfl
    rw [List.flatMap_cons, List.append_assoc, ih]
    change img k ++ false :: flat (tau s) = false :: flat (tauT k ++ tau s)
    rw [show img k ++ false :: flat (tau s) = (img k ++ [false]) ++ flat (tau s) by simp, himg]
    simp [flat]

private lemma count_flat (s : List ℕ) : (flat s).count true = s.length := by
  induction s with
  | nil => rfl
  | cons k s ih =>
    have hc : (tok k).count true = 1 := by rcases k with _ | _ | k <;> rfl
    simp only [flat, List.flatMap_cons, List.count_append, hc, List.length_cons]; change 1 + (flat s).count true = _; omega

private lemma tau_length_ge (s : List ℕ) : s.length ≤ (tau s).length := by
  induction s with
  | nil => simp [tau]
  | cons k s ih =>
    have h1 : 1 ≤ (tauT k).length := by rcases k with _ | _ | k <;> simp [tauT]
    simp only [tau, List.flatMap_cons, List.length_append, List.length_cons]; change _ ≤ _ + (tau s).length; omega

private lemma tauIter_append (n : ℕ) (u v : List ℕ) : tau^[n] (u ++ v) = tau^[n] u ++ tau^[n] v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, tau, List.flatMap_append]; exact ih _ _

private def R : ℕ → List ℕ | 0 => [] | k + 1 => 0 :: tau (R k)
private def V (k : ℕ) : List Bool := false :: false :: flat (R k)

private lemma word_prefix_V (k : ℕ) : word k <+: V k := by
  induction k with
  | zero => exact List.prefix_refl _
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    have hVs : scan (V k) ++ [false] = V (k + 1) := by
      change (false :: false :: true :: scan (flat (R k))) ++ [false] = false :: false :: (tok 0 ++ flat (tau (R k)))
      rw [scan_flat]; change false :: false :: true :: ((R k).flatMap img ++ [false]) = _; rw [shift]; rfl
    change scan (word k) <+: V (k + 1)
    rw [← hVs, ← ht]; exact (scan_mono _ t).trans (List.prefix_append _ _)

private lemma R_succ' (k : ℕ) : R (k + 1) = R k ++ tau^[k] [0] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    calc R (k + 2) = 0 :: tau (R k ++ tau^[k] [0]) := by rw [← ih]; rfl
      _ = (0 :: tau (R k)) ++ tau^[k + 1] [0] := by
        rw [show tau (R k ++ tau^[k] [0]) = tau (R k) ++ tau (tau^[k] [0]) by simp [tau],
          ← Function.iterate_succ_apply' tau k [0], List.cons_append]
      _ = R (k + 1) ++ tau^[k + 1] [0] := rfl

private lemma V_prefix {k k' : ℕ} (h : k ≤ k') : V k <+: V k' := by
  induction k', h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ k' _ ih => exact ih.trans ⟨flat (tau^[k'] [0]), by simp [V, R_succ', flat]⟩

private lemma R_length (k : ℕ) : k ≤ (R k).length := by
  induction k with
  | zero => simp [R]
  | succ k ih => have := tau_length_ge (R k); change k + 1 ≤ (tau (R k)).length + 1; omega

private lemma W_eq (k i : ℕ) (hi : i < (V k).length) : W i = (V k).getD i false := by
  have hl : i < (word (i + 1)).length := by have := word_length (i + 1); omega
  have hp := word_prefix_V (i + 1)
  have hl' : i < (V (i + 1)).length := lt_of_lt_of_le hl hp.length_le
  have gp {l₁ l₂ : List Bool} (h : l₁ <+: l₂) {j : ℕ} (hj : j < l₁.length) : l₁.getD j false = l₂.getD j false := by
    obtain ⟨s, rfl⟩ := h; exact (List.getD_append _ _ _ _ hj).symm
  unfold W; rw [gp hp hl]
  rcases le_total (i + 1) k with h | h
  · exact gp (V_prefix h) hl'
  · exact (gp (V_prefix h) hi).symm

private lemma count_W (k N : ℕ) (hN : N ≤ (V k).length) :
    Nat.count (fun i => W i = true) N = ((V k).take N).count true := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hN' : N < (V k).length := by omega
    rw [Nat.count_succ, ih (by omega), List.take_add_one, List.count_append,
      W_eq k N hN', List.getElem?_eq_getElem hN', List.getD_eq_getElem _ _ hN']
    cases (V k)[N] <;> simp

private lemma a_eq (n k : ℕ) (hn : 1 ≤ n) (hk : n - 1 < (R k).length) :
    a n = 3 + (flat ((R k).take (n - 1))).length := by
  set j := n - 1
  obtain ⟨y, rest, hyr⟩ : ∃ y rest, (R k).drop j = y :: rest := by
    rcases h : (R k).drop j with _ | ⟨y, rest⟩
    · rw [List.drop_eq_nil_iff] at h; omega
    · exact ⟨y, rest, rfl⟩
  have hsplit : V k = (false :: false :: flat ((R k).take j)) ++ (tok y ++ flat rest) := by
    change false :: false :: flat (R k) = _; conv_lhs => rw [← List.take_append_drop j (R k), hyr]
    simp [flat]
  have hfirst : (false :: false :: flat ((R k).take j)).length = 2 + (flat ((R k).take j)).length := by simp; omega
  have hlen : 2 + (flat ((R k).take j)).length < (V k).length := by
    rw [hsplit, List.length_append, hfirst, List.length_append]
    have : 1 ≤ (tok y).length := by rcases y with _ | _ | y <;> simp [tok]
    omega
  have hWp : W (2 + (flat ((R k).take j)).length) = true := by
    rw [W_eq k _ hlen, hsplit, List.getD_append_right _ _ _ _ (by rw [hfirst]), hfirst, Nat.sub_self]
    rcases y with _ | _ | y <;> rfl
  have hcount : Nat.count (fun i => W i = true) (2 + (flat ((R k).take j)).length) = j := by
    rw [count_W k _ hlen.le, hsplit, List.take_left' hfirst, List.count_cons, List.count_cons,
      count_flat, List.length_take, min_eq_left hk.le]; simp
  have hnth : Nat.nth (fun i => W i = true) j = 2 + (flat ((R k).take j)).length := by
    conv_lhs => rw [← hcount]; exact Nat.nth_count (p := fun i => W i = true) hWp
  unfold a; rw [hnth]; omega

private lemma lam_exists : ∃ x : ℝ, 1.839286 ≤ x ∧ x ≤ 1.839287 ∧ x ^ 3 - x ^ 2 - x - 1 = 0 := by
  have h := intermediate_value_Icc (show (1.839286 : ℝ) ≤ 1.839287 by norm_num)
    (by fun_prop : ContinuousOn (fun x : ℝ => x ^ 3 - x ^ 2 - x - 1) (Set.Icc 1.839286 1.839287))
  have h0 : (0 : ℝ) ∈ Set.Icc ((fun x : ℝ => x ^ 3 - x ^ 2 - x - 1) 1.839286)
      ((fun x : ℝ => x ^ 3 - x ^ 2 - x - 1) 1.839287) := ⟨by norm_num, by norm_num⟩
  obtain ⟨x, ⟨h1, h2⟩, hx⟩ := h h0
  exact ⟨x, h1, h2, hx⟩

private noncomputable def lam : ℝ := Classical.choose lam_exists
private lemma lam_spec : 1.839286 ≤ lam ∧ lam ≤ 1.839287 ∧ lam ^ 3 - lam ^ 2 - lam - 1 = 0 := Classical.choose_spec lam_exists
private noncomputable def mm : ℝ := lam ^ 2
private noncomputable def g (s : List ℕ) : ℝ := ((flat s).length : ℝ) - mm * s.length
private noncomputable def G (x j : ℕ) : ℝ := g (tau^[j] [x])
private noncomputable def pp : ℝ := lam - 1
private noncomputable def qq : ℝ := lam ^ 2 - lam - 1

private lemma g_append (u v : List ℕ) : g (u ++ v) = g u + g v := by
  simp only [g, flat, List.flatMap_append, List.length_append]; push_cast; ring

private lemma G0_succ (j : ℕ) : G 0 (j + 1) = G 2 j := by unfold G; rw [Function.iterate_succ_apply]; rfl
private lemma G1_succ (j : ℕ) : G 1 (j + 1) = G 2 j + G 0 j := by
  unfold G; rw [Function.iterate_succ_apply]; change g (tau^[j] ([2] ++ [0])) = _; rw [tauIter_append, g_append]
private lemma G2_succ (j : ℕ) : G 2 (j + 1) = G 2 j + G 1 j := by
  unfold G; rw [Function.iterate_succ_apply]; change g (tau^[j] ([2] ++ [1])) = _; rw [tauIter_append, g_append]

private lemma G2_bound (j : ℕ) : |G 2 j| ≤ 1.025 * 0.7374 ^ j := by
  obtain ⟨h1, h2, hE⟩ := lam_spec
  have g20 : G 2 0 = 4 - mm := by simp [G, g, flat, tok]
  have g21 : G 2 1 = 7 - 2 * mm := by rw [G2_succ, g20]; simp [G, g, flat, tok]; ring
  have g22 : G 2 2 = 13 - 4 * mm := by rw [G2_succ, g21, G1_succ, g20]; simp [G, g, flat, tok]; ring
  have hrec : ∀ k, G 2 (k + 3) = G 2 (k + 2) + G 2 (k + 1) + G 2 k := fun k => by
    rw [show k + 3 = (k + 2) + 1 from rfl, G2_succ (k + 2), show k + 2 = (k + 1) + 1 from rfl, G1_succ (k + 1), G0_succ]; ring
  let hh (k : ℕ) : ℝ := G 2 (k + 2) + pp * G 2 (k + 1) + qq * G 2 k
  have hhz : ∀ k, hh k = 0 := fun k => by
    induction k with
    | zero => dsimp [hh, pp, qq]; rw [g22, g21, g20]; unfold mm; linear_combination (-lam - 2) * hE
    | succ k ih =>
      have : hh (k + 1) = lam * hh k := by dsimp [hh, pp, qq]; rw [show k + 1 + 2 = k + 3 from rfl, show k + 1 + 1 = k + 2 from rfl, hrec]; linear_combination (-G 2 k) * hE
      rw [this, ih, mul_zero]
  have hrec2 : ∀ k, G 2 (k + 2) = -pp * G 2 (k + 1) - qq * G 2 k := fun k => by have := hhz k; dsimp [hh] at this; linarith
  let QF (k : ℕ) : ℝ := G 2 (k + 1) ^ 2 + pp * G 2 (k + 1) * G 2 k + qq * G 2 k ^ 2
  have hQFeq : ∀ k, QF k = qq ^ k * QF 0 := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have : QF (k + 1) = qq * QF k := by dsimp [QF]; rw [show k + 1 + 1 = k + 2 from rfl, hrec2]; ring
      rw [this, ih, pow_succ]; ring
  have hQF0 : QF 0 = lam ^ 2 - 3 := by dsimp [QF, pp, qq]; rw [g21, g20]; unfold mm; linear_combination (lam ^ 3 + 2 * lam ^ 2 - 4 * lam - 8) * hE
  have hq0 : 0 ≤ qq := by unfold qq; nlinarith
  have hq1 : qq ≤ 0.7374 ^ 2 := by unfold qq; nlinarith
  have hd : 0.3675 ≤ qq - pp ^ 2 / 4 := by unfold qq pp; nlinarith
  have hQ : (qq - pp ^ 2 / 4) * G 2 j ^ 2 ≤ QF j := by dsimp [QF]; nlinarith [sq_nonneg (G 2 (j + 1) + pp / 2 * G 2 j)]
  have hQj : QF j ≤ (0.7374 ^ 2) ^ j * 0.383 := by
    rw [hQFeq]
    calc qq ^ j * QF 0 ≤ (0.7374 ^ 2) ^ j * QF 0 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq0 hq1 j) (by rw [hQF0]; nlinarith)
      _ ≤ (0.7374 ^ 2) ^ j * 0.383 := mul_le_mul_of_nonneg_left (by rw [hQF0]; nlinarith) (by positivity)
  have hG : G 2 j ^ 2 ≤ (1.025 * 0.7374 ^ j) ^ 2 := by
    rw [show (1.025 * 0.7374 ^ j : ℝ) ^ 2 = 1.050625 * (0.7374 ^ 2) ^ j by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j 2]; norm_num]
    nlinarith [sq_nonneg (G 2 j), show (0 : ℝ) ≤ (0.7374 ^ 2) ^ j by positivity]
  exact abs_le_of_sq_le_sq hG (by positivity)

private lemma prefix_append_cases {p U V : List ℕ} (h : p <+: U ++ V) :
    p <+: U ∨ ∃ p', p = U ++ p' ∧ p' <+: V := by
  rcases List.prefix_or_prefix_of_prefix h (List.prefix_append U V) with h1 | ⟨p', rfl⟩
  · exact Or.inl h1
  · exact Or.inr ⟨p', rfl, (List.prefix_append_right_inj U).1 h⟩

private lemma step_ineq (j : ℕ) (B : ℝ) (hB : B ≤ 1.4 + 3.91 - 3.91 * 0.7374 ^ j) :
    1.025 * 0.7374 ^ j + B ≤ 1.4 + 3.91 - 3.91 * 0.7374 ^ (j + 1) := by
  have : (0 : ℝ) ≤ 0.7374 ^ j := by positivity
  rw [pow_succ]; nlinarith

private lemma tok_g_bound (x : ℕ) : |((tok x).length : ℝ) - mm| ≤ 1.4 := by
  obtain ⟨h1, h2, -⟩ := lam_spec; unfold mm; rw [abs_le]
  rcases x with _ | _ | x <;> norm_num [tok] <;> constructor <;> nlinarith

private lemma pre_bound (j : ℕ) : ∀ (x : ℕ) (p : List ℕ), p <+: tau^[j] [x] → |g p| ≤ 1.4 + 3.91 - 3.91 * 0.7374 ^ j := by
  induction j with
  | zero =>
    intro x p ⟨t, ht⟩
    rcases List.append_eq_singleton_iff.1 ht with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · simp [g, flat]; norm_num
    · have := tok_g_bound x; simp only [g, flat, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_singleton, Nat.cast_one, mul_one] at this ⊢; norm_num; linarith
  | succ j ih =>
    intro x p hp; rw [Function.iterate_succ_apply] at hp
    have hmono : (1.4 : ℝ) + 3.91 - 3.91 * 0.7374 ^ j ≤ 1.4 + 3.91 - 3.91 * 0.7374 ^ (j + 1) := by
      have : (0 : ℝ) ≤ 0.7374 ^ j := by positivity
      rw [pow_succ]; nlinarith
    have two : ∀ y, p <+: tau^[j] ([2] ++ [y]) → |g p| ≤ 1.4 + 3.91 - 3.91 * 0.7374 ^ (j + 1) := fun y hy => by
      rw [tauIter_append] at hy
      rcases prefix_append_cases hy with h1 | ⟨p', rfl, h2⟩
      · exact (ih 2 p h1).trans hmono
      · rw [g_append]
        exact (abs_add_le _ _).trans ((add_le_add (G2_bound j) (ih y p' h2)).trans (step_ineq j _ le_rfl))
    rcases x with _ | _ | x
    · exact (ih 2 p hp).trans hmono
    · exact two 0 hp
    · exact two 1 hp

private lemma R_bound (k : ℕ) : |g (R (k + 1))| ≤ 1.4 + 3.91 - 3.91 * 0.7374 ^ k := by
  induction k with
  | zero =>
    have := tok_g_bound 0; simp only [R, tau, List.flatMap_nil, g, flat, List.flatMap_cons, List.append_nil, List.length_singleton, Nat.cast_one, mul_one] at this ⊢; norm_num; linarith
  | succ k ih =>
    rw [R_succ' (k + 1), g_append, show g (tau^[k + 1] [0]) = G 2 k by rw [← G0_succ]; rfl]
    exact (abs_add_le _ _).trans ((add_le_add ih (G2_bound k)).trans (by rw [add_comm]; exact step_ineq k _ le_rfl))

private lemma R_pre_bound (k : ℕ) : ∀ p, p <+: R k → |g p| ≤ 10.62 := by
  induction k with
  | zero => intro p hp; rw [show R 0 = [] from rfl, List.prefix_nil] at hp; subst hp; simp [g, flat]; norm_num
  | succ k ih =>
    intro p hp; rw [R_succ'] at hp
    rcases prefix_append_cases hp with h1 | ⟨p', rfl, h2⟩
    · exact ih p h1
    · rw [g_append]
      have hR : |g (R k)| ≤ 5.31 := by
        rcases k with _ | k
        · simp [R, g, flat]; norm_num
        · have := R_bound k; have : (0 : ℝ) ≤ 0.7374 ^ k := by positivity
          linarith
      have hP : |g p'| ≤ 5.31 := by
        have := pre_bound k 0 p' h2; have : (0 : ℝ) ≤ 0.7374 ^ k := by positivity
        linarith
      exact (abs_add_le _ _).trans (by linarith)

theorem OMA.solution : type_of% @OMA.S_oeis_a286058.main := by
  obtain ⟨h1, h2, -⟩ := lam_spec
  have hmm : 3.382 ≤ mm ∧ mm ≤ 3.383 := ⟨by unfold mm; nlinarith, by unfold mm; nlinarith⟩
  have hdiv : ∀ n : ℕ, 1 ≤ n → |(a n : ℝ) / n - mm| ≤ 11.1 / n := fun n hn => by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hk : n - 1 < (R n).length := by have := R_length n; omega
    rw [show (a n : ℝ) / n - mm = ((a n : ℝ) - mm * n) / n by field_simp, abs_div, abs_of_pos hn']
    refine div_le_div_of_nonneg_right ?_ hn'.le
    rw [a_eq n n hn hk]
    have hb := R_pre_bound n _ (List.take_prefix (n - 1) (R n))
    have hlen : ((R n).take (n - 1)).length = n - 1 := by rw [List.length_take]; omega
    rw [show (((3 + (flat ((R n).take (n - 1))).length : ℕ) : ℝ) - mm * n) = 3 - mm + g ((R n).take (n - 1)) by
      simp only [g, hlen]; rw [Nat.cast_sub hn]; push_cast; ring]
    have h3 : |3 - mm| ≤ 0.39 := by rw [abs_le]; constructor <;> linarith
    exact (abs_add_le _ _).trans (by linarith)
  refine ⟨mm, ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (tendsto_const_div_atTop_nhds_zero_nat 11.1)
    filter_upwards [eventually_ge_atTop 1] with n hn; rw [Real.norm_eq_abs]; exact hdiv n hn
  · intro n hn
    rcases le_or_gt n 11 with hs | hl
    · let vals : Fin 11 → ℕ := ![3, 5, 9, 13, 16, 20, 23, 27, 29, 33, 36]
      have hv : ∀ i : Fin 11, 3 + (flat ((R 5).take i.1)).length = vals i := by decide
      have hR5 : 11 ≤ (R 5).length := by decide
      have ha5 : a n = vals ⟨n - 1, by omega⟩ := by
        rw [a_eq n 5 hn (by omega)]; exact hv ⟨n - 1, by omega⟩
      rw [ha5]; interval_cases n <;> (norm_num [vals]; constructor <;> linarith)
    · have h := hdiv n hn
      have hn' : (12 : ℝ) ≤ n := by exact_mod_cast hl
      have : 11.1 / (n : ℝ) < 1 := (div_lt_one (by linarith)).2 (by linarith)
      rw [abs_le] at h; constructor <;> linarith [h.1, h.2]

end

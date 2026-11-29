import OMAStatements.S_oeis_a358654
import Mathlib

/-! Proof by an order isomorphism. A term of A247648 has binary expansion `1` followed by blocks
`1` and `01`; write the blocks as a word `w : List Bool`. Then
* `x = val (1 :: X w)`, and `rewrite` sends it to `y = val (1 :: Y w)` (block `1 ↦ 1`, `01 ↦ 0`);
* the terms of A353654 other than `1` are exactly `k = val (1 :: Y w ++ 1 :: 0^z)` with
  `z = #zeros of Y w`, i.e. `k = 2^z (2y + 1)`, and `A025480 (k - 1) = y`.
With `ℓ = |X w|`, `2^ℓ ≤ x < 2^(ℓ+1)` and `2^(ℓ+1) ≤ k < 2^(ℓ+2)`, and prepending a block gives
`x(1·u) = 2^(ℓu+1) + x u`, `x(01·u) = 2^(ℓu+2) + x u`, `k(1·u) = 2^(ℓu+2) + k u`,
`k(01·u) = 2^(ℓu+2) + 2 k u`. From these, `x < x' ↔ k < k'`. So `n ↦ k(A247648(n))` and
`n ↦ A353654(n+1)` are strictly monotone with the same range, hence equal. -/

namespace OMA.P_a358654
open OMA.S_oeis_a358654

/-! ### Binary values of MSB-first lists -/

def val (l : List ℕ) : ℕ := Nat.ofDigits 2 l.reverse

lemma val_append_single (l : List ℕ) (b : ℕ) : val (l ++ [b]) = 2 * val l + b := by
  simp [val, Nat.ofDigits_cons]; ring

lemma val_cons (a : ℕ) (l : List ℕ) : val (a :: l) = a * 2 ^ l.length + val l := by
  simp [val, Nat.ofDigits_append, Nat.ofDigits_singleton]; ring

lemma val_append_zeros (l : List ℕ) : ∀ z, val (l ++ List.replicate z 0) = 2 ^ z * val l
  | 0 => by simp
  | z + 1 => by
    rw [List.replicate_succ', ← List.append_assoc, val_append_single, val_append_zeros l z]
    ring

lemma val_lt (l : List ℕ) (h : ∀ d ∈ l, d < 2) : val l < 2 ^ l.length := by
  have := Nat.ofDigits_lt_base_pow_length (b := 2) (l := l.reverse) (by norm_num)
    (fun d hd => h d (List.mem_reverse.mp hd))
  simpa [val] using this

lemma bits_val (l : List ℕ) (h1 : l.head? = some 1) (h : ∀ d ∈ l, d < 2) : bits (val l) = l := by
  unfold bits val
  rw [Nat.digits_ofDigits 2 (by norm_num) l.reverse (fun d hd => h d (List.mem_reverse.mp hd)),
    List.reverse_reverse]
  intro hne
  rw [List.getLast_reverse]
  obtain ⟨a, t, rfl⟩ : ∃ a t, l = a :: t := by
    cases l with
    | nil => simp at h1
    | cons a t => exact ⟨a, t, rfl⟩
  simp at h1
  simp [h1]

lemma val_bits (x : ℕ) : val (bits x) = x := by
  simp [val, bits, Nat.ofDigits_digits]

lemma bits_bin (x : ℕ) : ∀ d ∈ bits x, d < 2 := fun d hd =>
  Nat.digits_lt_base (by norm_num) (List.mem_reverse.mp hd)

/-! ### Words -/

def X : List Bool → List ℕ
  | [] => []
  | true :: w => 1 :: X w
  | false :: w => 0 :: 1 :: X w

def Yw (w : List Bool) : List ℕ := w.map (fun b => if b then 1 else 0)

def len (w : List Bool) : ℕ := w.length + w.count false

lemma X_length : ∀ w : List Bool, (X w).length = len w
  | [] => rfl
  | true :: w => by simp [X, X_length w, len]; omega
  | false :: w => by simp [X, X_length w, len]; omega

lemma X_bin : ∀ w : List Bool, ∀ d ∈ X w, d < 2
  | [] => by simp [X]
  | true :: w => by
    intro d hd; simp only [X, List.mem_cons] at hd
    rcases hd with rfl | hd
    · norm_num
    · exact X_bin w d hd
  | false :: w => by
    intro d hd; simp only [X, List.mem_cons] at hd
    rcases hd with rfl | rfl | hd
    · norm_num
    · norm_num
    · exact X_bin w d hd

lemma Yw_bin (w : List Bool) : ∀ d ∈ Yw w, d < 2 := by
  intro d hd
  simp only [Yw, List.mem_map] at hd
  obtain ⟨b, _, rfl⟩ := hd
  split_ifs <;> norm_num

lemma Yw_length (w : List Bool) : (Yw w).length = w.length := by simp [Yw]

lemma count_Yw : ∀ w : List Bool, (Yw w).count 0 = w.count false
  | [] => rfl
  | true :: w => by simp [Yw] at *; rw [← count_Yw w]; simp [Yw]
  | false :: w => by simp [Yw] at *; rw [← count_Yw w]; simp [Yw]

noncomputable def xOf (w : List Bool) : ℕ := val (1 :: X w)
noncomputable def yOf (w : List Bool) : ℕ := val (1 :: Yw w)
noncomputable def kOf (w : List Bool) : ℕ :=
  val (1 :: (Yw w ++ 1 :: List.replicate (w.count false) 0))

lemma kOf_eq (w : List Bool) : kOf w = 2 ^ (w.count false) * (2 * yOf w + 1) := by
  unfold kOf yOf
  rw [show (1 :: (Yw w ++ 1 :: List.replicate (w.count false) 0)) =
      ((1 :: Yw w) ++ [1]) ++ List.replicate (w.count false) 0 by simp,
    val_append_zeros, val_append_single]

/-! ### Bounds and the prepend recursions -/

lemma xOf_lo (w : List Bool) : 2 ^ len w ≤ xOf w := by
  unfold xOf; rw [val_cons, X_length]; omega

lemma xOf_hi (w : List Bool) : xOf w < 2 ^ (len w + 1) := by
  unfold xOf; rw [val_cons, X_length]
  have := val_lt (X w) (X_bin w); rw [X_length] at this
  rw [pow_succ]; omega

lemma tail_len (w : List Bool) :
    (Yw w ++ 1 :: List.replicate (w.count false) 0).length = len w + 1 := by
  simp [Yw_length, len]; omega

lemma tail_bin (w : List Bool) : ∀ d ∈ Yw w ++ 1 :: List.replicate (w.count false) 0, d < 2 := by
  intro d hd
  simp only [List.mem_append, List.mem_cons, List.mem_replicate] at hd
  rcases hd with hd | rfl | ⟨_, rfl⟩
  · exact Yw_bin w d hd
  · norm_num
  · norm_num

lemma kOf_lo (w : List Bool) : 2 ^ (len w + 1) ≤ kOf w := by
  unfold kOf; rw [val_cons, tail_len]; omega

lemma kOf_hi (w : List Bool) : kOf w < 2 ^ (len w + 2) := by
  unfold kOf; rw [val_cons, tail_len]
  have := val_lt _ (tail_bin w); rw [tail_len] at this
  rw [show len w + 2 = len w + 1 + 1 by ring, pow_succ (2 : ℕ) (len w + 1)]; omega

lemma xOf_true (u : List Bool) : xOf (true :: u) = 2 ^ (len u + 1) + xOf u := by
  unfold xOf; rw [X, val_cons]; simp [X_length]

lemma xOf_false (u : List Bool) : xOf (false :: u) = 2 ^ (len u + 2) + xOf u := by
  unfold xOf; rw [X, val_cons, val_cons]; simp [X_length]

lemma kOf_true (u : List Bool) : kOf (true :: u) = 2 ^ (len u + 2) + kOf u := by
  unfold kOf
  rw [show Yw (true :: u) = 1 :: Yw u by simp [Yw], List.count_cons_of_ne (by simp),
    List.cons_append, val_cons]
  simp only [List.length_cons, one_mul]
  rw [tail_len]

lemma kOf_false (u : List Bool) : kOf (false :: u) = 2 ^ (len u + 2) + 2 * kOf u := by
  set T := Yw u ++ 1 :: List.replicate (u.count false) 0 with hT
  have hTl : T.length = len u + 1 := tail_len u
  have hL : (1 :: (Yw (false :: u) ++ 1 :: List.replicate ((false :: u).count false) 0)) =
      1 :: 0 :: (T ++ [0]) := by
    simp [hT, Yw, List.replicate_succ']
  have hk : kOf u = 2 ^ (len u + 1) + val T := by
    unfold kOf; rw [val_cons, ← hT, hTl, one_mul]
  have h1 : kOf (false :: u) = val (1 :: 0 :: (T ++ [0])) := by unfold kOf; rw [hL]
  rw [h1, hk, val_cons, val_cons, val_append_single]
  simp only [List.length_cons, List.length_append, List.length_singleton, List.length_nil, hTl]
  ring

lemma len_true (u : List Bool) : len (true :: u) = len u + 1 := by simp [len]; omega
lemma len_false (u : List Bool) : len (false :: u) = len u + 2 := by simp [len]; omega

/-! ### Order preservation -/

lemma order_same : ∀ (w w' : List Bool), len w = len w' → (xOf w < xOf w' ↔ kOf w < kOf w')
  | [], [], _ => by simp
  | [], _ :: _, h => by
    rename_i b u
    cases b
    · rw [len_false] at h; simp [len] at h
    · rw [len_true] at h; simp [len] at h
  | _ :: _, [], h => by
    rename_i b u
    cases b
    · rw [len_false] at h; simp [len] at h
    · rw [len_true] at h; simp [len] at h
  | b :: u, b' :: u', h => by
    cases b <;> cases b'
    · -- false, false
      rw [len_false, len_false] at h
      have hl : len u = len u' := by omega
      have ih := order_same u u' hl
      rw [xOf_false, xOf_false, kOf_false, kOf_false, hl]
      constructor
      · intro hx; have := ih.mp (by omega); omega
      · intro hk; have := ih.mpr (by omega); omega
    · -- false, true
      rw [len_false, len_true] at h
      have h1 := xOf_hi u
      have h2 := xOf_lo u'
      have h3 := kOf_hi u
      have h4 := kOf_lo u'
      rw [xOf_false, xOf_true, kOf_false, kOf_true]
      rw [show len u' = len u + 1 by omega] at h2 h4 ⊢
      have e1 : 2 ^ (len u + 1 + 1) = 2 * 2 ^ (len u + 1) := by ring
      have e2 : 2 ^ (len u + 2) = 2 * 2 ^ (len u + 1) := by ring
      have e3 : 2 ^ (len u + 1 + 2) = 2 * 2 ^ (len u + 2) := by ring
      have e4 : 2 ^ (len u + 1 + 1) = 2 ^ (len u + 2) := by ring
      constructor <;> intro _ <;> omega
    · -- true, false
      rw [len_true, len_false] at h
      have h1 := xOf_lo u
      have h2 := xOf_hi u'
      have h3 := kOf_lo u
      have h4 := kOf_hi u'
      rw [xOf_true, xOf_false, kOf_true, kOf_false]
      rw [show len u = len u' + 1 by omega] at h1 h3 ⊢
      have e1 : 2 ^ (len u' + 1 + 1) = 2 * 2 ^ (len u' + 1) := by ring
      have e2 : 2 ^ (len u' + 2) = 2 * 2 ^ (len u' + 1) := by ring
      have e3 : 2 ^ (len u' + 1 + 2) = 2 * 2 ^ (len u' + 2) := by ring
      have e4 : 2 ^ (len u' + 1 + 1) = 2 ^ (len u' + 2) := by ring
      constructor <;> intro hh <;> omega
    · -- true, true
      rw [len_true, len_true] at h
      have hl : len u = len u' := by omega
      have ih := order_same u u' hl
      rw [xOf_true, xOf_true, kOf_true, kOf_true, hl]
      constructor
      · intro hx; have := ih.mp (by omega); omega
      · intro hk; have := ih.mpr (by omega); omega

lemma order (w w' : List Bool) : xOf w < xOf w' ↔ kOf w < kOf w' := by
  rcases lt_trichotomy (len w) (len w') with hlt | heq | hgt
  · have h1 := xOf_hi w; have h2 := xOf_lo w'; have h3 := kOf_hi w; have h4 := kOf_lo w'
    have p1 : 2 ^ (len w + 1) ≤ 2 ^ len w' := Nat.pow_le_pow_right (by norm_num) hlt
    have p2 : 2 ^ (len w + 2) ≤ 2 ^ (len w' + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    constructor <;> intro _ <;> omega
  · exact order_same w w' heq
  · have h1 := xOf_hi w'; have h2 := xOf_lo w; have h3 := kOf_hi w'; have h4 := kOf_lo w
    have p1 : 2 ^ (len w' + 1) ≤ 2 ^ len w := Nat.pow_le_pow_right (by norm_num) hgt
    have p2 : 2 ^ (len w' + 2) ≤ 2 ^ (len w + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    constructor <;> intro hh <;> omega

/-! ### The set A247648 -/

lemma bits_xOf (w : List Bool) : bits (xOf w) = 1 :: X w :=
  bits_val _ rfl (fun d hd => by
    simp only [List.mem_cons] at hd
    rcases hd with rfl | hd
    · norm_num
    · exact X_bin w d hd)

lemma getLast_X : ∀ w : List Bool, (1 :: X w).getLast? = some 1
  | [] => rfl
  | true :: w => by rw [X, List.getLast?_cons_cons]; exact getLast_X w
  | false :: w => by rw [X, List.getLast?_cons_cons, List.getLast?_cons_cons]; exact getLast_X w

lemma noinfix_X : ∀ w : List Bool, ¬ [0, 0] <:+: (1 :: X w)
  | [] => by
    intro h
    have := h.length_le
    simp [X] at this
  | true :: w => by
    intro h
    rw [X, List.infix_cons_iff] at h
    rcases h with h | h
    · simp [List.cons_prefix_cons] at h
    · exact noinfix_X w h
  | false :: w => by
    intro h
    rw [X, List.infix_cons_iff, List.infix_cons_iff] at h
    rcases h with h | h | h
    · simp [List.cons_prefix_cons] at h
    · simp [List.cons_prefix_cons] at h
    · exact noinfix_X w h

lemma isA_xOf (w : List Bool) : isA247648 (xOf w) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [bits_xOf]; rfl
  · rw [bits_xOf]; exact getLast_X w
  · rw [bits_xOf]; exact noinfix_X w

lemma parse : ∀ n (r : List ℕ), r.length ≤ n → (∀ d ∈ r, d < 2) → (1 :: r).getLast? = some 1 →
    ¬ [0, 0] <:+: (1 :: r) → ∃ w, r = X w
  | _, [], _, _, _, _ => ⟨[], rfl⟩
  | 0, _ :: _, hl, _, _, _ => by simp at hl
  | n + 1, d :: r', hl, hb, hlast, hinf => by
    have hd := hb d (by simp)
    have hb' : ∀ e ∈ r', e < 2 := fun e he => hb e (by simp [he])
    rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
    · cases r' with
      | nil => simp at hlast
      | cons e r'' =>
        have he := hb' e (by simp)
        rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
        · exact absurd (⟨[1], r'', by simp⟩ : [0, 0] <:+: (1 :: 0 :: 0 :: r'')) hinf
        · have hb'' : ∀ f ∈ r'', f < 2 := fun f hf => hb' f (by simp [hf])
          have hlast' : (1 :: r'').getLast? = some 1 := by
            rw [List.getLast?_cons_cons, List.getLast?_cons_cons] at hlast; exact hlast
          have hinf' : ¬ [0, 0] <:+: (1 :: r'') := fun h =>
            hinf ((h.trans (List.infix_cons (List.infix_refl _))).trans
              (List.infix_cons (List.infix_refl _)))
          obtain ⟨w, hw⟩ := parse n r'' (by simp at hl; omega) hb'' hlast' hinf'
          exact ⟨false :: w, by rw [X, ← hw]⟩
    · have hlast' : (1 :: r').getLast? = some 1 := by
        rw [List.getLast?_cons_cons] at hlast; exact hlast
      have hinf' : ¬ [0, 0] <:+: (1 :: r') := fun h => hinf (h.trans (List.infix_cons (List.infix_refl _)))
      obtain ⟨w, hw⟩ := parse n r' (by simp at hl; omega) hb' hlast' hinf'
      exact ⟨true :: w, by rw [X, ← hw]⟩

lemma isA_iff (x : ℕ) : isA247648 x ↔ ∃ w, x = xOf w := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨r, hr⟩ : ∃ r, bits x = 1 :: r := by
      cases hb : bits x with
      | nil => rw [hb] at h1; simp at h1
      | cons a r => rw [hb] at h1; simp at h1; exact ⟨r, by rw [h1]⟩
    rw [hr] at h2 h3
    have hbin : ∀ d ∈ r, d < 2 := fun d hd => bits_bin x d (by rw [hr]; simp [hd])
    obtain ⟨w, hw⟩ := parse r.length r le_rfl hbin h2 h3
    refine ⟨w, ?_⟩
    rw [← val_bits x, hr, hw]; rfl
  · rintro ⟨w, rfl⟩; exact isA_xOf w

/-! ### The rewrite and A025480 -/

lemma rw_X : ∀ w : List Bool, OMA.S_oeis_a358654.rewrite (X w) = Yw w
  | [] => by simp [X, Yw, OMA.S_oeis_a358654.rewrite]
  | true :: w => by
    rw [X, OMA.S_oeis_a358654.rewrite, rw_X w]; simp [Yw]
  | false :: w => by
    rw [X, OMA.S_oeis_a358654.rewrite, rw_X w]; simp [Yw]

lemma rewriteNat_xOf (w : List Bool) : rewriteNat (xOf w) = yOf w := by
  unfold rewriteNat yOf
  rw [bits_xOf, OMA.S_oeis_a358654.rewrite, rw_X]
  rfl

lemma A025480_strip (y : ℕ) : ∀ z, A025480 (2 ^ z * (2 * y + 1) - 1) = y
  | 0 => by
    rw [pow_zero, one_mul, show 2 * y + 1 - 1 = 2 * y by omega, A025480]
    simp
  | z + 1 => by
    have hp : 1 ≤ 2 ^ z * (2 * y + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hP : 2 ^ (z + 1) * (2 * y + 1) = 2 * (2 ^ z * (2 * y + 1)) := by ring
    rw [hP, show 2 * (2 ^ z * (2 * y + 1)) - 1 = 2 * (2 ^ z * (2 * y + 1) - 1) + 1 by omega,
      A025480]
    rw [dif_neg (by omega), show (2 * (2 ^ z * (2 * y + 1) - 1) + 1) / 2 =
      2 ^ z * (2 * y + 1) - 1 by omega]
    exact A025480_strip y z

lemma A025480_kOf (w : List Bool) : A025480 (kOf w - 1) = yOf w := by
  rw [kOf_eq]; exact A025480_strip _ _

/-! ### The set A353654 -/

lemma tz_aux : ∀ (z : ℕ) (rest : List ℕ),
    ((List.replicate z 0 ++ 1 :: rest).takeWhile (fun d => d = 0)).length = z
  | 0, rest => by simp
  | z + 1, rest => by
    rw [List.replicate_succ, List.cons_append, List.takeWhile_cons]
    simp [tz_aux z rest]

lemma bits_kOf (w : List Bool) :
    bits (kOf w) = 1 :: (Yw w ++ 1 :: List.replicate (w.count false) 0) :=
  bits_val _ rfl (fun d hd => by
    simp only [List.mem_cons] at hd
    rcases hd with rfl | hd
    · norm_num
    · exact tail_bin w d hd)

lemma isB_kOf (w : List Bool) : isA353654 (kOf w) := by
  have hpos : 0 < kOf w := lt_of_lt_of_le (by positivity) (kOf_lo w)
  have hdig : Nat.digits 2 (kOf w) =
      List.replicate (w.count false) 0 ++ 1 :: ((Yw w).reverse ++ [1]) := by
    have : Nat.digits 2 (kOf w) = (bits (kOf w)).reverse := by simp [bits]
    rw [this, bits_kOf]; simp
  have htz : trailingZeros (kOf w) = w.count false := by
    unfold trailingZeros; rw [hdig, tz_aux]
  refine ⟨hpos, ?_⟩
  unfold otherZeros
  rw [htz, bits_kOf]
  simp [List.count_cons, List.count_append, count_Yw]

lemma kOf_ne_one (w : List Bool) : kOf w ≠ 1 := by
  have := kOf_lo w
  have : 2 ≤ 2 ^ (len w + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (len w + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

lemma isB_iff (k : ℕ) : (isA353654 k ∧ k ≠ 1) ↔ ∃ w, k = kOf w := by
  constructor
  · rintro ⟨⟨hk, htz⟩, hk1⟩
    set D := Nat.digits 2 k with hD
    set t := trailingZeros k with ht
    have hDb : ∀ d ∈ D, d < 2 := fun d hd => Nat.digits_lt_base (by norm_num) hd
    have htw : D.takeWhile (fun d => d = 0) = List.replicate t 0 := by
      rw [List.eq_replicate_iff]
      refine ⟨rfl, fun b hb => ?_⟩
      simpa using List.mem_takeWhile_imp hb
    have hsplit : D = List.replicate t 0 ++ D.dropWhile (fun d => d = 0) := by
      rw [← htw]; exact (List.takeWhile_append_dropWhile).symm
    have hlastD : ∀ h : D ≠ [], D.getLast h ≠ 0 := fun h => Nat.getLast_digit_ne_zero 2 (by omega)
    obtain ⟨E, hE⟩ : ∃ E, D.dropWhile (fun d => d = 0) = 1 :: E := by
      cases hdw : D.dropWhile (fun d => d = 0) with
      | nil =>
        exfalso
        rw [hdw, List.append_nil] at hsplit
        have hne : D ≠ [] := by
          intro h0; rw [hD] at h0; exact (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)) h0
        have := hlastD hne
        simp only [hsplit, List.getLast_replicate] at this
        exact this rfl
      | cons e E =>
        have he : ¬ (e = 0) := by
          have := List.head_dropWhile_not (fun d => decide (d = 0))
            (show D.dropWhile (fun d => decide (d = 0)) ≠ [] by rw [hdw]; simp)
          simp [hdw] at this; exact this
        have heb : e < 2 := hDb e (by
          have : e ∈ D.dropWhile (fun d => d = 0) := by rw [hdw]; simp
          exact (List.dropWhile_suffix _).subset this)
        exact ⟨E, by rw [show e = 1 by omega]⟩
    rw [hE] at hsplit
    have hbits : bits k = E.reverse ++ 1 :: List.replicate t 0 := by
      unfold bits; rw [← hD, hsplit]; simp
    have hEb : ∀ d ∈ E, d < 2 := fun d hd => hDb d (by rw [hsplit]; simp [hd])
    cases hEr : E.reverse with
    | nil =>
      exfalso
      rw [hEr] at hbits
      have hot : otherZeros k = 0 := by
        unfold otherZeros; rw [hbits, ← ht]; simp [List.count_replicate_self]
      have ht0 : t = 0 := htz.trans hot
      rw [ht0] at hbits
      apply hk1
      rw [← val_bits k, hbits]; rfl
    | cons a v =>
      have ha : a = 1 := by
        have hne : D ≠ [] := by rw [hsplit]; simp
        have hl := hlastD hne
        have hE0 : E ≠ [] := by intro h; rw [h] at hEr; simp at hEr
        have hlast : D.getLast hne = E.getLast hE0 := by
          simp only [hsplit]
          rw [List.getLast_append_of_ne_nil (by simp)]
          exact List.getLast_cons hE0
        have ha' : E.getLast hE0 = a := by
          have := List.getLast_reverse (l := E.reverse) (by rw [hEr]; simp)
          simp only [List.reverse_reverse] at this
          rw [this]; simp [hEr]
        have hab : a < 2 := hEb a (by
          have : a ∈ E.reverse := by rw [hEr]; simp
          exact List.mem_reverse.mp this)
        rw [hlast, ha'] at hl
        omega
      rw [hEr, ha] at hbits
      have hvb : ∀ d ∈ v, d < 2 := fun d hd => hEb d (by
        have : d ∈ E.reverse := by rw [hEr]; simp [hd]
        exact List.mem_reverse.mp this)
      set w : List Bool := v.map (fun d => decide (d = 1)) with hw
      have hYw : Yw w = v := by
        rw [hw, Yw, List.map_map]
        conv_rhs => rw [← List.map_id v]
        refine List.map_congr_left fun d hd => ?_
        have := hvb d hd
        rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;> simp
      have hcount : w.count false = t := by
        rw [← count_Yw, hYw]
        have hot : otherZeros k = v.count 0 := by
          unfold otherZeros; rw [hbits, ← ht]
          simp [List.count_cons, List.count_append, List.count_replicate_self]
        rw [← hot, ← htz]
      refine ⟨w, ?_⟩
      rw [← val_bits k, hbits]
      unfold kOf
      rw [hYw, hcount]
      simp
  · rintro ⟨w, rfl⟩; exact ⟨isB_kOf w, kOf_ne_one w⟩

/-! ### The map on numbers -/

noncomputable def Φ (x : ℕ) : ℕ :=
  2 ^ ((bits (rewriteNat x)).count 0) * (2 * rewriteNat x + 1)

lemma Φ_xOf (w : List Bool) : Φ (xOf w) = kOf w := by
  unfold Φ
  rw [rewriteNat_xOf, kOf_eq]
  have hb : bits (yOf w) = 1 :: Yw w := bits_val _ rfl (fun d hd => by
    simp only [List.mem_cons] at hd
    rcases hd with rfl | hd
    · norm_num
    · exact Yw_bin w d hd)
  rw [hb, List.count_cons, count_Yw]
  simp

/-! ### The enumerations -/

lemma isB_one : isA353654 1 := by
  refine ⟨by norm_num, ?_⟩
  decide

lemma infA : (Set.ofPred isA247648).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  refine ⟨xOf (List.replicate a true), (isA_iff _).mpr ⟨_, rfl⟩, ?_⟩
  have h1 := xOf_lo (List.replicate a true)
  have h2 : len (List.replicate a true) = a := by simp [len, List.count_replicate]
  rw [h2] at h1
  have : a < 2 ^ a := Nat.lt_two_pow_self
  omega

lemma infB : (Set.ofPred isA353654).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  refine ⟨kOf (List.replicate a true), isB_kOf _, ?_⟩
  have h1 := kOf_lo (List.replicate a true)
  have h2 : len (List.replicate a true) = a := by simp [len, List.count_replicate]
  rw [h2] at h1
  have : a < 2 ^ a := Nat.lt_two_pow_self
  have : 2 ^ a ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

lemma nthB_zero : Nat.nth isA353654 0 = 1 := by
  rw [Nat.nth_zero]
  have hne : (Set.ofPred isA353654).Nonempty := ⟨1, isB_one⟩
  apply le_antisymm (Nat.sInf_le isB_one)
  exact (Nat.sInf_mem hne).1

lemma main_eq : (fun n => Φ (Nat.nth isA247648 n)) = (fun n => Nat.nth isA353654 (n + 1)) := by
  have hmA : StrictMono (fun n => Φ (Nat.nth isA247648 n)) := by
    intro i j hij
    have hi := (isA_iff _).mp (Nat.nth_mem_of_infinite infA i)
    have hj := (isA_iff _).mp (Nat.nth_mem_of_infinite infA j)
    obtain ⟨wi, hwi⟩ := hi
    obtain ⟨wj, hwj⟩ := hj
    have hlt := Nat.nth_strictMono infA hij
    simp only
    rw [hwi, hwj] at hlt ⊢
    rw [Φ_xOf, Φ_xOf]
    exact (order wi wj).mp hlt
  have hmB : StrictMono (fun n => Nat.nth isA353654 (n + 1)) :=
    fun i j hij => Nat.nth_strictMono infB (by omega)
  refine (StrictMono.range_inj hmA hmB).mp ?_
  ext k
  simp only [Set.mem_range]
  constructor
  · rintro ⟨n, rfl⟩
    obtain ⟨w, hw⟩ := (isA_iff _).mp (Nat.nth_mem_of_infinite infA n)
    rw [hw, Φ_xOf]
    have hB : isA353654 (kOf w) := isB_kOf w
    have hr : kOf w ∈ Set.range (Nat.nth isA353654) := by
      rw [Nat.range_nth_of_infinite infB]; exact hB
    obtain ⟨m, hm⟩ := hr
    rcases m with _ | m
    · exact absurd (by rw [← hm, nthB_zero]) (kOf_ne_one w)
    · exact ⟨m, hm⟩
  · rintro ⟨n, rfl⟩
    have hB : isA353654 (Nat.nth isA353654 (n + 1)) := Nat.nth_mem_of_infinite infB _
    have hne : Nat.nth isA353654 (n + 1) ≠ 1 := by
      intro h
      have h2 : Nat.nth isA353654 (n + 1) = Nat.nth isA353654 0 := h.trans nthB_zero.symm
      have := (Nat.nth_strictMono infB).injective h2
      omega
    obtain ⟨w, hw⟩ := (isB_iff _).mp ⟨hB, hne⟩
    have hx : xOf w ∈ Set.range (Nat.nth isA247648) := by
      rw [Nat.range_nth_of_infinite infA]; exact isA_xOf w
    obtain ⟨m, hm⟩ := hx
    exact ⟨m, by rw [hm, Φ_xOf, hw]⟩

theorem result : type_of% @OMA.S_oeis_a358654.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := congrFun main_eq m
  unfold A247648 a
  rw [show m + 1 - 1 = m by omega, ← h]
  obtain ⟨w, hw⟩ := (isA_iff _).mp (Nat.nth_mem_of_infinite infA m)
  rw [hw, Φ_xOf, rewriteNat_xOf, A025480_kOf]

end OMA.P_a358654

theorem OMA.solution : type_of% @OMA.S_oeis_a358654.main := OMA.P_a358654.result

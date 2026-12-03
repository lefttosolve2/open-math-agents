import OMAReductions.R_oeis_a125973_R1
import Mathlib.Tactic

-- Step oeis-a125973.R1.H1: hypothesis H1 of reduction oeis-a125973.R1
-- Credit: @ehsanmok

/-!
Proof idea (an `N + 1` primality certificate). For each `n` we give `k`, `D`, `t` with
`N = k ^ n + k ^ (n - 1) - 1`, so `N + 1 = k ^ (n - 1) * (k + 1)` is fully factored. Working with
pairs `(a, b)` standing for `a + b * √D` modulo `N`, the kernel computes `x = (t + √D) ^ (N - 1)`,
checks `x ^ (N + 1) = 1`, and checks that for every `d ≤ k + 1` dividing `N + 1` the pair
`(c, e) = x ^ ((N + 1) / d)` has `gcd (c - 1, e, N) = 1`. If `N` were composite with least prime
factor `p`, then `p ^ 2 ≤ N`, while the image of `x` in the monoid `(ZMod p)[√D]` (which has `p ^ 2`
elements) would have order exactly `N + 1`, a contradiction.
-/

namespace OMA.Aoeis_a125973Lucas

/-- Pairs over `ZMod p` with the multiplication of `(ZMod p)[√D]`. -/
structure QP (p D : ℕ) where
  re : ZMod p
  im : ZMod p

theorem qp_ext {p D : ℕ} {x y : QP p D} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x
  cases y
  simp only at h1 h2
  rw [h1, h2]

instance (p D : ℕ) : Mul (QP p D) :=
  ⟨fun x y => ⟨x.re * y.re + (D : ZMod p) * (x.im * y.im), x.re * y.im + x.im * y.re⟩⟩

instance (p D : ℕ) : One (QP p D) := ⟨⟨1, 0⟩⟩

theorem mul_re' (p D : ℕ) (x y : QP p D) :
    (x * y).re = x.re * y.re + (D : ZMod p) * (x.im * y.im) := rfl

theorem mul_im' (p D : ℕ) (x y : QP p D) : (x * y).im = x.re * y.im + x.im * y.re := rfl

theorem one_re' (p D : ℕ) : (1 : QP p D).re = 1 := rfl

theorem one_im' (p D : ℕ) : (1 : QP p D).im = 0 := rfl

instance (p D : ℕ) : CommMonoid (QP p D) where
  mul_assoc x y z := by
    refine qp_ext ?_ ?_ <;> simp only [mul_re', mul_im'] <;> ring
  one_mul x := by
    refine qp_ext ?_ ?_ <;> simp only [mul_re', mul_im', one_re', one_im'] <;> ring
  mul_one x := by
    refine qp_ext ?_ ?_ <;> simp only [mul_re', mul_im', one_re', one_im'] <;> ring
  mul_comm x y := by
    refine qp_ext ?_ ?_ <;> simp only [mul_re', mul_im'] <;> ring

/-- `QP p D` is in bijection with `ZMod p × ZMod p`. -/
def qpEquiv (p D : ℕ) : QP p D ≃ ZMod p × ZMod p where
  toFun x := (x.re, x.im)
  invFun y := ⟨y.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem qp_finite (p D : ℕ) [NeZero p] : Finite (QP p D) :=
  Finite.of_equiv _ (qpEquiv p D).symm

theorem qp_card (p D : ℕ) [NeZero p] : Nat.card (QP p D) = p ^ 2 := by
  rw [Nat.card_congr (qpEquiv p D), Nat.card_prod, Nat.card_zmod, sq]

/-- Image of a pair of naturals. -/
def ofNat (p D : ℕ) (x : ℕ × ℕ) : QP p D := ⟨(x.1 : ZMod p), (x.2 : ZMod p)⟩

/-- Multiplication of pairs modulo `N`. -/
def mulQ (N D : ℕ) (x y : ℕ × ℕ) : ℕ × ℕ :=
  ((x.1 * y.1 + D * (x.2 * y.2)) % N, (x.1 * y.2 + x.2 * y.1) % N)

/-- Square-and-multiply for pairs, with explicit fuel. -/
def pqAux (N D : ℕ) : ℕ → ℕ × ℕ → ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    if e = 0 then acc
    else pqAux N D fuel (mulQ N D b b) (e / 2) (if e % 2 = 1 then mulQ N D acc b else acc)

def powQ (N D : ℕ) (x : ℕ × ℕ) (e : ℕ) : ℕ × ℕ := pqAux N D 4096 x e (1 % N, 0)

theorem cast_mod (p N m : ℕ) (h : p ∣ N) : ((m % N : ℕ) : ZMod p) = (m : ZMod p) := by
  have hN : (N : ZMod p) = 0 := (CharP.cast_eq_zero_iff (ZMod p) p N).mpr h
  conv_rhs => rw [← Nat.mod_add_div m N]
  push_cast
  rw [hN]
  ring

theorem mulQ_cast (p N D : ℕ) (h : p ∣ N) (x y : ℕ × ℕ) :
    ofNat p D (mulQ N D x y) = ofNat p D x * ofNat p D y := by
  refine qp_ext ?_ ?_ <;> simp only [ofNat, mulQ, mul_re', mul_im', cast_mod p N _ h] <;> push_cast <;> ring

theorem pqAux_cast (p N D : ℕ) (h : p ∣ N) : ∀ fuel b e acc, e < 2 ^ fuel →
    ofNat p D (pqAux N D fuel b e acc) = ofNat p D acc * ofNat p D b ^ e := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc he
    have he0 : e = 0 := by simpa using he
    subst he0
    simp [pqAux]
  | succ k ih =>
    intro b e acc he
    simp only [pqAux]
    by_cases he0 : e = 0
    · subst he0
      simp
    · rw [if_neg he0]
      have h2 : e / 2 < 2 ^ k := by rw [pow_succ] at he; omega
      rw [ih _ _ _ h2, mulQ_cast p N D h]
      have hd := Nat.div_add_mod e 2
      split_ifs with ho
      · rw [mulQ_cast p N D h]
        conv_rhs => rw [← hd, ho]
        rw [pow_succ, pow_mul, sq]
        ac_rfl
      · have ho' : e % 2 = 0 := by omega
        conv_rhs => rw [← hd, ho']
        rw [add_zero, pow_mul, sq]

theorem powQ_cast (p N D : ℕ) (h : p ∣ N) (hN : 1 < N) (x : ℕ × ℕ) (e : ℕ) (he : e < 2 ^ 4096) :
    ofNat p D (powQ N D x e) = ofNat p D x ^ e := by
  unfold powQ
  rw [pqAux_cast p N D h _ _ _ _ he]
  have h1 : ofNat p D (1 % N, 0) = 1 := by
    refine qp_ext ?_ ?_
    · simp only [ofNat, Nat.mod_eq_of_lt hN, Nat.cast_one, one_re']
    · simp only [ofNat, Nat.cast_zero, one_im']
  rw [h1, one_mul]

def chk1 (r : ℕ × ℕ) : Bool := Nat.beq r.1 1 && Nat.beq r.2 0

def chk2 (N : ℕ) (r : ℕ × ℕ) : Bool := Nat.beq (Nat.gcd (Nat.gcd (r.1 + N - 1) r.2) N) 1

def okR (N D k : ℕ) (x : ℕ × ℕ) : Bool :=
  chk1 (powQ N D x (N + 1)) &&
    (List.range (k + 2)).all (fun d =>
      !(Nat.blt 1 d && Nat.beq ((N + 1) % d) 0) || chk2 N (powQ N D x ((N + 1) / d)))

theorem okR_sound (N D k : ℕ) (x : ℕ × ℕ) (hN1 : 1 < N) (hN2 : N < 2 ^ 4000)
    (hk : ∀ q, q.Prime → q ∣ N + 1 → q ≤ k + 1) (h : okR N D k x = true) : N.Prime := by
  by_contra hnp
  have hp : N.minFac.Prime := Nat.minFac_prime (by omega)
  have hpN : N.minFac ∣ N := Nat.minFac_dvd N
  have hsq : N.minFac ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnp
  generalize N.minFac = p at hp hpN hsq
  have := Fact.mk hp
  have : NeZero p := ⟨hp.ne_zero⟩
  have := qp_finite p D
  simp only [okR, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have hbig : N + 1 < 2 ^ 4096 := by
    have : (2 : ℕ) ^ 4000 < 2 ^ 4096 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
    omega
  have hpow : ∀ e, e ≤ N + 1 → ofNat p D (powQ N D x e) = ofNat p D x ^ e := fun e he =>
    powQ_cast p N D hpN hN1 x e (by omega)
  have hα : ofNat p D x ^ (N + 1) = 1 := by
    rw [← hpow _ le_rfl]
    simp only [chk1, Bool.and_eq_true] at h1
    obtain ⟨h1a, h1b⟩ := h1
    have e1 := Nat.eq_of_beq_eq_true h1a
    have e2 := Nat.eq_of_beq_eq_true h1b
    refine qp_ext ?_ ?_
    · simp only [ofNat, e1, Nat.cast_one, one_re']
    · simp only [ofNat, e2, Nat.cast_zero, one_im']
  have hord : orderOf (ofNat p D x) = N + 1 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by omega) hα (fun q hq hd => ?_)
    have hqk := hk q hq hd
    have hq2 := hq.two_le
    have hc := h2 q (List.mem_range.mpr (by omega))
    have hg : (Nat.blt 1 q && Nat.beq ((N + 1) % q) 0) = true := by
      simp only [Bool.and_eq_true, Nat.blt_eq]
      exact ⟨by omega, by rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hd⟩
    rw [hg] at hc
    simp only [Bool.not_true, Bool.false_or] at hc
    intro heq
    rw [← hpow _ (Nat.div_le_self _ _)] at heq
    generalize powQ N D x ((N + 1) / q) = r at hc heq
    have hre := congrArg QP.re heq
    have him := congrArg QP.im heq
    simp only [ofNat, one_re', one_im'] at hre him
    have hd1 : p ∣ r.1 + N - 1 := by
      rw [← CharP.cast_eq_zero_iff (ZMod p) p, Nat.cast_sub (by omega)]
      push_cast
      rw [hre, (CharP.cast_eq_zero_iff (ZMod p) p N).mpr hpN]
      ring
    have hd2 : p ∣ r.2 := (CharP.cast_eq_zero_iff (ZMod p) p _).mp him
    have hd3 : p ∣ Nat.gcd (Nat.gcd (r.1 + N - 1) r.2) N :=
      Nat.dvd_gcd (Nat.dvd_gcd hd1 hd2) hpN
    simp only [chk2] at hc
    rw [Nat.eq_of_beq_eq_true hc] at hd3
    exact hp.one_lt.ne' (Nat.dvd_one.mp hd3)
  have hle := orderOf_le_card (x := ofNat p D x)
  rw [hord, qp_card] at hle
  omega

def okQ (N m k D t : ℕ) : Bool :=
  Nat.blt 1 N && Nat.blt N (2 ^ 4000) && Nat.beq (N + 1) (k ^ m * (k + 1)) &&
    okR N D k (powQ N D (t, 1) (N - 1))

theorem okQ_sound (N m k D t : ℕ) (h : okQ N m k D t = true) : N.Prime := by
  simp only [okQ, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hNk := Nat.eq_of_beq_eq_true h3
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      rcases m with _ | m
      · simp at hNk; omega
      · simp at hNk
    · exact h0
  refine okR_sound N D k _ h1 h2 (fun q hq hd => ?_) h4
  rw [hNk] at hd
  rcases (Nat.Prime.dvd_mul hq).mp hd with h5 | h5
  · have := Nat.le_of_dvd hk0 (hq.dvd_of_dvd_pow h5)
    omega
  · exact Nat.le_of_dvd (by omega) h5

/-- Certificate check for index `n` with row `(k, D, t)`. -/
def good (n : ℕ) (w : ℕ × ℕ × ℕ) : Bool :=
  okQ (w.1 ^ n + w.1 ^ (n - 1) - 1) (n - 1) w.1 w.2.1 w.2.2

theorem good_sound (n : ℕ) (w : ℕ × ℕ × ℕ) (h : good n w = true) :
    (w.1 ^ n + w.1 ^ (n - 1) - 1).Prime :=
  okQ_sound _ _ _ _ _ h

/-- Rows `(k, D, t)` for `1 ≤ n ≤ 40`. -/
def W0 : List (ℕ × ℕ × ℕ) := [(3, 2, 1), (2, 2, 2), (2, 2, 1), (2, 5, 1), (2, 5, 4), (3, 2, 1), (2, 7, 1), (2, 5, 1), (397, 2, 2), (4, 3, 4), (7, 3, 1), (2, 5, 1), (283, 2, 1), (6, 11, 3), (7, 3, 1), (3, 2, 1), (4, 3, 4), (13, 2, 2), (2, 7, 1), (13, 2, 2), (85, 2, 2), (6, 13, 1), (10, 3, 1), (7, 3, 1), (4, 3, 1), (61, 2, 2), (61, 2, 2), (4, 3, 1), (5, 2, 4), (9, 3, 3), (6, 13, 3), (16, 3, 4), (6, 11, 2), (8, 7, 1), (2, 11, 1), (9, 3, 3), (4, 3, 1), (10, 3, 4), (2, 7, 1), (48, 5, 1)]

theorem check0 : (List.range 40).all (fun i => good (i + 1) (W0.getD i (0, 0, 0))) = true := by
  decide +kernel

/-- Rows `(k, D, t)` for `41 ≤ n ≤ 70`. -/
def W1 : List (ℕ × ℕ × ℕ) := [(45, 2, 4), (163, 2, 1), (9, 3, 3), (2, 5, 1), (133, 2, 2), (3, 2, 3), (27, 2, 1), (97, 5, 4), (6, 11, 3), (41, 3, 4), (57, 3, 4), (9, 3, 3), (6, 11, 3), (8, 7, 1), (1549, 2, 2), (2, 5, 1), (27, 2, 4), (15, 7, 8), (45, 2, 2), (7, 3, 1), (79, 3, 1), (199, 3, 1), (55, 3, 1), (16, 3, 5), (2, 5, 1), (5, 2, 2), (12, 11, 2), (43, 2, 1), (137, 3, 3), (39, 7, 1)]

theorem check1 : (List.range 30).all (fun i => good (i + 41) (W1.getD i (0, 0, 0))) = true := by
  decide +kernel

/-- Rows `(k, D, t)` for `71 ≤ n ≤ 85`. -/
def W2 : List (ℕ × ℕ × ℕ) := [(9, 3, 3), (57, 3, 3), (5, 2, 2), (20, 19, 3), (4, 3, 1), (115, 2, 3), (2, 5, 1), (103, 3, 1), (49, 7, 7), (15, 7, 1), (20, 11, 2), (109, 2, 2), (49, 7, 6), (17, 3, 3), (13, 2, 2)]

theorem check2 : (List.range 15).all (fun i => good (i + 71) (W2.getD i (0, 0, 0))) = true := by
  decide +kernel

/-- Rows `(k, D, t)` for `86 ≤ n ≤ 100`. -/
def W3 : List (ℕ × ℕ × ℕ) := [(123, 2, 1), (76, 3, 1), (56, 11, 3), (40, 3, 1), (16, 3, 1), (52, 3, 1), (34, 3, 1), (4, 3, 1), (13, 2, 2), (2, 11, 1), (3, 2, 11), (97, 5, 5), (361, 7, 7), (181, 2, 2), (58, 3, 1)]

theorem check3 : (List.range 15).all (fun i => good (i + 86) (W3.getD i (0, 0, 0))) = true := by
  decide +kernel

theorem chunk (W : List (ℕ × ℕ × ℕ)) (K s : ℕ)
    (h : (List.range K).all (fun i => good (i + s) (W.getD i (0, 0, 0))) = true) (n : ℕ)
    (h1 : s ≤ n) (h2 : n < K + s) : ∃ k : ℕ, (k ^ n + k ^ (n - 1) - 1).Prime := by
  have h3 := List.all_eq_true.mp h (n - s) (List.mem_range.mpr (by omega))
  rw [show n - s + s = n by omega] at h3
  exact ⟨_, good_sound _ _ h3⟩

end OMA.Aoeis_a125973Lucas

theorem OMA.solution : OMA.R_oeis_a125973_R1.H1 := by
  intro n h1 h2
  by_cases c0 : n ≤ 40
  · exact OMA.Aoeis_a125973Lucas.chunk _ 40 1 OMA.Aoeis_a125973Lucas.check0 n (by omega) (by omega)
  by_cases c1 : n ≤ 70
  · exact OMA.Aoeis_a125973Lucas.chunk _ 30 41 OMA.Aoeis_a125973Lucas.check1 n (by omega) (by omega)
  by_cases c2 : n ≤ 85
  · exact OMA.Aoeis_a125973Lucas.chunk _ 15 71 OMA.Aoeis_a125973Lucas.check2 n (by omega) (by omega)
  exact OMA.Aoeis_a125973Lucas.chunk _ 15 86 OMA.Aoeis_a125973Lucas.check3 n (by omega) (by omega)

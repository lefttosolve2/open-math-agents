import OMAStatements.S_mo_366114
import Mathlib

/-!
Proof of mo-366114. Take `y = 1` and let `Q = P(·, 1)`, of degree at most `deg_x P`, so that
`Q(enc x) = enc (x + 1)`. For even `x` the increment only sets bit `0`, so
`R = Q + X - b₀` vanishes at the `2ⁿ` distinct points `enc (2k)` (characteristic `2`), while
`R(enc 1) = enc 2 ≠ 0`. Hence `2ⁿ ≤ deg R ≤ max (deg Q) 1`, which gives `2ⁿ - 1 ≤ deg_x P`.
Credit: @yhay81
-/

open OMA.S_mo_366114 Polynomial

private theorem repr_encode {n : ℕ} {K : Type} [Field K] [Algebra (ZMod 2) K]
    (b : Module.Basis (Fin (n+1)) (ZMod 2) K) (x : ℕ) (i : Fin (n+1)) :
    b.repr (encode b x) i = if x.testBit i.val then 1 else 0 := by
  unfold encode
  rw [b.repr_sum_self]

private theorem encode_inj {n : ℕ} {K : Type} [Field K] [Algebra (ZMod 2) K]
    (b : Module.Basis (Fin (n+1)) (ZMod 2) K) {x y : ℕ} (hx : x < 2 ^ (n+1)) (hy : y < 2 ^ (n+1))
    (h : encode b x = encode b y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n + 1
  · have := repr_encode b x ⟨i, hi⟩
    rw [h, repr_encode] at this
    simp only at this
    cases hx' : x.testBit i <;> cases hy' : y.testBit i <;> simp_all
  · have h1 : x < 2 ^ i := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2 : y < 2 ^ i := lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_eq_false_of_lt h1, Nat.testBit_eq_false_of_lt h2]

private theorem encode_succ_even {n : ℕ} {K : Type} [Field K] [Algebra (ZMod 2) K]
    (b : Module.Basis (Fin (n+1)) (ZMod 2) K) (k : ℕ) :
    encode b (2 * k + 1) = encode b (2 * k) + b 0 := by
  apply b.repr.injective
  ext i
  rw [map_add, Finsupp.add_apply, repr_encode, repr_encode, b.repr_self]
  rcases i with ⟨i, hi⟩
  cases i with
  | zero =>
    simp [Nat.testBit_zero, Finsupp.single_apply]
  | succ j =>
    have h1 : (2 * k + 1).testBit (j + 1) = (2 * k).testBit (j + 1) := by
      rw [← Nat.testBit_div_two, ← Nat.testBit_div_two]
      congr 1
      omega
    rw [h1, Finsupp.single_apply]
    have : (0 : Fin (n+1)) ≠ ⟨j + 1, hi⟩ := by
      intro h; have := congrArg Fin.val h; simp at this
    simp [this]

private theorem two_eq_zero {K : Type} [Field K] [Algebra (ZMod 2) K] : (2 : K) = 0 := by
  have : (2 : K) = algebraMap (ZMod 2) K 2 := (map_ofNat (algebraMap (ZMod 2) K) 2).symm
  rw [this, show (2 : ZMod 2) = 0 by decide, map_zero]

theorem OMA.solution : type_of% @OMA.S_mo_366114.main := by
  intro n K _ _ b P hP
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  set Q : Polynomial K := P.map (Polynomial.evalRingHom (encode b 1)) with hQ
  have hQdeg : Q.natDegree ≤ P.natDegree := Polynomial.natDegree_map_le
  have hQev : ∀ x, x + 1 < 2 ^ (n+1) → Q.eval (encode b x) = encode b (x + 1) := by
    intro x hx
    exact hP x 1 (by omega) (by
      have : 1 < 2 ^ (n+1) := Nat.one_lt_two_pow (by omega)
      exact this)
  set R : Polynomial K := Q + X - C (b 0) with hR
  have h2pow : 2 ^ (n+1) = 2 * 2 ^ n := by ring
  have henc1 : encode b 1 = b 0 := by
    have := encode_succ_even b 0
    simp only [mul_zero, zero_add] at this
    rw [this]
    simp [encode]
  have hroot : ∀ k, k < 2 ^ n → R.eval (encode b (2 * k)) = 0 := by
    intro k hk
    rw [hR, eval_sub, eval_add, eval_X, eval_C, hQev _ (by omega), encode_succ_even]
    have : encode b (2 * k) + encode b (2 * k) = 0 := by
      rw [← two_mul, two_eq_zero, zero_mul]
    linear_combination this
  have hRne : R ≠ 0 := by
    intro h0
    have h := congrArg (Polynomial.eval (encode b 1)) h0
    rw [eval_zero, hR, eval_sub, eval_add, eval_X, eval_C, hQev 1 (by
      have : 2 ≤ 2 ^ n := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      omega), henc1] at h
    have h2 : encode b 2 = encode b 0 := by
      simp only [add_sub_cancel_right] at h
      rw [h]; simp [encode]
    have := encode_inj b (x := 2) (y := 0) (by
      have : 2 ≤ 2 ^ n := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      omega) (by positivity) h2
    omega
  set Z : Finset K := (Finset.range (2 ^ n)).image (fun k => encode b (2 * k)) with hZ
  have hZcard : Z.card = 2 ^ n := by
    rw [hZ, Finset.card_image_of_injOn, Finset.card_range]
    intro a ha c hc h
    simp only [Finset.coe_range, Set.mem_Iio] at ha hc
    have := encode_inj b (by omega) (by omega) h
    omega
  have hZroots : Z.val ⊆ R.roots := by
    intro x hx
    rw [Finset.mem_val, hZ, Finset.mem_image] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    rw [Polynomial.mem_roots hRne]
    exact hroot k (Finset.mem_range.1 hk)
  have hcard := Polynomial.card_le_degree_of_subset_roots hZroots
  rw [hZcard] at hcard
  have hRdeg : R.natDegree ≤ max Q.natDegree 1 := by
    rw [hR]
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    rw [Polynomial.natDegree_C, Nat.max_zero]
    refine (Polynomial.natDegree_add_le _ _).trans ?_
    exact max_le_max le_rfl Polynomial.natDegree_X_le
  have : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have := hcard.trans hRdeg
  rw [max_def] at this
  split_ifs at this <;> omega

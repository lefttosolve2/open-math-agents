import OMAStatements.S_mo_496450

-- Problem: Positive rank in the family of elliptic curves $y^2 = x^3 - a^2$ via Pell's equation
-- Upstream: formal-conjectures statements/mo-496450.lean:0 (declaration OMA.S_mo_496450.main)
-- Credit: @bepolabs (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_496450 WeierstrassCurve.Affine

namespace OMA.Aux496450

lemma pell_eq (k : ℕ) : ((pell k).1 : ℤ) ^ 2 = 3 * ((pell k).2 : ℤ) ^ 2 + 1 := by
  induction k with
  | zero => simp [pell]
  | succ k ih =>
    simp only [pell]; push_cast; linear_combination ih

lemma pell_a_pos (k : ℕ) : 1 ≤ (pell k).1 := by
  induction k with
  | zero => simp [pell]
  | succ k ih => simp only [pell]; omega

lemma pell_b_pos (k : ℕ) (hk : 1 ≤ k) : 1 ≤ (pell k).2 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [pell]
  have := pell_a_pos j
  omega

lemma v2_two : padicValRat 2 (2 : ℚ) = 1 := by
  have := padicValRat.self (p := 2) (by norm_num)
  simpa using this

lemma v2_three : padicValRat 2 (3 : ℚ) = 0 := by
  have h : padicValRat 2 ((3 : ℕ) : ℚ) = padicValNat 2 3 := padicValRat.of_nat
  have h3 : padicValNat 2 3 = 0 := padicValNat.eq_zero_of_not_dvd (by norm_num)
  rw [h3] at h
  simpa using h

lemma val_step (x y c : ℚ) (hc : 0 ≤ padicValRat 2 c) (heq : y ^ 2 = x ^ 3 - c)
    (hy : y ≠ 0) (hx : x ≠ 0) (hv : padicValRat 2 x ≤ 0) :
    ((3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x) ≠ 0 ∧
      padicValRat 2 ((3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x) ≤ padicValRat 2 x - 2 := by
  -- valuation of y^2 is at least 3 v(x)
  have hy2 : 3 * padicValRat 2 x ≤ padicValRat 2 (y ^ 2) := by
    have hsum : x ^ 3 + -c ≠ 0 := by
      rw [← sub_eq_add_neg, ← heq]; exact pow_ne_zero 2 hy
    have hmin := padicValRat.min_le_padicValRat_add (p := 2) hsum
    rw [padicValRat.neg, padicValRat.pow (p := 2) x] at hmin
    rw [heq, sub_eq_add_neg]
    have : min ((3 : ℕ) * padicValRat 2 x) (padicValRat 2 c) = (3 : ℕ) * padicValRat 2 x := by
      apply min_eq_left; push_cast; linarith
    rw [this] at hmin; push_cast at hmin; exact hmin
  have hy2' : padicValRat 2 (y ^ 2) = 2 * padicValRat 2 y := by
    rw [padicValRat.pow (p := 2) y]; push_cast; ring
  have hL : padicValRat 2 (3 * x ^ 2 / (2 * y)) = 2 * padicValRat 2 x - 1 - padicValRat 2 y := by
    rw [padicValRat.div (by positivity) (by positivity), padicValRat.mul (by norm_num)
      (pow_ne_zero 2 hx), padicValRat.mul (by norm_num) hy, padicValRat.pow (p := 2) x, v2_two,
      v2_three]
    push_cast; ring
  have hLne : 3 * x ^ 2 / (2 * y) ≠ 0 := by positivity
  have hL2 : padicValRat 2 ((3 * x ^ 2 / (2 * y)) ^ 2) ≤ padicValRat 2 x - 2 := by
    rw [padicValRat.pow (p := 2) (3 * x ^ 2 / (2 * y)), hL]; push_cast; linarith
  have h2x : padicValRat 2 (-(2 * x)) = 1 + padicValRat 2 x := by
    rw [padicValRat.neg, padicValRat.mul (by norm_num) hx, v2_two]
  have hlt : padicValRat 2 ((3 * x ^ 2 / (2 * y)) ^ 2) < padicValRat 2 (-(2 * x)) := by
    rw [h2x]; linarith
  have hne : (3 * x ^ 2 / (2 * y)) ^ 2 + -(2 * x) ≠ 0 := by
    intro h0
    have : (3 * x ^ 2 / (2 * y)) ^ 2 = -(-(2 * x)) := by linear_combination h0
    have hv' := congrArg (padicValRat 2) this
    rw [padicValRat.neg] at hv'
    linarith
  refine ⟨by rw [sub_eq_add_neg]; exact hne, ?_⟩
  rw [sub_eq_add_neg, padicValRat.add_eq_of_lt hne (pow_ne_zero 2 hLne)
    (neg_ne_zero.mpr (mul_ne_zero two_ne_zero hx)) hlt]
  exact hL2


abbrev W (k : ℕ) := (E k).toAffine

lemma eqn_iff (k : ℕ) (x y : ℚ) :
    (W k).Equation x y ↔ y ^ 2 = x ^ 3 - ((pell k).1 : ℚ) ^ 2 := by
  rw [equation_iff]
  simp only [W, E]
  constructor <;> intro h <;> linear_combination h

lemma nonsing_of (k : ℕ) (x y : ℚ) (h : y ^ 2 = x ^ 3 - ((pell k).1 : ℚ) ^ 2) (hy : y ≠ 0) :
    (W k).Nonsingular x y := by
  rw [nonsingular_iff']
  refine ⟨(eqn_iff k x y).2 h, Or.inr ?_⟩
  simp only [W, E]
  intro h0
  apply hy
  linear_combination h0 / 2

def xc (k : ℕ) : (W k).Point → ℚ
  | .zero => 0
  | .some x _ _ => x

def Good (k : ℕ) (Q : (W k).Point) : Prop :=
  ∃ x y : ℚ, ∃ h : (W k).Nonsingular x y, Q = .some x y h ∧ y ≠ 0 ∧ x ≠ 0 ∧
    padicValRat 2 x ≤ 0

lemma hc_nonneg (k : ℕ) : 0 ≤ padicValRat 2 (((pell k).1 : ℚ) ^ 2) := by
  rw [padicValRat.pow, padicValRat.of_nat]
  positivity

lemma good_double (k : ℕ) (Q : (W k).Point) (hQ : Good k Q) :
    Good k (Q + Q) ∧ padicValRat 2 (xc k (Q + Q)) ≤ padicValRat 2 (xc k Q) - 2 := by
  obtain ⟨x, y, h, rfl, hy, hx, hv⟩ := hQ
  have hneg : y ≠ (W k).negY x y := by
    simp only [negY, W, E]
    intro h'
    apply hy
    linear_combination h' / 2
  rw [Point.add_self_of_Y_ne hneg]
  have hslope : (W k).slope x x y y = 3 * x ^ 2 / (2 * y) := by
    rw [slope_of_Y_ne rfl hneg]
    simp only [negY, W, E]
    congr 1 <;> ring
  have haddX : (W k).addX x x ((W k).slope x x y y) = (3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x := by
    rw [hslope]
    simp only [addX, W, E]
    ring
  have heq := (eqn_iff k x y).1 h.1
  obtain ⟨hne, hval⟩ := val_step x y _ (hc_nonneg k) heq hy hx hv
  have hns := nonsingular_add h h (fun hxy => hneg hxy.right)
  have heq' := (eqn_iff k _ _).1 hns.1
  rw [haddX] at heq'
  refine ⟨⟨_, _, hns, rfl, ?_, ?_, ?_⟩, ?_⟩
  · intro hy0
    rw [hy0] at heq'
    have hcube : ((3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x) ^ 3 = ((pell k).1 : ℚ) ^ 2 := by
      linear_combination -heq'
    have hv3 := congrArg (padicValRat 2) hcube
    rw [padicValRat.pow] at hv3
    have := hc_nonneg k
    push_cast at hv3
    linarith
  · rw [haddX]; exact hne
  · rw [haddX]; linarith
  · simp only [xc]
    rw [haddX]
    exact hval

lemma good_pow (k : ℕ) (P : (W k).Point) (hP : Good k P) (m : ℕ) :
    Good k ((2 ^ m) • P) ∧
      padicValRat 2 (xc k ((2 ^ (m + 1)) • P)) ≤ padicValRat 2 (xc k ((2 ^ m) • P)) - 2 := by
  have hsplit : ∀ n : ℕ, (2 ^ (n + 1)) • P = (2 ^ n) • P + (2 ^ n) • P := by
    intro n
    rw [pow_succ, mul_two, add_nsmul]
  induction m with
  | zero =>
    have h1 : (2 ^ 0) • P = P := by simp
    rw [h1, hsplit 0, h1]
    exact ⟨hP, (good_double k P hP).2⟩
  | succ m ih =>
    have hg : Good k ((2 ^ (m + 1)) • P) := by
      rw [hsplit m]; exact (good_double k _ ih.1).1
    refine ⟨hg, ?_⟩
    rw [hsplit (m + 1)]
    exact (good_double k _ hg).2

lemma pell_cast (k : ℕ) : ((pell k).1 : ℚ) ^ 2 = 3 * ((pell k).2 : ℚ) ^ 2 + 1 := by
  have h := congrArg (Int.cast : ℤ → ℚ) (pell_eq k)
  push_cast at h
  exact h

lemma base_eq (k : ℕ) :
    (((pell k).2 : ℚ) * (8 * ((pell k).2 : ℚ) ^ 2 + 3)) ^ 2 =
      (4 * ((pell k).2 : ℚ) ^ 2 + 1) ^ 3 - ((pell k).1 : ℚ) ^ 2 := by
  rw [pell_cast]
  ring

end OMA.Aux496450

open OMA.Aux496450 in
theorem OMA.solution : type_of% @OMA.S_mo_496450.main := by
  intro k hk
  have hb : (1 : ℚ) ≤ ((pell k).2 : ℚ) := by exact_mod_cast pell_b_pos k hk
  have hy : ((pell k).2 : ℚ) * (8 * ((pell k).2 : ℚ) ^ 2 + 3) ≠ 0 := by positivity
  let P : (W k).Point := .some _ _ (nonsing_of k _ _ (base_eq k) hy)
  have hP : Good k P := by
    refine ⟨_, _, nonsing_of k _ _ (base_eq k) hy, rfl, hy, by positivity, ?_⟩
    have hcast : (4 * ((pell k).2 : ℚ) ^ 2 + 1) = ((4 * (pell k).2 ^ 2 + 1 : ℕ) : ℚ) := by
      push_cast; ring
    rw [hcast, padicValRat.of_nat,
      padicValNat.eq_zero_of_not_dvd (by intro h2; omega)]
    simp
  refine ⟨P, ?_⟩
  by_contra hd
  have hpos : 0 < addOrderOf P := Nat.pos_of_ne_zero hd
  let f : ℕ → ℤ := fun m => padicValRat 2 (xc k ((2 ^ m) • P))
  have hf : StrictAnti f := by
    apply strictAnti_nat_of_succ_lt
    intro n
    have := (good_pow k P hP n).2
    simp only [f]
    linarith
  have hinj : Function.Injective (fun m : ℕ => (2 ^ m) • P) := by
    intro m n hmn
    apply hf.injective
    simp only [f]
    simp only at hmn
    rw [hmn]
  have hfin : (Set.range (fun m : ℕ => (2 ^ m) • P)).Finite := by
    apply (Set.finite_range (fun i : Fin (addOrderOf P) => (i : ℕ) • P)).subset
    rintro _ ⟨m, rfl⟩
    exact ⟨⟨(2 ^ m) % addOrderOf P, Nat.mod_lt _ hpos⟩, mod_addOrderOf_nsmul P (2 ^ m)⟩
  exact Set.infinite_range_of_injective hinj hfin

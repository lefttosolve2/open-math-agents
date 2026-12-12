import OMAReductions.R_oeis_a143109_R1

-- Credit: @DoyeonKim3604
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/251126 (via LTS Wiki)
-- Source: https://arxiv.org/abs/0808.0284 (Lemma 3.1 and Proposition 3.2)
-- The quotient grid and sign-potential arguments are adapted from @skhakim's
-- proof of R1.H1. We strengthen their equality case to obtain the sharp shape.
-- The two-sign comparison below then rules out an extra monomial on *any*
-- sharp support, with no restriction to the canonical family.

namespace OMA.P_oeis_a143109_R1_H2

open MvPolynomial OMA.S_oeis_a143109

/-! ## Step 1: Exponent helpers and quotient grid `qRec` -/

private noncomputable def exp2 (j k : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 j + Finsupp.single 1 k

private lemma exp2_apply_zero (j k : ℕ) : exp2 j k 0 = j := by
  simp [exp2]

private lemma exp2_apply_one (j k : ℕ) : exp2 j k 1 = k := by
  simp [exp2]

private lemma exp2_eta (u : Fin 2 →₀ ℕ) : exp2 (u 0) (u 1) = u := by
  ext i
  fin_cases i <;> simp [exp2]

private lemma exp2_inj {j₁ k₁ j₂ k₂ : ℕ} (h : exp2 j₁ k₁ = exp2 j₂ k₂) :
    j₁ = j₂ ∧ k₁ = k₂ := by
  constructor
  · simpa [exp2_apply_zero] using congrArg (fun f => f 0) h
  · simpa [exp2_apply_one] using congrArg (fun f => f 1) h

private lemma exp2_zero : exp2 0 0 = 0 := by
  simp [exp2]

private lemma exp2_sum (j k : ℕ) : (exp2 j k).sum (fun _ n => n) = j + k := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two, exp2_apply_zero, exp2_apply_one]

private lemma eval_monomial_exp2 (x y a : ℝ) (j k : ℕ) :
    MvPolynomial.eval ![x, y] (MvPolynomial.monomial (exp2 j k) a) = a * (x ^ j * y ^ k) := by
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two, exp2_apply_zero, exp2_apply_one]
  rfl

private lemma coeff_X0_mul (Q : Bivariate) (j k : ℕ) :
    ((MvPolynomial.X 0 : Bivariate) * Q).coeff (exp2 j k) =
      if j = 0 then 0 else Q.coeff (exp2 (j - 1) k) := by
  simp only [MvPolynomial.coeff_X_mul', Finsupp.mem_support_iff, exp2_apply_zero]
  by_cases hj : j = 0
  · simp [hj]
  · simp only [ne_eq, hj, not_false_eq_true, ↓reduceIte]
    congr 1
    ext i
    fin_cases i <;> simp [exp2]

private lemma coeff_X1_mul (Q : Bivariate) (j k : ℕ) :
    ((MvPolynomial.X 1 : Bivariate) * Q).coeff (exp2 j k) =
      if k = 0 then 0 else Q.coeff (exp2 j (k - 1)) := by
  simp only [MvPolynomial.coeff_X_mul', Finsupp.mem_support_iff, exp2_apply_one]
  by_cases hk : k = 0
  · simp [hk]
  · simp only [ne_eq, hk, not_false_eq_true, ↓reduceIte]
    congr 1
    ext i
    fin_cases i <;> simp [exp2]

private def qRec (c : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, k + 1 => qRec c 0 k - c 0 (k + 1)
  | j + 1, 0 => qRec c j 0 - c (j + 1) 0
  | j + 1, k + 1 => qRec c j (k + 1) + qRec c (j + 1) k - c (j + 1) (k + 1)

private lemma qRec_eq (c : ℕ → ℕ → ℝ) (j k : ℕ) (hne : ¬ (j = 0 ∧ k = 0)) :
    qRec c j k =
      (if j = 0 then 0 else qRec c (j - 1) k) +
      (if k = 0 then 0 else qRec c j (k - 1)) - c j k := by
  cases j with
  | zero =>
    cases k with
    | zero => exact absurd ⟨rfl, rfl⟩ hne
    | succ k => simp [qRec]
  | succ j =>
    cases k with
    | zero => simp [qRec]
    | succ k => simp [qRec]

private noncomputable def Qpoly (c : ℕ → ℕ → ℝ) (d : ℕ) : Bivariate :=
  ∑ m ∈ Finset.range d, ∑ j ∈ Finset.range (m + 1),
    MvPolynomial.monomial (exp2 j (m - j)) (qRec c j (m - j))

private lemma Qpoly_coeff (c : ℕ → ℕ → ℝ) (d j k : ℕ) :
    (Qpoly c d).coeff (exp2 j k) = if j + k < d then qRec c j k else 0 := by
  unfold Qpoly
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hlt : j + k < d
  · rw [if_pos hlt]
    rw [Finset.sum_eq_single (j + k)]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'
        rw [if_neg]
        intro h
        exact hj' (exp2_inj h).1
      · intro hnot
        exfalso
        exact hnot (Finset.mem_range.mpr (by omega))
    · intro m _ hm
      apply Finset.sum_eq_zero
      intro j' hj'
      rw [Finset.mem_range] at hj'
      rw [if_neg]
      intro h
      obtain ⟨h1, h2⟩ := exp2_inj h
      omega
    · intro hnot
      exfalso
      exact hnot (Finset.mem_range.mpr hlt)
  · rw [if_neg hlt]
    apply Finset.sum_eq_zero
    intro m hm
    rw [Finset.mem_range] at hm
    apply Finset.sum_eq_zero
    intro j' hj'
    rw [Finset.mem_range] at hj'
    rw [if_neg]
    intro h
    obtain ⟨h1, h2⟩ := exp2_inj h
    omega

private lemma qRec_eq_zero_top (r : Bivariate) (hr0 : r.coeff 0 = 0)
    (heval : ∀ x y : ℝ, x + y = 1 → MvPolynomial.eval ![x, y] r = 1) :
    let c := fun j k => r.coeff (exp2 j k)
    let d := r.totalDegree
    ∀ j ≤ d, qRec c j (d - j) = 0 := by
  intro c d
  have hd_pos : 1 ≤ d := by
    by_contra! hd0
    have hd_zero : d = 0 := by omega
    have hr_zero : r = 0 := by
      ext u
      by_cases hu : u = 0
      · subst hu; simp [hr0]
      · by_contra hne
        have hmem : u ∈ r.support := MvPolynomial.mem_support_iff.mpr hne
        have hle : u.sum (fun _ n => n) ≤ d := MvPolynomial.le_totalDegree hmem
        have hsum : u.sum (fun _ n => n) = u 0 + u 1 := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
        have hu0 : u 0 = 0 ∧ u 1 = 0 := by omega
        apply hu
        rw [← exp2_eta u, hu0.1, hu0.2, exp2_zero]
    have h1 := heval 1 0 (by norm_num)
    rw [hr_zero, map_zero] at h1
    norm_num at h1
  let Q := Qpoly c d
  let H : Bivariate := r - 1 - (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) * Q
  have hH_coeff : ∀ j k : ℕ, H.coeff (exp2 j k) =
      if j + k = d then -qRec c j k else 0 := by
    intro j k
    have hmul : ((MvPolynomial.X 0 + MvPolynomial.X 1 - 1 : Bivariate) * Q).coeff (exp2 j k) =
        (if j = 0 then 0 else Q.coeff (exp2 (j - 1) k)) +
        (if k = 0 then 0 else Q.coeff (exp2 j (k - 1))) - Q.coeff (exp2 j k) := by
      have hdist : (MvPolynomial.X 0 + MvPolynomial.X 1 - 1 : Bivariate) * Q =
          MvPolynomial.X 0 * Q + MvPolynomial.X 1 * Q - Q := by ring
      rw [hdist, MvPolynomial.coeff_sub, MvPolynomial.coeff_add, coeff_X0_mul, coeff_X1_mul]
    have h1 : (1 : Bivariate).coeff (exp2 j k) = if j = 0 ∧ k = 0 then 1 else 0 := by
      rw [show (1 : Bivariate) = MvPolynomial.monomial 0 1 from rfl, MvPolynomial.coeff_monomial]
      by_cases hjk : j = 0 ∧ k = 0
      · rw [if_pos hjk, if_pos (by rw [hjk.1, hjk.2, exp2_zero])]
      · rw [if_neg hjk, if_neg]
        intro h
        apply hjk
        have := exp2_inj (exp2_zero.trans h)
        exact ⟨this.1.symm, this.2.symm⟩
    change r.coeff (exp2 j k) - (1 : Bivariate).coeff (exp2 j k) -
      ((MvPolynomial.X 0 + MvPolynomial.X 1 - 1 : Bivariate) * Q).coeff (exp2 j k) = _
    rw [hmul, h1, Qpoly_coeff, Qpoly_coeff, Qpoly_coeff]
    rcases lt_trichotomy (j + k) d with hlt | heq | hgt
    · have hne_d : j + k ≠ d := by omega
      simp only [hlt, hne_d, ↓reduceIte]
      by_cases hjk : j = 0 ∧ k = 0
      · rcases hjk with ⟨rfl, rfl⟩
        have hr0' : r.coeff (exp2 0 0) = 0 := by rwa [exp2_zero]
        simp [hr0', qRec]
      · simp only [hjk, ↓reduceIte]
        have hq := qRec_eq c j k hjk
        by_cases hj : j = 0
        · subst hj
          have hk : k ≠ 0 := by omega
          simp only [hk, show 0 + (k - 1) < d by omega, ↓reduceIte] at hq ⊢
          dsimp only [c] at hq; linarith
        · by_cases hk : k = 0
          · subst hk
            simp only [hj, show j - 1 + 0 < d by omega, ↓reduceIte] at hq ⊢
            dsimp only [c] at hq; linarith
          · simp only [hj, hk, show j - 1 + k < d by omega, show j + (k - 1) < d by omega,
              ↓reduceIte] at hq ⊢
            dsimp only [c] at hq; linarith
    · have hne : ¬ (j = 0 ∧ k = 0) := by omega
      simp only [heq, hne, lt_irrefl, ↓reduceIte]
      have hq := qRec_eq c j k hne
      by_cases hj : j = 0
      · subst hj
        have hk : k ≠ 0 := by omega
        simp only [hk, show 0 + (k - 1) < d by omega, ↓reduceIte] at hq ⊢
        dsimp only [c] at hq; linarith
      · by_cases hk : k = 0
        · subst hk
          simp only [hj, show j - 1 + 0 < d by omega, ↓reduceIte] at hq ⊢
          dsimp only [c] at hq; linarith
        · simp only [hj, hk, show j - 1 + k < d by omega, show j + (k - 1) < d by omega,
            ↓reduceIte] at hq ⊢
          dsimp only [c] at hq; linarith
    · have hne : ¬ (j = 0 ∧ k = 0) := by omega
      have hne_d : j + k ≠ d := by omega
      have hnotlt : ¬ (j + k < d) := by omega
      have hr_zero : r.coeff (exp2 j k) = 0 := by
        by_contra hnz
        have hmem : exp2 j k ∈ r.support := MvPolynomial.mem_support_iff.mpr hnz
        have hle := MvPolynomial.le_totalDegree hmem
        rw [exp2_sum] at hle
        omega
      have h1_not : ¬ (j - 1 + k < d) := by omega
      have h2_not : ¬ (j + (k - 1) < d) := by omega
      simp [hr_zero, hne, hne_d, hnotlt, h1_not, h2_not]
  have hH_eq : H = ∑ j ∈ Finset.range (d + 1),
      MvPolynomial.monomial (exp2 j (d - j)) (-qRec c j (d - j)) := by
    ext u
    rw [← exp2_eta u, hH_coeff (u 0) (u 1), MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    by_cases hsum : u 0 + u 1 = d
    · rw [if_pos hsum, Finset.sum_eq_single (u 0)]
      · have : d - u 0 = u 1 := by omega
        simp [this]
      · intro j' _ hj'
        rw [if_neg]
        intro h
        exact hj' (exp2_inj h).1
      · intro hnot
        exfalso
        exact hnot (Finset.mem_range.mpr (by omega))
    · rw [if_neg hsum]
      symm
      apply Finset.sum_eq_zero
      intro j' hj'
      rw [Finset.mem_range] at hj'
      rw [if_neg]
      intro h
      obtain ⟨h1, h2⟩ := exp2_inj h
      omega
  let P : Polynomial ℝ := ∑ j ∈ Finset.range (d + 1),
    Polynomial.monomial j (-qRec c j (d - j))
  have hP_eval : ∀ n : ℕ, P.eval (n : ℝ) = 0 := by
    intro n
    let t : ℝ := n
    have ht1 : t + 1 ≠ 0 := by positivity
    have hxy : t / (t + 1) + 1 / (t + 1) = 1 := by field_simp [ht1]
    have hH0 : MvPolynomial.eval ![t / (t + 1), 1 / (t + 1)] H = 0 := by
      simp only [H, map_sub, map_mul, map_add, map_one, MvPolynomial.eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, heval _ _ hxy]
      rw [hxy]
      ring
    have hH_val : MvPolynomial.eval ![t / (t + 1), 1 / (t + 1)] H = P.eval t / (t + 1) ^ d := by
      rw [hH_eq, map_sum, Polynomial.eval_finsetSum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [eval_monomial_exp2, Polynomial.eval_monomial, div_pow, div_pow, one_pow]
      have hpow : (t + 1) ^ j * (t + 1) ^ (d - j) = (t + 1) ^ d := by
        rw [← pow_add, show j + (d - j) = d by omega]
      field_simp [ht1]
      rw [← hpow]
      ring
    rw [hH_val] at hH0
    exact (div_eq_zero_iff.mp hH0).resolve_right (pow_ne_zero d ht1)
  have hP_zero : P = 0 := by
    by_contra hPne
    let S : Finset ℝ := (Finset.range (P.natDegree + 1)).image (Nat.cast : ℕ → ℝ)
    have hScard : S.card = P.natDegree + 1 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have hSsub : S ⊆ P.roots.toFinset := by
      intro x hx
      obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne]
      exact hP_eval n
    have hle1 : S.card ≤ P.roots.toFinset.card := Finset.card_le_card hSsub
    have hle2 : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le P.roots
    have hle3 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
    omega
  intro j hj
  have hcoeff : P.coeff j = 0 := by rw [hP_zero]; simp
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial] at hcoeff
  rw [Finset.sum_eq_single j] at hcoeff
  · simp only [↓reduceIte] at hcoeff; linarith
  · intro j' _ hj'; exact if_neg hj'
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-! ## Step 2: Sign grid and 18-state local potential proof -/

private inductive Sign
  | N | Z | P
  deriving DecidableEq

private noncomputable def sgn (x : ℝ) : Sign :=
  if 0 < x then .P else if x < 0 then .N else .Z

private def validStep (a0 a1 b : Sign) : Bool :=
  match b with
  | .P => a0 == .P || a1 == .P
  | .Z => !(a0 == .N && a1 != .P) && !(a1 == .N && a0 != .P)
  | .N => true

private def isSink (a0 a1 b : Sign) : Bool :=
  match b with
  | .N => a0 != .N && a1 != .N
  | .Z => a0 != .N && a1 != .N && (a0 == .P || a1 == .P)
  | .P => false

private def w1 : Sign → Sign → ℤ
  | .P, .P => 2
  | .N, .N => 2
  | .P, .Z => 1
  | .Z, .P => 1
  | .N, .Z => 1
  | .Z, .N => 1
  | _, _ => 0

private def hState : Sign → Sign → Bool → ℤ
  | .N, .N, _ => 0
  | .N, .Z, _ => 1
  | .N, .P, _ => 2
  | .Z, .N, _ => 1
  | .Z, .Z, false => 0
  | .Z, .Z, true => 2
  | .Z, .P, _ => 1
  | .P, .N, _ => 2
  | .P, .Z, _ => 1
  | .P, .P, _ => 0

private lemma hState_step (ap bp a b : Sign) (hp : Bool) (hv : validStep ap a b = true) :
    hState a b (hp || a == .P) ≤
      hState ap bp hp + w1 bp b - w1 ap a + if isSink ap a b then 4 else 0 := by
  revert hv
  cases ap <;> cases bp <;> cases a <;> cases b <;> cases hp <;> decide

private lemma final_term_nonneg (a0 a1 : Sign) (hv : validStep a0 a1 .Z = true) :
    0 ≤ (if isSink a0 a1 .Z then (4 : ℤ) else 0) - w1 a0 a1 := by
  revert hv
  cases a0 <;> cases a1 <;> decide

private lemma validStep_of_ineq {x y z : ℝ} (h : z ≤ x + y) :
    validStep (sgn x) (sgn y) (sgn z) = true := by
  unfold sgn
  split_ifs <;> simp [validStep] <;> linarith

private lemma lt_of_isSink {x y z : ℝ} (hs : isSink (sgn x) (sgn y) (sgn z) = true) :
    z < x + y := by
  unfold sgn at hs
  split_ifs at hs <;> simp [isSink] at hs <;> linarith

private def leftVal (f : ℕ → Sign) (j : ℕ) : Sign :=
  if j = 0 then .Z else f (j - 1)

private def phi2 (f : ℕ → Sign) (m : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (m + 2), w1 (leftVal f j) (f j)

private def hasP (f : ℕ → Sign) : ℕ → Bool
  | 0 => false
  | k + 1 => hasP f k || (f k == .P)

private lemma hasP_eq_true (f : ℕ → Sign) :
    ∀ k : ℕ, hasP f k = true ↔ ∃ j < k, f j = .P
  | 0 => by simp [hasP]
  | k + 1 => by
    simp only [hasP, Bool.or_eq_true, beq_iff_eq, hasP_eq_true f k]
    constructor
    · rintro (⟨j, hj, hf⟩ | hk)
      · exact ⟨j, by omega, hf⟩
      · exact ⟨k, by omega, hk⟩
    · rintro ⟨j, hj, hf⟩
      by_cases hjk : j = k
      · right; rwa [← hjk]
      · left; exact ⟨j, by omega, hf⟩

private def penalty (f g : ℕ → Sign) (m : ℕ) : ℤ :=
  (if isSink .Z (f 0) (g 0) then 1 else 0) +
  (if isSink (leftVal f m) .Z (g m) then 1 else 0)

private lemma penalty_nonneg (f g : ℕ → Sign) (m : ℕ) :
    0 ≤ penalty f g m := by
  unfold penalty
  split_ifs <;> omega

private lemma first_strict (a b : Sign) (hv : validStep .Z a b = true) :
    hState a b (false || a == .P) + (if isSink .Z a b then 1 else 0) ≤
      w1 .Z b - w1 .Z a + if isSink .Z a b then 4 else 0 := by
  revert hv
  cases a <;> cases b <;> decide

private lemma last_strict (ap bp b : Sign) (hv : validStep ap .Z b = true) :
    2 + (if isSink ap .Z b then 1 else 0) ≤
      hState ap bp true + w1 bp b + w1 b .Z - w1 ap .Z + if isSink ap .Z b then 4 else 0 := by
  revert hv
  cases ap <;> cases bp <;> cases b <;> decide

private lemma step_potential_bound (f g : ℕ → Sign) (m : ℕ)
    (hf_tail : f m = .Z) (hg_tail : g (m + 1) = .Z)
    (hvalid : ∀ j ≤ m, validStep (leftVal f j) (f j) (g j) = true)
    (hP : ∃ j < m, f j = .P) :
    2 + penalty f g m ≤ phi2 g m - phi2 f (m - 1) +
      4 * (((Finset.range (m + 1)).filter fun j => isSink (leftVal f j) (f j) (g j)).card : ℤ) := by
  -- Note: for m >= 1, phi2 f (m - 1) = sum_{j < m + 1} w1 (leftVal f j) (f j)
  have hm_pos : 1 ≤ m := by obtain ⟨j, hj, _⟩ := hP; omega
  have hprefix : ∀ k ≤ m,
      hState (leftVal f k) (leftVal g k) (hasP f k) +
        (if k = 0 then 0 else if isSink .Z (f 0) (g 0) then 1 else 0) ≤
        ∑ j ∈ Finset.range k,
          (w1 (leftVal g j) (g j) - w1 (leftVal f j) (f j) +
            if isSink (leftVal f j) (f j) (g j) then (4 : ℤ) else 0) := by
    intro k hk
    induction k with
    | zero => simp [leftVal, hasP, hState]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hstep := hState_step (leftVal f k) (leftVal g k) (f k) (g k) (hasP f k)
        (hvalid k (by omega))
      have hih := ih (by omega)
      have hl1 : leftVal f (k + 1) = f k := by simp [leftVal]
      have hl2 : leftVal g (k + 1) = g k := by simp [leftVal]
      rw [hl1, hl2]
      by_cases hz : k = 0
      · subst k
        simp only [hasP, Finset.range_zero, Finset.sum_empty, zero_add, leftVal,
          ↓reduceIte, Nat.zero_ne_one.symm]
        exact first_strict _ _ (hvalid 0 (by omega))
      · rw [if_neg hz] at hih
        rw [if_neg (Nat.succ_ne_zero k), hasP]
        linarith
  have hpm := hprefix m le_rfl
  have hhasP : hasP f m = true := (hasP_eq_true f m).mpr hP
  rw [hhasP] at hpm
  have hv_last : validStep (leftVal f m) .Z (g m) = true := by
    have := hvalid m le_rfl
    rwa [hf_tail] at this
  have hend := last_strict (leftVal f m) (leftVal g m) (g m) hv_last
  have hsum_eq :
      phi2 g m - phi2 f (m - 1) +
        4 * (((Finset.range (m + 1)).filter fun j => isSink (leftVal f j) (f j) (g j)).card : ℤ) =
      (∑ j ∈ Finset.range m,
        (w1 (leftVal g j) (g j) - w1 (leftVal f j) (f j) +
          if isSink (leftVal f j) (f j) (g j) then (4 : ℤ) else 0)) +
      (w1 (leftVal g m) (g m) + w1 (g m) .Z - w1 (leftVal f m) .Z +
        if isSink (leftVal f m) .Z (g m) then (4 : ℤ) else 0) := by
    have hm1 : m - 1 + 2 = m + 1 := by omega
    have hcard :
        4 * (((Finset.range (m + 1)).filter fun j => isSink (leftVal f j) (f j) (g j)).card : ℤ) =
        ∑ j ∈ Finset.range (m + 1), if isSink (leftVal f j) (f j) (g j) then (4 : ℤ) else 0 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    unfold phi2
    rw [hm1, hcard, Finset.sum_range_succ (fun j => w1 (leftVal g j) (g j)) (m + 1),
      Finset.sum_range_succ (fun j => w1 (leftVal g j) (g j)) m,
      Finset.sum_range_succ (fun j => w1 (leftVal f j) (f j)) m,
      Finset.sum_range_succ (fun j => if isSink (leftVal f j) (f j) (g j) then (4 : ℤ) else 0) m]
    have hlg : leftVal g (m + 1) = g m := by simp [leftVal]
    rw [hlg, hg_tail, hf_tail]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  rw [hsum_eq]
  rw [if_neg (by omega : m ≠ 0)] at hpm
  unfold penalty
  linarith

private lemma final_potential_bound (f : ℕ → Sign) (d : ℕ) (hd : 1 ≤ d)
    (hf_tail : f d = .Z)
    (hvalid : ∀ j ≤ d, validStep (leftVal f j) (f j) .Z = true)
    (hP : ∃ j < d, f j = .P) :
    6 ≤ 4 * (((Finset.range (d + 1)).filter fun j => isSink (leftVal f j) (f j) .Z).card : ℤ) -
      phi2 f (d - 1) := by
  let term : ℕ → ℤ := fun j =>
    (if isSink (leftVal f j) (f j) .Z then (4 : ℤ) else 0) - w1 (leftVal f j) (f j)
  have hsum :
      4 * (((Finset.range (d + 1)).filter fun j => isSink (leftVal f j) (f j) .Z).card : ℤ) -
        phi2 f (d - 1) = ∑ j ∈ Finset.range (d + 1), term j := by
    have hd1 : d - 1 + 2 = d + 1 := by omega
    have hcard :
        4 * (((Finset.range (d + 1)).filter fun j => isSink (leftVal f j) (f j) .Z).card : ℤ) =
        ∑ j ∈ Finset.range (d + 1), if isSink (leftVal f j) (f j) .Z then (4 : ℤ) else 0 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    unfold phi2
    rw [hd1, hcard, ← Finset.sum_sub_distrib]
  rw [hsum]
  have hnn : ∀ j ∈ Finset.range (d + 1), 0 ≤ term j := by
    intro j hj
    exact final_term_nonneg _ _ (hvalid j (by rw [Finset.mem_range] at hj; omega))
  let nz := (Finset.range d).filter (fun j => f j ≠ .Z)
  have hnz_ne : nz.Nonempty := by
    obtain ⟨j, hj, hfj⟩ := hP
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, by simp [hfj]⟩⟩
  let jL := nz.min' hnz_ne
  let jR := nz.max' hnz_ne
  have hjL_mem : jL ∈ nz := nz.min'_mem hnz_ne
  have hjR_mem : jR ∈ nz := nz.max'_mem hnz_ne
  have hjL_lt : jL < d := Finset.mem_range.mp (Finset.mem_filter.mp hjL_mem).1
  have hjR_lt : jR < d := Finset.mem_range.mp (Finset.mem_filter.mp hjR_mem).1
  have hjL_ne : f jL ≠ .Z := (Finset.mem_filter.mp hjL_mem).2
  have hjR_ne : f jR ≠ .Z := (Finset.mem_filter.mp hjR_mem).2
  have hjL_left : leftVal f jL = .Z := by
    unfold leftVal
    split_ifs with h0
    · rfl
    · by_contra hnz'
      have hmem : jL - 1 ∈ nz := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnz'⟩
      have hle := nz.min'_le (jL - 1) hmem
      omega
  have hjR_right : f (jR + 1) = .Z := by
    by_cases htop : jR + 1 = d
    · rwa [htop]
    · by_contra hnz'
      have hmem : jR + 1 ∈ nz := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnz'⟩
      have hle := nz.le_max' (jR + 1) hmem
      omega
  have hfL_P : f jL = .P := by
    have hv := hvalid jL (by omega)
    rw [hjL_left] at hv
    cases h : f jL <;> simp [h, validStep] at hv hjL_ne ⊢
  have hfR_P : f jR = .P := by
    have hv := hvalid (jR + 1) (by omega)
    have hlr : leftVal f (jR + 1) = f jR := by simp [leftVal]
    rw [hlr, hjR_right] at hv
    cases h : f jR <;> simp [h, validStep] at hv hjR_ne ⊢
  have htermL : term jL = 3 := by
    simp [term, hjL_left, hfL_P, isSink, w1]
  have htermR : term (jR + 1) = 3 := by
    have hlr : leftVal f (jR + 1) = f jR := by simp [leftVal]
    simp [term, hlr, hfR_P, hjR_right, isSink, w1]
  have hleLR : jL ≤ jR := nz.min'_le jR hjR_mem
  have hneLR : jL ≠ jR + 1 := by omega
  have hsub : ({jL, jR + 1} : Finset ℕ) ⊆ Finset.range (d + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_range]
    rcases hx with rfl | rfl <;> omega
  have hle_sum : ∑ j ∈ ({jL, jR + 1} : Finset ℕ), term j ≤ ∑ j ∈ Finset.range (d + 1), term j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ => hnn j hj
  rw [Finset.sum_pair hneLR, htermL, htermR] at hle_sum
  omega

/-! ## Step 3: Main theorem (D'Angelo–Kos–Riehl sharp degree bound) -/

private lemma no_final_mixed (f : ℕ → Sign) (d : ℕ) (hd : 1 ≤ d)
    (hf_tail : f d = .Z)
    (hvalid : ∀ j ≤ d, validStep (leftVal f j) (f j) .Z = true)
    (hl : f 0 = .P) (hr : f (d-1) = .P)
    (hc : 4 * (((Finset.range (d + 1)).filter fun j => isSink (leftVal f j) (f j) .Z).card : ℤ) -
      phi2 f (d - 1) = 6)
    (i : ℕ) (hi : 0 < i) (hid : i < d) (hs : isSink (leftVal f i) (f i) .Z = true) : False := by
  let term : ℕ → ℤ := fun j =>
    (if isSink (leftVal f j) (f j) .Z then (4 : ℤ) else 0) - w1 (leftVal f j) (f j)
  have hsum :
      4 * (((Finset.range (d + 1)).filter fun j => isSink (leftVal f j) (f j) .Z).card : ℤ) -
        phi2 f (d - 1) = ∑ j ∈ Finset.range (d + 1), term j := by
    have hd1 : d - 1 + 2 = d + 1 := by omega
    have hcard :
        4 * (((Finset.range (d + 1)).filter fun j => isSink (leftVal f j) (f j) .Z).card : ℤ) =
        ∑ j ∈ Finset.range (d + 1), if isSink (leftVal f j) (f j) .Z then (4 : ℤ) else 0 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    unfold phi2
    rw [hd1, hcard, ← Finset.sum_sub_distrib]
  rw [hsum] at hc
  have hnn : ∀ j ∈ Finset.range (d + 1), 0 ≤ term j := by
    intro j hj
    exact final_term_nonneg _ _ (hvalid j (by rw [Finset.mem_range] at hj; omega))
  have h₀ : term 0 = 3 := by simp [term, leftVal, hl, isSink, w1]
  have h₁ : term d = 3 := by
    have he : leftVal f d = .P := by simp [leftVal, show d ≠ 0 by omega, hr]
    simp [term, he, hf_tail, isSink, w1]
  have h₂ : 2 ≤ term i := by
    have hw : w1 (leftVal f i) (f i) ≤ 2 := by
      cases leftVal f i <;> cases f i <;> decide
    dsimp only [term]
    rw [if_pos hs]
    omega
  have hsub : ({i, 0, d} : Finset ℕ) ⊆ Finset.range (d+1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rw [Finset.mem_range]
    omega
  have he : i ∉ ({0,d} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hs' : ∑ j ∈ ({i,0,d} : Finset ℕ), term j ≤ ∑ j ∈ Finset.range (d+1), term j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ => hnn j hj
  rw [Finset.sum_insert he, Finset.sum_pair (show 0 ≠ d by omega), h₀, h₁, hc] at hs'
  omega


set_option maxHeartbeats 2400000 in
theorem shape (r : Bivariate) (hnonneg : ∀ m, 0 ≤ r.coeff m) (hr0 : r.coeff 0 = 0)
    (heval : ∀ x y : ℝ, x + y = 1 → MvPolynomial.eval ![x,y] r = 1)
    (hsharp : (r.totalDegree : ℤ) = 2 * (r.support.card : ℤ) - 3) :
    let d := r.totalDegree
    r.coeff (exp2 0 d) = 1 ∧ r.coeff (exp2 d 0) = 1 ∧
    (∀ i < d, r.coeff (exp2 0 i) = 0 ∧ r.coeff (exp2 i 0) = 0) ∧
    (∀ i : ℕ, 0 < i → i < d → r.coeff (exp2 i (d-i)) = 0) := by
  let c : ℕ → ℕ → ℝ := fun j k => r.coeff (exp2 j k)
  let d : ℕ := r.totalDegree
  have htop_zero : ∀ j ≤ d, qRec c j (d - j) = 0 := qRec_eq_zero_top r hr0 heval
  have hd_pos : 1 ≤ d := by
    by_contra! hd0
    have hd_zero : d = 0 := by omega
    have hr_zero : r = 0 := by
      ext u
      by_cases hu : u = 0
      · subst hu; simp [hr0]
      · by_contra hne
        have hmem : u ∈ r.support := MvPolynomial.mem_support_iff.mpr hne
        have hle : u.sum (fun _ n => n) ≤ d := MvPolynomial.le_totalDegree hmem
        have hsum : u.sum (fun _ n => n) = u 0 + u 1 := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
        have hu0 : u 0 = 0 ∧ u 1 = 0 := by omega
        apply hu
        rw [← exp2_eta u, hu0.1, hu0.2, exp2_zero]
    have h1 := heval 1 0 (by norm_num)
    rw [hr_zero, map_zero] at h1
    norm_num at h1
  let D : ℕ → ℕ → Sign := fun m j => if j ≤ m then sgn (qRec c j (m - j)) else .Z
  have hD_tail : ∀ m, D m (m + 1) = .Z := fun m => if_neg (by omega)
  have hD_top : ∀ j, D d j = .Z := by
    intro j
    unfold D
    split_ifs with hj
    · rw [htop_zero j hj]; simp [sgn]
    · rfl
  have hD_zero : phi2 (D 0) 0 = 2 := by
    unfold phi2
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have h00 : D 0 0 = .P := by simp [D, qRec, sgn]
    have h01 : D 0 1 = .Z := hD_tail 0
    simp [leftVal, h00, h01, w1]
  have hvalid : ∀ m : ℕ, 1 ≤ m → ∀ j ≤ m,
      validStep (leftVal (D (m - 1)) j) (D (m - 1) j) (D m j) = true := by
    intro m hm j hj
    have hq := qRec_eq c j (m - j) (by omega)
    have hc_nn : 0 ≤ c j (m - j) := hnonneg (exp2 j (m - j))
    have hineq : qRec c j (m - j) ≤
        (if j = 0 then 0 else qRec c (j - 1) (m - j)) +
        (if m - j = 0 then 0 else qRec c j (m - j - 1)) := by linarith
    have h1 : leftVal (D (m - 1)) j = sgn (if j = 0 then 0 else qRec c (j - 1) (m - j)) := by
      unfold leftVal D
      by_cases hj0 : j = 0
      · simp [hj0, sgn]
      · simp only [hj0, ↓reduceIte, show j - 1 ≤ m - 1 by omega,
          show m - 1 - (j - 1) = m - j by omega]
    have h2 : D (m - 1) j = sgn (if m - j = 0 then 0 else qRec c j (m - j - 1)) := by
      unfold D
      by_cases hjm : m - j = 0
      · have : ¬ (j ≤ m - 1) := by omega
        simp [hjm, this, sgn]
      · have hle : j ≤ m - 1 := by omega
        simp only [hjm, hle, ↓reduceIte, show m - 1 - j = m - j - 1 by omega]
    have h3 : D m j = sgn (qRec c j (m - j)) := by simp [D, hj]
    rw [h1, h2, h3]
    exact validStep_of_ineq hineq
  have hsink_mem : ∀ m : ℕ, 1 ≤ m → ∀ j ≤ m,
      isSink (leftVal (D (m - 1)) j) (D (m - 1) j) (D m j) = true →
      exp2 j (m - j) ∈ r.support := by
    intro m hm j hj hs
    have hq := qRec_eq c j (m - j) (by omega)
    have h1 : leftVal (D (m - 1)) j = sgn (if j = 0 then 0 else qRec c (j - 1) (m - j)) := by
      unfold leftVal D
      by_cases hj0 : j = 0
      · simp [hj0, sgn]
      · simp only [hj0, ↓reduceIte, show j - 1 ≤ m - 1 by omega,
          show m - 1 - (j - 1) = m - j by omega]
    have h2 : D (m - 1) j = sgn (if m - j = 0 then 0 else qRec c j (m - j - 1)) := by
      unfold D
      by_cases hjm : m - j = 0
      · have : ¬ (j ≤ m - 1) := by omega
        simp [hjm, this, sgn]
      · have hle : j ≤ m - 1 := by omega
        simp only [hjm, hle, ↓reduceIte, show m - 1 - j = m - j - 1 by omega]
    have h3 : D m j = sgn (qRec c j (m - j)) := by simp [D, hj]
    rw [h1, h2, h3] at hs
    have hlt := lt_of_isSink hs
    have hc_pos : 0 < c j (m - j) := by linarith
    exact MvPolynomial.mem_support_iff.mpr (ne_of_gt hc_pos)
  -- At least one P on diagonal d - 1
  have hP_top : ∃ j < d, D (d - 1) j = .P := by
    have hne : r.support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hr0' : r = 0 := MvPolynomial.support_eq_empty.mp hempty
      have h1 := heval 1 0 (by norm_num)
      rw [hr0', map_zero] at h1
      norm_num at h1
    obtain ⟨u, hu_mem, hu_deg⟩ := Finset.exists_mem_eq_sup' hne (fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e)
    have hdu : u 0 + u 1 = d := by
      have hsup : r.totalDegree = r.support.sup' hne (fun s => s.sum fun _ e => e) := by
        rw [MvPolynomial.totalDegree, Finset.sup'_eq_sup]
      have hsum : u.sum (fun _ e => e) = u 0 + u 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      omega
    let j := u 0
    have hj_le : j ≤ d := by omega
    have hc_pos : 0 < c j (d - j) := by
      have hne0 : r.coeff u ≠ 0 := MvPolynomial.mem_support_iff.mp hu_mem
      have hge0 : 0 ≤ r.coeff u := hnonneg u
      have hu_eq : exp2 j (d - j) = u := by
        rw [show d - j = u 1 by omega]
        exact exp2_eta u
      change 0 < r.coeff (exp2 j (d - j))
      rw [hu_eq]
      exact lt_of_le_of_ne hge0 (Ne.symm hne0)
    have hq := qRec_eq c j (d - j) (by omega)
    rw [htop_zero j hj_le] at hq
    have hpos_sum : 0 < (if j = 0 then 0 else qRec c (j - 1) (d - j)) +
        (if d - j = 0 then 0 else qRec c j (d - j - 1)) := by linarith
    by_cases h1 : 0 < (if j = 0 then 0 else qRec c (j - 1) (d - j))
    · have hj0 : j ≠ 0 := by intro h; simp [h] at h1
      simp only [hj0, ↓reduceIte] at h1
      refine ⟨j - 1, by omega, ?_⟩
      simp [D, show j - 1 ≤ d - 1 by omega, show d - 1 - (j - 1) = d - j by omega, sgn, h1]
    · have h2 : 0 < (if d - j = 0 then 0 else qRec c j (d - j - 1)) := by linarith
      have hdj : d - j ≠ 0 := by intro h; simp [h] at h2
      simp only [hdj, ↓reduceIte] at h2
      refine ⟨j, by omega, ?_⟩
      simp [D, show j ≤ d - 1 by omega, show d - 1 - j = d - j - 1 by omega, sgn, h2]
  -- Downward propagation: every diagonal m < d has at least one P
  have hP_all : ∀ k : ℕ, k ≤ d - 1 → ∃ j < d - k, D (d - 1 - k) j = .P := by
    intro k hk
    induction k with
    | zero => simpa using hP_top
    | succ k ih =>
      obtain ⟨j, hj, hDj⟩ := ih (by omega)
      have hv := hvalid (d - 1 - k) (by omega) j (by omega)
      rw [hDj] at hv
      simp only [validStep, Bool.or_eq_true, beq_iff_eq] at hv
      have hsub : d - 1 - k - 1 = d - 1 - (k + 1) := by omega
      rw [hsub] at hv
      rcases hv with hl | hr
      · by_cases hj0 : j = 0
        · simp [leftVal, hj0] at hl
        · simp only [leftVal, hj0, ↓reduceIte] at hl
          exact ⟨j - 1, by omega, hl⟩
      · by_cases hlt : j < d - (k + 1)
        · exact ⟨j, hlt, hr⟩
        · have : D (d - 1 - (k + 1)) j = .Z := by simp [D, show ¬ (j ≤ d - 1 - (k + 1)) by omega]
          rw [this] at hr; cases hr
  have hP_diag : ∀ m < d, ∃ j < m + 1, D m j = .P := by
    intro m hm
    have h := hP_all (d - 1 - m) (by omega)
    simpa [show d - (d - 1 - m) = m + 1 by omega, show d - 1 - (d - 1 - m) = m by omega] using h
  -- Define sink count on diagonal m (1 ≤ m ≤ d)
  let sinksOn (m : ℕ) : ℕ :=
    ((Finset.range (m + 1)).filter fun j => isSink (leftVal (D (m - 1)) j) (D (m - 1) j) (D m j)).card
  -- Telescoping bound on diagonals 1 .. d - 1
  let P (m : ℕ) := penalty (D (m-1)) (D m) m
  have htele : ∀ t ≤ d - 1,
      2 * (t : ℤ) + (∑ m ∈ Finset.Icc 1 t, P m) ≤ phi2 (D t) t - phi2 (D 0) 0 +
        4 * (∑ m ∈ Finset.Icc 1 t, (sinksOn m : ℤ)) := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have hih := ih (by omega)
      have hstep := step_potential_bound (D t) (D (t + 1)) (t + 1)
        (hD_tail t) (hD_tail (t + 1)) (hvalid (t + 1) (by omega)) (hP_diag t (by omega))
      have hIcc : ∑ m ∈ Finset.Icc 1 (t + 1), (sinksOn m : ℤ) =
          (∑ m ∈ Finset.Icc 1 t, (sinksOn m : ℤ)) + (sinksOn (t + 1) : ℤ) := by
        rw [show Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp), add_comm]
      have hpcc : ∑ m ∈ Finset.Icc 1 (t+1), P m = (∑ m ∈ Finset.Icc 1 t, P m) + P (t+1) := by
        rw [show Finset.Icc 1 (t+1) = insert (t+1) (Finset.Icc 1 t) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp), add_comm]
      rw [hIcc, hpcc]
      push_cast
      have hpn : P (t+1) = penalty (D t) (D (t+1)) (t+1) := rfl
      rw [hpn]
      simp only [sinksOn, Nat.add_sub_cancel] at hstep ⊢
      linarith
  have hmid := htele (d - 1) le_rfl
  rw [hD_zero] at hmid
  have hfin : 6 ≤ 4 * (sinksOn d : ℤ) - phi2 (D (d - 1)) (d - 1) := by
    have hv_d : ∀ j ≤ d, validStep (leftVal (D (d - 1)) j) (D (d - 1) j) .Z = true := by
      intro j hj
      have := hvalid d hd_pos j hj
      rwa [hD_top j] at this
    have hP_d : ∃ j < d, D (d - 1) j = .P := hP_top
    have hf := final_potential_bound (D (d - 1)) d hd_pos
      (by simpa [show d - 1 + 1 = d by omega] using hD_tail (d - 1)) hv_d hP_d
    have hEq : sinksOn d =
        ((Finset.range (d + 1)).filter fun j => isSink (leftVal (D (d - 1)) j) (D (d - 1) j) .Z).card := by
      simp only [sinksOn, hD_top]
    rwa [← hEq] at hf
  have hIcc : ∑ m ∈ Finset.Icc 1 d, (sinksOn m : ℤ) =
      (∑ m ∈ Finset.Icc 1 (d - 1), (sinksOn m : ℤ)) + (sinksOn d : ℤ) := by
    rw [show Finset.Icc 1 d = insert d (Finset.Icc 1 (d - 1)) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp; omega), add_comm]
  let S := (Finset.Icc 1 d).sigma fun m =>
    (Finset.range (m + 1)).filter fun j => isSink (leftVal (D (m - 1)) j) (D (m - 1) j) (D m j)
  have hScard : S.card = ∑ m ∈ Finset.Icc 1 d, sinksOn m := by
    rw [Finset.card_sigma]
  let f : (Σ _ : ℕ, ℕ) → (Fin 2 →₀ ℕ) := fun p => exp2 p.2 (p.1 - p.2)
  have hmaps : ∀ p ∈ S, f p ∈ r.support := by
    intro p hp
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hp
    exact hsink_mem p.1 hp.1.1 p.2 (by omega) hp.2.2
  have hinj : Set.InjOn f S := by
    intro p hp q hq heq
    rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hp hq
    obtain ⟨h2, h12⟩ := exp2_inj heq
    have h1 : p.1 = q.1 := by omega
    cases p; cases q
    dsimp only at h1 h2
    subst h1; subst h2; rfl
  have hp_nonneg : ∀ m ∈ Finset.Icc 1 (d-1), 0 ≤ P m :=
    fun m _ => penalty_nonneg _ _ _
  have hpn := Finset.sum_nonneg hp_nonneg
  have hc : (S.image f).card = ∑ m ∈ Finset.Icc 1 d, sinksOn m := by
    rw [Finset.card_image_of_injOn hinj, hScard]
  have hs : S.image f ⊆ r.support := Finset.image_subset_iff.mpr hmaps
  have hcard : ((S.image f).card : ℤ) =
      (∑ m ∈ Finset.Icc 1 d, (sinksOn m : ℤ)) := by exact_mod_cast hc
  rw [hIcc] at hcard
  change (d : ℤ) = 2 * (r.support.card : ℤ) - 3 at hsharp
  have hle := Finset.card_le_card hs
  have hsurj : S.image f = r.support :=
    Finset.eq_of_subset_of_card_le hs (by omega)
  have hpen : (∑ m ∈ Finset.Icc 1 (d-1), P m) = 0 := by omega
  have hlast : 4 * (sinksOn d : ℤ) - phi2 (D (d-1)) (d-1) = 6 := by omega
  have sink (m j : ℕ) (hj : j ≤ m) (h : c j (m-j) ≠ 0) :
      isSink (leftVal (D (m-1)) j) (D (m-1) j) (D m j) = true := by
    have hmem : exp2 j (m-j) ∈ S.image f :=
      hsurj.symm ▸ (MvPolynomial.mem_support_iff.mpr h : exp2 j (m-j) ∈ r.support)
    obtain ⟨⟨m',j'⟩, hm, he⟩ := Finset.mem_image.mp hmem
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hm
    dsimp only [f] at hm he
    obtain ⟨e₁,e₂⟩ := exp2_inj he
    have eq : m' = m := by omega
    subst m'
    subst j'
    exact hm.2.2
  have hzero : ∀ m < d, c 0 m = 0 ∧ c m 0 = 0 := by
    intro m hm
    by_cases hz : m = 0
    · simp [hz, c, exp2_zero, hr0]
    have hp := Finset.single_le_sum hp_nonneg
      (show m ∈ Finset.Icc 1 (d-1) from Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    rw [hpen] at hp
    unfold P penalty at hp
    constructor
    · by_contra h
      have hs := sink m 0 (by omega) (by simpa using h)
      simp only [leftVal, ↓reduceIte] at hs
      rw [if_pos hs] at hp
      split_ifs at hp <;> omega
    · by_contra h
      have hs := sink m m le_rfl (by simpa using h)
      have hz' : D (m-1) m = .Z := by simp [D, show ¬ m ≤ m-1 by omega]
      rw [hz'] at hs
      rw [if_pos hs] at hp
      split_ifs at hp <;> omega

  have sides : ∀ m < d, qRec c 0 m = 1 ∧ qRec c m 0 = 1 := by
    intro m hm
    induction m with
    | zero => simp [qRec]
    | succ m ih =>
      obtain ⟨hL, hR⟩ := ih (by omega)
      obtain ⟨l,r'⟩ := hzero (m+1) hm
      simp [qRec, l, r', hL, hR]
  obtain ⟨sideL, sideR⟩ := sides (d-1) (by omega)
  have htopL : c 0 d = 1 := by
    have h := htop_zero 0 (by omega)
    simp only [Nat.sub_zero] at h
    rw [qRec_eq _ 0 d (by omega)] at h
    simp only [↓reduceIte, if_neg (show d ≠ 0 by omega), sideL] at h
    linarith
  have htopR : c d 0 = 1 := by
    have h := htop_zero d le_rfl
    simp only [Nat.sub_self] at h
    rw [qRec_eq _ d 0 (by omega)] at h
    simp only [↓reduceIte, if_neg (show d ≠ 0 by omega), sideR] at h
    linarith
  refine ⟨htopL, htopR, hzero, ?_⟩
  intro i hi hid
  by_contra h
  have hs := sink d i hid.le h
  rw [hD_top] at hs
  have hf : D (d-1) d = .Z := by simp [D, show ¬ d ≤ d-1 by omega]
  have hl : D (d-1) 0 = .P := by simp [D, sgn, sideL]
  have hr : D (d-1) (d-1) = .P := by simp [D, sgn, sideR]
  have hv : ∀ j ≤ d, validStep (leftVal (D (d-1)) j) (D (d-1) j) .Z = true := by
    intro j hj
    simpa only [hD_top] using hvalid d hd_pos j hj
  simp only [sinksOn, hD_top] at hlast
  exact no_final_mixed (D (d-1)) d hd_pos hf hv hl hr hlast i hi hid hs


open Finset

/-- Homogenizing an identity on x+y=1 through d levels of the Pascal recurrence.
The coefficients may have either sign, and d is only an upper bound. -/
def GridHom : Prop :=
  ∀ (p : Bivariate) (d : ℕ), 0 < d → p.coeff 0 = 0 →
    (∀ x y : ℝ, x + y = 1 → MvPolynomial.eval ![x,y] p = 1) →
    (∀ m ∈ p.support, m 0 + m 1 ≤ d) →
    ∃ V : ℕ → ℕ → ℝ, V 0 0 = 1 ∧ (∀ i ≤ d, V d i = 0) ∧
      ∀ n < d, ∀ i ≤ n+1, V (n+1) i =
        (if i = 0 then V n 0 else if i = n+1 then V n n else V n (i-1) + V n i) -
          p.coeff (Finsupp.single 0 i + Finsupp.single 1 (n+1-i))

theorem homogeneous_rows : GridHom := by
  intro p d hd hp he hb
  let c (i j : ℕ) := p.coeff (exp2 i j)
  let V (n i : ℕ) := qRec c i (n-i)
  have hbound : p.totalDegree ≤ d := by
    unfold MvPolynomial.totalDegree
    apply Finset.sup_le
    intro m hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two]
    exact hb m hm
  have step (n i : ℕ) (hi : i ≤ n+1) : V (n+1) i =
      (if i = 0 then V n 0 else if i = n+1 then V n n else V n (i-1) + V n i) -
        c i (n+1-i) := by
    unfold V
    rw [qRec_eq _ i (n+1-i) (by omega)]
    by_cases h : i = 0
    · subst i; simp
    by_cases h' : i = n+1
    · subst i; simp
    simp [h,h',show n+1-i ≠ 0 by omega,show n-(i-1) = n+1-i by omega,
      show n+1-i-1=n-i by omega]
  refine ⟨V,by simp [V,qRec],?_,fun n _ i hi => step n i hi⟩
  clear hb hd
  induction d,hbound using Nat.le_induction with
  | base => exact qRec_eq_zero_top p hp he
  | succ n hn ih =>
    intro i hi
    have ec : c i (n+1-i) = 0 := by
      by_contra h
      have hmem : exp2 i (n+1-i) ∈ p.support := MvPolynomial.mem_support_iff.mpr h
      have hle := MvPolynomial.le_totalDegree hmem
      rw [exp2_sum] at hle
      omega
    rw [step n i hi,ec,sub_zero]
    split_ifs
    · exact ih 0 (by omega)
    · exact ih n le_rfl
    · rw [ih (i-1) (by omega),ih i (by omega),add_zero]


/-! ## Affine coefficient pairs and their signs at both ends of the real line -/

abbrev Pair := ℝ × ℝ
noncomputable def sign (e : Bool) (a : Pair) : Bool :=
  if a.2 = 0 then decide (a.1 < 0) else if e then decide (a.2 < 0) else decide (0 < a.2)

def distB (a b : Bool) : ℕ := if a = b then 0 else 1

noncomputable def stepCost (a b : Pair) : ℕ :=
  distB (sign true a) (sign true b) + distB (sign false a) (sign false b)

lemma dtriB : ∀ a b c, distB a c ≤ distB a b + distB b c := by decide
lemma dtri (a b c : Pair) : stepCost a c ≤ stepCost a b + stepCost b c := by
  unfold stepCost
  have h (e : Bool) := dtriB (sign e a) (sign e b) (sign e c)
  have := h true
  have := h false
  omega

lemma dsymm (a b : Pair) : stepCost a b = stepCost b a := by
  simp [stepCost,distB,eq_comm]

lemma dzero (a : Pair) : stepCost a a = 0 := by simp [stepCost,distB]

lemma dup (a b : Pair) : stepCost a b ≤ 2 := by
  unfold stepCost distB
  split_ifs <;> omega

lemma dop (a : Pair) : sign true a = sign false a ↔ a.2 = 0 := by
  rcases lt_trichotomy a.2 0 with h|h|h
  · simp [sign,h.ne,h,not_lt.mpr h.le]
  · simp [sign,h]
  · simp [sign,h.ne',h,not_lt.mpr h.le]

lemma dsave (a b : Pair) (h : (a.2 = 0 ∧ b.2 ≠ 0) ∨ (a.2 ≠ 0 ∧ b.2 = 0)) :
    stepCost a b ≤ 1 := by
  simp only [Ne, ← dop] at h
  have aux : ∀ i j k l : Bool, ((i=j ∧ k≠l) ∨ (i≠j ∧ k=l)) →
      distB i k + distB j l ≤ 1 := by decide
  exact aux _ _ _ _ h

lemma sign_plus (e : Bool) (a b : Pair) (h : sign e a = sign e b) :
    sign e (a+b) = sign e a := by
  cases e <;> simp only [sign,Prod.fst_add,Prod.snd_add,Bool.false_eq_true,
    ↓reduceIte] at * <;>
    split_ifs at * <;> simp only [decide_eq_decide] at h ⊢ <;> grind

lemma dplus (a b : Pair) : stepCost a (a+b) + stepCost (a+b) b = stepCost a b := by
  have aux : ∀ i j k : Bool, (i=k → j=i) → distB i j + distB j k = distB i k := by decide
  have H (e : Bool) := aux _ _ _ (sign_plus e a b)
  unfold stepCost
  have := H true
  have := H false
  omega

noncomputable def pas (a : ℕ → Pair) (n i : ℕ) : Pair :=
  if i = 0 then a 0 else if i = n+1 then a n else a (i-1) + a i

noncomputable def var (a : ℕ → Pair) (n : ℕ) : ℕ :=
  ∑ i ∈ range n, stepCost (a i) (a (i+1))

lemma pas_var (a : ℕ → Pair) (n : ℕ) : var (pas a n) (n+1) ≤ var a n := by
  let b := pas a n
  calc
    _ ≤ ∑ i ∈ range (n+1), (stepCost (b i) (a i) + stepCost (a i) (b (i+1))) :=
      sum_le_sum (fun i _ => dtri _ _ _)
    _ = var a n := by
      rw [sum_add_distrib,sum_range_succ' (fun i => stepCost (b i) (a i)),
        sum_range_succ (fun i => stepCost (a i) (b (i+1)))]
      rw [show b 0 = a 0 by simp [b,pas], show b (n+1) = a n by simp [b,pas],
        dzero,dzero,add_zero,add_zero,add_comm,← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [show b (i+1) = a i + a (i+1) by simp [b,pas,show i ≠ n by omega]]
      exact dplus _ _

lemma edit_var (a b : ℕ → Pair) (n : ℕ) :
    var b n ≤ var a n + 2 * ∑ i ∈ range (n+1), stepCost (a i) (b i) := by
  let u (i : ℕ) := stepCost (a i) (b i)
  calc
    _ ≤ ∑ i ∈ range n, (stepCost (a i) (a (i+1)) + u i + u (i+1)) := by
      apply sum_le_sum
      intro i _
      have h := dtri (b i) (a i) (b (i+1))
      rw [dsymm (b i) (a i)] at h
      have g := dtri (a i) (a (i+1)) (b (i+1))
      unfold u
      omega
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib]
      change var a n + ∑ i ∈ range n, u i + ∑ i ∈ range n, u (i+1) ≤
        var a n + 2 * ∑ i ∈ range (n+1), u i
      have h := sum_range_succ u n
      have g := sum_range_succ' u n
      omega

/-! ## Every nonconstant perturbation forces at least three one-sign edits -/

abbrev Grid := ℕ → ℕ → Pair
abbrev Slot := Σ _ : ℕ, ℕ

def sites (D : ℕ) : Finset Slot :=
  (range D).sigma fun n => range (n+2)

noncomputable def before (A : Grid) (s : Slot) := pas (A s.1) s.1 s.2
noncomputable def after (A : Grid) (s : Slot) := A (s.1+1) s.2

def transition (a b : Pair) : Prop :=
  (a.2 = 0 ∧ b.2 ≠ 0) ∨ (a.2 ≠ 0 ∧ b.2 = 0)

noncomputable def changes (A : Grid) (D : ℕ) : Finset Slot := by
  classical
  exact (sites D).filter fun s => before A s ≠ after A s

noncomputable def saved (A : Grid) (D : ℕ) : Finset Slot := by
  classical
  exact (sites D).filter fun s => transition (before A s) (after A s)

lemma total_cost (A : Grid) (D : ℕ) :
    var (A D) D + 2 * (saved A D).card ≤ 4 * (changes A D).card := by
  classical
  let c (s : Slot) := stepCost (before A s) (after A s)
  have h : var (A D) D ≤ 2 * ∑ s ∈ sites D, c s := by
    unfold sites
    rw [sum_sigma]
    induction D with
    | zero => simp [var]
    | succ n ih =>
      have e := edit_var (pas (A n) n) (A (n+1)) (n+1)
      have b := pas_var (A n) n
      rw [sum_range_succ]
      change var (A (n+1)) (n+1) ≤ var (pas (A n) n) (n+1) +
        2 * ∑ i ∈ range (n+2), c ⟨n,i⟩ at e
      omega
  have b : ∑ s ∈ sites D, c s + (saved A D).card ≤ 2 * (changes A D).card := by
    unfold saved changes
    have cnt (p : Slot → Prop) [DecidablePred p] :
        ((sites D).filter p).card = ∑ s ∈ sites D, if p s then (1:ℕ) else 0 := by
      rw [← sum_filter]; simp
    rw [cnt,cnt,← sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro s _
    unfold c
    by_cases hs : before A s = after A s
    · simp [hs,dzero,transition]
    rw [if_pos hs]
    split_ifs with ht
    · have e := dsave _ _ ht
      omega
    · have e := dup (before A s) (after A s)
      omega
  omega

lemma pas_zero (a : ℕ → Pair) (n i : ℕ) (hi : i ≤ n+1)
    (h : ∀ j ≤ n, (a j).2 = 0) : (pas a n i).2 = 0 := by
  unfold pas
  split_ifs <;> simp [h _ (show i-1 ≤ n by omega),h 0 (by omega),h n le_rfl]
  exact h i (by omega)

lemma pas_two (a : ℕ → Pair) (n : ℕ) (nz : ∃ i ≤ n, (a i).2 ≠ 0) :
    ∃ i j : ℕ, i < j ∧ j ≤ n+1 ∧ (pas a n i).2 ≠ 0 ∧ (pas a n j).2 ≠ 0 := by
  let S := (range (n+1)).filter fun i => (a i).2 ≠ 0
  have hs : S.Nonempty := by
    obtain ⟨i,hi,he⟩ := nz
    exact ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),he⟩⟩
  let i := S.min' hs
  let j := S.max' hs
  have hi : i ∈ S := min'_mem _ _
  have hj : j ∈ S := max'_mem _ _
  have hij : i ≤ j := min'_le _ _ hj
  obtain ⟨hi1,hi2⟩ := mem_filter.mp hi
  obtain ⟨hj1,hj2⟩ := mem_filter.mp hj
  rw [mem_range] at hi1 hj1
  refine ⟨i,j+1,by omega,by omega,?_,?_⟩
  · by_cases h : i = 0
    · simpa [pas,h] using hi2
    have e : (a (i-1)).2 = 0 := by
      by_contra he
      have : i ≤ i-1 := min'_le S _ (mem_filter.mpr ⟨mem_range.mpr (by omega),he⟩)
      omega
    simpa [pas,h,show i ≠ n+1 by omega,e] using hi2
  · by_cases h : j = n
    · simpa [pas,h] using hj2
    have e : (a (j+1)).2 = 0 := by
      by_contra he
      have : j+1 ≤ j := le_max' S _ (mem_filter.mpr ⟨mem_range.mpr (by omega),he⟩)
      omega
    simpa [pas,h,e] using hj2

lemma three_savings (A : Grid) (D : ℕ) (h0 : (A 0 0).2 = 0)
    (hD : ∀ i ≤ D, (A D i).2 = 0)
    (hnz : ∃ n ≤ D, ∃ i ≤ n, (A n i).2 ≠ 0) : 3 ≤ (saved A D).card := by
  classical
  let S := (range (D+1)).filter fun n => ∃ i ≤ n, (A n i).2 ≠ 0
  have hs : S.Nonempty := by
    obtain ⟨i,hi,he⟩ := hnz
    exact ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),he⟩⟩
  let l := S.min' hs
  let h := S.max' hs
  have hl : l ∈ S := min'_mem _ _
  have hh : h ∈ S := max'_mem _ _
  have hlh : l ≤ h := min'_le _ _ hh
  obtain ⟨hl1,i,hi,hl2⟩ := mem_filter.mp hl
  obtain ⟨hh1,hh2⟩ := mem_filter.mp hh
  rw [mem_range] at hl1 hh1
  have hl0 : l ≠ 0 := by
    intro e
    exact hl2 (by rw [e,show i = 0 by omega]; exact h0)
  have hhd : h < D := by
    by_contra! he
    obtain ⟨j,hj,hz⟩ := hh2
    exact hz (by rw [show h = D by omega]; exact hD j (by omega))
  have pre : (pas (A (l-1)) (l-1) i).2 = 0 := by
    apply pas_zero _ _ _ (by omega)
    intro j hj
    by_contra he
    have : l ≤ l-1 := min'_le S _ (mem_filter.mpr ⟨mem_range.mpr (by omega),j,hj,he⟩)
    omega
  have post : ∀ j ≤ h+1, (A (h+1) j).2 = 0 := by
    intro j hj
    by_contra he
    have : h+1 ≤ h := le_max' S _ (mem_filter.mpr ⟨mem_range.mpr (by omega),j,hj,he⟩)
    omega
  obtain ⟨j,k,hjk,hk,ej,ek⟩ := pas_two _ _ hh2
  let u : Slot := ⟨l-1,i⟩
  let v : Slot := ⟨h,j⟩
  let w : Slot := ⟨h,k⟩
  have hu : u ∈ saved A D := by
    apply mem_filter.mpr
    refine ⟨mem_sigma.mpr ⟨mem_range.mpr ?_,mem_range.mpr ?_⟩,Or.inl ⟨pre,?_⟩⟩
    · dsimp [u]; omega
    · dsimp [u]; omega
    · simpa only [after,u,show l-1+1=l by omega] using hl2
  have hv : v ∈ saved A D :=
    mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_range.mpr hhd,mem_range.mpr (show j < h+2 by omega)⟩,
      Or.inr ⟨ej,post j (by omega)⟩⟩
  have hw : w ∈ saved A D :=
    mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_range.mpr hhd,mem_range.mpr (show k < h+2 by omega)⟩,
      Or.inr ⟨ek,post k hk⟩⟩
  have huv : u ≠ v := fun e => (show l-1 ≠ h by omega) (congrArg Sigma.fst e)
  have huw : u ≠ w := fun e => (show l-1 ≠ h by omega) (congrArg Sigma.fst e)
  have hvw : v ≠ w := fun e => hjk.ne (congrArg (fun s : Slot => s.2) e)
  have sub : ({u,v,w} : Finset Slot) ⊆ saved A D := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> assumption
  have hb := card_le_card sub
  simpa [huv,huw,hvw] using hb

/-! ## Construct the grid and bound its changes by the number of mixed slots -/

def rows (A : Grid) (r q : Bivariate) (d : ℕ) : Prop :=
  A 0 0 = (1,0) ∧ (∀ i ≤ d, A d i = (0,0)) ∧
  ∀ n < d, ∀ i ≤ n+1, A (n+1) i = pas (A n) n i -
      (r.coeff (exp2 i (n+1-i)),q.coeff (exp2 i (n+1-i)))

lemma make_grid (hom : GridHom) (r q : Bivariate) (d : ℕ) (hd : 0 < d)
    (hr : r.coeff 0 = 0) (hq : q.coeff 0 = 0)
    (her : ∀ x y : ℝ, x+y=1 → MvPolynomial.eval ![x,y] r = 1)
    (heq : ∀ x y : ℝ, x+y=1 → MvPolynomial.eval ![x,y] q = 0)
    (br : ∀ m ∈ r.support, m 0 + m 1 ≤ d)
    (bq : ∀ m ∈ q.support, m 0 + m 1 ≤ d) :
    ∃ A, rows A r q d := by
  obtain ⟨U,hU,eU,fU⟩ := hom r d hd hr her br
  obtain ⟨V,hV,eV,fV⟩ := hom (r+q) d hd (by simp [hr,hq])
    (fun x y h => by rw [map_add,her x y h,heq x y h,add_zero])
    (fun m hm => by
      by_cases h : m ∈ r.support
      · exact br m h
      exact bq m (by
        rw [MvPolynomial.mem_support_iff,coeff_add] at hm
        rw [MvPolynomial.mem_support_iff] at h ⊢
        simpa [not_ne_iff.mp h] using hm))
  let A : Grid := fun n i => (U n i,V n i-U n i)
  refine ⟨A, by simp [A,hU,hV],fun i hi => by simp [A,eU i hi,eV i hi],?_⟩
  intro n hn i hi
  ext <;> simp only [A,pas,Prod.fst_sub,Prod.snd_sub,fU n hn i hi,fV n hn i hi,
    coeff_add,exp2] <;> split_ifs <;> simp <;> ring

lemma grid_budget (A : Grid) (r q : Bivariate) (D : ℕ) (h : rows A r q (D+1))
    (extra : Fin 2 →₀ ℕ) (hsub : q.support ⊆ insert extra r.support)
    (hL : r.coeff (exp2 0 (D+1)) = 1) (hR : r.coeff (exp2 (D+1) 0) = 1) :
    (changes A D).card + 2 ≤ r.support.card + 1 := by
  classical
  let L := exp2 0 (D+1)
  let R := exp2 (D+1) 0
  let S := insert extra r.support
  have hL' : L ∈ S := mem_insert_of_mem (MvPolynomial.mem_support_iff.mpr (by
    change r.coeff (exp2 0 (D+1)) ≠ 0
    rw [hL]; norm_num))
  have hR' : R ∈ S := mem_insert_of_mem (MvPolynomial.mem_support_iff.mpr (by
    change r.coeff (exp2 (D+1) 0) ≠ 0
    rw [hR]; norm_num))
  have hRL : R ∈ S.erase L := mem_erase.mpr ⟨fun e => by
    have := (exp2_inj e).1; omega,hR'⟩
  let f (p : Slot) := exp2 p.2 (p.1 + 1 - p.2)
  have b : (changes A D).card ≤ ((S.erase L).erase R).card := by
    apply card_le_card_of_injOn f
    · intro p hp
      obtain ⟨hu,hv⟩ := mem_filter.mp hp
      rw [sites,mem_sigma,mem_range,mem_range] at hu
      have hmem : f p ∈ S := by
        by_contra he
        have hq : q.coeff (f p) = 0 := not_ne_iff.mp fun hq =>
          he (hsub (MvPolynomial.mem_support_iff.mpr hq))
        have hr : r.coeff (f p) = 0 := not_ne_iff.mp fun hr =>
          he (mem_insert_of_mem (MvPolynomial.mem_support_iff.mpr hr))
        apply hv
        unfold before after
        rw [h.2.2 p.1 (by omega) p.2 (by omega)]
        unfold f at hr hq
        rw [hr,hq, show ((0,0):Pair) = 0 from rfl, sub_zero]
      refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,hmem⟩⟩ <;> intro he
      · obtain ⟨a,b⟩ := exp2_inj he
        omega
      · obtain ⟨a,b⟩ := exp2_inj he
        omega
    · intro p hp s hs heq
      rw [mem_coe,changes,mem_filter,sites,mem_sigma,mem_range,mem_range] at hp hs
      obtain ⟨a,b⟩ := exp2_inj heq
      have c : p.1 = s.1 := by omega
      cases p; cases s
      dsimp only at a c
      subst c; subst a; rfl
  have h1 := card_erase_add_one hRL
  have h2 := card_erase_add_one hL'
  have h3 : S.card ≤ r.support.card + 1 := card_insert_le _ _
  omega

lemma axis_zero (A : Grid) (r q : Bivariate) (D : ℕ) (h : rows A r q (D+1))
    (extra : Fin 2 →₀ ℕ) (hsub : q.support ⊆ insert extra r.support)
    (pure : ∀ i < D+1, r.coeff (exp2 0 i) = 0 ∧ r.coeff (exp2 i 0) = 0)
    (n : ℕ) (hn : n ≤ D) :
    (extra 0 ≠ 0 → (A n 0).2 = 0) ∧ (extra 1 ≠ 0 → (A n n).2 = 0) := by
  induction n with
  | zero => simp [h.1]
  | succ n ih =>
    obtain ⟨hi,hj⟩ := ih (by omega)
    obtain ⟨hr,hs⟩ := pure (n+1) (by omega)
    constructor
    · intro he
      have hz : q.coeff (exp2 0 (n+1)) = 0 := by
        by_contra hnz
        rcases mem_insert.mp (hsub (MvPolynomial.mem_support_iff.mpr hnz)) with e|e
        · exact he (by rw [← e,exp2_apply_zero])
        · exact MvPolynomial.mem_support_iff.mp e hr
      rw [h.2.2 n (by omega) 0 (by omega)]
      simp [pas,hi he,hz]
    · intro he
      have hz : q.coeff (exp2 (n+1) 0) = 0 := by
        by_contra hnz
        rcases mem_insert.mp (hsub (MvPolynomial.mem_support_iff.mpr hnz)) with e|e
        · exact he (by rw [← e,exp2_apply_one])
        · exact MvPolynomial.mem_support_iff.mp e hs
      rw [h.2.2 n (by omega) (n+1) le_rfl]
      simp [pas,hj he,hz]

lemma grid_terminal (A : Grid) (r q : Bivariate) (D : ℕ) (h : rows A r q (D+1))
    (extra : Fin 2 →₀ ℕ) (he : extra ≠ 0) (hsub : q.support ⊆ insert extra r.support)
    (hL : r.coeff (exp2 0 (D+1)) = 1)
    (pure : ∀ i < D+1, r.coeff (exp2 0 i) = 0 ∧ r.coeff (exp2 i 0) = 0)
    (mix : ∀ i, 0 < i → i < D+1 → r.coeff (exp2 i (D+1-i)) = 0) :
    (∀ i ≤ D, (A D i).2 = 0) ∧ var (A D) D = 2*D := by
  have et (i : ℕ) (hi : i ≤ D+1) :
      pas (A D) D i = (r.coeff (exp2 i (D+1-i)),q.coeff (exp2 i (D+1-i))) := by
    have e := h.2.2 D (by omega) i hi
    rw [h.2.1 i hi] at e
    exact sub_eq_zero.mp e.symm
  have hz : ∀ i ≤ D, (A D i).2 = 0 := by
    by_contra! hnz
    obtain ⟨i,j,hij,hj,ei,ej⟩ := pas_two _ D hnz
    obtain ⟨h0,h1⟩ := axis_zero A r q D h extra hsub pure D le_rfl
    let key := if extra 1 = 0 then D+1 else extra 0
    have uniq (k : ℕ) (hk : k ≤ D+1) (e : (pas (A D) D k).2 ≠ 0) : k = key := by
      by_cases h0k : k = 0
      · subst k
        have hz : extra 0 = 0 := by
          by_contra ht
          exact e (by simp [pas,h0 ht])
        have hy : extra 1 ≠ 0 := by
          intro hy
          exact he (by rw [← exp2_eta extra,hz,hy,exp2_zero])
        simp [key,hy,hz]
      by_cases h1k : k = D+1
      · subst k
        have hy : extra 1 = 0 := by
          by_contra ht
          exact e (by simp [pas,h1 ht])
        simp [key,hy]
      rw [et k hk] at e
      change q.coeff (exp2 k (D+1-k)) ≠ 0 at e
      rcases mem_insert.mp (hsub (MvPolynomial.mem_support_iff.mpr e)) with hke|hke
      · simp [key,← hke,exp2_apply_zero,exp2_apply_one,show D+1-k ≠ 0 by omega]
      · exact (MvPolynomial.mem_support_iff.mp hke (mix k (by omega) (by omega))).elim
    exact hij.ne ((uniq i (by omega) ei).trans (uniq j hj ej).symm)
  have alt : ∀ i ≤ D, (A D i).1 = (-1:ℝ)^i := by
    intro i hi
    induction i with
    | zero =>
      have e := congrArg Prod.fst (et 0 (by omega))
      simpa [pas,hL] using e
    | succ i ih =>
      have e := congrArg Prod.fst (et (i+1) (by omega))
      rw [mix (i+1) (by omega) (by omega)] at e
      simp [pas,show i ≠ D by omega] at e
      rw [pow_succ,← ih (by omega)]
      linarith
  refine ⟨hz,?_⟩
  unfold var
  calc
    _ = ∑ _i ∈ range D, 2 := by
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      have hu : (-1:ℝ)^i ≠ 0 := pow_ne_zero _ (by norm_num)
      have hv := alt i hi.le
      have hw := alt (i+1) (by omega)
      rw [pow_succ] at hw
      rcases lt_or_gt_of_ne hu with hneg|hpos
      · simp [stepCost,sign,hz i hi.le,hz (i+1) (by omega),hv,hw,hneg,
          not_lt.mpr (neg_nonneg.mpr hneg.le),distB]
      · simp [stepCost,sign,hz i hi.le,hz (i+1) (by omega),hv,hw,
          not_lt.mpr hpos.le,hpos,distB]
    _ = _ := by simp [mul_comm]

lemma grid_nonzero (A : Grid) (r q : Bivariate) (D : ℕ) (h : rows A r q (D+1))
    (hn : q ≠ 0) (hq : q.coeff 0 = 0)
    (bq : ∀ m ∈ q.support, m 0 + m 1 ≤ D+1) :
    ∃ n ≤ D, ∃ i ≤ n, (A n i).2 ≠ 0 := by
  by_contra! hz
  apply hn
  ext m
  rw [MvPolynomial.coeff_zero]
  by_contra hnz
  have hdeg := bq m (MvPolynomial.mem_support_iff.mpr hnz)
  have hp : 0 < m 0 + m 1 := by
    by_contra! he
    exact hnz (by rw [← exp2_eta m,show m 0 = 0 by omega,show m 1 = 0 by omega,exp2_zero,hq])
  obtain ⟨n,hn⟩ : ∃ n : ℕ, m 0 + m 1 = n+1 := ⟨m 0 + m 1 - 1,by omega⟩
  have e := congrArg Prod.snd (h.2.2 n (by omega) (m 0) (by omega))
  have eh : (A (n+1) (m 0)).2 = 0 := by
    by_cases en : n = D
    · subst n
      rw [h.2.1 (m 0) (by omega)]
    exact hz (n+1) (by omega) _ (by omega)
  have el := pas_zero (A n) n (m 0) (by omega) (hz n (by omega))
  simp only [Prod.snd_sub,eh,el,show n+1-m 0=m 1 by omega,exp2_eta] at e
  exact hnz (by linarith)

theorem independent : OMA.R_oeis_a143109_R1.H2 := by
  intro r hnonneg hr her hd _ extra _ he heb q hsub heq
  obtain ⟨hL,hR,pure,mix⟩ := shape r hnonneg hr her hd
  have br : ∀ m ∈ r.support, m 0 + m 1 ≤ r.totalDegree := by
    intro m hm
    have h := MvPolynomial.le_totalDegree hm
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
  have bq : ∀ m ∈ q.support, m 0 + m 1 ≤ r.totalDegree := by
    intro m hm
    rcases mem_insert.mp (hsub hm) with e|e
    · rwa [e]
    exact br _ e
  have hq : q.coeff 0 = 0 := by
    by_contra hn
    rcases mem_insert.mp (hsub (MvPolynomial.mem_support_iff.mpr hn)) with e|e
    · exact he e.symm
    exact MvPolynomial.mem_support_iff.mp e hr
  obtain ⟨A,h⟩ := make_grid homogeneous_rows r q r.totalDegree (by omega) hr hq her heq br bq
  obtain ⟨D,hd'⟩ : ∃ D : ℕ, r.totalDegree = D+1 := ⟨r.totalDegree-1,by omega⟩
  rw [hd'] at h hL hR pure mix bq
  have b := grid_budget A r q D h extra hsub hL hR
  obtain ⟨hz,hv⟩ := grid_terminal A r q D h extra he hsub hL pure mix
  by_contra hn
  have hs := three_savings A D (by rw [h.1]) hz (grid_nonzero A r q D h hn hq bq)
  have hc := total_cost A D
  omega

end OMA.P_oeis_a143109_R1_H2

theorem OMA.solution : OMA.R_oeis_a143109_R1.H2 :=
  OMA.P_oeis_a143109_R1_H2.independent

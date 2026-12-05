import OMAStatements.S_mo_514984

/-!
Proof of `OMA.S_mo_514984.main`:
1. Using the dual-polynomial algebra `TrivSqZeroExt (Polynomial ℚ) (Polynomial ℚ)` and the
   homomorphism sending `(X 0, X 1)` to `(ε, X)`, we track the `u`-linear part of the
   iteration `law g m` modulo `X^m`, proving `alpha g m 1 = reciprocal g (m - 1)` for every `g`.
2. If `m` is prime, `divisor m = m` and `b i = 0` for `i ≠ 1` forces `b 1 = 1`, giving the identity.
3. Conversely, testing `g r = if r = m - 1 then 1 else 0` yields `reciprocal g (m - 1) = -(m : ℚ)`
   and `alpha g m i = -(m.choose i : ℚ)` via degree-truncation modulo total degree `m + 1`,
   forcing `divisor m = m`, which fails for every composite `m ≥ 2` by `p`-adic valuation
   comparison on `Nat.choose m (p^k)` (when `p^k < m`) or `Nat.choose m p` (when `m = p^k`).
-/

namespace OMA.Proof_mo_514984

private abbrev DualPoly := TrivSqZeroExt (Polynomial ℚ) (Polynomial ℚ)

private lemma dp_fst_pow (z : DualPoly) (k : ℕ) : (z ^ k).fst = z.fst ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, pow_succ, TrivSqZeroExt.fst_mul, ih]

private lemma dp_snd_pow_succ (z : DualPoly) (r : ℕ) :
    (z ^ (r + 1)).snd = ((r + 1 : ℕ) : Polynomial ℚ) * z.fst ^ r * z.snd := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [pow_succ, TrivSqZeroExt.snd_mul, ih, dp_fst_pow, smul_eq_mul,
        MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      push_cast
      rw [pow_succ]
      ring

private lemma inr_one_sq : (TrivSqZeroExt.inr (1 : Polynomial ℚ) : DualPoly) ^ 2 = (0 : DualPoly) := by
  ext <;> simp [pow_two]

private lemma inr_one_pow_ge_two {k : ℕ} (hk : 2 ≤ k) :
    (TrivSqZeroExt.inr (1 : Polynomial ℚ) : DualPoly) ^ k = (0 : DualPoly) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [pow_add, inr_one_sq, mul_zero]

private lemma inl_pow (p : Polynomial ℚ) (k : ℕ) :
    (TrivSqZeroExt.inl p : DualPoly) ^ k = TrivSqZeroExt.inl (p ^ k) := by
  induction k with
  | zero => ext <;> simp
  | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      ext <;> simp [smul_eq_mul]

private noncomputable def dualEval : OMA.S_mo_514984.Poly →ₐ[ℚ] DualPoly :=
  MvPolynomial.aeval (Fin.cases (TrivSqZeroExt.inr 1) (fun _ => TrivSqZeroExt.inl Polynomial.X))

private lemma dualEval_X0 :
    dualEval (MvPolynomial.X 0) = TrivSqZeroExt.inr 1 := by
  simp [dualEval]

private lemma dualEval_X1 :
    dualEval (MvPolynomial.X 1) = TrivSqZeroExt.inl Polynomial.X := by
  simp only [dualEval, MvPolynomial.aeval_X]
  rfl

private lemma dualEval_C (c : ℚ) :
    dualEval (MvPolynomial.C c) = algebraMap ℚ DualPoly c := by
  dsimp only [dualEval]
  rw [MvPolynomial.aeval_C]

private lemma dualEval_monomial_snd_coeff (d : Fin 2 →₀ ℕ) (c : ℚ) (n : ℕ) :
    ((dualEval (MvPolynomial.monomial d c)).snd).coeff n =
      if d = Finsupp.single 0 1 + Finsupp.single 1 n then c else 0 := by
  have hmono : MvPolynomial.monomial d c =
      MvPolynomial.C c * (MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  rw [hmono, map_mul, map_mul, map_pow, map_pow, dualEval_X0, dualEval_X1, dualEval_C]
  have halg : (algebraMap ℚ DualPoly c).fst = Polynomial.C c ∧
      (algebraMap ℚ DualPoly c).snd = 0 := by
    constructor <;> rfl
  rw [inl_pow]
  have hd_eq : d = Finsupp.single 0 1 + Finsupp.single 1 n ↔ d 0 = 1 ∧ d 1 = n := by
    constructor
    · rintro rfl; simp
    · rintro ⟨h0, h1⟩
      ext j
      fin_cases j <;> simp [h0, h1]
  by_cases h0 : d 0 = 1
  · rw [h0, pow_one]
    have hsnd :
        ((algebraMap ℚ DualPoly c *
            (TrivSqZeroExt.inr (1 : Polynomial ℚ) * TrivSqZeroExt.inl (Polynomial.X ^ d 1))).snd) =
          Polynomial.C c * Polynomial.X ^ d 1 := by
      simp [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul, halg.1, halg.2, smul_eq_mul]
    rw [hsnd, Polynomial.coeff_C_mul_X_pow]
    by_cases h1 : n = d 1
    · have hd : d = Finsupp.single 0 1 + Finsupp.single 1 n := hd_eq.mpr ⟨h0, h1.symm⟩
      rw [if_pos h1, if_pos hd]
    · have hnd : d ≠ Finsupp.single 0 1 + Finsupp.single 1 n := fun h => h1 (hd_eq.mp h).2.symm
      rw [if_neg h1, if_neg hnd]
  · have hneq : d ≠ Finsupp.single 0 1 + Finsupp.single 1 n := fun h => h0 (hd_eq.mp h).1
    rw [if_neg hneq]
    rcases Nat.eq_zero_or_pos (d 0) with h0z | h0p
    · rw [h0z, pow_zero]
      have hsnd :
          ((algebraMap ℚ DualPoly c * ((1 : DualPoly) * TrivSqZeroExt.inl (Polynomial.X ^ d 1))).snd) =
            0 := by
        simp [TrivSqZeroExt.snd_mul, halg.2, smul_eq_mul]
      rw [hsnd, Polynomial.coeff_zero]
    · have h2 : 2 ≤ d 0 := by omega
      rw [inr_one_pow_ge_two h2, zero_mul, mul_zero]
      simp

private lemma dualEval_snd_coeff (P : OMA.S_mo_514984.Poly) (n : ℕ) :
    ((dualEval P).snd).coeff n = P.coeff (Finsupp.single 0 1 + Finsupp.single 1 n) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, TrivSqZeroExt.snd_sum, Polynomial.finsetSum_coeff]
  simp_rw [dualEval_monomial_snd_coeff]
  let d0 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 n
  by_cases hd0 : d0 ∈ P.support
  · rw [Finset.sum_eq_single d0]
    · simp [d0]
    · intro b _ hb; simp [d0, hb]
    · intro h; exact absurd hd0 h
  · rw [Finset.sum_eq_zero]
    · exact (MvPolynomial.notMem_support_iff.mp hd0).symm
    · intro b hb
      have hne : b ≠ d0 := fun h => hd0 (h ▸ hb)
      simp [d0, hne]

private lemma dualEval_nonlinear_fst (g : ℕ → ℚ) (m : ℕ) (T : OMA.S_mo_514984.Poly) :
    (dualEval (OMA.S_mo_514984.nonlinear g m T)).fst =
      ∑ r ∈ Finset.Ico 1 m, Polynomial.C (g r) * (dualEval T).fst ^ (r + 1) := by
  unfold OMA.S_mo_514984.nonlinear
  rw [map_sum, TrivSqZeroExt.fst_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, map_pow, dualEval_C, TrivSqZeroExt.fst_mul, dp_fst_pow]
  rfl

private lemma dualEval_nonlinear_snd (g : ℕ → ℚ) (m : ℕ) (T : OMA.S_mo_514984.Poly) :
    (dualEval (OMA.S_mo_514984.nonlinear g m T)).snd =
      (∑ r ∈ Finset.Ico 1 m,
        Polynomial.C (((r + 1 : ℕ) : ℚ) * g r) * (dualEval T).fst ^ r) * (dualEval T).snd := by
  unfold OMA.S_mo_514984.nonlinear
  rw [map_sum, TrivSqZeroExt.snd_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, map_pow, dualEval_C, TrivSqZeroExt.snd_mul, dp_snd_pow_succ, dp_fst_pow]
  have halg1 : (algebraMap ℚ DualPoly (g r)).fst = Polynomial.C (g r) := rfl
  have halg2 : (algebraMap ℚ DualPoly (g r)).snd = 0 := rfl
  rw [halg1, halg2, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    zero_mul, add_zero]
  simp only [Polynomial.C_mul, map_natCast]
  ring

private lemma pow_sub_pow_eq_sum {R : Type*} [CommRing R] (a b : R) (n : ℕ) :
    a ^ n - b ^ n = (a - b) * ∑ s ∈ Finset.range n, a ^ s * b ^ (n - 1 - s) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ']
      simp only [Nat.add_sub_cancel]
      have hterm : ∑ s ∈ Finset.range n, a ^ (s + 1) * b ^ (n - (s + 1)) =
          a * ∑ s ∈ Finset.range n, a ^ s * b ^ (n - 1 - s) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hexp : n - (s + 1) = n - 1 - s := Nat.sub_add_eq n s 1 |>.trans (by rw [Nat.sub_right_comm])
        rw [pow_succ', hexp]
        ring
      rw [pow_zero, one_mul, Nat.sub_zero, hterm, mul_add, mul_left_comm (a - b) a, ← ih]
      ring

private lemma X_dvd_sub_pow_sub_pow {A : Polynomial ℚ}
    (hX_A : Polynomial.X ∣ A) {k r : ℕ} (hk : Polynomial.X ^ k ∣ A - Polynomial.X) (hr : 1 ≤ r) :
    Polynomial.X ^ (k + 1) ∣ A ^ (r + 1) - Polynomial.X ^ (r + 1) := by
  have hfac : A ^ (r + 1) - Polynomial.X ^ (r + 1) =
      (A - Polynomial.X) * ∑ s ∈ Finset.range (r + 1), A ^ s * Polynomial.X ^ (r - s) := by
    simpa only [Nat.add_sub_cancel] using pow_sub_pow_eq_sum A Polynomial.X (r + 1)
  have hdvd_sum : Polynomial.X ∣ ∑ s ∈ Finset.range (r + 1), A ^ s * Polynomial.X ^ (r - s) := by
    refine Finset.dvd_sum fun s _ => ?_
    by_cases hs0 : s = 0
    · subst hs0
      simp only [pow_zero, one_mul, Nat.sub_zero]
      simpa only [pow_one] using pow_dvd_pow Polynomial.X hr
    · have h1 : Polynomial.X ∣ A ^ s := hX_A.trans (dvd_pow_self A hs0)
      exact h1.mul_right _
  rw [hfac, pow_succ]
  exact mul_dvd_mul hk hdvd_sum

private lemma alpha_one_eq_reciprocal (g : ℕ → ℚ) {m : ℕ} (hm : 2 ≤ m) :
    OMA.S_mo_514984.alpha g m 1 = OMA.S_mo_514984.reciprocal g (m - 1) := by
  unfold OMA.S_mo_514984.alpha OMA.S_mo_514984.law OMA.S_mo_514984.reciprocal
  set u : OMA.S_mo_514984.Poly := MvPolynomial.X 0
  set v : OMA.S_mo_514984.Poly := MvPolynomial.X 1
  set w : OMA.S_mo_514984.Poly :=
    u + OMA.S_mo_514984.nonlinear g m u + v + OMA.S_mo_514984.nonlinear g m v
  let step : OMA.S_mo_514984.Poly → OMA.S_mo_514984.Poly :=
    fun f => w - OMA.S_mo_514984.nonlinear g m f
  let q : Polynomial ℚ := ∑ r ∈ Finset.Icc 1 (m - 1),
    Polynomial.C (((r + 1 : ℕ) : ℚ) * g r) * Polynomial.X ^ r
  have hIco_eq : Finset.Ico 1 m = Finset.Icc 1 (m - 1) := by
    have : m = Order.succ (m - 1) := by simp [Nat.sub_add_cancel (by omega : 1 ≤ m)]
    conv_lhs => rw [this]
    exact Finset.Ico_succ_right_eq_Icc 1 (m - 1)
  have hnonlin_u : dualEval (OMA.S_mo_514984.nonlinear g m u) = 0 := by
    unfold OMA.S_mo_514984.nonlinear
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
    rw [map_mul, map_pow, show u = MvPolynomial.X 0 from rfl, dualEval_X0,
      inr_one_pow_ge_two (by omega), mul_zero]
  have hw_fst : (dualEval w).fst =
      Polynomial.X + ∑ r ∈ Finset.Ico 1 m, Polynomial.C (g r) * Polynomial.X ^ (r + 1) := by
    dsimp [w]
    rw [map_add, map_add, map_add, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_add, hnonlin_u, dualEval_nonlinear_fst]
    simp [u, v, dualEval_X0, dualEval_X1]
  have hw_snd : (dualEval w).snd = 1 := by
    dsimp [w]
    rw [map_add, map_add, map_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.snd_add, hnonlin_u, dualEval_nonlinear_snd]
    simp [u, v, dualEval_X0, dualEval_X1]
  have h_ind : ∀ k : ℕ, 1 ≤ k →
      Polynomial.X ^ (k + 1) ∣ (dualEval (step^[k] 0)).fst - Polynomial.X ∧
      Polynomial.X ^ k ∣ (dualEval (step^[k] 0)).snd - ∑ j ∈ Finset.range k, (-q) ^ j := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
        rcases eq_or_lt_of_le hk with hk1 | hkgt
        · have hk0 : k = 0 := by omega
          subst hk0
          have hstep1 : step^[1] 0 = w := by
            simp only [Function.iterate_one, step, OMA.S_mo_514984.nonlinear]
            have hz : (∑ r ∈ Finset.Ico 1 m,
                MvPolynomial.C (g r) * (0 : OMA.S_mo_514984.Poly) ^ (r + 1)) = 0 := by
              apply Finset.sum_eq_zero; intro r _; simp
            rw [hz, sub_zero]
          rw [hstep1]
          constructor
          · rw [hw_fst, add_sub_cancel_left]
            refine Finset.dvd_sum fun r hr => ?_
            have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
            exact (pow_dvd_pow Polynomial.X (by omega)).mul_left _
          · rw [hw_snd, Finset.range_one, Finset.sum_singleton, pow_zero, sub_self]
            exact dvd_zero _
        · have hk1 : 1 ≤ k := by omega
          obtain ⟨ihA, ihB⟩ := ih hk1
          let A := (dualEval (step^[k] 0)).fst
          let B := (dualEval (step^[k] 0)).snd
          have hX_A : Polynomial.X ∣ A := by
            have h1 : Polynomial.X ∣ A - Polynomial.X := by
              simpa only [pow_one] using (pow_dvd_pow Polynomial.X (by omega : 1 ≤ k + 1)).trans ihA
            have := dvd_add h1 dvd_rfl
            simpa using this
          have hstep_succ : step^[k + 1] 0 = w - OMA.S_mo_514984.nonlinear g m (step^[k] 0) :=
            Function.iterate_succ_apply' step k 0
          rw [hstep_succ]
          constructor
          · rw [map_sub, TrivSqZeroExt.fst_sub, hw_fst, dualEval_nonlinear_fst]
            have hdiff : Polynomial.X +
                (∑ r ∈ Finset.Ico 1 m, Polynomial.C (g r) * Polynomial.X ^ (r + 1)) -
                (∑ r ∈ Finset.Ico 1 m, Polynomial.C (g r) * A ^ (r + 1)) - Polynomial.X =
                -∑ r ∈ Finset.Ico 1 m, Polynomial.C (g r) * (A ^ (r + 1) - Polynomial.X ^ (r + 1)) := by
              have h1 : Polynomial.X +
                  (∑ r ∈ Finset.Ico 1 m, Polynomial.C (g r) * Polynomial.X ^ (r + 1)) -
                  (∑ r ∈ Finset.Ico 1 m, Polynomial.C (g r) * A ^ (r + 1)) - Polynomial.X =
                  (∑ r ∈ Finset.Ico 1 m, Polynomial.C (g r) * Polynomial.X ^ (r + 1)) -
                  (∑ r ∈ Finset.Ico 1 m, Polynomial.C (g r) * A ^ (r + 1)) := by abel
              rw [h1, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun r _ => by ring
            rw [hdiff]
            refine dvd_neg.mpr (Finset.dvd_sum fun r hr => ?_)
            have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
            exact (X_dvd_sub_pow_sub_pow hX_A ihA hr1).mul_left _
          · rw [map_sub, TrivSqZeroExt.snd_sub, hw_snd, dualEval_nonlinear_snd]
            let qA : Polynomial ℚ :=
              ∑ r ∈ Finset.Ico 1 m, Polynomial.C (((r + 1 : ℕ) : ℚ) * g r) * A ^ r
            let Sk : Polynomial ℚ := ∑ j ∈ Finset.range k, (-q) ^ j
            have hS_succ : ∑ j ∈ Finset.range (k + 1), (-q) ^ j = 1 - q * Sk := by
              rw [Finset.sum_range_succ', pow_zero, add_comm]
              simp only [pow_succ', ← Finset.mul_sum, Sk]
              ring
            rw [hS_succ]
            have hsplit : (1 - qA * B) - (1 - q * Sk) =
                (q - qA) * Sk + qA * (Sk - B) := by ring
            rw [hsplit]
            have hq_diff : Polynomial.X ^ (k + 1) ∣ q - qA := by
              dsimp [q, qA]
              rw [← hIco_eq, ← Finset.sum_sub_distrib]
              refine Finset.dvd_sum fun r _ => ?_
              rw [← mul_sub]
              have hdvd1 : A - Polynomial.X ∣ A ^ r - Polynomial.X ^ r :=
                sub_dvd_pow_sub_pow A Polynomial.X r
              have hneg : Polynomial.X ^ (k + 1) ∣ Polynomial.X ^ r - A ^ r := by
                rw [← neg_sub]
                exact dvd_neg.mpr (ihA.trans hdvd1)
              exact hneg.mul_left _
            have hqA_dvd : Polynomial.X ∣ qA := by
              refine Finset.dvd_sum fun r hr => ?_
              have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
              have hAr : Polynomial.X ∣ A ^ r := hX_A.trans (dvd_pow_self A (Nat.ne_of_gt hr1))
              exact hAr.mul_left _
            have hSB : Polynomial.X ^ k ∣ Sk - B := by
              rw [← neg_sub]
              exact dvd_neg.mpr ihB
            refine dvd_add (hq_diff.mul_right _) ?_
            rw [pow_succ']
            exact mul_dvd_mul hqA_dvd hSB
  have hm_dvd := (h_ind m (by omega)).2
  have heq_coeff :
      ((dualEval (step^[m] 0)).snd).coeff (m - 1) =
        (∑ j ∈ Finset.range m, (-q) ^ j).coeff (m - 1) := by
    obtain ⟨t, ht⟩ := hm_dvd
    have h0 : ((dualEval (step^[m] 0)).snd - ∑ j ∈ Finset.range m, (-q) ^ j).coeff (m - 1) = 0 := by
      rw [ht, Polynomial.coeff_X_pow_mul']
      simp [show ¬ m ≤ m - 1 by omega]
    rw [Polynomial.coeff_sub, sub_eq_zero] at h0
    exact h0
  rw [← dualEval_snd_coeff, heq_coeff]
  have hm_succ : m = (m - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ m)).symm
  rw [hm_succ]
  simp [q]

private lemma reciprocal_gTest (m : ℕ) (hm : 2 ≤ m) :
    OMA.S_mo_514984.reciprocal (fun r => if r = m - 1 then (1 : ℚ) else 0) (m - 1) = -(m : ℚ) := by
  unfold OMA.S_mo_514984.reciprocal
  let g : ℕ → ℚ := fun r => if r = m - 1 then 1 else 0
  have hmem : m - 1 ∈ Finset.Icc 1 (m - 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hq : (∑ r ∈ Finset.Icc 1 (m - 1),
      Polynomial.C (((r + 1 : ℕ) : ℚ) * g r) * Polynomial.X ^ r) =
      Polynomial.C (m : ℚ) * Polynomial.X ^ (m - 1) := by
    rw [Finset.sum_eq_single (m - 1)]
    · have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel (by omega : 1 ≤ m)
      simp [g, hm1]
    · intro r _ hr; simp [g, hr]
    · intro h; exact absurd hmem h
  rw [hq, Polynomial.finsetSum_coeff]
  have h1mem : 1 ∈ Finset.range (m - 1 + 1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single 1]
  · simp
  · intro j _ hj1
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp only [pow_zero, Polynomial.coeff_one]
      have : m - 1 ≠ 0 := by omega
      simp [this]
    · have hj2 : 2 ≤ j := by omega
      have hpow : (-(Polynomial.C (m : ℚ) * Polynomial.X ^ (m - 1))) ^ j =
          Polynomial.C ((-(m : ℚ)) ^ j) * Polynomial.X ^ ((m - 1) * j) := by
        rw [neg_eq_neg_one_mul, mul_pow, mul_pow, ← pow_mul,
          show (-1 : Polynomial ℚ) ^ j = Polynomial.C ((-1 : ℚ) ^ j) by simp,
          ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul, ← mul_pow]
        ring
      have hm1_pos : 1 ≤ m - 1 := by omega
      have hneq : (m - 1) * j ≠ m - 1 := by nlinarith
      rw [hpow, Polynomial.coeff_C_mul_X_pow, if_neg hneq.symm]
  · intro h; exact absurd h1mem h

private def DegAtLeast (k : ℕ) (P : OMA.S_mo_514984.Poly) : Prop :=
  ∀ d : Fin 2 →₀ ℕ, d 0 + d 1 < k → P.coeff d = 0

private lemma degAtLeast_zero (k : ℕ) : DegAtLeast k 0 := fun _ _ => rfl

private lemma degAtLeast_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) {P : OMA.S_mo_514984.Poly}
    (hP : DegAtLeast k₂ P) : DegAtLeast k₁ P :=
  fun d hd => hP d (lt_of_lt_of_le hd h)

private lemma degAtLeast_add {k : ℕ} {P Q : OMA.S_mo_514984.Poly}
    (hP : DegAtLeast k P) (hQ : DegAtLeast k Q) : DegAtLeast k (P + Q) := by
  intro d hd
  rw [MvPolynomial.coeff_add, hP d hd, hQ d hd, add_zero]

private lemma degAtLeast_sub {k : ℕ} {P Q : OMA.S_mo_514984.Poly}
    (hP : DegAtLeast k P) (hQ : DegAtLeast k Q) : DegAtLeast k (P - Q) := by
  intro d hd
  rw [MvPolynomial.coeff_sub, hP d hd, hQ d hd, sub_zero]

private lemma degAtLeast_mul {a b : ℕ} {P Q : OMA.S_mo_514984.Poly}
    (hP : DegAtLeast a P) (hQ : DegAtLeast b Q) : DegAtLeast (a + b) (P * Q) := by
  intro d hd
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul]
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun d₁ hd₁ => ?_
  rw [Finset.mul_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun d₂ hd₂ => ?_
  rw [MvPolynomial.monomial_mul, MvPolynomial.coeff_monomial]
  by_cases hsum : d₁ + d₂ = d
  · have h1ne : P.coeff d₁ ≠ 0 := MvPolynomial.mem_support_iff.mp hd₁
    have h2ne : Q.coeff d₂ ≠ 0 := MvPolynomial.mem_support_iff.mp hd₂
    have ha : a ≤ d₁ 0 + d₁ 1 := by
      by_contra hlt; exact h1ne (hP d₁ (Nat.lt_of_not_ge hlt))
    have hb : b ≤ d₂ 0 + d₂ 1 := by
      by_contra hlt; exact h2ne (hQ d₂ (Nat.lt_of_not_ge hlt))
    have hsum0 : d₁ 0 + d₂ 0 = d 0 := by rw [← hsum]; simp
    have hsum1 : d₁ 1 + d₂ 1 = d 1 := by rw [← hsum]; simp
    omega
  · rw [if_neg hsum]

private lemma degAtLeast_pow {P : OMA.S_mo_514984.Poly} (hP : DegAtLeast 1 P) :
    ∀ n : ℕ, DegAtLeast n (P ^ n)
  | 0 => fun _ hd => by omega
  | n + 1 => by
      rw [pow_succ]
      exact degAtLeast_mul (degAtLeast_pow hP n) hP

private lemma degAtLeast_X (i : Fin 2) : DegAtLeast 1 (MvPolynomial.X i : OMA.S_mo_514984.Poly) := by
  intro d hd
  have hd0 : d 0 = 0 := by omega
  have hd1 : d 1 = 0 := by omega
  have hdz : d = 0 := by ext j; fin_cases j <;> simp [hd0, hd1]
  subst hdz
  rw [MvPolynomial.coeff_X]
  have hne : Finsupp.single i 1 ≠ (0 : Fin 2 →₀ ℕ) := Finsupp.single_ne_zero.mpr one_ne_zero
  rw [if_neg hne]

private lemma alpha_gTest (m : ℕ) (hm : 2 ≤ m) :
    ∀ i ∈ Finset.Ico 1 m,
      OMA.S_mo_514984.alpha (fun r => if r = m - 1 then (1 : ℚ) else 0) m i =
        -(m.choose i : ℚ) := by
  intro i hi
  have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
  have him : i < m := (Finset.mem_Ico.mp hi).2
  let g : ℕ → ℚ := fun r => if r = m - 1 then 1 else 0
  have hnonlin : ∀ T : OMA.S_mo_514984.Poly, OMA.S_mo_514984.nonlinear g m T = T ^ m := by
    intro T
    unfold OMA.S_mo_514984.nonlinear
    have hmem : m - 1 ∈ Finset.Ico 1 m := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    rw [Finset.sum_eq_single (m - 1)]
    · have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel (by omega : 1 ≤ m)
      simp [g, hm1]
    · intro r _ hr; simp [g, hr]
    · intro h; exact absurd hmem h
  unfold OMA.S_mo_514984.alpha OMA.S_mo_514984.law
  set u : OMA.S_mo_514984.Poly := MvPolynomial.X 0
  set v : OMA.S_mo_514984.Poly := MvPolynomial.X 1
  set w : OMA.S_mo_514984.Poly :=
    u + OMA.S_mo_514984.nonlinear g m u + v + OMA.S_mo_514984.nonlinear g m v
  have hw_eq : w = (u + v) + (u ^ m + v ^ m) := by
    dsimp [w]
    rw [hnonlin u, hnonlin v]
    ring
  have hu1 : DegAtLeast 1 u := degAtLeast_X 0
  have hv1 : DegAtLeast 1 v := degAtLeast_X 1
  have huv1 : DegAtLeast 1 (u + v) := degAtLeast_add hu1 hv1
  have hwm : DegAtLeast 1 w := by
    rw [hw_eq]
    exact degAtLeast_add huv1 (degAtLeast_add
      (degAtLeast_mono (by omega) (degAtLeast_pow hu1 m))
      (degAtLeast_mono (by omega) (degAtLeast_pow hv1 m)))
  have hw_sub : DegAtLeast 2 (w - (u + v)) := by
    rw [hw_eq, add_sub_cancel_left]
    exact degAtLeast_add
      (degAtLeast_mono hm (degAtLeast_pow hu1 m))
      (degAtLeast_mono hm (degAtLeast_pow hv1 m))
  let step : OMA.S_mo_514984.Poly → OMA.S_mo_514984.Poly :=
    fun f => w - OMA.S_mo_514984.nonlinear g m f
  have hstep_eq : ∀ f, step f = w - f ^ m := fun f => by simp [step, hnonlin f]
  have hdeg1 : ∀ k : ℕ, DegAtLeast 1 (step^[k] 0) := by
    intro k
    induction k with
    | zero => exact degAtLeast_zero 1
    | succ k ih =>
        rw [Function.iterate_succ_apply', hstep_eq]
        exact degAtLeast_sub hwm (degAtLeast_mono (by omega) (degAtLeast_pow ih m))
  have hdeg2 : ∀ k : ℕ, 1 ≤ k → DegAtLeast 2 (step^[k] 0 - (u + v)) := by
    intro k hk
    rcases k with _ | k
    · omega
    · rw [Function.iterate_succ_apply', hstep_eq]
      have hfk1 : DegAtLeast 1 (step^[k] 0) := hdeg1 k
      have hfkm : DegAtLeast 2 ((step^[k] 0) ^ m) :=
        degAtLeast_mono hm (degAtLeast_pow hfk1 m)
      have heq : w - (step^[k] 0) ^ m - (u + v) = (w - (u + v)) - (step^[k] 0) ^ m := by ring
      rw [heq]
      exact degAtLeast_sub hw_sub hfkm
  have hlaw_approx : DegAtLeast (m + 1) (step^[m] 0 - (w - (u + v) ^ m)) := by
    have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ m)).symm
    have hstepm : step^[m] 0 = w - (step^[m - 1] 0) ^ m := by
      conv_lhs => rw [hm1, Function.iterate_succ_apply', hstep_eq]
    rw [hstepm]
    have hdiff : (w - (step^[m - 1] 0) ^ m) - (w - (u + v) ^ m) =
        -((step^[m - 1] 0) ^ m - (u + v) ^ m) := by ring
    rw [hdiff]
    have hfac : (step^[m - 1] 0) ^ m - (u + v) ^ m =
        (step^[m - 1] 0 - (u + v)) *
          ∑ s ∈ Finset.range m, (step^[m - 1] 0) ^ s * (u + v) ^ (m - 1 - s) :=
      pow_sub_pow_eq_sum (step^[m - 1] 0) (u + v) m
    have hsum_deg : DegAtLeast (m - 1)
        (∑ s ∈ Finset.range m, (step^[m - 1] 0) ^ s * (u + v) ^ (m - 1 - s)) := by
      intro d hd
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun s hs => ?_
      have hsle : s ≤ m - 1 := by
        have := Finset.mem_range.mp hs
        omega
      have hmul := degAtLeast_mul (degAtLeast_pow (hdeg1 (m - 1)) s)
        (degAtLeast_pow huv1 (m - 1 - s))
      have hadd : s + (m - 1 - s) = m - 1 := Nat.add_sub_cancel' hsle
      rw [hadd] at hmul
      exact hmul d hd
    have hneg : ∀ P : OMA.S_mo_514984.Poly, DegAtLeast (m + 1) P → DegAtLeast (m + 1) (-P) := by
      intro P hP d hd; rw [MvPolynomial.coeff_neg, hP d hd, neg_zero]
    apply hneg
    rw [hfac]
    have h2m : 2 + (m - 1) = m + 1 := by omega
    rw [← h2m]
    exact degAtLeast_mul (hdeg2 (m - 1) (by omega)) hsum_deg
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 (m - i)
  have hd_deg : d 0 + d 1 < m + 1 := by simp [d]; omega
  have hcoeff_eq : (step^[m] 0).coeff d = (w - (u + v) ^ m).coeff d := by
    have h0 := hlaw_approx d hd_deg
    rw [MvPolynomial.coeff_sub, sub_eq_zero] at h0
    exact h0
  change (step^[m] 0).coeff d = -(m.choose i : ℚ)
  rw [hcoeff_eq, MvPolynomial.coeff_sub]
  have hw_coeff : w.coeff d = 0 := by
    rw [hw_eq, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add]
    have huc : u.coeff d = 0 := by
      have : Finsupp.single (0 : Fin 2) 1 ≠ d := by
        intro h
        have h1 : (Finsupp.single (0 : Fin 2) 1) 1 = d 1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
        simp [d] at h1
        omega
      rw [show u = MvPolynomial.X 0 from rfl, MvPolynomial.coeff_X, if_neg this]
    have hvc : v.coeff d = 0 := by
      have : Finsupp.single (1 : Fin 2) 1 ≠ d := by
        intro h
        have h0 : (Finsupp.single (1 : Fin 2) 1) 0 = d 0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
        simp [d] at h0
        omega
      rw [show v = MvPolynomial.X 1 from rfl, MvPolynomial.coeff_X, if_neg this]
    have hum : (u ^ m).coeff d = 0 := by
      have : u ^ m = MvPolynomial.monomial (Finsupp.single 0 m) (1 : ℚ) := by
        simp [u, MvPolynomial.monomial_eq]
      rw [this, MvPolynomial.coeff_monomial]
      have hne : Finsupp.single 0 m ≠ d := by
        intro h
        have h1 : (Finsupp.single (0 : Fin 2) m) 1 = d 1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
        simp [d] at h1
        omega
      rw [if_neg hne]
    have hvm : (v ^ m).coeff d = 0 := by
      have : v ^ m = MvPolynomial.monomial (Finsupp.single 1 m) (1 : ℚ) := by
        simp [v, MvPolynomial.monomial_eq]
      rw [this, MvPolynomial.coeff_monomial]
      have hne : Finsupp.single 1 m ≠ d := by
        intro h
        have h0 : (Finsupp.single (1 : Fin 2) m) 0 = d 0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
        simp [d] at h0
        omega
      rw [if_neg hne]
    rw [huc, hvc, hum, hvm]
    norm_num
  have huv_coeff : ((u + v) ^ m).coeff d = (m.choose i : ℚ) := by
    rw [add_pow, MvPolynomial.coeff_sum]
    have him_mem : i ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single i]
    · have hmono : u ^ i * v ^ (m - i) * (m.choose i : OMA.S_mo_514984.Poly) =
          MvPolynomial.monomial d (m.choose i : ℚ) := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
        have hd0 : d 0 = i := by simp [d]
        have hd1 : d 1 = m - i := by simp [d]
        have hcast : ((m.choose i : ℕ) : OMA.S_mo_514984.Poly) =
            MvPolynomial.C (m.choose i : ℚ) := by simp
        rw [hd0, hd1, hcast]
        ring
      rw [hmono, MvPolynomial.coeff_monomial, if_pos rfl]
    · intro j _ hji
      let dj : Fin 2 →₀ ℕ := Finsupp.single 0 j + Finsupp.single 1 (m - j)
      have hmono : u ^ j * v ^ (m - j) * (m.choose j : OMA.S_mo_514984.Poly) =
          MvPolynomial.monomial dj (m.choose j : ℚ) := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
        have hj0 : dj 0 = j := by simp [dj]
        have hj1 : dj 1 = m - j := by simp [dj]
        have hcast : ((m.choose j : ℕ) : OMA.S_mo_514984.Poly) =
            MvPolynomial.C (m.choose j : ℚ) := by simp
        rw [hj0, hj1, hcast]
        ring
      rw [hmono, MvPolynomial.coeff_monomial]
      have hne : dj ≠ d := by
        intro h
        have h0 : dj 0 = d 0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
        simp [dj, d] at h0
        exact hji h0
      rw [if_neg hne]
    · intro h; exact absurd him_mem h
  rw [hw_coeff, huv_coeff, zero_sub]

private lemma padicValNat_sub_eq_self {p k i : ℕ} (hp : Nat.Prime p) {m : ℕ} (hm_pos : 0 < m)
    (hpk_dvd : p ^ k ∣ m) (hi1 : 1 ≤ i) (hi_lt : i < p ^ k) :
    padicValNat p (m - i) = padicValNat p i := by
  have : Fact p.Prime := ⟨hp⟩
  have hm_ge : i < m := hi_lt.trans_le (Nat.le_of_dvd hm_pos hpk_dvd)
  have hmi_ne : m - i ≠ 0 := by omega
  have hi_ne : i ≠ 0 := by omega
  set v := padicValNat p i
  have hv_lt : v < k := by
    by_contra hge
    have hk_le : k ≤ v := Nat.le_of_not_lt hge
    have hdvd : p ^ k ∣ i := (padicValNat_dvd_iff_le hi_ne).mpr hk_le
    have : p ^ k ≤ i := Nat.le_of_dvd (by omega) hdvd
    omega
  have hpv_i : p ^ v ∣ i := (padicValNat_dvd_iff_le hi_ne).mpr le_rfl
  have hpv_m : p ^ v ∣ m := (pow_dvd_pow p (by omega : v ≤ k)).trans hpk_dvd
  have hpv_mi : p ^ v ∣ m - i := Nat.dvd_sub hpv_m hpv_i
  have hnot_mi : ¬ p ^ (v + 1) ∣ m - i := by
    intro h
    have hpv1_m : p ^ (v + 1) ∣ m := (pow_dvd_pow p (by omega : v + 1 ≤ k)).trans hpk_dvd
    have hpv1_i : p ^ (v + 1) ∣ i := by
      have hsub := Nat.dvd_sub hpv1_m h
      rwa [Nat.sub_sub_self (by omega : i ≤ m)] at hsub
    have hle : v + 1 ≤ padicValNat p i := (padicValNat_dvd_iff_le hi_ne).mp hpv1_i
    omega
  have hge_v : v ≤ padicValNat p (m - i) := (padicValNat_dvd_iff_le hmi_ne).mp hpv_mi
  have hlt_v1 : padicValNat p (m - i) < v + 1 := by
    by_contra h
    exact hnot_mi ((padicValNat_dvd_iff_le hmi_ne).mpr (Nat.le_of_not_lt h))
  omega

private lemma padicValNat_descFactorial {p a m : ℕ} (hp : Nat.Prime p) (ha : a ≤ m) :
    padicValNat p (m.descFactorial a) = ∑ i ∈ Finset.range a, padicValNat p (m - i) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.descFactorial_eq_prod_range]
  have hnz : ∀ i ∈ Finset.range a, m - i ≠ 0 := fun i hi => by
    have : i < a := Finset.mem_range.mp hi
    omega
  induction a with
  | zero => simp
  | succ n ih =>
      rw [Finset.prod_range_succ, Finset.sum_range_succ]
      have hprod_ne : (∏ i ∈ Finset.range n, (m - i)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i hi => hnz i (Finset.mem_range.mpr (by
          have := Finset.mem_range.mp hi; omega))
      have hlast_ne : m - n ≠ 0 := hnz n (Finset.mem_range.mpr (Nat.lt_succ_self n))
      rw [padicValNat.mul hprod_ne hlast_ne, ih (by omega) (fun i hi => hnz i (Finset.mem_range.mpr (by
        have := Finset.mem_range.mp hi; omega)))]

private lemma divisor_ne_of_not_prime {m : ℕ} (hm : 2 ≤ m) (hnp : ¬ m.Prime) :
    OMA.S_mo_514984.divisor m ≠ m := by
  intro heq
  unfold OMA.S_mo_514984.divisor at heq
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have hpm : p ∣ m := Nat.minFac_dvd m
  have hp_lt : p < m := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun h => hnp (h ▸ hp))
  let k := m.factorization p
  have hk_pos : 1 ≤ k := hp.factorization_pos_of_dvd (by omega) hpm
  have hpk_dvd : p ^ k ∣ m := (padicValNat_dvd_iff_le (by omega : m ≠ 0)).mpr (by
    simp [k, Nat.factorization_def m hp])
  have hpk_le : p ^ k ≤ m := Nat.le_of_dvd (by omega) hpk_dvd
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  rcases lt_or_eq_of_le hpk_le with hpk_lt | hpk_eq
  · have hmem : p ^ k ∈ Finset.Ico 1 m := Finset.mem_Ico.mpr ⟨Nat.one_le_pow k p hp.pos, hpk_lt⟩
    have hdvd_choose : m ∣ m.choose (p ^ k) := by
      have hg := Finset.gcd_dvd (f := m.choose) hmem
      rwa [heq] at hg
    have hdesc_eq :
        padicValNat p (m.descFactorial (p ^ k)) = padicValNat p ((p ^ k).descFactorial (p ^ k)) := by
      rw [padicValNat_descFactorial hp hpk_le, padicValNat_descFactorial hp le_rfl]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_lt : i < p ^ k := Finset.mem_range.mp hi
      rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi_pos
      · simp [k, Nat.factorization_def m hp, padicValNat.pow]
      · have h1 := padicValNat_sub_eq_self hp (by omega) hpk_dvd hi_pos hi_lt
        have h2 := padicValNat_sub_eq_self hp hpk_pos (dvd_refl (p ^ k)) hi_pos hi_lt
        exact h1.trans h2.symm
    have hfac_eq : (p ^ k).descFactorial (p ^ k) = Nat.factorial (p ^ k) := Nat.descFactorial_self _
    have hmul := Nat.descFactorial_eq_factorial_mul_choose m (p ^ k)
    have hfac_ne : Nat.factorial (p ^ k) ≠ 0 := Nat.factorial_ne_zero _
    have hch_ne : m.choose (p ^ k) ≠ 0 := (Nat.choose_pos hpk_le).ne'
    have hval := congrArg (padicValNat p) hmul
    rw [padicValNat.mul hfac_ne hch_ne, hdesc_eq, hfac_eq] at hval
    have hch_val : padicValNat p (m.choose (p ^ k)) = 0 := by omega
    have hp_dvd_ch : p ∣ m.choose (p ^ k) := hpm.trans hdvd_choose
    have h1_le : 1 ≤ padicValNat p (m.choose (p ^ k)) :=
      (padicValNat_dvd_iff_le hch_ne).mp (by simpa using hp_dvd_ch)
    omega
  · have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      rw [hk1, pow_one] at hpk_eq
      exact hnp (hpk_eq ▸ hp)
    have hmem : p ∈ Finset.Ico 1 m := Finset.mem_Ico.mpr ⟨hp.pos, hp_lt⟩
    have hdvd_choose : m ∣ m.choose p := by
      have hg := Finset.gcd_dvd (f := m.choose) hmem
      rwa [heq] at hg
    have hsum_m : padicValNat p (m.descFactorial p) = k := by
      rw [padicValNat_descFactorial hp hp_lt.le]
      have h0 : 0 ∈ Finset.range p := Finset.mem_range.mpr hp.pos
      rw [Finset.sum_eq_single 0]
      · simp [← hpk_eq, padicValNat.pow]
      · intro i hi hi0
        have hi_lt : i < p := Finset.mem_range.mp hi
        have hi_pk : i < p ^ k := hi_lt.trans_le (Nat.le_self_pow (by omega) p)
        have hsub := padicValNat_sub_eq_self hp (by omega) hpk_dvd (Nat.pos_of_ne_zero hi0) hi_pk
        have hnot_i : ¬ p ∣ i := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hi0) hi_lt
        rw [hsub]
        exact padicValNat.eq_zero_of_not_dvd hnot_i
      · intro h; exact absurd h0 h
    have hsum_p : padicValNat p (Nat.factorial p) = 1 := by
      rw [← Nat.descFactorial_self p, padicValNat_descFactorial hp le_rfl]
      have h0 : 0 ∈ Finset.range p := Finset.mem_range.mpr hp.pos
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i hi hi0
        have hi_lt : i < p := Finset.mem_range.mp hi
        have hnot : ¬ p ∣ p - i := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
        exact padicValNat.eq_zero_of_not_dvd hnot
      · intro h; exact absurd h0 h
    have hmul := Nat.descFactorial_eq_factorial_mul_choose m p
    have hfac_ne : Nat.factorial p ≠ 0 := Nat.factorial_ne_zero p
    have hch_ne : m.choose p ≠ 0 := (Nat.choose_pos hp_lt.le).ne'
    have hval := congrArg (padicValNat p) hmul
    rw [padicValNat.mul hfac_ne hch_ne, hsum_m, hsum_p] at hval
    have hch_val : padicValNat p (m.choose p) = k - 1 := by omega
    have hpk_dvd_ch : p ^ k ∣ m.choose p := hpk_eq ▸ hdvd_choose
    have hk_le_val : k ≤ padicValNat p (m.choose p) :=
      (padicValNat_dvd_iff_le hch_ne).mp hpk_dvd_ch
    omega

end OMA.Proof_mo_514984

theorem OMA.solution : type_of% @OMA.S_mo_514984.main := by
  intro m hm b hb_sum hb_prime
  constructor
  · intro hall
    by_contra hnp
    let gTest : ℕ → ℚ := fun r => if r = m - 1 then 1 else 0
    have hid := hall gTest
    rw [OMA.Proof_mo_514984.reciprocal_gTest m hm] at hid
    have hsum : ∑ i ∈ Finset.Ico 1 m, (b i : ℚ) * OMA.S_mo_514984.alpha gTest m i =
        -(∑ i ∈ Finset.Ico 1 m, (b i : ℚ) * (m.choose i : ℚ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [OMA.Proof_mo_514984.alpha_gTest m hm i hi]
      ring
    rw [hsum] at hid
    have hdiv_eq : (OMA.S_mo_514984.divisor m : ℚ) = (m : ℚ) := by
      have hb_q : (∑ i ∈ Finset.Ico 1 m, (b i : ℚ) * (m.choose i : ℚ)) =
          (OMA.S_mo_514984.divisor m : ℚ) := by
        exact_mod_cast hb_sum
      linarith
    have hdiv_nat : OMA.S_mo_514984.divisor m = m := by exact_mod_cast hdiv_eq
    exact OMA.Proof_mo_514984.divisor_ne_of_not_prime hm hnp hdiv_nat
  · intro hp g
    have hdiv_eq : OMA.S_mo_514984.divisor m = m := by
      apply Nat.dvd_antisymm
      · exact Finset.gcd_dvd (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩) |>.trans
          (by simp)
      · refine Finset.dvd_gcd fun i hi => ?_
        have hi_pos : 1 ≤ i := (Finset.mem_Ico.mp hi).1
        have hi_lt : i < m := (Finset.mem_Ico.mp hi).2
        exact hp.dvd_choose_self (by omega) hi_lt
    have h1mem : 1 ∈ Finset.Ico 1 m := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hb_collapse : ∑ i ∈ Finset.Ico 1 m, b i * (m.choose i : ℤ) = b 1 * (m : ℤ) := by
      rw [Finset.sum_eq_single 1]
      · simp
      · intro i hi hi1
        rw [hb_prime hp i hi hi1, zero_mul]
      · intro h; exact absurd h1mem h
    rw [hb_collapse, hdiv_eq] at hb_sum
    have hb1 : b 1 = 1 := by
      have hm_ne : (m : ℤ) ≠ 0 := by omega
      exact mul_right_cancel₀ hm_ne (by simpa using hb_sum)
    rw [← OMA.Proof_mo_514984.alpha_one_eq_reciprocal g hm, Finset.sum_eq_single 1]
    · simp [hb1]
    · intro i hi hi1
      simp [hb_prime hp i hi hi1]
    · intro h; exact absurd h1mem h

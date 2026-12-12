import OMAStatements.S_mo_272597

namespace OMA.P_mo_272597

open OMA.S_mo_272597

section CentralBidegree

private def gaussStep : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k + 1 =>
    let p := gaussStep k
    (3 * p.1 - 4 * p.2, 4 * p.1 + 3 * p.2)

private lemma gaussStep_eq (k : ℕ) :
    (3 + 4 * Complex.I : ℂ) ^ k = ((gaussStep k).1 : ℂ) + ((gaussStep k).2 : ℂ) * Complex.I := by
  induction k with
  | zero => simp [gaussStep]
  | succ k ih =>
    rw [pow_succ, ih]
    simp only [gaussStep, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    apply Complex.ext <;> simp <;> ring

private lemma gaussStep_mod5 (k : ℕ) (hk : 0 < k) :
    (gaussStep k).1 % 5 = 3 ∧ (gaussStep k).2 % 5 = 4 := by
  induction k with
  | zero => exact absurd hk (Nat.lt_irrefl 0)
  | succ m ih =>
    cases m with
    | zero => decide
    | succ m' =>
      rcases ih (Nat.succ_pos m') with ⟨h1, h2⟩
      have hrec : gaussStep (m' + 2) =
          (3 * (gaussStep (m' + 1)).1 - 4 * (gaussStep (m' + 1)).2,
           4 * (gaussStep (m' + 1)).1 + 3 * (gaussStep (m' + 1)).2) := rfl
      rw [hrec]
      omega

private lemma pow_three_four_ne_five (k : ℕ) (hk : 0 < k) :
    (3 + 4 * Complex.I : ℂ) ^ k ≠ (5 : ℂ) ^ k := by
  intro heq
  have him := congrArg Complex.im heq
  rw [gaussStep_eq k] at him
  have h5im : ((5 : ℂ) ^ k).im = 0 := by
    have hcast : (5 : ℂ) ^ k = (((5 : ℝ) ^ k : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.ofReal_im]
  rw [h5im] at him
  simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re,
    Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at him
  have hy0 : (gaussStep k).2 = 0 := by exact_mod_cast him
  have hmod := (gaussStep_mod5 k hk).2
  omega

private lemma two_zpow_eq_one_iff (m : ℤ) : (2 : ℂ) ^ m = 1 ↔ m = 0 := by
  constructor
  · intro hm
    by_cases h0 : m = 0
    · exact h0
    · exfalso
      have hpos_pow : ∀ k : ℕ, 0 < k → (2 : ℂ) ^ k ≠ 1 := by
        intro k hk heq
        have hre := congrArg Complex.re heq
        have h2 : ((2 : ℂ) ^ k).re = (2 : ℝ) ^ k := by
          have hcast : (2 : ℂ) ^ k = (((2 : ℝ) ^ k : ℝ) : ℂ) := by push_cast; rfl
          rw [hcast, Complex.ofReal_re]
        rw [h2, Complex.one_re] at hre
        have hnat : (2 : ℕ) ^ k = 1 := by exact_mod_cast hre
        have hge : 2 ≤ 2 ^ k := by
          calc 2 = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
        omega
      cases m with
      | ofNat k =>
        have hk : 0 < k := Nat.pos_of_ne_zero (fun hk0 => h0 (by simp [hk0]))
        exact hpos_pow k hk (by simpa using hm)
      | negSucc k =>
        have hinv : ((2 : ℂ) ^ (k + 1))⁻¹ = 1 := by simpa [zpow_negSucc] using hm
        have hpow : (2 : ℂ) ^ (k + 1) = 1 := inv_eq_one.mp hinv
        exact hpos_pow (k + 1) (Nat.succ_pos k) hpow
  · intro hm; subst hm; simp

private lemma bidegree_unique (a b : ℤ)
    (h : ∀ z : ℂ, z ≠ 0 → z ^ a * (starRingEnd ℂ z) ^ b = 1) : a = 0 ∧ b = 0 := by
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  have h2 := h 2 h2ne
  have h2conj : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
  rw [h2conj, ← zpow_add₀ h2ne] at h2
  have hab : a + b = 0 := (two_zpow_eq_one_iff (a + b)).mp h2
  have hb : b = -a := eq_neg_of_add_eq_zero_right hab
  suffices ha : a = 0 by exact ⟨ha, by omega⟩
  by_contra ha
  let z : ℂ := 2 + Complex.I
  have hzne : z ≠ 0 := by
    intro hz0
    have := congrArg Complex.re hz0
    simp [z] at this
  have hconjz : (starRingEnd ℂ) z = 2 - Complex.I := by
    simp [z, sub_eq_add_neg, map_ofNat]
  have hconj_ne : (2 - Complex.I : ℂ) ≠ 0 := by
    intro hz0
    have := congrArg Complex.re hz0
    simp at this
  have hz_eq := h z hzne
  rw [hb, hconjz] at hz_eq
  have hk_pos : 0 < a.natAbs := Int.natAbs_pos.mpr ha
  have hpow_eq : (2 + Complex.I : ℂ) ^ a.natAbs = (2 - Complex.I : ℂ) ^ a.natAbs := by
    cases a with
    | ofNat k =>
      simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast, zpow_natCast, zpow_neg] at hz_eq ⊢
      have hne : (2 - Complex.I : ℂ) ^ k ≠ 0 := pow_ne_zero k hconj_ne
      calc (2 + Complex.I : ℂ) ^ k
          = (2 + Complex.I : ℂ) ^ k * ((2 - Complex.I : ℂ) ^ k)⁻¹ * (2 - Complex.I : ℂ) ^ k := by
            rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
        _ = 1 * (2 - Complex.I : ℂ) ^ k := by rw [hz_eq]
        _ = (2 - Complex.I : ℂ) ^ k := one_mul _
    | negSucc k =>
      have hneg : -Int.negSucc k = ((k + 1 : ℕ) : ℤ) := rfl
      rw [hneg, zpow_negSucc, zpow_natCast] at hz_eq
      simp only [Int.natAbs_negSucc]
      have hne : (2 + Complex.I : ℂ) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hzne
      calc (2 + Complex.I : ℂ) ^ (k + 1)
          = (2 + Complex.I : ℂ) ^ (k + 1) * 1 := (mul_one _).symm
        _ = (2 + Complex.I : ℂ) ^ (k + 1) * (((2 + Complex.I : ℂ) ^ (k + 1))⁻¹ * (2 - Complex.I : ℂ) ^ (k + 1)) := by
            rw [← hz_eq]
        _ = (2 - Complex.I : ℂ) ^ (k + 1) := by
            rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  have hmul : (3 + 4 * Complex.I : ℂ) ^ a.natAbs = (5 : ℂ) ^ a.natAbs := by
    have hsq1 : (2 + Complex.I : ℂ) * (2 + Complex.I) = 3 + 4 * Complex.I := by
      apply Complex.ext <;> simp <;> ring
    have hsq2 : (2 - Complex.I : ℂ) * (2 + Complex.I) = 5 := by
      apply Complex.ext
      · simp; ring
      · simp
    calc (3 + 4 * Complex.I : ℂ) ^ a.natAbs
        = ((2 + Complex.I : ℂ) * (2 + Complex.I)) ^ a.natAbs := by rw [hsq1]
      _ = (2 + Complex.I : ℂ) ^ a.natAbs * (2 + Complex.I : ℂ) ^ a.natAbs := mul_pow _ _ _
      _ = (2 - Complex.I : ℂ) ^ a.natAbs * (2 + Complex.I : ℂ) ^ a.natAbs := by rw [hpow_eq]
      _ = ((2 - Complex.I : ℂ) * (2 + Complex.I)) ^ a.natAbs := (mul_pow _ _ _).symm
      _ = (5 : ℂ) ^ a.natAbs := by rw [hsq2]
  exact pow_three_four_ne_five a.natAbs hk_pos hmul

end CentralBidegree

section ScalarActions

private lemma prod_scalar_mat {n k : ℕ} (c : ℂ) (i j : Fin k → Fin n) :
    (∏ a : Fin k, (c • (1 : Matrix (Fin n) (Fin n) ℂ)) (i a) (j a)) =
      if j = i then c ^ k else 0 := by
  by_cases hji : j = i
  · subst hji
    simp
  · simp only [hji, ↓reduceIte]
    have hex : ∃ a : Fin k, i a ≠ j a := by
      by_contra hall
      push Not at hall
      exact hji (funext fun a => (hall a).symm)
    rcases hex with ⟨a, ha⟩
    refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
    simp [ha]

private lemma scalarGL_transpose_inv (n : ℕ) (z : ℂ) (hz : z ≠ 0) :
    (scalarGL n z hz).inv.transpose = z⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j
  simp only [scalarGL, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := fun hji => h hji.symm
    simp [h, h']

private lemma scalarGL_conjMat (n : ℕ) (z : ℂ) (hz : z ≠ 0) :
    conjMat (scalarGL n z hz).mat = (starRingEnd ℂ z) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j
  simp only [scalarGL, conjMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  by_cases h : i = j <;> simp [h]

private lemma scalarGL_conjInv_transpose (n : ℕ) (z : ℂ) (hz : z ≠ 0) :
    (conjMat (scalarGL n z hz).inv).transpose =
      (starRingEnd ℂ z)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j
  simp only [scalarGL, conjMat, Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := fun hji => h hji.symm
    simp [h, h']

private lemma zpow_sub_nat {w : ℂ} (hw : w ≠ 0) (p q : ℕ) :
    w ^ p * (w⁻¹) ^ q = w ^ ((p : ℤ) - (q : ℤ)) := by
  rw [zpow_sub₀ hw, zpow_natCast, zpow_natCast, div_eq_mul_inv, inv_pow]

private lemma mixedAct_scalarGL {n p q r s : ℕ} (z : ℂ) (hz : z ≠ 0)
    (T : MixedTensor n p q r s) (ip : Fin p → Fin n) (iq : Fin q → Fin n)
    (ir : Fin r → Fin n) (is_ : Fin s → Fin n) :
    mixedAct (scalarGL n z hz) T ip iq ir is_ =
      z ^ ((p : ℤ) - (q : ℤ)) * (starRingEnd ℂ z) ^ ((r : ℤ) - (s : ℤ)) * T ip iq ir is_ := by
  unfold mixedAct
  rw [scalarGL_transpose_inv, scalarGL_conjMat, scalarGL_conjInv_transpose]
  change ∑ jp, ∑ jq, ∑ jr, ∑ js,
      (∏ a, (z • (1 : Matrix (Fin n) (Fin n) ℂ)) (ip a) (jp a)) *
      (∏ b, (z⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ)) (iq b) (jq b)) *
      (∏ c, ((starRingEnd ℂ z) • (1 : Matrix (Fin n) (Fin n) ℂ)) (ir c) (jr c)) *
      (∏ d, ((starRingEnd ℂ z)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ)) (is_ d) (js d)) *
      T jp jq jr js = _
  simp_rw [prod_scalar_mat]
  simp only [ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hcz : (starRingEnd ℂ) z ≠ 0 := by
    intro h0
    have h1 := congrArg (starRingEnd ℂ) h0
    simp at h1
    exact hz h1
  have h1 : z ^ p * (z⁻¹) ^ q * (starRingEnd ℂ z) ^ r * ((starRingEnd ℂ z)⁻¹) ^ s =
      (z ^ p * (z⁻¹) ^ q) * ((starRingEnd ℂ z) ^ r * ((starRingEnd ℂ z)⁻¹) ^ s) := by ring
  rw [h1, zpow_sub_nat hz p q, zpow_sub_nat hcz r s]

private lemma stdAct_scalarGL {n : ℕ} (z : ℂ) (hz : z ≠ 0) (v : Fin n → ℂ) :
    stdAct (scalarGL n z hz) v = fun i => z * v i := by
  funext i
  simp [stdAct, scalarGL, Matrix.one_apply]

private lemma dualAct_scalarGL {n : ℕ} (z : ℂ) (hz : z ≠ 0) (v : Fin n → ℂ) :
    dualAct (scalarGL n z hz) v = fun i => z⁻¹ * v i := by
  funext i
  rw [dualAct, scalarGL_transpose_inv]
  simp [Matrix.one_apply]

private lemma conjAct_scalarGL {n : ℕ} (z : ℂ) (hz : z ≠ 0) (v : Fin n → ℂ) :
    conjAct (scalarGL n z hz) v = fun i => (starRingEnd ℂ z) * v i := by
  funext i
  rw [conjAct, scalarGL_conjMat]
  simp [Matrix.one_apply]

private lemma conjDualAct_scalarGL {n : ℕ} (z : ℂ) (hz : z ≠ 0) (v : Fin n → ℂ) :
    conjDualAct (scalarGL n z hz) v = fun i => (starRingEnd ℂ z)⁻¹ * v i := by
  funext i
  rw [conjDualAct, scalarGL_conjInv_transpose]
  simp [Matrix.one_apply]

private lemma equivMap_zero_of_bidegree_ne {n p q r s : ℕ}
    (act : GLMat n → (Fin n → ℂ) → (Fin n → ℂ))
    (a0 b0 : ℤ)
    (hact : ∀ (z : ℂ) (hz : z ≠ 0) (v : Fin n → ℂ),
      act (scalarGL n z hz) v = fun i => (z ^ a0 * (starRingEnd ℂ z) ^ b0) * v i)
    (hne : ¬ ((p : ℤ) - (q : ℤ) = a0 ∧ (r : ℤ) - (s : ℤ) = b0))
    (f : (Fin n → ℂ) → MixedTensor n p q r s) (hf : IsEquivMap act f)
    (v : Fin n → ℂ) (ip : Fin p → Fin n) (iq : Fin q → Fin n)
    (ir : Fin r → Fin n) (is_ : Fin s → Fin n) :
    f v ip iq ir is_ = 0 := by
  by_contra hfv
  have hall : ∀ z : ℂ, z ≠ 0 →
      z ^ ((p : ℤ) - (q : ℤ) - a0) * (starRingEnd ℂ z) ^ ((r : ℤ) - (s : ℤ) - b0) = 1 := by
    intro z hz
    have heq := hf.2 (scalarGL n z hz) v ip iq ir is_
    rw [hact z hz v, hf.1, mixedAct_scalarGL] at heq
    have hcoeff : z ^ a0 * (starRingEnd ℂ z) ^ b0 =
        z ^ ((p : ℤ) - (q : ℤ)) * (starRingEnd ℂ z) ^ ((r : ℤ) - (s : ℤ)) :=
      mul_right_cancel₀ hfv heq
    have hcz : (starRingEnd ℂ) z ≠ 0 := by
      intro h0
      have h1 := congrArg (starRingEnd ℂ) h0
      simp at h1
      exact hz h1
    have hza : z ^ a0 ≠ 0 := zpow_ne_zero a0 hz
    have hzb : (starRingEnd ℂ z) ^ b0 ≠ 0 := zpow_ne_zero b0 hcz
    rw [zpow_sub₀ hz, zpow_sub₀ hcz, div_mul_div_comm, ← hcoeff]
    exact div_self (mul_ne_zero hza hzb)
  rcases bidegree_unique ((p : ℤ) - (q : ℤ) - a0) ((r : ℤ) - (s : ℤ) - b0) hall with ⟨ha, hb⟩
  exact hne ⟨by omega, by omega⟩

end ScalarActions

section ComplexificationAndCollapse

private lemma conjMat_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    conjMat (A + B) = conjMat A + conjMat B := by
  ext i j; simp [conjMat]

private lemma conjMat_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    conjMat (A - B) = conjMat A - conjMat B := by
  ext i j; simp [conjMat]

private lemma conjMat_smul {n : ℕ} (c : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    conjMat (c • A) = (starRingEnd ℂ c) • conjMat A := by
  ext i j; simp [conjMat]

private lemma conjMat_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    conjMat (A * B) = conjMat A * conjMat B := by
  ext i j
  simp [conjMat, Matrix.mul_apply, map_sum]

private lemma conjMat_conjMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    conjMat (conjMat A) = A := by
  ext i j; simp [conjMat]

private lemma conjMat_lieBracket {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    conjMat (lieBracket A B) = lieBracket (conjMat A) (conjMat B) := by
  simp [lieBracket, conjMat_sub, conjMat_mul]

private noncomputable def cpxSplitInv {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) : ComplexifiedGL n :=
  ((1 / 2 : ℂ) • (Q.1 + conjMat Q.2), (-(Complex.I / 2) : ℂ) • (Q.1 - conjMat Q.2))

private lemma part3_cpx_split :
    ∀ n : ℕ,
      (∀ (w : ℂ) (P : ComplexifiedGL n),
        cpxSplit (cpxSmul w P) = (w • (cpxSplit P).1, w • (cpxSplit P).2)) ∧
      (∀ P Q : ComplexifiedGL n,
        cpxSplit (cpxBracket P Q) =
          (lieBracket (cpxSplit P).1 (cpxSplit Q).1,
           lieBracket (cpxSplit P).2 (cpxSplit Q).2)) ∧
      Function.Bijective (@cpxSplit n) := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · intro w P
    apply Prod.ext
    · ext i j
      simp only [cpxSplit, cpxSmul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul]
      apply Complex.ext <;> simp <;> ring
    · ext i j
      simp only [cpxSplit, cpxSmul, conjMat_sub, conjMat_add, conjMat_smul, Complex.conj_ofReal,
        Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      apply Complex.ext <;> simp <;> ring
  · intro P Q
    apply Prod.ext
    · ext i j
      simp only [cpxSplit, cpxBracket, lieBracket, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.smul_mul, Matrix.mul_smul]
      apply Complex.ext <;> simp <;> ring
    · ext i j
      simp only [cpxSplit, cpxBracket, conjMat_sub, conjMat_add, conjMat_mul, lieBracket,
        Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul]
      apply Complex.ext <;> simp <;> ring
  · refine Function.bijective_iff_has_inverse.mpr ⟨cpxSplitInv, ?_, ?_⟩
    · intro P
      apply Prod.ext
      · ext i j
        simp only [cpxSplitInv, cpxSplit, conjMat_add, conjMat_smul, conjMat_conjMat,
          Complex.conj_I, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      · ext i j
        simp only [cpxSplitInv, cpxSplit, conjMat_add, conjMat_smul, conjMat_conjMat,
          Complex.conj_I, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        apply Complex.ext <;> simp <;> ring
    · intro Q
      apply Prod.ext
      · ext i j
        simp only [cpxSplitInv, cpxSplit, Matrix.add_apply, Matrix.sub_apply,
          Matrix.smul_apply, smul_eq_mul]
        apply Complex.ext <;> simp <;> ring
      · ext i j
        simp only [cpxSplitInv, cpxSplit, conjMat_add, conjMat_sub, conjMat_smul,
          conjMat_conjMat, map_neg, map_div₀, map_one, map_ofNat, Complex.conj_I,
          Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        apply Complex.ext <;> simp <;> ring

private lemma part4_unitary_orthogonal :
    ∀ (n : ℕ) (g : GLMat n),
      (conjTransposeMat g.mat = g.inv →
        (∀ v, conjAct g v = dualAct g v) ∧
        (∀ v, conjDualAct g v = stdAct g v)) ∧
      (conjMat g.mat = g.mat → g.mat.transpose = g.inv →
        (∀ v, dualAct g v = stdAct g v) ∧
        (∀ v, conjAct g v = stdAct g v) ∧
        (∀ v, conjDualAct g v = stdAct g v)) := by
  intro n g
  have hU : conjTransposeMat g.mat = g.inv →
      (∀ v, conjAct g v = dualAct g v) ∧ (∀ v, conjDualAct g v = stdAct g v) := by
    intro hunit
    have h1 : g.inv.transpose = conjMat g.mat := by
      rw [← hunit, conjTransposeMat, Matrix.transpose_transpose]
    have h2 : (conjMat g.inv).transpose = g.mat := by
      ext i j
      have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M j i) hunit
      simp only [conjTransposeMat, conjMat, Matrix.transpose_apply, Matrix.of_apply] at hij ⊢
      rw [← hij]
      simp
    refine ⟨fun v => by funext i; unfold conjAct dualAct; rw [h1],
      fun v => by funext i; unfold conjDualAct stdAct; rw [h2]⟩
  refine ⟨hU, ?_⟩
  intro hreal horth
  have hunit : conjTransposeMat g.mat = g.inv := by
    rw [conjTransposeMat, hreal, horth]
  rcases hU hunit with ⟨hcd, hcs⟩
  have hds : ∀ v, dualAct g v = stdAct g v := by
    intro v; funext i
    have ht : g.inv.transpose = g.mat := by rw [← horth, Matrix.transpose_transpose]
    unfold dualAct stdAct
    rw [ht]
  exact ⟨hds, fun v => (hcd v).trans (hds v), hcs⟩

end ComplexificationAndCollapse

section MainParts

private lemma part1_indispensable :
    ∀ (n : ℕ), 0 < n →
      (∀ (p q s : ℕ) (f : (Fin n → ℂ) → MixedTensor n p q 0 s),
        IsEquivMap conjAct f → ∀ v ip iq ir is_, f v ip iq ir is_ = 0) ∧
      (∀ (p q r : ℕ) (f : (Fin n → ℂ) → MixedTensor n p q r 0),
        IsEquivMap conjDualAct f → ∀ v ip iq ir is_, f v ip iq ir is_ = 0) ∧
      (∀ (p r s : ℕ) (f : (Fin n → ℂ) → MixedTensor n p 0 r s),
        IsEquivMap dualAct f → ∀ v ip iq ir is_, f v ip iq ir is_ = 0) ∧
      (∀ (q r s : ℕ) (f : (Fin n → ℂ) → MixedTensor n 0 q r s),
        IsEquivMap stdAct f → ∀ v ip iq ir is_, f v ip iq ir is_ = 0) := by
  intro n _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p q s f hf v ip iq ir is_
    exact equivMap_zero_of_bidegree_ne conjAct 0 1
      (fun z hz w => by simpa using conjAct_scalarGL z hz w)
      (fun ⟨_, hb⟩ => by omega) f hf v ip iq ir is_
  · intro p q r f hf v ip iq ir is_
    exact equivMap_zero_of_bidegree_ne conjDualAct 0 (-1)
      (fun z hz w => by simpa using conjDualAct_scalarGL z hz w)
      (fun ⟨_, hb⟩ => by omega) f hf v ip iq ir is_
  · intro p r s f hf v ip iq ir is_
    exact equivMap_zero_of_bidegree_ne dualAct (-1) 0
      (fun z hz w => by simpa using dualAct_scalarGL z hz w)
      (fun ⟨ha, _⟩ => by omega) f hf v ip iq ir is_
  · intro q r s f hf v ip iq ir is_
    exact equivMap_zero_of_bidegree_ne stdAct 1 0
      (fun z hz w => by simpa using stdAct_scalarGL z hz w)
      (fun ⟨ha, _⟩ => by omega) f hf v ip iq ir is_

private lemma part2_bidegree :
    (∀ (a b : ℤ), (∀ z : ℂ, z ≠ 0 → z ^ a * (starRingEnd ℂ z) ^ b = 1) → a = 0 ∧ b = 0) ∧
    (∀ (n : ℕ) (a b : ℤ), ∃ p q r s : ℕ, (p : ℤ) - (q : ℤ) = a ∧ (r : ℤ) - (s : ℤ) = b ∧
      ∀ (z : ℂ) (hz : z ≠ 0) (T : MixedTensor n p q r s) ip iq ir is_,
        mixedAct (scalarGL n z hz) T ip iq ir is_ =
          z ^ a * (starRingEnd ℂ z) ^ b * T ip iq ir is_) := by
  refine ⟨bidegree_unique, ?_⟩
  intro n a b
  refine ⟨a.toNat, (-a).toNat, b.toNat, (-b).toNat, ?_, ?_, ?_⟩
  · omega
  · omega
  · intro z hz T ip iq ir is_
    rw [mixedAct_scalarGL]
    have ha : ((a.toNat : ℤ) - ((-a).toNat : ℤ)) = a := by omega
    have hb : ((b.toNat : ℤ) - ((-b).toNat : ℤ)) = b := by omega
    rw [ha, hb]

end MainParts

end OMA.P_mo_272597

theorem OMA.solution : type_of% @OMA.S_mo_272597.main :=
  ⟨OMA.P_mo_272597.part1_indispensable,
   OMA.P_mo_272597.part2_bidegree,
   OMA.P_mo_272597.part3_cpx_split,
   OMA.P_mo_272597.part4_unitary_orthogonal⟩

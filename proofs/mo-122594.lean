import OMAStatements.S_mo_122594
import Mathlib

/-!
# Proof for `mo-122594`

Proves `OMA.S_mo_122594.main`: `SO(n + 1) = H n * M n`.
* Every `X ∈ hSet n` is skew-symmetric, so `(exp X)ᵀ = exp (-X)` gives `(exp X)ᵀ * exp X = 1`,
  and IVT on `t ↦ det (exp (t • X))` shows `det (exp X) = 1`. Thus `H n ≤ SO(n + 1)`.
* Conversely, given `k ∈ SO(n + 1)` with last column `v = k.mulVec e_n`, we write `v = c • e_n + u`
  (`u (last n) = 0`, `‖u‖² + c² = 1`) and construct a rank-2 skew matrix `X = skewVec (r • uhat)`
  in `hSet n` such that `(exp X).mulVec e_n = cos r • e_n + sin r • uhat = v` (via the exact
  complex-power recurrence `(X ^ k).mulVec e_n = Re((I * r)^k) • e_n + Im((I * r)^k) • uhat`).
  Setting `h = exp X ∈ H n` and `m = hᵀ * k ∈ M n` yields `k = h * m`.
-/

namespace OMA.P_mo_122594

private def skewVec {n : ℕ} (a : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j =>
    if j = Fin.last n ∧ i ≠ Fin.last n then a i
    else if i = Fin.last n ∧ j ≠ Fin.last n then -a j
    else 0

private lemma skewVec_mem_hSet {n : ℕ} (a : Fin (n + 1) → ℝ) :
    skewVec a ∈ OMA.S_mo_122594.hSet n := by
  refine ⟨?_, fun i j hi hj => by simp [skewVec, hi, hj]⟩
  ext i j
  by_cases hi : i = Fin.last n <;> by_cases hj : j = Fin.last n <;>
    simp [skewVec, hi, hj]

private lemma skewVec_mulVec_last {n : ℕ} (uhat : Fin (n + 1) → ℝ)
    (hu_last : uhat (Fin.last n) = 0) (r : ℝ) :
    (skewVec (r • uhat)).mulVec (Pi.single (Fin.last n) 1) = r • uhat := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (Fin.last n)]
  · by_cases hi : i = Fin.last n
    · subst hi; simp [skewVec, hu_last]
    · simp [skewVec, hi]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

private lemma skewVec_mulVec_uhat {n : ℕ} (uhat : Fin (n + 1) → ℝ)
    (hu_last : uhat (Fin.last n) = 0) (hu_norm : ∑ i : Fin (n + 1), uhat i ^ 2 = 1) (r : ℝ) :
    (skewVec (r • uhat)).mulVec uhat = (-r) • Pi.single (Fin.last n) 1 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  by_cases hi : i = Fin.last n
  · subst hi
    simp only [Pi.single_eq_same, mul_one]
    have hterm : ∀ j : Fin (n + 1),
        skewVec (r • uhat) (Fin.last n) j * uhat j = -(r * uhat j ^ 2) := by
      intro j
      by_cases hj : j = Fin.last n
      · subst hj; simp [skewVec, hu_last]
      · dsimp only [skewVec, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
        rw [if_neg (fun h => h.2 rfl), if_pos ⟨rfl, hj⟩]
        ring
    simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.mul_sum, hu_norm, mul_one]
  · simp only [Pi.single_eq_of_ne hi, mul_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j = Fin.last n
    · subst hj; simp [hu_last]
    · simp [skewVec, hi, hj]

private noncomputable def matBound {n : ℕ} (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : ℝ :=
  (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), |X i j|) + 1

private lemma matBound_pos {n : ℕ} (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    0 < matBound X := by
  have hnonneg : 0 ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), |X i j| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  dsimp [matBound]
  linarith

private lemma matBound_pow {n : ℕ} (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    ∀ (k : ℕ) (i j : Fin (n + 1)), |(X ^ k) i j| ≤ (matBound X) ^ k := by
  intro k
  induction k with
  | zero =>
      intro i j
      rw [pow_zero, pow_zero]
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  | succ k ih =>
      intro i j
      rw [pow_succ', Matrix.mul_apply]
      calc
        |∑ l : Fin (n + 1), X i l * (X ^ k) l j|
            ≤ ∑ l : Fin (n + 1), |X i l * (X ^ k) l j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ l : Fin (n + 1), |X i l| * |(X ^ k) l j| := by
            refine Finset.sum_congr rfl fun l _ => abs_mul _ _
        _ ≤ ∑ l : Fin (n + 1), |X i l| * (matBound X) ^ k := by
            refine Finset.sum_le_sum fun l _ =>
              mul_le_mul_of_nonneg_left (ih l j) (abs_nonneg _)
        _ = (∑ l : Fin (n + 1), |X i l|) * (matBound X) ^ k := (Finset.sum_mul _ _ _).symm
        _ ≤ matBound X * (matBound X) ^ k := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (le_of_lt (matBound_pos X)) k)
            have hrow : ∑ l : Fin (n + 1), |X i l| ≤ ∑ a : Fin (n + 1), ∑ l : Fin (n + 1), |X a l| :=
              Finset.single_le_sum (f := fun a : Fin (n + 1) => ∑ l : Fin (n + 1), |X a l|)
                (fun a _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
            dsimp [matBound]
            linarith
        _ = (matBound X) ^ (k + 1) := (pow_succ' (matBound X) k).symm

private lemma exp_summable_entry {n : ℕ} (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i j : Fin (n + 1)) :
    Summable (fun k : ℕ => ‖(k.factorial : ℝ)⁻¹ * (X ^ k) i j‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    (Real.summable_pow_div_factorial (matBound X))
  rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg _), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (matBound_pow X k i j) (inv_nonneg.mpr (Nat.cast_nonneg _))

private lemma exp_summable {n : ℕ} (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ • X ^ k) := by
  change Summable (fun k : ℕ => fun i j : Fin (n + 1) => (k.factorial : ℝ)⁻¹ * (X ^ k) i j)
  rw [Pi.summable]
  intro i
  rw [Pi.summable]
  intro j
  exact (exp_summable_entry X i j).of_norm

private lemma exp_entry {n : ℕ} (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i j : Fin (n + 1)) :
    (NormedSpace.exp X) i j = ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * (X ^ k) i j := by
  rw [NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  have hhas : HasSum (fun k : ℕ => fun a b : Fin (n + 1) => (k.factorial : ℝ)⁻¹ * (X ^ k) a b)
      (fun a b : Fin (n + 1) => (∑' k : ℕ, (k.factorial : ℝ)⁻¹ • X ^ k) a b) :=
    (exp_summable X).hasSum
  rw [Pi.hasSum] at hhas
  have hhas_i := hhas i
  rw [Pi.hasSum] at hhas_i
  exact (hhas_i j).tsum_eq.symm

private lemma exp_transpose_eq {n : ℕ} (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    (NormedSpace.exp X).transpose = NormedSpace.exp (X.transpose) := by
  ext i j
  simp only [Matrix.transpose_apply, exp_entry]
  refine tsum_congr fun k => ?_
  rw [← Matrix.transpose_pow, Matrix.transpose_apply]

private lemma exp_mul_exp_of_commute {n : ℕ}
    {A C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hAC : Commute A C) :
    NormedSpace.exp A * NormedSpace.exp C = NormedSpace.exp (A + C) := by
  ext i j
  rw [Matrix.mul_apply, exp_entry]
  have h1 : ∀ l : Fin (n + 1),
      (NormedSpace.exp A) i l * (NormedSpace.exp C) l j =
        ∑' k : ℕ, ∑ m ∈ Finset.range (k + 1),
          ((m.factorial : ℝ)⁻¹ * (A ^ m) i l) * (((k - m).factorial : ℝ)⁻¹ * (C ^ (k - m)) l j) := by
    intro l
    rw [exp_entry A i l, exp_entry C l j,
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
        (exp_summable_entry A i l) (exp_summable_entry C l j)]
    refine tsum_congr fun k => ?_
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
      (fun ab : ℕ × ℕ => ((ab.1.factorial : ℝ)⁻¹ * (A ^ ab.1) i l) *
        ((ab.2.factorial : ℝ)⁻¹ * (C ^ ab.2) l j)) k
  simp_rw [h1]
  have hchoose : ∀ (k m : ℕ), m ≤ k →
      ((m.factorial : ℝ)⁻¹ * (((k - m).factorial : ℝ)⁻¹)) =
        (k.factorial : ℝ)⁻¹ * (k.choose m : ℝ) := by
    intro k m hm
    have hfac := congrArg (Nat.cast (R := ℝ)) (Nat.choose_mul_factorial_mul_factorial hm)
    push_cast at hfac
    have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hkm0 : ((k - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - m))
    have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp
    linear_combination -hfac
  have hsum_cp : ∀ l : Fin (n + 1),
      Summable (fun k : ℕ => ∑ m ∈ Finset.range (k + 1),
        ((m.factorial : ℝ)⁻¹ * (A ^ m) i l) *
          (((k - m).factorial : ℝ)⁻¹ * (C ^ (k - m)) l j)) := by
    intro l
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (Real.summable_pow_div_factorial (matBound A + matBound C))
    rw [Real.norm_eq_abs]
    calc
      |∑ m ∈ Finset.range (k + 1),
          ((m.factorial : ℝ)⁻¹ * (A ^ m) i l) *
            (((k - m).factorial : ℝ)⁻¹ * (C ^ (k - m)) l j)|
          ≤ ∑ m ∈ Finset.range (k + 1),
              |((m.factorial : ℝ)⁻¹ * (A ^ m) i l) *
                (((k - m).factorial : ℝ)⁻¹ * (C ^ (k - m)) l j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.range (k + 1),
            ((m.factorial : ℝ)⁻¹ * (matBound A) ^ m) *
              (((k - m).factorial : ℝ)⁻¹ * (matBound C) ^ (k - m)) := by
          refine Finset.sum_le_sum fun m _ => ?_
          have hmabs : |(m.factorial : ℝ)⁻¹| = (m.factorial : ℝ)⁻¹ :=
            abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          have hkmabs : |((k - m).factorial : ℝ)⁻¹| = ((k - m).factorial : ℝ)⁻¹ :=
            abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          rw [abs_mul, abs_mul, abs_mul, hmabs, hkmabs]
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left (matBound_pow A m i l) (inv_nonneg.mpr (Nat.cast_nonneg _)))
            (mul_le_mul_of_nonneg_left (matBound_pow C (k - m) l j)
              (inv_nonneg.mpr (Nat.cast_nonneg _)))
            (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (abs_nonneg _))
            (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
              (pow_nonneg (le_of_lt (matBound_pos A)) _))
      _ = ∑ m ∈ Finset.range (k + 1),
            (k.factorial : ℝ)⁻¹ * ((k.choose m : ℝ) * ((matBound A) ^ m * (matBound C) ^ (k - m))) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          have hcm := hchoose k m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
          calc
            ((m.factorial : ℝ)⁻¹ * (matBound A) ^ m) *
                (((k - m).factorial : ℝ)⁻¹ * (matBound C) ^ (k - m))
                = ((m.factorial : ℝ)⁻¹ * ((k - m).factorial : ℝ)⁻¹) *
                    ((matBound A) ^ m * (matBound C) ^ (k - m)) := by ring
            _ = ((k.factorial : ℝ)⁻¹ * (k.choose m : ℝ)) *
                    ((matBound A) ^ m * (matBound C) ^ (k - m)) := by rw [hcm]
            _ = (k.factorial : ℝ)⁻¹ * ((k.choose m : ℝ) *
                    ((matBound A) ^ m * (matBound C) ^ (k - m))) := by ring
      _ = (k.factorial : ℝ)⁻¹ * ∑ m ∈ Finset.range (k + 1),
            (matBound A) ^ m * (matBound C) ^ (k - m) * (k.choose m : ℝ) := by
          rw [← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun m _ => by ring
      _ = (matBound A + matBound C) ^ k / (k.factorial : ℝ) := by
          rw [add_pow, div_eq_inv_mul]
  rw [← Summable.tsum_finsetSum (fun l _ => hsum_cp l)]
  refine tsum_congr fun k => ?_
  rw [Finset.sum_comm]
  have hmul_nat : ∀ (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (c : ℕ),
      (M * (c : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) i j = M i j * (c : ℝ) := by
    intro M c
    induction c with
    | zero => simp
    | succ c ih =>
        rw [Nat.cast_succ, mul_add, mul_one, Matrix.add_apply, ih]
        push_cast
        ring
  have hsum_entry : ∀ (s : Finset ℕ) (F : ℕ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
      (∑ m ∈ s, F m) i j = ∑ m ∈ s, F m i j := by
    intro s F
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  calc
    (∑ m ∈ Finset.range (k + 1), ∑ l : Fin (n + 1),
        ((m.factorial : ℝ)⁻¹ * (A ^ m) i l) * (((k - m).factorial : ℝ)⁻¹ * (C ^ (k - m)) l j))
        = ∑ m ∈ Finset.range (k + 1), (k.factorial : ℝ)⁻¹ *
            ((∑ l : Fin (n + 1), (A ^ m) i l * (C ^ (k - m)) l j) * (k.choose m : ℝ)) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          have hcm := hchoose k m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
          calc
            (∑ l : Fin (n + 1),
                ((m.factorial : ℝ)⁻¹ * (A ^ m) i l) * (((k - m).factorial : ℝ)⁻¹ * (C ^ (k - m)) l j))
                = ∑ l : Fin (n + 1),
                    ((m.factorial : ℝ)⁻¹ * ((k - m).factorial : ℝ)⁻¹) *
                      ((A ^ m) i l * (C ^ (k - m)) l j) := by
                  refine Finset.sum_congr rfl fun l _ => by ring
            _ = ((m.factorial : ℝ)⁻¹ * ((k - m).factorial : ℝ)⁻¹) *
                    ∑ l : Fin (n + 1), (A ^ m) i l * (C ^ (k - m)) l j := (Finset.mul_sum _ _ _).symm
            _ = (k.factorial : ℝ)⁻¹ *
                    ((∑ l : Fin (n + 1), (A ^ m) i l * (C ^ (k - m)) l j) * (k.choose m : ℝ)) := by
                  rw [hcm]
                  ring
    _ = (k.factorial : ℝ)⁻¹ * ∑ m ∈ Finset.range (k + 1),
          ((A ^ m * C ^ (k - m)) * (k.choose m : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) i j := by
          rw [← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [hmul_nat, ← Matrix.mul_apply]
    _ = (k.factorial : ℝ)⁻¹ * ((A + C) ^ k) i j := by
          rw [← hsum_entry, ← hAC.add_pow k]

private lemma exp_mem_SO_of_skew {n : ℕ} {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hX : X.transpose = -X) :
    NormedSpace.exp X ∈ Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ := by
  have horth : ∀ t : ℝ, (NormedSpace.exp (t • X)).transpose * NormedSpace.exp (t • X) = 1 ∧
      NormedSpace.exp (t • X) * (NormedSpace.exp (t • X)).transpose = 1 := by
    intro t
    have htX : (t • X).transpose = -(t • X) := by rw [Matrix.transpose_smul, hX, smul_neg]
    rw [exp_transpose_eq, htX]
    constructor
    · rw [exp_mul_exp_of_commute (Commute.neg_left (Commute.refl _)), neg_add_cancel,
        NormedSpace.exp_zero]
    · rw [exp_mul_exp_of_commute (Commute.neg_right (Commute.refl _)), add_neg_cancel,
        NormedSpace.exp_zero]
  have hdet_sq : ∀ t : ℝ, (NormedSpace.exp (t • X)).det ^ 2 = 1 := by
    intro t
    have h := congrArg Matrix.det (horth t).1
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    linarith [h]
  have hdet1 : (NormedSpace.exp X).det = 1 := by
    let f : ℝ → ℝ := fun t => (NormedSpace.exp (t • X)).det
    have hf0 : f 0 = 1 := by simp [f]
    have hpow_smul : ∀ (k : ℕ) (t : ℝ), (t • X) ^ k = t ^ k • X ^ k := by
      intro k t
      induction k with
      | zero => simp
      | succ k ih =>
          rw [pow_succ' (t • X) k, pow_succ' t k, pow_succ' X k, ih, Matrix.smul_mul,
            Matrix.mul_smul, smul_smul]
    have hentry_cont : ∀ i j : Fin (n + 1),
        ContinuousOn (fun t : ℝ => (NormedSpace.exp (t • X)) i j) (Set.Icc (0 : ℝ) 1) := by
      intro i j
      have heq : (fun t : ℝ => (NormedSpace.exp (t • X)) i j) =
          fun t : ℝ => ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * (X ^ k) i j * t ^ k := by
        ext t
        rw [exp_entry]
        refine tsum_congr fun k => ?_
        rw [hpow_smul k t, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [heq]
      refine continuousOn_tsum
        (u := fun k : ℕ => (matBound X) ^ k / (k.factorial : ℝ))
        (fun k => (continuous_const.mul (continuous_pow k)).continuousOn)
        (Real.summable_pow_div_factorial (matBound X)) ?_
      intro k t ht
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg _),
        abs_pow, div_eq_inv_mul]
      have ht1 : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
      have htp : |t| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg t) ht1
      calc
        (k.factorial : ℝ)⁻¹ * |(X ^ k) i j| * |t| ^ k
            ≤ (k.factorial : ℝ)⁻¹ * (matBound X) ^ k * 1 := by
              refine mul_le_mul
                (mul_le_mul_of_nonneg_left (matBound_pow X k i j) (inv_nonneg.mpr (Nat.cast_nonneg _)))
                htp (pow_nonneg (abs_nonneg _) k)
                (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
                  (pow_nonneg (le_of_lt (matBound_pos X)) k))
        _ = (k.factorial : ℝ)⁻¹ * (matBound X) ^ k := mul_one _
    have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
      have hfeq : f = fun t : ℝ => ∑ σ : Equiv.Perm (Fin (n + 1)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin (n + 1), (NormedSpace.exp (t • X)) (σ i) i := by
        ext t
        change (NormedSpace.exp (t • X)).det = _
        rw [Matrix.det_apply']
      rw [hfeq]
      refine continuousOn_finsetSum _ fun σ _ =>
        continuousOn_const.mul (continuousOn_finsetProd _ fun i _ => hentry_cont (σ i) i)
    have hsq1 : (NormedSpace.exp X).det ^ 2 = 1 := by simpa using hdet_sq 1
    let d : ℝ := (NormedSpace.exp X).det
    have h1 : d = 1 ∨ d = -1 := by
      have hfac : (d - 1) * (d + 1) = 0 := by
        have h' : d ^ 2 = 1 := hsq1
        linarith [show (d - 1) * (d + 1) = d ^ 2 - 1 by ring]
      rcases mul_eq_zero.mp hfac with ha | hb
      · exact Or.inl (sub_eq_zero.mp ha)
      · exact Or.inr (add_eq_zero_iff_eq_neg.mp hb)
    rcases h1 with hpos | hneg
    · exact hpos
    · have hf1 : f 1 = -1 := by simpa [f, d] using hneg
      have h0mem : (0 : ℝ) ∈ Set.Icc (f 1) (f 0) := by rw [hf0, hf1]; norm_num
      obtain ⟨c, _, hfc⟩ :=
        intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hf_cont h0mem
      have hsqc := hdet_sq c
      change f c ^ 2 = 1 at hsqc
      rw [hfc] at hsqc
      norm_num at hsqc
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨?_, hdet1⟩
  rw [Matrix.mem_orthogonalGroup_iff]
  simpa using (horth 1).2

private lemma exp_skewVec_mulVec {n : ℕ} (uhat : Fin (n + 1) → ℝ)
    (hu_last : uhat (Fin.last n) = 0) (hu_norm : ∑ i : Fin (n + 1), uhat i ^ 2 = 1) (r : ℝ) :
    (NormedSpace.exp (skewVec (r • uhat))).mulVec (Pi.single (Fin.last n) 1) =
      Real.cos r • Pi.single (Fin.last n) 1 + Real.sin r • uhat := by
  let X := skewVec (r • uhat)
  let e : Fin (n + 1) → ℝ := Pi.single (Fin.last n) 1
  have hpow : ∀ k : ℕ, (X ^ k).mulVec e =
      ((Complex.I * (r : ℂ)) ^ k).re • e + ((Complex.I * (r : ℂ)) ^ k).im • uhat := by
    intro k
    induction k with
    | zero =>
        rw [pow_zero, Matrix.one_mulVec]
        simp [e]
    | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_add,
          Matrix.mulVec_smul, Matrix.mulVec_smul,
          skewVec_mulVec_last uhat hu_last r, skewVec_mulVec_uhat uhat hu_last hu_norm r]
        rw [pow_succ]
        simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_zero]
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
  have hhasC : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • (Complex.I * (r : ℂ)) ^ k)
      (Complex.exp (Complex.I * (r : ℂ))) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℝ]
    refine Summable.hasSum (Summable.of_norm ?_)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (Real.summable_pow_div_factorial |r|)
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Nat.cast_nonneg _), norm_pow,
      norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, div_eq_inv_mul]
  have hhas_re : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ * ((Complex.I * (r : ℂ)) ^ k).re)
      (Real.cos r) := by
    have h := Complex.reCLM.hasSum hhasC
    simpa [mul_comm Complex.I (r : ℂ), Complex.exp_ofReal_mul_I_re, Complex.smul_re,
      smul_eq_mul] using h
  have hhas_im : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ * ((Complex.I * (r : ℂ)) ^ k).im)
      (Real.sin r) := by
    have h := Complex.imCLM.hasSum hhasC
    simpa [mul_comm Complex.I (r : ℂ), Complex.exp_ofReal_mul_I_im, Complex.smul_im,
      smul_eq_mul] using h
  ext i
  have hmvec : ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, A.mulVec e i = A i (Fin.last n) := by
    intro A
    simp only [e, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single (Fin.last n)]
    · simp
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · intro h
      exact absurd (Finset.mem_univ (Fin.last n)) h
  rw [hmvec (NormedSpace.exp X), exp_entry]
  have hsum_i : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ * (X ^ k) i (Fin.last n))
      (Real.cos r * e i + Real.sin r * uhat i) := by
    have hcomb := (hhas_re.mul_right (e i)).add (hhas_im.mul_right (uhat i))
    refine hcomb.congr_fun fun k => ?_
    have hk := congrFun (hpow k) i
    rw [hmvec (X ^ k)] at hk
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
    rw [hk]
    ring
  simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hsum_i.tsum_eq

end OMA.P_mo_122594

theorem OMA.solution : type_of% @OMA.S_mo_122594.main := by
  intro n k
  constructor
  · intro hk
    let e : Fin (n + 1) → ℝ := Pi.single (Fin.last n) 1
    let v : Fin (n + 1) → ℝ := k.mulVec e
    let c : ℝ := v (Fin.last n)
    let u : Fin (n + 1) → ℝ := fun i => if i = Fin.last n then 0 else v i
    have hv_sum : ∑ i : Fin (n + 1), v i ^ 2 = 1 := by
      have hkT : k.transpose * k = 1 := (Matrix.mem_unitaryGroup_iff'.mp hk.1)
      have hdot : (k.transpose * k) (Fin.last n) (Fin.last n) = 1 := by rw [hkT]; simp
      have hvi : ∀ i, v i = k i (Fin.last n) := fun i => by
        simp [v, e]
      simp_rw [hvi]
      simpa [Matrix.mul_apply, sq] using hdot
    have hu_last : u (Fin.last n) = 0 := by simp [u]
    have hsplit : ∑ i : Fin (n + 1), u i ^ 2 + c ^ 2 = 1 := by
      have hadd : ∑ i : Fin (n + 1), u i ^ 2 + c ^ 2 = ∑ i : Fin (n + 1), v i ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ (fun i => u i ^ 2) (Finset.mem_univ (Fin.last n))]
        rw [← Finset.add_sum_erase Finset.univ (fun i => v i ^ 2) (Finset.mem_univ (Fin.last n))]
        have h1 : u (Fin.last n) ^ 2 = 0 := by simp [u]
        have h2 : ∑ i ∈ Finset.univ.erase (Fin.last n), u i ^ 2 =
            ∑ i ∈ Finset.univ.erase (Fin.last n), v i ^ 2 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          simp [u, (Finset.mem_erase.mp hi).1]
        rw [h1, zero_add, h2]
        dsimp [c]; ring
      rw [hadd, hv_sum]
    have hex_X : ∃ X ∈ OMA.S_mo_122594.hSet n, (NormedSpace.exp X).mulVec e = v := by
      let S : ℝ := Real.sqrt (∑ i : Fin (n + 1), u i ^ 2)
      have hS_sq : S ^ 2 = ∑ i : Fin (n + 1), u i ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      by_cases hS0 : S = 0
      · have hu0 : ∀ i, u i = 0 := by
          have hsum0 : ∑ i : Fin (n + 1), u i ^ 2 = 0 := by rw [← hS_sq, hS0]; norm_num
          intro i
          have hle := Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)
          rw [hsum0] at hle
          exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
        have hc_sq : c ^ 2 = 1 := by
          have hsum0 : ∑ i : Fin (n + 1), u i ^ 2 = 0 := by rw [← hS_sq, hS0]; norm_num
          linarith [hsplit]
        have hc_cases : c = 1 ∨ c = -1 := by
          have : (c - 1) * (c + 1) = 0 := by linarith
          rcases mul_eq_zero.mp this with ha | hb
          · exact Or.inl (sub_eq_zero.mp ha)
          · exact Or.inr (add_eq_zero_iff_eq_neg.mp hb)
        rcases hc_cases with hc1 | hcm1
        · refine ⟨0, ⟨by simp, fun _ _ _ _ => rfl⟩, ?_⟩
          rw [NormedSpace.exp_zero, Matrix.one_mulVec]
          ext i
          by_cases hi : i = Fin.last n
          · subst hi; simp [e, c, hc1]
          · have h0 := hu0 i
            simp [u, hi] at h0
            simp [e, hi, h0]
        · have hn : 0 < n := by
            by_contra hn0
            have hn_eq : n = 0 := Nat.eq_zero_of_not_pos hn0
            subst hn_eq
            have hdet1 : k.det = 1 := hk.2
            have hdet0 : k.det = k 0 0 := Matrix.det_fin_one k
            have hv0 : v (Fin.last 0) = k 0 0 := by
              simp [v, e]
            have hc0 : c = -1 := hcm1
            change v (Fin.last 0) = -1 at hc0
            linarith
          let uhat : Fin (n + 1) → ℝ := Pi.single 0 1
          have h0ne : (0 : Fin (n + 1)) ≠ Fin.last n := by
            intro h
            have := congrArg Fin.val h
            simp at this
            omega
          have hu_last' : uhat (Fin.last n) = 0 := Pi.single_eq_of_ne h0ne.symm _
          have hu_norm' : ∑ i : Fin (n + 1), uhat i ^ 2 = 1 := by
            rw [Finset.sum_eq_single (0 : Fin (n + 1))]
            · simp [uhat]
            · intro j _ hj; simp [uhat, hj]
            · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
          refine ⟨OMA.P_mo_122594.skewVec (Real.pi • uhat),
            OMA.P_mo_122594.skewVec_mem_hSet _, ?_⟩
          rw [OMA.P_mo_122594.exp_skewVec_mulVec uhat hu_last' hu_norm' Real.pi,
            Real.cos_pi, Real.sin_pi, zero_smul, add_zero]
          ext i
          by_cases hi : i = Fin.last n
          · subst hi; simp [c, hcm1]
          · have h0 := hu0 i
            simp [u, hi] at h0
            simp [hi, h0]
      · have hSpos : 0 < S := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hS0)
        have hS2 : S ^ 2 + c ^ 2 = 1 := by rw [hS_sq]; exact hsplit
        have hc_ge : -1 ≤ c := by nlinarith [sq_nonneg S]
        have hc_le : c ≤ 1 := by nlinarith [sq_nonneg S]
        let r : ℝ := Real.arccos c
        let uhat : Fin (n + 1) → ℝ := S⁻¹ • u
        have hu_last' : uhat (Fin.last n) = 0 := by simp [uhat, hu_last]
        have hu_norm' : ∑ i : Fin (n + 1), uhat i ^ 2 = 1 := by
          have h1 : ∀ i, uhat i ^ 2 = (S ^ 2)⁻¹ * u i ^ 2 := fun i => by
            dsimp [uhat]; ring
          simp_rw [h1, ← Finset.mul_sum, ← hS_sq]
          field_simp [hSpos.ne']
        refine ⟨OMA.P_mo_122594.skewVec (r • uhat),
          OMA.P_mo_122594.skewVec_mem_hSet _, ?_⟩
        rw [OMA.P_mo_122594.exp_skewVec_mulVec uhat hu_last' hu_norm' r,
          Real.cos_arccos hc_ge hc_le, Real.sin_arccos]
        have hsin : Real.sqrt (1 - c ^ 2) = S := by
          have h1c : 1 - c ^ 2 = S ^ 2 := by linarith
          rw [h1c, Real.sqrt_sq hSpos.le]
        rw [hsin, show S • uhat = u from smul_inv_smul₀ hSpos.ne' u]
        ext i
        by_cases hi : i = Fin.last n
        · subst hi; simp [c, hu_last]
        · simp [u, hi]
    obtain ⟨X, hX, hXv⟩ := hex_X
    let h := NormedSpace.exp X
    have hh_mem : h ∈ OMA.S_mo_122594.H n :=
      Submonoid.subset_closure ⟨X, hX, rfl⟩
    have hh_SO : h ∈ Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ :=
      OMA.P_mo_122594.exp_mem_SO_of_skew hX.1
    have hh_inv : h.transpose * h = 1 := Matrix.mem_unitaryGroup_iff'.mp hh_SO.1
    let m := h.transpose * k
    have hm_SO : m ∈ Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ := by
      have hhT_orth : h.transpose ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ := by
        rw [Matrix.mem_unitaryGroup_iff]
        change h.transpose * h.transpose.transpose = 1
        rw [Matrix.transpose_transpose]
        exact hh_inv
      have hm_orth : m ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ :=
        Submonoid.mul_mem _ hhT_orth hk.1
      have hh_det : h.det = 1 := by simpa using hh_SO.2
      have hk_det : k.det = 1 := by simpa using hk.2
      have hm_det : m.det = 1 := by
        dsimp [m]; rw [Matrix.det_mul, Matrix.det_transpose, hh_det, hk_det, one_mul]
      exact ⟨hm_orth, hm_det⟩
    have hm_fix : m.mulVec e = e := by
      dsimp [m]
      rw [← Matrix.mulVec_mulVec, show k.mulVec e = v from rfl, ← hXv,
        Matrix.mulVec_mulVec, hh_inv, Matrix.one_mulVec]
    refine ⟨h, hh_mem, m, ⟨hm_SO, hm_fix⟩, ?_⟩
    have hh_mul : h * h.transpose = 1 := Matrix.mem_unitaryGroup_iff.mp hh_SO.1
    dsimp [m]
    rw [← Matrix.mul_assoc, hh_mul, Matrix.one_mul]
  · rintro ⟨h, hh, m, hm, rfl⟩
    have hh_SO : h ∈ Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ := by
      refine Submonoid.closure_induction (motive := fun x _ =>
          x ∈ Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) ?_ (one_mem _) ?_ hh
      · rintro _ ⟨X, hX, rfl⟩
        exact OMA.P_mo_122594.exp_mem_SO_of_skew hX.1
      · intro x y _ _ hx hy
        exact mul_mem hx hy
    exact mul_mem hh_SO hm.1


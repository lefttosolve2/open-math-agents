import OMAStatements.S_mo_423253

namespace OMA.P_mo_423253

open OMA.S_mo_423253 Polynomial

/-! ### Section 1: Hermite polynomials and scaled Witten Laplacian eigenfunctions -/

private lemma hermitePoly_monic_and_deg :
    ∀ m : ℕ, (hermitePoly m).Monic ∧ (hermitePoly m).natDegree = m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 =>
      exact ⟨by simp [hermitePoly], by simp [hermitePoly]⟩
    | 1 =>
      exact ⟨by simp [hermitePoly], by simp [hermitePoly]⟩
    | k + 2 =>
      have ⟨hm1, hd1⟩ := ih (k + 1) (by omega)
      have ⟨hm0, hd0⟩ := ih k (by omega)
      have hX_monic : (X * hermitePoly (k + 1)).Monic := monic_X.mul hm1
      have hX_deg : (X * hermitePoly (k + 1)).natDegree = k + 2 := by
        rw [natDegree_mul X_ne_zero hm1.ne_zero, natDegree_X, hd1]
        omega
      have hC_deg : (C ((k + 1 : ℕ) : ℝ) * hermitePoly k).natDegree ≤ k := by
        calc (C ((k + 1 : ℕ) : ℝ) * hermitePoly k).natDegree
            ≤ (C ((k + 1 : ℕ) : ℝ)).natDegree + (hermitePoly k).natDegree := natDegree_mul_le
          _ = k := by rw [natDegree_C, zero_add, hd0]
      have hlt : (C ((k + 1 : ℕ) : ℝ) * hermitePoly k).natDegree <
          (X * hermitePoly (k + 1)).natDegree := by omega
      have hlt_deg : (C ((k + 1 : ℕ) : ℝ) * hermitePoly k).degree <
          (X * hermitePoly (k + 1)).degree :=
        degree_lt_degree hlt
      refine ⟨?_, ?_⟩
      · simpa [hermitePoly] using hX_monic.sub_of_left hlt_deg
      · simpa [hermitePoly, hX_deg] using natDegree_sub_eq_left_of_natDegree_lt hlt

private lemma deriv_hermitePoly :
    ∀ m : ℕ, derivative (hermitePoly (m + 1)) = C ((m + 1 : ℕ) : ℝ) * hermitePoly m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 =>
      simp [hermitePoly]
    | 1 =>
      have h2 : hermitePoly 2 = X * X - 1 := by simp [hermitePoly]
      have h1 : hermitePoly 1 = X := rfl
      rw [h2, h1, derivative_sub, derivative_mul, derivative_X, derivative_one]
      have hC2 : C ((1 + 1 : ℕ) : ℝ) = (2 : Polynomial ℝ) := by rw [show ((1 + 1 : ℕ) : ℝ) = 2 by norm_num, map_ofNat]
      rw [hC2]
      ring
    | k + 2 =>
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      have h3 : hermitePoly (k + 3) =
          X * hermitePoly (k + 2) - C ((k + 2 : ℕ) : ℝ) * hermitePoly (k + 1) := rfl
      have h2 : hermitePoly (k + 2) =
          X * hermitePoly (k + 1) - C ((k + 1 : ℕ) : ℝ) * hermitePoly k := rfl
      rw [h3, derivative_sub, derivative_mul, derivative_X, one_mul, h1,
          derivative_mul, derivative_C, zero_mul, zero_add, h0]
      have hcast : C ((k + 3 : ℕ) : ℝ) = 1 + C ((k + 2 : ℕ) : ℝ) := by
        rw [← map_one C, ← map_add]
        congr 1
        push_cast
        ring
      rw [hcast, h2]
      ring

private lemma witten1D_hermitePoly (m : ℕ) :
    wittenLaplacian1D 1 (hermitePoly m) = -C (m : ℝ) * hermitePoly m := by
  match m with
  | 0 =>
    simp [wittenLaplacian1D, hermitePoly]
  | 1 =>
    simp [wittenLaplacian1D, hermitePoly]
  | k + 2 =>
    unfold wittenLaplacian1D
    rw [deriv_hermitePoly (k + 1), derivative_mul, derivative_C, zero_mul, zero_add,
        deriv_hermitePoly k]
    simp only [hermitePoly, map_one, one_mul]
    ring

private lemma scaledHermitePoly_props (α : ℝ) (hα : 0 < α) (m : ℕ) :
    scaledHermitePoly α m ≠ 0 ∧
    (scaledHermitePoly α m).natDegree = m ∧
    wittenLaplacian1D α (scaledHermitePoly α m) =
      -C (α * (m : ℝ)) * scaledHermitePoly α m := by
  set a : ℝ := Real.sqrt α
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hα
  have ha_ne : a ≠ 0 := ha_pos.ne'
  have ha_sq : a * a = α := Real.mul_self_sqrt hα.le
  set q : Polynomial ℝ := C a * X
  have hq_deg : q.natDegree = 1 := by
    simp [q, ha_ne]
  have hq_lc : q.leadingCoeff = a := by
    simp [q, leadingCoeff_mul]
  have ⟨hm_monic, hm_deg⟩ := hermitePoly_monic_and_deg m
  have hdeg : (scaledHermitePoly α m).natDegree = m := by
    unfold scaledHermitePoly
    rw [natDegree_comp, hm_deg, hq_deg, mul_one]
  have hne : scaledHermitePoly α m ≠ 0 := by
    unfold scaledHermitePoly
    have hlc : ((hermitePoly m).comp q).leadingCoeff = a ^ m := by
      rw [leadingCoeff_comp (by omega : q.natDegree ≠ 0), hm_monic.leadingCoeff, one_mul,
          hq_lc, hm_deg]
    intro hzero
    rw [hzero, leadingCoeff_zero] at hlc
    exact pow_ne_zero m ha_ne hlc.symm
  have hdq : derivative q = C a := by
    simp [q]
  have hd1 : derivative (scaledHermitePoly α m) =
      C a * (derivative (hermitePoly m)).comp q := by
    unfold scaledHermitePoly
    rw [derivative_comp, hdq, mul_comm]
  have hd2 : derivative (derivative (scaledHermitePoly α m)) =
      C α * (derivative (derivative (hermitePoly m))).comp q := by
    rw [hd1, derivative_mul, derivative_C, zero_mul, zero_add, derivative_comp, hdq,
        ← mul_assoc, ← map_mul, ha_sq]
  have heig : wittenLaplacian1D α (scaledHermitePoly α m) =
      -C (α * (m : ℝ)) * scaledHermitePoly α m := by
    unfold wittenLaplacian1D
    rw [hd2, hd1]
    have h1 := congrArg (fun p : Polynomial ℝ => p.comp q) (witten1D_hermitePoly m)
    simp only [wittenLaplacian1D, map_one, one_mul, sub_comp, mul_comp, neg_comp, C_comp,
      X_comp] at h1
    have h1' : (derivative (derivative (hermitePoly m))).comp q -
        q * (derivative (hermitePoly m)).comp q =
        -C (m : ℝ) * (hermitePoly m).comp q := by
      simpa using h1
    have hmul : C α * ((derivative (derivative (hermitePoly m))).comp q -
        q * (derivative (hermitePoly m)).comp q) =
        C α * (-C (m : ℝ) * (hermitePoly m).comp q) :=
      congrArg (fun p => C α * p) h1'
    have hL : C α * (derivative (derivative (hermitePoly m))).comp q -
        C α * X * (C a * (derivative (hermitePoly m)).comp q) =
        C α * ((derivative (derivative (hermitePoly m))).comp q -
          q * (derivative (hermitePoly m)).comp q) := by
      simp only [q]
      ring
    rw [hL, hmul]
    unfold scaledHermitePoly
    rw [map_mul]
    ring
  exact ⟨hne, hdeg, heig⟩

private lemma tensor_hermite_eigen (α : ℝ) (hα : 0 < α) (n : ℕ)
    (m : Fin n → ℕ) (x : Fin n → ℝ) :
    ∑ i : Fin n,
      eval (x i) (wittenLaplacian1D α (scaledHermitePoly α (m i))) *
        ∏ j ∈ Finset.univ.erase i, eval (x j) (scaledHermitePoly α (m j)) =
      -(α * ∑ i : Fin n, (m i : ℝ)) *
        ∏ i : Fin n, eval (x i) (scaledHermitePoly α (m i)) := by
  have hterm : ∀ i : Fin n,
      eval (x i) (wittenLaplacian1D α (scaledHermitePoly α (m i))) *
        ∏ j ∈ Finset.univ.erase i, eval (x j) (scaledHermitePoly α (m j)) =
      -(α * (m i : ℝ)) * ∏ j : Fin n, eval (x j) (scaledHermitePoly α (m j)) := by
    intro i
    rw [(scaledHermitePoly_props α hα (m i)).2.2]
    simp only [eval_mul, eval_neg, eval_C]
    rw [mul_assoc, Finset.mul_prod_erase Finset.univ
      (fun j => eval (x j) (scaledHermitePoly α (m j))) (Finset.mem_univ i)]
  simp_rw [hterm, ← Finset.sum_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]

/-! ### Section 2: Multi-index counting and sharp two-sided Weyl bounds -/

private lemma hockey_stick (n : ℕ) :
    ∀ M : ℕ, ∑ r ∈ Finset.range (M + 1), Nat.choose (r + n) n = Nat.choose (M + n + 1) (n + 1) := by
  intro M
  induction M with
  | zero =>
    simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    have h := Nat.choose_succ_succ (M + n + 1) n
    have heq1 : M + 1 + n = M + n + 1 := by omega
    rw [heq1, Nat.add_comm ((M + n + 1).choose (n + 1)), ← h]

private lemma card_multiIndex_le :
    ∀ n M : ℕ,
      Fintype.card { m : Fin n → Fin (M + 1) // ∑ i : Fin n, (m i : ℕ) ≤ M } =
        Nat.choose (M + n) n := by
  intro n
  induction n with
  | zero =>
    intro M
    have huniq : Unique { m : Fin 0 → Fin (M + 1) // ∑ i : Fin 0, (m i : ℕ) ≤ M } :=
      { default := ⟨Fin.elim0, by simp⟩
        uniq := fun ⟨m, _⟩ => by
          ext i
          exact Fin.elim0 i }
    rw [Fintype.card_unique]
    simp
  | succ n ih =>
    intro M
    let e : { m : Fin (n + 1) → Fin (M + 1) // ∑ i : Fin (n + 1), (m i : ℕ) ≤ M } ≃
        Σ r : Fin (M + 1),
          { m' : Fin n → Fin (M - (r : ℕ) + 1) // ∑ i : Fin n, (m' i : ℕ) ≤ M - (r : ℕ) } :=
      { toFun := fun ⟨m, hm⟩ =>
          ⟨m 0, ⟨fun i => ⟨(m i.succ : ℕ), by
            have hsum : (m 0 : ℕ) + ∑ j : Fin n, (m j.succ : ℕ) ≤ M := by
              simpa [Fin.sum_univ_succ] using hm
            have hle : (m i.succ : ℕ) ≤ ∑ j : Fin n, (m j.succ : ℕ) :=
              Finset.single_le_sum (f := fun j : Fin n => (m j.succ : ℕ))
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            omega⟩, by
            have hsum : (m 0 : ℕ) + ∑ j : Fin n, (m j.succ : ℕ) ≤ M := by
              simpa [Fin.sum_univ_succ] using hm
            dsimp only
            omega⟩⟩
        invFun := fun ⟨r, ⟨m', hm'⟩⟩ =>
          ⟨Fin.cons r (fun i => ⟨(m' i : ℕ), by omega⟩), by
            rw [Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            omega⟩
        left_inv := fun ⟨m, hm⟩ => by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j; simp
        right_inv := fun ⟨r, ⟨m', hm'⟩⟩ => by
          refine Sigma.ext (by simp) (heq_of_eq ?_)
          ext i
          simp }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    simp_rw [ih]
    rw [Fin.sum_univ_eq_sum_range (fun r => Nat.choose (M - r + n) n)]
    have href := Finset.sum_range_reflect (fun r => Nat.choose (r + n) n) (M + 1)
    simp only [Nat.add_sub_cancel] at href
    rw [href, hockey_stick n M, Nat.add_assoc]

private lemma choose_add_strictMono {n : ℕ} (hn : 1 ≤ n) :
    StrictMono (fun m : ℕ => Nat.choose (m + n) n) := by
  refine strictMono_nat_of_lt_succ ?_
  intro m
  have h1 : Nat.choose (m + 1 + n) n = Nat.choose (m + n) (n - 1) + Nat.choose (m + n) n := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have h := Nat.choose_succ_succ (m + (1 + k)) k
    have heq1 : (m + (1 + k)).succ = m + 1 + (1 + k) := by omega
    have heq2 : k.succ = 1 + k := by omega
    have heq3 : 1 + k - 1 = k := by omega
    rw [heq1, heq2] at h
    rw [heq3]
    exact h
  have hpos : 0 < Nat.choose (m + n) (n - 1) := Nat.choose_pos (by omega)
  omega

private lemma lt_choose_add {n : ℕ} (hn : 1 ≤ n) (m : ℕ) : m < Nat.choose (m + n) n := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hlt : Nat.choose (m + n) n < Nat.choose (m + 1 + n) n :=
      choose_add_strictMono hn (Nat.lt_succ_self m)
    omega

private lemma gaussianEigenvalue_le_iff {n : ℕ} (hn : 1 ≤ n) (k M : ℕ) :
    gaussianEigenvalue n k ≤ M ↔ k < Nat.choose (M + n) n := by
  unfold gaussianEigenvalue
  have hne : ({ m : ℕ | k < Nat.choose (m + n) n }).Nonempty :=
    ⟨k, lt_choose_add hn k⟩
  constructor
  · intro hle
    have hmem : sInf { m : ℕ | k < Nat.choose (m + n) n } ∈
        { m : ℕ | k < Nat.choose (m + n) n } := Nat.sInf_mem hne
    exact lt_of_lt_of_le hmem ((choose_add_strictMono hn).monotone hle)
  · intro hlt
    exact Nat.sInf_le hlt

private lemma gaussianEigenvalue_zero {n : ℕ} (hn : 1 ≤ n) :
    gaussianEigenvalue n 0 = 0 := by
  have hle : gaussianEigenvalue n 0 ≤ 0 := by
    rw [gaussianEigenvalue_le_iff hn]
    simp
  omega

private lemma gaussianEigenvalue_one {n : ℕ} (hn : 1 ≤ n) :
    gaussianEigenvalue n 1 = 1 := by
  have hle : gaussianEigenvalue n 1 ≤ 1 := by
    rw [gaussianEigenvalue_le_iff hn]
    have h : Nat.choose (1 + n) n = n + 1 := by
      rw [Nat.add_comm, Nat.choose_succ_self_right]
    omega
  have hgt : ¬ (gaussianEigenvalue n 1 ≤ 0) := by
    rw [gaussianEigenvalue_le_iff hn]
    simp
  omega

private lemma pow_le_descFactorial_add (m n : ℕ) :
    m ^ n ≤ (m + n - 1).descFactorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases m with
    | zero => simp
    | succ m =>
      have h1 : m + 1 + (n + 1) - 1 = (m + n) + 1 := by omega
      have h2 : m + 1 + n - 1 = m + n := by omega
      rw [h1, Nat.succ_descFactorial_succ, pow_succ']
      rw [h2] at ih
      exact Nat.mul_le_mul (by omega) ih

private lemma gaussianEigenvalue_nat_bounds {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (gaussianEigenvalue n k) ^ n ≤ Nat.factorial n * k ∧
    Nat.factorial n * k < (gaussianEigenvalue n k + n) ^ n := by
  set m := gaussianEigenvalue n k
  constructor
  · cases hm : m with
    | zero =>
      rw [zero_pow (by omega : n ≠ 0)]
      exact Nat.zero_le _
    | succ r =>
      have hnot : ¬ (gaussianEigenvalue n k ≤ r) := by omega
      rw [gaussianEigenvalue_le_iff hn] at hnot
      have hle_k : Nat.choose (r + n) n ≤ k := by omega
      have hpow : (r + 1) ^ n ≤ (r + 1 + n - 1).descFactorial n :=
        pow_le_descFactorial_add (r + 1) n
      have heq : r + 1 + n - 1 = r + n := by omega
      rw [heq, Nat.descFactorial_eq_factorial_mul_choose] at hpow
      exact le_trans hpow (Nat.mul_le_mul_left _ hle_k)
  · have hlt_k : k < Nat.choose (m + n) n := (gaussianEigenvalue_le_iff hn k m).mp le_rfl
    have h1 : Nat.factorial n * k < Nat.factorial n * Nat.choose (m + n) n :=
      Nat.mul_lt_mul_of_pos_left hlt_k (Nat.factorial_pos n)
    rw [← Nat.descFactorial_eq_factorial_mul_choose] at h1
    exact lt_of_lt_of_le h1 (Nat.descFactorial_le_pow (m + n) n)

private lemma gaussianEigenvalue_real_bounds {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (gaussianEigenvalue n k : ℝ) ≤
      ((Nat.factorial n : ℝ) * (k : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) ∧
    ((Nat.factorial n : ℝ) * (k : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) <
      (gaussianEigenvalue n k : ℝ) + (n : ℝ) := by
  have ⟨hlo, hhi⟩ := gaussianEigenvalue_nat_bounds hn k
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hinv_pos : (0 : ℝ) < (1 : ℝ) / (n : ℝ) := by positivity
  have hloR : ((gaussianEigenvalue n k : ℝ)) ^ n ≤ (Nat.factorial n : ℝ) * (k : ℝ) := by
    exact_mod_cast hlo
  have hhiR : (Nat.factorial n : ℝ) * (k : ℝ) < ((gaussianEigenvalue n k : ℝ) + (n : ℝ)) ^ n := by
    exact_mod_cast hhi
  constructor
  · have h1 := Real.rpow_le_rpow (by positivity) hloR hinv_pos.le
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
    have hmul : (n : ℝ) * ((1 : ℝ) / (n : ℝ)) = 1 := by field_simp [hn_pos.ne']
    rw [hmul, Real.rpow_one] at h1
    exact h1
  · have h1 := Real.rpow_lt_rpow (by positivity) hhiR hinv_pos
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
    have hmul : (n : ℝ) * ((1 : ℝ) / (n : ℝ)) = 1 := by field_simp [hn_pos.ne']
    rw [hmul, Real.rpow_one] at h1
    exact h1

/-! ### Section 3: Curvature-only impossibility and `λ_1`-normalized bound -/

private lemma curvature_only_unbounded {n : ℕ} (hn : 1 ≤ n) (c : ℝ) (k : ℕ) (B : ℝ)
    (_hc : 0 < c) (hk : 1 ≤ k) :
    ∃ α : ℝ, c ≤ α ∧ B < α * (gaussianEigenvalue n k : ℝ) := by
  have hge1 : 1 ≤ gaussianEigenvalue n k := by
    by_contra hlt
    have hle0 : gaussianEigenvalue n k ≤ 0 := by omega
    rw [gaussianEigenvalue_le_iff hn] at hle0
    simp at hle0
    omega
  have hge1R : (1 : ℝ) ≤ (gaussianEigenvalue n k : ℝ) := by exact_mod_cast hge1
  refine ⟨max c (max B 0 + 1), le_max_left _ _, ?_⟩
  have hα_gt : B < max c (max B 0 + 1) :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_left B 0) (lt_add_one _)) (le_max_right _ _)
  have hα_pos : 0 < max c (max B 0 + 1) :=
    lt_of_lt_of_le (by positivity) (le_max_right _ _)
  calc B < max c (max B 0 + 1) := hα_gt
    _ = max c (max B 0 + 1) * 1 := (mul_one _).symm
    _ ≤ max c (max B 0 + 1) * (gaussianEigenvalue n k : ℝ) :=
        mul_le_mul_of_nonneg_left hge1R hα_pos.le

private lemma normalized_gaussian_upper_bound {n : ℕ} (hn : 1 ≤ n) (α : ℝ) (k : ℕ) (hα : 0 < α) :
    α * (gaussianEigenvalue n k : ℝ) ≤
      (α * (gaussianEigenvalue n 1 : ℝ)) *
        ((Nat.factorial n : ℝ) * (k : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) := by
  rw [gaussianEigenvalue_one hn, Nat.cast_one, mul_one]
  exact mul_le_mul_of_nonneg_left (gaussianEigenvalue_real_bounds hn k).1 hα.le

/-! ### Section 4: Bakry–Émery commutator and sharp spectral gap -/

private lemma bakry_emery_commutator (α : ℝ) (p : Polynomial ℝ) :
    wittenLaplacian1D α (derivative p) - derivative (wittenLaplacian1D α p) =
      C α * derivative p := by
  unfold wittenLaplacian1D
  rw [derivative_sub, derivative_mul, derivative_mul, derivative_C, derivative_X]
  ring

private lemma spectral_gap_eigenpoly (α lam : ℝ) (p : Polynomial ℝ)
    (hα : 0 < α) (hdeg : 1 ≤ p.natDegree)
    (heig : wittenLaplacian1D α p = -C lam * p) :
    lam = α * (p.natDegree : ℝ) ∧ α ≤ lam := by
  set d := p.natDegree with hd_def
  have hcoeff := congrArg (fun q : Polynomial ℝ => q.coeff d) heig
  unfold wittenLaplacian1D at hcoeff
  have hdd_zero : (derivative (derivative p)).coeff d = 0 := by
    rw [coeff_derivative, coeff_derivative]
    have h0 : p.coeff (d + 1 + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h0]
    ring
  have hXd : (C α * X * derivative p).coeff d = α * ((d : ℝ) * p.coeff d) := by
    rw [mul_assoc, coeff_C_mul]
    cases hd : d with
    | zero => omega
    | succ k =>
      rw [coeff_X_mul, coeff_derivative]
      have hcast : ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [mul_comm (p.coeff (k + 1)), hcast]
  have hRHS : (-C lam * p).coeff d = -lam * p.coeff d := by
    rw [neg_mul, coeff_neg, coeff_C_mul, neg_mul]
  rw [coeff_sub, hdd_zero, zero_sub, hXd, hRHS] at hcoeff
  have hlc_ne : p.coeff d ≠ 0 := by
    have hp_ne : p ≠ 0 := by
      intro h0
      rw [hd_def, h0, natDegree_zero] at hdeg
      omega
    exact leadingCoeff_ne_zero.mpr hp_ne
  have hlam : lam = α * (d : ℝ) := by
    have hmul : (lam - α * (d : ℝ)) * p.coeff d = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h1 | h2
    · linarith
    · exact absurd h2 hlc_ne
  refine ⟨hlam, ?_⟩
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdeg
  nlinarith

end OMA.P_mo_423253

theorem OMA.solution : type_of% @OMA.S_mo_423253.main :=
  ⟨fun α hα =>
     ⟨fun m => OMA.P_mo_423253.scaledHermitePoly_props α hα m,
      fun n m x => OMA.P_mo_423253.tensor_hermite_eigen α hα n m x⟩,
   fun n hn =>
     ⟨fun M => OMA.P_mo_423253.card_multiIndex_le n M,
      OMA.P_mo_423253.gaussianEigenvalue_zero hn,
      OMA.P_mo_423253.gaussianEigenvalue_one hn,
      fun k M => OMA.P_mo_423253.gaussianEigenvalue_le_iff hn k M,
      fun k =>
        ⟨(OMA.P_mo_423253.gaussianEigenvalue_nat_bounds hn k).1,
         (OMA.P_mo_423253.gaussianEigenvalue_nat_bounds hn k).2,
         (OMA.P_mo_423253.gaussianEigenvalue_real_bounds hn k).1,
         (OMA.P_mo_423253.gaussianEigenvalue_real_bounds hn k).2⟩⟩,
   fun _ hn =>
     ⟨fun c k B hc hk => OMA.P_mo_423253.curvature_only_unbounded hn c k B hc hk,
      fun α k hα => OMA.P_mo_423253.normalized_gaussian_upper_bound hn α k hα⟩,
   fun α p => OMA.P_mo_423253.bakry_emery_commutator α p,
   fun α lam p hα hdeg heig => OMA.P_mo_423253.spectral_gap_eigenpoly α lam p hα hdeg heig⟩

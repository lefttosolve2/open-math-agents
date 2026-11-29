import OMAStatements.S_mo_70354

open Filter MvPolynomial
open scoped Topology BigOperators

namespace OMA.P_mo_70354

private abbrev P := MvPolynomial (Fin 2) ℝ

private noncomputable def cS : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | n + 1 =>
    let s := (cS n).2
    let cn := ((n + 1 : ℕ) : ℝ) * (1 + s) ^ (n + 1)
    (cn, s + cn)

private noncomputable def c (n : ℕ) : ℝ := (cS n).1
private noncomputable def S (n : ℕ) : ℝ := (cS n).2

private lemma c_zero : c 0 = 0 := rfl
private lemma S_zero : S 0 = 0 := rfl

private lemma c_succ (n : ℕ) : c (n + 1) = ((n + 1 : ℕ) : ℝ) * (1 + S n) ^ (n + 1) := rfl
private lemma S_succ (n : ℕ) : S (n + 1) = S n + c (n + 1) := rfl

private lemma cS_nonneg (n : ℕ) : 0 ≤ c n ∧ 0 ≤ S n := by
  induction n with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ n ih =>
    have hc : 0 ≤ c (n + 1) := by
      rw [c_succ]
      have hs : 0 ≤ S n := ih.2
      positivity
    refine ⟨hc, ?_⟩
    rw [S_succ]
    linarith [ih.2]

private lemma c_nonneg (n : ℕ) : 0 ≤ c n := (cS_nonneg n).1
private lemma S_nonneg (n : ℕ) : 0 ≤ S n := (cS_nonneg n).2

private lemma c_pos {n : ℕ} (hn : 1 ≤ n) : 0 < c n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [c_succ]
  have hs : 0 ≤ S m := S_nonneg m
  positivity

private lemma S_eq_sum (n : ℕ) : S n = ∑ k ∈ Finset.range (n + 1), c k := by
  induction n with
  | zero => simp [S_zero, c_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, S_succ]

private lemma S_eq_sum_Icc (n : ℕ) : S n = ∑ k ∈ Finset.Icc 1 n, c k := by
  rw [S_eq_sum]
  cases n with
  | zero => simp [c_zero]
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [c_zero, add_zero]
    have hbij : Finset.Icc 1 (m + 1) = (Finset.range (m + 1)).image (· + 1) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨k - 1, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩
        omega
    rw [hbij, Finset.sum_image]
    intro a _ b _ h
    dsimp only at h
    omega

private lemma sum_Icc_c_le_S {k m : ℕ} (hkm : k ≤ m) :
    ∑ j ∈ Finset.Icc 1 k, c j ≤ S m := by
  rw [S_eq_sum_Icc]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => c_nonneg j)
  intro j hj
  simp only [Finset.mem_Icc] at hj ⊢
  omega

private noncomputable def dx : P →ₗ[ℝ] P := (MvPolynomial.pderiv (0 : Fin 2)).toLinearMap
private noncomputable def dy : P →ₗ[ℝ] P := (MvPolynomial.pderiv (1 : Fin 2)).toLinearMap

private lemma dx_X1_pow_mul (m : ℕ) (p : P) : dx (X 1 ^ m * p) = X 1 ^ m * dx p := by
  change pderiv 0 (X 1 ^ m * p) = X 1 ^ m * pderiv 0 p
  rw [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X]
  simp

private lemma dx_iter_X1_pow_mul (k m : ℕ) (p : P) :
    dx^[k] (X 1 ^ m * p) = X 1 ^ m * dx^[k] p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih, dx_X1_pow_mul]

private lemma dx_iter_C_mul (k : ℕ) (r : ℝ) (p : P) :
    dx^[k] (C r * p) = C r * dx^[k] p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih]
    change pderiv 0 (C r * dx^[k] p) = C r * pderiv 0 (dx^[k] p)
    rw [Derivation.leibniz, pderiv_C]
    simp

private lemma dx_iter_add (k : ℕ) (p q : P) : dx^[k] (p + q) = dx^[k] p + dx^[k] q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih, map_add]

private lemma dx_iter_smul (k : ℕ) (r : ℝ) (p : P) : dx^[k] (r • p) = r • dx^[k] p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih, map_smul]

private lemma dx_iter_zero (k : ℕ) : dx^[k] (0 : P) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih, map_zero]

private lemma dx_X0_pow (a : ℕ) :
    dx (X 0 ^ a) = if a = 0 then 0 else C (a : ℝ) * X 0 ^ (a - 1) := by
  cases a with
  | zero =>
    change pderiv 0 (1 : P) = 0
    simp
  | succ a =>
    change pderiv 0 (X 0 ^ (a + 1)) = C ((a + 1 : ℕ) : ℝ) * X 0 ^ a
    rw [Derivation.leibniz_pow, pderiv_X_self]
    simp [Algebra.smul_def, mul_comm]

private lemma dx_iter_X0_pow_eq_zero {a k : ℕ} (h : a < k) : dx^[k] (X 0 ^ a) = 0 := by
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    rw [dx_X0_pow]
    split_ifs with ha
    · exact dx_iter_zero k
    · rw [dx_iter_C_mul, ih (by omega), mul_zero]

private lemma dx_iter_eq_zero_of_totalDegree_lt {p : P} {k : ℕ} (hk : p.totalDegree < k) :
    dx^[k] p = 0 := by
  have hmem : ∀ s ∈ p.support, dx^[k] (monomial s (p.coeff s)) = 0 := by
    intro s hs
    have hdeg : s 0 < k := by
      have h1 : s.sum (fun _ e => e) ≤ p.totalDegree := Finset.le_sup (f := fun s => s.sum fun _ e => e) hs
      have h2 : s 0 ≤ s.sum (fun _ e => e) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        simp [Fin.sum_univ_two]
      omega
    have hmon : monomial s (p.coeff s) = C (p.coeff s) * (X 1 ^ (s 1) * X 0 ^ (s 0)) := by
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
      ring
    rw [hmon, dx_iter_C_mul, dx_iter_X1_pow_mul, dx_iter_X0_pow_eq_zero hdeg]
    simp
  conv_lhs => rw [p.as_sum]
  have hsum : ∀ (S0 : Finset (Fin 2 →₀ ℕ)),
      (∀ s ∈ S0, dx^[k] (monomial s (p.coeff s)) = 0) →
      dx^[k] (∑ s ∈ S0, monomial s (p.coeff s)) = 0 := by
    intro S0 hS0
    induction S0 using Finset.induction_on with
    | empty => simp [dx_iter_zero]
    | insert s t hst ih =>
      rw [Finset.sum_insert hst, dx_iter_add, hS0 s (Finset.mem_insert_self s t), zero_add]
      exact ih fun s' hs' => hS0 s' (Finset.mem_insert_of_mem hs')
  exact hsum p.support hmem

private noncomputable def Tfun (p : P) : P :=
  ∑ k ∈ Finset.Icc 1 p.totalDegree, c k • dx^[k] p

private lemma Tfun_eq_sum_of_le (p : P) {N : ℕ} (hN : p.totalDegree ≤ N) :
    Tfun p = ∑ k ∈ Finset.Icc 1 N, c k • dx^[k] p := by
  unfold Tfun
  refine Finset.sum_subset ?_ ?_
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  · intro k hk hnk
    simp only [Finset.mem_Icc] at hk hnk
    have hlt : p.totalDegree < k := by omega
    rw [dx_iter_eq_zero_of_totalDegree_lt hlt, smul_zero]

private noncomputable def T : P →ₗ[ℝ] P where
  toFun := Tfun
  map_add' p q := by
    let N := max p.totalDegree (max q.totalDegree (p + q).totalDegree)
    rw [Tfun_eq_sum_of_le (p + q) (le_trans (le_max_right _ _) (le_max_right _ _)),
      Tfun_eq_sum_of_le p (le_max_left _ _),
      Tfun_eq_sum_of_le q (le_trans (le_max_left _ _) (le_max_right _ _))]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dx_iter_add, smul_add]
  map_smul' r p := by
    let N := max p.totalDegree (r • p).totalDegree
    rw [Tfun_eq_sum_of_le (r • p) (le_max_right _ _),
      Tfun_eq_sum_of_le p (le_max_left _ _)]
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dx_iter_smul, smul_comm]

private lemma T_iter_add (m : ℕ) (p q : P) : T^[m] (p + q) = T^[m] p + T^[m] q := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih, map_add]

private lemma T_iter_smul (m : ℕ) (r : ℝ) (p : P) : T^[m] (r • p) = r • T^[m] p := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih, map_smul]

private lemma T_iter_sum (m : ℕ) (s : Finset ℕ) (f : ℕ → P) :
    T^[m] (∑ j ∈ s, f j) = ∑ j ∈ s, T^[m] (f j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih, map_sum]

private lemma T_X1_pow_mul (m : ℕ) (p : P) : T (X 1 ^ m * p) = X 1 ^ m * T p := by
  let N := max p.totalDegree (X 1 ^ m * p).totalDegree
  change Tfun (X 1 ^ m * p) = X 1 ^ m * Tfun p
  rw [Tfun_eq_sum_of_le (X 1 ^ m * p) (le_max_right _ _),
    Tfun_eq_sum_of_le p (le_max_left _ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dx_iter_X1_pow_mul, mul_smul_comm]

private lemma T_C_mul (r : ℝ) (p : P) : T (C r * p) = C r * T p := by
  have h1 : C r * p = r • p := by rw [Algebra.smul_def]; rfl
  have h2 : C r * T p = r • T p := by rw [Algebra.smul_def]; rfl
  rw [h1, h2, map_smul]

private lemma dy_comm_dx (p : P) : dy (dx p) = dx (dy p) := by
  change pderiv 1 (pderiv 0 p) = pderiv 0 (pderiv 1 p)
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p j ih =>
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul]
    fin_cases j <;> simp [map_add, Derivation.leibniz, pderiv_X, smul_eq_mul, ih] <;> ring

private lemma dy_comm_dx_iter (k : ℕ) (p : P) : dy (dx^[k] p) = dx^[k] (dy p) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    rw [dy_comm_dx, ih]

private lemma dy_comm_T (p : P) : dy (T p) = T (dy p) := by
  let N := max p.totalDegree (dy p).totalDegree
  change dy (Tfun p) = Tfun (dy p)
  rw [Tfun_eq_sum_of_le p (le_max_left _ _),
    Tfun_eq_sum_of_le (dy p) (le_max_right _ _), map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, dy_comm_dx_iter]

private noncomputable def D : P →ₗ[ℝ] P := dy - T

private noncomputable def trans (a : Fin 2 → ℝ) : P →ₐ[ℝ] P :=
  MvPolynomial.aeval (fun i : Fin 2 => MvPolynomial.X i + MvPolynomial.C (a i))

private lemma pderiv_trans (i : Fin 2) (a : Fin 2 → ℝ) (p : P) :
    pderiv i (trans a p) = trans a (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [trans]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p j ih =>
    simp only [map_mul, Derivation.leibniz, ih, pderiv_X, smul_eq_mul]
    have hj : trans a (X j) = X j + C (a j) := by simp [trans]
    rw [hj, map_add, pderiv_X, pderiv_C, add_zero]
    fin_cases i <;> fin_cases j <;> simp [trans, map_add, map_mul]

private lemma dx_iter_trans (k : ℕ) (a : Fin 2 → ℝ) (p : P) :
    dx^[k] (trans a p) = trans a (dx^[k] p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih]
    exact pderiv_trans 0 a (dx^[k] p)

private lemma T_trans (a : Fin 2 → ℝ) (p : P) : T (trans a p) = trans a (T p) := by
  let N := max p.totalDegree (trans a p).totalDegree
  change Tfun (trans a p) = trans a (Tfun p)
  rw [Tfun_eq_sum_of_le (trans a p) (le_max_right _ _),
    Tfun_eq_sum_of_le p (le_max_left _ _), map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, dx_iter_trans]

private lemma D_trans (a : Fin 2 → ℝ) (p : P) : D (trans a p) = trans a (D p) := by
  change dy (trans a p) - T (trans a p) = trans a (dy p - T p)
  rw [map_sub, T_trans]
  congr 1
  exact pderiv_trans 1 a p

private noncomputable def g (k : ℕ) : P :=
  C ((k.factorial : ℝ)⁻¹) * X 0 ^ k

private lemma dx_g_zero : dx (g 0) = 0 := by
  unfold g
  change pderiv 0 (C ((0 : ℕ).factorial : ℝ)⁻¹ * X 0 ^ 0) = 0
  simp

private lemma dx_g_succ (k : ℕ) : dx (g (k + 1)) = g k := by
  unfold g
  have h1 : dx (C (((k + 1).factorial : ℝ)⁻¹) * X 0 ^ (k + 1)) =
      C (((k + 1).factorial : ℝ)⁻¹) * dx (X 0 ^ (k + 1)) := dx_iter_C_mul 1 _ _
  rw [h1, dx_X0_pow]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  rw [← mul_assoc, ← map_mul]
  congr 2
  rw [Nat.factorial_succ]
  push_cast
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hk1, hkf]

private lemma dx_iter_g (j k : ℕ) :
    dx^[j] (g k) = if j ≤ k then g (k - j) else 0 := by
  induction j generalizing k with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    cases k with
    | zero =>
      rw [dx_g_zero, dx_iter_zero]
      simp
    | succ k =>
      rw [dx_g_succ, ih]
      simp only [Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]

private lemma dy_g (k : ℕ) : dy (g k) = 0 := by
  unfold g
  change pderiv 1 (C ((k.factorial : ℝ)⁻¹) * X 0 ^ k) = 0
  rw [Derivation.leibniz, pderiv_C, Derivation.leibniz_pow, pderiv_X]
  simp

private lemma dy_T_iter_g (m k : ℕ) : dy (T^[m] (g k)) = 0 := by
  induction m with
  | zero => exact dy_g k
  | succ m ih =>
    rw [Function.iterate_succ_apply', dy_comm_T, ih, map_zero]

private lemma T_g (k : ℕ) : T (g k) = ∑ j ∈ Finset.Icc 1 k, c j • g (k - j) := by
  have hdeg : (g k).totalDegree ≤ k := by
    unfold g
    calc ((C ((k.factorial : ℝ)⁻¹) : P) * (X (0 : Fin 2) : P) ^ k).totalDegree
        ≤ (C ((k.factorial : ℝ)⁻¹) : P).totalDegree + ((X (0 : Fin 2) : P) ^ k).totalDegree :=
          totalDegree_mul _ _
      _ ≤ 0 + k * (X (0 : Fin 2) : P).totalDegree := by
          rw [totalDegree_C]
          gcongr
          exact totalDegree_pow _ _
      _ = k := by simp [totalDegree_X]
  change Tfun (g k) = _
  rw [Tfun_eq_sum_of_le (g k) hdeg]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_Icc] at hj
  rw [dx_iter_g, if_pos hj.2]

private lemma T_iter_g_eq_zero {m k : ℕ} (h : k < m) : T^[m] (g k) = 0 := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    rw [Function.iterate_succ_apply, T_g, T_iter_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    simp only [Finset.mem_Icc] at hj
    rw [T_iter_smul, ih (by omega), smul_zero]

private noncomputable def Q (n : ℕ) : P :=
  ∑ m ∈ Finset.range (n + 1), C ((m.factorial : ℝ)⁻¹) * X 1 ^ m * T^[m] (g n)

private lemma dy_C_mul_X1_pow_mul (m : ℕ) (u : P) (hu : dy u = 0) :
    dy (C ((m.factorial : ℝ)⁻¹) * X 1 ^ m * u) =
      if m = 0 then 0 else C (((m - 1).factorial : ℝ)⁻¹) * X 1 ^ (m - 1) * u := by
  change pderiv 1 (C ((m.factorial : ℝ)⁻¹) * X 1 ^ m * u) = _
  rw [Derivation.leibniz, show pderiv 1 u = 0 from hu, smul_zero, zero_add]
  rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero]
  cases m with
  | zero => simp
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [Derivation.leibniz_pow, pderiv_X_self]
    have hfac : ((m + 1).factorial : ℝ)⁻¹ * ((m + 1 : ℕ) : ℝ) = (m.factorial : ℝ)⁻¹ := by
      rw [Nat.factorial_succ]
      push_cast
      have h1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2 : (m.factorial : ℝ) ≠ 0 := by positivity
      field_simp [h1, h2]
    simp only [smul_eq_mul, nsmul_eq_mul, mul_one]
    rw [← map_natCast (C : ℝ →+* P)]
    have hmul : (C (((m + 1).factorial : ℝ)⁻¹) : P) * (C ((m + 1 : ℕ) : ℝ) : P) =
        C ((m.factorial : ℝ)⁻¹) := by
      rw [← map_mul, hfac]
    calc u * (C (((m + 1).factorial : ℝ)⁻¹) * (C ((m + 1 : ℕ) : ℝ) * X 1 ^ m))
        = (C (((m + 1).factorial : ℝ)⁻¹) * C ((m + 1 : ℕ) : ℝ)) * X 1 ^ m * u := by ring
      _ = C ((m.factorial : ℝ)⁻¹) * X 1 ^ m * u := by rw [hmul]

private lemma D_Q (n : ℕ) : D (Q n) = 0 := by
  change dy (Q n) - T (Q n) = 0
  rw [sub_eq_zero]
  unfold Q
  rw [map_sum, map_sum]
  have h1 : ∑ m ∈ Finset.range (n + 1), dy (C ((m.factorial : ℝ)⁻¹) * X 1 ^ m * T^[m] (g n)) =
      ∑ m ∈ Finset.range (n + 1),
        (if m = 0 then 0 else C (((m - 1).factorial : ℝ)⁻¹) * X 1 ^ (m - 1) * T^[m] (g n)) :=
    Finset.sum_congr rfl fun m _ => dy_C_mul_X1_pow_mul m (T^[m] (g n)) (dy_T_iter_g m n)
  have h2 : ∑ m ∈ Finset.range (n + 1), T (C ((m.factorial : ℝ)⁻¹) * X 1 ^ m * T^[m] (g n)) =
      ∑ m ∈ Finset.range (n + 1), C ((m.factorial : ℝ)⁻¹) * X 1 ^ m * T^[m + 1] (g n) :=
    Finset.sum_congr rfl fun m _ => by
      rw [mul_assoc, T_C_mul, T_X1_pow_mul, ← mul_assoc, Function.iterate_succ_apply']
  rw [h1, h2]
  rw [Finset.sum_range_succ', if_pos rfl, add_zero]
  rw [Finset.sum_range_succ]
  have hlast : T^[n + 1] (g n) = 0 := T_iter_g_eq_zero (Nat.lt_succ_self n)
  rw [hlast, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [if_neg (Nat.succ_ne_zero m), Nat.add_sub_cancel]

private noncomputable def pSeq (n : ℕ) : P :=
  if n = 0 then 0 else (c n)⁻¹ • Q n

private lemma D_pSeq (n : ℕ) : D (pSeq n) = 0 := by
  unfold pSeq
  split_ifs
  · exact map_zero D
  · rw [map_smul, D_Q, smul_zero]

private lemma D_X1_ne_zero : D (X 1) ≠ 0 := by
  intro h
  have hdy : dy (X 1) = 1 := by
    change pderiv 1 (X 1) = 1
    exact pderiv_X_self 1
  have hT : T (X 1) = 0 := by
    change Tfun (X 1) = 0
    have hdeg : (X (1 : Fin 2) : P).totalDegree ≤ 1 := by simp [totalDegree_X]
    rw [Tfun_eq_sum_of_le (X (1 : Fin 2) : P) hdeg]
    simp only [Finset.Icc_self, Finset.sum_singleton, Function.iterate_one]
    change c 1 • pderiv 0 (X 1) = 0
    rw [pderiv_X]
    simp
  have hD : D (X 1) = 1 := by
    change dy (X 1) - T (X 1) = 1
    rw [hdy, hT, sub_zero]
  rw [hD] at h
  exact one_ne_zero h

private lemma eval_smul_real (x : Fin 2 → ℝ) (r : ℝ) (p : P) :
    eval x (r • p) = r * eval x p := by
  have h : r • p = C r * p := by rw [Algebra.smul_def]; rfl
  rw [h, map_mul, eval_C]

private lemma eval_g (k : ℕ) (x : Fin 2 → ℝ) :
    eval x (g k) = (x 0) ^ k / (k.factorial : ℝ) := by
  unfold g
  simp [div_eq_inv_mul]

private lemma abs_pow_div_factorial_le_exp (r : ℝ) (k : ℕ) :
    |r| ^ k / (k.factorial : ℝ) ≤ Real.exp |r| := by
  have h := Real.sum_le_exp_of_nonneg (abs_nonneg r) (k + 1)
  have hle : |r| ^ k / (k.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (k + 1), |r| ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i : ℕ => |r| ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_self k))
  linarith

private lemma abs_eval_g_le (k : ℕ) (x : Fin 2 → ℝ) :
    |eval x (g k)| ≤ Real.exp |x 0| := by
  rw [eval_g, abs_div, abs_pow, Nat.abs_cast]
  exact abs_pow_div_factorial_le_exp (x 0) k

private lemma eval_T_iter_g_bound_lt (n m : ℕ) :
    ∀ k < n, ∀ x : Fin 2 → ℝ,
      |eval x (T^[m] (g k))| ≤ (S (n - 1)) ^ m * Real.exp |x 0| := by
  induction m with
  | zero =>
    intro k _ x
    simp [abs_eval_g_le]
  | succ m ih =>
    intro k hk x
    rw [Function.iterate_succ_apply, T_g, T_iter_sum, map_sum]
    calc |∑ j ∈ Finset.Icc 1 k, eval x (T^[m] (c j • g (k - j)))|
        ≤ ∑ j ∈ Finset.Icc 1 k, |eval x (T^[m] (c j • g (k - j)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Icc 1 k, c j * ((S (n - 1)) ^ m * Real.exp |x 0|) := by
          refine Finset.sum_le_sum fun j hj => ?_
          simp only [Finset.mem_Icc] at hj
          rw [T_iter_smul, eval_smul_real, abs_mul, abs_of_nonneg (c_nonneg j)]
          exact mul_le_mul_of_nonneg_left (ih (k - j) (by omega) x) (c_nonneg j)
      _ = (∑ j ∈ Finset.Icc 1 k, c j) * ((S (n - 1)) ^ m * Real.exp |x 0|) := by
          rw [Finset.sum_mul]
      _ ≤ S (n - 1) * ((S (n - 1)) ^ m * Real.exp |x 0|) := by
          refine mul_le_mul_of_nonneg_right (sum_Icc_c_le_S (by omega)) ?_
          have := S_nonneg (n - 1)
          positivity
      _ = (S (n - 1)) ^ (m + 1) * Real.exp |x 0| := by ring

private lemma eval_T_iter_g_bound_ge_two {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) (x : Fin 2 → ℝ) :
    |eval x (T^[m] (g n))| ≤ (S (n - 1)) ^ m * Real.exp |x 0| := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
  rw [Function.iterate_succ_apply, T_g]
  have hsplit : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotin : n ∉ Finset.Icc 1 (n - 1) := by simp; omega
  rw [hsplit, Finset.sum_insert hnotin, Nat.sub_self]
  rw [T_iter_add, T_iter_smul, T_iter_g_eq_zero (by omega), smul_zero, zero_add,
    T_iter_sum, map_sum]
  calc |∑ j ∈ Finset.Icc 1 (n - 1), eval x (T^[r + 1] (c j • g (n - j)))|
      ≤ ∑ j ∈ Finset.Icc 1 (n - 1), |eval x (T^[r + 1] (c j • g (n - j)))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.Icc 1 (n - 1), c j * ((S (n - 1)) ^ (r + 1) * Real.exp |x 0|) := by
        refine Finset.sum_le_sum fun j hj => ?_
        simp only [Finset.mem_Icc] at hj
        rw [T_iter_smul, eval_smul_real, abs_mul, abs_of_nonneg (c_nonneg j)]
        exact mul_le_mul_of_nonneg_left (eval_T_iter_g_bound_lt n (r + 1) (n - j) (by omega) x) (c_nonneg j)
    _ = (∑ j ∈ Finset.Icc 1 (n - 1), c j) * ((S (n - 1)) ^ (r + 1) * Real.exp |x 0|) := by
        rw [Finset.sum_mul]
    _ = S (n - 1) * ((S (n - 1)) ^ (r + 1) * Real.exp |x 0|) := by
        rw [← S_eq_sum_Icc]
    _ = (S (n - 1)) ^ (r + 2) * Real.exp |x 0| := by ring

private lemma eval_T_g_sub_c_bound {n : ℕ} (hn : 1 ≤ n) (x : Fin 2 → ℝ) :
    |eval x (T (g n)) - c n| ≤ S (n - 1) * Real.exp |x 0| := by
  rw [T_g]
  have hsplit : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotin : n ∉ Finset.Icc 1 (n - 1) := by simp; omega
  rw [hsplit, Finset.sum_insert hnotin, Nat.sub_self, map_add, eval_smul_real]
  have hg0 : eval x (g 0) = 1 := by simp [eval_g]
  rw [hg0, mul_one, add_sub_cancel_left, map_sum]
  calc |∑ j ∈ Finset.Icc 1 (n - 1), eval x (c j • g (n - j))|
      ≤ ∑ j ∈ Finset.Icc 1 (n - 1), |eval x (c j • g (n - j))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.Icc 1 (n - 1), c j * Real.exp |x 0| := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [eval_smul_real, abs_mul, abs_of_nonneg (c_nonneg j)]
        exact mul_le_mul_of_nonneg_left (abs_eval_g_le _ x) (c_nonneg j)
    _ = (∑ j ∈ Finset.Icc 1 (n - 1), c j) * Real.exp |x 0| := by rw [Finset.sum_mul]
    _ = S (n - 1) * Real.exp |x 0| := by rw [← S_eq_sum_Icc]

private lemma abs_eval_pSeq_sub_X1 {n : ℕ} (hn : 2 ≤ n) (x : Fin 2 → ℝ) :
    |eval x (pSeq n) - eval x (X 1)| ≤
      (1 + |x 1| + Real.exp |x 1|) * Real.exp |x 0| / (n : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hcn_pos : 0 < c n := c_pos hn1
  have hcn_eq : c n = (n : ℝ) * (1 + S (n - 1)) ^ n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simpa using c_succ m
  have hS_nn : 0 ≤ S (n - 1) := S_nonneg (n - 1)
  have h1S_ge1 : 1 ≤ 1 + S (n - 1) := by linarith
  have h1S_pow_ge1 : 1 ≤ (1 + S (n - 1)) ^ n := one_le_pow₀ h1S_ge1
  have hS_le_pow : S (n - 1) ≤ (1 + S (n - 1)) ^ n := by
    calc S (n - 1) ≤ (1 + S (n - 1)) ^ 1 := by linarith
      _ ≤ (1 + S (n - 1)) ^ n := pow_le_pow_right₀ h1S_ge1 hn1
  have hp : pSeq n = (c n)⁻¹ • Q n := if_neg (by omega)
  rw [hp, eval_smul_real, eval_X]
  unfold Q
  rw [map_sum]
  have hrange : n + 1 = (n - 1) + 2 := by omega
  rw [hrange, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Nat.zero_add, Nat.add_assoc, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
    inv_one, map_one, pow_zero, pow_one, one_mul, Function.iterate_zero_apply,
    Function.iterate_one, eval_mul, eval_C, map_pow, eval_X]
  have hmul : (c n)⁻¹ * ((∑ k ∈ Finset.range (n - 1),
      ((k + 2).factorial : ℝ)⁻¹ * (x 1) ^ (k + 2) * eval x (T^[k + 2] (g n))) +
      x 1 * eval x (T (g n)) + eval x (g n)) - x 1 =
      (c n)⁻¹ * eval x (g n) +
      (c n)⁻¹ * (x 1 * (eval x (T (g n)) - c n)) +
      (c n)⁻¹ * (∑ k ∈ Finset.range (n - 1),
        ((k + 2).factorial : ℝ)⁻¹ * (x 1) ^ (k + 2) * eval x (T^[k + 2] (g n))) := by
    have hcn_ne : c n ≠ 0 := ne_of_gt hcn_pos
    field_simp [hcn_ne]
    ring
  rw [hmul]
  have hterm0 : |(c n)⁻¹ * eval x (g n)| ≤ Real.exp |x 0| / (n : ℝ) := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hcn_pos)]
    calc (c n)⁻¹ * |eval x (g n)|
        ≤ (c n)⁻¹ * Real.exp |x 0| := mul_le_mul_of_nonneg_left (abs_eval_g_le n x) (by positivity)
      _ ≤ (n : ℝ)⁻¹ * Real.exp |x 0| := by
          refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
          rw [hcn_eq]
          have hn_pos : (0 : ℝ) < n := by positivity
          have hle : (n : ℝ) ≤ (n : ℝ) * (1 + S (n - 1)) ^ n :=
            le_mul_of_one_le_right (le_of_lt hn_pos) h1S_pow_ge1
          exact inv_anti₀ hn_pos hle
      _ = Real.exp |x 0| / (n : ℝ) := by ring
  have hterm1 : |(c n)⁻¹ * (x 1 * (eval x (T (g n)) - c n))| ≤
      |x 1| * Real.exp |x 0| / (n : ℝ) := by
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hcn_pos)]
    calc (c n)⁻¹ * (|x 1| * |eval x (T (g n)) - c n|)
        ≤ (c n)⁻¹ * (|x 1| * (S (n - 1) * Real.exp |x 0|)) := by
          gcongr
          exact eval_T_g_sub_c_bound hn1 x
      _ = (S (n - 1) / c n) * (|x 1| * Real.exp |x 0|) := by ring
      _ ≤ (1 / (n : ℝ)) * (|x 1| * Real.exp |x 0|) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [hcn_eq]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
      _ = |x 1| * Real.exp |x 0| / (n : ℝ) := by ring
  have hterm2 : |(c n)⁻¹ * (∑ k ∈ Finset.range (n - 1),
      ((k + 2).factorial : ℝ)⁻¹ * (x 1) ^ (k + 2) * eval x (T^[k + 2] (g n)))| ≤
      Real.exp |x 1| * Real.exp |x 0| / (n : ℝ) := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hcn_pos)]
    have hsum_bd : |∑ k ∈ Finset.range (n - 1),
        ((k + 2).factorial : ℝ)⁻¹ * (x 1) ^ (k + 2) * eval x (T^[k + 2] (g n))| ≤
        (1 + S (n - 1)) ^ n * Real.exp |x 0| * Real.exp |x 1| := by
      calc |∑ k ∈ Finset.range (n - 1),
            ((k + 2).factorial : ℝ)⁻¹ * (x 1) ^ (k + 2) * eval x (T^[k + 2] (g n))|
          ≤ ∑ k ∈ Finset.range (n - 1),
            |((k + 2).factorial : ℝ)⁻¹ * (x 1) ^ (k + 2) * eval x (T^[k + 2] (g n))| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range (n - 1),
            (|x 1| ^ (k + 2) / ((k + 2).factorial : ℝ)) * ((1 + S (n - 1)) ^ n * Real.exp |x 0|) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_range] at hk
          rw [abs_mul, abs_mul, abs_inv, Nat.abs_cast, abs_pow]
          have hTbd := eval_T_iter_g_bound_ge_two hn1 (show 2 ≤ k + 2 by omega) x
          have hSpow : (S (n - 1)) ^ (k + 2) ≤ (1 + S (n - 1)) ^ n := by
            calc (S (n - 1)) ^ (k + 2) ≤ (1 + S (n - 1)) ^ (k + 2) :=
                  pow_le_pow_left₀ hS_nn (by linarith) _
              _ ≤ (1 + S (n - 1)) ^ n := pow_le_pow_right₀ h1S_ge1 (by omega)
          have hbd2 : |eval x (T^[k + 2] (g n))| ≤ (1 + S (n - 1)) ^ n * Real.exp |x 0| :=
            le_trans hTbd (mul_le_mul_of_nonneg_right hSpow (le_of_lt (Real.exp_pos _)))
          calc (((k + 2).factorial : ℝ)⁻¹ * |x 1| ^ (k + 2)) * |eval x (T^[k + 2] (g n))|
              = (|x 1| ^ (k + 2) / ((k + 2).factorial : ℝ)) * |eval x (T^[k + 2] (g n))| := by ring
            _ ≤ (|x 1| ^ (k + 2) / ((k + 2).factorial : ℝ)) * ((1 + S (n - 1)) ^ n * Real.exp |x 0|) :=
                mul_le_mul_of_nonneg_left hbd2 (by positivity)
        _ = (∑ k ∈ Finset.range (n - 1), |x 1| ^ (k + 2) / ((k + 2).factorial : ℝ)) *
            ((1 + S (n - 1)) ^ n * Real.exp |x 0|) := by rw [Finset.sum_mul]
        _ ≤ Real.exp |x 1| * ((1 + S (n - 1)) ^ n * Real.exp |x 0|) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hsub : ∑ k ∈ Finset.range (n - 1), |x 1| ^ (k + 2) / ((k + 2).factorial : ℝ) ≤
              ∑ i ∈ Finset.range (n + 1), |x 1| ^ i / (i.factorial : ℝ) := by
            rw [hrange, Finset.sum_range_succ', Finset.sum_range_succ']
            have h0 : 0 ≤ |x 1| ^ 0 / ((0 : ℕ).factorial : ℝ) := by positivity
            have h1 : 0 ≤ |x 1| ^ 1 / ((1 : ℕ).factorial : ℝ) := by positivity
            linarith
          exact le_trans hsub (Real.sum_le_exp_of_nonneg (abs_nonneg (x 1)) (n + 1))
        _ = (1 + S (n - 1)) ^ n * Real.exp |x 0| * Real.exp |x 1| := by ring
    calc (c n)⁻¹ * |∑ k ∈ Finset.range (n - 1),
          ((k + 2).factorial : ℝ)⁻¹ * (x 1) ^ (k + 2) * eval x (T^[k + 2] (g n))|
        ≤ (c n)⁻¹ * ((1 + S (n - 1)) ^ n * Real.exp |x 0| * Real.exp |x 1|) :=
          mul_le_mul_of_nonneg_left hsum_bd (by positivity)
      _ = Real.exp |x 1| * Real.exp |x 0| / (n : ℝ) := by
          rw [hcn_eq]
          have h1S_pos : 0 < (1 + S (n - 1)) ^ n := by positivity
          have hn_pos : (0 : ℝ) < n := by positivity
          field_simp [ne_of_gt h1S_pos, ne_of_gt hn_pos]
  calc |(c n)⁻¹ * eval x (g n) +
        (c n)⁻¹ * (x 1 * (eval x (T (g n)) - c n)) +
        (c n)⁻¹ * (∑ k ∈ Finset.range (n - 1),
          ((k + 2).factorial : ℝ)⁻¹ * (x 1) ^ (k + 2) * eval x (T^[k + 2] (g n)))|
      ≤ |(c n)⁻¹ * eval x (g n)| +
        |(c n)⁻¹ * (x 1 * (eval x (T (g n)) - c n))| +
        |(c n)⁻¹ * (∑ k ∈ Finset.range (n - 1),
          ((k + 2).factorial : ℝ)⁻¹ * (x 1) ^ (k + 2) * eval x (T^[k + 2] (g n)))| := by
        have h1 := abs_add_le ((c n)⁻¹ * eval x (g n) + (c n)⁻¹ * (x 1 * (eval x (T (g n)) - c n)))
          ((c n)⁻¹ * (∑ k ∈ Finset.range (n - 1),
            ((k + 2).factorial : ℝ)⁻¹ * (x 1) ^ (k + 2) * eval x (T^[k + 2] (g n))))
        have h2 := abs_add_le ((c n)⁻¹ * eval x (g n)) ((c n)⁻¹ * (x 1 * (eval x (T (g n)) - c n)))
        linarith
    _ ≤ Real.exp |x 0| / (n : ℝ) + |x 1| * Real.exp |x 0| / (n : ℝ) +
        Real.exp |x 1| * Real.exp |x 0| / (n : ℝ) := by linarith
    _ = (1 + |x 1| + Real.exp |x 1|) * Real.exp |x 0| / (n : ℝ) := by ring

end OMA.P_mo_70354

theorem OMA.solution : type_of% @OMA.S_mo_70354.main := by
  refine ⟨2, LinearMap.ker OMA.P_mo_70354.D, ?_, OMA.P_mo_70354.pSeq, MvPolynomial.X 1,
    ?_, ?_, ?_⟩
  · intro a p hp
    rw [LinearMap.mem_ker] at hp ⊢
    change OMA.P_mo_70354.D (OMA.P_mo_70354.trans a p) = 0
    rw [OMA.P_mo_70354.D_trans, hp, map_zero]
  · intro n
    rw [LinearMap.mem_ker]
    exact OMA.P_mo_70354.D_pSeq n
  · rw [LinearMap.mem_ker]
    exact OMA.P_mo_70354.D_X1_ne_zero
  · intro x
    rw [Metric.tendsto_atTop]
    intro ε hε
    set M : ℝ := (1 + |x 1| + Real.exp |x 1|) * Real.exp |x 0|
    have hM : 0 ≤ M := by positivity
    obtain ⟨N, hN⟩ := exists_nat_gt (M / ε)
    refine ⟨max N 2, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
    have hbd := OMA.P_mo_70354.abs_eval_pSeq_sub_X1 hn2 x
    have hn_pos : (0 : ℝ) < n := by positivity
    have hN_le : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hn
    have hlt : M / (n : ℝ) < ε := by
      rw [div_lt_iff₀ hn_pos]
      have h1 : M / ε < (n : ℝ) := lt_of_lt_of_le hN hN_le
      have h2 : M < (n : ℝ) * ε := (div_lt_iff₀ hε).1 h1
      linarith
    exact lt_of_le_of_lt hbd hlt

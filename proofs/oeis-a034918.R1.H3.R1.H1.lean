import OMAReductions.R_oeis_a034918_R1_H3_R1

-- Step oeis-a034918.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a034918.R1.H3.R1
-- Credit: @ordinarybob
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/188233#reductions/oeis-a034918.R1.H3.R1.lean (via LTS Wiki)

namespace OMA.P_oeis_a034918_R1_H3_R1_H1

open Matrix Finset
open scoped BigOperators

-- Adapted from binary_completion in reductions/oeis-a034918.R1.H3.R1.lean.
private theorem binary_completion7 (M : Matrix (Fin 7) (Fin 7) ℤ)
    (ent : ∀ i j, M i j ∈ ({-1, 0, 1} : Set ℤ)) :
    ∃ N : Matrix (Fin 7) (Fin 7) ℤ, (∀ i j, N i j = 1 ∨ N i j = -1) ∧ M.det ≤ N.det := by
  classical
  let Z (A : Matrix (Fin 7) (Fin 7) ℤ) :=
    (Finset.univ : Finset (Fin 7 × Fin 7)).filter (fun p => A p.1 p.2 = 0)
  generalize count : (Z M).card = k
  induction k using Nat.strong_induction_on generalizing M with
  | h k ih =>
    by_cases hz : ∃ i j, M i j = 0
    · obtain ⟨i, j, hij⟩ := hz
      let T (a : ℤ) := M.updateRow i (Function.update (M i) j a)
      have rows : Function.update (M i) j (1 : ℤ) + Function.update (M i) j (-1 : ℤ) =
          (2 : ℤ) • M i := by
        funext x
        by_cases h : x = j <;> simp [h, hij, Pi.add_apply, Function.update_of_ne, two_mul]
      have midpoint : (T 1).det + (T (-1)).det = 2 * M.det := by
        simp only [T, ← det_updateRow_add, rows, det_updateRow_smul, updateRow_eq_self]
      obtain ⟨a, ha, good⟩ : ∃ a : ℤ, (a = 1 ∨ a = -1) ∧ M.det ≤ (T a).det := by
        by_cases h : M.det ≤ (T 1).det
        · exact ⟨1, Or.inl rfl, h⟩
        · exact ⟨-1, Or.inr rfl, by omega⟩
      have applyT (x y : Fin 7) : T a x y = if x = i ∧ y = j then a else M x y := by
        by_cases hx : x = i <;> by_cases hy : y = j <;> simp [T, updateRow_apply, hx, hy]
      have he : ∀ x y, T a x y ∈ ({-1, 0, 1} : Set ℤ) := by
        intro x y
        rw [applyT]
        split
        · rcases ha with rfl | rfl <;> simp
        · exact ent _ _
      have fewer : (Z (T a)).card < k := by
        rw [← count]
        apply Finset.card_lt_card
        refine (Finset.ssubset_iff_of_subset ?_).2 ?_
        · intro p hp
          simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, applyT] at hp ⊢
          split at hp
          · omega
          · exact hp
        · exact ⟨(i, j), by simp [Z, hij], by simp [Z, applyT]; omega⟩
      obtain ⟨N, hn, hd⟩ := ih _ fewer (T a) he rfl
      exact ⟨N, hn, good.trans hd⟩
    · refine ⟨M, ?_, le_rfl⟩
      intro i j
      have he := ent i j
      rcases he with h | h | h
      · exact Or.inr h
      · exact False.elim (hz ⟨i, j, h⟩)
      · exact Or.inl h

-- Adapted from binary_dvd in reductions/oeis-a034918.R1.H3.R1.lean.
private theorem binary_dvd7 (M : Matrix (Fin 7) (Fin 7) ℤ)
    (binary : ∀ i j, M i j = 1 ∨ M i j = -1) : 64 ∣ M.det := by
  let c (i : Fin 7) : ℤ := if i = 0 then 0 else -1
  let r (i : Fin 7) : ℤ := if i = 0 then 1 else 2
  let B : Matrix (Fin 7) (Fin 7) ℤ := fun i j => if i = 0 then M i j else (M i j - M 0 j) / 2
  have eqn : (diagonal r * B).det = M.det := by
    apply det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [c])
    intro i j
    rw [diagonal_mul]
    by_cases hi : i = 0
    · simp [hi, r, B, c]
    · rcases binary i j with a | a <;> rcases binary 0 j with b | b <;>
        norm_num [r, B, c, hi, a, b]
  have hr : (diagonal r).det = 64 := by rw [det_diagonal]; decide
  rw [det_mul, hr] at eqn
  exact ⟨_, eqn.symm⟩

-- Sign-count lemma for seven +-1 entries.
private lemma seven_signs (f : Fin 7 → ℤ) (h : ∀ i, f i = 1 ∨ f i = -1) :
    ((∏ i, f i) = 1 ∨ (∏ i, f i) = -1) ∧
    ((∏ i, f i) = 1 → (∑ i, f i) = -5 ∨ (∑ i, f i) = -1 ∨ (∑ i, f i) = 3 ∨ (∑ i, f i) = 7) := by
  have aux (s : Finset (Fin 7)) :
      ∃ k : ℕ, k ≤ s.card ∧ (∑ i ∈ s, f i) = (s.card : ℤ) - 2 * k ∧ (∏ i ∈ s, f i) = (-1 : ℤ) ^ k := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, le_rfl, by simp, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨k, hks, hsum, hprod⟩ := ih
      rcases h a with ha1 | ha1
      · refine ⟨k, by rw [Finset.card_insert_of_notMem ha]; omega, ?_, ?_⟩
        · rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, ha1, hsum]; push_cast; ring
        · rw [Finset.prod_insert ha, ha1, one_mul, hprod]
      · refine ⟨k + 1, by rw [Finset.card_insert_of_notMem ha]; omega, ?_, ?_⟩
        · rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, ha1, hsum]; push_cast; ring
        · rw [Finset.prod_insert ha, ha1, hprod, pow_succ']
  obtain ⟨k, hk, hsum, hprod⟩ := aux Finset.univ
  simp only [Finset.card_univ, Fintype.card_fin] at hk hsum
  constructor
  · rw [hprod]
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left; rw [← two_mul, pow_mul]; norm_num
    · right; rw [pow_add, pow_mul]; norm_num
  · intro hp
    rw [hprod] at hp
    rw [hsum]
    interval_cases k
    · norm_num
    · norm_num at hp
    · norm_num
    · norm_num at hp
    · norm_num
    · norm_num at hp
    · norm_num
    · norm_num at hp

-- Trace of G * G equals sum of squared eigenvalues of a real symmetric matrix.
private lemma trace_sq_eq_sum_eigenvalues_sq {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (hH : G.IsHermitian) :
    (G * G).trace = ∑ i, (hH.eigenvalues i) ^ 2 := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let D : Matrix (Fin n) (Fin n) ℝ := diagonal hH.eigenvalues
  have hspec : G = U * D * star U := by
    simpa [U, D, RCLike.ofReal_real_eq_id, Function.comp_def] using hH.spectral_theorem
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hGG : G * G = U * (D * D) * star U := by
    calc
      G * G = (U * D * star U) * (U * D * star U) := by rw [hspec]
      _ = U * D * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
      _ = U * (D * D) * star U := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hGG, Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
  simp only [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, sq]

-- Subcase 1a: if any eigenvalue is >= 17, 6-term AM-GM bounds the product strictly below 409600.
private lemma det_lt_of_large_eig (ev : Fin 7 → ℝ) (hpos : ∀ i, 0 < ev i)
    (hsum : ∑ i, ev i = 49) (hbig : ∃ i, 17 ≤ ev i) :
    (∏ i, ev i) < 409600 := by
  obtain ⟨i0, hi0⟩ := hbig
  let m := ev i0
  have hrest_pos : 0 < ∑ j ∈ Finset.univ.erase i0, ev j :=
    Finset.sum_pos (fun j _ => hpos j) ⟨if i0 = 0 then 1 else 0, by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      split_ifs with h
      · subst h; decide
      · exact Ne.symm h⟩
  have hsum_rest : ∑ j ∈ Finset.univ.erase i0, ev j = 49 - m := by
    have h1 := Finset.add_sum_erase Finset.univ ev (Finset.mem_univ i0)
    linarith
  have hm_lt : m < 49 := by linarith
  have hcard6 : (Finset.univ.erase i0 : Finset (Fin 7)).card = 6 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
  have hw : ∑ _j ∈ Finset.univ.erase i0, ((6 : ℝ)⁻¹) = 1 := by
    rw [Finset.sum_const, hcard6]; norm_num
  have hgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ.erase i0) (fun _ => (6 : ℝ)⁻¹)
    ev (fun _ _ => by positivity) hw (fun j _ => le_of_lt (hpos j))
  have hprod_nn : 0 ≤ ∏ j ∈ Finset.univ.erase i0, ev j :=
    Finset.prod_nonneg (fun j _ => le_of_lt (hpos j))
  rw [Real.finsetProd_rpow _ _ (fun j _ => le_of_lt (hpos j)), ← Finset.mul_sum, hsum_rest] at hgm
  have hpow6 := pow_le_pow_left₀ (Real.rpow_nonneg hprod_nn _) hgm 6
  rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) from rfl,
    Real.rpow_inv_natCast_pow hprod_nn (by decide)] at hpow6
  have hprod_eq : ∏ i, ev i = m * ∏ j ∈ Finset.univ.erase i0, ev j :=
    (Finset.mul_prod_erase Finset.univ ev (Finset.mem_univ i0)).symm
  have hstep1 : ∏ i, ev i ≤ m * ((6 : ℝ)⁻¹ * (49 - m)) ^ 6 := by
    rw [hprod_eq]
    exact mul_le_mul_of_nonneg_left hpow6 (le_of_lt (hpos i0))
  -- Elementary bound: for 17 <= m < 49, m * (49 - m)^2 <= 17 * 32^2 and (49 - m)^4 <= 32^4.
  have hm17 : 17 ≤ m := hi0
  have hcube_id : (17 : ℝ) * 32 ^ 2 - m * (49 - m) ^ 2 =
      (m - 17) * (64 + 15 * (m - 17) + (m - 17) * (49 - m)) := by ring
  have hcube : m * (49 - m) ^ 2 ≤ 17 * 32 ^ 2 := by
    have hprod : 0 ≤ (m - 17) * (49 - m) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hpow4 : (49 - m) ^ 4 ≤ (32 : ℝ) ^ 4 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 4
  have hgm_le : m * (49 - m) ^ 6 ≤ 17 * (32 : ℝ) ^ 6 := by
    have h1 : m * (49 - m) ^ 6 = (m * (49 - m) ^ 2) * (49 - m) ^ 4 := by ring
    have h2 : (17 : ℝ) * (32 : ℝ) ^ 6 = (17 * 32 ^ 2) * (32 : ℝ) ^ 4 := by ring
    rw [h1, h2]
    exact mul_le_mul hcube hpow4 (pow_nonneg (by linarith) 4) (by norm_num)
  have hstep2 : m * ((6 : ℝ)⁻¹ * (49 - m)) ^ 6 ≤ 17 * ((6 : ℝ)⁻¹ * 32) ^ 6 := by
    have hrew : ∀ t : ℝ, t * ((6 : ℝ)⁻¹ * (49 - t)) ^ 6 = (6 : ℝ)⁻¹ ^ 6 * (t * (49 - t) ^ 6) := by
      intro t; ring
    have hrew17 : (17 : ℝ) * ((6 : ℝ)⁻¹ * 32) ^ 6 = (6 : ℝ)⁻¹ ^ 6 * (17 * (32 : ℝ) ^ 6) := by ring
    rw [hrew m, hrew17]
    exact mul_le_mul_of_nonneg_left hgm_le (by positivity)
  have hnum : (17 : ℝ) * ((6 : ℝ)⁻¹ * 32) ^ 6 < 409600 := by norm_num
  linarith

-- Explicit quadratic upper bound on log x for x in (0, 17].
private lemma quad_log_bound (x : ℝ) (hx0 : 0 < x) (hx17 : x ≤ 17) :
    Real.log x ≤ Real.log 5 - 6 / 5 + 7 / 25 * x - 1 / 125 * x ^ 2 := by
  let f : ℝ → ℝ := fun t => Real.log 5 - 6 / 5 + 7 / 25 * t - 1 / 125 * t ^ 2 - Real.log t
  suffices h : 0 ≤ f x by dsimp only [f] at h; linarith
  have hf_deriv : ∀ t : ℝ, t ≠ 0 →
      HasDerivAt f (-(2 * (t - 5) * (t - 25 / 2)) / (125 * t)) t := by
    intro t ht
    have h1 : HasDerivAt (fun u : ℝ => (7 / 25 : ℝ) * u) ((7 / 25 : ℝ) * 1) t :=
      (hasDerivAt_id t).const_mul (7 / 25 : ℝ)
    have h2 : HasDerivAt (fun u : ℝ => (1 / 125 : ℝ) * u ^ 2) ((1 / 125 : ℝ) * ((2 : ℕ) * t ^ (2 - 1))) t :=
      (hasDerivAt_pow 2 t).const_mul (1 / 125 : ℝ)
    have h3 : HasDerivAt f ((0 + (7 / 25 : ℝ) * 1 - (1 / 125 : ℝ) * ((2 : ℕ) * t ^ (2 - 1))) - t⁻¹) t :=
      (((hasDerivAt_const t (Real.log 5 - 6 / 5 : ℝ)).add h1).sub h2).sub (Real.hasDerivAt_log ht)
    have hval : (0 + (7 / 25 : ℝ) * 1 - (1 / 125 : ℝ) * ((2 : ℕ) * t ^ (2 - 1))) - t⁻¹ =
        -(2 * (t - 5) * (t - 25 / 2)) / (125 * t) := by
      push_cast
      field_simp [ht]
      ring
    rwa [hval] at h3
  have hf5 : f 5 = 0 := by dsimp only [f]; ring
  have hf17 : 0 ≤ f 17 := by
    have hexp : (17 / 5 : ℝ) ≤ Real.exp (156 / 125) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 156 / 125) 6
      have hnum : (17 / 5 : ℝ) ≤ ∑ k ∈ Finset.range 6, (156 / 125 : ℝ) ^ k / (k.factorial : ℝ) := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      exact hnum.trans hsum
    have hlog : Real.log (17 / 5 : ℝ) ≤ 156 / 125 := by
      rw [← Real.log_exp (156 / 125 : ℝ)]
      exact Real.log_le_log (by positivity) hexp
    rw [Real.log_div (by norm_num) (by norm_num)] at hlog
    dsimp only [f]
    linarith
  have hcont : ContinuousOn f (Set.Ioi 0) := by
    intro t ht
    exact (hf_deriv t (ne_of_gt ht)).continuousAt.continuousWithinAt
  rcases le_total x 5 with hx5 | h5x
  · have hanti : AntitoneOn f (Set.Ioc 0 5) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 5)
      · exact hcont.mono (fun t ht => ht.1)
      · intro t ht
        rw [interior_Ioc] at ht
        exact (hf_deriv t (ne_of_gt ht.1)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ioc] at ht
        rw [(hf_deriv t (ne_of_gt ht.1)).deriv]
        have hnum : 0 ≤ 2 * (t - 5) * (t - 25 / 2) := by nlinarith [ht.2]
        have hden : 0 < 125 * t := by linarith [ht.1]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hden)
    rw [← hf5]
    exact hanti ⟨hx0, hx5⟩ ⟨by norm_num, le_rfl⟩ hx5
  · rcases le_total x (25 / 2) with hx25 | h25x
    · have hmono : MonotoneOn f (Set.Icc 5 (25 / 2)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 5 (25 / 2))
        · exact hcont.mono (fun t ht => show (0 : ℝ) < t by linarith [ht.1])
        · intro t ht
          rw [interior_Icc] at ht
          exact (hf_deriv t (by linarith [ht.1])).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          rw [(hf_deriv t (by linarith [ht.1])).deriv]
          have hnum : 2 * (t - 5) * (t - 25 / 2) ≤ 0 := by nlinarith [ht.1, ht.2]
          have hden : 0 < 125 * t := by linarith [ht.1]
          exact div_nonneg (by linarith) (le_of_lt hden)
      rw [← hf5]
      exact hmono ⟨le_rfl, by norm_num⟩ ⟨h5x, hx25⟩ h5x
    · have hanti : AntitoneOn f (Set.Icc (25 / 2) 17) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc (25 / 2) 17)
        · exact hcont.mono (fun t ht => show (0 : ℝ) < t by linarith [ht.1])
        · intro t ht
          rw [interior_Icc] at ht
          exact (hf_deriv t (by linarith [ht.1])).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          rw [(hf_deriv t (by linarith [ht.1])).deriv]
          have hnum : 0 ≤ 2 * (t - 5) * (t - 25 / 2) := by nlinarith [ht.1]
          have hden : 0 < 125 * t := by linarith [ht.1]
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hden)
      exact hf17.trans (hanti ⟨h25x, hx17⟩ ⟨by norm_num, le_rfl⟩ hx17)

-- Subcase 1b: if all eigenvalues <= 17 and sum of squares >= 465, product < 409600.
private lemma det_lt_of_high_tr_sq (ev : Fin 7 → ℝ) (hpos : ∀ i, 0 < ev i)
    (hsum : ∑ i, ev i = 49) (hsq : 465 ≤ ∑ i, (ev i) ^ 2) (hsmall : ∀ i, ev i ≤ 17) :
    (∏ i, ev i) < 409600 := by
  have hlog_prod : Real.log (∏ i, ev i) = ∑ i, Real.log (ev i) :=
    Real.log_prod (fun i _ => ne_of_gt (hpos i))
  have hsum_le : ∑ i, Real.log (ev i) ≤ 7 * Real.log 5 + 8 / 5 := by
    calc
      ∑ i, Real.log (ev i)
          ≤ ∑ i : Fin 7, (Real.log 5 - 6 / 5 + 7 / 25 * ev i - 1 / 125 * (ev i) ^ 2) :=
            Finset.sum_le_sum (fun i _ => quad_log_bound (ev i) (hpos i) (hsmall i))
      _ = 7 * (Real.log 5 - 6 / 5) + 7 / 25 * (∑ i, ev i) - 1 / 125 * (∑ i, (ev i) ^ 2) := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
            ring
      _ ≤ 7 * (Real.log 5 - 6 / 5) + 7 / 25 * 49 - 1 / 125 * 465 := by
            rw [hsum]; linarith
      _ = 7 * Real.log 5 + 8 / 5 := by ring
  have hprod_pos : 0 < ∏ i, ev i := Finset.prod_pos (fun i _ => hpos i)
  have hexp_le : ∏ i, ev i ≤ (5 : ℝ) ^ 7 * Real.exp (8 / 5) := by
    calc
      ∏ i, ev i = Real.exp (Real.log (∏ i, ev i)) := (Real.exp_log hprod_pos).symm
      _ ≤ Real.exp (7 * Real.log 5 + 8 / 5) := by
            rw [hlog_prod]; exact Real.exp_le_exp.mpr hsum_le
      _ = Real.exp ((7 : ℕ) * Real.log 5) * Real.exp (8 / 5) := by
            rw [Real.exp_add]; norm_num
      _ = (Real.exp (Real.log 5)) ^ 7 * Real.exp (8 / 5) := by rw [Real.exp_nat_mul]
      _ = (5 : ℝ) ^ 7 * Real.exp (8 / 5) := by rw [Real.exp_log (by norm_num)]
  have hinv_exp : (19 / 20 : ℝ) ^ 32 ≤ (Real.exp (8 / 5))⁻¹ := by
    have h1 : (19 / 20 : ℝ) ≤ Real.exp (-1 / 20) := by
      have := Real.add_one_le_exp (-1 / 20 : ℝ)
      linarith
    have h2 := pow_le_pow_left₀ (by norm_num) h1 32
    rw [← Real.exp_nat_mul] at h2
    have h3 : (32 : ℕ) * (-1 / 20 : ℝ) = -(8 / 5 : ℝ) := by norm_num
    rw [h3, Real.exp_neg] at h2
    exact h2
  have hexp_ub : Real.exp (8 / 5) ≤ (20 / 19 : ℝ) ^ 32 := by
    have h1 := inv_anti₀ (by positivity) hinv_exp
    rw [inv_inv] at h1
    have h2 : ((19 / 20 : ℝ) ^ 32)⁻¹ = (20 / 19 : ℝ) ^ 32 := by
      rw [← inv_pow]; norm_num
    rwa [h2] at h1
  have hnum : (5 : ℝ) ^ 7 * (20 / 19 : ℝ) ^ 32 < 409600 := by norm_num
  have hbound : (5 : ℝ) ^ 7 * Real.exp (8 / 5) ≤ (5 : ℝ) ^ 7 * (20 / 19 : ℝ) ^ 32 :=
    mul_le_mul_of_nonneg_left hexp_ub (by positivity)
  linarith

-- Matrix determinant lemma + Cauchy-Schwarz for G = 4 K - J.
private lemma det_four_mul_sub_ones (K : Matrix (Fin 7) (Fin 7) ℝ) (hK : K.PosDef) :
    let J : Matrix (Fin 7) (Fin 7) ℝ := fun _ _ => 1
    ((4 : ℝ) • K - J).det ≤
      (4 : ℝ) ^ 7 * K.det * (1 - 49 / (4 * ∑ i, ∑ j, K i j)) := by
  intro J
  let ones : Fin 7 → ℝ := fun _ => 1
  have hK4 : ((4 : ℝ) • K).PosDef := hK.smul (by norm_num : (0 : ℝ) < 4)
  have hK_unit : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hK.isUnit
  let _ : Invertible K := hK.isUnit.invertible
  let _ : Invertible ((4 : ℝ) • K) := hK4.isUnit.invertible
  let _ : Invertible (1 : Matrix (Fin 1) (Fin 1) ℝ) := invertibleOne
  let u : Matrix (Fin 7) (Fin 1) ℝ := fun _ _ => 1
  let v : Matrix (Fin 1) (Fin 7) ℝ := fun _ _ => 1
  let M : Matrix (Fin 7 ⊕ Fin 1) (Fin 7 ⊕ Fin 1) ℝ := fromBlocks ((4 : ℝ) • K) u v (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hM1 : M.det = ((4 : ℝ) • K).det * ((1 : Matrix (Fin 1) (Fin 1) ℝ) - v * ((4 : ℝ) • K)⁻¹ * u).det := by
    simpa [M, invOf_eq_nonsing_inv] using det_fromBlocks₁₁ ((4 : ℝ) • K) u v (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hM2 : M.det = ((4 : ℝ) • K - J).det := by
    have h2 := det_fromBlocks₂₂ ((4 : ℝ) • K) u v (1 : Matrix (Fin 1) (Fin 1) ℝ)
    have hJ : u * v = J := by
      ext i j
      rw [Matrix.mul_apply]
      simp [u, v, J]
    simp only [Matrix.det_one, one_mul, invOf_one, Matrix.mul_one, hJ] at h2
    exact h2
  have hdet4 : ((4 : ℝ) • K).det = (4 : ℝ) ^ 7 * K.det := by
    rw [det_smul, Fintype.card_fin]
  have hinv4 : ((4 : ℝ) • K)⁻¹ = (4 : ℝ)⁻¹ • K⁻¹ := by
    have hmul : ((4 : ℝ) • K) * ((4 : ℝ)⁻¹ • K⁻¹) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]
      exact Matrix.mul_nonsing_inv K hK_unit
    exact Matrix.inv_eq_right_inv hmul
  have hscal : ((1 : Matrix (Fin 1) (Fin 1) ℝ) - v * ((4 : ℝ) • K)⁻¹ * u).det =
      1 - (4 : ℝ)⁻¹ * (ones ⬝ᵥ K⁻¹.mulVec ones) := by
    rw [det_fin_one, hinv4, Matrix.sub_apply, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_apply, smul_eq_mul, one_apply_eq]
    congr 2
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply]
    simp only [v, u, dotProduct, mulVec, ones, one_mul, mul_one]
    exact Finset.sum_comm
  -- Cauchy-Schwarz via 2x2 quadratic form: (ones^T K^{-1} ones) * (ones^T K ones) >= 49.
  have hones_ne : ones ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [ones] at this
  have hb_pos : 0 < ones ⬝ᵥ K.mulVec ones := by
    simpa [star_trivial] using hK.dotProduct_mulVec_pos hones_ne
  have hb_eq : ones ⬝ᵥ K.mulVec ones = ∑ i, ∑ j, K i j := by
    simp [dotProduct, mulVec, ones]
  have hK_symm : Kᵀ = K := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hK.isHermitian.eq
  have hKmul : K * K⁻¹ = 1 := Matrix.mul_nonsing_inv K hK_unit
  have hcs : 49 / (ones ⬝ᵥ K.mulVec ones) ≤ ones ⬝ᵥ K⁻¹.mulVec ones := by
    let a := ones ⬝ᵥ K⁻¹.mulVec ones
    let b := ones ⬝ᵥ K.mulVec ones
    let t := -(7 : ℝ) / b
    let x : Fin 7 → ℝ := K⁻¹.mulVec ones + t • ones
    have hnn : 0 ≤ x ⬝ᵥ K.mulVec x := by
      simpa [star_trivial] using hK.posSemidef.dotProduct_mulVec_nonneg x
    have hKx : K.mulVec x = ones + t • K.mulVec ones := by
      simp only [x, mulVec_add, mulVec_smul, mulVec_mulVec, hKmul, one_mulVec]
    have hdot1 : (K⁻¹.mulVec ones) ⬝ᵥ ones = a := dotProduct_comm _ _
    have hdot2 : (K⁻¹.mulVec ones) ⬝ᵥ (K.mulVec ones) = 7 := by
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hK_symm, mulVec_mulVec, hKmul, one_mulVec]
      simp [dotProduct, ones]
    have hdot3 : ones ⬝ᵥ ones = 7 := by simp [dotProduct, ones]
    have hexp : x ⬝ᵥ K.mulVec x = a + 14 * t + b * t ^ 2 := by
      rw [hKx]
      simp only [x, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, hdot1, hdot2, hdot3]
      change a + t * 7 + t * (7 + t * b) = a + 14 * t + b * t ^ 2
      ring
    rw [hexp] at hnn
    have hb_ne : b ≠ 0 := ne_of_gt hb_pos
    have hsimp : a + 14 * t + b * t ^ 2 = a - 49 / b := by
      dsimp only [t]
      field_simp [hb_ne]
      ring
    rw [hsimp] at hnn
    linarith
  have hfac : 1 - (4 : ℝ)⁻¹ * (ones ⬝ᵥ K⁻¹.mulVec ones) ≤
      1 - 49 / (4 * ∑ i, ∑ j, K i j) := by
    rw [← hb_eq]
    have : 49 / (4 * (ones ⬝ᵥ K.mulVec ones)) = (4 : ℝ)⁻¹ * (49 / (ones ⬝ᵥ K.mulVec ones)) := by
      ring
    rw [this]
    linarith
  rw [← hM2, hM1, hdet4, hscal]
  have hKdet_nn : 0 ≤ (4 : ℝ) ^ 7 * K.det := by
    have := hK.posSemidef.det_nonneg
    positivity
  exact mul_le_mul_of_nonneg_left hfac hKdet_nn

-- AM-GM bound for a PSD m x m matrix with trace <= 2*m.
private lemma trace_le_two_det {m : ℕ} (T : Matrix (Fin m) (Fin m) ℝ) (hT : T.PosSemidef)
    (htr : T.trace ≤ 2 * (m : ℝ)) : T.det ≤ (2 : ℝ) ^ m := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have hH := hT.isHermitian
    have hd := hH.det_eq_prod_eigenvalues
    have hs := hH.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id] at hd hs
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    have hw : ∑ _i : Fin m, ((m : ℝ)⁻¹) = 1 := by simp [hm_ne]
    have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin m => (m : ℝ)⁻¹)
      hH.eigenvalues (fun _ _ => by positivity) hw (fun i _ => hT.eigenvalues_nonneg i)
    rw [Real.finsetProd_rpow _ _ (fun i _ => hT.eigenvalues_nonneg i), ← hd, ← Finset.mul_sum,
      ← hs] at hgm
    have hle : T.det ^ ((m : ℝ)⁻¹) ≤ 2 := by
      calc
        T.det ^ ((m : ℝ)⁻¹) ≤ (m : ℝ)⁻¹ * T.trace := hgm
        _ ≤ (m : ℝ)⁻¹ * (2 * (m : ℝ)) := by gcongr
        _ = 2 := by field_simp [hm_ne]
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hT.det_nonneg _) hle m
    rwa [Real.rpow_inv_natCast_pow hT.det_nonneg hm] at hpow

-- Schur-complement + trace-AM-GM bound for any k-element principal submatrix of K.
private lemma schur_trace_det_le {k : ℕ} (_hk : k ≤ 7)
    (K : Matrix (Fin 7) (Fin 7) ℝ) (hK : K.PosDef) (hdiag : ∀ i, K i i = 2)
    (f : Fin k → Fin 7) (hf : Function.Injective f) :
    K.det ≤ (K.submatrix f f).det * (2 : ℝ) ^ (7 - k) := by
  classical
  let S : Finset (Fin 7) := Finset.univ.image f
  have hScard : S.card = k := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  have he1_bij : Function.Bijective
      (fun i : Fin k => (⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩ : {x : Fin 7 // x ∈ S})) := by
    constructor
    · intro i j hij
      exact hf (congrArg Subtype.val hij)
    · rintro ⟨x, hx⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨i, rfl⟩
  let e1 : Fin k ≃ {x : Fin 7 // x ∈ S} := Equiv.ofBijective _ he1_bij
  have hcomp_card : Fintype.card {x : Fin 7 // x ∉ S} = 7 - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hScard]
  let e2 : Fin (7 - k) ≃ {x : Fin 7 // x ∉ S} := (Fintype.equivFinOfCardEq hcomp_card).symm
  let e : (Fin k ⊕ Fin (7 - k)) ≃ Fin 7 :=
    (Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ S))
  let G : Matrix (Fin k ⊕ Fin (7 - k)) (Fin k ⊕ Fin (7 - k)) ℝ := K.submatrix e e
  have hG : G.PosDef := hK.submatrix e.injective
  let C := G.toBlocks₁₁
  let B := G.toBlocks₁₂
  let D := G.toBlocks₂₂
  have hC : C.PosDef := hG.submatrix Sum.inl_injective
  have hC_eq : C = K.submatrix f f := by ext i j; rfl
  have herm (x y) : G y x = G x y := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hG.isHermitian.eq x) y
  have eqG : fromBlocks C B Bᴴ D = G := by
    ext (i | i) (j | j) <;>
      first | rfl | exact (by simpa [C, B, D, toBlocks₁₂, conjTranspose_apply] using (herm (.inl j) (.inr i)).symm)
  let _ : Invertible C := hC.isUnit.invertible
  have hS : (D - Bᴴ * C⁻¹ * B).PosSemidef := by
    have := (PosDef.fromBlocks₁₁ B D hC).mp (eqG.symm ▸ hG.posSemidef)
    simpa [invOf_eq_nonsing_inv] using this
  have htrD : D.trace = 2 * ((7 - k : ℕ) : ℝ) := by
    simp only [D, trace, diag_apply, toBlocks₂₂, Matrix.of_apply, G, submatrix_apply, hdiag,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hsub_nn : 0 ≤ (Bᴴ * C⁻¹ * B).trace := by
    have := (hC.inv.posSemidef.conjTranspose_mul_mul_same B).trace_nonneg
    simpa [Matrix.mul_assoc] using this
  have hdetS : (D - Bᴴ * C⁻¹ * B).det ≤ (2 : ℝ) ^ (7 - k) :=
    trace_le_two_det _ hS (by rw [trace_sub, htrD]; linarith)
  have hGdet : G.det = C.det * (D - Bᴴ * C⁻¹ * B).det := by
    rw [← eqG, det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  have hKdet : G.det = K.det := det_submatrix_equiv_self e K
  rw [← hKdet, hGdet, hC_eq]
  exact mul_le_mul_of_nonneg_left hdetS (hC_eq ▸ hC.posSemidef.det_nonneg)

-- Determinants of small principal blocks of K = 2I + E (E in {0,1}).
private lemma det_K_two (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hd : ∀ i, M i i = 2) (h01 : M 0 1 = 1) (h10 : M 1 0 = 1) :
    M.det = 3 := by
  rw [det_fin_two, hd 0, hd 1, h01, h10]; norm_num

private lemma det_K_three_path (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hsym : ∀ i j, M i j = M j i) (hd : ∀ i, M i i = 2)
    (h01 : M 0 1 = 1) (h02 : M 0 2 = 1) (h12 : M 1 2 = 0 ∨ M 1 2 = 1) :
    M.det = 4 := by
  rw [det_fin_three, hd 0, hd 1, hd 2, hsym 1 0, hsym 2 0, hsym 2 1, h01, h02]
  rcases h12 with h | h <;> rw [h] <;> norm_num

private lemma det_K_four_disj (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hsym : ∀ i j, M i j = M j i) (hd : ∀ i, M i i = 2)
    (h01 : M 0 1 = 1) (h23 : M 2 3 = 1)
    (h02 : M 0 2 = 0) (h03 : M 0 3 = 0) (h12 : M 1 2 = 0) (h13 : M 1 3 = 0) :
    M.det = 9 := by
  let e : (Fin 2 ⊕ Fin 2) ≃ Fin 4 := finSumFinEquiv
  have hM : M.submatrix e e = fromBlocks (M.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)) 0 0
      (M.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)) := by
    ext (i | i) (j | j)
    · rfl
    · fin_cases i <;> fin_cases j <;> simp [e, finSumFinEquiv, h02, h03, h12, h13]
    · fin_cases i <;> fin_cases j <;> simp [e, finSumFinEquiv, hsym, h02, h03, h12, h13]
    · rfl
  rw [← det_submatrix_equiv_self e M, hM, det_fromBlocks_zero₁₂]
  have hd1 : (M.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)).det = 3 := by
    apply det_K_two
    · intro i; exact hd _
    · simpa [e, finSumFinEquiv] using h01
    · simpa [e, finSumFinEquiv, hsym] using h01
  have hd2 : (M.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det = 3 := by
    apply det_K_two
    · intro i; exact hd _
    · simpa [e, finSumFinEquiv] using h23
    · simpa [e, finSumFinEquiv, hsym] using h23
  rw [hd1, hd2]; norm_num

private lemma det_K_four_conn (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hsym : ∀ i j, M i j = M j i) (hd : ∀ i, M i i = 2)
    (hbin : ∀ i j, i ≠ j → M i j = 0 ∨ M i j = 1)
    (h01 : M 0 1 = 1) (h02 : M 0 2 = 1)
    (h3 : M 0 3 = 1 ∨ M 1 3 = 1 ∨ M 2 3 = 1) :
    M.det ≤ 5 := by
  have hdet : M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
               M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
               M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
    rw [det_succ_row_zero, Fin.sum_univ_four]
    simp only [det_fin_three, submatrix_apply]
    change
      (-1 : ℝ) ^ (0 : ℕ) * M 0 0 *
        (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 - M 1 2 * M 2 1 * M 3 3 +
         M 1 2 * M 2 3 * M 3 1 + M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1) +
      (-1 : ℝ) ^ (1 : ℕ) * M 0 1 *
        (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2 - M 1 2 * M 2 0 * M 3 3 +
         M 1 2 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0) +
      (-1 : ℝ) ^ (2 : ℕ) * M 0 2 *
        (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1 - M 1 1 * M 2 0 * M 3 3 +
         M 1 1 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0) +
      (-1 : ℝ) ^ (3 : ℕ) * M 0 3 *
        (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1 - M 1 1 * M 2 0 * M 3 2 +
         M 1 1 * M 2 2 * M 3 0 + M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) = _
    ring
  rw [hdet, hd 0, hd 1, hd 2, hd 3, hsym 1 0, hsym 2 0, hsym 3 0, hsym 2 1, hsym 3 1, hsym 3 2,
    h01, h02]
  have h12 := hbin 1 2 (by decide)
  have h03 := hbin 0 3 (by decide)
  have h13 := hbin 1 3 (by decide)
  have h23 := hbin 2 3 (by decide)
  rcases h12 with h12 | h12 <;> rw [h12] <;>
  rcases h03 with h03 | h03 <;>
  rcases h13 with h13 | h13 <;>
  rcases h23 with h23 | h23 <;>
  simp only [h03, h13, h23] at h3 ⊢ <;> (try norm_num at h3) <;> norm_num

private lemma det_K_five_block (M : Matrix (Fin 5) (Fin 5) ℝ)
    (hsym : ∀ i j, M i j = M j i) (hd : ∀ i, M i i = 2)
    (h01 : M 0 1 = 1) (h02 : M 0 2 = 1) (h12 : M 1 2 = 0 ∨ M 1 2 = 1)
    (h34 : M 3 4 = 1)
    (hcross : ∀ i : Fin 3, ∀ j : Fin 2, M (Fin.castAdd 2 i) (Fin.natAdd 3 j) = 0) :
    M.det = 12 := by
  let e : (Fin 3 ⊕ Fin 2) ≃ Fin 5 := finSumFinEquiv
  have hM : M.submatrix e e = fromBlocks (M.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)) 0 0
      (M.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)) := by
    ext (i | i) (j | j)
    · rfl
    · exact hcross i j
    · rw [submatrix_apply, hsym]; exact hcross j i
    · rfl
  rw [← det_submatrix_equiv_self e M, hM, det_fromBlocks_zero₁₂]
  have hd1 : (M.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)).det = 4 := by
    apply det_K_three_path
    · intro i j; exact hsym _ _
    · intro i; exact hd _
    · simpa [e, finSumFinEquiv] using h01
    · simpa [e, finSumFinEquiv] using h02
    · simpa [e, finSumFinEquiv] using h12
  have hd2 : (M.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det = 3 := by
    apply det_K_two
    · intro i; exact hd _
    · simpa [e, finSumFinEquiv] using h34
    · simpa [e, finSumFinEquiv, hsym] using h34
  rw [hd1, hd2]; norm_num

private lemma det_K_six_disj (M : Matrix (Fin 6) (Fin 6) ℝ)
    (hsym : ∀ i j, M i j = M j i) (hd : ∀ i, M i i = 2)
    (h01 : M 0 1 = 1) (h23 : M 2 3 = 1) (h45 : M 4 5 = 1)
    (hzero : ∀ i j : Fin 6, i ≠ j →
      ¬ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
         (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4)) → M i j = 0) :
    M.det = 27 := by
  let e : (Fin 4 ⊕ Fin 2) ≃ Fin 6 := finSumFinEquiv
  have hM : M.submatrix e e = fromBlocks (M.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)) 0 0
      (M.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)) := by
    ext (i | i) (j | j)
    · rfl
    · fin_cases i <;> fin_cases j <;>
        exact hzero _ _ (by decide) (by decide)
    · fin_cases i <;> fin_cases j <;>
        exact hzero _ _ (by decide) (by decide)
    · rfl
  rw [← det_submatrix_equiv_self e M, hM, det_fromBlocks_zero₁₂]
  have hd1 : (M.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)).det = 9 := by
    apply det_K_four_disj
    · intro i j; exact hsym _ _
    · intro i; exact hd _
    · simpa [e, finSumFinEquiv] using h01
    · simpa [e, finSumFinEquiv] using h23
    · exact hzero 0 2 (by decide) (by decide)
    · exact hzero 0 3 (by decide) (by decide)
    · exact hzero 1 2 (by decide) (by decide)
    · exact hzero 1 3 (by decide) (by decide)
  have hd2 : (M.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det = 3 := by
    apply det_K_two
    · intro i; exact hd _
    · simpa [e, finSumFinEquiv] using h45
    · simpa [e, finSumFinEquiv, hsym] using h45
  rw [hd1, hd2]; norm_num

-- Graph-theoretic block bound on K.det when q = 0 and p <= 4.
private lemma det_K_le_of_edges (K : Matrix (Fin 7) (Fin 7) ℝ) (E : Matrix (Fin 7) (Fin 7) ℤ)
    (hK : K.PosDef) (hEsym : ∀ i j, E i j = E j i) (hEdiag : ∀ i, E i i = 0)
    (hE01 : ∀ i j, E i j = 0 ∨ E i j = 1)
    (hKE : ∀ i j, K i j = (if i = j then 2 else 0) + (E i j : ℝ)) :
    let U := (Finset.univ : Finset (Fin 7 × Fin 7)).filter (fun e => e.1 < e.2)
    let P := U.filter (fun e => E e.1 e.2 = 1)
    (P.card = 0 → K.det ≤ 128) ∧
    (P.card = 1 → K.det ≤ 96) ∧
    (P.card = 2 → K.det ≤ 72) ∧
    (P.card = 3 → K.det ≤ 64) ∧
    (P.card = 4 → K.det ≤ 48) := by
  intro U P
  have hdiag : ∀ i, K i i = 2 := by intro i; simp [hKE, hEdiag]
  have hKsym : ∀ i j, K i j = K j i := by
    intro i j
    by_cases h : i = j
    · subst h; rfl
    · simp [hKE, h, Ne.symm h, hEsym]
  have hKoff : ∀ i j, i ≠ j → K i j = (E i j : ℝ) := by
    intro i j h; simp [hKE, h]
  have hKbin : ∀ i j, i ≠ j → K i j = 0 ∨ K i j = 1 := by
    intro i j h
    rw [hKoff i j h]
    rcases hE01 i j with he | he <;> simp [he]
  have hmemP : ∀ {x y : Fin 7}, x ≠ y → E x y = 1 →
      (if x < y then (x, y) else (y, x)) ∈ P := by
    intro x y hxy hE
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · simp [P, U, hlt, hE]
    · have hnot : ¬ x < y := not_lt_of_gt hgt
      simp [P, U, hnot, hgt, hEsym y x, hE]
  have hpath3 : ∀ (a b c : Fin 7), a ≠ b → a ≠ c → b ≠ c →
      E a b = 1 → E a c = 1 → K.det ≤ 64 := by
    intro a b c hab hac hbc h1 h2
    let f : Fin 3 → Fin 7 := ![a, b, c]
    have hf : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [f]
    have hb := schur_trace_det_le (k := 3) (by decide) K hK hdiag f hf
    have hd : (K.submatrix f f).det = 4 := by
      apply det_K_three_path
      · intro i j; exact hKsym _ _
      · intro i; exact hdiag _
      · simp [f, hKoff a b hab, h1]
      · simp [f, hKoff a c hac, h2]
      · exact hKbin b c hbc
    rw [hd] at hb
    norm_num at hb
    exact hb
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- p = 0
    intro _
    have hb := schur_trace_det_le (k := 0) (by decide) K hK hdiag Fin.elim0 (fun i => i.elim0)
    simp only [det_fin_zero, one_mul] at hb
    norm_num at hb
    exact hb
  · -- p = 1
    intro hp1
    obtain ⟨⟨u, v⟩, huv⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
    simp only [P, U, Finset.mem_filter, Finset.mem_univ, true_and] at huv
    have huv_ne : u ≠ v := ne_of_lt huv.1
    let f : Fin 2 → Fin 7 := ![u, v]
    have hf : Function.Injective f := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [f]
    have hb := schur_trace_det_le (k := 2) (by decide) K hK hdiag f hf
    have hd : (K.submatrix f f).det = 3 := by
      apply det_K_two
      · intro i; exact hdiag _
      · simp [f, hKoff u v huv_ne, huv.2]
      · simp [f, hKoff v u huv_ne.symm, hEsym v u, huv.2]
    rw [hd] at hb
    norm_num at hb
    exact hb
  · -- p = 2
    intro hp2
    obtain ⟨e1, e2, hne12, hPeq⟩ := Finset.card_eq_two.mp hp2
    have he1 : e1 ∈ P := by rw [hPeq]; simp
    have he2 : e2 ∈ P := by rw [hPeq]; simp
    rcases e1 with ⟨u, v⟩
    rcases e2 with ⟨x, y⟩
    simp only [P, U, Finset.mem_filter, Finset.mem_univ, true_and] at he1 he2
    have huv : u ≠ v := ne_of_lt he1.1
    have hxy : x ≠ y := ne_of_lt he2.1
    by_cases hux : u = x
    · subst hux
      have hvy : v ≠ y := fun h => hne12 (by subst h; rfl)
      exact (hpath3 u v y huv hxy hvy he1.2 he2.2).trans (by norm_num)
    · by_cases huy : u = y
      · subst huy
        have hvx : v ≠ x := fun h => by omega
        exact (hpath3 u v x huv hxy.symm hvx he1.2 (by rw [hEsym]; exact he2.2)).trans (by norm_num)
      · by_cases hvx : v = x
        · subst hvx
          exact (hpath3 v u y huv.symm hxy huy (by rw [hEsym]; exact he1.2) he2.2).trans (by norm_num)
        · by_cases hvy : v = y
          · subst hvy
            exact (hpath3 v u x huv.symm hxy.symm hux (by rw [hEsym]; exact he1.2)
              (by rw [hEsym]; exact he2.2)).trans (by norm_num)
          · -- Disjoint pair of edges
            let f : Fin 4 → Fin 7 := ![u, v, x, y]
            have hf : Function.Injective f := by
              intro i j hij
              fin_cases i <;> fin_cases j <;> simp_all [f]
            have hno : ∀ a b : Fin 7, a ∈ ({u, v} : Set (Fin 7)) → b ∈ ({x, y} : Set (Fin 7)) →
                E a b = 0 := by
              intro a b ha hb
              rcases hE01 a b with h0 | h1
              · exact h0
              · exfalso
                have hab : a ≠ b := by
                  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> assumption
                have hmem := hmemP hab h1
                rw [hPeq] at hmem
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                split_ifs at hmem with hlt
                · rcases hmem with h | h
                  · have := congrArg Prod.snd h
                    rcases hb with rfl | rfl <;> simp_all
                  · have := congrArg Prod.fst h
                    rcases ha with rfl | rfl <;> simp_all
                · rcases hmem with h | h
                  · have := congrArg Prod.fst h
                    rcases hb with rfl | rfl <;> simp_all
                  · have := congrArg Prod.snd h
                    rcases ha with rfl | rfl <;> simp_all
            have hb := schur_trace_det_le (k := 4) (by decide) K hK hdiag f hf
            have hd : (K.submatrix f f).det = 9 := by
              apply det_K_four_disj
              · intro i j; exact hKsym _ _
              · intro i; exact hdiag _
              · simp [f, hKoff u v huv, he1.2]
              · simp [f, hKoff x y hxy, he2.2]
              · simp [f, hKoff u x hux, hno u x (Or.inl rfl) (Or.inl rfl)]
              · simp [f, hKoff u y huy, hno u y (Or.inl rfl) (Or.inr rfl)]
              · simp [f, hKoff v x hvx, hno v x (Or.inr rfl) (Or.inl rfl)]
              · simp [f, hKoff v y hvy, hno v y (Or.inr rfl) (Or.inr rfl)]
            rw [hd] at hb
            norm_num at hb
            exact hb
  · -- p = 3
    intro hp3
    obtain ⟨e1, e2, e3, h12, h13, h23, hPeq⟩ := Finset.card_eq_three.mp hp3
    have he1 : e1 ∈ P := by rw [hPeq]; simp
    have he2 : e2 ∈ P := by rw [hPeq]; simp
    have he3 : e3 ∈ P := by rw [hPeq]; simp
    rcases e1 with ⟨u1, v1⟩
    rcases e2 with ⟨u2, v2⟩
    rcases e3 with ⟨u3, v3⟩
    simp only [P, U, Finset.mem_filter, Finset.mem_univ, true_and] at he1 he2 he3
    by_cases hshare : ∃ a b c : Fin 7, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ E a b = 1 ∧ E a c = 1
    · obtain ⟨a, b, c, hab, hac, hbc, h1, h2⟩ := hshare
      exact hpath3 a b c hab hac hbc h1 h2
    · -- Pairwise disjoint 3-matching
      have hpair_disj : ∀ (a b c d : Fin 7), a < b → c < d → (a, b) ≠ (c, d) →
          E a b = 1 → E c d = 1 → a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
        intro a b c d hab hcd hne hE1 hE2
        refine ⟨?_, ?_, ?_, ?_⟩
        · rintro rfl
          exact hshare ⟨a, b, d, ne_of_lt hab, ne_of_lt hcd, fun h => hne (by subst h; rfl), hE1, hE2⟩
        · rintro rfl
          exact hshare ⟨a, b, c, ne_of_lt hab, (ne_of_lt hcd).symm, by omega, hE1, by rw [hEsym]; exact hE2⟩
        · rintro rfl
          exact hshare ⟨b, a, d, (ne_of_lt hab).symm, ne_of_lt hcd, by omega, by rw [hEsym]; exact hE1, hE2⟩
        · rintro rfl
          exact hshare ⟨b, a, c, (ne_of_lt hab).symm, (ne_of_lt hcd).symm,
            fun h => hne (by subst h; rfl), by rw [hEsym]; exact hE1, by rw [hEsym]; exact hE2⟩
      obtain ⟨h12a, h12b, h12c, h12d⟩ := hpair_disj _ _ _ _ he1.1 he2.1 h12 he1.2 he2.2
      obtain ⟨h13a, h13b, h13c, h13d⟩ := hpair_disj _ _ _ _ he1.1 he3.1 h13 he1.2 he3.2
      obtain ⟨h23a, h23b, h23c, h23d⟩ := hpair_disj _ _ _ _ he2.1 he3.1 h23 he2.2 he3.2
      have h1 : u1 ≠ v1 := ne_of_lt he1.1
      have h2 : u2 ≠ v2 := ne_of_lt he2.1
      have h3 : u3 ≠ v3 := ne_of_lt he3.1
      let f : Fin 6 → Fin 7 := fun i =>
        match i with | 0 => u1 | 1 => v1 | 2 => u2 | 3 => v2 | 4 => u3 | 5 => v3
      have hf : Function.Injective f := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> dsimp only [f] at hij
        all_goals first
          | rfl
          | exact (h1 hij).elim | exact (h1 hij.symm).elim
          | exact (h2 hij).elim | exact (h2 hij.symm).elim
          | exact (h3 hij).elim | exact (h3 hij.symm).elim
          | exact (h12a hij).elim | exact (h12a hij.symm).elim
          | exact (h12b hij).elim | exact (h12b hij.symm).elim
          | exact (h12c hij).elim | exact (h12c hij.symm).elim
          | exact (h12d hij).elim | exact (h12d hij.symm).elim
          | exact (h13a hij).elim | exact (h13a hij.symm).elim
          | exact (h13b hij).elim | exact (h13b hij.symm).elim
          | exact (h13c hij).elim | exact (h13c hij.symm).elim
          | exact (h13d hij).elim | exact (h13d hij.symm).elim
          | exact (h23a hij).elim | exact (h23a hij.symm).elim
          | exact (h23b hij).elim | exact (h23b hij.symm).elim
          | exact (h23c hij).elim | exact (h23c hij.symm).elim
          | exact (h23d hij).elim | exact (h23d hij.symm).elim
      have hb := schur_trace_det_le (k := 6) (by decide) K hK hdiag f hf
      have hd : (K.submatrix f f).det = 27 := by
        apply det_K_six_disj
        · intro i j; exact hKsym _ _
        · intro i; exact hdiag _
        · simp [f, hKoff u1 v1 h1, he1.2]
        · simp [f, hKoff u2 v2 h2, he2.2]
        · simp [f, hKoff u3 v3 h3, he3.2]
        · intro i j hij hnot
          have hfne : f i ≠ f j := fun h => hij (hf h)
          rw [submatrix_apply, hKoff _ _ hfne]
          rcases hE01 (f i) (f j) with h0 | h1'
          · simp [h0]
          · exfalso
            have hmem := hmemP hfne h1'
            rw [hPeq] at hmem
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            have hpair_eq : (f i = f 0 ∧ f j = f 1) ∨ (f i = f 1 ∧ f j = f 0) ∨
                (f i = f 2 ∧ f j = f 3) ∨ (f i = f 3 ∧ f j = f 2) ∨
                (f i = f 4 ∧ f j = f 5) ∨ (f i = f 5 ∧ f j = f 4) := by
              split_ifs at hmem with hlt
              · rcases hmem with h | h | h
                · exact Or.inl ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
                · exact Or.inr (Or.inr (Or.inl ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩))))
              · rcases hmem with h | h | h
                · exact Or.inr (Or.inl ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩)
                · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩))))
            apply hnot
            rcases hpair_eq with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
            · exact Or.inl ⟨hf ha, hf hb⟩
            · exact Or.inr (Or.inl ⟨hf ha, hf hb⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨hf ha, hf hb⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hf ha, hf hb⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf ha, hf hb⟩))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hf ha, hf hb⟩))))
      rw [hd] at hb
      norm_num at hb
      linarith
  · -- p = 4
    intro hp4
    -- Pigeonhole: 4 edges in Fin 7 must have two sharing a vertex.
    have hshare : ∃ a b c : Fin 7, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ E a b = 1 ∧ E a c = 1 := by
      by_contra hno
      have hdisj : ∀ e1 ∈ P, ∀ e2 ∈ P, e1 ≠ e2 →
          Disjoint ({e1.1, e1.2} : Finset (Fin 7)) {e2.1, e2.2} := by
        intro e1 he1 e2 he2 hne
        simp only [P, U, Finset.mem_filter, Finset.mem_univ, true_and] at he1 he2
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
        rcases e1 with ⟨a, b⟩
        rcases e2 with ⟨c, d⟩
        dsimp only at hx1 hx2 he1 he2
        rcases hx1 with hxa | hxb <;> rcases hx2 with hxc | hxd
        · have hac : a = c := hxa.symm.trans hxc
          subst hac
          exact hno ⟨a, b, d, ne_of_lt he1.1, ne_of_lt he2.1, fun h => hne (by subst h; rfl), he1.2, he2.2⟩
        · have had : a = d := hxa.symm.trans hxd
          subst had
          exact hno ⟨a, b, c, ne_of_lt he1.1, (ne_of_lt he2.1).symm, by omega, he1.2, by rw [hEsym]; exact he2.2⟩
        · have hbc : b = c := hxb.symm.trans hxc
          subst hbc
          exact hno ⟨b, a, d, (ne_of_lt he1.1).symm, ne_of_lt he2.1, by omega, by rw [hEsym]; exact he1.2, he2.2⟩
        · have hbd : b = d := hxb.symm.trans hxd
          subst hbd
          exact hno ⟨b, a, c, (ne_of_lt he1.1).symm, (ne_of_lt he2.1).symm,
            fun h => hne (by subst h; rfl), by rw [hEsym]; exact he1.2, by rw [hEsym]; exact he2.2⟩
      have hcard_union : (P.biUnion (fun e => ({e.1, e.2} : Finset (Fin 7)))).card = 8 := by
        rw [Finset.card_biUnion (fun e1 he1 e2 he2 hne => hdisj e1 he1 e2 he2 hne)]
        have h2 : ∀ e ∈ P, ({e.1, e.2} : Finset (Fin 7)).card = 2 := by
          intro e he
          simp only [P, U, Finset.mem_filter, Finset.mem_univ, true_and] at he
          exact Finset.card_pair (ne_of_lt he.1)
        rw [Finset.sum_congr rfl h2, Finset.sum_const, hp4]; norm_num
      have hle7 : (P.biUnion (fun e => ({e.1, e.2} : Finset (Fin 7)))).card ≤ 7 := by
        simpa using Finset.card_le_univ (P.biUnion (fun e => ({e.1, e.2} : Finset (Fin 7))))
      omega
    obtain ⟨a, b, c, hab, hac, hbc, hEab, hEac⟩ := hshare
    by_cases hconn : ∃ w : Fin 7, w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ (E a w = 1 ∨ E b w = 1 ∨ E c w = 1)
    · -- Connected 4-vertex subgraph -> det <= 5 * 2^3 = 40 <= 48
      obtain ⟨w, hwa, hwb, hwc, hwE⟩ := hconn
      let f : Fin 4 → Fin 7 := fun i =>
        match i with | 0 => a | 1 => b | 2 => c | 3 => w
      have hf : Function.Injective f := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> dsimp only [f] at hij
        all_goals first
          | rfl
          | exact (hab hij).elim | exact (hab hij.symm).elim
          | exact (hac hij).elim | exact (hac hij.symm).elim
          | exact (hbc hij).elim | exact (hbc hij.symm).elim
          | exact (hwa hij).elim | exact (hwa hij.symm).elim
          | exact (hwb hij).elim | exact (hwb hij.symm).elim
          | exact (hwc hij).elim | exact (hwc hij.symm).elim
      have hb := schur_trace_det_le (k := 4) (by decide) K hK hdiag f hf
      have hd : (K.submatrix f f).det ≤ 5 := by
        apply det_K_four_conn
        · intro i j; exact hKsym _ _
        · intro i; exact hdiag _
        · intro i j hij; exact hKbin (f i) (f j) (fun h => hij (hf h))
        · simp [f, hKoff a b hab, hEab]
        · simp [f, hKoff a c hac, hEac]
        · rcases hwE with h | h | h
          · left; simp [f, hKoff a w hwa.symm, h]
          · right; left; simp [f, hKoff b w hwb.symm, h]
          · right; right; simp [f, hKoff c w hwc.symm, h]
      have h40 : (K.submatrix f f).det * (2 : ℝ) ^ (7 - 4) ≤ 5 * (2 : ℝ) ^ (7 - 4) :=
        mul_le_mul_of_nonneg_right hd (by positivity)
      norm_num at hb h40
      linarith
    · -- Isolated 3-vertex component {a, b, c}; at least one edge lies completely outside it.
      push Not at hconn
      let T : Finset (Fin 7) := {a, b, c}
      have hP_in_T : (P.filter (fun e => e.1 ∈ T ∧ e.2 ∈ T)).card ≤ 3 := by
        let S3 : Finset (Fin 7 × Fin 7) := (T ×ˢ T).filter (fun e => e.1 < e.2)
        have hsub : P.filter (fun e => e.1 ∈ T ∧ e.2 ∈ T) ⊆ S3 := by
          intro e he
          simp only [P, U, S3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at he ⊢
          exact ⟨⟨he.2.1, he.2.2⟩, he.1.1⟩
        have hS3card : S3.card ≤ 3 := by
          have hpair : ∀ x ∈ T, ∀ y ∈ T, x < y →
              (x, y) ∈ ({(min a b, max a b), (min a c, max a c), (min b c, max b c)} : Finset (Fin 7 × Fin 7)) := by
            intro x hx y hy hxy
            simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx hy
            simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
            rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
            · exact (lt_irrefl _ hxy).elim
            · left; exact ⟨(min_eq_left (le_of_lt hxy)).symm, (max_eq_right (le_of_lt hxy)).symm⟩
            · right; left; exact ⟨(min_eq_left (le_of_lt hxy)).symm, (max_eq_right (le_of_lt hxy)).symm⟩
            · left; exact ⟨(min_eq_right (le_of_lt hxy)).symm, (max_eq_left (le_of_lt hxy)).symm⟩
            · exact (lt_irrefl _ hxy).elim
            · right; right; exact ⟨(min_eq_left (le_of_lt hxy)).symm, (max_eq_right (le_of_lt hxy)).symm⟩
            · right; left; exact ⟨(min_eq_right (le_of_lt hxy)).symm, (max_eq_left (le_of_lt hxy)).symm⟩
            · right; right; exact ⟨(min_eq_right (le_of_lt hxy)).symm, (max_eq_left (le_of_lt hxy)).symm⟩
            · exact (lt_irrefl _ hxy).elim
          have hsub3 : S3 ⊆ {(min a b, max a b), (min a c, max a c), (min b c, max b c)} := by
            intro e he
            simp only [S3, Finset.mem_filter, Finset.mem_product] at he
            exact hpair e.1 he.1.1 e.2 he.1.2 he.2
          exact (Finset.card_le_card hsub3).trans (by
            exact (Finset.card_insert_le _ _).trans (by
              have := Finset.card_insert_le (min a c, max a c) {(min b c, max b c)}
              simp at this ⊢; omega))
        exact (Finset.card_le_card hsub).trans hS3card
      have hex_out : ∃ e ∈ P, ¬ (e.1 ∈ T ∧ e.2 ∈ T) := by
        by_contra hall
        push Not at hall
        have heq : P.filter (fun e => e.1 ∈ T ∧ e.2 ∈ T) = P :=
          Finset.filter_true_of_mem hall
        rw [heq, hp4] at hP_in_T
        omega
      obtain ⟨⟨x, y⟩, hxyP, hxy_out⟩ := hex_out
      simp only [P, U, Finset.mem_filter, Finset.mem_univ, true_and] at hxyP
      have hxy_ne : x ≠ y := ne_of_lt hxyP.1
      have hnotT : ∀ z : Fin 7, z ∉ T → E a z = 0 ∧ E b z = 0 ∧ E c z = 0 := by
        intro z hz
        simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        obtain ⟨h1, h2, h3⟩ := hconn z hz.1 hz.2.1 hz.2.2
        refine ⟨?_, ?_, ?_⟩
        · rcases hE01 a z with h | h
          · exact h
          · exact (h1 h).elim
        · rcases hE01 b z with h | h
          · exact h
          · exact (h2 h).elim
        · rcases hE01 c z with h | h
          · exact h
          · exact (h3 h).elim
      have hx_notT : x ∉ T := by
        intro hxT
        have hy_notT : y ∉ T := fun hyT => hxy_out ⟨hxT, hyT⟩
        obtain ⟨ha0, hb0, hc0⟩ := hnotT y hy_notT
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hxT
        rcases hxT with rfl | rfl | rfl <;> omega
      have hy_notT : y ∉ T := by
        intro hyT
        obtain ⟨ha0, hb0, hc0⟩ := hnotT x hx_notT
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hyT
        rcases hyT with rfl | rfl | rfl <;> rw [hEsym] at hxyP <;> omega
      have hxa : x ≠ a := fun h => hx_notT (by simp [T, h])
      have hxb : x ≠ b := fun h => hx_notT (by simp [T, h])
      have hxc : x ≠ c := fun h => hx_notT (by simp [T, h])
      have hya : y ≠ a := fun h => hy_notT (by simp [T, h])
      have hyb : y ≠ b := fun h => hy_notT (by simp [T, h])
      have hyc : y ≠ c := fun h => hy_notT (by simp [T, h])
      let f : Fin 5 → Fin 7 := fun i =>
        match i with | 0 => a | 1 => b | 2 => c | 3 => x | 4 => y
      have hf : Function.Injective f := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> dsimp only [f] at hij
        all_goals first
          | rfl
          | exact (hab hij).elim | exact (hab hij.symm).elim
          | exact (hac hij).elim | exact (hac hij.symm).elim
          | exact (hbc hij).elim | exact (hbc hij.symm).elim
          | exact (hxa hij).elim | exact (hxa hij.symm).elim
          | exact (hxb hij).elim | exact (hxb hij.symm).elim
          | exact (hxc hij).elim | exact (hxc hij.symm).elim
          | exact (hya hij).elim | exact (hya hij.symm).elim
          | exact (hyb hij).elim | exact (hyb hij.symm).elim
          | exact (hyc hij).elim | exact (hyc hij.symm).elim
          | exact (hxy_ne hij).elim | exact (hxy_ne hij.symm).elim
      have hb := schur_trace_det_le (k := 5) (by decide) K hK hdiag f hf
      have hd : (K.submatrix f f).det = 12 := by
        apply det_K_five_block
        · intro i j; exact hKsym _ _
        · intro i; exact hdiag _
        · simp [f, hKoff a b hab, hEab]
        · simp [f, hKoff a c hac, hEac]
        · exact hKbin b c hbc
        · simp [f, hKoff x y hxy_ne, hxyP.2]
        · intro i j
          obtain ⟨hax, hbx, hcx⟩ := hnotT x hx_notT
          obtain ⟨hay, hby, hcy⟩ := hnotT y hy_notT
          fin_cases i <;> fin_cases j
          · simp [f, hKoff a x hxa.symm, hax]
          · simp [f, hKoff a y hya.symm, hay]
          · simp [f, hKoff b x hxb.symm, hbx]
          · simp [f, hKoff b y hyb.symm, hby]
          · simp [f, hKoff c x hxc.symm, hcx]
          · simp [f, hKoff c y hyc.symm, hcy]
      rw [hd] at hb
      norm_num at hb
      exact hb

-- Subcase 2a: q = 1 and p = 1 contradicts G.PosDef via explicit test vectors.
private lemma absurd_one_neg_one_pos (G : Matrix (Fin 7) (Fin 7) ℝ) (E : Matrix (Fin 7) (Fin 7) ℤ)
    (hG : G.PosDef) (hEsym : ∀ i j, E i j = E j i) (hEdiag : ∀ i, E i i = 0)
    (hEvals : ∀ i j, E i j = -1 ∨ E i j = 0 ∨ E i j = 1)
    (hGE : ∀ i j, G i j = (if i = j then (8 : ℝ) else 0) - 1 + 4 * (E i j : ℝ))
    (hp1 : (((Finset.univ : Finset (Fin 7 × Fin 7)).filter (fun e => e.1 < e.2)).filter
      (fun e => E e.1 e.2 = 1)).card = 1)
    (hq1 : (((Finset.univ : Finset (Fin 7 × Fin 7)).filter (fun e => e.1 < e.2)).filter
      (fun e => E e.1 e.2 = -1)).card = 1) :
    False := by
  let U : Finset (Fin 7 × Fin 7) := Finset.univ.filter (fun e => e.1 < e.2)
  let P : Finset (Fin 7 × Fin 7) := U.filter (fun e => E e.1 e.2 = 1)
  let Q : Finset (Fin 7 × Fin 7) := U.filter (fun e => E e.1 e.2 = -1)
  change P.card = 1 at hp1
  change Q.card = 1 at hq1
  obtain ⟨⟨x, y⟩, hPeq⟩ := Finset.card_eq_one.mp hp1
  obtain ⟨⟨u, v⟩, hQeq⟩ := Finset.card_eq_one.mp hq1
  have hxyP : (x, y) ∈ P := by rw [hPeq]; simp
  have huvQ : (u, v) ∈ Q := by rw [hQeq]; simp
  simp only [P, Q, U, Finset.mem_filter, Finset.mem_univ, true_and] at hxyP huvQ
  have huv : u ≠ v := ne_of_lt huvQ.1
  have hxy : x ≠ y := ne_of_lt hxyP.1
  have hquad : ∀ w : Fin 7 → ℝ,
      w ⬝ᵥ G.mulVec w =
        8 * (∑ i, (w i) ^ 2) - (∑ i, w i) ^ 2 + 8 * (w x * w y - w u * w v) := by
    intro w
    have hE_sum : ∑ i : Fin 7, ∑ j : Fin 7, w i * ((E i j : ℝ) * w j) =
        2 * (w x * w y - w u * w v) := by
      rw [← Fintype.sum_prod_type']
      have hE_eq : ∀ p : Fin 7 × Fin 7,
          w p.1 * ((E p.1 p.2 : ℝ) * w p.2) =
            (if p = (x, y) ∨ p = (y, x) then w x * w y
             else if p = (u, v) ∨ p = (v, u) then -(w u * w v) else 0) := by
        intro ⟨i, j⟩
        by_cases hij : i = j
        · subst hij
          have h1 : ¬ ((i, i) = (x, y) ∨ (i, i) = (y, x)) := by
            rintro (h | h)
            · exact hxy ((congrArg Prod.fst h).symm.trans (congrArg Prod.snd h))
            · exact hxy.symm ((congrArg Prod.fst h).symm.trans (congrArg Prod.snd h))
          have h2 : ¬ ((i, i) = (u, v) ∨ (i, i) = (v, u)) := by
            rintro (h | h)
            · exact huv ((congrArg Prod.fst h).symm.trans (congrArg Prod.snd h))
            · exact huv.symm ((congrArg Prod.fst h).symm.trans (congrArg Prod.snd h))
          rw [if_neg h1, if_neg h2]
          simp [hEdiag]
        · rcases hEvals i j with hm | h0 | hp
          · have hmem : (if i < j then (i, j) else (j, i)) ∈ Q := by
              rcases lt_or_gt_of_ne hij with hlt | hgt
              · simp [Q, U, hlt, hm]
              · simp [Q, U, not_lt_of_gt hgt, hgt, hEsym j i, hm]
            rw [hQeq, Finset.mem_singleton] at hmem
            have huv_ij : (i, j) = (u, v) ∨ (i, j) = (v, u) := by
              split_ifs at hmem with hlt
              · left; exact hmem
              · right; exact Prod.ext (congrArg Prod.snd hmem) (congrArg Prod.fst hmem)
            have hnot_xy : ¬ ((i, j) = (x, y) ∨ (i, j) = (y, x)) := by
              rintro (h | h)
              · rw [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; omega
              · rw [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rw [hEsym] at hm; omega
            simp only [hm, Int.cast_neg, Int.cast_one, hnot_xy, ↓reduceIte, huv_ij]
            rcases huv_ij with h | h <;> rw [Prod.mk.injEq] at h <;> rcases h with ⟨rfl, rfl⟩ <;> ring
          · have hnot_xy : ¬ ((i, j) = (x, y) ∨ (i, j) = (y, x)) := by
              rintro (h | h)
              · rw [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; omega
              · rw [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rw [hEsym] at h0; omega
            have hnot_uv : ¬ ((i, j) = (u, v) ∨ (i, j) = (v, u)) := by
              rintro (h | h)
              · rw [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; omega
              · rw [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rw [hEsym] at h0; omega
            rw [if_neg hnot_xy, if_neg hnot_uv]
            simp [h0]
          · have hmem : (if i < j then (i, j) else (j, i)) ∈ P := by
              rcases lt_or_gt_of_ne hij with hlt | hgt
              · simp [P, U, hlt, hp]
              · simp [P, U, not_lt_of_gt hgt, hgt, hEsym j i, hp]
            rw [hPeq, Finset.mem_singleton] at hmem
            have hxy_ij : (i, j) = (x, y) ∨ (i, j) = (y, x) := by
              split_ifs at hmem with hlt
              · left; exact hmem
              · right; exact Prod.ext (congrArg Prod.snd hmem) (congrArg Prod.fst hmem)
            simp only [hp, Int.cast_one, hxy_ij, ↓reduceIte]
            rcases hxy_ij with h | h <;> rw [Prod.mk.injEq] at h <;> rcases h with ⟨rfl, rfl⟩ <;> ring
      have hne_pairs : (x, y) ≠ (y, x) ∧ (u, v) ≠ (v, u) ∧
          (x, y) ≠ (u, v) ∧ (x, y) ≠ (v, u) ∧ (y, x) ≠ (u, v) ∧ (y, x) ≠ (v, u) := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro h; exact hxy (congrArg Prod.fst h)
        · intro h; exact huv (congrArg Prod.fst h)
        · intro h; rw [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; omega
        · intro h; rw [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rw [hEsym] at huvQ; omega
        · intro h; rw [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rw [hEsym] at hxyP; omega
        · intro h; rw [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; omega
      have hS4 : ({(x, y), (y, x), (u, v), (v, u)} : Finset (Fin 7 × Fin 7)) ⊆ Finset.univ :=
        Finset.subset_univ _
      rw [Finset.sum_congr rfl (fun p _ => hE_eq p)]
      rw [← Finset.sum_subset hS4]
      · simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, not_or,
          hne_pairs.1, hne_pairs.2.1, hne_pairs.2.2.1, hne_pairs.2.2.2.1,
          hne_pairs.2.2.2.2.1, hne_pairs.2.2.2.2.2, not_false_eq_true, and_self,
          Finset.sum_singleton, true_or, or_true, ↓reduceIte]
        have hn1 : ¬ ((u, v) = (x, y) ∨ (u, v) = (y, x)) := by
          rintro (h | h)
          · exact hne_pairs.2.2.1 h.symm
          · exact hne_pairs.2.2.2.2.1 h.symm
        have hn2 : ¬ ((v, u) = (x, y) ∨ (v, u) = (y, x)) := by
          rintro (h | h)
          · exact hne_pairs.2.2.2.1 h.symm
          · exact hne_pairs.2.2.2.2.2 h.symm
        simp only [hn1, hn2, ↓reduceIte]
        ring
      · intro p _ hp
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
        simp [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]
    have hexpand : w ⬝ᵥ G.mulVec w =
        8 * (∑ i, (w i) ^ 2) - (∑ i, w i) ^ 2 +
        4 * (∑ i : Fin 7, ∑ j : Fin 7, w i * ((E i j : ℝ) * w j)) := by
      simp only [dotProduct, mulVec, hGE]
      have h1 : ∀ i : Fin 7,
          w i * ∑ j : Fin 7, ((if i = j then (8 : ℝ) else 0) - 1 + 4 * (E i j : ℝ)) * w j =
            8 * (w i) ^ 2 - w i * (∑ j : Fin 7, w j) +
            4 * (∑ j : Fin 7, w i * ((E i j : ℝ) * w j)) := by
        intro i
        have hsum_split :
            ∑ j : Fin 7, ((if i = j then (8 : ℝ) else 0) - 1 + 4 * (E i j : ℝ)) * w j =
              8 * w i - (∑ j : Fin 7, w j) + 4 * (∑ j : Fin 7, (E i j : ℝ) * w j) := by
          have : ∀ j : Fin 7, ((if i = j then (8 : ℝ) else 0) - 1 + 4 * (E i j : ℝ)) * w j =
              (if i = j then 8 * w j else 0) - w j + 4 * ((E i j : ℝ) * w j) := by
            intro j; split_ifs <;> ring
          simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        have hms : w i * (∑ j : Fin 7, (E i j : ℝ) * w j) =
            ∑ j : Fin 7, w i * ((E i j : ℝ) * w j) := Finset.mul_sum _ _ _
        rw [hsum_split]
        linarith [hms]
      simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, sq]
    rw [hexpand, hE_sum]
    ring
  -- Helper for adjacent case: shared vertex a, other -1 vertex b, other +1 vertex c.
  have hadj : ∀ (a b c : Fin 7), a ≠ b → a ≠ c → b ≠ c →
      ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) →
      ((a = x ∧ c = y) ∨ (a = y ∧ c = x)) → False := by
    intro a b c hab hac hbc huv_eq hxy_eq
    let w : Fin 7 → ℝ := fun i => if i = a ∨ i = b then 2 else if i = c then 0 else 1
    have hw_ne : w ≠ 0 := by
      intro h; have := congrFun h a; simp [w] at this
    have hpos : 0 < w ⬝ᵥ G.mulVec w := by simpa [star_trivial] using hG.dotProduct_mulVec_pos hw_ne
    have hsum1 : ∑ i : Fin 7, w i = 8 := by
      have hsub : ({a, b, c} : Finset (Fin 7)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_sdiff hsub]
      have hrest : ∑ i ∈ Finset.univ \ {a, b, c}, w i = 4 := by
        have h1 : ∀ i ∈ Finset.univ \ {a, b, c}, w i = 1 := by
          intro i hi
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
            true_and, not_or] at hi
          simp [w, hi.1, hi.2.1, hi.2.2]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_sdiff_of_subset hsub,
          Finset.card_univ, Fintype.card_fin]
        have h3 : ({a, b, c} : Finset (Fin 7)).card = 3 := by
          simp [Finset.card_insert_of_notMem, hab, hac, hbc]
        rw [h3]; norm_num
      rw [hrest, Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
        Finset.sum_singleton]
      simp [w, hac.symm, hbc.symm]
      norm_num
    have hsum2 : ∑ i : Fin 7, (w i) ^ 2 = 12 := by
      have hsub : ({a, b, c} : Finset (Fin 7)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_sdiff hsub]
      have hrest : ∑ i ∈ Finset.univ \ {a, b, c}, (w i) ^ 2 = 4 := by
        have h1 : ∀ i ∈ Finset.univ \ {a, b, c}, (w i) ^ 2 = 1 := by
          intro i hi
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
            true_and, not_or] at hi
          simp [w, hi.1, hi.2.1, hi.2.2]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_sdiff_of_subset hsub,
          Finset.card_univ, Fintype.card_fin]
        have h3 : ({a, b, c} : Finset (Fin 7)).card = 3 := by
          simp [Finset.card_insert_of_notMem, hab, hac, hbc]
        rw [h3]; norm_num
      rw [hrest, Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
        Finset.sum_singleton]
      simp [w, hac.symm, hbc.symm]
      norm_num
    have hwuv : w u * w v = 4 := by
      rcases huv_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [w] <;> norm_num
    have hwxy : w x * w y = 0 := by
      rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [w, hac.symm, hbc.symm]
    rw [hquad w, hsum1, hsum2, hwuv, hwxy] at hpos
    norm_num at hpos
  by_cases hux : u = x
  · subst hux
    have hvy : v ≠ y := fun h => by subst h; omega
    exact hadj u v y huv hxy hvy (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
  · by_cases huy : u = y
    · subst huy
      have hvx : v ≠ x := fun h => by omega
      exact hadj u v x huv hxy.symm hvx (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
    · by_cases hvx : v = x
      · subst hvx
        exact hadj v u y huv.symm hxy huy (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
      · by_cases hvy : v = y
        · subst hvy
          exact hadj v u x huv.symm hxy.symm hux (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
        · -- Disjoint case: w = [3,3,1,1,2,2,2] gives w^T G w = -4 <= 0.
          let w : Fin 7 → ℝ := fun i =>
            if i = u ∨ i = v then 3 else if i = x ∨ i = y then 1 else 2
          have hw_ne : w ≠ 0 := by
            intro h; have := congrFun h u; simp [w] at this
          have hpos : 0 < w ⬝ᵥ G.mulVec w := by simpa [star_trivial] using hG.dotProduct_mulVec_pos hw_ne
          have hS4card : ({u, v, x, y} : Finset (Fin 7)).card = 4 := by
            simp [Finset.card_insert_of_notMem, huv, hux, huy, hvx, hvy, hxy]
          have hsub : ({u, v, x, y} : Finset (Fin 7)) ⊆ Finset.univ := Finset.subset_univ _
          have hsum1 : ∑ i : Fin 7, w i = 14 := by
            rw [← Finset.sum_sdiff hsub]
            have hrest : ∑ i ∈ Finset.univ \ {u, v, x, y}, w i = 6 := by
              have h1 : ∀ i ∈ Finset.univ \ {u, v, x, y}, w i = 2 := by
                intro i hi
                simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
                  Finset.mem_singleton, true_and, not_or] at hi
                simp [w, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2]
              rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_sdiff_of_subset hsub,
                Finset.card_univ, Fintype.card_fin, hS4card]
              norm_num
            rw [hrest, Finset.sum_insert (by simp [huv, hux, huy]),
              Finset.sum_insert (by simp [hvx, hvy]), Finset.sum_insert (by simp [hxy]),
              Finset.sum_singleton]
            simp [w, Ne.symm hux, Ne.symm hvx, Ne.symm huy, Ne.symm hvy]
            norm_num
          have hsum2 : ∑ i : Fin 7, (w i) ^ 2 = 32 := by
            rw [← Finset.sum_sdiff hsub]
            have hrest : ∑ i ∈ Finset.univ \ {u, v, x, y}, (w i) ^ 2 = 12 := by
              have h1 : ∀ i ∈ Finset.univ \ {u, v, x, y}, (w i) ^ 2 = 4 := by
                intro i hi
                simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
                  Finset.mem_singleton, true_and, not_or] at hi
                simp [w, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2]; norm_num
              rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_sdiff_of_subset hsub,
                Finset.card_univ, Fintype.card_fin, hS4card]
              norm_num
            rw [hrest, Finset.sum_insert (by simp [huv, hux, huy]),
              Finset.sum_insert (by simp [hvx, hvy]), Finset.sum_insert (by simp [hxy]),
              Finset.sum_singleton]
            simp [w, Ne.symm hux, Ne.symm hvx, Ne.symm huy, Ne.symm hvy]
            norm_num
          have hwuv : w u * w v = 9 := by simp [w]; norm_num
          have hwxy : w x * w y = 1 := by
            simp [w, Ne.symm hux, Ne.symm hvx, Ne.symm huy, Ne.symm hvy]
          rw [hquad w, hsum1, hsum2, hwuv, hwxy] at hpos
          norm_num at hpos

-- Main 7x7 {-1, 0, 1} determinant bound: M.det <= 576.
private theorem order_seven (M : Matrix (Fin 7) (Fin 7) ℤ)
    (entry : ∀ i j, M i j ∈ ({-1, 0, 1} : Set ℤ)) : M.det ≤ 576 := by
  obtain ⟨N, binary, hMN⟩ := binary_completion7 M entry
  apply hMN.trans
  by_contra! hbig
  obtain ⟨k, hk⟩ := binary_dvd7 N binary
  have h640 : 640 ≤ N.det := by omega
  have hsq409600 : (409600 : ℝ) ≤ (N.det : ℝ) ^ 2 := by
    have hr : (640 : ℝ) ≤ (N.det : ℝ) := by exact_mod_cast h640
    nlinarith
  -- Normalize row signs so every row has product +1.
  let s : Fin 7 → ℤ := fun i => ∏ j, N i j
  have hs_pm : ∀ i, s i = 1 ∨ s i = -1 := fun i => (seven_signs (N i) (binary i)).1
  let N' : Matrix (Fin 7) (Fin 7) ℤ := diagonal s * N
  have hN'_apply : ∀ i j, N' i j = s i * N i j := by
    intro i j; simp [N', diagonal_mul]
  have hN'_bin : ∀ i j, N' i j = 1 ∨ N' i j = -1 := by
    intro i j
    rw [hN'_apply]
    rcases hs_pm i with h | h <;> rcases binary i j with g | g <;> simp [h, g]
  have hN'_prod : ∀ i, ∏ j, N' i j = 1 := by
    intro i
    simp only [hN'_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    change s i ^ 7 * s i = 1
    rcases hs_pm i with h | h <;> rw [h] <;> norm_num
  have hN'_det_sq : (N'.det : ℝ) ^ 2 = (N.det : ℝ) ^ 2 := by
    have hdiag_pm : (diagonal s).det = 1 ∨ (diagonal s).det = -1 := by
      rw [det_diagonal]; exact (seven_signs s hs_pm).1
    have hdet_mul : N'.det = (diagonal s).det * N.det := det_mul _ _
    rw [hdet_mul]
    rcases hdiag_pm with h | h <;> rw [h] <;> push_cast <;> ring
  -- Form the Gram matrix G = A * A^H.
  let A : Matrix (Fin 7) (Fin 7) ℝ := N'.map (Int.cast : ℤ → ℝ)
  let G : Matrix (Fin 7) (Fin 7) ℝ := A * Aᴴ
  have hdA : A.det = (N'.det : ℝ) := by
    rw [show A = (Int.castRingHom ℝ).mapMatrix N' from rfl, ← RingHom.map_det]; rfl
  have hdG : G.det = (N.det : ℝ) ^ 2 := by
    rw [← hN'_det_sq]
    simp [G, det_mul, hdA, sq]
  have hG_ge : (409600 : ℝ) ≤ G.det := by rw [hdG]; exact hsq409600
  have hG : G.PosDef := (posSemidef_self_mul_conjTranspose A).posDef_iff_det_ne_zero.mpr (by
    change G.det ≠ 0; linarith)
  have hgram : ∀ i j, G i j = ((∑ l, N' i l * N' j l : ℤ) : ℝ) := by
    intro i j; simp [G, A, mul_apply]
  have hGdiag : ∀ i, G i i = 7 := by
    intro i
    rw [hgram]
    have h1 : ∀ l, N' i l * N' i l = 1 := by
      intro l; rcases hN'_bin i l with h | h <;> simp [h]
    simp [h1]
  have hGsym : ∀ i j, G i j = G j i := by
    intro i j
    rw [hgram, hgram]
    congr 1; apply Finset.sum_congr rfl; intro l _; ring
  have hGoff_int : ∀ i j, i ≠ j →
      (∑ l, N' i l * N' j l) = -5 ∨ (∑ l, N' i l * N' j l) = -1 ∨ (∑ l, N' i l * N' j l) = 3 := by
    intro i j hij
    let f : Fin 7 → ℤ := fun l => N' i l * N' j l
    have hf : ∀ l, f l = 1 ∨ f l = -1 := by
      intro l; rcases hN'_bin i l with h | h <;> rcases hN'_bin j l with g | g <;> simp [f, h, g]
    have hfprod : ∏ l, f l = 1 := by
      simp only [f, Finset.prod_mul_distrib, hN'_prod, mul_one]
    have hvals := (seven_signs f hf).2 hfprod
    rcases hvals with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exfalso
      let v : Fin 7 → ℝ := Pi.single i 1 - Pi.single j 1
      have hv_ne : v ≠ 0 := by
        intro hv
        have := congrFun hv i
        simp [v, hij] at this
      have hpos : 0 < v ⬝ᵥ G.mulVec v := by simpa [star_trivial] using hG.dotProduct_mulVec_pos hv_ne
      have hGij : G i j = 7 := by rw [hgram]; exact_mod_cast h
      have hGji : G j i = 7 := by rw [hGsym]; exact hGij
      have hzero : v ⬝ᵥ G.mulVec v = G i i - G i j - G j i + G j j := by
        simp only [v, dotProduct, mulVec, Pi.sub_apply, Pi.single_apply]
        simp [Finset.sum_sub_distrib, sub_mul, mul_sub]
        ring
      rw [hzero, hGdiag i, hGdiag j, hGij, hGji] at hpos
      norm_num at hpos
  -- Define integer off-diagonal matrix E in {-1, 0, 1} and K = 2I + E.
  let E : Matrix (Fin 7) (Fin 7) ℤ := fun i j =>
    if i = j then 0 else ((∑ l, N' i l * N' j l) + 1) / 4
  have hEdiag : ∀ i, E i i = 0 := by intro i; simp [E]
  have hEsym : ∀ i j, E i j = E j i := by
    intro i j
    by_cases h : i = j
    · subst h; rfl
    · simp only [E, h, Ne.symm h, ↓reduceIte]
      congr 2; apply Finset.sum_congr rfl; intro l _; ring
  have hEvals : ∀ i j, E i j = -1 ∨ E i j = 0 ∨ E i j = 1 := by
    intro i j
    by_cases h : i = j
    · right; left; subst h; exact hEdiag i
    · simp only [E, h, ↓reduceIte]
      rcases hGoff_int i j h with h5 | h1 | h3
      · rw [h5]; norm_num
      · rw [h1]; norm_num
      · rw [h3]; norm_num
  have hGE : ∀ i j, G i j = (if i = j then (8 : ℝ) else 0) - 1 + 4 * (E i j : ℝ) := by
    intro i j
    by_cases h : i = j
    · subst h; rw [hGdiag, hEdiag]; norm_num
    · rw [hgram]
      simp only [E, h, ↓reduceIte]
      rcases hGoff_int i j h with h5 | h1 | h3
      · rw [h5]; norm_num
      · rw [h1]; norm_num
      · rw [h3]; norm_num
  let K : Matrix (Fin 7) (Fin 7) ℝ := fun i j => (if i = j then 2 else 0) + (E i j : ℝ)
  let J : Matrix (Fin 7) (Fin 7) ℝ := fun _ _ => 1
  have hG_eq_4K : G = (4 : ℝ) • K - J := by
    ext i j
    change G i j = 4 * K i j - J i j
    simp only [hGE, K, J]
    split_ifs <;> ring
  have hK : K.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    constructor
    · ext i j
      change K j i = K i j
      simp only [K]
      by_cases h : i = j
      · subst h; rfl
      · simp [h, Ne.symm h, hEsym]
    · intro x hx
      have hGx : 0 < x ⬝ᵥ G.mulVec x := by simpa [star_trivial] using hG.dotProduct_mulVec_pos hx
      have hJx : x ⬝ᵥ J.mulVec x = (∑ i, x i) ^ 2 := by
        simp [J, dotProduct, mulVec, ← Finset.sum_mul, sq]
      have hrel : x ⬝ᵥ G.mulVec x = 4 * (x ⬝ᵥ K.mulVec x) - x ⬝ᵥ J.mulVec x := by
        rw [hG_eq_4K, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have hsq_nn : 0 ≤ (∑ i, x i) ^ 2 := sq_nonneg _
      have hKx : 0 < x ⬝ᵥ K.mulVec x := by linarith
      simpa [star_trivial] using hKx
  -- Count +1 and -1 edges in the upper triangle U.
  let U : Finset (Fin 7 × Fin 7) := Finset.univ.filter (fun e => e.1 < e.2)
  let P : Finset (Fin 7 × Fin 7) := U.filter (fun e => E e.1 e.2 = 1)
  let Q : Finset (Fin 7 × Fin 7) := U.filter (fun e => E e.1 e.2 = -1)
  let p := P.card
  let q := Q.card
  -- Helper: sum of symmetric function f over Fin 7 x Fin 7 splits into diag + 2 * upper.
  have hsplit_sym : ∀ f : Fin 7 → Fin 7 → ℝ, (∀ i j, f i j = f j i) →
      (∑ i : Fin 7, ∑ j : Fin 7, f i j) = (∑ i : Fin 7, f i i) + 2 * (∑ e ∈ U, f e.1 e.2) := by
    intro f hfsym
    rw [← Fintype.sum_prod_type']
    let D0 : Finset (Fin 7 × Fin 7) := Finset.univ.filter (fun e => e.1 = e.2)
    let L : Finset (Fin 7 × Fin 7) := Finset.univ.filter (fun e => e.2 < e.1)
    have hdisj1 : Disjoint D0 U := by
      rw [Finset.disjoint_left]; intro e h1 h2
      simp only [D0, U, Finset.mem_filter] at h1 h2; omega
    have hdisj2 : Disjoint (D0 ∪ U) L := by
      rw [Finset.disjoint_left]; intro e h1 h2
      simp only [D0, U, L, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h1 with h1 | h1 <;> omega
    have hunion : D0 ∪ U ∪ L = Finset.univ := by
      ext ⟨i, j⟩
      simp only [D0, U, L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases lt_trichotomy i j with h | h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    have hD : ∑ e ∈ D0, f e.1 e.2 = ∑ i : Fin 7, f i i := by
      refine Finset.sum_bij (fun e _ => e.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro e1 h1 e2 h2 heq
        simp only [D0, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact Prod.ext heq (h1.symm.trans (heq.trans h2))
      · intro i _; exact ⟨(i, i), by simp [D0], rfl⟩
      · intro e he
        simp only [D0, Finset.mem_filter, Finset.mem_univ, true_and] at he
        rw [he]
    have hL : ∑ e ∈ L, f e.1 e.2 = ∑ e ∈ U, f e.1 e.2 := by
      refine Finset.sum_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_ ?_
      · intro e he; simp only [L, U, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; exact he
      · intro e1 _ e2 _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro e he; exact ⟨(e.2, e.1), by simp only [L, U, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; exact he, rfl⟩
      · intro e _; exact hfsym e.1 e.2
    rw [hD, hL]; ring
  have hUcard : U.card = 21 := by decide
  have hsumE_U : ∑ e ∈ U, (E e.1 e.2 : ℝ) = (p : ℝ) - (q : ℝ) := by
    have h1 : ∀ e ∈ U, (E e.1 e.2 : ℝ) =
        (if E e.1 e.2 = 1 then (1 : ℝ) else 0) - (if E e.1 e.2 = -1 then (1 : ℝ) else 0) := by
      intro e _
      rcases hEvals e.1 e.2 with h | h | h <;> simp [h]
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  have hsumGsq_U : ∑ e ∈ U, (G e.1 e.2) ^ 2 = 21 + 8 * (p : ℝ) + 24 * (q : ℝ) := by
    have h1 : ∀ e ∈ U, (G e.1 e.2) ^ 2 =
        1 + (if E e.1 e.2 = 1 then (8 : ℝ) else 0) + (if E e.1 e.2 = -1 then (24 : ℝ) else 0) := by
      intro e he
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rw [hGE e.1 e.2, if_neg (ne_of_lt he)]
      rcases hEvals e.1 e.2 with h | h | h <;> rw [h] <;> norm_num
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_const, hUcard, nsmul_eq_mul, Finset.sum_ite, mul_zero, add_zero]
    change (21 : ℝ) * 1 + (p : ℝ) * 8 + (q : ℝ) * 24 = 21 + 8 * (p : ℝ) + 24 * (q : ℝ)
    ring
  have hsumG_all : ∑ i : Fin 7, ∑ j : Fin 7, G i j = 7 + 8 * ((p : ℝ) - (q : ℝ)) := by
    rw [hsplit_sym G hGsym]
    have h1 : ∑ i : Fin 7, G i i = 49 := by simp [hGdiag]; norm_num
    have h2 : ∑ e ∈ U, G e.1 e.2 = -21 + 4 * ((p : ℝ) - (q : ℝ)) := by
      have hterm : ∀ e ∈ U, G e.1 e.2 = -1 + 4 * (E e.1 e.2 : ℝ) := by
        intro e he
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at he
        rw [hGE e.1 e.2, if_neg (ne_of_lt he)]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, hUcard,
        ← Finset.mul_sum, hsumE_U]
      norm_num
    rw [h1, h2]; ring
  -- Since G is PosDef, 1^T G 1 > 0, so q <= p.
  have hqp : q ≤ p := by
    let ones : Fin 7 → ℝ := fun _ => 1
    have hne : ones ≠ 0 := by intro h; have := congrFun h 0; simp [ones] at this
    have hpos : 0 < ones ⬝ᵥ G.mulVec ones := by simpa [star_trivial] using hG.dotProduct_mulVec_pos hne
    have heq : ones ⬝ᵥ G.mulVec ones = ∑ i : Fin 7, ∑ j : Fin 7, G i j := by
      simp [dotProduct, mulVec, ones]
    rw [heq, hsumG_all] at hpos
    have hlt : (q : ℝ) < (p : ℝ) + 7 / 8 := by linarith
    have : (q : ℤ) ≤ (p : ℤ) := by
      by_contra h
      push Not at h
      have : (p : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast h
      linarith
    omega
  -- Split into Case 1 (p + 3*q >= 5) and Case 2 (p + 3*q <= 4).
  by_cases hcase : 5 ≤ p + 3 * q
  · -- Case 1: tr(G^2) >= 465.
    have hH := hG.isHermitian
    let ev := hH.eigenvalues
    have hev_prod : ∏ i, ev i = G.det := by
      have := hH.det_eq_prod_eigenvalues
      simpa [RCLike.ofReal_real_eq_id, id] using this.symm
    have hev_pos : ∀ i, 0 < ev i := by
      intro i
      have hnn := hG.posSemidef.eigenvalues_nonneg i
      rcases lt_or_eq_of_le hnn with hpos | hzero
      · exact hpos
      · exfalso
        have hprod0 : ∏ j, ev j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hzero.symm
        rw [hev_prod] at hprod0
        linarith
    have hev_sum : ∑ i, ev i = 49 := by
      have htr := hH.trace_eq_sum_eigenvalues
      simp only [RCLike.ofReal_real_eq_id, id] at htr
      rw [← htr]
      simp [trace, hGdiag]
      norm_num
    have hev_sq : 465 ≤ ∑ i, (ev i) ^ 2 := by
      rw [← trace_sq_eq_sum_eigenvalues_sq G hH]
      have htr_sq : (G * G).trace = ∑ i : Fin 7, ∑ j : Fin 7, (G i j) ^ 2 := by
        simp only [trace, diag_apply, mul_apply]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        rw [hGsym j i, sq]
      rw [htr_sq, hsplit_sym (fun i j => (G i j) ^ 2) (fun i j => by rw [hGsym i j])]
      have hd7 : ∑ i : Fin 7, (G i i) ^ 2 = 343 := by simp [hGdiag]; norm_num
      rw [hd7, hsumGsq_U]
      have h5 : (5 : ℝ) ≤ (p : ℝ) + 3 * (q : ℝ) := by exact_mod_cast hcase
      linarith
    by_cases hbig_ev : ∃ i, 17 ≤ ev i
    · have := det_lt_of_large_eig ev hev_pos hev_sum hbig_ev
      rw [hev_prod] at this; linarith
    · push Not at hbig_ev
      have := det_lt_of_high_tr_sq ev hev_pos hev_sum hev_sq (fun i => le_of_lt (hbig_ev i))
      rw [hev_prod] at this; linarith
  · -- Case 2: p + 3*q <= 4.
    have hq_cases : (q = 1 ∧ p = 1) ∨ (q = 0 ∧ p ≤ 4) := by omega
    rcases hq_cases with ⟨hq1, hp1⟩ | ⟨hq0, hp4⟩
    · exact absurd_one_neg_one_pos G E hG hEsym hEdiag hEvals hGE hp1 hq1
    · -- Subcase 2b: q = 0 and p <= 4.
      have hE01 : ∀ i j, E i j = 0 ∨ E i j = 1 := by
        intro i j
        rcases hEvals i j with hm | h0 | h1
        · exfalso
          have hij : i ≠ j := by rintro rfl; rw [hEdiag] at hm; omega
          have hmem : (if i < j then (i, j) else (j, i)) ∈ Q := by
            rcases lt_or_gt_of_ne hij with hlt | hgt
            · simp [Q, U, hlt, hm]
            · simp [Q, U, not_lt_of_gt hgt, hgt, hEsym j i, hm]
          have hpos : 0 < q := Finset.card_pos.mpr ⟨_, hmem⟩
          omega
        · exact Or.inl h0
        · exact Or.inr h1
      have hsumK : ∑ i : Fin 7, ∑ j : Fin 7, K i j = 14 + 2 * (p : ℝ) := by
        have hKsym : ∀ i j, K i j = K j i := by
          intro i j
          by_cases h : i = j
          · subst h; rfl
          · simp [K, h, Ne.symm h, hEsym]
        rw [hsplit_sym K hKsym]
        have h1 : ∑ i : Fin 7, K i i = 14 := by simp [K, hEdiag]; norm_num
        have h2 : ∑ e ∈ U, K e.1 e.2 = (p : ℝ) := by
          have hterm : ∀ e ∈ U, K e.1 e.2 = (E e.1 e.2 : ℝ) := by
            intro e he
            simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at he
            simp [K, ne_of_lt he]
          rw [Finset.sum_congr rfl hterm, hsumE_U, hq0]
          simp
        rw [h1, h2]
      have hmdl := det_four_mul_sub_ones K hK
      dsimp only at hmdl
      rw [← hG_eq_4K, hsumK] at hmdl
      obtain ⟨hK0, hK1, hK2, hK3, hK4⟩ := det_K_le_of_edges K E hK hEsym hEdiag hE01 (fun _ _ => rfl)
      have hp_cases : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by omega
      rcases hp_cases with hp | hp | hp | hp | hp
      · have hKd := hK0 hp
        rw [hp] at hmdl; norm_num at hmdl; linarith
      · have hKd := hK1 hp
        rw [hp] at hmdl; norm_num at hmdl; linarith
      · have hKd := hK2 hp
        rw [hp] at hmdl; norm_num at hmdl; linarith
      · have hKd := hK3 hp
        rw [hp] at hmdl; norm_num at hmdl; linarith
      · have hKd := hK4 hp
        rw [hp] at hmdl; norm_num at hmdl; linarith

end OMA.P_oeis_a034918_R1_H3_R1_H1

theorem OMA.solution : OMA.R_oeis_a034918_R1_H3_R1.H1 := by
  intro A _ entry _ _ _
  exact OMA.P_oeis_a034918_R1_H3_R1_H1.order_seven (A.submatrix Fin.rev id)
    (fun i j => entry i.rev j)

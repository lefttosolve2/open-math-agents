import OMAStatements.S_mo_470324

-- Problem: Conjectural values of some determinants involving Legendre symbols (I)
-- Upstream: formal-conjectures statements/mo-470324.lean:0 (declaration OMA.S_mo_470324.main)

open scoped BigOperators
open Polynomial Finset Matrix

namespace Chapman470324

private lemma v6 {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix α β ℂ) (B : Matrix β α ℂ) (c : ℂ) (hc : c ≠ 0) :
    c ^ Fintype.card β * (c • (1 : Matrix α α ℂ) + A * B).det =
      c ^ Fintype.card α * (c • (1 : Matrix β β ℂ) + B * A).det := by
  let hI : Invertible (c • (1 : Matrix α α ℂ)) :=
    ⟨c⁻¹ • (1 : Matrix α α ℂ),
      by rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ hc, one_smul],
      by rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩
  have h1 := @Matrix.det_fromBlocks₁₁ _ _ _ _ _ _ _ _ (c • (1 : Matrix α α ℂ)) A (-B) (1 : Matrix β β ℂ) hI
  have h2 := @Matrix.det_fromBlocks₂₂ _ _ _ _ _ _ _ _ (c • (1 : Matrix α α ℂ)) A (-B) (1 : Matrix β β ℂ) invertibleOne
  have hinv : hI.invOf = c⁻¹ • (1 : Matrix α α ℂ) := rfl
  rw [show (fromBlocks (c • (1 : Matrix α α ℂ)) A (-B) (1 : Matrix β β ℂ)).det =
      (c • (1 : Matrix α α ℂ)).det * (1 - (-B) * hI.invOf * A).det from h1] at h2
  rw [hinv] at h2
  simp only [Matrix.det_smul, Matrix.det_one, mul_one, one_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, invOf_one, Matrix.mul_neg, Matrix.neg_mul, smul_neg, sub_neg_eq_add] at h2
  have h3 : c ^ Fintype.card β * (1 + c⁻¹ • (B * A)).det = (c • (1 : Matrix β β ℂ) + B * A).det := by
    rw [← Matrix.det_smul, smul_add, smul_smul, mul_inv_cancel₀ hc, one_smul]
  calc
    c ^ Fintype.card β * (c • (1 : Matrix α α ℂ) + A * B).det
        = c ^ Fintype.card β * (c ^ Fintype.card α * (1 + c⁻¹ • (B * A)).det) := by rw [← h2]
    _ = c ^ Fintype.card α * (c ^ Fintype.card β * (1 + c⁻¹ • (B * A)).det) := by ring
    _ = c ^ Fintype.card α * (c • (1 : Matrix β β ℂ) + B * A).det := by rw [h3]

private lemma k3 {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix α β ℂ) (B : Matrix β α ℂ) :
    ((1 : Matrix α α ℂ) - A * B).det = ((1 : Matrix β β ℂ) - B * A).det := by
  have h := v6 (-A) B 1 one_ne_zero
  simpa [sub_eq_add_neg] using h

private lemma v5 {β : Type*} [Fintype β] [DecidableEq β]
    (M : Matrix (Option β) (Option β) ℂ) (c : ℂ) :
    (M + Matrix.single none none c).det = M.det + c * (M.submatrix some some).det := by
  let u : Option β → ℂ := fun j => if j = none then c else 0
  have hupd : M + Matrix.single none none c = M.updateRow none (M none + u) := by
    ext i j
    by_cases hi : i = none
    · subst hi
      by_cases hj : j = none
      · subst hj; simp [u]
      · simp [Matrix.single, u, hj, Ne.symm hj]
    · simp [Matrix.single, hi, Ne.symm hi]
  rw [hupd, Matrix.det_updateRow_add, Matrix.updateRow_eq_self]
  congr 1
  let e : Unit ⊕ β ≃ Option β :=
    { toFun := Sum.elim (fun _ => none) some
      invFun := Option.elim' (Sum.inl ()) Sum.inr
      left_inv := fun x => by cases x with | inl u => cases u; rfl | inr b => rfl
      right_inv := fun x => by cases x <;> rfl }
  rw [← Matrix.det_submatrix_equiv_self e]
  have hblk : (M.updateRow none u).submatrix e e =
      Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) => c) (0 : Matrix Unit β ℂ)
        (Matrix.of fun (i : β) (_ : Unit) => M (some i) none) (M.submatrix some some) := by
    ext x y
    cases x <;> cases y <;> simp [e, u]
  rw [hblk, Matrix.det_fromBlocks_zero₁₂]
  have tu : (Matrix.of fun (_ _ : Unit) => c).det = c := by
    simp [Matrix.det_unique]
  rw [tu]

private lemma q8 {ι : Type*} [DecidableEq ι] (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℂ) :
    (∏ a ∈ s, (X + C (f a))).coeff (s.card - 1) = ∑ a ∈ s, f a := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs not_nonempty_empty
  | insert a s ha ih =>
    by_cases hse : s.Nonempty
    · rw [prod_insert ha, sum_insert ha, card_insert_of_notMem ha, Nat.add_sub_cancel]
      have hdeg : (∏ b ∈ s, (X + C (f b))).natDegree = s.card := by
        rw [natDegree_prod_of_monic s _ (fun b _ => monic_X_add_C (f b))]
        simp
      have hmon : (∏ b ∈ s, (X + C (f b))).Monic :=
        monic_prod_of_monic s _ (fun b _ => monic_X_add_C (f b))
      have ux : (∏ b ∈ s, (X + C (f b))).coeff s.card = 1 := by
        rw [← hdeg, Polynomial.coeff_natDegree]; exact hmon.leadingCoeff
      have hpos : 0 < s.card := hse.card_pos
      have dw : ((X + C (f a)) * ∏ b ∈ s, (X + C (f b))).coeff s.card =
          (∏ b ∈ s, (X + C (f b))).coeff (s.card - 1) +
            f a * (∏ b ∈ s, (X + C (f b))).coeff s.card := by
        rw [add_mul, coeff_add, coeff_C_mul]
        have hX : (X * ∏ b ∈ s, (X + C (f b))).coeff s.card =
            (∏ b ∈ s, (X + C (f b))).coeff (s.card - 1) := by
          cases h : s.card with
          | zero => omega
          | succ k => simp [coeff_X_mul]
        rw [hX]
      rw [dw, ih hse, ux, mul_one, add_comm]
    · rw [not_nonempty_iff_eq_empty] at hse
      subst hse
      simp

private lemma z0 {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ) :
    (∏ a ∈ s, (X + C (f a))).coeff 1 = ∑ a ∈ s, ∏ b ∈ s.erase a, f b := by
  induction s using Finset.induction_on with
  | empty => simp [coeff_one]
  | insert a s ha ih =>
    rw [prod_insert ha, add_mul, coeff_add, coeff_X_mul, coeff_C_mul, ih]
    have h0 : (∏ b ∈ s, (X + C (f b))).coeff 0 = ∏ b ∈ s, f b := by
      rw [coeff_zero_eq_eval_zero, eval_prod]
      simp
    rw [h0, sum_insert ha, erase_insert ha, mul_sum]
    congr 1
    apply sum_congr rfl
    intro c hc
    have hca : c ≠ a := fun h => ha (h ▸ hc)
    rw [erase_insert_of_ne hca.symm, prod_insert (fun h => ha (mem_of_mem_erase h))]

private lemma z2 {ι : Type*} (s : Finset ι) (f : ι → ℂ) (t : ℂ) :
    (∏ a ∈ s, (X + C (f a))).eval t = ∏ a ∈ s, (t + f a) := by
  simp [eval_prod]

private lemma z3 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℂ) (v7 : Function.Injective x)
    (F : ℂ[X]) (hF : F.degree < (univ : Finset ι).card) :
    F = ∑ b : ι, C (F.eval (-x b) / ∏ c ∈ univ.erase b, (-x b + x c)) *
      ∏ c ∈ univ.erase b, (X + C (x c)) := by
  have gz : Set.InjOn (fun a => -x a) (univ : Finset ι) := by
    intro a _ b _ h
    exact v7 (neg_inj.mp h)
  have h := Lagrange.eq_interpolate gz hF
  conv_lhs => rw [h]
  rw [Lagrange.interpolate_apply]
  apply sum_congr rfl
  intro b _
  unfold Lagrange.basis Lagrange.basisDivisor
  have jw : ∏ c ∈ univ.erase b, (C (-x b - -x c)⁻¹ * (X - C (-x c))) =
      C ((∏ c ∈ univ.erase b, (-x b + x c))⁻¹) * ∏ c ∈ univ.erase b, (X + C (x c)) := by
    rw [prod_mul_distrib, ← map_prod, prod_inv_distrib]
    congr 1
    · congr 2
      apply prod_congr rfl
      intro c _
      ring
    · apply prod_congr rfl
      intro c _
      simp [sub_eq_add_neg]
  rw [jw, ← mul_assoc, ← map_mul, div_eq_mul_inv]

private lemma q9 {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (x : ι → ℂ) (v7 : Function.Injective x)
    (z4 : ∀ a, x a ≠ 0) (q4 : ∀ a b, x a + x b ≠ 0) :
    (Matrix.of fun a b => x a / (x a + x b) - 1 - x a / x b).det =
      (Matrix.of fun a b => x a / (x a + x b)).det *
        (1 - (2 * ∑ a : ι, x a) * (2 * ∑ a : ι, (x a)⁻¹)) := by
  let n := Fintype.card ι
  have vx : 0 < n := Fintype.card_pos
  let P : ℂ[X] := ∏ a : ι, (X - C (x a))
  let Q : ℂ[X] := ∏ a : ι, (X + C (x a))
  have mx : P = ∏ a : ι, (X + C (-x a)) := by
    apply prod_congr rfl; intro a _; simp [sub_eq_add_neg]
  have gu : P.Monic := monic_prod_of_monic univ _ (fun a _ => monic_X_sub_C (x a))
  have ju : Q.Monic := monic_prod_of_monic univ _ (fun a _ => monic_X_add_C (x a))
  have mu : P.natDegree = n := by
    rw [natDegree_prod_of_monic univ _ (fun a _ => monic_X_sub_C (x a))]; simp [n]
  have qx : Q.natDegree = n := by
    rw [natDegree_prod_of_monic univ _ (fun a _ => monic_X_add_C (x a))]; simp [n]
  have ey : P.coeff n = 1 := by rw [← mu, Polynomial.coeff_natDegree]; exact gu.leadingCoeff
  have ev : Q.coeff n = 1 := by rw [← qx, Polynomial.coeff_natDegree]; exact ju.leadingCoeff
  have ay (t : ℂ) : Q.eval t = ∏ a : ι, (t + x a) := z2 univ x t
  have eu (t : ℂ) : P.eval t = ∏ a : ι, (t - x a) := by simp [P, eval_prod]
  have fx (a : ι) : P.eval (x a) = 0 := by
    rw [eu]; exact prod_eq_zero (mem_univ a) (sub_self _)
  have hQ0 : Q.eval 0 = ∏ a : ι, x a := by rw [ay]; simp
  have iy : Q.eval 0 ≠ 0 := by
    rw [hQ0]; exact prod_ne_zero_iff.mpr (fun a _ => z4 a)
  have hP0 : P.eval 0 = (-1 : ℂ) ^ n * Q.eval 0 := by
    rw [eu, hQ0]
    simp only [zero_sub, ← neg_one_mul (x _), prod_mul_distrib, prod_const, card_univ, n]
  let w (F : ℂ[X]) (b : ι) : ℂ := F.eval (-x b) / ∏ c ∈ univ.erase b, (-x b + x c)
  have k9 (F : ℂ[X]) (hF : F.degree < (univ : Finset ι).card) (t : ℂ)
      (ht : ∀ b : ι, t + x b ≠ 0) :
      ∑ b : ι, w F b / (t + x b) = F.eval t / Q.eval t := by
    have hQt : Q.eval t ≠ 0 := by rw [ay]; exact prod_ne_zero_iff.mpr (fun b _ => ht b)
    rw [eq_div_iff hQt, sum_mul]
    have k2 := congrArg (Polynomial.eval t) (z3 x v7 F hF)
    rw [eval_finsetSum] at k2
    rw [k2]
    apply sum_congr rfl
    intro b _
    rw [eval_mul, eval_C, z2, z2,
      ← mul_prod_erase univ (fun c => t + x c) (mem_univ b)]
    dsimp only [w]
    field_simp [ht b]
  have hy (F : ℂ[X]) (hF : F.degree < (univ : Finset ι).card) :
      ∑ b : ι, w F b = F.coeff (n - 1) := by
    have k2 := congrArg (fun p => p.coeff (n - 1)) (z3 x v7 F hF)
    rw [finsetSum_coeff] at k2
    rw [k2]
    apply sum_congr rfl
    intro b _
    rw [coeff_C_mul]
    have hmon : (∏ c ∈ univ.erase b, (X + C (x c))).Monic :=
      monic_prod_of_monic _ _ (fun c _ => monic_X_add_C (x c))
    have hdeg : (∏ c ∈ univ.erase b, (X + C (x c))).natDegree = n - 1 := by
      rw [natDegree_prod_of_monic _ _ (fun c _ => monic_X_add_C (x c))]
      simp [card_erase_of_mem (mem_univ b), n]
    rw [← hdeg, Polynomial.coeff_natDegree, hmon.leadingCoeff, mul_one]
  let Fx : ℂ[X] := Q - P
  have bv : Fx.degree < (univ : Finset ι).card := by
    rw [card_univ]
    refine (Polynomial.degree_lt_iff_coeff_zero _ n).mpr fun k hk => ?_
    rw [coeff_sub]
    by_cases hkn : k = n
    · subst hkn
      rw [ev, ey, sub_self]
    · have hgt : n < k := Nat.lt_of_le_of_ne hk (Ne.symm hkn)
      rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega), sub_self]
  have fw : Fx.coeff (n - 1) = 2 * ∑ a : ι, x a := by
    have hQ1 : Q.coeff (n - 1) = ∑ a : ι, x a := by
      have := q8 (univ : Finset ι) univ_nonempty x
      simpa [Q, n] using this
    have hP1 : P.coeff (n - 1) = -(∑ a : ι, x a) := by
      have := q8 (univ : Finset ι) univ_nonempty (fun a => -x a)
      simpa [mx, n, sum_neg_distrib] using this
    rw [coeff_sub, hQ1, hP1]; ring
  let G1 : ℂ[X] := Q - C ((-1 : ℂ) ^ n) * P
  let F1 : ℂ[X] := G1.divX
  have rv : G1.coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero, eval_sub, eval_mul, eval_C, hP0, ← mul_assoc, ← pow_add]
    have hw : Even (n + n) := ⟨n, rfl⟩
    rw [hw.neg_one_pow, one_mul, sub_self]
  have hXF1 : X * F1 = G1 := by
    have := Polynomial.X_mul_divX_add G1
    rw [rv, map_zero, add_zero] at this
    exact this
  have bw : F1.degree < (univ : Finset ι).card := by
    rw [card_univ]
    refine (Polynomial.degree_lt_iff_coeff_zero _ n).mpr fun k hk => ?_
    rw [coeff_divX, coeff_sub, coeff_C_mul]
    rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
    ring
  have aw : F1.coeff (n - 1) = 1 - (-1 : ℂ) ^ n := by
    rw [coeff_divX, show n - 1 + 1 = n by omega, coeff_sub, coeff_C_mul, ev, ey, mul_one]
  have fv : F1.eval 0 / Q.eval 0 = 2 * ∑ a : ι, (x a)⁻¹ := by
    rw [← coeff_zero_eq_eval_zero, coeff_divX, zero_add, coeff_sub, coeff_C_mul]
    have hQ1 : Q.coeff 1 = Q.eval 0 * ∑ a : ι, (x a)⁻¹ := by
      rw [z0, hQ0, mul_sum]
      apply sum_congr rfl
      intro a _
      rw [← mul_prod_erase univ x (mem_univ a)]
      field_simp [z4 a]
    have hP1 : P.coeff 1 = -((-1 : ℂ) ^ n * Q.eval 0 * ∑ a : ι, (x a)⁻¹) := by
      rw [mx, z0, hQ0]
      have v3 (a : ι) : ∏ b ∈ univ.erase a, (-x b) = -((-1 : ℂ) ^ n * (∏ b : ι, x b) * (x a)⁻¹) := by
        simp only [← neg_one_mul (x _), prod_mul_distrib, prod_const,
          card_erase_of_mem (mem_univ a), card_univ]
        rw [← mul_prod_erase univ x (mem_univ a)]
        have hpow : (-1 : ℂ) ^ (n - 1) = -((-1 : ℂ) ^ n) := by
          cases hn : n with
          | zero => omega
          | succ k => rw [Nat.add_sub_cancel, pow_succ]; ring
        rw [hpow]
        field_simp [z4 a]
      simp_rw [v3, sum_neg_distrib, ← mul_sum]
    rw [hQ1, hP1]
    have hw : Even (n + n) := ⟨n, rfl⟩
    have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← pow_add]; exact hw.neg_one_pow
    have hnum : Q.eval 0 * ∑ a : ι, (x a)⁻¹ -
        (-1 : ℂ) ^ n * -((-1 : ℂ) ^ n * Q.eval 0 * ∑ a : ι, (x a)⁻¹) =
        Q.eval 0 * (2 * ∑ a : ι, (x a)⁻¹) := by
      linear_combination (Q.eval 0 * ∑ a : ι, (x a)⁻¹) * hsq
    rw [hnum, mul_div_cancel_left₀ _ iy]
  let H : Matrix ι ι ℂ := Matrix.of fun a b => x a / (x a + x b)
  let U : Matrix ι (Fin 2) ℂ := Matrix.of fun a j => if j = 0 then 1 else x a
  let V : Matrix (Fin 2) ι ℂ := Matrix.of fun i b => if i = 0 then 1 else (x b)⁻¹
  let Y : Matrix ι (Fin 2) ℂ := Matrix.of fun b j => if j = 0 then w F1 b else w Fx b
  have hHY : H * Y = U := by
    ext a j
    simp only [Matrix.mul_apply, H, Y, U, Matrix.of_apply]
    fin_cases j
    · simp only [Fin.zero_eta, ↓reduceIte]
      have h1 := k9 F1 bw (x a) (fun b => q4 a b)
      have h2 : ∑ b : ι, x a / (x a + x b) * w F1 b = x a * ∑ b : ι, w F1 b / (x a + x b) := by
        rw [mul_sum]; apply sum_congr rfl; intro b _; ring
      rw [h2, h1]
      have hxa : x a * F1.eval (x a) = Q.eval (x a) := by
        have := congrArg (Polynomial.eval (x a)) hXF1
        simp only [G1, eval_mul, eval_X, eval_sub, eval_C, fx, mul_zero, sub_zero] at this
        exact this
      have hQxa : Q.eval (x a) ≠ 0 := by rw [ay]; exact prod_ne_zero_iff.mpr (fun b _ => q4 a b)
      rw [mul_div_assoc', hxa, div_self hQxa]
    · simp only [Fin.mk_one, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
      have h1 := k9 Fx bv (x a) (fun b => q4 a b)
      have h2 : ∑ b : ι, x a / (x a + x b) * w Fx b = x a * ∑ b : ι, w Fx b / (x a + x b) := by
        rw [mul_sum]; apply sum_congr rfl; intro b _; ring
      rw [h2, h1]
      have hFxa : Fx.eval (x a) = Q.eval (x a) := by simp [Fx, fx]
      have hQxa : Q.eval (x a) ≠ 0 := by rw [ay]; exact prod_ne_zero_iff.mpr (fun b _ => q4 a b)
      rw [hFxa, div_self hQxa, mul_one]
  have hK : (Matrix.of fun a b => x a / (x a + x b) - 1 - x a / x b) = H * (1 - Y * V) := by
    rw [mul_sub, mul_one, ← Matrix.mul_assoc, hHY]
    ext a b
    simp only [Matrix.sub_apply, Matrix.mul_apply, H, U, V, Matrix.of_apply, Fin.sum_univ_two,
      ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, one_mul, div_eq_mul_inv]
    ring
  rw [hK, Matrix.det_mul, k3 Y V]
  congr 1
  rw [Matrix.det_fin_two]
  have uz : (V * Y) 0 0 = 1 - (-1 : ℂ) ^ n := by
    simp only [Matrix.mul_apply, V, Y, Matrix.of_apply, ↓reduceIte, one_mul]
    rw [hy F1 bw, aw]
  have qu : (V * Y) 0 1 = 2 * ∑ a : ι, x a := by
    simp only [Matrix.mul_apply, V, Y, Matrix.of_apply, ↓reduceIte, Fin.one_eq_zero_iff,
      Nat.reduceEqDiff, one_mul]
    rw [hy Fx bv, fw]
  have ru : (V * Y) 1 0 = 2 * ∑ a : ι, (x a)⁻¹ := by
    simp only [Matrix.mul_apply, V, Y, Matrix.of_apply, ↓reduceIte, Fin.one_eq_zero_iff,
      Nat.reduceEqDiff]
    have h1 := k9 F1 bw 0 (fun b => by simpa using z4 b)
    have h2 : ∑ b : ι, (x b)⁻¹ * w F1 b = ∑ b : ι, w F1 b / (0 + x b) := by
      apply sum_congr rfl; intro b _; rw [zero_add, div_eq_mul_inv, mul_comm]
    rw [h2, h1, fv]
  have sy : (V * Y) 1 1 = 1 - (-1 : ℂ) ^ n := by
    simp only [Matrix.mul_apply, V, Y, Matrix.of_apply, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
      ↓reduceIte]
    have h1 := k9 Fx bv 0 (fun b => by simpa using z4 b)
    have h2 : ∑ b : ι, (x b)⁻¹ * w Fx b = ∑ b : ι, w Fx b / (0 + x b) := by
      apply sum_congr rfl; intro b _; rw [zero_add, div_eq_mul_inv, mul_comm]
    rw [h2, h1]
    simp only [Fx, eval_sub, hP0]
    field_simp [iy]
  simp only [Matrix.sub_apply, Matrix.one_apply, ↓reduceIte, Fin.zero_eq_one_iff,
    Fin.one_eq_zero_iff, Nat.reduceEqDiff, uz, qu, ru, sy]
  have hev : Even (n + n) := ⟨n, rfl⟩
  have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← pow_add]; exact hev.neg_one_pow
  linear_combination hsq

private lemma z6 {β : Type*} [Fintype β] [DecidableEq β]
    (x : Option β → ℂ) (z4 : ∀ a, x a ≠ 0) (q4 : ∀ a b, x a + x b ≠ 0) :
    (Matrix.of fun a b : Option β => x a / (x a + x b)).det =
      (1 / 2 : ℂ) * (∏ b : β, ((x (some b) - x none) / (x (some b) + x none)) ^ 2) *
        (Matrix.of fun a b : β => x (some a) / (x (some a) + x (some b))).det := by
  let e : Unit ⊕ β ≃ Option β :=
    { toFun := Sum.elim (fun _ => none) some
      invFun := Option.elim' (Sum.inl ()) Sum.inr
      left_inv := fun u => by cases u with | inl a => cases a; rfl | inr b => rfl
      right_inv := fun u => by cases u <;> rfl }
  let H : Matrix (Option β) (Option β) ℂ := Matrix.of fun a b => x a / (x a + x b)
  change H.det = _
  rw [← Matrix.det_submatrix_equiv_self e H]
  let A : Matrix Unit Unit ℂ := Matrix.of fun _ _ => (1 / 2 : ℂ)
  let B : Matrix Unit β ℂ := Matrix.of fun _ j => x none / (x none + x (some j))
  let C : Matrix β Unit ℂ := Matrix.of fun i _ => x (some i) / (x (some i) + x none)
  let D : Matrix β β ℂ := Matrix.of fun i j => x (some i) / (x (some i) + x (some j))
  have hblk : H.submatrix e e = Matrix.fromBlocks A B C D := by
    ext u v
    cases u <;> cases v
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, H, A, e, Matrix.of_apply]
      have h0 : x none ≠ 0 := z4 none
      field_simp [h0]
      ring
    · rfl
    · rfl
    · rfl
  let hA : Invertible A :=
    ⟨Matrix.of fun _ _ => (2 : ℂ),
      by ext u v; cases u; cases v; simp [A, Matrix.mul_apply],
      by ext u v; cases u; cases v; simp [A, Matrix.mul_apply]⟩
  rw [hblk, @Matrix.det_fromBlocks₁₁ _ _ _ _ _ _ _ _ A B C D hA]
  have uy : A.det = 1 / 2 := by simp [A, Matrix.det_unique]
  rw [uy]
  have pu : D - C * hA.invOf * B =
      Matrix.of fun i j : β =>
        ((x (some i) - x none) / (x (some i) + x none)) *
          (((x (some j) - x none) / (x (some j) + x none)) *
            (x (some i) / (x (some i) + x (some j)))) := by
    ext i j
    have hinv : hA.invOf = Matrix.of fun _ _ => (2 : ℂ) := rfl
    simp only [hinv, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_unique, D, C, B,
      Matrix.of_apply]
    have h1 : x (some i) + x (some j) ≠ 0 := q4 (some i) (some j)
    have h2 : x (some i) + x none ≠ 0 := q4 (some i) none
    have h3 : x none + x (some j) ≠ 0 := q4 none (some j)
    have h4 : x (some j) + x none ≠ 0 := q4 (some j) none
    field_simp [h1, h2, h3, h4]
    ring
  rw [pu]
  have hcol := Matrix.det_mul_column
    (fun i : β => (x (some i) - x none) / (x (some i) + x none))
    (Matrix.of fun i j : β =>
      ((x (some j) - x none) / (x (some j) + x none)) *
        (x (some i) / (x (some i) + x (some j))))
  have hrow := Matrix.det_mul_row
    (fun j : β => (x (some j) - x none) / (x (some j) + x none))
    D
  change (1 / 2 : ℂ) * (Matrix.of fun i j : β =>
    ((x (some i) - x none) / (x (some i) + x none)) *
      (Matrix.of fun i j : β =>
        ((x (some j) - x none) / (x (some j) + x none)) *
          (x (some i) / (x (some i) + x (some j)))) i j).det = _
  rw [hcol]
  change (1 / 2 : ℂ) * ((∏ i : β, (x (some i) - x none) / (x (some i) + x none)) *
    (Matrix.of fun i j : β =>
      ((x (some j) - x none) / (x (some j) + x none)) * D i j).det) = _
  rw [hrow]
  have hsq : (∏ i : β, (x (some i) - x none) / (x (some i) + x none)) *
      (∏ i : β, (x (some i) - x none) / (x (some i) + x none)) =
      ∏ i : β, ((x (some i) - x none) / (x (some i) + x none)) ^ 2 := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    ring
  linear_combination (1 / 2 : ℂ) * D.det * hsq

private lemma z7 : ∀ (n : ℕ) (x : Fin n → ℂ),
    (∀ a, x a ≠ 0) → (∀ a b, x a + x b ≠ 0) →
    (Matrix.of fun a b : Fin n => x a / (x a + x b)).det =
      ((-1 : ℂ) ^ (n * (n - 1) / 2) / (2 : ℂ) ^ n) *
        ∏ a : Fin n, ∏ b ∈ univ.erase a, ((x a - x b) / (x a + x b))
  | 0, x, _, _ => by simp
  | n + 1, x, z4, q4 => by
    let e : Option (Fin n) ≃ Fin (n + 1) :=
      { toFun := Option.elim' 0 Fin.succ
        invFun := Fin.cases none some
        left_inv := fun u => by cases u <;> simp
        right_inv := fun i => by refine Fin.cases ?_ ?_ i <;> simp }
    have hsub : (Matrix.of fun a b : Fin (n + 1) => x a / (x a + x b)).det =
        (Matrix.of fun a b : Option (Fin n) => x (e a) / (x (e a) + x (e b))).det := by
      rw [← Matrix.det_submatrix_equiv_self e]
      rfl
    rw [hsub, z6 (fun a => x (e a)) (fun a => z4 (e a))
      (fun a b => q4 (e a) (e b))]
    have ih := z7 n (fun i => x i.succ) (fun i => z4 i.succ)
      (fun i j => q4 i.succ j.succ)
    change (1 / 2 : ℂ) * (∏ b : Fin n, ((x b.succ - x 0) / (x b.succ + x 0)) ^ 2) *
      (Matrix.of fun a b : Fin n => x a.succ / (x a.succ + x b.succ)).det = _
    rw [ih]
    have cz :
        (∏ a : Fin (n + 1), ∏ b ∈ univ.erase a, ((x a - x b) / (x a + x b))) =
          (-1 : ℂ) ^ n * (∏ b : Fin n, ((x b.succ - x 0) / (x b.succ + x 0)) ^ 2) *
            ∏ a : Fin n, ∏ b ∈ univ.erase a, ((x a.succ - x b.succ) / (x a.succ + x b.succ)) := by
      rw [Fin.prod_univ_succ]
      have h0 : ∏ b ∈ (univ : Finset (Fin (n + 1))).erase 0, ((x 0 - x b) / (x 0 + x b)) =
          (-1 : ℂ) ^ n * ∏ b : Fin n, ((x b.succ - x 0) / (x b.succ + x 0)) := by
        have her : (univ : Finset (Fin (n + 1))).erase 0 =
            (univ : Finset (Fin n)).map ⟨Fin.succ, Fin.succ_injective _⟩ := by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j; simp
        rw [her, prod_map]
        simp only [Function.Embedding.coeFn_mk]
        have hneg (b : Fin n) : (x 0 - x b.succ) / (x 0 + x b.succ) =
            (-1 : ℂ) * ((x b.succ - x 0) / (x b.succ + x 0)) := by
          have h1 : x 0 + x b.succ ≠ 0 := q4 0 b.succ
          have h2 : x b.succ + x 0 ≠ 0 := q4 b.succ 0
          field_simp [h1, h2]
          ring
        simp_rw [hneg, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
      have su (a : Fin n) :
          ∏ b ∈ (univ : Finset (Fin (n + 1))).erase a.succ, ((x a.succ - x b) / (x a.succ + x b)) =
            ((x a.succ - x 0) / (x a.succ + x 0)) *
              ∏ b ∈ (univ : Finset (Fin n)).erase a, ((x a.succ - x b.succ) / (x a.succ + x b.succ)) := by
        have iu : (0 : Fin (n + 1)) ∈ (univ : Finset (Fin (n + 1))).erase a.succ :=
          mem_erase.mpr ⟨(Fin.succ_ne_zero a).symm, mem_univ _⟩
        rw [← mul_prod_erase _ _ iu]
        congr 1
        have her : ((univ : Finset (Fin (n + 1))).erase a.succ).erase 0 =
            ((univ : Finset (Fin n)).erase a).map ⟨Fin.succ, Fin.succ_injective _⟩ := by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j; simp [Fin.succ_inj]
        rw [her, prod_map]
        rfl
      rw [h0]
      simp_rw [su, prod_mul_distrib]
      have hsq : (∏ b : Fin n, (x b.succ - x 0) / (x b.succ + x 0)) *
          (∏ b : Fin n, (x b.succ - x 0) / (x b.succ + x 0)) =
          ∏ b : Fin n, ((x b.succ - x 0) / (x b.succ + x 0)) ^ 2 := by
        rw [← prod_mul_distrib]
        apply prod_congr rfl; intro b _; ring
      calc
        (-1 : ℂ) ^ n * (∏ b : Fin n, (x b.succ - x 0) / (x b.succ + x 0)) *
            ((∏ a : Fin n, (x a.succ - x 0) / (x a.succ + x 0)) *
              ∏ a : Fin n, ∏ b ∈ univ.erase a, (x a.succ - x b.succ) / (x a.succ + x b.succ))
            = (-1 : ℂ) ^ n *
                ((∏ b : Fin n, (x b.succ - x 0) / (x b.succ + x 0)) *
                  (∏ a : Fin n, (x a.succ - x 0) / (x a.succ + x 0))) *
                ∏ a : Fin n, ∏ b ∈ univ.erase a, (x a.succ - x b.succ) / (x a.succ + x b.succ) := by
          ring
        _ = _ := by rw [hsq]
    rw [cz]
    have htri : (n + 1) * n / 2 = n * (n - 1) / 2 + n := by
      cases n with
      | zero => simp
      | succ k =>
        have h2 : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
        rw [Nat.add_sub_cancel, h2, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
    rw [Nat.add_sub_cancel, htri, pow_add, pow_succ]
    have hev : Even (n + n) := ⟨n, rfl⟩
    have ty : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
      rw [← pow_add]; exact hev.neg_one_pow
    calc
      (1 / 2 : ℂ) * (∏ b : Fin n, ((x b.succ - x 0) / (x b.succ + x 0)) ^ 2) *
          ((-1 : ℂ) ^ (n * (n - 1) / 2) / (2 : ℂ) ^ n *
            ∏ a : Fin n, ∏ b ∈ univ.erase a, (x a.succ - x b.succ) / (x a.succ + x b.succ))
          = ((-1 : ℂ) ^ (n * (n - 1) / 2) / ((2 : ℂ) ^ n * 2)) *
              (1 * (∏ b : Fin n, ((x b.succ - x 0) / (x b.succ + x 0)) ^ 2) *
                ∏ a : Fin n, ∏ b ∈ univ.erase a, (x a.succ - x b.succ) / (x a.succ + x b.succ)) := by
        ring
      _ = ((-1 : ℂ) ^ (n * (n - 1) / 2) / ((2 : ℂ) ^ n * 2)) *
              (((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * (∏ b : Fin n, ((x b.succ - x 0) / (x b.succ + x 0)) ^ 2) *
                ∏ a : Fin n, ∏ b ∈ univ.erase a, (x a.succ - x b.succ) / (x a.succ + x b.succ)) := by
        rw [ty]
      _ = ((-1 : ℂ) ^ (n * (n - 1) / 2) * (-1 : ℂ) ^ n / ((2 : ℂ) ^ n * 2)) *
              ((-1 : ℂ) ^ n * (∏ b : Fin n, ((x b.succ - x 0) / (x b.succ + x 0)) ^ 2) *
                ∏ a : Fin n, ∏ b ∈ univ.erase a, (x a.succ - x b.succ) / (x a.succ + x b.succ)) := by
        ring

private lemma k8 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℂ) (z4 : ∀ a, x a ≠ 0) (q4 : ∀ a b, x a + x b ≠ 0) :
    (Matrix.of fun a b : ι => x a / (x a + x b)).det =
      ((-1 : ℂ) ^ (Fintype.card ι * (Fintype.card ι - 1) / 2) / (2 : ℂ) ^ Fintype.card ι) *
        ∏ a : ι, ∏ b ∈ univ.erase a, ((x a - x b) / (x a + x b)) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  rw [← Matrix.det_submatrix_equiv_self e]
  have h := z7 (Fintype.card ι) (x ∘ e) (fun i => z4 (e i))
    (fun i j => q4 (e i) (e j))
  change (Matrix.of fun a b : Fin (Fintype.card ι) => (x ∘ e) a / ((x ∘ e) a + (x ∘ e) b)).det = _
  rw [h]
  congr 1
  refine Fintype.prod_equiv e _ _ (fun i => ?_)
  refine Finset.prod_bij (fun j _ => e j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [mem_erase] at hj ⊢
    exact ⟨fun h => hj.1 (e.injective h), mem_univ _⟩
  · intro j₁ _ j₂ _ h; exact e.injective h
  · intro b hb
    refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
    rw [mem_erase] at hb ⊢
    exact ⟨fun h => hb.1 (by rw [← h, e.apply_symm_apply]), mem_univ _⟩
  · intro j _; rfl

private lemma v1 (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) : (2 : ZMod p) ≠ 0 := by
  change ((2 : ℕ) : ZMod p) ≠ 0
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)

private lemma z1 {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    (ω : AddChar (ZMod p) ℂ) (hω : ω.IsPrimitive) :
    (ω.mulShift (2 : ZMod p)).IsPrimitive := by
  intro a ha
  have h2 : (2 : ZMod p) ≠ 0 := v1 p hp4
  have h2a : (2 : ZMod p) * a ≠ 0 := mul_ne_zero h2 ha
  have cw : (ω.mulShift (2 : ZMod p)).mulShift a = ω.mulShift ((2 : ZMod p) * a) := by
    ext x
    simp [AddChar.mulShift_apply, mul_assoc, mul_left_comm]
  rw [cw]
  exact hω h2a

private lemma q3 {p : ℕ} (ω : AddChar (ZMod p) ℂ) (a : ZMod p) : ω a ≠ 0 := by
  intro h
  have h1 : ω a * ω (-a) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

private lemma q2 {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    (ω : AddChar (ZMod p) ℂ) (a b : ZMod p) : ω a + ω b ≠ 0 := by
  intro h
  have h1 : ω a = -ω b := eq_neg_of_add_eq_zero_left h
  have h2 : ω (a - b) = -1 := by
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, h1, neg_mul, ← AddChar.map_add_eq_mul,
      add_neg_cancel, AddChar.map_zero_eq_one]
  have hpow : (ω (a - b)) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one]
  have sw : Odd p := ⟨p / 2, by omega⟩
  rw [h2, sw.neg_one_pow] at hpow
  norm_num at hpow

private lemma v0 {p : ℕ} [Fact p.Prime]
    (ω : AddChar (ZMod p) ℂ) (hω : ω.IsPrimitive) : Function.Injective ω := by
  intro a b h
  have h1 : ω (a - b) = 1 := by
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, h, ← AddChar.map_add_eq_mul,
      add_neg_cancel, AddChar.map_zero_eq_one]
  exact sub_eq_zero.mp ((AddChar.IsPrimitive.zmod_char_eq_one_iff p hω (a - b)).mp h1)

private lemma q6 {p : ℕ} [Fact p.Prime]
    (ω : AddChar (ZMod p) ℂ) (hω : ω.IsPrimitive) :
    ∏ a ∈ (univ : Finset (ZMod p)).erase 0, (1 - ω a) = (p : ℂ) := by
  have rx (a : ZMod p) : (X ^ p - 1 : ℂ[X]).eval (ω a) = 0 := by
    simp only [eval_sub, eval_pow, eval_X, eval_one]
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one, sub_self]
  let R : ℂ[X] := ∏ a : ZMod p, (X - C (ω a))
  have ky : R.natDegree = p := by
    rw [natDegree_prod_of_monic univ _ (fun a _ => monic_X_sub_C (ω a))]
    simp [ZMod.card]
  have iz : R.Monic := monic_prod_of_monic univ _ (fun a _ => monic_X_sub_C (ω a))
  have lv : (X ^ p - 1 : ℂ[X]).natDegree = p := Polynomial.natDegree_X_pow_sub_C
  have dz : (X ^ p - 1 : ℂ[X]) - R = 0 := by
    by_contra hne
    have hdeg : ((X ^ p - 1 : ℂ[X]) - R).natDegree < p := by
      have hle : ((X ^ p - 1 : ℂ[X]) - R).natDegree ≤ p :=
        (natDegree_sub_le _ _).trans (by rw [lv, ky, max_self])
      refine Nat.lt_of_le_of_ne hle fun heq => ?_
      have dw : ((X ^ p - 1 : ℂ[X]) - R).coeff p = 0 := by
        rw [coeff_sub, coeff_sub, coeff_X_pow, if_pos rfl, coeff_one,
          if_neg (Fact.out : p.Prime).ne_zero, sub_zero, ← ky, Polynomial.coeff_natDegree,
          iz.leadingCoeff, sub_self]
      have hlc : ((X ^ p - 1 : ℂ[X]) - R).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hne
      rw [← Polynomial.coeff_natDegree, heq] at hlc
      exact hlc dw
    have hinj := v0 ω hω
    have vz : ((univ : Finset (ZMod p)).image ω).card ≤ ((X ^ p - 1 : ℂ[X]) - R).roots.card := by
      refine Multiset.card_le_card ?_
      rw [Finset.val_le_iff_val_subset]
      intro z hz
      rw [Finset.mem_val, mem_image] at hz
      rcases hz with ⟨a, _, rfl⟩
      rw [mem_roots hne, IsRoot.def, eval_sub, rx a, eval_prod,
        prod_eq_zero (mem_univ a) (by simp), sub_self]
    have qz : ((univ : Finset (ZMod p)).image ω).card = p := by
      rw [card_image_of_injective _ hinj, card_univ, ZMod.card]
    have vy := Polynomial.card_roots' ((X ^ p - 1 : ℂ[X]) - R)
    omega
  have hfac : (X ^ p - 1 : ℂ[X]) = (X - 1) * ∏ a ∈ (univ : Finset (ZMod p)).erase 0, (X - C (ω a)) := by
    have heq : (X ^ p - 1 : ℂ[X]) = R := sub_eq_zero.mp dz
    rw [heq]
    dsimp only [R]
    rw [← mul_prod_erase univ (fun a => X - C (ω a)) (mem_univ (0 : ZMod p)),
      AddChar.map_zero_eq_one, map_one]
  have sx : (X ^ p - 1 : ℂ[X]) = (X - 1) * ∑ k ∈ range p, X ^ k := by
    simpa [mul_comm] using (geom_sum_mul (X : ℂ[X]) p).symm
  have kz : (∑ k ∈ range p, (X : ℂ[X]) ^ k) =
      ∏ a ∈ (univ : Finset (ZMod p)).erase 0, (X - C (ω a)) := by
    apply mul_left_cancel₀ (show (X - 1 : ℂ[X]) ≠ 0 from Polynomial.X_sub_C_ne_zero 1)
    rw [← sx, hfac]
  have lw := congrArg (Polynomial.eval (1 : ℂ)) kz
  simp only [eval_finsetSum, eval_pow, eval_X, one_pow, sum_const, card_range, nsmul_eq_mul,
    mul_one, eval_prod, eval_sub, eval_C] at lw
  exact lw.symm

private lemma z5 {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    (ω : AddChar (ZMod p) ℂ) (hω : ω.IsPrimitive) :
    ∏ a ∈ (univ : Finset (ZMod p)).erase 0, (1 + ω a) = 1 := by
  have h2 : (2 : ZMod p) ≠ 0 := v1 p hp4
  have h1 := q6 ω hω
  have ox : ∏ a ∈ (univ : Finset (ZMod p)).erase 0, (1 - ω (2 * a)) = (p : ℂ) := by
    let e := Equiv.mulLeft₀ (2 : ZMod p) h2
    have hmap : ((univ : Finset (ZMod p)).erase 0).map e.toEmbedding = (univ : Finset (ZMod p)).erase 0 := by
      ext a
      simp only [mem_map, mem_erase, mem_univ, and_true, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact mul_ne_zero h2 hb
      · intro ha
        refine ⟨e.symm a, ?_, e.apply_symm_apply a⟩
        intro h0
        have := congrArg e h0
        simp only [e, Equiv.mulLeft₀_apply, Equiv.apply_symm_apply, mul_zero] at this
        exact ha this
    calc
      ∏ a ∈ (univ : Finset (ZMod p)).erase 0, (1 - ω (2 * a))
          = ∏ a ∈ ((univ : Finset (ZMod p)).erase 0).map e.toEmbedding, (1 - ω a) := by
        rw [prod_map]; rfl
      _ = ∏ a ∈ (univ : Finset (ZMod p)).erase 0, (1 - ω a) := by rw [hmap]
      _ = (p : ℂ) := h1
  have hmul : (p : ℂ) * ∏ a ∈ (univ : Finset (ZMod p)).erase 0, (1 + ω a) = (p : ℂ) := by
    calc
      (p : ℂ) * ∏ a ∈ (univ : Finset (ZMod p)).erase 0, (1 + ω a)
          = (∏ a ∈ (univ : Finset (ZMod p)).erase 0, (1 - ω a)) *
              ∏ a ∈ (univ : Finset (ZMod p)).erase 0, (1 + ω a) := by rw [h1]
      _ = ∏ a ∈ (univ : Finset (ZMod p)).erase 0, (1 - ω a) * (1 + ω a) := by
        rw [← prod_mul_distrib]
      _ = ∏ a ∈ (univ : Finset (ZMod p)).erase 0, (1 - ω (2 * a)) := by
        apply prod_congr rfl
        intro a _
        have hsq : ω (2 * a) = ω a * ω a := by
          rw [two_mul, AddChar.map_add_eq_mul]
        rw [hsq]; ring
      _ = (p : ℂ) := ox
  have bx : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact mul_left_cancel₀ bx (by simpa using hmul)

private lemma z8 {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    ∑ u : ZMod p, (quadraticChar (ZMod p) u : ℤ) * (quadraticChar (ZMod p) (u + 1) : ℤ) = -1 := by
  let F := ZMod p
  let χ := quadraticChar F
  have hrc : ringChar F ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have ew : ∑ a : F, (χ a : ℤ) = 0 := quadraticChar_sum_zero hrc
  have h0 : ∑ u : F, (χ u : ℤ) * (χ (u + 1) : ℤ) =
      ∑ u ∈ (univ : Finset F).erase 0, (χ u : ℤ) * (χ (u + 1) : ℤ) := by
    rw [← add_sum_erase univ _ (mem_univ (0 : F))]
    simp [χ]
  rw [h0]
  have v3 (u : F) (hu : u ∈ (univ : Finset F).erase 0) :
      (χ u : ℤ) * (χ (u + 1) : ℤ) = (χ (1 + u⁻¹) : ℤ) := by
    have hunz : u ≠ 0 := (mem_erase.mp hu).1
    have hinv : χ u⁻¹ = χ u := by
      rcases quadraticChar_dichotomy hunz with h | h
      · have h1 : χ u * χ u⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hunz, map_one]
        rw [h, one_mul] at h1; rw [h, h1]
      · have h1 : χ u * χ u⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hunz, map_one]
        rw [h] at h1 ⊢; linarith
    rw [← hinv, ← map_mul, show u⁻¹ * (u + 1) = 1 + u⁻¹ by
      rw [mul_add, inv_mul_cancel₀ hunz, mul_one]]
  rw [sum_congr rfl v3]
  have hbij : ∑ u ∈ (univ : Finset F).erase 0, (χ (1 + u⁻¹) : ℤ) =
      ∑ v ∈ (univ : Finset F).erase 1, (χ v : ℤ) := by
    refine Finset.sum_bij (fun u _ => 1 + u⁻¹) ?_ ?_ ?_ ?_
    · intro u hu
      rw [mem_erase] at hu ⊢
      refine ⟨?_, mem_univ _⟩
      intro h1
      have : u⁻¹ = 0 := by linear_combination h1
      exact hu.1 (inv_eq_zero.mp this)
    · intro u₁ _ u₂ _ h
      have h1 : u₁⁻¹ = u₂⁻¹ := by linear_combination h
      exact inv_injective h1
    · intro v hv
      rw [mem_erase] at hv
      have hne : v - 1 ≠ 0 := sub_ne_zero.mpr hv.1
      refine ⟨(v - 1)⁻¹, mem_erase.mpr ⟨inv_ne_zero hne, mem_univ _⟩, ?_⟩
      rw [inv_inv]; ring
    · intro _ _; rfl
  rw [hbij]
  have h1 := add_sum_erase (univ : Finset F) (fun v => (χ v : ℤ)) (mem_univ (1 : F))
  rw [ew, show χ 1 = 1 from map_one χ] at h1
  linarith

private def q1 (p : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  (univ : Finset (ZMod p)).filter fun a => quadraticChar (ZMod p) a = 1

private def q0 {p : ℕ} [Fact p.Prime] : Option (q1 p) → ZMod p :=
  Option.elim' 0 Subtype.val

private lemma k5 {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    ∀ d ∈ (univ : Finset (ZMod p)).erase 0,
      (((insert (0 : ZMod p) (q1 p)) ×ˢ (insert (0 : ZMod p) (q1 p))).filter
        fun ab => ab.2 - ab.1 = d).card = (p + 1) / 4 := by
  let S := q1 p
  let S0 := insert (0 : ZMod p) S
  let F := ZMod p
  let χ := quadraticChar F
  have v4 : χ (-1) = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr
      (fun h => ZMod.exists_sq_eq_neg_one_iff.mp h hp4)
  have hneg (a : F) : χ (-a) = -χ a := by
    rw [neg_eq_neg_one_mul, map_mul, v4, neg_one_mul]
  have hS (a : F) : a ∈ S ↔ χ a = 1 := by simp only [S, q1, mem_filter, mem_univ, true_and]; rfl
  have cx : (0 : F) ∉ S := by simp [S, q1]
  have hrc : ringChar F ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have ew : ∑ a : F, (χ a : ℤ) = 0 := quadraticChar_sum_zero hrc
  have cy (d : F) (hd : χ d = 1) :
      ((S0 ×ˢ S0).filter fun ab => ab.2 - ab.1 = d).card = (p + 1) / 4 := by
    have hdnz : d ≠ 0 := by intro h; subst h; simp [χ] at hd
    have av : ((S0 ×ˢ S0).filter fun ab => ab.2 - ab.1 = d).card =
        (S0.filter fun a => a + d ∈ S0).card := by
      refine Finset.card_bij (fun ab _ => ab.1) ?_ ?_ ?_
      · intro ab hab
        simp only [mem_filter, mem_product] at hab ⊢
        refine ⟨hab.1.1, ?_⟩
        have : ab.1 + d = ab.2 := by linear_combination -hab.2
        rw [this]; exact hab.1.2
      · intro ab₁ hab₁ ab₂ hab₂ h
        simp only [mem_filter] at hab₁ hab₂
        ext
        · exact h
        · linear_combination hab₁.2 - hab₂.2 + h
      · intro a ha
        simp only [mem_filter] at ha
        exact ⟨(a, a + d), by simp [ha.1, ha.2], rfl⟩
    rw [av]
    have iu : (0 : F) ∈ S0.filter fun a => a + d ∈ S0 := by
      simp [S0, (hS d).mpr hd]
    have px : (S0.filter fun a => a + d ∈ S0).card =
        1 + (S.filter fun a => a + d ∈ S).card := by
      have hsub : (S0.filter fun a => a + d ∈ S0).erase 0 = S.filter fun a => a + d ∈ S := by
        ext a
        simp only [mem_erase, mem_filter, S0, mem_insert]
        constructor
        · rintro ⟨ha0, (rfl | haS), (h0 | hadS)⟩
          · exact absurd rfl ha0
          · exact absurd rfl ha0
          · exfalso
            have had : a = -d := eq_neg_of_add_eq_zero_left h0
            subst had
            have h1 := (hS (-d)).mp haS
            rw [hneg, hd] at h1
            norm_num at h1
          · exact ⟨haS, hadS⟩
        · rintro ⟨haS, hadS⟩
          exact ⟨fun h => cx (h ▸ haS), Or.inr haS, Or.inr hadS⟩
      rw [← hsub, ← card_erase_add_one iu, add_comm]
    rw [px]
    let U := ((univ : Finset F).erase 0).erase (-1)
    have py : (S.filter fun a => a + d ∈ S).card =
        (U.filter fun u => χ u = 1 ∧ χ (u + 1) = 1).card := by
      refine Finset.card_bij (fun a _ => d⁻¹ * a) ?_ ?_ ?_
      · intro a ha
        simp only [mem_filter, hS] at ha ⊢
        have my : χ d⁻¹ = 1 := by
          have h1 : χ d * χ d⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hdnz, map_one]
          rw [hd, one_mul] at h1; exact h1
        have h1 : χ (d⁻¹ * a) = 1 := by rw [map_mul, my, ha.1, mul_one]
        have h2 : χ (d⁻¹ * a + 1) = 1 := by
          rw [show d⁻¹ * a + 1 = d⁻¹ * (a + d) by rw [mul_add, inv_mul_cancel₀ hdnz],
            map_mul, my, ha.2, mul_one]
        refine ⟨mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, mem_univ _⟩⟩, h1, h2⟩
        · intro heq; rw [heq, neg_add_cancel] at h2; simp [χ] at h2
        · intro heq; rw [heq] at h1; simp [χ] at h1
      · intro a₁ _ a₂ _ h
        have := congrArg (d * ·) h
        simpa [← mul_assoc, mul_inv_cancel₀ hdnz] using this
      · intro u hu
        simp only [mem_filter, U, mem_erase, mem_univ, and_true] at hu
        refine ⟨d * u, ?_, by rw [← mul_assoc, inv_mul_cancel₀ hdnz, one_mul]⟩
        simp only [mem_filter, hS]
        refine ⟨by rw [map_mul, hd, hu.2.1, one_mul], ?_⟩
        rw [show d * u + d = d * (u + 1) by ring, map_mul, hd, hu.2.2, one_mul]
    rw [py]
    have h4 : (4 : ℤ) * ((U.filter fun u => χ u = 1 ∧ χ (u + 1) = 1).card : ℤ) =
        ∑ u ∈ U, (1 + (χ u : ℤ)) * (1 + (χ (u + 1) : ℤ)) := by
      have v3 (u : F) (hu : u ∈ U) :
          (1 + (χ u : ℤ)) * (1 + (χ (u + 1) : ℤ)) =
            if χ u = 1 ∧ χ (u + 1) = 1 then (4 : ℤ) else 0 := by
        have hu1 : u ≠ -1 := (mem_erase.mp hu).1
        have hu0 : u ≠ 0 := (mem_erase.mp (mem_erase.mp hu).2).1
        have hu1' : u + 1 ≠ 0 := fun h => hu1 (eq_neg_of_add_eq_zero_left h)
        rcases quadraticChar_dichotomy hu0 with h1 | h1 <;>
        rcases quadraticChar_dichotomy hu1' with h2 | h2 <;>
        · rw [show χ u = _ from h1, show χ (u + 1) = _ from h2]; norm_num
      rw [sum_congr rfl v3, sum_ite, sum_const, sum_const_zero, add_zero, nsmul_eq_mul, mul_comm]
    have v2 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    have ou : (U.card : ℤ) = (p : ℤ) - 2 := by
      have h1 : (-1 : F) ∈ (univ : Finset F).erase 0 := mem_erase.mpr ⟨v2, mem_univ _⟩
      rw [card_erase_of_mem h1, card_erase_of_mem (mem_univ (0 : F)), card_univ, ZMod.card]
      have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      omega
    have nz : ∑ u ∈ U, (χ u : ℤ) = 1 := by
      have h1 : (-1 : F) ∈ (univ : Finset F).erase 0 := mem_erase.mpr ⟨v2, mem_univ _⟩
      have h2 := add_sum_erase ((univ : Finset F).erase 0) (fun u => (χ u : ℤ)) h1
      have h3 := add_sum_erase (univ : Finset F) (fun u => (χ u : ℤ)) (mem_univ (0 : F))
      rw [ew, MulChar.map_zero, zero_add] at h3
      rw [h3, show χ (-1) = -1 from v4] at h2
      linarith
    have lu : ∑ u ∈ U, (χ (u + 1) : ℤ) = -1 := by
      have h1 : (-1 : F) ∈ (univ : Finset F).erase 0 := mem_erase.mpr ⟨v2, mem_univ _⟩
      have h2 := add_sum_erase ((univ : Finset F).erase 0) (fun u => (χ (u + 1) : ℤ)) h1
      have h3 := add_sum_erase (univ : Finset F) (fun u => (χ (u + 1) : ℤ)) (mem_univ (0 : F))
      have cw : ∑ u : F, (χ (u + 1) : ℤ) = 0 := by
        rw [← ew]
        exact Fintype.sum_equiv (Equiv.addRight (1 : F)) _ _ (fun _ => rfl)
      rw [cw, zero_add, show χ 1 = 1 from map_one χ] at h3
      rw [neg_add_cancel, MulChar.map_zero, zero_add] at h2
      linarith
    have fy : ∑ u ∈ U, (χ u : ℤ) * (χ (u + 1) : ℤ) = -1 := by
      have h1 : (-1 : F) ∈ (univ : Finset F).erase 0 := mem_erase.mpr ⟨v2, mem_univ _⟩
      have h2 := add_sum_erase ((univ : Finset F).erase 0)
        (fun u => (χ u : ℤ) * (χ (u + 1) : ℤ)) h1
      have h3 := add_sum_erase (univ : Finset F)
        (fun u => (χ u : ℤ) * (χ (u + 1) : ℤ)) (mem_univ (0 : F))
      rw [z8 hp4, MulChar.map_zero, zero_mul, zero_add] at h3
      rw [h3, neg_add_cancel, MulChar.map_zero, mul_zero, zero_add] at h2
      exact h2
    have ku : ∑ u ∈ U, (1 + (χ u : ℤ)) * (1 + (χ (u + 1) : ℤ)) = (p : ℤ) - 3 := by
      have : ∑ u ∈ U, (1 + (χ u : ℤ)) * (1 + (χ (u + 1) : ℤ)) =
          ∑ u ∈ U, ((1 : ℤ) + (χ u : ℤ) + (χ (u + 1) : ℤ) + (χ u : ℤ) * (χ (u + 1) : ℤ)) := by
        apply sum_congr rfl; intro u _; ring
      rw [this, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
        mul_one, ou, nz, lu, fy]
      ring
    rw [ku] at h4
    omega
  intro d hd
  have hdnz : d ≠ 0 := (mem_erase.mp hd).1
  rcases quadraticChar_dichotomy hdnz with h | h
  · exact cy d h
  · have hnegd : χ (-d) = 1 := by rw [hneg, h]; norm_num
    rw [← cy (-d) hnegd]
    refine Finset.card_bij (fun ab _ => (ab.2, ab.1)) ?_ ?_ ?_
    · intro ab hab
      simp only [mem_filter, mem_product] at hab ⊢
      exact ⟨⟨hab.1.2, hab.1.1⟩, by linear_combination -hab.2⟩
    · intro ab₁ _ ab₂ _ h
      ext
      · exact congrArg Prod.snd h
      · exact congrArg Prod.fst h
    · intro ab hab
      simp only [mem_filter, mem_product] at hab
      refine ⟨(ab.2, ab.1), ?_, rfl⟩
      simp only [mem_filter, mem_product]
      exact ⟨⟨hab.1.2, hab.1.1⟩, by linear_combination -hab.2⟩

private lemma k0 {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    (q1 p).card = (p - 1) / 2 := by
  let F := ZMod p
  let χ := quadraticChar F
  have v4 : χ (-1) = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr
      (fun h => ZMod.exists_sq_eq_neg_one_iff.mp h hp4)
  have hneg (a : F) : χ (-a) = -χ a := by
    rw [neg_eq_neg_one_mul, map_mul, v4, neg_one_mul]
  let S := q1 p
  let T := (univ : Finset F).filter fun a => χ a = -1
  have hS (a : F) : a ∈ S ↔ χ a = 1 := by simp only [S, q1, mem_filter, mem_univ, true_and]; rfl
  have hT (a : F) : a ∈ T ↔ χ a = -1 := by simp [T]
  have hST (a : F) : -a ∈ T ↔ a ∈ S := by rw [hT, hS, hneg, neg_inj]
  have jv : S.map (Equiv.neg F).toEmbedding = T := by
    ext a
    simp only [mem_map, Equiv.toEmbedding_apply, Equiv.neg_apply]
    constructor
    · rintro ⟨b, hb, rfl⟩; exact (hST b).mpr hb
    · intro ha; exact ⟨-a, (hST (-a)).mp (by rwa [neg_neg]), neg_neg a⟩
  have hdis : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro a ha hb
    have e := (hS a).mp ha
    rw [(hT a).mp hb] at e
    norm_num at e
  have k4 : S ∪ T = (univ : Finset F).erase 0 := by
    ext a
    simp only [mem_union, hS, hT, mem_erase, mem_univ, and_true]
    constructor
    · intro h e; subst e; simp [χ] at h
    · exact quadraticChar_dichotomy
  have h := card_union_of_disjoint hdis
  rw [k4, card_erase_of_mem (mem_univ _), card_univ, ZMod.card, ← jv, card_map] at h
  dsimp only [S] at h
  omega

private lemma q5 {p : ℕ} [Fact p.Prime] : Function.Injective (@q0 p _) := by
  have cx : (0 : ZMod p) ∉ q1 p := by simp [q1]
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some s =>
      dsimp only [q0, Option.elim'] at h
      exact absurd (h ▸ s.2) cx
  | some s =>
    cases b with
    | none =>
      dsimp only [q0, Option.elim'] at h
      exact absurd (h ▸ s.2) cx
    | some t =>
      dsimp only [q0, Option.elim'] at h
      exact congrArg some (Subtype.ext h)

private lemma q7 {p : ℕ} [Fact p.Prime]
    (ψ : AddChar (ZMod p) ℂ) (hψ : ψ.IsPrimitive) (a : ZMod p) (ha : a ≠ 0) :
    1 + 2 * ∑ s ∈ q1 p, ψ (a * s) =
      gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) ψ *
        (quadraticChar (ZMod p) a : ℂ) := by
  let F := ZMod p
  let χ := quadraticChar F
  let χC : MulChar F ℂ := χ.ringHomComp (Int.castRingHom ℂ)
  have hc (b : F) : χC b = (χ b : ℂ) := rfl
  let S := q1 p
  let T := (univ : Finset F).filter fun b => χ b = -1
  have hS (b : F) : b ∈ S ↔ χ b = 1 := by simp only [S, q1, mem_filter, mem_univ, true_and]; rfl
  have hT (b : F) : b ∈ T ↔ χ b = -1 := by simp [T]
  have hdis : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro b hb1 hb2
    have e := (hS b).mp hb1
    rw [(hT b).mp hb2] at e
    norm_num at e
  have k4 : S ∪ T = (univ : Finset F).erase 0 := by
    ext b
    simp only [mem_union, hS, hT, mem_erase, mem_univ, and_true]
    constructor
    · intro h e; subst e; simp [χ] at h
    · exact quadraticChar_dichotomy
  have gw : ∑ b : F, ψ (a * b) = 0 := by
    have sz : ∑ b : F, ψ (a * b) = ∑ b : F, ψ (b * a) := by
      apply sum_congr rfl; intro b _; rw [mul_comm]
    rw [sz, AddChar.sum_mulShift a hψ, if_neg ha, Nat.cast_zero]
  have iv : ∑ b : F, (χ b : ℂ) * ψ (a * b) = gaussSum χC ψ * (χ a : ℂ) := by
    let u : Fˣ := Units.mk0 a ha
    have e := gaussSum_mulShift χC ψ u
    change χC a * gaussSum χC (ψ.mulShift a) = gaussSum χC ψ at e
    have hlhs : gaussSum χC (ψ.mulShift a) = ∑ b : F, (χ b : ℂ) * ψ (a * b) := by
      simp only [gaussSum, AddChar.mulShift_apply, hc]
    rw [hlhs, hc] at e
    rcases quadraticChar_dichotomy ha with h | h
    · rw [show χ a = 1 from h] at e ⊢; simpa using e
    · rw [show χ a = -1 from h] at e ⊢; push_cast at e ⊢; linear_combination -e
  have kw : ∑ b : F, ψ (a * b) = 1 + (∑ s ∈ S, ψ (a * s)) + ∑ t ∈ T, ψ (a * t) := by
    rw [← add_sum_erase univ _ (mem_univ (0 : F)), mul_zero, AddChar.map_zero_eq_one,
      ← k4, sum_union hdis, add_assoc]
  have lz : ∑ b : F, (χ b : ℂ) * ψ (a * b) =
      (∑ s ∈ S, ψ (a * s)) - ∑ t ∈ T, ψ (a * t) := by
    rw [← add_sum_erase univ _ (mem_univ (0 : F)), MulChar.map_zero, Int.cast_zero, zero_mul,
      zero_add, ← k4, sum_union hdis]
    have h1 : ∑ s ∈ S, (χ s : ℂ) * ψ (a * s) = ∑ s ∈ S, ψ (a * s) := by
      apply sum_congr rfl; intro s hs; rw [(hS s).mp hs]; norm_num
    have h2 : ∑ t ∈ T, (χ t : ℂ) * ψ (a * t) = -(∑ t ∈ T, ψ (a * t)) := by
      rw [← sum_neg_distrib]; apply sum_congr rfl; intro t ht; rw [(hT t).mp ht]; norm_num
    rw [h1, h2, sub_eq_add_neg]
  rw [kw] at gw
  rw [lz] at iv
  linear_combination gw + iv

private lemma v8 {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    (ω : AddChar (ZMod p) ℂ) (hω : ω.IsPrimitive) :
    ∏ s : q1 p, ((ω s.1 - 1) / (ω s.1 + 1)) ^ 2 = -(p : ℂ) := by
  let F := ZMod p
  let χ := quadraticChar F
  let S := q1 p
  let T := (univ : Finset F).filter fun a => χ a = -1
  have v4 : χ (-1) = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr
      (fun h => ZMod.exists_sq_eq_neg_one_iff.mp h hp4)
  have hneg (a : F) : χ (-a) = -χ a := by
    rw [neg_eq_neg_one_mul, map_mul, v4, neg_one_mul]
  have hS (a : F) : a ∈ S ↔ χ a = 1 := by simp only [S, q1, mem_filter, mem_univ, true_and]; rfl
  have hT (a : F) : a ∈ T ↔ χ a = -1 := by simp [T]
  have hST (a : F) : -a ∈ T ↔ a ∈ S := by rw [hT, hS, hneg, neg_inj]
  have jv : S.map (Equiv.neg F).toEmbedding = T := by
    ext a
    simp only [mem_map, Equiv.toEmbedding_apply, Equiv.neg_apply]
    constructor
    · rintro ⟨b, hb, rfl⟩; exact (hST b).mpr hb
    · intro ha; exact ⟨-a, (hST (-a)).mp (by rwa [neg_neg]), neg_neg a⟩
  have hdis : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro a ha hb
    have e := (hS a).mp ha
    rw [(hT a).mp hb] at e
    norm_num at e
  have k4 : S ∪ T = (univ : Finset F).erase 0 := by
    ext a
    simp only [mem_union, hS, hT, mem_erase, mem_univ, and_true]
    constructor
    · intro h e; subst e; simp [χ] at h
    · exact quadraticChar_dichotomy
  have v9 : S.card = (p - 1) / 2 := k0 hp4
  have dx : Odd ((p - 1) / 2) := ⟨p / 4, by omega⟩
  have fu (s : F) :
      ((ω s - 1) / (ω s + 1)) * ((ω (-s) - 1) / (ω (-s) + 1)) =
        -(((ω s - 1) / (ω s + 1)) ^ 2) := by
    have h1 : ω s ≠ 0 := q3 ω s
    have h2 : ω s + 1 ≠ 0 := by simpa using q2 hp4 ω s 0
    have h2' : 1 + ω s ≠ 0 := by rw [add_comm]; exact h2
    have h3 : ω (-s) + 1 ≠ 0 := by simpa using q2 hp4 ω (-s) 0
    have hinv : ω (-s) = (ω s)⁻¹ := by
      apply (inv_eq_of_mul_eq_one_right _).symm
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    rw [hinv] at h3 ⊢
    field_simp [h1, h2, h2', h3]
    ring
  have ix : (∏ s ∈ S, (ω s - 1) / (ω s + 1)) * (∏ t ∈ T, (ω t - 1) / (ω t + 1)) = (p : ℂ) := by
    rw [← prod_union hdis, k4, prod_div_distrib]
    have hnum : ∏ a ∈ (univ : Finset F).erase 0, (ω a - 1) = (p : ℂ) := by
      have h1 : ∏ a ∈ (univ : Finset F).erase 0, (ω a - 1) =
          (-1 : ℂ) ^ (p - 1) * ∏ a ∈ (univ : Finset F).erase 0, (1 - ω a) := by
        have hsub : ∏ a ∈ (univ : Finset F).erase 0, (ω a - 1) =
            ∏ a ∈ (univ : Finset F).erase 0, (-1 : ℂ) * (1 - ω a) := by
          apply prod_congr rfl; intro a _; ring
        rw [hsub, prod_mul_distrib, prod_const, card_erase_of_mem (mem_univ (0 : F)),
          card_univ, ZMod.card]
      have nw : Even (p - 1) := ⟨(p - 1) / 2, by omega⟩
      rw [h1, nw.neg_one_pow, one_mul, q6 ω hω]
    have hden : ∏ a ∈ (univ : Finset F).erase 0, (ω a + 1) = 1 := by
      convert z5 hp4 ω hω using 2 with a _
      ring
    rw [hnum, hden, div_one]
  have hx : -∏ s ∈ S, ((ω s - 1) / (ω s + 1)) ^ 2 = (p : ℂ) := by
    calc
      -∏ s ∈ S, ((ω s - 1) / (ω s + 1)) ^ 2
          = (-1 : ℂ) ^ ((p - 1) / 2) * ∏ s ∈ S, ((ω s - 1) / (ω s + 1)) ^ 2 := by
        rw [dx.neg_one_pow, neg_one_mul]
      _ = ∏ s ∈ S, -(((ω s - 1) / (ω s + 1)) ^ 2) := by
        rw [← v9, ← prod_const, ← prod_mul_distrib]
        apply prod_congr rfl; intro s _; ring
      _ = ∏ s ∈ S, ((ω s - 1) / (ω s + 1)) * ((ω (-s) - 1) / (ω (-s) + 1)) := by
        apply prod_congr rfl; intro s _; exact (fu s).symm
      _ = (∏ s ∈ S, (ω s - 1) / (ω s + 1)) * (∏ t ∈ T, (ω t - 1) / (ω t + 1)) := by
        rw [prod_mul_distrib, ← jv, prod_map]; rfl
      _ = (p : ℂ) := ix
  rw [Finset.prod_coe_sort (q1 p) (fun s => ((ω s - 1) / (ω s + 1)) ^ 2)]
  linear_combination -hx

private lemma k6 {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    (ω : AddChar (ZMod p) ℂ) (hω : ω.IsPrimitive) :
    ∏ a : Option (q1 p), ∏ b ∈ univ.erase a,
        ((ω (q0 a) - ω (q0 b)) / (ω (q0 a) + ω (q0 b))) =
      (p : ℂ) ^ ((p + 1) / 4) := by
  let F := ZMod p
  let S := q1 p
  let S0 := insert (0 : F) S
  have v3 (a b : Option S) :
      (ω (q0 a) - ω (q0 b)) / (ω (q0 a) + ω (q0 b)) =
        (1 - ω (q0 b - q0 a)) / (1 + ω (q0 b - q0 a)) := by
    have hxab : ω (q0 a) + ω (q0 b) ≠ 0 := q2 hp4 ω (q0 a) (q0 b)
    have h1p : 1 + ω (q0 b - q0 a) ≠ 0 := by
      simpa [AddChar.map_zero_eq_one] using q2 hp4 ω 0 (q0 b - q0 a)
    have hmul : ω (q0 a) * ω (q0 b - q0 a) = ω (q0 b) := by
      rw [← AddChar.map_add_eq_mul, add_sub_cancel]
    field_simp [hxab, h1p]
    rw [← hmul]
    ring
  simp_rw [v3]
  let z9 : Finset (F × F) := (S0 ×ˢ S0).filter fun ab => ab.1 ≠ ab.2
  have ex :
      (∏ a : Option S, ∏ b ∈ univ.erase a,
          (1 - ω (q0 b - q0 a)) / (1 + ω (q0 b - q0 a))) =
        ∏ ab ∈ z9, (1 - ω (ab.2 - ab.1)) / (1 + ω (ab.2 - ab.1)) := by
    have hsig :
        (∏ a : Option S, ∏ b ∈ univ.erase a,
            (1 - ω (q0 b - q0 a)) / (1 + ω (q0 b - q0 a))) =
          ∏ pq ∈ (univ : Finset (Option S)).sigma (fun a => univ.erase a),
            (1 - ω (q0 pq.2 - q0 pq.1)) / (1 + ω (q0 pq.2 - q0 pq.1)) :=
      (Finset.prod_sigma (univ : Finset (Option S)) (fun a => univ.erase a)
        (fun pq => (1 - ω (q0 pq.2 - q0 pq.1)) / (1 + ω (q0 pq.2 - q0 pq.1)))).symm
    rw [hsig]
    refine Finset.prod_bij (fun pq _ => (q0 pq.1, q0 pq.2)) ?_ ?_ ?_ ?_
    · intro pq hpq
      simp only [mem_sigma, mem_univ, mem_erase, true_and] at hpq
      simp only [z9, mem_filter, mem_product, S0, mem_insert]
      have hmem (u : Option S) : q0 u = 0 ∨ q0 u ∈ S := by
        cases u with
        | none => left; rfl
        | some s => right; exact s.2
      exact ⟨⟨hmem pq.1, hmem pq.2⟩, fun h => hpq.1 (q5 h).symm⟩
    · intro pq₁ _ pq₂ _ h
      have h1 : pq₁.1 = pq₂.1 := q5 (congrArg Prod.fst h)
      have h2 : pq₁.2 = pq₂.2 := q5 (congrArg Prod.snd h)
      exact Sigma.ext h1 (by simp [h2])
    · intro ab hab
      simp only [z9, mem_filter, mem_product, S0, mem_insert] at hab
      have lift (u : F) (hu : u = 0 ∨ u ∈ S) : {a : Option S // q0 a = u} := by
        by_cases h0 : u = 0
        · exact ⟨none, h0.symm⟩
        · exact ⟨some ⟨u, hu.resolve_left h0⟩, rfl⟩
      let a := lift ab.1 hab.1.1
      let b := lift ab.2 hab.1.2
      refine ⟨⟨a.1, b.1⟩, ?_, Prod.ext a.2 b.2⟩
      simp only [mem_sigma, mem_univ, mem_erase, true_and]
      exact ⟨fun hba => hab.2 (by rw [← a.2, ← b.2, hba]), trivial⟩
    · intro _ _; rfl
  rw [ex]
  have uv : ∀ ab ∈ z9, ab.2 - ab.1 ∈ (univ : Finset F).erase 0 := by
    intro ab hab
    simp only [z9, mem_filter] at hab
    exact mem_erase.mpr ⟨sub_ne_zero.mpr hab.2.symm, mem_univ _⟩
  rw [← Finset.prod_fiberwise_of_maps_to uv]
  have ny (d : F) (hd : d ∈ (univ : Finset F).erase 0) :
      ∏ ab ∈ z9.filter (fun ab => ab.2 - ab.1 = d),
          (1 - ω (ab.2 - ab.1)) / (1 + ω (ab.2 - ab.1)) =
        ((1 - ω d) / (1 + ω d)) ^ ((p + 1) / 4) := by
    have sv : z9.filter (fun ab => ab.2 - ab.1 = d) =
        (S0 ×ˢ S0).filter (fun ab => ab.2 - ab.1 = d) := by
      ext ab
      simp only [z9, mem_filter]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        have hne : ab.1 ≠ ab.2 := by
          intro heq; rw [heq, sub_self] at h2
          exact (mem_erase.mp hd).1 h2.symm
        exact ⟨⟨h1, hne⟩, h2⟩
    rw [sv]
    have qy : ∀ ab ∈ (S0 ×ˢ S0).filter (fun ab => ab.2 - ab.1 = d),
        (1 - ω (ab.2 - ab.1)) / (1 + ω (ab.2 - ab.1)) = (1 - ω d) / (1 + ω d) := by
      intro ab hab; rw [(mem_filter.mp hab).2]
    rw [prod_congr rfl qy, prod_const, k5 hp4 d hd]
  rw [prod_congr rfl ny, prod_pow, prod_div_distrib, q6 ω hω,
    z5 hp4 ω hω, div_one]

private lemma k1 {p : ℕ} [Fact p.Prime] (hp : 3 < p) (hp4 : p % 4 = 3)
    (ω : AddChar (ZMod p) ℂ) (hω : ω.IsPrimitive) (a b : Option (q1 p)) :
    ∑ i : Fin ((p - 3) / 2),
        (ω.mulShift (2 : ZMod p)) (-(((i.val + 1 : ℕ) : ZMod p) * q0 a)) *
          (ω.mulShift (2 : ZMod p)) (((i.val + 1 : ℕ) : ZMod p) * q0 b) =
      (if a = b then (p : ℂ) / 2 else 0) +
        (ω (q0 a) / (ω (q0 a) + ω (q0 b)) - 1 - ω (q0 a) / ω (q0 b)) := by
  let F := ZMod p
  let ζ := ω.mulShift (2 : F)
  let m := (p - 1) / 2
  have hm : 2 * m + 1 = p := by dsimp [m]; omega
  have hn : (p - 3) / 2 = m - 1 := by dsimp [m]; omega
  have qw (c : F) : ζ c = ω c ^ 2 := by
    simp only [ζ, AddChar.mulShift_apply, two_mul, AddChar.map_add_eq_mul, sq]
  have v3 (i : Fin ((p - 3) / 2)) :
      ζ (-(((i.val + 1 : ℕ) : F) * q0 a)) * ζ (((i.val + 1 : ℕ) : F) * q0 b) =
        ζ (((i.val + 1 : ℕ) : F) * (q0 b - q0 a)) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1; ring
  change ∑ i : Fin ((p - 3) / 2),
    ζ (-(((i.val + 1 : ℕ) : F) * q0 a)) * ζ (((i.val + 1 : ℕ) : F) * q0 b) = _
  simp_rw [v3]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, sub_self]
    simp only [mul_zero, AddChar.map_zero_eq_one, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    have hxa : ω (q0 a) ≠ 0 := q3 ω (q0 a)
    have hm1 : (((p - 3) / 2 : ℕ) : ℂ) = ((p : ℂ) - 3) / 2 := by
      have : 2 * ((p - 3) / 2) + 3 = p := by omega
      have iw : (2 : ℂ) * (((p - 3) / 2 : ℕ) : ℂ) + 3 = (p : ℂ) := by exact_mod_cast this
      linear_combination iw / 2
    rw [hm1]
    field_simp [hxa]
    ring
  · rw [if_neg hab, zero_add]
    let d : F := q0 b - q0 a
    have uu : d ≠ 0 := sub_ne_zero.mpr (fun h => hab (q5 h).symm)
    let z : ℂ := ω d
    have oy : z ≠ 0 := q3 ω d
    have nu : z ≠ 1 := fun h => uu ((AddChar.IsPrimitive.zmod_char_eq_one_iff p hω d).mp h)
    have au : z ≠ -1 := by
      intro h
      have h0 : ω d + ω 0 = 0 := by rw [AddChar.map_zero_eq_one]; exact add_eq_zero_iff_eq_neg.mpr h
      exact q2 hp4 ω d 0 h0
    have h1z2 : 1 - z ^ 2 ≠ 0 := by
      intro h
      have : (1 - z) * (1 + z) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h1 | h1
      · exact nu (sub_eq_zero.mp h1).symm
      · exact au (eq_neg_of_add_eq_zero_right h1)
    have gx (i : Fin ((p - 3) / 2)) : ζ (((i.val + 1 : ℕ) : F) * d) = (z ^ 2) ^ (i.val + 1) := by
      rw [← qw, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
    change ∑ i : Fin ((p - 3) / 2), ζ (((i.val + 1 : ℕ) : F) * d) = _
    simp_rw [gx]
    have fz : ∑ i : Fin ((p - 3) / 2), (z ^ 2) ^ (i.val + 1) =
        (z ^ 2 - (z ^ 2) ^ m) / (1 - z ^ 2) := by
      rw [eq_div_iff h1z2]
      have hfin : ∑ i : Fin ((p - 3) / 2), (z ^ 2) ^ (i.val + 1) =
          z ^ 2 * ∑ i ∈ range (m - 1), (z ^ 2) ^ i := by
        rw [← hn, mul_sum, Fin.sum_univ_eq_sum_range (fun k => (z ^ 2) ^ (k + 1))]
        apply sum_congr rfl; intro k _; rw [pow_succ']
      rw [hfin, mul_assoc]
      have hg := mul_geom_sum (z ^ 2) (m - 1)
      have nx : (∑ i ∈ range (m - 1), (z ^ 2) ^ i) * (1 - z ^ 2) = 1 - (z ^ 2) ^ (m - 1) := by
        linear_combination -hg
      rw [nx, mul_sub, mul_one, ← pow_succ', show (m - 1) + 1 = m by omega]
    rw [fz]
    have hz2m : (z ^ 2) ^ m = z⁻¹ := by
      rw [← pow_mul]
      have h1 : z ^ (2 * m) = ω ((2 * m : ℕ) • d) := by
        rw [AddChar.map_nsmul_eq_pow]
      rw [h1, nsmul_eq_mul]
      have h2m : ((2 * m : ℕ) : F) = -1 := by
        have iw : ((2 * m : ℕ) : F) + 1 = 0 := by
          rw [← Nat.cast_one, ← Nat.cast_add, hm, ZMod.natCast_self]
        exact eq_neg_of_add_eq_zero_left iw
      rw [h2m, neg_one_mul]
      apply (inv_eq_of_mul_eq_one_right _).symm
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    rw [hz2m]
    have gv : z = ω (q0 b) / ω (q0 a) := by
      rw [eq_div_iff (q3 ω (q0 a))]
      change ω (q0 b - q0 a) * ω (q0 a) = ω (q0 b)
      rw [← AddChar.map_add_eq_mul, sub_add_cancel]
    have hxa : ω (q0 a) ≠ 0 := q3 ω (q0 a)
    have hxb : ω (q0 b) ≠ 0 := q3 ω (q0 b)
    have hxab : ω (q0 a) + ω (q0 b) ≠ 0 := q2 hp4 ω (q0 a) (q0 b)
    have h1pz : 1 + z ≠ 0 := fun h => au (eq_neg_of_add_eq_zero_right h)
    have hrhs : (z ^ 2 - z⁻¹) / (1 - z ^ 2) = 1 / (1 + z) - 1 - z⁻¹ := by
      field_simp [h1z2, oy, h1pz]
      ring
    rw [hrhs, gv]
    field_simp [hxa, hxb, hxab]

private theorem result (p : ℕ) [Fact p.Prime] (hp : 3 < p) (hp4 : p % 4 = 3) :
    (OMA.S_mo_470324.chapmanMatrix p).det = 1 := by
  classical
  let m := (p - 1) / 2
  have hm : 2 * m + 1 = p := by dsimp [m]; omega
  have dx : Odd m := ⟨p / 4, by dsimp [m]; omega⟩
  have hn : (p - 3) / 2 = m - 1 := by dsimp [m]; omega
  let F := ZMod p
  let χ := quadraticChar F
  let ω := AddChar.FiniteField.primitiveChar_to_Complex F
  have hω : ω.IsPrimitive := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F
  let ζ := ω.mulShift (2 : F)
  have hζ : ζ.IsPrimitive := z1 hp4 ω hω
  have v4 : χ (-1) = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr
      (fun h => ZMod.exists_sq_eq_neg_one_iff.mp h hp4)
  have v9 : (q1 p).card = m := k0 hp4
  have : Nonempty (q1 p) := ⟨⟨1, by simp [q1]⟩⟩
  let χC : MulChar F ℂ := χ.ringHomComp (Int.castRingHom ℂ)
  have hc (a : F) : χC a = (χ a : ℂ) := rfl
  have kx : χC ≠ 1 := by
    intro h
    have e := DFunLike.congr_fun h (-1 : F)
    rw [hc, v4] at e
    have e' : (1 : MulChar F ℂ) (-1 : F) = 1 :=
      MulChar.one_apply (isUnit_iff_ne_zero.mpr (by simp))
    rw [e'] at e
    norm_num at e
  have cu : χC.IsQuadratic := by
    intro a
    by_cases ha : a = 0
    · left; subst ha; rw [hc, MulChar.map_zero, Int.cast_zero]
    · rcases quadraticChar_dichotomy ha with h | h
      · right; left; rw [hc, show χ a = 1 from h]; norm_num
      · right; right; rw [hc, show χ a = -1 from h]; norm_num
  let G_ω := gaussSum χC ω
  let G_ζ := gaussSum χC ζ
  have jy : G_ω ^ 2 = -(p : ℂ) := by
    have h := gaussSum_sq kx cu hω
    rw [hc, v4, ZMod.card] at h
    simpa [G_ω] using h
  have dv : G_ζ ^ 2 = -(p : ℂ) := by
    have h := gaussSum_sq kx cu hζ
    rw [hc, v4, ZMod.card] at h
    simpa [G_ζ] using h
  have bx : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have nv : G_ζ ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at dv
    exact bx (neg_eq_zero.mp dv.symm)
  let x : Option (q1 p) → ℂ := fun a => ω (q0 a)
  have v7 : Function.Injective x := (v0 ω hω).comp q5
  have z4 (a : Option (q1 p)) : x a ≠ 0 := q3 ω (q0 a)
  have q4 (a b : Option (q1 p)) : x a + x b ≠ 0 :=
    q2 hp4 ω (q0 a) (q0 b)
  have ov (a : Option (q1 p)) : (x a)⁻¹ = ω (-q0 a) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  -- Sums of x and x⁻¹
  have ez : 2 * ∑ s : q1 p, x (some s) = -1 + G_ω := by
    have h := q7 ω hω 1 one_ne_zero
    rw [show quadraticChar (ZMod p) 1 = 1 from map_one _] at h
    have heq : ∑ s : q1 p, x (some s) = ∑ s ∈ q1 p, ω (1 * s) := by
      change ∑ s : q1 p, ω s.1 = _
      rw [Finset.sum_coe_sort (q1 p) (fun s => ω s)]
      apply sum_congr rfl; intro s _; rw [one_mul]
    rw [heq]; push_cast at h; linear_combination h
  have k7 : 2 * ∑ s : q1 p, (x (some s))⁻¹ = -1 - G_ω := by
    have h := q7 ω hω (-1) (neg_ne_zero.mpr one_ne_zero)
    rw [show quadraticChar (ZMod p) (-1) = -1 from v4] at h
    have heq : ∑ s : q1 p, (x (some s))⁻¹ = ∑ s ∈ q1 p, ω ((-1 : F) * s) := by
      have hcoe : ∑ s : q1 p, (x (some s))⁻¹ = ∑ s : q1 p, ω (-s.1) := by
        apply sum_congr rfl; intro s _; exact ov (some s)
      rw [hcoe, Finset.sum_coe_sort (q1 p) (fun s => ω (-s))]
      apply sum_congr rfl; intro s _; rw [neg_one_mul]
    rw [heq]; push_cast at h; linear_combination h
  have ow : 2 * ∑ a : Option (q1 p), x a = 1 + G_ω := by
    rw [Fintype.sum_option]
    have h0 : x none = 1 := by simp [x, q0]
    rw [h0]; linear_combination ez
  have du : 2 * ∑ a : Option (q1 p), (x a)⁻¹ = 1 - G_ω := by
    rw [Fintype.sum_option]
    have h0 : (x none)⁻¹ = 1 := by simp [x, q0]
    rw [h0]; linear_combination k7
  -- Matrices DC, W, W', E, H, K
  let DC : Matrix (Fin ((p - 3) / 2)) (Fin ((p - 3) / 2)) ℂ :=
    (OMA.S_mo_470324.chapmanMatrix p).map (Int.castRingHom ℂ)
  let W : Matrix (Fin ((p - 3) / 2)) (Option (q1 p)) ℂ :=
    Matrix.of fun i a => ζ (((i.val + 1 : ℕ) : F) * q0 a)
  let W' : Matrix (Option (q1 p)) (Fin ((p - 3) / 2)) ℂ :=
    Matrix.of fun a j => ζ (-(((j.val + 1 : ℕ) : F) * q0 a))
  let e : Option (q1 p) → ℂ := Option.elim' 1 (fun _ => 2)
  let E : Matrix (Option (q1 p)) (Option (q1 p)) ℂ := Matrix.diagonal e
  let H : Matrix (Option (q1 p)) (Option (q1 p)) ℂ := Matrix.of fun a b => x a / (x a + x b)
  let K : Matrix (Option (q1 p)) (Option (q1 p)) ℂ :=
    Matrix.of fun a b => x a / (x a + x b) - 1 - x a / x b
  -- Step 1: G_ζ • DC = -p • 1 + W * (E * W')
  have qv : G_ζ • DC = -(p : ℂ) • (1 : Matrix (Fin ((p - 3) / 2)) (Fin ((p - 3) / 2)) ℂ) +
      W * (E * W') := by
    ext i j
    have hEW' : E * W' = Matrix.of fun a j => e a * W' a j := by
      ext a j; simp [E, Matrix.diagonal_mul]
    rw [hEW']
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.mul_apply, W, W', Matrix.of_apply]
    have v3 (a : Option (q1 p)) :
        ζ (((i.val + 1 : ℕ) : F) * q0 a) * (e a * ζ (-(((j.val + 1 : ℕ) : F) * q0 a))) =
          e a * ζ ((((i.val : F) - (j.val : F))) * q0 a) := by
      rw [mul_left_comm, ← AddChar.map_add_eq_mul]
      congr 2; push_cast; ring
    simp_rw [v3, Fintype.sum_option]
    have ry : e none * ζ (((i.val : F) - (j.val : F)) * q0 none) = 1 := by
      simp [e, q0]
    have tv : ∑ s : q1 p, e (some s) * ζ (((i.val : F) - (j.val : F)) * q0 (some s)) =
        2 * ∑ s ∈ q1 p, ζ (((i.val : F) - (j.val : F)) * s) := by
      rw [mul_sum]
      exact Finset.sum_coe_sort (q1 p) (fun s => (2 : ℂ) * ζ (((i.val : F) - (j.val : F)) * s))
    rw [ry, tv]
    by_cases hij : i = j
    · subst hij
      have hDC0 : DC i i = 0 := by simp [DC, OMA.S_mo_470324.chapmanMatrix]
      rw [hDC0, mul_zero, if_pos rfl, sub_self]
      simp only [zero_mul, AddChar.map_zero_eq_one, sum_const, v9, nsmul_eq_mul, mul_one]
      have pz : (p : ℂ) = 2 * (m : ℂ) + 1 := by exact_mod_cast hm.symm
      linear_combination pz
    · rw [if_neg hij, mul_zero, zero_add]
      have hneF : ((i.val : F) - (j.val : F)) ≠ 0 := by
        intro h
        have heq : (i.val : F) = (j.val : F) := sub_eq_zero.mp h
        have hi : i.val < p := by have := i.isLt; omega
        have hj : j.val < p := by have := j.isLt; omega
        have hval : i.val = j.val := by
          have := congrArg ZMod.val heq
          rwa [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at this
        exact hij (Fin.ext hval)
      rw [q7 ζ hζ ((i.val : F) - (j.val : F)) hneF]
      congr 1
      change (legendreSym p ((i : ℤ) - (j : ℤ)) : ℂ) = (quadraticChar (ZMod p) ((i.val : F) - (j.val : F)) : ℂ)
      simp only [legendreSym, Int.cast_sub, Int.cast_natCast]
  -- Step 2: Sylvester determinant identity
  have mz := v6 W (E * W') (-(p : ℂ)) (neg_ne_zero.mpr bx)
  rw [← qv, Matrix.det_smul, Fintype.card_fin, Fintype.card_option, Fintype.card_coe,
    v9] at mz
  have jx : (-(p : ℂ)) ^ (m + 1) * (G_ζ ^ (m - 1) * DC.det) =
      (-(p : ℂ)) ^ (m - 1) * (-(p : ℂ) • (1 : Matrix (Option (q1 p)) (Option (q1 p)) ℂ) +
        (E * W') * W).det := by
    rw [← hn]; exact mz
  have av : m + 1 = (m - 1) + 2 := by omega
  rw [av, pow_add] at jx
  have bu : (-(p : ℂ)) ^ (m - 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr bx)
  have az : (p : ℂ) ^ 2 * G_ζ ^ (m - 1) * DC.det =
      (-(p : ℂ) • (1 : Matrix (Option (q1 p)) (Option (q1 p)) ℂ) + (E * W') * W).det := by
    apply mul_left_cancel₀ bu
    calc
      (-(p : ℂ)) ^ (m - 1) * ((p : ℂ) ^ 2 * G_ζ ^ (m - 1) * DC.det)
          = (-(p : ℂ)) ^ (m - 1) * (-(p : ℂ)) ^ 2 * (G_ζ ^ (m - 1) * DC.det) := by ring
      _ = (-(p : ℂ)) ^ (m - 1) * (-(p : ℂ) • (1 : Matrix (Option (q1 p)) (Option (q1 p)) ℂ) +
            (E * W') * W).det := jx
  -- Step 3: Entrywise identity for -p • 1 + (E * W') * W
  have tz : -(p : ℂ) • (1 : Matrix (Option (q1 p)) (Option (q1 p)) ℂ) + (E * W') * W =
      E * K + Matrix.single none none (-(p : ℂ) / 2) := by
    rw [Matrix.mul_assoc]
    ext a b
    have oz : (W' * W) a b = (if a = b then (p : ℂ) / 2 else 0) + K a b :=
      k1 hp hp4 ω hω a b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, E,
      Matrix.diagonal_mul, oz]
    cases a with
    | none =>
      cases b with
      | none => simp [e]; ring
      | some s => simp [e, Matrix.single]
    | some s =>
      cases b with
      | none => simp [e, Matrix.single]
      | some t =>
        by_cases hst : s = t
        · subst hst; simp [e, Matrix.single]; ring
        · simp [e, hst, Matrix.single]
  -- Step 4: Rank-1 corner update + rank-2 Cauchy updates
  rw [tz, v5] at az
  have tw : E.det = (2 : ℂ) ^ m := by
    rw [Matrix.det_diagonal, Fintype.prod_option]
    simp [e, prod_const, v9]
  have ly : (E * K).submatrix some some = (2 : ℂ) • (K.submatrix some some) := by
    ext i j; simp [E, e]
  have mw : (E * K).det = (2 : ℂ) ^ m * K.det := by rw [Matrix.det_mul, tw]
  have dy : ((E * K).submatrix some some).det = (2 : ℂ) ^ m * (K.submatrix some some).det := by
    rw [ly, Matrix.det_smul, Fintype.card_coe, v9]
  have rz : K.det = -(p : ℂ) * H.det := by
    have h := q9 x v7 z4 q4
    rw [ow, du] at h
    change K.det = H.det * (1 - (1 + G_ω) * (1 - G_ω)) at h
    rw [h]; linear_combination H.det * jy
  have gy : (K.submatrix some some).det = -(p : ℂ) * (H.submatrix some some).det := by
    have h := q9 (fun s : q1 p => x (some s))
      (v7.comp (Option.some_injective _)) (fun s => z4 (some s)) (fun s t => q4 (some s) (some t))
    rw [ez, k7] at h
    change (K.submatrix some some).det = (H.submatrix some some).det * (1 - (-1 + G_ω) * (-1 - G_ω)) at h
    rw [h]; linear_combination (H.submatrix some some).det * jy
  -- Step 5: Cauchy determinant step and exact evaluation via Paley difference set
  have kv : H.det = (-(p : ℂ) / 2) * (H.submatrix some some).det := by
    have h := z6 x z4 q4
    have jw : ∏ s : q1 p, ((x (some s) - x none) / (x (some s) + x none)) ^ 2 = -(p : ℂ) := by
      simpa [x, q0] using v8 hp4 ω hω
    rw [jw] at h
    change H.det = (1 / 2 : ℂ) * -(p : ℂ) * (H.submatrix some some).det at h
    rw [h]; ring
  have pv : (2 : ℂ) ^ (m + 1) * H.det = (-(p : ℂ)) ^ ((p + 1) / 4) := by
    have bz := k8 x z4 q4
    change H.det = _ at bz
    rw [Fintype.card_option, Fintype.card_coe, v9, Nat.add_sub_cancel] at bz
    have mv : ∏ a : Option (q1 p), ∏ b ∈ univ.erase a, ((x a - x b) / (x a + x b)) =
        (p : ℂ) ^ ((p + 1) / 4) := k6 hp4 ω hω
    rw [bz, mv]
    have jz : (2 : ℂ) ^ (m + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have tx : (-1 : ℂ) ^ ((m + 1) * m / 2) = (-1 : ℂ) ^ ((p + 1) / 4) := by
      have hdiv : (m + 1) * m / 2 = m * ((p + 1) / 4) := by
        have h1 : m + 1 = 2 * ((p + 1) / 4) := by dsimp [m]; omega
        rw [h1, mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2), mul_comm]
      rw [hdiv, pow_mul, dx.neg_one_pow]
    rw [tx, ← mul_assoc, mul_div_cancel₀ _ jz, ← mul_pow, neg_one_mul]
  -- Step 6: Combine to conclude DC.det = 1
  rw [mw, dy, rz, gy] at az
  have uw : (2 : ℂ) ^ m * (-(p : ℂ) * H.det) +
      -(p : ℂ) / 2 * ((2 : ℂ) ^ m * (-(p : ℂ) * (H.submatrix some some).det)) =
      (p : ℂ) ^ 2 * G_ζ ^ (m - 1) := by
    have pw : (2 : ℂ) ^ m * (-(p : ℂ) * H.det) +
        -(p : ℂ) / 2 * ((2 : ℂ) ^ m * (-(p : ℂ) * (H.submatrix some some).det)) =
        -(p : ℂ) * ((2 : ℂ) ^ (m + 1) * H.det) := by
      rw [pow_succ]
      linear_combination (2 : ℂ) ^ m * (p : ℂ) * kv
    rw [pw, pv, ← pow_succ']
    have hexp : (p + 1) / 4 + 1 = (m - 1) / 2 + 2 := by dsimp [m]; omega
    have lx : m - 1 = 2 * ((m - 1) / 2) := by dsimp [m]; omega
    rw [hexp, pow_add, show (-(p : ℂ)) ^ 2 = (p : ℂ) ^ 2 by ring, mul_comm _ ((p : ℂ) ^ 2)]
    congr 1
    conv_rhs => rw [lx]
    rw [pow_mul, dv]
  rw [uw] at az
  have cv : (p : ℂ) ^ 2 * G_ζ ^ (m - 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 bx) (pow_ne_zero (m - 1) nv)
  have ax : DC.det = 1 := mul_left_cancel₀ cv (by simpa using az)
  change ((Int.castRingHom ℂ).mapMatrix (OMA.S_mo_470324.chapmanMatrix p)).det = 1 at ax
  rw [← RingHom.map_det] at ax
  change ((OMA.S_mo_470324.chapmanMatrix p).det : ℂ) = 1 at ax
  exact_mod_cast ax

end Chapman470324

theorem OMA.solution : type_of% @OMA.S_mo_470324.main := Chapman470324.result

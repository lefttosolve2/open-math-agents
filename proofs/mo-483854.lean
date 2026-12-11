-- Upstream: statements/mo-483854.lean (declaration OMA.S_mo_483854.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_483854
import Mathlib

open OMA.S_mo_483854

namespace SB483854

lemma alt_sum {ι K : Type} [Fintype ι] [CommRing K] (f : ι → ι → K)
    (h1 : ∀ k l, f k l = -f l k) (h2 : ∀ k, f k k = 0) : ∑ k, ∑ l, f k l = 0 := by
  rw [← Finset.sum_product' (s := Finset.univ) (t := Finset.univ) (f := f)]
  refine Finset.sum_involution (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_
  · intro x _; rw [h1 x.1 x.2]; ring
  · intro x _ hx heq
    apply hx
    have : x.1 = x.2 := by
      have := congrArg Prod.fst heq; exact this.symm
    rw [this, h2]
  · intro x _; simp
  · intro x _; simp

lemma lieJ {r : ℕ} {K : Type} [CommRing K] (A B C D : Matrix (Fin r) (Fin r) K) :
    lieCong (Matrix.fromBlocks A B C D) (sympJ r K) =
      Matrix.fromBlocks (-B + B.transpose) (A + D.transpose) (-D + -A.transpose) (C + -C.transpose) := by
  simp [lieCong, sympJ, Matrix.fromBlocks_multiply, Matrix.fromBlocks_transpose, Matrix.fromBlocks_add]

lemma lieB {r : ℕ} {K : Type} [CommRing K] (lam : Fin r → K) (A B C D : Matrix (Fin r) (Fin r) K) :
    lieCong (Matrix.fromBlocks A B C D) (pencilB lam) =
      Matrix.fromBlocks (-(B * Matrix.diagonal lam) + Matrix.diagonal lam * B.transpose)
        (A * Matrix.diagonal lam + Matrix.diagonal lam * D.transpose)
        (-(D * Matrix.diagonal lam) + -(Matrix.diagonal lam * A.transpose))
        (C * Matrix.diagonal lam + -(Matrix.diagonal lam * C.transpose)) := by
  have hn : (Matrix.diagonal fun i => -lam i) = -Matrix.diagonal lam := by
    ext i j; simp [Matrix.diagonal_apply]; split_ifs <;> simp
  simp [lieCong, pencilB, Matrix.fromBlocks_multiply, Matrix.fromBlocks_transpose, Matrix.fromBlocks_add]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [hn, Matrix.mul_neg, Matrix.neg_mul] <;> abel

end SB483854

open SB483854

theorem OMA.solution : type_of% @OMA.S_mo_483854.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n K _ g h A
    refine ⟨?_, by simp [congAct], by simp [congAct, Matrix.transpose_mul, Matrix.mul_assoc]⟩
    rintro ⟨hA1, hA2⟩
    have hAT : A.transpose = -A := by ext i j; simp [hA1 j i]
    refine ⟨?_, ?_⟩
    · intro i j
      have : (congAct g A).transpose = -congAct g A := by
        simp [congAct, Matrix.transpose_mul, hAT, Matrix.mul_assoc]
      have := congrFun (congrFun this j) i
      simpa using this
    · intro i
      simp only [congAct, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact alt_sum (fun y x => g i y * A y x * g i x) (fun k l => by rw [hA1 k l]; ring)
        (fun k => by rw [hA2 k]; ring)
  · intro n K _ c A
    constructor
    · simp [congAct, smul_smul]
    · simp [lieCong, two_mul, add_smul]
  · intro n K _ g A B
    have key : ∀ X Y : Matrix (Fin n) (Fin n) K, altPairing X Y = (X.transpose * Y).trace := by
      intro X Y
      simp [altPairing, Matrix.trace, Matrix.mul_apply]
      rw [Finset.sum_comm]
    rw [key, key]
    simp only [congAct, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  · intro n
    rw [Finset.card_filter]
    rw [Fintype.sum_prod_type]
    have e : ∀ j : Fin n, (∑ i : Fin n, if i.val < j.val then 1 else 0) = j.val := by
      intro j
      rw [← Finset.card_filter]
      have : (Finset.univ.filter (fun i : Fin n => i.val < j.val)) = Finset.Iio j := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]; rw [Fin.lt_def]
      rw [this, Fin.card_Iio]
    rw [Finset.sum_comm]
    simp only [e]
    rw [Fin.sum_univ_eq_sum_range (fun i => i) n, mul_comm, Finset.sum_range_id_mul_two]
  · intro n k hk
    simp only [naiveModuliBound]
    push_cast [Nat.cast_sub hk]
    ring
  · intro n k hn hk hkN
    simp only [naiveModuliBound]
    have hN : ((n * (n - 1) / 2 : ℕ) : ℤ) * 2 = (n : ℤ) * ((n : ℤ) - 1) := by
      have := Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
      have h1 : 1 ≤ n := by omega
      exact_mod_cast (by rw [this]; push_cast [Nat.cast_sub h1]; ring : ((n * (n - 1) / 2 * 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1))
    have hkN' : (k : ℤ) + 3 ≤ ((n * (n - 1) / 2 : ℕ) : ℤ) := by exact_mod_cast hkN
    generalize ((n * (n - 1) / 2 : ℕ) : ℤ) = N at hN hkN' ⊢
    have hk' : (3 : ℤ) ≤ k := by exact_mod_cast hk
    have hn' : (6 : ℤ) ≤ n := by exact_mod_cast hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hk') (by linarith : (0 : ℤ) ≤ N - k - 3),
      mul_nonneg (sub_nonneg.mpr hn') (by linarith : (0 : ℤ) ≤ n + 3)]
  · refine ⟨by norm_num [naiveModuliBound], ?_, ?_⟩
    · intro n hn
      simp only [naiveModuliBound]
      have := Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
      have h1 : 1 ≤ n := by omega
      have hN : ((n * (n - 1) / 2 : ℕ) : ℤ) * 2 = (n : ℤ) * ((n : ℤ) - 1) := by
        exact_mod_cast (by rw [this]; push_cast [Nat.cast_sub h1]; ring : ((n * (n - 1) / 2 * 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1))
      have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
      generalize ((n * (n - 1) / 2 : ℕ) : ℤ) = N at hN ⊢
      simp only [Nat.cast_one]
      nlinarith
    · intro n hn
      simp only [naiveModuliBound]
      have := Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
      have h1 : 1 ≤ n := by omega
      have hN : ((n * (n - 1) / 2 : ℕ) : ℤ) * 2 = (n : ℤ) * ((n : ℤ) - 1) := by
        exact_mod_cast (by rw [this]; push_cast [Nat.cast_sub h1]; ring : ((n * (n - 1) / 2 * 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1))
      have hn' : (3 : ℤ) ≤ n := by exact_mod_cast hn
      generalize ((n * (n - 1) / 2 : ℕ) : ℤ) = N at hN ⊢
      simp only [Nat.cast_ofNat]
      nlinarith
  · intro r K _ c A B C D
    rw [lieJ, sympJ, Matrix.fromBlocks_smul, Matrix.fromBlocks_inj]
    simp only [smul_zero, smul_neg]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨?_, ?_, h2⟩
      · have := congrArg (· + B) h1; simpa using this
      · have := congrArg (· + C.transpose) h4; simpa using this.symm
    · rintro ⟨h1, h2, h3⟩
      refine ⟨by rw [h1]; abel, h3, ?_, by rw [h2]; abel⟩
      have := congrArg Matrix.transpose h3
      simp only [Matrix.transpose_add, Matrix.transpose_transpose, Matrix.transpose_smul, Matrix.transpose_one] at this
      rw [← this]; abel
  · intro n K _ A Ainv B g ginv hA hA' hg hg' Ag Bg Aginv
    have t1 : ginv.transpose * g.transpose = 1 := by rw [← Matrix.transpose_mul, hg, Matrix.transpose_one]
    have t2 : g.transpose * ginv.transpose = 1 := by rw [← Matrix.transpose_mul, hg', Matrix.transpose_one]
    have e1 : ∀ X, g.transpose * (ginv.transpose * X) = X := fun X => by rw [← Matrix.mul_assoc, t2, Matrix.one_mul]
    have e2 : ∀ X, ginv * (g * X) = X := fun X => by rw [← Matrix.mul_assoc, hg', Matrix.one_mul]
    have e3 : ∀ X, A * (Ainv * X) = X := fun X => by rw [← Matrix.mul_assoc, hA, Matrix.one_mul]
    have e4 : ∀ X, Ainv * (A * X) = X := fun X => by rw [← Matrix.mul_assoc, hA', Matrix.one_mul]
    refine ⟨?_, ?_, ?_⟩
    · simp only [Ag, Aginv, congAct, Matrix.mul_assoc, e1, e3, hg]
    · simp only [Ag, Aginv, congAct, Matrix.mul_assoc, e2, e4, t1]
    · simp only [Bg, Aginv, congAct, Matrix.mul_assoc, e2]
  · intro r K _ lam
    constructor
    · simp [sympJ, Matrix.fromBlocks_multiply]
      rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_neg]; simp
    · simp [sympJ, pencilB, Matrix.fromBlocks_multiply, -Matrix.fromBlocks_diagonal]
      rw [Matrix.fromBlocks_neg]; congr 1 <;> ext i j <;> simp [Matrix.diagonal_apply] <;> split_ifs <;> simp
  · intro K _ a b c d x₁ x₂ x₃ x₄ hdet h1 h2 h3 h4 h14 h23
    have key : ∀ x y : K, c * x + d ≠ 0 → c * y + d ≠ 0 →
        (a * x + b) / (c * x + d) - (a * y + b) / (c * y + d) = (a * d - b * c) * (x - y) / ((c * x + d) * (c * y + d)) := by
      intro x y hx hy; rw [div_sub_div _ _ hx hy]; ring
    unfold crossRatio
    rw [key _ _ h1 h3, key _ _ h2 h4, key _ _ h1 h4, key _ _ h2 h3]
    have h14' : x₁ - x₄ ≠ 0 := sub_ne_zero.mpr h14
    have h23' : x₂ - x₃ ≠ 0 := sub_ne_zero.mpr h23
    field_simp
    try ring
  · intro K _ r t h2 ht
    refine ⟨fun i => if h : 3 ≤ i.val then 2 / (t ⟨i.val - 3, by have := i.isLt; omega⟩ + 1)
      else if i.val = 0 then 0 else if i.val = 1 then 2 else 1, ?_⟩
    intro j h0 h1 h2' hj
    have hj3 : 3 ≤ j.val + 3 := by omega
    simp [crossRatio]
    have htj := ht j
    field_simp
    ring
  · intro r K _ _ lam A B C D _ hlam
    rw [lieJ, lieB, ← Matrix.fromBlocks_zero, Matrix.fromBlocks_inj, Matrix.fromBlocks_inj]
    constructor
    · rintro ⟨⟨h11, h12, h21, h22⟩, ⟨p11, p12, p21, p22⟩⟩
      have eB : ∀ i j, B j i = B i j := fun i j => by
        have := congrFun (congrFun h11 i) j; simp at this; linear_combination this
      have eC : ∀ i j, C j i = C i j := fun i j => by
        have := congrFun (congrFun h22 i) j; simp at this; linear_combination -this
      have eAD : ∀ i j, D j i = -A i j := fun i j => by
        have := congrFun (congrFun h12 i) j; simp at this; linear_combination this
      have qB : ∀ i j, B i j * (lam i - lam j) = 0 := fun i j => by
        have := congrFun (congrFun p11 i) j
        simp [Matrix.mul_diagonal, Matrix.diagonal_mul, eB] at this
        first | linear_combination this | linear_combination -this
      have qC : ∀ i j, C i j * (lam j - lam i) = 0 := fun i j => by
        have := congrFun (congrFun p22 i) j
        simp [Matrix.mul_diagonal, Matrix.diagonal_mul, eC] at this
        first | linear_combination this | linear_combination -this
      have qA : ∀ i j, A i j * (lam j - lam i) = 0 := fun i j => by
        have := congrFun (congrFun p12 i) j
        simp [Matrix.mul_diagonal, Matrix.diagonal_mul, eAD] at this
        first | linear_combination this | linear_combination -this
      refine ⟨fun i j hij => ?_, fun i => ?_⟩
      · have hl : lam i - lam j ≠ 0 := sub_ne_zero.mpr (hlam i j hij)
        have hl' : lam j - lam i ≠ 0 := sub_ne_zero.mpr (hlam j i (Ne.symm hij))
        have hA0' : A j i = 0 := (mul_eq_zero.mp (qA j i)).resolve_right hl
        refine ⟨(mul_eq_zero.mp (qA i j)).resolve_right hl', (mul_eq_zero.mp (qB i j)).resolve_right hl,
          (mul_eq_zero.mp (qC i j)).resolve_right hl', ?_⟩
        rw [eAD j i, hA0', neg_zero]
      · exact eAD i i
    · rintro ⟨hoff, hdiag⟩
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> ext i j <;> by_cases hij : i = j
      all_goals first
        | (subst hij; simp [Matrix.mul_diagonal, Matrix.diagonal_mul, hdiag]; try ring)
        | (simp [Matrix.mul_diagonal, Matrix.diagonal_mul, (hoff i j hij).1, (hoff i j hij).2.1,
            (hoff i j hij).2.2.1, (hoff i j hij).2.2.2, (hoff j i (Ne.symm hij)).1, (hoff j i (Ne.symm hij)).2.1,
            (hoff j i (Ne.symm hij)).2.2.1, (hoff j i (Ne.symm hij)).2.2.2])

import OMAStatements.S_mo_510784
import Mathlib

namespace OMA.P_mo_510784

open OMA.S_mo_510784 Matrix

lemma rowL {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (hs : Rᵀ = R) (hi : R * R = R) (i : Fin n)
    (T : Finset (Fin n)) : ∑ j ∈ T, |R i j| ≤ (1 + Real.sqrt (T.card : ℝ)) / 2 := by
  have hsym : ∀ a b, R a b = R b a := fun a b => congrFun (congrFun hs b) a
  have hsq : ∑ j, R i j ^ 2 = R i i := by
    have h := congrFun (congrFun hi i) i
    rw [Matrix.mul_apply] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro j _
    rw [hsym j i]
    ring
  obtain ⟨h, hh⟩ : ∃ h : Fin n → ℝ, h = fun j => R i j - (if j = i then 1 / 2 else 0) :=
    ⟨_, rfl⟩
  have hh2 : ∑ j, h j ^ 2 = 1 / 4 := by
    have e : ∀ j, h j ^ 2
        = R i j ^ 2 - (if j = i then R i j else 0) + (if j = i then 1 / 4 else 0) := by
      intro j
      rw [hh]
      simp only
      split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      hsq]
    simp
  have hb : ∀ j, |R i j| ≤ |h j| + (if j = i then 1 / 2 else 0) := by
    intro j
    rw [hh]
    simp only
    split_ifs with hji
    · have h0 := abs_add_le (R i j - 1 / 2) (1 / 2)
      rw [sub_add_cancel, abs_of_pos (show (0:ℝ) < 1 / 2 by norm_num)] at h0
      exact h0
    · simp
  have h1 : ∑ j ∈ T, |R i j| ≤ ∑ j ∈ T, |h j| + 1 / 2 := by
    calc ∑ j ∈ T, |R i j| ≤ ∑ j ∈ T, (|h j| + (if j = i then 1 / 2 else 0)) :=
          Finset.sum_le_sum (fun j _ => hb j)
      _ = ∑ j ∈ T, |h j| + ∑ j ∈ T, (if j = i then (1:ℝ) / 2 else 0) :=
          Finset.sum_add_distrib
      _ ≤ ∑ j ∈ T, |h j| + 1 / 2 := by
        have h5 : ∑ j ∈ T, (if j = i then (1:ℝ) / 2 else 0) ≤ 1 / 2 := by
          rw [Finset.sum_ite_eq' T i (fun _ => (1:ℝ) / 2)]
          split_ifs <;> norm_num
        linarith
  have h2 : (2 * ∑ j ∈ T, |h j|) ^ 2 ≤ (T.card : ℝ) := by
    have c := sq_sum_le_card_mul_sum_sq (s := T) (f := fun j => |h j|)
    have c2 : ∑ j ∈ T, |h j| ^ 2 ≤ 1 / 4 := by
      rw [← hh2]
      calc ∑ j ∈ T, |h j| ^ 2 = ∑ j ∈ T, h j ^ 2 := by simp only [sq_abs]
        _ ≤ ∑ j, h j ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
            (fun j _ _ => sq_nonneg _)
    have c0 : (0:ℝ) ≤ T.card := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left c2 c0]
  have h3 : 2 * ∑ j ∈ T, |h j| ≤ Real.sqrt (T.card : ℝ) :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt h2)
  linarith

lemma drop1 {n : ℕ} (hn : 0 < n) (a e r : Fin n → ℝ) (he : ∀ j, 0 < e j)
    (hsum : ∑ j, e j * a j = 0) (M C : ℝ) (ha : ∀ j, a j ≤ M * r j)
    (hC : ∀ j0, ∑ j ∈ Finset.univ.erase j0, r j ≤ C) (hM : 0 ≤ M) :
    ∑ j, a j ≤ M * C := by
  obtain ⟨j0, hj0⟩ : ∃ j0, a j0 ≤ 0 := by
    by_contra h
    push_neg at h
    have h2 := Finset.sum_pos (fun j _ => mul_pos (he j) (h j))
      (⟨⟨0, hn⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin n)).Nonempty)
    linarith
  rw [← Finset.add_sum_erase Finset.univ a (Finset.mem_univ j0)]
  have h3 : ∑ j ∈ Finset.univ.erase j0, a j ≤ ∑ j ∈ Finset.univ.erase j0, M * r j :=
    Finset.sum_le_sum (fun j _ => ha j)
  rw [← Finset.mul_sum] at h3
  have h4 := mul_le_mul_of_nonneg_left (hC j0) hM
  linarith

lemma core {n : ℕ} (hn : 0 < n) (P : Matrix (Fin n) (Fin n) ℝ) (hPs : Pᵀ = P)
    (hPi : P * P = P) (x y d2 : Fin n → ℝ) (hx : x = P *ᵥ y) (hd : ∀ j, 0 < d2 j)
    (hW : (1 - P) *ᵥ (fun j => d2 j * y j) = 0) (M : ℝ) (hM : 0 ≤ M)
    (hy : ∀ j, |y j| ≤ M) :
    ((∑ j, (x j - y j) ^ 2) = (∑ j, (y j) ^ 2) - ∑ j, (x j) ^ 2) ∧
      (∑ j, (x j - y j) ^ 2) ≤ ((n - 1 : ℕ) : ℝ) * M ^ 2 ∧
      ∀ i, |x i| ≤ (1 + Real.sqrt (n : ℝ)) / 2 * M ∧
        |x i - y i| ≤ (1 + Real.sqrt ((n - 1 : ℕ) : ℝ)) / 2 * M := by
  have hQs : (1 - P)ᵀ = 1 - P := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hPs]
  have hQi : (1 - P) * (1 - P) = 1 - P := by
    simp [Matrix.sub_mul, Matrix.mul_sub, hPi]
  have hPx : P *ᵥ x = x := by
    rw [hx, Matrix.mulVec_mulVec, hPi]
  have hvm : x ᵥ* P = x := by
    have h := Matrix.vecMul_transpose P x
    rw [hPs] at h
    rw [h, hPx]
  have hxx : ∑ j, x j * x j = ∑ j, x j * y j := by
    have h : x ⬝ᵥ (P *ᵥ y) = (x ᵥ* P) ⬝ᵥ y := Matrix.dotProduct_mulVec x P y
    rw [← hx, hvm] at h
    exact h
  have p1 : (∑ j, (x j - y j) ^ 2) = (∑ j, (y j) ^ 2) - ∑ j, (x j) ^ 2 := by
    have e : ∀ j, (x j - y j) ^ 2
        = y j ^ 2 - x j ^ 2 + 2 * (x j * x j) - 2 * (x j * y j) := fun j => by ring
    rw [Finset.sum_congr rfl (fun j _ => e j)]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hxx]
    ring
  have hz : (1 - P) *ᵥ y = fun j => y j - x j := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← hx]
    rfl
  have hw2 : ∑ j, d2 j * (y j * (y j - x j)) = 0 := by
    have h := Matrix.dotProduct_mulVec (fun j => d2 j * y j) (1 - P) y
    have h' := Matrix.vecMul_transpose (1 - P) (fun j => d2 j * y j)
    rw [hQs] at h'
    rw [h', hW, hz] at h
    calc ∑ j, d2 j * (y j * (y j - x j))
        = (fun j => d2 j * y j) ⬝ᵥ (fun j => y j - x j) := by
          simp only [dotProduct]
          exact Finset.sum_congr rfl (fun j _ => by ring)
      _ = 0 := by rw [h]; simp
  have hsumZ : ∑ j, y j * (y j - x j) = ∑ j, (x j - y j) ^ 2 := by
    have e : ∀ j, y j * (y j - x j) = (x j - y j) ^ 2 + (x j * y j - x j * x j) :=
      fun j => by ring
    rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      hxx]
    ring
  have hZ0 : 0 ≤ ∑ j, (x j - y j) ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have p2 : (∑ j, (x j - y j) ^ 2) ≤ ((n - 1 : ℕ) : ℝ) * M ^ 2 := by
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∑ j, (x j - y j) ^ 2 := ⟨_, rfl⟩
    rw [← hZ] at hZ0 hsumZ ⊢
    have hC : ∀ j0 : Fin n, ∑ j ∈ Finset.univ.erase j0, |y j - x j|
        ≤ Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt Z := by
      intro j0
      have c := sq_sum_le_card_mul_sum_sq (s := Finset.univ.erase j0)
        (f := fun j => |y j - x j|)
      have hcard : (Finset.univ.erase j0).card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      rw [hcard] at c
      have c2 : ∑ j ∈ Finset.univ.erase j0, |y j - x j| ^ 2 ≤ Z := by
        rw [hZ]
        calc ∑ j ∈ Finset.univ.erase j0, |y j - x j| ^ 2
            = ∑ j ∈ Finset.univ.erase j0, (x j - y j) ^ 2 :=
              Finset.sum_congr rfl (fun j _ => by rw [sq_abs]; ring)
          _ ≤ ∑ j, (x j - y j) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun j _ _ => sq_nonneg _)
      have c3 : (∑ j ∈ Finset.univ.erase j0, |y j - x j|) ^ 2 ≤ ((n - 1 : ℕ) : ℝ) * Z :=
        le_trans c (mul_le_mul_of_nonneg_left c2 (Nat.cast_nonneg _))
      rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
      exact le_trans (le_abs_self _) (Real.abs_le_sqrt c3)
    have ha : ∀ j, y j * (y j - x j) ≤ M * |y j - x j| := by
      intro j
      refine le_trans (le_abs_self _) ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hy j) (abs_nonneg _)
    have hd1 : ∑ j, y j * (y j - x j)
        ≤ M * (Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt Z) :=
      drop1 hn (fun j => y j * (y j - x j)) d2 (fun j => |y j - x j|) hd hw2 M _ ha hC hM
    rw [hsumZ] at hd1
    have hs := Real.mul_self_sqrt hZ0
    have ht := Real.mul_self_sqrt (Nat.cast_nonneg (n - 1) : (0:ℝ) ≤ ((n - 1 : ℕ) : ℝ))
    have hs0 := Real.sqrt_nonneg Z
    by_cases hs' : Real.sqrt Z = 0
    · have hZz : Z = 0 := by rw [← hs, hs']; ring
      rw [hZz]
      positivity
    · have hpos : 0 < Real.sqrt Z := lt_of_le_of_ne hs0 (Ne.symm hs')
      have h5 : Real.sqrt Z ≤ M * Real.sqrt ((n - 1 : ℕ) : ℝ) := by
        have h6 : Real.sqrt Z * Real.sqrt Z
            ≤ (M * Real.sqrt ((n - 1 : ℕ) : ℝ)) * Real.sqrt Z := by
          calc Real.sqrt Z * Real.sqrt Z = Z := hs
            _ ≤ M * (Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt Z) := hd1
            _ = (M * Real.sqrt ((n - 1 : ℕ) : ℝ)) * Real.sqrt Z := by ring
        exact le_of_mul_le_mul_right h6 hpos
      calc Z = Real.sqrt Z * Real.sqrt Z := hs.symm
        _ ≤ (M * Real.sqrt ((n - 1 : ℕ) : ℝ)) * (M * Real.sqrt ((n - 1 : ℕ) : ℝ)) :=
            mul_le_mul h5 h5 hs0 (le_trans hs0 h5)
        _ = ((n - 1 : ℕ) : ℝ) * M ^ 2 := by
            rw [show (M * Real.sqrt ((n - 1 : ℕ) : ℝ)) * (M * Real.sqrt ((n - 1 : ℕ) : ℝ))
              = (Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt ((n - 1 : ℕ) : ℝ)) * M ^ 2 by ring, ht]
  refine ⟨p1, p2, ?_⟩
  intro i
  constructor
  · have hr := rowL P hPs hPi i Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at hr
    have hxi : x i = ∑ j, P i j * y j := by rw [hx]; rfl
    rw [hxi]
    calc |∑ j, P i j * y j| ≤ ∑ j, |P i j * y j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |P i j| * M := Finset.sum_le_sum (fun j _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hy j) (abs_nonneg _))
      _ = (∑ j, |P i j|) * M := by rw [Finset.sum_mul]
      _ ≤ (1 + Real.sqrt (n : ℝ)) / 2 * M := mul_le_mul_of_nonneg_right hr hM
  · have hqy : ∑ j, (1 - P) i j * y j = y i - x i := congrFun hz i
    have hqw : ∑ j, d2 j * ((1 - P) i j * y j) = 0 := by
      have h := congrFun hW i
      calc ∑ j, d2 j * ((1 - P) i j * y j)
          = ((1 - P) *ᵥ fun j => d2 j * y j) i := by
            simp only [Matrix.mulVec, dotProduct]
            exact Finset.sum_congr rfl (fun j _ => by ring)
        _ = 0 := by rw [h]; rfl
    have hC : ∀ j0, ∑ j ∈ Finset.univ.erase j0, |(1 - P) i j|
        ≤ (1 + Real.sqrt ((n - 1 : ℕ) : ℝ)) / 2 := by
      intro j0
      have hr := rowL (1 - P) hQs hQi i (Finset.univ.erase j0)
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hr
      exact hr
    have ha1 : ∀ j, (1 - P) i j * y j ≤ M * |(1 - P) i j| := by
      intro j
      refine le_trans (le_abs_self _) ?_
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hy j) (abs_nonneg _)
    have ha2 : ∀ j, -((1 - P) i j * y j) ≤ M * |(1 - P) i j| := by
      intro j
      refine le_trans (neg_le_abs _) ?_
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hy j) (abs_nonneg _)
    have hqw2 : ∑ j, d2 j * (-((1 - P) i j * y j)) = 0 := by
      simp only [mul_neg, Finset.sum_neg_distrib, hqw, neg_zero]
    have u1 : ∑ j, (1 - P) i j * y j ≤ M * ((1 + Real.sqrt ((n - 1 : ℕ) : ℝ)) / 2) :=
      drop1 hn (fun j => (1 - P) i j * y j) d2 (fun j => |(1 - P) i j|) hd hqw M _ ha1 hC hM
    have u2 : ∑ j, -((1 - P) i j * y j) ≤ M * ((1 + Real.sqrt ((n - 1 : ℕ) : ℝ)) / 2) :=
      drop1 hn (fun j => -((1 - P) i j * y j)) d2 (fun j => |(1 - P) i j|) hd hqw2 M _ ha2 hC hM
    rw [hqy] at u1
    rw [Finset.sum_neg_distrib, hqy] at u2
    rw [abs_le]
    constructor <;> linarith

lemma upper (n : ℕ) (hn : 0 < n) : Estimates n ((1 + Real.sqrt (n : ℝ)) / 2) := by
  intro m hm hmn B d hd G H hG hH hBH b M hM
  intro x y hy
  obtain ⟨hG1, hG2, hG3, hG4⟩ := hG
  obtain ⟨hH1, hH2, hH3, hH4⟩ := hH
  have hPi : (G * (B * diagonal d)) * (G * (B * diagonal d)) = G * (B * diagonal d) := by
    rw [← Matrix.mul_assoc, hG2]
  have hDy : diagonal d *ᵥ y = H *ᵥ b := by
    funext j
    rw [Matrix.mulVec_diagonal]
    show d j * (H.mulVec b j / d j) = _
    have hne := (hd j).ne'
    field_simp
  have hAy : (B * diagonal d) *ᵥ y = b := by
    rw [← Matrix.mulVec_mulVec, hDy, Matrix.mulVec_mulVec, hBH, Matrix.one_mulVec]
  have hx : x = (G * (B * diagonal d)) *ᵥ y := by
    rw [← Matrix.mulVec_mulVec, hAy]
  have hAQ : (B * diagonal d) * (1 - G * (B * diagonal d)) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hG1, sub_self]
  have hQs : (1 - G * (B * diagonal d))ᵀ = 1 - G * (B * diagonal d) := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hG4]
  have hQA : (1 - G * (B * diagonal d)) * (B * diagonal d)ᵀ = 0 := by
    have h := congrArg Matrix.transpose hAQ
    rw [Matrix.transpose_mul, hQs, Matrix.transpose_zero] at h
    exact h
  have hDB : diagonal d * (H * B) = (B * diagonal d)ᵀ * Hᵀ := by
    conv_lhs => rw [← hH4]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hQDH : (1 - G * (B * diagonal d)) * diagonal d * H = 0 := by
    calc (1 - G * (B * diagonal d)) * diagonal d * H
        = (1 - G * (B * diagonal d)) * diagonal d * (H * B * H) := by rw [hH2]
      _ = (1 - G * (B * diagonal d)) * (diagonal d * (H * B)) * H := by
          simp only [Matrix.mul_assoc]
      _ = (1 - G * (B * diagonal d)) * (B * diagonal d)ᵀ * Hᵀ * H := by
          rw [hDB]
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hQA]; simp
  have hW : (1 - G * (B * diagonal d)) *ᵥ (fun j => d j ^ 2 * y j) = 0 := by
    have e : (fun j => d j ^ 2 * y j) = diagonal d *ᵥ (H *ᵥ b) := by
      funext j
      rw [Matrix.mulVec_diagonal]
      show d j ^ 2 * (H.mulVec b j / d j) = _
      have hne := (hd j).ne'
      field_simp
    rw [e, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hQDH, Matrix.zero_mulVec]
  exact core hn _ hG4 hPi x y (fun j => d j ^ 2) hx (fun j => pow_pos (hd j) 2) hW M hM hy

lemma penrose_row {n : ℕ} (a : Fin n → ℝ) (s : ℝ) (hs : ∑ j, a j * a j = s) (hs0 : s ≠ 0) :
    (Matrix.of fun (_ : Fin 1) (j : Fin n) => a j)
        * (Matrix.of fun (j : Fin n) (_ : Fin 1) => a j / s) = 1 ∧
    IsPenrose (Matrix.of fun (_ : Fin 1) (j : Fin n) => a j)
      (Matrix.of fun (j : Fin n) (_ : Fin 1) => a j / s) := by
  have hAG : (Matrix.of fun (_ : Fin 1) (j : Fin n) => a j)
      * (Matrix.of fun (j : Fin n) (_ : Fin 1) => a j / s) = 1 := by
    ext i j
    rw [Matrix.mul_apply, Subsingleton.elim i j, Matrix.one_apply_eq]
    simp only [Matrix.of_apply]
    have h : ∑ k, a k * (a k / s) = (∑ k, a k * a k) / s := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    rw [h, hs, div_self hs0]
  refine ⟨hAG, ?_, ?_, ?_, ?_⟩
  · rw [hAG, Matrix.one_mul]
  · rw [Matrix.mul_assoc, hAG, Matrix.mul_one]
  · rw [hAG, Matrix.transpose_one]
  · ext i j
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.of_apply, Finset.univ_unique,
      Finset.sum_singleton]
    ring

lemma lower (k : ℕ) (hk : 1 ≤ k) (K : ℝ) (hK : Estimates (k + 1) K) :
    (1 + Real.sqrt ((k + 1 : ℕ) : ℝ)) / 2 ≤ K := by
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt ((k + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hr2 : r * r = (k : ℝ) + 1 := by
    rw [hr, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    push_cast
    ring
  have hr0 : 0 < r := by
    rw [hr]
    exact Real.sqrt_pos.mpr (by positivity)
  rw [← hr]
  obtain ⟨e, he⟩ : ∃ e, e = Real.sqrt (r + 1) := ⟨_, rfl⟩
  have he2 : e * e = r + 1 := by rw [he, Real.mul_self_sqrt (by linarith)]
  have he0 : 0 < e := by
    rw [he]
    exact Real.sqrt_pos.mpr (by linarith)
  obtain ⟨d, hdd⟩ : ∃ d : Fin (k + 1) → ℝ, d = Fin.cons e (fun _ => 1) := ⟨_, rfl⟩
  have hd0 : d 0 = e := by rw [hdd]; rfl
  have hds : ∀ j : Fin k, d j.succ = 1 := by
    intro j
    rw [hdd]
    simp
  have hdpos : ∀ j, 0 < d j := by
    intro j
    refine Fin.cases ?_ ?_ j
    · rw [hd0]; exact he0
    · intro j
      rw [hds]
      exact one_pos
  have s1 : ∑ j, d j * d j = e * e + k := by
    rw [Fin.sum_univ_succ, hd0]
    simp [hds]
  have s2 : ∑ j, (d j * d j) * (d j * d j) = (e * e) * (e * e) + k := by
    rw [Fin.sum_univ_succ, hd0]
    simp [hds]
  have hs1 : ∑ j, d j * d j = r * (r + 1) := by
    rw [s1]
    linarith
  have hs2 : ∑ j, (d j * d j) * (d j * d j) = 2 * r * (r + 1) := by
    rw [s2, he2]
    linarith
  have hc1 : r * (r + 1) ≠ 0 := (mul_pos hr0 (by linarith)).ne'
  have hc2 : 2 * r * (r + 1) ≠ 0 := (mul_pos (mul_pos two_pos hr0) (by linarith)).ne'
  have p1 := penrose_row (fun j => d j * d j) (2 * r * (r + 1)) hs2 hc2
  have p2 := penrose_row d (r * (r + 1)) hs1 hc1
  have hBD : (Matrix.of fun (_ : Fin 1) (j : Fin (k + 1)) => d j) * diagonal d
      = Matrix.of fun (_ : Fin 1) (j : Fin (k + 1)) => d j * d j := by
    ext i j
    simp [Matrix.mul_diagonal]
  have hHb : ∀ j, (Matrix.of fun (j : Fin (k + 1)) (_ : Fin 1) => d j / (r * (r + 1))).mulVec
      (fun _ => r * (r + 1)) j = d j := by
    intro j
    show ∑ i : Fin 1, (d j / (r * (r + 1))) * (r * (r + 1)) = _
    rw [Fin.sum_univ_one]
    field_simp
  have hGb : (Matrix.of fun (j : Fin (k + 1)) (_ : Fin 1) =>
      d j * d j / (2 * r * (r + 1))).mulVec (fun _ => r * (r + 1)) 0 = (r + 1) / 2 := by
    show ∑ i : Fin 1, (d 0 * d 0 / (2 * r * (r + 1))) * (r * (r + 1)) = _
    rw [Fin.sum_univ_one, hd0, he2, div_mul_eq_mul_div, div_eq_div_iff hc2 two_ne_zero]
    ring
  have hy : ∀ j, |(Matrix.of fun (j : Fin (k + 1)) (_ : Fin 1) => d j / (r * (r + 1))).mulVec
      (fun _ => r * (r + 1)) j / d j| ≤ 1 := by
    intro j
    rw [hHb, div_self (hdpos j).ne']
    simp
  have key := (hK 1 one_pos (by omega) (Matrix.of fun (_ : Fin 1) (j : Fin (k + 1)) => d j) d
    hdpos (Matrix.of fun (j : Fin (k + 1)) (_ : Fin 1) => d j * d j / (2 * r * (r + 1)))
    (Matrix.of fun (j : Fin (k + 1)) (_ : Fin 1) => d j / (r * (r + 1)))
    (by rw [hBD]; exact p1.2) p2.2 p2.1 (fun _ => r * (r + 1)) 1 zero_le_one hy).2.2 0
  have h1 : |(Matrix.of fun (j : Fin (k + 1)) (_ : Fin 1) =>
      d j * d j / (2 * r * (r + 1))).mulVec (fun _ => r * (r + 1)) 0| ≤ K * 1 := key.1
  rw [hGb] at h1
  have h2 := le_abs_self ((r + 1) / 2)
  linarith

end OMA.P_mo_510784

open OMA.S_mo_510784 OMA.P_mo_510784 in
theorem OMA.solution : type_of% @OMA.S_mo_510784.main := by
  intro n hn
  constructor
  · exact upper n (by omega)
  · intro K hK
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact lower k (by omega) K hK

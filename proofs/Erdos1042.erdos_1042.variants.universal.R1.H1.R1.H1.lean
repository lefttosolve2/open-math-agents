import OMAReductions.R_Erdos1042_erdos_1042_variants_universal_R1_H1_R1
import Mathlib

open Polynomial Set Filter
open scoped Topology ENNReal

namespace OMA.Helpers

lemma rec_m (p : ℕ → ℝ[X]) (h0 : (p 0).natDegree = 0) (h1 : p 1 = X)
    (hr : ∀ m, p (m + 2) = X * p (m + 1) - p m) :
    ∀ m, (p (m + 1)).Monic ∧ (p (m + 1)).natDegree = m + 1 ∧ (p m).natDegree = m := fun m => by
  induction m with
  | zero => exact ⟨h1 ▸ monic_X, by rw [h1, natDegree_X], h0⟩
  | succ m ih =>
    obtain ⟨hm, hd, hd0⟩ := ih
    have hXm : (X * p (m + 1)).Monic := monic_X.mul hm
    have hXd : (X * p (m + 1)).natDegree = m + 2 := by rw [monic_X.natDegree_mul hm, natDegree_X, hd]; ring
    have hlt : (p m).natDegree < (X * p (m + 1)).natDegree := by omega
    show (p (m + 2)).Monic ∧ (p (m + 2)).natDegree = m + 2 ∧ (p (m + 1)).natDegree = m + 1
    rw [hr m]; exact ⟨hXm.sub_of_left (degree_lt_degree hlt), by rw [natDegree_sub_eq_left_of_natDegree_lt hlt, hXd], hd⟩

lemma cC_m (m : ℕ) : (Chebyshev.C ℝ ((m + 1 : ℕ) : ℤ)).Monic ∧ (Chebyshev.C ℝ ((m + 1 : ℕ) : ℤ)).natDegree = m + 1 :=
  let h := rec_m (fun j : ℕ => Chebyshev.C ℝ j) (by simp [Chebyshev.C_zero]) (by simp [Chebyshev.C_one])
    (fun j => by have := Chebyshev.C_add_two ℝ (j : ℤ); push_cast; exact this) m
  ⟨h.1, h.2.1⟩

lemma cS_m (m : ℕ) : (Chebyshev.S ℝ (m : ℤ)).Monic ∧ (Chebyshev.S ℝ (m : ℤ)).natDegree = m := by
  cases m with
  | zero => simp [Chebyshev.S_zero]
  | succ m =>
    have h := rec_m (fun j : ℕ => Chebyshev.S ℝ j) (by simp [Chebyshev.S_zero]) (by simp [Chebyshev.S_one])
      (fun j => by have := Chebyshev.S_add_two ℝ (j : ℤ); push_cast; exact this) m
    exact ⟨h.1, h.2.1⟩

lemma pell (m : ℕ) (x : ℝ) (hx0 : 0 ≤ x) (hx4 : x ≤ 4) :
    ((Chebyshev.C ℝ ((m + 1 : ℕ) : ℤ)).eval (x - 2)) ^ 2 + (x * (4 - x)) * ((Chebyshev.S ℝ (m : ℤ)).eval (x - 2)) ^ 2 = 4 := by
  set θ := Real.arccos ((x - 2) / 2)
  have hc : Real.cos θ = (x - 2) / 2 := Real.cos_arccos (by linarith) (by linarith)
  have hu : x * (4 - x) = 4 * Real.sin θ ^ 2 := by have := Real.sin_sq_add_cos_sq θ; rw [hc] at this; nlinarith
  have hC := Chebyshev.C_two_mul_real_cos θ ((m + 1 : ℕ) : ℤ)
  have hS := Chebyshev.S_two_mul_real_cos θ (m : ℤ)
  push_cast at hC hS ⊢
  rw [hu, show x - 2 = 2 * Real.cos θ by rw [hc]; ring, hC]
  have key : 4 * Real.sin θ ^ 2 * ((Chebyshev.S ℝ (m : ℤ)).eval (2 * Real.cos θ)) ^ 2 = 4 * Real.sin (((m : ℝ) + 1) * θ) ^ 2 := by rw [← hS]; ring
  rw [key]; linear_combination 4 * Real.sin_sq_add_cos_sq (((m : ℝ) + 1) * θ)

lemma node_ex {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 4) :
    ∃ m : ℕ, ∃ θ : ℝ, 0 < θ ∧ θ < Real.pi ∧ Real.sin (((m : ℝ) + 1) * θ) = 0 ∧
      a < 2 + 2 * Real.cos θ ∧ 2 + 2 * Real.cos θ < b := by
  set α := Real.arccos ((b - 2) / 2); set β := Real.arccos ((a - 2) / 2)
  have hαβ : α < β := Real.arccos_lt_arccos (by linarith) (by linarith) (by linarith)
  have hα0 := Real.arccos_nonneg ((b - 2) / 2); have hβπ := Real.arccos_le_pi ((a - 2) / 2)
  have hcα : Real.cos α = (b - 2) / 2 := Real.cos_arccos (by linarith) (by linarith)
  have hcβ : Real.cos β = (a - 2) / 2 := Real.cos_arccos (by linarith) (by linarith)
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.pi / (β - α))
  set N : ℝ := (m : ℝ) + 1
  have hN : 0 < N := by positivity
  have hpi := Real.pi_pos
  have hst : Real.pi / N < β - α := (div_lt_iff₀ hN).2 (by rw [div_lt_iff₀ (by linarith)] at hm; nlinarith)
  set y := α * N / Real.pi; set k : ℕ := ⌊y⌋₊ + 1
  have hk1 : y < k := by simp only [k]; push_cast; linarith [Nat.lt_floor_add_one y]
  have hk2 : (k : ℝ) ≤ y + 1 := by simp only [k]; push_cast; linarith [Nat.floor_le (show 0 ≤ y by positivity)]
  have hay : α * N = y * Real.pi := by dsimp [y]; field_simp
  have hθ1 : α < k * Real.pi / N := (lt_div_iff₀ hN).2 (by rw [hay]; nlinarith)
  have hθ2 : k * Real.pi / N < β := by
    have : k * Real.pi / N ≤ α + Real.pi / N := (div_le_iff₀ hN).2 (by rw [add_mul, div_mul_cancel₀ _ hN.ne', hay]; nlinarith)
    linarith
  refine ⟨m, k * Real.pi / N, by linarith, by linarith, ?_, ?_, ?_⟩
  · rw [show ((m : ℝ) + 1) * (k * Real.pi / N) = (k : ℕ) * Real.pi by dsimp [N]; field_simp]; exact Real.sin_nat_mul_pi k
  · linarith [Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) hβπ hθ2]
  · linarith [Real.cos_lt_cos_of_nonneg_of_le_pi hα0 (by linarith) hθ1]

lemma cC_le (M : ℤ) (y : ℝ) (hy : |y| ≤ 2) : |(Chebyshev.C ℝ M).eval y| ≤ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hy
  set φ := Real.arccos (y / 2)
  rw [show y = 2 * Real.cos φ by rw [Real.cos_arccos (by linarith) (by linarith)]; ring, Chebyshev.C_two_mul_real_cos, abs_mul, abs_two]
  linarith [Real.abs_cos_le_one ((M : ℝ) * φ)]

set_option maxHeartbeats 800000 in
lemma good_poly {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 4) :
    ∃ (k : ℕ) (Q : ℝ[X]) (ρ : ℝ), 0 < k ∧ Q.Monic ∧ Q.natDegree = k ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ x : ℝ, (x ∈ Icc 0 a ∨ x ∈ Icc b 4) → |Q.eval x| ≤ ρ := by
  obtain ⟨m, θ, hθ0, hθπ, hsin, hxa, hxb⟩ := node_ex ha hab hb
  set xs := 2 + 2 * Real.cos θ
  set Pn := (Chebyshev.C ℝ ((m + 1 : ℕ) : ℤ)).comp (X - C 2)
  set Sp := (Chebyshev.S ℝ (m : ℤ)).comp (X - C 2)
  set ω := X * (X - C 4) * Sp
  have hX2 : (X - C (2 : ℝ)).Monic ∧ (X - C (2 : ℝ)).natDegree = 1 := ⟨monic_X_sub_C 2, natDegree_X_sub_C 2⟩
  have hPn : Pn.Monic ∧ Pn.natDegree = m + 1 := let ⟨h1, h2⟩ := cC_m m; ⟨h1.comp hX2.1 (by rw [hX2.2]; norm_num), by rw [natDegree_comp, h2, hX2.2, mul_one]⟩
  have hSp : Sp.Monic ∧ Sp.natDegree = m := let ⟨h1, h2⟩ := cS_m m; ⟨h1.comp hX2.1 (by rw [hX2.2]; norm_num), by rw [natDegree_comp, h2, hX2.2, mul_one]⟩
  have hω : ω.Monic ∧ ω.natDegree = m + 2 := by
    have h1 : (X * (X - C (4 : ℝ))).Monic := monic_X.mul (monic_X_sub_C 4)
    exact ⟨h1.mul hSp.1, by rw [h1.natDegree_mul hSp.1, monic_X.natDegree_mul (monic_X_sub_C 4), natDegree_X, natDegree_X_sub_C, hSp.2]; ring⟩
  have hSz : Sp.eval xs = 0 := by
    have hS := Chebyshev.S_two_mul_real_cos θ (m : ℤ); push_cast at hS; rw [hsin] at hS
    simp only [Sp, eval_comp, eval_sub, eval_X, eval_C, show xs - 2 = 2 * Real.cos θ by dsimp [xs]; ring]
    exact (mul_eq_zero.1 hS).resolve_right (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ).ne'
  set W := ω /ₘ (X - C xs)
  have hW : (X - C xs) * W = ω := mul_divByMonic_eq_iff_isRoot.2 (by simp [IsRoot, ω, hSz])
  have hWm : W.Monic := (monic_X_sub_C xs).of_mul_monic_left (hW.symm ▸ hω.1)
  have hWd : W.natDegree = m + 1 := by have := (monic_X_sub_C xs).natDegree_mul hWm; rw [hW, hω.2, natDegree_X_sub_C] at this; omega
  set h := min (xs - a) (b - xs); have hh : 0 < h := lt_min (by linarith) (by linarith)
  set ε := h ^ 2 / (h ^ 2 + 4); have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hεe : ε * (h ^ 2 + 4) = h ^ 2 := by dsimp [ε]; field_simp
  set T := Pn + C ε * (W - Pn)
  have hdeg : (C ε * (W - Pn)).degree < Pn.degree := by
    rw [degree_C_mul hε0.ne']
    have hd : W.degree = Pn.degree := by rw [degree_eq_natDegree hWm.ne_zero, degree_eq_natDegree hPn.1.ne_zero, hWd, hPn.2]
    exact hd ▸ degree_sub_lt_left hd hWm.ne_zero (by rw [hWm.leadingCoeff, hPn.1.leadingCoeff])
  have hT : T.Monic ∧ T.natDegree = m + 1 := ⟨hPn.1.add_of_left hdeg, by rw [natDegree_add_eq_left_of_degree_lt hdeg, hPn.2]⟩
  have hTb : ∀ x, (x ∈ Icc 0 a ∨ x ∈ Icc b 4) → T.eval x ^ 2 ≤ 4 * (1 - ε) := fun x hx => by
    have hx0 : 0 ≤ x := hx.elim (fun h => h.1) (fun h => by linarith [h.1])
    have hx4 : x ≤ 4 := hx.elim (fun h => by linarith [h.2]) (fun h => h.2)
    have hd2 : h ^ 2 ≤ (x - xs) ^ 2 := hx.elim (fun h' => by have : h ≤ xs - x := (min_le_left _ _).trans (by linarith [h'.2]); nlinarith)
      (fun h' => by have : h ≤ x - xs := (min_le_right _ _).trans (by linarith [h'.1]); nlinarith)
    have hpell := pell m x hx0 hx4
    have hWx' : (x - xs) * W.eval x = -(x * (4 - x) * Sp.eval x) := by
      have := congrArg (eval x) hW; simp only [ω, eval_mul, eval_sub, eval_X, eval_C] at this; linarith
    have hu4 : x * (4 - x) ≤ 4 := by nlinarith [sq_nonneg (x - 2)]
    have hu0 : 0 ≤ x * (4 - x) := mul_nonneg hx0 (by linarith)
    simp only [T, eval_add, eval_mul, eval_sub, eval_C]
    have hPx : Pn.eval x = (Chebyshev.C ℝ ((m + 1 : ℕ) : ℤ)).eval (x - 2) := by simp [Pn, eval_comp]
    have hSx : Sp.eval x = (Chebyshev.S ℝ (m : ℤ)).eval (x - 2) := by simp [Sp, eval_comp]
    rw [← hPx, ← hSx] at hpell; clear hPx hSx
    generalize Pn.eval x = P at hpell ⊢; generalize Sp.eval x = S at hpell hWx' ⊢
    generalize W.eval x = Wv at hWx' ⊢; generalize x - xs = d at hWx' hd2 ⊢; generalize x * (4 - x) = u at hpell hWx' hu4 hu0 ⊢
    have e1 : d * (P + ε * (Wv - P)) = (1 - ε) * d * P - ε * u * S := by linear_combination ε * hWx'
    have e2 : ((1 - ε) ^ 2 * d ^ 2 + ε ^ 2 * u) * (P ^ 2 + u * S ^ 2) - (d * (P + ε * (Wv - P))) ^ 2 = u * ((1 - ε) * d * S + ε * P) ^ 2 := by rw [e1]; ring
    have e3 : (d * (P + ε * (Wv - P))) ^ 2 ≤ 4 * ((1 - ε) ^ 2 * d ^ 2 + ε ^ 2 * u) := by rw [hpell] at e2; nlinarith [mul_nonneg hu0 (sq_nonneg ((1 - ε) * d * S + ε * P))]
    have e5 : ε * u ≤ (1 - ε) * d ^ 2 := le_of_mul_le_mul_right (by
      have h1 : (1 - ε) * (h ^ 2 + 4) = 4 := by linarith [hεe]
      have hA : ε * u * (h ^ 2 + 4) = h ^ 2 * u := by linear_combination u * hεe
      have hB : (1 - ε) * d ^ 2 * (h ^ 2 + 4) = 4 * d ^ 2 := by linear_combination d ^ 2 * h1
      nlinarith [mul_le_mul_of_nonneg_left hu4 (sq_nonneg h)]) (by positivity : 0 < h ^ 2 + 4)
    have e4 : (1 - ε) ^ 2 * d ^ 2 + ε ^ 2 * u ≤ (1 - ε) * d ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left e5 hε0.le]
    exact le_of_mul_le_mul_left (by nlinarith [show d ^ 2 * (P + ε * (Wv - P)) ^ 2 = (d * (P + ε * (Wv - P))) ^ 2 by ring]) (lt_of_lt_of_le (by positivity) hd2)
  set l := 1 - ε / 2
  have hl0 : 0 < l := by dsimp [l]; linarith
  have hl1 : l < 1 := by dsimp [l]; linarith
  have hTl x (hx : x ∈ Icc 0 a ∨ x ∈ Icc b 4) : |1 / l * T.eval x| ≤ 2 := by
    have h2 : T.eval x ^ 2 ≤ (2 * l) ^ 2 := by dsimp [l]; nlinarith [hTb x hx]
    have h3 : |T.eval x| ≤ 2 * l := by have := sq_le_sq.1 h2; rwa [abs_of_pos (by linarith : 0 < 2 * l)] at this
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / l), one_div, inv_mul_le_iff₀ hl0]; linarith
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hl1
  obtain ⟨j, rfl⟩ : ∃ j, M = j + 1 := ⟨M - 1, by cases M with | zero => simp at hM; norm_num at hM | succ _ => omega⟩
  set inn := C (1 / l) * T
  have hi : inn.natDegree = m + 1 ∧ inn.leadingCoeff = 1 / l := ⟨by rw [natDegree_C_mul (by positivity), hT.2], by rw [leadingCoeff_mul, leadingCoeff_C, hT.1.leadingCoeff, mul_one]⟩
  obtain ⟨hCm, hCd⟩ := cC_m j
  set Q := C (l ^ (j + 1)) * (Chebyshev.C ℝ ((j + 1 : ℕ) : ℤ)).comp inn
  refine ⟨(j + 1) * (m + 1), Q, 2 * l ^ (j + 1), by positivity, ?_, ?_, by positivity, by linarith, fun x hx => ?_⟩
  · show Q.leadingCoeff = 1
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp (by rw [hi.1]; omega), hCm.leadingCoeff, hi.2, hCd, one_mul, ← mul_pow, mul_one_div_cancel hl0.ne', one_pow]
  · rw [natDegree_C_mul (by positivity), natDegree_comp, hCd, hi.1]
  · simp only [Q, inn, eval_mul, eval_C, eval_comp, abs_mul, abs_of_pos (pow_pos hl0 (j + 1))]
    nlinarith [cC_le ((j + 1 : ℕ) : ℤ) _ (hTl x hx), pow_pos hl0 (j + 1)]

lemma vdm_bd {n : ℕ} {G : Set ℂ} (P : ℕ → ℂ[X]) (hP : ∀ j, (P j).Monic ∧ (P j).natDegree = j)
    (B : ℕ → ℝ) (hB0 : ∀ j, 0 < B j) (hB : ∀ j, ∀ z ∈ G, ‖(P j).eval z‖ ≤ B j) (z : Fin n → ℂ) (hz : ∀ i, z i ∈ G) :
    ‖(Matrix.vandermonde z).det‖ ≤ n.factorial * ∏ j : Fin n, B j := by
  classical
  have hdet := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde z (fun j : Fin n => P j) (fun j => (hP j).2) (fun j => (hP j).1)
  let N : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => (P j).eval (z i) / (B j : ℂ)
  rw [hdet, show Matrix.of (fun i j : Fin n => (P j).eval (z i)) = Matrix.of (fun i j : Fin n => (B j : ℂ) * N i j) by
    ext i j; simp only [N, Matrix.of_apply]; have : (B j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hB0 j).ne'; field_simp, Matrix.det_mul_row]
  have hN : ∀ i j, (IsAbsoluteValue.toAbsoluteValue (norm : ℂ → ℝ)) (N i j) ≤ 1 := fun i j => by
    change ‖(P j).eval (z i) / (B j : ℂ)‖ ≤ 1
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hB0 j), div_le_one (hB0 j)]; exact hB j _ (hz i)
  have hle := Matrix.det_le hN
  change ‖N.det‖ ≤ _ at hle; simp only [Fintype.card_fin, one_pow, nsmul_eq_mul, mul_one] at hle
  rw [norm_mul, norm_prod, Finset.prod_congr rfl fun j _ => by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hB0 j)], mul_comm]
  exact mul_le_mul_of_nonneg_right hle (Finset.prod_nonneg fun j _ => (hB0 j).le)

lemma td_lt {G : Set ℂ} {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 4)
    (hsub : G ⊆ (Complex.ofReal '' Icc 0 a) ∪ (Complex.ofReal '' Icc b 4)) : Erdos1042.transfiniteDiameter G < 1 := by
  obtain ⟨k, Q, ρ, hk, hQm, hQd, hρ0, hρ1, hQb⟩ := good_poly ha hab hb
  set Qc := Q.map (algebraMap ℝ ℂ)
  have hQcm : Qc.Monic := hQm.map _; have hQcd : Qc.natDegree = k := by rw [natDegree_map, hQd]
  set P : ℕ → ℂ[X] := fun j => Qc ^ (j / k) * X ^ (j % k)
  have hP j : (P j).Monic ∧ (P j).natDegree = j := ⟨(hQcm.pow _).mul (monic_X_pow _), by
    simp only [P]; rw [(hQcm.pow _).natDegree_mul (monic_X_pow _), hQcm.natDegree_pow, natDegree_X_pow, hQcd]; exact Nat.div_add_mod' j k⟩
  set B : ℕ → ℝ := fun j => 4 ^ k * ρ ^ (j / k)
  have hB j z (hz : z ∈ G) : ‖(P j).eval z‖ ≤ B j := by
    obtain ⟨x, hx, rfl⟩ : ∃ x : ℝ, (x ∈ Icc 0 a ∨ x ∈ Icc b 4) ∧ z = x :=
      (hsub hz).elim (fun ⟨x, h, e⟩ => ⟨x, .inl h, e.symm⟩) fun ⟨x, h, e⟩ => ⟨x, .inr h, e.symm⟩
    have hx0 : 0 ≤ x := hx.elim (fun h => h.1) (fun h => by linarith [h.1])
    have hx4 : x ≤ 4 := hx.elim (fun h => by linarith [h.2]) (fun h => h.2)
    have hQx : Qc.eval (x : ℂ) = ((Q.eval x : ℝ) : ℂ) := by simp only [Qc, eval_map]; exact eval₂_at_apply (algebraMap ℝ ℂ) x
    simp only [P, B, eval_mul, eval_pow, eval_X, norm_mul, norm_pow, hQx, Complex.norm_real, Real.norm_eq_abs]
    have h2 : |x| ^ (j % k) ≤ 4 ^ k := by rw [abs_of_nonneg hx0]; exact (pow_le_pow_left₀ hx0 hx4 _).trans (pow_le_pow_right₀ (by norm_num) (Nat.mod_lt j hk).le)
    rw [mul_comm (4 ^ k)]; exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hQb x hx) _) h2 (by positivity) (by positivity)
  set c : ℝ := 4 ^ k / ρ; have hc : 0 < c := by positivity
  have hnd n (hn : 2 ≤ n) : Erdos1042.nthDiameter G n ≤ ENNReal.ofReal (((c * n) ^ n) ^ (1 / ((n.choose 2 : ℕ) : ℝ)) * ρ ^ (1 / (k : ℝ))) := by
    refine iSup_le fun z => iSup_le fun hz => ?_
    have hD : (0 : ℝ) < (n.choose 2 : ℕ) := by exact_mod_cast Nat.choose_pos hn
    have hev : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, edist (z i) (z j)) = ENNReal.ofReal ‖(Matrix.vandermonde z).det‖ := by
      rw [Matrix.det_vandermonde, norm_prod, ENNReal.ofReal_prod_of_nonneg fun _ _ => norm_nonneg _]
      exact Finset.prod_congr rfl fun i _ => by
        rw [norm_prod, ENNReal.ofReal_prod_of_nonneg fun _ _ => norm_nonneg _]
        exact Finset.prod_congr rfl fun j _ => by rw [edist_dist, dist_eq_norm, norm_sub_rev]
    rw [hev, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    set D := n.choose 2; set Sm := ∑ j : Fin n, (j : ℕ) / k
    have hsum : D ≤ k * Sm + n * k := by
      have hg : ∑ j : Fin n, (j : ℕ) = D := by rw [Fin.sum_univ_eq_sum_range (fun j => j) n, Finset.sum_range_id]; exact (Nat.choose_two_right n).symm
      calc D = ∑ j : Fin n, (j : ℕ) := hg.symm
        _ ≤ ∑ j : Fin n, (k * ((j : ℕ) / k) + k) := Finset.sum_le_sum fun j _ => by have := Nat.lt_div_mul_add (a := (j : ℕ)) hk; rw [mul_comm k]; omega
        _ = k * Sm + n * k := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [Sm]
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    have hSm : (D : ℝ) / k - n ≤ Sm := by
      have : (D : ℝ) ≤ k * Sm + n * k := by exact_mod_cast hsum
      rw [sub_le_iff_le_add, div_le_iff₀ hkR]; linarith
    have hprod : ∏ j : Fin n, B j = 4 ^ (k * n) * ρ ^ Sm := by simp [B, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Sm, pow_mul]
    have hρS : ρ ^ Sm ≤ ρ ^ ((D : ℝ) / k) / ρ ^ n := by
      rw [← Real.rpow_natCast ρ Sm, ← Real.rpow_natCast ρ n, ← Real.rpow_sub hρ0]; exact Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1.le hSm
    have key : (n.factorial : ℝ) * ∏ j : Fin n, B j ≤ (c * n) ^ n * ρ ^ ((D : ℝ) / k) := by
      rw [hprod]
      calc _ ≤ (n : ℝ) ^ n * (4 ^ (k * n) * (ρ ^ ((D : ℝ) / k) / ρ ^ n)) :=
            mul_le_mul (by exact_mod_cast Nat.factorial_le_pow n) (mul_le_mul_of_nonneg_left hρS (by positivity)) (by positivity) (by positivity)
        _ = (c * n) ^ n * ρ ^ ((D : ℝ) / k) := by dsimp [c]; rw [mul_pow, div_pow, ← pow_mul]; field_simp
    calc ‖(Matrix.vandermonde z).det‖ ^ (1 / (D : ℝ))
        ≤ ((c * n) ^ n * ρ ^ ((D : ℝ) / k)) ^ (1 / (D : ℝ)) :=
          Real.rpow_le_rpow (norm_nonneg _) ((vdm_bd P hP B (fun _ => by positivity) hB z hz).trans key) (by positivity)
      _ = ((c * n) ^ n) ^ (1 / (D : ℝ)) * ρ ^ (1 / (k : ℝ)) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hρ0.le]; congr 2; field_simp
  have hrl : Tendsto (fun n : ℕ => ((c * n) ^ n) ^ (1 / ((n.choose 2 : ℕ) : ℝ))) atTop (𝓝 1) := by
    have hlog : Tendsto (fun n : ℕ => Real.log (c * n) / ((n : ℝ) - 1)) atTop (𝓝 0) :=
      ((Real.tendsto_pow_log_div_mul_add_atTop (1 / c) (-1) 1 (by positivity)).comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).congr fun n => by
        simp only [Function.comp_apply, pow_one]; congr 1; field_simp; ring
    have hexp : Tendsto (fun n : ℕ => Real.exp (2 * (Real.log (c * n) / ((n : ℝ) - 1)))) atTop (𝓝 1) := by
      simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp (by simpa using hlog.const_mul 2)
    refine hexp.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Real.rpow_def_of_pos (by positivity), Real.log_pow, Nat.cast_choose_two]
    have : (n : ℝ) - 1 ≠ 0 := by linarith
    have : (n : ℝ) ≠ 0 := by linarith
    congr 1; field_simp
  set r := ρ ^ (1 / (k : ℝ))
  have hg : Tendsto (fun n : ℕ => ENNReal.ofReal (((c * n) ^ n) ^ (1 / ((n.choose 2 : ℕ) : ℝ)) * r)) atTop (𝓝 (ENNReal.ofReal r)) :=
    (ENNReal.continuous_ofReal.tendsto r).comp (by simpa using hrl.mul_const r)
  have hle : Erdos1042.transfiniteDiameter G ≤ ENNReal.ofReal r := by
    unfold Erdos1042.transfiniteDiameter; rw [← hg.limsup_eq]
    exact limsup_le_limsup ((eventually_ge_atTop 2).mono hnd)
  exact hle.trans_lt (ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (Real.rpow_lt_one hρ0.le hρ1 (by positivity)))

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1042_erdos_1042_variants_universal_R1_H1_R1.H1 := by
  intro G r _ hcap _ _ a b ha hab hb hsub _ _
  have h := OMA.Helpers.td_lt ha hab hb hsub; rw [hcap] at h; exact (lt_irrefl _ h).elim

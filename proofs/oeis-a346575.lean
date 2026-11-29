import OMAStatements.S_oeis_a346575
import Mathlib

namespace OMA.A346575Proof

open OMA.S_oeis_a346575
open MeasureTheory

/-! ### Part 1: Gram-matrix / Cholesky characterization of IsTetra -/

private def g11 (w : Fin 6 → ℝ) : ℝ := 2 * (w 0) ^ 2
private def g22 (w : Fin 6 → ℝ) : ℝ := 2 * (w 1) ^ 2
private def g33 (w : Fin 6 → ℝ) : ℝ := 2 * (w 2) ^ 2
private def g12 (w : Fin 6 → ℝ) : ℝ := (w 0) ^ 2 + (w 1) ^ 2 - (w 3) ^ 2
private def g13 (w : Fin 6 → ℝ) : ℝ := (w 0) ^ 2 + (w 2) ^ 2 - (w 4) ^ 2
private def g23 (w : Fin 6 → ℝ) : ℝ := (w 1) ^ 2 + (w 2) ^ 2 - (w 5) ^ 2

private def minor2 (w : Fin 6 → ℝ) : ℝ :=
  g11 w * g22 w - (g12 w) ^ 2

private def minor3 (w : Fin 6 → ℝ) : ℝ :=
  g11 w * (g22 w * g33 w - (g23 w) ^ 2) -
  g12 w * (g12 w * g33 w - g23 w * g13 w) +
  g13 w * (g12 w * g23 w - g22 w * g13 w)

private def GramPD (w : Fin 6 → ℝ) : Prop :=
  0 < w 0 ∧ 0 < minor2 w ∧ 0 < minor3 w

private lemma minor2_scale (t : ℝ) (w : Fin 6 → ℝ) :
    minor2 (fun i => t * w i) = t ^ 4 * minor2 w := by
  unfold minor2 g11 g22 g12
  ring

private lemma minor3_scale (t : ℝ) (w : Fin 6 → ℝ) :
    minor3 (fun i => t * w i) = t ^ 6 * minor3 w := by
  unfold minor3 g11 g22 g33 g12 g13 g23
  ring

private lemma gramPD_scale {t : ℝ} (ht : 0 < t) (w : Fin 6 → ℝ) :
    GramPD (fun i => t * w i) ↔ GramPD w := by
  unfold GramPD
  rw [minor2_scale, minor3_scale]
  have ht4 : 0 < t ^ 4 := pow_pos ht 4
  have ht6 : 0 < t ^ 6 := pow_pos ht 6
  constructor
  · rintro ⟨h0, h2, h3⟩
    exact ⟨pos_of_mul_pos_right h0 ht.le, pos_of_mul_pos_right h2 ht4.le,
      pos_of_mul_pos_right h3 ht6.le⟩
  · rintro ⟨h0, h2, h3⟩
    exact ⟨mul_pos ht h0, mul_pos ht4 h2, mul_pos ht6 h3⟩

private lemma inner_eq_sum_fin3 (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_three, mul_comm]

private lemma norm_sq_eq_sum_fin3 (u : EuclideanSpace ℝ (Fin 3)) :
    ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum_fin3]
  ring

private lemma dist_sq_eq_norm_sub_sq (p q : EuclideanSpace ℝ (Fin 3)) :
    dist p q ^ 2 = ‖p - q‖ ^ 2 := by
  rw [dist_eq_norm]

private lemma two_inner_eq_norm_sq (u v : EuclideanSpace ℝ (Fin 3)) :
    2 * inner ℝ u v = ‖u‖ ^ 2 + ‖v‖ ^ 2 - ‖u - v‖ ^ 2 := by
  have h := norm_sub_sq_real u v
  linarith

private lemma tetra_imp_gramPD {w : Fin 6 → ℝ}
    (hP : ∃ P : Fin 4 → EuclideanSpace ℝ (Fin 3),
      AffineIndependent ℝ P ∧ ∀ e : Fin 6, dist (P (edge e).1) (P (edge e).2) = w e) :
    GramPD w := by
  rcases hP with ⟨P, hind, hdist⟩
  have hli : LinearIndependent ℝ (fun i : Fin 3 => P i.succ - P 0) := by
    have h1 := (affineIndependent_iff_linearIndependent_vsub ℝ P (0 : Fin 4)).mp hind
    have h2 : (fun i : Fin 3 => P i.succ - P 0) =
        (fun j : {x : Fin 4 // x ≠ 0} => P j.1 -ᵥ P 0) ∘
          (fun i : Fin 3 => ⟨i.succ, Fin.succ_ne_zero i⟩) := by
      ext i; rfl
    rw [h2]
    refine h1.comp _ ?_
    intro a b hab
    exact Fin.succ_injective _ (congrArg Subtype.val hab)
  set u : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i => P i.succ - P 0
  have hu0 : ‖u 0‖ = w 0 := by
    have h := hdist 0
    simp only [edge, Matrix.cons_val_zero, dist_eq_norm] at h
    change ‖P 1 - P 0‖ = w 0
    rw [norm_sub_rev]; exact h
  have hu1 : ‖u 1‖ = w 1 := by
    have h := hdist 1
    simp only [edge, Matrix.cons_val_one, Matrix.head_cons, dist_eq_norm] at h
    change ‖P 2 - P 0‖ = w 1
    rw [norm_sub_rev]; exact h
  have hu2 : ‖u 2‖ = w 2 := by
    have h := hdist 2
    simp only [edge, Matrix.cons_val_two, Matrix.head_cons, dist_eq_norm] at h
    change ‖P 3 - P 0‖ = w 2
    rw [norm_sub_rev]; exact h
  have hu01 : ‖u 0 - u 1‖ = w 3 := by
    have : u 0 - u 1 = P 1 - P 2 := by simp [u]
    rw [this]; simpa [edge, dist_eq_norm] using hdist 3
  have hu02 : ‖u 0 - u 2‖ = w 4 := by
    have : u 0 - u 2 = P 1 - P 3 := by simp [u]
    rw [this]; simpa [edge, dist_eq_norm] using hdist 4
  have hu12 : ‖u 1 - u 2‖ = w 5 := by
    have : u 1 - u 2 = P 2 - P 3 := by simp [u]
    rw [this]; simpa [edge, dist_eq_norm] using hdist 5
  have hg11 : 2 * inner ℝ (u 0) (u 0) = g11 w := by
    rw [real_inner_self_eq_norm_sq, hu0]; rfl
  have hg22 : 2 * inner ℝ (u 1) (u 1) = g22 w := by
    rw [real_inner_self_eq_norm_sq, hu1]; rfl
  have hg33 : 2 * inner ℝ (u 2) (u 2) = g33 w := by
    rw [real_inner_self_eq_norm_sq, hu2]; rfl
  have hg12 : 2 * inner ℝ (u 0) (u 1) = g12 w := by
    rw [two_inner_eq_norm_sq, hu0, hu1, hu01]; rfl
  have hg13 : 2 * inner ℝ (u 0) (u 2) = g13 w := by
    rw [two_inner_eq_norm_sq, hu0, hu2, hu02]; rfl
  have hg23 : 2 * inner ℝ (u 1) (u 2) = g23 w := by
    rw [two_inner_eq_norm_sq, hu1, hu2, hu12]; rfl
  have hw0 : 0 < w 0 := by
    rw [← hu0]
    exact norm_pos_iff.mpr (hli.ne_zero 0)
  have hm2 : 0 < minor2 w := by
    have hne : g11 w • u 1 - g12 w • u 0 ≠ 0 := by
      intro hzero
      have hcomb := Fintype.linearIndependent_iff.mp hli ![-g12 w, g11 w, 0] (by
        simp [Fin.sum_univ_three, sub_eq_add_neg, add_comm] at hzero ⊢
        exact hzero) 1
      have hg11_pos : 0 < g11 w := by unfold g11; positivity
      simp at hcomb
      linarith
    have hpos : 0 < ‖g11 w • u 1 - g12 w • u 0‖ ^ 2 := by positivity
    have hnorm : ‖g11 w • u 1 - g12 w • u 0‖ ^ 2 = g11 w * minor2 w / 2 := by
      rw [← real_inner_self_eq_norm_sq]
      rw [inner_sub_left, inner_sub_right, inner_sub_right]
      simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      have hsym : inner ℝ (u 1) (u 0) = inner ℝ (u 0) (u 1) := real_inner_comm _ _
      rw [hsym]
      have hi11 : inner ℝ (u 0) (u 0) = g11 w / 2 := by linarith
      have hi22 : inner ℝ (u 1) (u 1) = g22 w / 2 := by linarith
      have hi12 : inner ℝ (u 0) (u 1) = g12 w / 2 := by linarith
      rw [hi11, hi22, hi12]
      unfold minor2
      ring
    have hg11_pos : 0 < g11 w := by unfold g11; positivity
    nlinarith
  have hm3 : 0 < minor3 w := by
    set A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => u i j
    have hdet_ne' : A.det ≠ 0 := by
      by_contra h0
      have h0' : A.transpose.det = 0 := by rw [Matrix.det_transpose]; exact h0
      obtain ⟨c, hcne, hcv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0'
      have hsum : ∑ i : Fin 3, c i • u i = 0 := by
        ext j
        have hj := congrFun hcv j
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, A, Matrix.of_apply,
          Pi.zero_apply, Fin.sum_univ_three] at hj
        simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.zero_apply]
        linarith
      have hall := Fintype.linearIndependent_iff.mp hli c hsum
      exact hcne (funext hall)
    have hprod : (2 : ℝ) • (A * A.transpose) =
        !![g11 w, g12 w, g13 w; g12 w, g22 w, g23 w; g13 w, g23 w, g33 w] := by
      ext i j
      have hmul : ((2 : ℝ) • (A * A.transpose)) i j = 2 * inner ℝ (u i) (u j) := by
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
          A, Matrix.of_apply, Fin.sum_univ_three]
        rw [inner_eq_sum_fin3]
      rw [hmul]
      fin_cases i <;> fin_cases j <;> simp
      · simpa [real_inner_self_eq_norm_sq] using hg11
      · exact hg12
      · exact hg13
      · rw [real_inner_comm]; exact hg12
      · simpa [real_inner_self_eq_norm_sq] using hg22
      · exact hg23
      · rw [real_inner_comm]; exact hg13
      · rw [real_inner_comm]; exact hg23
      · simpa [real_inner_self_eq_norm_sq] using hg33
    have hdet_eq : minor3 w = 8 * A.det ^ 2 := by
      have h1 : ((2 : ℝ) • (A * A.transpose)).det = (2 : ℝ) ^ 3 * (A * A.transpose).det := by
        rw [Matrix.det_smul, Fintype.card_fin]
      rw [Matrix.det_mul, Matrix.det_transpose] at h1
      rw [hprod, Matrix.det_fin_three] at h1
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at h1
      unfold minor3
      linarith
    rw [hdet_eq]
    have hsq : 0 < A.det ^ 2 := sq_pos_of_ne_zero hdet_ne'
    linarith
  exact ⟨hw0, hm2, hm3⟩

private lemma gramPD_imp_tetra {w : Fin 6 → ℝ} (hw : ∀ i, 0 ≤ w i) (hpd : GramPD w) :
    ∃ P : Fin 4 → EuclideanSpace ℝ (Fin 3),
      AffineIndependent ℝ P ∧ ∀ e : Fin 6, dist (P (edge e).1) (P (edge e).2) = w e := by
  rcases hpd with ⟨hw0, hm2, hm3⟩
  set x1 : ℝ := w 0
  set x2 : ℝ := g12 w / (2 * w 0)
  set y2 : ℝ := Real.sqrt (minor2 w / (4 * (w 0) ^ 2))
  set x3 : ℝ := g13 w / (2 * w 0)
  set y3 : ℝ := (g11 w * g23 w - g12 w * g13 w) / (2 * w 0 * Real.sqrt (minor2 w))
  set z3 : ℝ := Real.sqrt (minor3 w / (2 * minor2 w))
  have hx1_pos : 0 < x1 := hw0
  have hy2_pos : 0 < y2 := Real.sqrt_pos.mpr (by positivity)
  have hz3_pos : 0 < z3 := Real.sqrt_pos.mpr (by positivity)
  let mkPt : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun a b c => (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![a, b, c]
  let P : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
    ![mkPt 0 0 0, mkPt x1 0 0, mkPt x2 y2 0, mkPt x3 y3 z3]
  have hmk : ∀ a b c a' b' c' : ℝ,
      dist (mkPt a b c) (mkPt a' b' c') ^ 2 = (a - a') ^ 2 + (b - b') ^ 2 + (c - c') ^ 2 := by
    intro a b c a' b' c'
    rw [dist_eq_norm, norm_sq_eq_sum_fin3]
    simp [mkPt]
  have hdist_sq : ∀ e : Fin 6, dist (P (edge e).1) (P (edge e).2) ^ 2 = (w e) ^ 2 := by
    have hsqrt_m2 : Real.sqrt (minor2 w) ^ 2 = minor2 w := Real.sq_sqrt hm2.le
    have hsqrt_m2_ne : Real.sqrt (minor2 w) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hm2)
    have hsq_y2 : y2 ^ 2 = minor2 w / (4 * (w 0) ^ 2) := Real.sq_sqrt (by positivity)
    have hsq_z3 : z3 ^ 2 = minor3 w / (2 * minor2 w) := Real.sq_sqrt (by positivity)
    have hy2_eq : y2 = Real.sqrt (minor2 w) / (2 * w 0) := by
      have h1 : (Real.sqrt (minor2 w) / (2 * w 0)) ^ 2 = minor2 w / (4 * (w 0) ^ 2) := by
        rw [div_pow, hsqrt_m2]; ring
      dsimp only [y2]
      rw [← h1, Real.sqrt_sq (by positivity)]
    have hw0_ne : w 0 ≠ 0 := ne_of_gt hw0
    have hm2_ne : minor2 w ≠ 0 := ne_of_gt hm2
    have hsq_y3 : y3 ^ 2 = (g11 w * g23 w - g12 w * g13 w) ^ 2 / (4 * (w 0) ^ 2 * minor2 w) := by
      dsimp only [y3]
      rw [div_pow, mul_pow, mul_pow, hsqrt_m2]
      ring
    have hsq_y23 : (y2 - y3) ^ 2 =
        (minor2 w - (g11 w * g23 w - g12 w * g13 w)) ^ 2 / (4 * (w 0) ^ 2 * minor2 w) := by
      rw [hy2_eq]
      dsimp only [y3]
      have hsub : Real.sqrt (minor2 w) / (2 * w 0) -
          (g11 w * g23 w - g12 w * g13 w) / (2 * w 0 * Real.sqrt (minor2 w)) =
          (minor2 w - (g11 w * g23 w - g12 w * g13 w)) / (2 * w 0 * Real.sqrt (minor2 w)) := by
        field_simp [hw0_ne, hsqrt_m2_ne]
        rw [hsqrt_m2]
      rw [hsub, div_pow, mul_pow, mul_pow, hsqrt_m2]
      ring
    have hP0 : P 0 = mkPt 0 0 0 := rfl
    have hP1 : P 1 = mkPt x1 0 0 := rfl
    have hP2 : P 2 = mkPt x2 y2 0 := rfl
    have hP3 : P 3 = mkPt x3 y3 z3 := rfl
    intro e
    fin_cases e
    · change dist (P 0) (P 1) ^ 2 = (w 0) ^ 2
      rw [hP0, hP1, hmk]
      simp [x1]
    · change dist (P 0) (P 2) ^ 2 = (w 1) ^ 2
      rw [hP0, hP2, hmk, show (0 - x2) ^ 2 + (0 - y2) ^ 2 + (0 - 0) ^ 2 = x2 ^ 2 + y2 ^ 2 by ring, hsq_y2]
      dsimp only [x2]
      field_simp [hw0_ne]
      unfold minor2 g11 g22 g12
      ring
    · change dist (P 0) (P 3) ^ 2 = (w 2) ^ 2
      rw [hP0, hP3, hmk, show (0 - x3) ^ 2 + (0 - y3) ^ 2 + (0 - z3) ^ 2 = x3 ^ 2 + y3 ^ 2 + z3 ^ 2 by ring,
        hsq_y3, hsq_z3]
      dsimp only [x3]
      field_simp [hw0_ne, hm2_ne]
      unfold minor3 minor2 g11 g22 g33 g12 g13 g23
      ring
    · change dist (P 1) (P 2) ^ 2 = (w 3) ^ 2
      rw [hP1, hP2, hmk, show (x1 - x2) ^ 2 + (0 - y2) ^ 2 + (0 - 0) ^ 2 = (x1 - x2) ^ 2 + y2 ^ 2 by ring, hsq_y2]
      dsimp only [x1, x2]
      field_simp [hw0_ne]
      unfold minor2 g11 g22 g12
      ring
    · change dist (P 1) (P 3) ^ 2 = (w 4) ^ 2
      rw [hP1, hP3, hmk, show (x1 - x3) ^ 2 + (0 - y3) ^ 2 + (0 - z3) ^ 2 = (x1 - x3) ^ 2 + y3 ^ 2 + z3 ^ 2 by ring,
        hsq_y3, hsq_z3]
      dsimp only [x1, x3]
      field_simp [hw0_ne, hm2_ne]
      unfold minor3 minor2 g11 g22 g33 g12 g13 g23
      ring
    · change dist (P 2) (P 3) ^ 2 = (w 5) ^ 2
      rw [hP2, hP3, hmk, show (x2 - x3) ^ 2 + (y2 - y3) ^ 2 + (0 - z3) ^ 2 =
        (x2 - x3) ^ 2 + (y2 - y3) ^ 2 + z3 ^ 2 by ring, hsq_y23, hsq_z3]
      dsimp only [x2, x3]
      field_simp [hw0_ne, hm2_ne]
      unfold minor3 minor2 g11 g22 g33 g12 g13 g23
      ring
  refine ⟨P, ?_, ?_⟩
  · rw [affineIndependent_iff_linearIndependent_vsub ℝ P (0 : Fin 4)]
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc_eq : c ⟨1, by decide⟩ • (P 1 - P 0) + c ⟨2, by decide⟩ • (P 2 - P 0) +
        c ⟨3, by decide⟩ • (P 3 - P 0) = 0 := by
      have h1 : (Finset.univ : Finset {x : Fin 4 // x ≠ 0}) =
          {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by decide
      rw [h1] at hc
      simpa [add_assoc] using hc
    have hc3 : c ⟨3, by decide⟩ = 0 := by
      have h := congrFun (congrArg WithLp.ofLp hc_eq) 2
      simp [P, mkPt] at h
      exact h.resolve_right hz3_pos.ne'
    have hc2 : c ⟨2, by decide⟩ = 0 := by
      have h := congrFun (congrArg WithLp.ofLp hc_eq) 1
      simp [P, mkPt, hc3] at h
      exact h.resolve_right hy2_pos.ne'
    have hc1 : c ⟨1, by decide⟩ = 0 := by
      have h := congrFun (congrArg WithLp.ofLp hc_eq) 0
      simp [P, mkPt, hc2, hc3] at h
      exact h.resolve_right hx1_pos.ne'
    intro ⟨i, hi⟩
    fin_cases i
    · exact absurd rfl hi
    · exact hc1
    · exact hc2
    · exact hc3
  · intro e
    have hsq := hdist_sq e
    have hnn1 : 0 ≤ dist (P (edge e).1) (P (edge e).2) := dist_nonneg
    have hnn2 : 0 ≤ w e := hw e
    nlinarith

private lemma isTetra_iff_gramPD (v : Fin 6 → ℕ) :
    IsTetra v ↔ ∃ σ : Equiv.Perm (Fin 6), GramPD (fun e => (v (σ e) : ℝ)) := by
  constructor
  · rintro ⟨σ, P, hind, hdist⟩
    exact ⟨σ, tetra_imp_gramPD ⟨P, hind, hdist⟩⟩
  · rintro ⟨σ, hpd⟩
    obtain ⟨P, hind, hdist⟩ := gramPD_imp_tetra (fun i => Nat.cast_nonneg _) hpd
    exact ⟨σ, P, hind, hdist⟩

/-! ### Part 2: Measure zero of polynomial zero sets and limit of a(n) / n^6 -/

private def Utop : Set (Fin 6 → ℝ) :=
  {x | (∀ i, 0 < x i ∧ x i ≤ 1) ∧ ∃ σ : Equiv.Perm (Fin 6), GramPD (x ∘ σ)}

private lemma isTetra_iff_mem_Utop {n : ℕ} (hn : 0 < n) {v : Fin 6 → ℕ}
    (hv : ∀ i, 1 ≤ v i ∧ v i ≤ n) :
    IsTetra v ↔ (fun i => (v i : ℝ) / (n : ℝ)) ∈ Utop := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hinv : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr hnR
  rw [isTetra_iff_gramPD]
  constructor
  · rintro ⟨σ, hpd⟩
    refine ⟨fun i => ⟨div_pos (Nat.cast_pos.mpr (hv i).1) hnR,
      (div_le_one hnR).mpr (Nat.cast_le.mpr (hv i).2)⟩, σ, ?_⟩
    have h1 := (gramPD_scale hinv (fun e => (v (σ e) : ℝ))).mpr hpd
    convert h1 using 1
    ext i
    simp [Function.comp, div_eq_inv_mul]
  · rintro ⟨_, σ, hpd⟩
    refine ⟨σ, ?_⟩
    have h1 : GramPD (fun e => (n : ℝ)⁻¹ * (v (σ e) : ℝ)) := by
      convert hpd using 1
      ext i
      simp [Function.comp, div_eq_inv_mul]
    exact (gramPD_scale hinv (fun e => (v (σ e) : ℝ))).mp h1

private lemma volume_coord_eq_zero (i : Fin 6) (c : ℝ) :
    volume {x : Fin 6 → ℝ | x i = c} = 0 := by
  have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 6 => ℝ) i
  have hpre : {x : Fin 6 → ℝ | x i = c} =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 6 => ℝ) i) ⁻¹' ({c} ×ˢ Set.univ) := by
    ext x
    simp [MeasurableEquiv.piFinSuccAbove_apply]
  rw [hpre, hmp.measure_preimage (MeasurableSet.prod (measurableSet_singleton c) MeasurableSet.univ).nullMeasurableSet]
  change (volume.prod volume) ({c} ×ˢ (Set.univ : Set (Fin 5 → ℝ))) = 0
  rw [Measure.prod_prod]
  simp

private lemma volume_slice_zero (i : Fin 6) {S : Set (Fin 6 → ℝ)} (hS : MeasurableSet S)
    (hfib : ∀ᵐ y : Fin 5 → ℝ ∂volume, volume {t : ℝ | i.insertNth t y ∈ S} = 0) :
    volume S = 0 := by
  have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 6 => ℝ) i
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 6 => ℝ) i
  have h1 : volume S = (volume.prod volume) (e.symm ⁻¹' S) := by
    have h2 := hmp.measure_preimage (hS.preimage e.symm.measurable).nullMeasurableSet
    have hpre : e ⁻¹' (e.symm ⁻¹' S) = S := by ext x; simp
    rw [hpre] at h2
    exact h2
  rw [h1, Measure.prod_apply_symm (hS.preimage e.symm.measurable)]
  rw [lintegral_eq_zero_iff (measurable_measure_prodMk_right (hS.preimage e.symm.measurable))]
  filter_upwards [hfib] with y hy
  simp only [Pi.zero_apply]
  have heq : (fun t : ℝ => (t, y)) ⁻¹' (e.symm ⁻¹' S) = {t : ℝ | i.insertNth t y ∈ S} := by
    ext t
    rfl
  rw [heq]
  exact hy

private lemma finite_roots_poly4 {c4 c2 c0 : ℝ} (hc4 : c4 ≠ 0) :
    Set.Finite {t : ℝ | c4 * t ^ 4 + c2 * t ^ 2 + c0 = 0} := by
  let p : Polynomial ℝ :=
    Polynomial.C c4 * Polynomial.X ^ 4 + Polynomial.C c2 * Polynomial.X ^ 2 + Polynomial.C c0
  have hp : p ≠ 0 := by
    intro h0
    have hcoeff : p.coeff 4 = 0 := by rw [h0]; simp
    simp [p, Polynomial.coeff_X_pow] at hcoeff
    exact hc4 hcoeff
  refine p.roots.toFinset.finite_toSet.subset ?_
  intro t ht
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot.def]
  simp only [Set.mem_setOf_eq] at ht
  simpa [p] using ht

private lemma volume_minor2_zero : volume {x : Fin 6 → ℝ | minor2 x = 0} = 0 := by
  have hcont : Continuous minor2 := by
    unfold minor2 g11 g22 g12; fun_prop
  refine volume_slice_zero 3 (isClosed_eq hcont continuous_const).measurableSet ?_
  filter_upwards with y
  have hfin : Set.Finite {t : ℝ | (3 : Fin 6).insertNth t y ∈
      {x : Fin 6 → ℝ | minor2 x = 0}} := by
    have hsub : {t : ℝ | (3 : Fin 6).insertNth t y ∈
        {x : Fin 6 → ℝ | minor2 x = 0}} =
        {t : ℝ | (-1 : ℝ) * t ^ 4 + (2 * ((y 0) ^ 2 + (y 1) ^ 2)) * t ^ 2 +
          (-((y 0) ^ 2 - (y 1) ^ 2) ^ 2) = 0} := by
      ext t
      simp only [Set.mem_setOf_eq, minor2, g11, g22, g12]
      have h0 : ((3 : Fin 6).insertNth t y : Fin 6 → ℝ) 0 = y 0 := by
        rw [show (0 : Fin 6) = (3 : Fin 6).succAbove 0 by decide]
        exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 3 t y 0
      have h1 : ((3 : Fin 6).insertNth t y : Fin 6 → ℝ) 1 = y 1 := by
        rw [show (1 : Fin 6) = (3 : Fin 6).succAbove 1 by decide]
        exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 3 t y 1
      have h3 : ((3 : Fin 6).insertNth t y : Fin 6 → ℝ) 3 = t :=
        Fin.insertNth_apply_same (α := fun _ => ℝ) (3 : Fin 6) t y
      rw [h0, h1, h3]
      constructor <;> intro h <;> linarith
    rw [hsub]
    exact finite_roots_poly4 (by norm_num)
  exact hfin.measure_zero volume

private lemma volume_minor3_zero : volume {x : Fin 6 → ℝ | minor3 x = 0} = 0 := by
  have hcont : Continuous minor3 := by
    unfold minor3 g11 g22 g33 g12 g13 g23; fun_prop
  refine volume_slice_zero 5 (isClosed_eq hcont continuous_const).measurableSet ?_
  have hae : ∀ᵐ y : Fin 5 → ℝ ∂volume, y 0 ≠ 0 := by
    have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 5 => ℝ) 0
    have hpre : {y : Fin 5 → ℝ | y 0 = 0} =
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 5 => ℝ) 0) ⁻¹' ({0} ×ˢ Set.univ) := by
      ext y; simp [MeasurableEquiv.piFinSuccAbove_apply]
    have hzero : volume {y : Fin 5 → ℝ | y 0 = 0} = 0 := by
      rw [hpre, hmp.measure_preimage (MeasurableSet.prod (measurableSet_singleton 0) MeasurableSet.univ).nullMeasurableSet]
      change (volume.prod volume) ({0} ×ˢ (Set.univ : Set (Fin 4 → ℝ))) = 0
      rw [Measure.prod_prod]
      simp
    rwa [ae_iff, show {y : Fin 5 → ℝ | ¬ y 0 ≠ 0} = {y : Fin 5 → ℝ | y 0 = 0} by ext; simp]
  filter_upwards [hae] with y hy0
  have hsub : {t : ℝ | (5 : Fin 6).insertNth t y ∈
      {x : Fin 6 → ℝ | minor3 x = 0}} =
      {t : ℝ | (-2 * (y 0) ^ 2) * t ^ 4 +
        (4 * (y 0) ^ 2 * ((y 1) ^ 2 + (y 2) ^ 2) -
          2 * ((y 0) ^ 2 + (y 1) ^ 2 - (y 3) ^ 2) * ((y 0) ^ 2 + (y 2) ^ 2 - (y 4) ^ 2)) * t ^ 2 +
        minor3 ((5 : Fin 6).insertNth (0 : ℝ) y) = 0} := by
    ext t
    simp only [Set.mem_setOf_eq, minor3, g11, g22, g33, g12, g13, g23]
    have hins : ∀ (s : ℝ),
        ((5 : Fin 6).insertNth s y : Fin 6 → ℝ) 0 = y 0 ∧
        ((5 : Fin 6).insertNth s y : Fin 6 → ℝ) 1 = y 1 ∧
        ((5 : Fin 6).insertNth s y : Fin 6 → ℝ) 2 = y 2 ∧
        ((5 : Fin 6).insertNth s y : Fin 6 → ℝ) 3 = y 3 ∧
        ((5 : Fin 6).insertNth s y : Fin 6 → ℝ) 4 = y 4 ∧
        ((5 : Fin 6).insertNth s y : Fin 6 → ℝ) 5 = s := fun s =>
      ⟨by rw [show (0 : Fin 6) = (5 : Fin 6).succAbove 0 by decide]; exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 5 s y 0,
       by rw [show (1 : Fin 6) = (5 : Fin 6).succAbove 1 by decide]; exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 5 s y 1,
       by rw [show (2 : Fin 6) = (5 : Fin 6).succAbove 2 by decide]; exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 5 s y 2,
       by rw [show (3 : Fin 6) = (5 : Fin 6).succAbove 3 by decide]; exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 5 s y 3,
       by rw [show (4 : Fin 6) = (5 : Fin 6).succAbove 4 by decide]; exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 5 s y 4,
       Fin.insertNth_apply_same (α := fun _ => ℝ) (5 : Fin 6) s y⟩
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hins t
    obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5⟩ := hins 0
    rw [h0, h1, h2, h3, h4, h5, hs0, hs1, hs2, hs3, hs4, hs5]
    constructor <;> intro h <;> linarith
  change volume {t : ℝ | (5 : Fin 6).insertNth t y ∈ {x : Fin 6 → ℝ | minor3 x = 0}} = 0
  rw [hsub]
  exact (finite_roots_poly4 (by
    intro h; exact hy0 (by nlinarith))).measure_zero volume

private lemma volume_perm_preimage (σ : Equiv.Perm (Fin 6)) (S : Set (Fin 6 → ℝ)) :
    volume ((fun x : Fin 6 → ℝ => x ∘ σ) ⁻¹' S) = volume S := by
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin 6 => ℝ) σ.symm) volume volume :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin 6 => (volume : Measure ℝ)) σ.symm
  have heq : (fun x : Fin 6 → ℝ => x ∘ σ) = MeasurableEquiv.piCongrLeft (fun _ : Fin 6 => ℝ) σ.symm := by
    ext x i
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  rw [heq]
  exact hmp.measure_preimage_equiv S

private lemma volume_frontier_Utop : volume (frontier Utop) = 0 := by
  set B : Set (Fin 6 → ℝ) :=
    (⋃ i : Fin 6, {x : Fin 6 → ℝ | x i = 0}) ∪
    (⋃ i : Fin 6, {x : Fin 6 → ℝ | x i = 1}) ∪
    (⋃ σ : Equiv.Perm (Fin 6), (fun x => x ∘ σ) ⁻¹' {x | minor2 x = 0}) ∪
    (⋃ σ : Equiv.Perm (Fin 6), (fun x => x ∘ σ) ⁻¹' {x | minor3 x = 0})
  have hsub : frontier Utop ⊆ B := by
    intro x hx
    by_contra hxB
    simp only [B, Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_preimage, not_or,
      not_exists] at hxB
    rcases hxB with ⟨⟨⟨hx0, hx1⟩, hxm2⟩, hxm3⟩
    have hcont_m2 : ∀ σ : Equiv.Perm (Fin 6), Continuous (fun y : Fin 6 → ℝ => minor2 (y ∘ σ)) := by
      intro σ; unfold minor2 g11 g22 g12; fun_prop
    have hcont_m3 : ∀ σ : Equiv.Perm (Fin 6), Continuous (fun y : Fin 6 → ℝ => minor3 (y ∘ σ)) := by
      intro σ; unfold minor3 g11 g22 g33 g12 g13 g23; fun_prop
    by_cases hxU : x ∈ Utop
    · -- x is in interior Utop
      rcases hxU with ⟨hxin, σ, h0, h2, h3⟩
      have hopen : IsOpen {y : Fin 6 → ℝ | (∀ i, 0 < y i ∧ y i < 1) ∧
          0 < (y ∘ σ) 0 ∧ 0 < minor2 (y ∘ σ) ∧ 0 < minor3 (y ∘ σ)} := by
        have h1 : IsOpen {y : Fin 6 → ℝ | ∀ i, 0 < y i ∧ y i < 1} := by
          rw [show {y : Fin 6 → ℝ | ∀ i, 0 < y i ∧ y i < 1} =
              ⋂ i : Fin 6, {y | 0 < y i} ∩ {y | y i < 1} by ext; simp]
          exact isOpen_iInter_of_finite fun i =>
            (isOpen_lt continuous_const (continuous_apply i)).inter
              (isOpen_lt (continuous_apply i) continuous_const)
        exact h1.inter ((isOpen_lt continuous_const (continuous_apply (σ 0))).inter
          ((isOpen_lt continuous_const (hcont_m2 σ)).inter
            (isOpen_lt continuous_const (hcont_m3 σ))))
      have hxmem : x ∈ {y : Fin 6 → ℝ | (∀ i, 0 < y i ∧ y i < 1) ∧
          0 < (y ∘ σ) 0 ∧ 0 < minor2 (y ∘ σ) ∧ 0 < minor3 (y ∘ σ)} :=
        ⟨fun i => ⟨(hxin i).1, lt_of_le_of_ne (hxin i).2 (hx1 i)⟩, h0, h2, h3⟩
      have hsubU : {y : Fin 6 → ℝ | (∀ i, 0 < y i ∧ y i < 1) ∧
          0 < (y ∘ σ) 0 ∧ 0 < minor2 (y ∘ σ) ∧ 0 < minor3 (y ∘ σ)} ⊆ Utop := by
        intro y ⟨hy1, hy0, hy2, hy3⟩
        exact ⟨fun i => ⟨(hy1 i).1, (hy1 i).2.le⟩, σ, hy0, hy2, hy3⟩
      exact hx.2 (mem_interior.mpr ⟨_, hsubU, hopen, hxmem⟩)
    · -- x is outside closure Utop
      by_cases hbox : ∀ i, 0 < x i ∧ x i < 1
      · -- every σ fails either minor2 < 0 or minor3 < 0
        have hfail : ∀ σ : Equiv.Perm (Fin 6), minor2 (x ∘ σ) < 0 ∨ minor3 (x ∘ σ) < 0 := by
          intro σ
          have hnot : ¬ GramPD (x ∘ σ) := fun h => hxU ⟨fun i => ⟨(hbox i).1, (hbox i).2.le⟩, σ, h⟩
          have hpos0 : 0 < (x ∘ σ) 0 := (hbox (σ 0)).1
          by_cases hm2' : 0 < minor2 (x ∘ σ)
          · right
            have hle : minor3 (x ∘ σ) ≤ 0 := by
              by_contra hlt; push_neg at hlt; exact hnot ⟨hpos0, hm2', hlt⟩
            exact lt_of_le_of_ne hle (hxm3 σ)
          · left
            exact lt_of_le_of_ne (le_of_not_gt hm2') (hxm2 σ)
        let W : Set (Fin 6 → ℝ) :=
          ⋂ σ : Equiv.Perm (Fin 6), {y | minor2 (y ∘ σ) < 0 ∨ minor3 (y ∘ σ) < 0}
        have hWopen : IsOpen W := isOpen_iInter_of_finite fun σ =>
          (isOpen_lt (hcont_m2 σ) continuous_const).union (isOpen_lt (hcont_m3 σ) continuous_const)
        have hxW : x ∈ W := Set.mem_iInter.mpr hfail
        have hWdisj : Disjoint W Utop := by
          rw [Set.disjoint_left]
          intro y hyW ⟨_, σ, _, hm2y, hm3y⟩
          rcases Set.mem_iInter.mp hyW σ with h | h <;> linarith
        have hnotcl : x ∉ closure Utop := by
          rw [mem_closure_iff]
          push Not
          exact ⟨W, hWopen, hxW, Set.disjoint_iff_inter_eq_empty.mp hWdisj⟩
        exact hnotcl hx.1
      · push Not at hbox
        rcases hbox with ⟨i, hi⟩
        have hlt_or : x i < 0 ∨ 1 < x i := by
          by_cases h0 : 0 < x i
          · exact Or.inr (lt_of_le_of_ne (hi h0) (Ne.symm (hx1 i)))
          · exact Or.inl (lt_of_le_of_ne (le_of_not_gt h0) (hx0 i))
        let W : Set (Fin 6 → ℝ) := {y | y i < 0 ∨ 1 < y i}
        have hWopen : IsOpen W :=
          (isOpen_lt (continuous_apply i) continuous_const).union
            (isOpen_lt continuous_const (continuous_apply i))
        have hWdisj : Disjoint W Utop := by
          rw [Set.disjoint_left]
          intro y hyW ⟨hyin, _⟩
          rcases hyW with h | h <;> linarith [(hyin i).1, (hyin i).2]
        have hnotcl : x ∉ closure Utop := by
          rw [mem_closure_iff]
          push Not
          exact ⟨W, hWopen, hlt_or, Set.disjoint_iff_inter_eq_empty.mp hWdisj⟩
        exact hnotcl hx.1
  refine measure_mono_null hsub ?_
  have h1 : volume (⋃ i : Fin 6, {x : Fin 6 → ℝ | x i = 0}) = 0 :=
    measure_iUnion_null fun i => volume_coord_eq_zero i 0
  have h2 : volume (⋃ i : Fin 6, {x : Fin 6 → ℝ | x i = 1}) = 0 :=
    measure_iUnion_null fun i => volume_coord_eq_zero i 1
  have h3 : volume (⋃ σ : Equiv.Perm (Fin 6), (fun x => x ∘ σ) ⁻¹' {x | minor2 x = 0}) = 0 :=
    measure_iUnion_null fun σ => by rw [volume_perm_preimage]; exact volume_minor2_zero
  have h4 : volume (⋃ σ : Equiv.Perm (Fin 6), (fun x => x ∘ σ) ⁻¹' {x | minor3 x = 0}) = 0 :=
    measure_iUnion_null fun σ => by rw [volume_perm_preimage]; exact volume_minor3_zero
  exact measure_union_null (measure_union_null (measure_union_null h1 h2) h3) h4

private lemma exists_frontier_on_segment {S : Set (Fin 6 → ℝ)} {x y : Fin 6 → ℝ}
    (hx : x ∈ S) (hy : y ∉ S) :
    ∃ z ∈ segment ℝ x y, z ∈ frontier S := by
  let f : ℝ → Fin 6 → ℝ := fun t => (1 - t) • x + t • y
  have hf_cont : Continuous f := by fun_prop
  set T : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | f t ∈ S}
  have h0T : (0 : ℝ) ∈ T := ⟨⟨le_refl 0, zero_le_one⟩, by simpa [f] using hx⟩
  have hbdd : BddAbove T := ⟨1, fun t ht => ht.1.2⟩
  set t0 : ℝ := sSup T
  have ht0_mem : t0 ∈ Set.Icc (0 : ℝ) 1 := ⟨le_csSup hbdd h0T, csSup_le ⟨0, h0T⟩ fun t ht => ht.1.2⟩
  have hseg : f t0 ∈ segment ℝ x y := ⟨1 - t0, t0, by linarith [ht0_mem.2], ht0_mem.1, by ring, rfl⟩
  refine ⟨f t0, hseg, ?_, ?_⟩
  · -- f t0 ∈ closure S
    rw [mem_closure_iff]
    intro o ho hfo
    have hpre_open : IsOpen (f ⁻¹' o) := ho.preimage hf_cont
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hpre_open t0 hfo
    obtain ⟨t, htT, htgt⟩ := exists_lt_of_lt_csSup ⟨0, h0T⟩ (show t0 - ε < t0 by linarith)
    have htle : t ≤ t0 := le_csSup hbdd htT
    have hdist : dist t t0 < ε := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    exact ⟨f t, hball hdist, htT.2⟩
  · -- f t0 ∉ interior S
    intro hint
    have hpre_open : IsOpen (f ⁻¹' interior S) := isOpen_interior.preimage hf_cont
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hpre_open t0 hint
    by_cases ht01 : t0 = 1
    · have : f 1 ∈ interior S := by rwa [← ht01]
      have : y ∈ S := interior_subset (by simpa [f] using this)
      exact hy this
    · have ht0_lt : t0 < 1 := lt_of_le_of_ne ht0_mem.2 ht01
      set t1 : ℝ := min 1 (t0 + ε / 2)
      have ht1_gt : t0 < t1 := lt_min ht0_lt (by linarith)
      have ht1_dist : dist t1 t0 < ε := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht1_gt)]
        have : t1 ≤ t0 + ε / 2 := min_le_right _ _
        linarith
      have ht1_mem : t1 ∈ T :=
        ⟨⟨le_trans ht0_mem.1 ht1_gt.le, min_le_left _ _⟩, interior_subset (hball ht1_dist)⟩
      exact not_lt.mpr (le_csSup hbdd ht1_mem) ht1_gt

private lemma dist_segment_le {x y z : Fin 6 → ℝ} (hz : z ∈ segment ℝ x y) :
    dist x z ≤ dist x y := by
  rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
  rw [dist_eq_norm, dist_eq_norm]
  have heq : x - (a • x + b • y) = b • (x - y) := by
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have : a = 1 - b := by linarith
    rw [this]; ring
  rw [heq, norm_smul, Real.norm_of_nonneg hb]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)

open Classical in
private lemma part1_limit :
    ∃ c : ℝ, Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ) ^ 6) Filter.atTop (nhds c) := by
  refine ⟨(volume Utop).toReal, ?_⟩
  have hUtop_sub : Utop ⊆ Set.pi Set.univ (fun _ : Fin 6 => Set.Icc (0 : ℝ) 1) := by
    intro x hx i _
    exact ⟨(hx.1 i).1.le, (hx.1 i).2⟩
  have hvol_box : ∀ (lo hi : ℝ), volume (Set.pi Set.univ (fun _ : Fin 6 => Set.Icc lo hi)) ≠ ⊤ := by
    intro lo hi
    change (Measure.pi fun _ : Fin 6 => (volume : Measure ℝ)) _ ≠ ⊤
    rw [Measure.pi_pi]
    simp [Real.volume_Icc, ENNReal.pow_ne_top]
  have hUtop_ne_top : volume Utop ≠ ⊤ :=
    ne_top_of_le_ne_top (hvol_box 0 1) (measure_mono hUtop_sub)
  have hUtop_meas : MeasurableSet Utop := by
    have h1 : MeasurableSet {x : Fin 6 → ℝ | ∀ i, 0 < x i ∧ x i ≤ 1} := by
      rw [show {x : Fin 6 → ℝ | ∀ i, 0 < x i ∧ x i ≤ 1} =
          ⋂ i : Fin 6, {x | 0 < x i} ∩ {x | x i ≤ 1} by ext; simp]
      exact MeasurableSet.iInter fun i =>
        (measurableSet_lt measurable_const (measurable_pi_apply i)).inter
          (measurableSet_le (measurable_pi_apply i) measurable_const)
    have h2 : MeasurableSet {x : Fin 6 → ℝ | ∃ σ : Equiv.Perm (Fin 6), GramPD (x ∘ σ)} := by
      rw [show {x : Fin 6 → ℝ | ∃ σ : Equiv.Perm (Fin 6), GramPD (x ∘ σ)} =
          ⋃ σ : Equiv.Perm (Fin 6), {x | GramPD (x ∘ σ)} by ext; simp]
      refine MeasurableSet.iUnion fun σ => ?_
      have hc2 : Continuous (fun x : Fin 6 → ℝ => minor2 (x ∘ σ)) := by
        unfold minor2 g11 g22 g12; fun_prop
      have hc3 : Continuous (fun x : Fin 6 → ℝ => minor3 (x ∘ σ)) := by
        unfold minor3 g11 g22 g33 g12 g13 g23; fun_prop
      exact (isOpen_lt continuous_const (continuous_apply (σ 0))).measurableSet.inter
        ((isOpen_lt continuous_const hc2).measurableSet.inter
          (isOpen_lt continuous_const hc3).measurableSet)
    exact h1.inter h2
  -- Define grid approximation A_n
  let Q : ℕ → (Fin 6 → ℕ) → Set (Fin 6 → ℝ) := fun n v =>
    Set.pi Set.univ fun i => Set.Ioc (((v i : ℝ) - 1) / (n : ℝ)) ((v i : ℝ) / (n : ℝ))
  let S_n : ℕ → Finset (Fin 6 → ℕ) := fun n =>
    (Fintype.piFinset fun _ : Fin 6 => Finset.Icc 1 n).filter IsTetra
  let A : ℕ → Set (Fin 6 → ℝ) := fun n => ⋃ v ∈ S_n n, Q n v
  have hvol_Q : ∀ (n : ℕ), 0 < n → ∀ v : Fin 6 → ℕ,
      volume (Q n v) = ENNReal.ofReal ((1 : ℝ) / (n : ℝ)) ^ 6 := by
    intro n hn v
    change (Measure.pi fun _ : Fin 6 => (volume : Measure ℝ)) (Q n v) = _
    simp only [Q, Measure.pi_pi, Real.volume_Ioc]
    have hsub : ∀ i : Fin 6, (v i : ℝ) / (n : ℝ) - ((v i : ℝ) - 1) / (n : ℝ) = 1 / (n : ℝ) := by
      intro i; ring
    simp [hsub]
  have hQ_disj : ∀ n : ℕ, 0 < n → Set.PairwiseDisjoint (↑(S_n n) : Set (Fin 6 → ℕ)) (Q n) := by
    intro n hn u _ v _ huv
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [Function.onFun, Set.disjoint_left]
    intro x hxu hxv
    apply huv
    ext i
    have h1 := hxu i (Set.mem_univ i)
    have h2 := hxv i (Set.mem_univ i)
    simp only [Set.mem_Ioc] at h1 h2
    have hlt1 : (u i : ℝ) - 1 < (v i : ℝ) := by
      have := lt_of_lt_of_le h1.1 h2.2
      rwa [div_lt_div_iff_of_pos_right hnR] at this
    have hlt2 : (v i : ℝ) - 1 < (u i : ℝ) := by
      have := lt_of_lt_of_le h2.1 h1.2
      rwa [div_lt_div_iff_of_pos_right hnR] at this
    have hi1 : u i ≤ v i := by
      by_contra h; push_neg at h
      have : (v i : ℝ) + 1 ≤ (u i : ℝ) := by exact_mod_cast h
      linarith
    have hi2 : v i ≤ u i := by
      by_contra h; push_neg at h
      have : (u i : ℝ) + 1 ≤ (v i : ℝ) := by exact_mod_cast h
      linarith
    exact le_antisymm hi1 hi2
  have hvol_A : ∀ n : ℕ, 0 < n → (volume (A n)).toReal = (a n : ℝ) / (n : ℝ) ^ 6 := by
    intro n hn
    have hmeas_Q : ∀ v : Fin 6 → ℕ, MeasurableSet (Q n v) := fun v =>
      MeasurableSet.univ_pi fun _ => measurableSet_Ioc
    have hsum : volume (A n) = ∑ v ∈ S_n n, volume (Q n v) := by
      simpa [A] using measure_biUnion_finset (hQ_disj n hn) (fun v _ => hmeas_Q v)
    rw [hsum]
    have heq : ∑ v ∈ S_n n, volume (Q n v) =
        ((S_n n).card : ENNReal) * ENNReal.ofReal ((1 : ℝ) / (n : ℝ)) ^ 6 := by
      rw [Finset.sum_congr rfl (fun v _ => hvol_Q n hn v), Finset.sum_const, nsmul_eq_mul]
    rw [heq, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity)]
    have ha_eq : (S_n n).card = a n := rfl
    rw [ha_eq, div_pow, one_pow, mul_one_div]
  -- Symmetric difference bounded by cthickening (1/n) (frontier Utop)
  let F : ℕ → Set (Fin 6 → ℝ) := fun n => Metric.cthickening (1 / (n : ℝ)) (frontier Utop)
  have hsymm_sub : ∀ n : ℕ, 0 < n → symmDiff (A n) Utop ⊆ F n := by
    intro n hn x hx
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hpt_dist : ∀ (v : Fin 6 → ℕ), x ∈ Q n v → dist x (fun i => (v i : ℝ) / (n : ℝ)) ≤ 1 / (n : ℝ) := by
      intro v hxv
      rw [dist_pi_le_iff (by positivity)]
      intro i
      have hi := hxv i (Set.mem_univ i)
      simp only [Set.mem_Ioc] at hi
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hi.2)]
      have : (v i : ℝ) / (n : ℝ) - x i < (v i : ℝ) / (n : ℝ) - ((v i : ℝ) - 1) / (n : ℝ) := by linarith [hi.1]
      linarith [show (v i : ℝ) / (n : ℝ) - ((v i : ℝ) - 1) / (n : ℝ) = 1 / (n : ℝ) by ring]
    rcases hx with ⟨hxA, hxU⟩ | ⟨hxU, hxA⟩
    · simp only [A, Set.mem_iUnion, exists_prop] at hxA
      rcases hxA with ⟨v, hvS, hxv⟩
      have hv_bounds : ∀ i, 1 ≤ v i ∧ v i ≤ n := by
        intro i
        have := (Finset.mem_filter.mp hvS).1
        rw [Fintype.mem_piFinset] at this
        exact Finset.mem_Icc.mp (this i)
      have hvU : (fun i => (v i : ℝ) / (n : ℝ)) ∈ Utop :=
        (isTetra_iff_mem_Utop hn hv_bounds).mp (Finset.mem_filter.mp hvS).2
      obtain ⟨z, hzseg, hzfr⟩ := exists_frontier_on_segment hvU hxU
      have hzseg' : z ∈ segment ℝ x (fun i => (v i : ℝ) / (n : ℝ)) := by
        rwa [segment_symm]
      have hd : dist x z ≤ 1 / (n : ℝ) := le_trans (dist_segment_le hzseg') (hpt_dist v hxv)
      exact Metric.mem_cthickening_iff.mpr
        (le_trans (Metric.infEDist_le_edist_of_mem hzfr) (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hd))
    · -- x ∈ Utop \ A n: find cell v with x ∈ Q n v
      let v : Fin 6 → ℕ := fun i => Nat.ceil ((n : ℝ) * x i)
      have hv_bounds : ∀ i, 1 ≤ v i ∧ v i ≤ n := by
        intro i
        have hxi := hxU.1 i
        constructor
        · exact Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr (mul_pos hnR hxi.1)))
        · exact Nat.ceil_le.mpr (by nlinarith [hxi.2])
      have hxv : x ∈ Q n v := by
        intro i _
        have hxi := hxU.1 i
        simp only [Set.mem_Ioc]
        constructor
        · rw [div_lt_iff₀ hnR]
          have hceil : (v i : ℝ) - 1 < (n : ℝ) * x i := by
            have := Nat.ceil_lt_add_one (mul_pos hnR hxi.1).le
            dsimp only [v]
            linarith
          linarith
        · rw [le_div_iff₀ hnR]
          have := Nat.le_ceil ((n : ℝ) * x i)
          dsimp only [v]
          linarith
      have hv_not_tetra : ¬ IsTetra v := by
        intro htet
        apply hxA
        simp only [A, Set.mem_iUnion, exists_prop]
        refine ⟨v, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
          Finset.mem_Icc.mpr (hv_bounds i), htet⟩, hxv⟩
      have hvU : (fun i => (v i : ℝ) / (n : ℝ)) ∉ Utop :=
        mt (isTetra_iff_mem_Utop hn hv_bounds).mpr hv_not_tetra
      obtain ⟨z, hzseg, hzfr⟩ := exists_frontier_on_segment hxU hvU
      have hd : dist x z ≤ 1 / (n : ℝ) := le_trans (dist_segment_le hzseg) (hpt_dist v hxv)
      exact Metric.mem_cthickening_iff.mpr
        (le_trans (Metric.infEDist_le_edist_of_mem hzfr) (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hd))
  -- Show F 1 has finite volume (contained in [-2, 3]^6)
  have hF1_ne_top : volume (F 1) ≠ ⊤ := by
    have hfr_sub : frontier Utop ⊆ Set.pi Set.univ (fun _ : Fin 6 => Set.Icc (0 : ℝ) 1) := by
      have hcl : IsClosed (Set.pi Set.univ (fun _ : Fin 6 => Set.Icc (0 : ℝ) 1)) :=
        isClosed_set_pi fun _ _ => isClosed_Icc
      exact Set.Subset.trans frontier_subset_closure (hcl.closure_subset_iff.mpr hUtop_sub)
    have hF1_sub : F 1 ⊆ Set.pi Set.univ (fun _ : Fin 6 => Set.Icc (-2 : ℝ) 3) := by
      intro x hx i _
      have hinf : Metric.infEDist x (frontier Utop) ≤ ENNReal.ofReal 1 := by
        simpa [F] using Metric.mem_cthickening_iff.mp hx
      have hlt : Metric.infEDist x (frontier Utop) < ENNReal.ofReal 2 :=
        lt_of_le_of_lt hinf (ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num))
      obtain ⟨y, hyfr, hyd⟩ := Metric.infEDist_lt_iff.mp hlt
      have hdist_lt : dist x y < 2 := by
        rw [edist_dist] at hyd
        exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp hyd
      have hyi := hfr_sub hyfr i (Set.mem_univ i)
      have hdi : |x i - y i| ≤ 2 := by
        have := dist_le_pi_dist x y i
        rw [Real.dist_eq] at this
        linarith
      rw [abs_le] at hdi
      exact ⟨by linarith [hyi.1], by linarith [hyi.2]⟩
    exact ne_top_of_le_ne_top (hvol_box (-2) 3) (measure_mono hF1_sub)
  -- Show volume (F (n + 1)) → 0 using tendsto_measure_iInter_atTop
  have hF_tendsto : Filter.Tendsto (fun n : ℕ => volume (F (n + 1))) Filter.atTop (nhds 0) := by
    have hanti : Antitone (fun n : ℕ => F (n + 1)) := by
      intro m n hmn
      refine Metric.cthickening_mono ?_ (frontier Utop)
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    have hmeas : ∀ n : ℕ, NullMeasurableSet (F (n + 1)) volume := fun n =>
      Metric.isClosed_cthickening.measurableSet.nullMeasurableSet
    have hfin : ∃ n : ℕ, volume (F (n + 1)) ≠ ⊤ := ⟨0, hF1_ne_top⟩
    have hinter : (⋂ n : ℕ, F (n + 1)) = frontier Utop := by
      ext x
      simp only [Set.mem_iInter, F, Metric.mem_cthickening_iff]
      constructor
      · intro hx
        have h0 : Metric.infEDist x (frontier Utop) = 0 := by
          by_contra hne
          have hpos : 0 < Metric.infEDist x (frontier Utop) := pos_iff_ne_zero.mpr hne
          have hlt_top : Metric.infEDist x (frontier Utop) < ⊤ :=
            lt_of_le_of_lt (hx 0) ENNReal.ofReal_lt_top
          have hr_pos : 0 < (Metric.infEDist x (frontier Utop)).toReal :=
            ENNReal.toReal_pos hne hlt_top.ne
          obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr_pos
          have hle := hx N
          have hle_real : (Metric.infEDist x (frontier Utop)).toReal ≤ 1 / ((N : ℝ) + 1) := by
            have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
            rw [ENNReal.toReal_ofReal (by positivity)] at this
            simpa using this
          linarith
        rw [← isClosed_frontier.closure_eq]
        exact Metric.mem_closure_iff_infEDist_zero.mpr h0
      · intro hx n
        rw [Metric.infEDist_zero_of_mem hx]
        exact bot_le
    have htend := MeasureTheory.tendsto_measure_iInter_atTop hmeas hanti hfin
    rw [hinter, volume_frontier_Utop] at htend
    exact htend
  -- Convert ENNReal convergence of F_n to Real convergence of a(n)/n^6
  have hF_real : Filter.Tendsto (fun n : ℕ => (volume (F n)).toReal) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => (volume (F (n + 1))).toReal) Filter.atTop (nhds 0) := by
      have hcomp := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hF_tendsto
      rw [ENNReal.toReal_zero] at hcomp
      exact hcomp
    exact (Filter.tendsto_add_atTop_iff_nat 1).mp h1
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hF_real ε hε
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N 1) hn)
  have hAn_ne_top : volume (A n) ≠ ⊤ := by
    have hsubA : A n ⊆ Set.pi Set.univ (fun _ : Fin 6 => Set.Icc (0 : ℝ) 1) := by
      intro x hx i _
      simp only [A, Set.mem_iUnion, exists_prop] at hx
      rcases hx with ⟨v, hvS, hxv⟩
      have hv_bounds : 1 ≤ v i ∧ v i ≤ n :=
        Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hvS).1 i)
      have hi := hxv i (Set.mem_univ i)
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      have h1 : 0 ≤ ((v i : ℝ) - 1) / (n : ℝ) := by
        have : (1 : ℝ) ≤ (v i : ℝ) := by exact_mod_cast hv_bounds.1
        exact div_nonneg (by linarith) hnR.le
      have h2 : (v i : ℝ) / (n : ℝ) ≤ 1 :=
        (div_le_one hnR).mpr (by exact_mod_cast hv_bounds.2)
      exact ⟨le_trans h1 hi.1.le, le_trans hi.2 h2⟩
    exact ne_top_of_le_ne_top (hvol_box 0 1) (measure_mono hsubA)
  have hFn_ne_top : volume (F n) ≠ ⊤ := by
    have hle : volume (F n) ≤ volume (F 1) := by
      refine measure_mono (Metric.cthickening_mono ?_ _)
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn_pos)
    exact ne_top_of_le_ne_top hF1_ne_top hle
  have hdiff1 : volume (A n) ≤ volume Utop + volume (F n) := by
    calc volume (A n) ≤ volume (Utop ∪ (A n \ Utop)) := measure_mono (fun x hx => by
            by_cases h : x ∈ Utop
            · exact Or.inl h
            · exact Or.inr ⟨hx, h⟩)
      _ ≤ volume Utop + volume (A n \ Utop) := measure_union_le _ _
      _ ≤ volume Utop + volume (F n) := add_le_add_right (measure_mono (Set.Subset.trans
            (fun x hx => Or.inl hx) (hsymm_sub n hn_pos))) _
  have hdiff2 : volume Utop ≤ volume (A n) + volume (F n) := by
    calc volume Utop ≤ volume (A n ∪ (Utop \ A n)) := measure_mono (fun x hx => by
            by_cases h : x ∈ A n
            · exact Or.inl h
            · exact Or.inr ⟨hx, h⟩)
      _ ≤ volume (A n) + volume (Utop \ A n) := measure_union_le _ _
      _ ≤ volume (A n) + volume (F n) := add_le_add_right (measure_mono (Set.Subset.trans
            (fun x hx => Or.inr hx) (hsymm_sub n hn_pos))) _
  have hr1 : (volume (A n)).toReal ≤ (volume Utop).toReal + (volume (F n)).toReal := by
    rw [← ENNReal.toReal_add hUtop_ne_top hFn_ne_top]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hUtop_ne_top, hFn_ne_top⟩) hdiff1
  have hr2 : (volume Utop).toReal ≤ (volume (A n)).toReal + (volume (F n)).toReal := by
    rw [← ENNReal.toReal_add hAn_ne_top hFn_ne_top]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hAn_ne_top, hFn_ne_top⟩) hdiff2
  have hFn_lt : (volume (F n)).toReal < ε := by
    have := hN n (le_trans (le_max_left N 1) hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at this
    exact this
  rw [← hvol_A n hn_pos, Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ### Part 3: Non-polynomiality of a(n) via 7th finite difference -/

private def gramPDInt (a b c d e f : ℤ) : Bool :=
  let a2 := a * a
  let b2 := b * b
  let c2 := c * c
  let d2 := d * d
  let e2 := e * e
  let f2 := f * f
  let g11 := 2 * a2
  let g22 := 2 * b2
  let g33 := 2 * c2
  let g12 := a2 + b2 - d2
  let g13 := a2 + c2 - e2
  let g23 := b2 + c2 - f2
  let m2 := g11 * g22 - g12 * g12
  decide (0 < a) && decide (0 < m2) &&
    decide (0 < g11 * (g22 * g33 - g23 * g23) -
      g12 * (g12 * g33 - g23 * g13) +
      g13 * (g12 * g23 - g22 * g13))

private lemma gramPDInt_eq_true_iff (w : Fin 6 → ℕ) :
    gramPDInt (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) = true ↔
      GramPD (fun i => (w i : ℝ)) := by
  unfold gramPDInt GramPD minor2 minor3 g11 g22 g33 g12 g13 g23
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have hcast : ∀ z : ℤ, (0 < z) ↔ ((0 : ℝ) < (z : ℝ)) := fun z => by exact_mod_cast Iff.rfl
  simp only [hcast]
  push_cast
  simp only [sq]
  tauto

/-- S_4-action on edges Fin 6 induced by vertex permutations Fin 4. -/
private def edgePermAux (τ : Equiv.Perm (Fin 4)) (e : Fin 6) : Fin 6 :=
  let u := (edge e).1
  let v := (edge e).2
  let a := min (τ u) (τ v)
  let b := max (τ u) (τ v)
  if a = 0 then
    if b = 1 then 0 else if b = 2 then 1 else 2
  else if a = 1 then
    if b = 2 then 3 else 4
  else 5

private lemma edgePermAux_spec (τ : Equiv.Perm (Fin 4)) (e : Fin 6) :
    ((edge (edgePermAux τ e)).1 = τ (edge e).1 ∧ (edge (edgePermAux τ e)).2 = τ (edge e).2) ∨
    ((edge (edgePermAux τ e)).1 = τ (edge e).2 ∧ (edge (edgePermAux τ e)).2 = τ (edge e).1) := by
  revert τ e
  decide

private lemma edgePermAux_bijective (τ : Equiv.Perm (Fin 4)) :
    Function.Bijective (edgePermAux τ) := by
  revert τ
  decide

private def reps30 : List (Fin 6 → Fin 6) :=
  [ ![0, 1, 4, 2, 3, 5], ![0, 2, 4, 3, 5, 1], ![0, 1, 4, 2, 5, 3],
    ![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 4], ![0, 1, 2, 4, 3, 5],
    ![0, 1, 2, 4, 5, 3], ![0, 1, 2, 5, 3, 4], ![0, 1, 2, 5, 4, 3],
    ![0, 1, 3, 2, 4, 5], ![0, 1, 3, 2, 5, 4], ![0, 1, 3, 4, 2, 5],
    ![0, 1, 3, 4, 5, 2], ![0, 1, 3, 5, 2, 4], ![0, 1, 3, 5, 4, 2],
    ![0, 1, 4, 3, 2, 5], ![0, 1, 4, 3, 5, 2], ![0, 1, 4, 5, 2, 3],
    ![0, 1, 4, 5, 3, 2], ![0, 1, 5, 2, 3, 4], ![0, 1, 5, 2, 4, 3],
    ![0, 1, 5, 3, 2, 4], ![0, 1, 5, 3, 4, 2], ![0, 1, 5, 4, 2, 3],
    ![0, 1, 5, 4, 3, 2], ![0, 2, 3, 4, 5, 1], ![0, 2, 3, 5, 4, 1],
    ![0, 2, 4, 5, 3, 1], ![0, 2, 5, 3, 4, 1], ![0, 2, 5, 4, 3, 1] ]

private lemma reps30_bijective : ∀ r ∈ reps30, Function.Bijective r := by
  have hall : reps30.all (fun r => (List.finRange 6).all fun y => (List.finRange 6).any fun x => r x == y) = true := by
    decide
  intro r hr
  have hr' := List.all_eq_true.mp hall r hr
  have hsurj : Function.Surjective r := by
    intro y
    have hy := List.all_eq_true.mp hr' y (List.mem_finRange y)
    obtain ⟨x, _, hx⟩ := List.any_eq_true.mp hy
    exact ⟨x, beq_iff_eq.mp hx⟩
  exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩

private def oppEdge : Fin 6 → Fin 6 := ![5, 4, 3, 2, 1, 0]

private lemma edgePermAux_opp (τ : Equiv.Perm (Fin 4)) (e : Fin 6) :
    edgePermAux τ (oppEdge e) = oppEdge (edgePermAux τ e) := by
  revert τ e; decide

private lemma exists_edgePermAux_01 (e0 e1 : Fin 6) (h01 : e0 ≠ e1) (hopp : e1 ≠ oppEdge e0) :
    ∃ τ : Equiv.Perm (Fin 4), edgePermAux τ e0 = 0 ∧ edgePermAux τ e1 = 1 := by
  revert e0 e1; decide

private lemma mem_reps30_01 (a2 a3 a4 a5 : Fin 4)
    (h23 : a2 ≠ a3) (h24 : a2 ≠ a4) (h25 : a2 ≠ a5)
    (h34 : a3 ≠ a4) (h35 : a3 ≠ a5) (h45 : a4 ≠ a5) :
    (![0, 1, ⟨a2.val + 2, by omega⟩, ⟨a3.val + 2, by omega⟩,
      ⟨a4.val + 2, by omega⟩, ⟨a5.val + 2, by omega⟩] : Fin 6 → Fin 6) ∈ reps30 := by
  revert a2 a3 a4 a5; decide

private lemma mem_reps30_021 (a2 a3 a4 : Fin 3)
    (h23 : a2 ≠ a3) (h24 : a2 ≠ a4) (h34 : a3 ≠ a4) :
    (![0, 2, ⟨a2.val + 3, by omega⟩, ⟨a3.val + 3, by omega⟩,
      ⟨a4.val + 3, by omega⟩, 1] : Fin 6 → Fin 6) ∈ reps30 := by
  revert a2 a3 a4; decide

private lemma reps30_covers :
    ∀ σ : Equiv.Perm (Fin 6), ∃ r ∈ reps30, ∃ τ : Equiv.Perm (Fin 4),
      ∀ e : Fin 6, σ e = r (edgePermAux τ e) := by
  intro σ
  set e0 := σ.symm 0
  set e1 := σ.symm 1
  set e2 := σ.symm 2
  have h01 : e0 ≠ e1 := fun h => by
    have := congrArg σ h; simp [e0, e1] at this
  have h02 : e0 ≠ e2 := fun h => by
    have := congrArg σ h; simp [e0, e2] at this
  have h12 : e1 ≠ e2 := fun h => by
    have := congrArg σ h; simp [e1, e2] at this
  by_cases hopp : e1 = oppEdge e0
  · have h2opp : e2 ≠ oppEdge e0 := by rw [← hopp]; exact h12.symm
    obtain ⟨τ, hτ0, hτ2⟩ := exists_edgePermAux_01 e0 e2 h02 h2opp
    have hτ1 : edgePermAux τ e1 = 5 := by
      rw [hopp, edgePermAux_opp, hτ0]; decide
    let ρ : Equiv.Perm (Fin 6) := Equiv.ofBijective (edgePermAux τ) (edgePermAux_bijective τ)
    let r : Fin 6 → Fin 6 := fun i => σ (ρ.symm i)
    have hrinj : Function.Injective r := σ.injective.comp ρ.symm.injective
    have hr0 : r 0 = 0 := by
      dsimp only [r]
      have : ρ.symm 0 = e0 := ρ.symm_apply_eq.mpr hτ0.symm
      rw [this]; simp [e0]
    have hr1 : r 1 = 2 := by
      dsimp only [r]
      have : ρ.symm 1 = e2 := ρ.symm_apply_eq.mpr hτ2.symm
      rw [this]; simp [e2]
    have hr5 : r 5 = 1 := by
      dsimp only [r]
      have : ρ.symm 5 = e1 := ρ.symm_apply_eq.mpr hτ1.symm
      rw [this]; simp [e1]
    have hge3 : ∀ i : Fin 6, i ≠ 0 → i ≠ 1 → i ≠ 5 → 3 ≤ (r i).val := by
      intro i hi0 hi1 hi5
      have hne0 : r i ≠ 0 := by rw [← hr0]; exact hrinj.ne hi0
      have hne1 : r i ≠ 1 := by rw [← hr5]; exact hrinj.ne hi5
      have hne2 : r i ≠ 2 := by rw [← hr1]; exact hrinj.ne hi1
      omega
    let a2 : Fin 3 := ⟨(r 2).val - 3, by have := hge3 2 (by decide) (by decide) (by decide); omega⟩
    let a3 : Fin 3 := ⟨(r 3).val - 3, by have := hge3 3 (by decide) (by decide) (by decide); omega⟩
    let a4 : Fin 3 := ⟨(r 4).val - 3, by have := hge3 4 (by decide) (by decide) (by decide); omega⟩
    have hr_eq : r = ![0, 2, ⟨a2.val + 3, by omega⟩, ⟨a3.val + 3, by omega⟩,
        ⟨a4.val + 3, by omega⟩, 1] := by
      funext i
      have h2 := hge3 2 (by decide) (by decide) (by decide)
      have h3 := hge3 3 (by decide) (by decide) (by decide)
      have h4 := hge3 4 (by decide) (by decide) (by decide)
      fin_cases i
      · exact hr0
      · exact hr1
      · apply Fin.ext; simp [a2]; omega
      · apply Fin.ext; simp [a3]; omega
      · apply Fin.ext; simp [a4]; omega
      · exact hr5
    have hrmem : r ∈ reps30 := by
      rw [hr_eq]
      refine mem_reps30_021 a2 a3 a4 ?_ ?_ ?_
      · intro h; apply hrinj.ne (by decide : (2 : Fin 6) ≠ 3)
        have h2 := hge3 2 (by decide) (by decide) (by decide)
        have h3 := hge3 3 (by decide) (by decide) (by decide)
        have hv := congrArg Fin.val h; simp [a2, a3] at hv; exact Fin.ext (by omega)
      · intro h; apply hrinj.ne (by decide : (2 : Fin 6) ≠ 4)
        have h2 := hge3 2 (by decide) (by decide) (by decide)
        have h4 := hge3 4 (by decide) (by decide) (by decide)
        have hv := congrArg Fin.val h; simp [a2, a4] at hv; exact Fin.ext (by omega)
      · intro h; apply hrinj.ne (by decide : (3 : Fin 6) ≠ 4)
        have h3 := hge3 3 (by decide) (by decide) (by decide)
        have h4 := hge3 4 (by decide) (by decide) (by decide)
        have hv := congrArg Fin.val h; simp [a3, a4] at hv; exact Fin.ext (by omega)
    exact ⟨r, hrmem, τ, fun e => by simp [r, ρ]⟩
  · obtain ⟨τ, hτ0, hτ1⟩ := exists_edgePermAux_01 e0 e1 h01 hopp
    let ρ : Equiv.Perm (Fin 6) := Equiv.ofBijective (edgePermAux τ) (edgePermAux_bijective τ)
    let r : Fin 6 → Fin 6 := fun i => σ (ρ.symm i)
    have hrinj : Function.Injective r := σ.injective.comp ρ.symm.injective
    have hr0 : r 0 = 0 := by
      dsimp only [r]
      have : ρ.symm 0 = e0 := ρ.symm_apply_eq.mpr hτ0.symm
      rw [this]; simp [e0]
    have hr1 : r 1 = 1 := by
      dsimp only [r]
      have : ρ.symm 1 = e1 := ρ.symm_apply_eq.mpr hτ1.symm
      rw [this]; simp [e1]
    have hge2 : ∀ i : Fin 6, i ≠ 0 → i ≠ 1 → 2 ≤ (r i).val := by
      intro i hi0 hi1
      have hne0 : r i ≠ 0 := by rw [← hr0]; exact hrinj.ne hi0
      have hne1 : r i ≠ 1 := by rw [← hr1]; exact hrinj.ne hi1
      omega
    let a2 : Fin 4 := ⟨(r 2).val - 2, by have := hge2 2 (by decide) (by decide); omega⟩
    let a3 : Fin 4 := ⟨(r 3).val - 2, by have := hge2 3 (by decide) (by decide); omega⟩
    let a4 : Fin 4 := ⟨(r 4).val - 2, by have := hge2 4 (by decide) (by decide); omega⟩
    let a5 : Fin 4 := ⟨(r 5).val - 2, by have := hge2 5 (by decide) (by decide); omega⟩
    have hr_eq : r = ![0, 1, ⟨a2.val + 2, by omega⟩, ⟨a3.val + 2, by omega⟩,
        ⟨a4.val + 2, by omega⟩, ⟨a5.val + 2, by omega⟩] := by
      funext i
      have h2 := hge2 2 (by decide) (by decide)
      have h3 := hge2 3 (by decide) (by decide)
      have h4 := hge2 4 (by decide) (by decide)
      have h5 := hge2 5 (by decide) (by decide)
      fin_cases i
      · exact hr0
      · exact hr1
      · apply Fin.ext; simp [a2]; omega
      · apply Fin.ext; simp [a3]; omega
      · apply Fin.ext; simp [a4]; omega
      · apply Fin.ext; simp [a5]; omega
    have hrmem : r ∈ reps30 := by
      rw [hr_eq]
      refine mem_reps30_01 a2 a3 a4 a5 ?_ ?_ ?_ ?_ ?_ ?_
      · intro h; apply hrinj.ne (by decide : (2 : Fin 6) ≠ 3)
        have h2 := hge2 2 (by decide) (by decide); have h3 := hge2 3 (by decide) (by decide)
        have hv := congrArg Fin.val h; simp [a2, a3] at hv; exact Fin.ext (by omega)
      · intro h; apply hrinj.ne (by decide : (2 : Fin 6) ≠ 4)
        have h2 := hge2 2 (by decide) (by decide); have h4 := hge2 4 (by decide) (by decide)
        have hv := congrArg Fin.val h; simp [a2, a4] at hv; exact Fin.ext (by omega)
      · intro h; apply hrinj.ne (by decide : (2 : Fin 6) ≠ 5)
        have h2 := hge2 2 (by decide) (by decide); have h5 := hge2 5 (by decide) (by decide)
        have hv := congrArg Fin.val h; simp [a2, a5] at hv; exact Fin.ext (by omega)
      · intro h; apply hrinj.ne (by decide : (3 : Fin 6) ≠ 4)
        have h3 := hge2 3 (by decide) (by decide); have h4 := hge2 4 (by decide) (by decide)
        have hv := congrArg Fin.val h; simp [a3, a4] at hv; exact Fin.ext (by omega)
      · intro h; apply hrinj.ne (by decide : (3 : Fin 6) ≠ 5)
        have h3 := hge2 3 (by decide) (by decide); have h5 := hge2 5 (by decide) (by decide)
        have hv := congrArg Fin.val h; simp [a3, a5] at hv; exact Fin.ext (by omega)
      · intro h; apply hrinj.ne (by decide : (4 : Fin 6) ≠ 5)
        have h4 := hge2 4 (by decide) (by decide); have h5 := hge2 5 (by decide) (by decide)
        have hv := congrArg Fin.val h; simp [a4, a5] at hv; exact Fin.ext (by omega)
    exact ⟨r, hrmem, τ, fun e => by simp [r, ρ]⟩

private def isTetraBool (v : Fin 6 → ℕ) : Bool :=
  reps30.any fun r =>
    gramPDInt (v (r 0)) (v (r 1)) (v (r 2)) (v (r 3)) (v (r 4)) (v (r 5))

private lemma isTetra_iff_bool (v : Fin 6 → ℕ) : IsTetra v ↔ isTetraBool v = true := by
  constructor
  · rintro ⟨σ, P, hind, hdist⟩
    obtain ⟨r, hr, τ, hστ⟩ := reps30_covers σ
    have hbij := reps30_bijective r hr
    set Q : Fin 4 → EuclideanSpace ℝ (Fin 3) := P ∘ τ.symm
    have hQind : AffineIndependent ℝ Q := hind.comp_embedding τ.symm.toEmbedding
    have hQdist : ∀ e : Fin 6, dist (Q (edge e).1) (Q (edge e).2) = (v (r e) : ℝ) := by
      intro e
      obtain ⟨e0, he0⟩ := (edgePermAux_bijective τ).2 e
      have hspec := edgePermAux_spec τ e0
      rw [he0] at hspec
      have hdist0 := hdist e0
      rw [hστ e0, he0] at hdist0
      rcases hspec with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [Q, Function.comp_apply, h1, h2, Equiv.symm_apply_apply]; exact hdist0
      · simp only [Q, Function.comp_apply, h1, h2, Equiv.symm_apply_apply]
        rw [dist_comm]; exact hdist0
    have hpd : GramPD (fun e => (v (r e) : ℝ)) := tetra_imp_gramPD ⟨Q, hQind, hQdist⟩
    have hbool : gramPDInt (v (r 0)) (v (r 1)) (v (r 2)) (v (r 3)) (v (r 4)) (v (r 5)) = true :=
      (gramPDInt_eq_true_iff (v ∘ r)).mpr hpd
    simp only [isTetraBool, List.any_eq_true]
    exact ⟨r, hr, hbool⟩
  · intro h
    simp only [isTetraBool, List.any_eq_true] at h
    rcases h with ⟨r, hr, hbool⟩
    have hpd := (gramPDInt_eq_true_iff (v ∘ r)).mp hbool
    let hσ := Equiv.ofBijective r (reps30_bijective r hr)
    exact (isTetra_iff_gramPD v).mpr ⟨hσ, hpd⟩

private def isTetraSortedFast (a0 a1 a2 a3 a4 a5 : ℕ) : Bool :=
  if a2 + a3 ≤ a5 then false
  else isTetraBool ![a0, a1, a2, a3, a4, a5]

private lemma isTetra_sorted_c_d_gt_f {w : Fin 6 → ℕ} (hmono : Monotone w) (ht : IsTetra w) :
    w 5 < w 2 + w 3 := by
  rcases ht with ⟨σ, P, hind, hdist⟩
  have htri : ∀ u v z : Fin 4, u ≠ v → v ≠ z → u ≠ z →
      dist (P u) (P z) < dist (P u) (P v) + dist (P v) (P z) := by
    intro u v z huv hvz huz
    have hle := dist_triangle (P u) (P v) (P z)
    refine lt_of_le_of_ne hle ?_
    intro heq
    -- Collinear points contradict AffineIndependent!
    have hsum : (P u - P v) + (P v - P z) = P u - P z := by abel
    have hne1 : P u - P v ≠ 0 := sub_ne_zero.mpr (hind.injective.ne huv)
    have hne2 : P v - P z ≠ 0 := sub_ne_zero.mpr (hind.injective.ne hvz)
    have hnorm : ‖(P u - P v) + (P v - P z)‖ = ‖P u - P v‖ + ‖P v - P z‖ := by
      rw [hsum, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm]; exact heq
    -- Prove via inner product equality
    have hsq : ‖(P u - P v) + (P v - P z)‖ ^ 2 = (‖P u - P v‖ + ‖P v - P z‖) ^ 2 := by rw [hnorm]
    rw [norm_add_sq_real] at hsq
    have hinn : inner ℝ (P u - P v) (P v - P z) = ‖P u - P v‖ * ‖P v - P z‖ := by linarith
    have hzero : ‖‖P v - P z‖ • (P u - P v) - ‖P u - P v‖ • (P v - P z)‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _),
        RCLike.conj_to_real, hinn]
      ring
    have hlin : ‖P v - P z‖ • (P u - P v) - ‖P u - P v‖ • (P v - P z) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)
    have hli := (affineIndependent_iff_linearIndependent_vsub ℝ P v).mp hind
    have hcomb : ‖P v - P z‖ • (P u -ᵥ P v) + ‖P u - P v‖ • (P z -ᵥ P v) = 0 := by
      change ‖P v - P z‖ • (P u - P v) + ‖P u - P v‖ • (P z - P v) = 0
      rw [show P z - P v = -(P v - P z) by abel, smul_neg, ← sub_eq_add_neg]
      exact hlin
    have hcz := Fintype.linearIndependent_iff.mp hli
      (fun j : {x : Fin 4 // x ≠ v} =>
        if j.1 = u then ‖P v - P z‖ else if j.1 = z then ‖P u - P v‖ else 0) (by
          let hu : {x : Fin 4 // x ≠ v} := ⟨u, huv⟩
          let hz : {x : Fin 4 // x ≠ v} := ⟨z, hvz.symm⟩
          have hzu : hz ≠ hu := fun h => huz (congrArg Subtype.val h).symm
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ hu),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hzu, Finset.mem_univ hz⟩)]
          have hrest : ∑ j ∈ (Finset.univ.erase hu).erase hz,
              (if j.1 = u then ‖P v - P z‖ else if j.1 = z then ‖P u - P v‖ else 0) •
                (P j.1 -ᵥ P v) = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have hjz : j.1 ≠ z := fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext h)
            have hju : j.1 ≠ u := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Subtype.ext h)
            simp [hju, hjz]
          rw [hrest, add_zero]
          simp [hu, hz, huz.symm]
          exact hcomb) ⟨u, huv⟩
    simp at hcz
    exact hne2 hcz
  -- Look at the edge e5 = σ⁻¹ 5 (which has length w 5):
  -- Its two triangles use 4 other distinct edges e1, e2 and e3, e4!
  -- For any e5 : Fin 6, there exist 4 distinct edges forming two triangles with e5
  have hdist' : ∀ k : Fin 6, (w (σ k) : ℝ) = dist (P (edge k).1) (P (edge k).2) :=
    fun k => (hdist k).symm
  have h4_all : ∀ e5 : Fin 6, ∃ e1 e2 e3 e4 : Fin 6,
      ({e1, e2, e3, e4, e5} : Finset (Fin 6)).card = 5 ∧
      (w (σ e5) : ℝ) < (w (σ e1) : ℝ) + (w (σ e2) : ℝ) ∧
      (w (σ e5) : ℝ) < (w (σ e3) : ℝ) + (w (σ e4) : ℝ) := by
    intro e5
    fin_cases e5 <;> dsimp only
    · refine ⟨1, 3, 2, 4, by decide, ?_, ?_⟩
      · rw [hdist', hdist', hdist']
        simpa [edge, dist_comm] using htri 0 2 1 (by decide) (by decide) (by decide)
      · rw [hdist', hdist', hdist']
        simpa [edge, dist_comm] using htri 0 3 1 (by decide) (by decide) (by decide)
    · refine ⟨0, 3, 2, 5, by decide, ?_, ?_⟩
      · rw [hdist', hdist', hdist']
        simpa [edge, dist_comm] using htri 0 1 2 (by decide) (by decide) (by decide)
      · rw [hdist', hdist', hdist']
        simpa [edge, dist_comm] using htri 0 3 2 (by decide) (by decide) (by decide)
    · refine ⟨0, 4, 1, 5, by decide, ?_, ?_⟩
      · rw [hdist', hdist', hdist']
        simpa [edge, dist_comm] using htri 0 1 3 (by decide) (by decide) (by decide)
      · rw [hdist', hdist', hdist']
        simpa [edge, dist_comm] using htri 0 2 3 (by decide) (by decide) (by decide)
    · refine ⟨0, 1, 4, 5, by decide, ?_, ?_⟩
      · rw [hdist', hdist', hdist']
        simpa [edge, dist_comm] using htri 1 0 2 (by decide) (by decide) (by decide)
      · rw [hdist', hdist', hdist']
        simpa [edge, dist_comm] using htri 1 3 2 (by decide) (by decide) (by decide)
    · refine ⟨0, 2, 3, 5, by decide, ?_, ?_⟩
      · rw [hdist', hdist', hdist']
        simpa [edge, dist_comm] using htri 1 0 3 (by decide) (by decide) (by decide)
      · rw [hdist', hdist', hdist']
        simpa [edge, dist_comm] using htri 1 2 3 (by decide) (by decide) (by decide)
    · refine ⟨1, 2, 3, 4, by decide, ?_, ?_⟩
      · rw [hdist', hdist', hdist']
        simpa [edge, dist_comm] using htri 2 0 3 (by decide) (by decide) (by decide)
      · rw [hdist', hdist', hdist']
        simpa [edge, dist_comm] using htri 2 1 3 (by decide) (by decide) (by decide)
  set e5 := σ.symm 5
  have h4 := h4_all e5
  rcases h4 with ⟨e1, e2, e3, e4, hcard, hlt1, hlt2⟩
  have hlt1' : w 5 < w (σ e1) + w (σ e2) := by
    have : (w 5 : ℝ) < (w (σ e1) : ℝ) + (w (σ e2) : ℝ) := by simpa [e5] using hlt1
    exact_mod_cast this
  have hlt2' : w 5 < w (σ e3) + w (σ e4) := by
    have : (w 5 : ℝ) < (w (σ e3) : ℝ) + (w (σ e4) : ℝ) := by simpa [e5] using hlt2
    exact_mod_cast this
  -- σ e1, σ e2, σ e3, σ e4 are 4 distinct elements of {0,1,2,3,4}:
  -- at least one pair {σ e1, σ e2} or {σ e3, σ e4} avoids 4!
  -- Wait: among {a, b} and {c, d} disjoint in {0,1,2,3,4}, one pair has NO element = 4,
  -- so its elements are two distinct elements of {0,1,2,3}, hence ≤ 2 and ≤ 3!
  have hdistinct : ({σ e1, σ e2, σ e3, σ e4, (5 : Fin 6)} : Finset (Fin 6)).card = 5 := by
    have himg : ({e1, e2, e3, e4, e5} : Finset (Fin 6)).image σ =
        {σ e1, σ e2, σ e3, σ e4, 5} := by
      simp [Finset.image_insert, e5]
    rw [← himg, Finset.card_image_of_injective _ σ.injective, hcard]
  have hpair_le : (w (σ e1) + w (σ e2) ≤ w 2 + w 3) ∨ (w (σ e3) + w (σ e4) ≤ w 2 + w 3) := by
    have h4cases : ∀ a b c d : Fin 6,
        ({a, b, c, d, (5 : Fin 6)} : Finset (Fin 6)).card = 5 →
        ((a ≤ 2 ∧ b ≤ 3) ∨ (a ≤ 3 ∧ b ≤ 2) ∨ (c ≤ 2 ∧ d ≤ 3) ∨ (c ≤ 3 ∧ d ≤ 2)) := by
      decide
    rcases h4cases (σ e1) (σ e2) (σ e3) (σ e4) hdistinct with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (Nat.add_le_add (hmono h1) (hmono h2))
    · exact Or.inl (by linarith [hmono h1, hmono h2])
    · exact Or.inr (Nat.add_le_add (hmono h1) (hmono h2))
    · exact Or.inr (by linarith [hmono h1, hmono h2])
  rcases hpair_le with h | h <;> omega

private lemma isTetraSortedFast_iff {a0 a1 a2 a3 a4 a5 : ℕ}
    (h01 : a0 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (h34 : a3 ≤ a4) (h45 : a4 ≤ a5) :
    isTetraSortedFast a0 a1 a2 a3 a4 a5 = true ↔ IsTetra ![a0, a1, a2, a3, a4, a5] := by
  have hmono : Monotone ![a0, a1, a2, a3, a4, a5] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> omega
  unfold isTetraSortedFast
  split_ifs with hle
  · simp only [Bool.false_eq_true, false_iff]
    intro ht
    have := isTetra_sorted_c_d_gt_f hmono ht
    simp at this
    omega
  · exact (isTetra_iff_bool _).symm

/-- Multinomial count of permutations of a sorted 6-tuple (a0 ≤ a1 ≤ a2 ≤ a3 ≤ a4 ≤ a5). -/
private def mult6 (a0 a1 a2 a3 a4 a5 : ℕ) : ℕ :=
  let v : Fin 6 → ℕ := ![a0, a1, a2, a3, a4, a5]
  720 / (∏ x ∈ ({a0, a1, a2, a3, a4, a5} : Finset ℕ),
    ((Finset.univ : Finset (Fin 6)).filter fun i => v i = x).card.factorial)

private lemma card_fiber_sort (w : Fin 6 → ℕ) (_hmono : Monotone w) :
    ((Finset.univ : Finset (Equiv.Perm (Fin 6))).image (fun τ : Equiv.Perm (Fin 6) => fun i => w (τ i))).card =
      mult6 (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) := by
  let img := (Finset.univ : Finset (Equiv.Perm (Fin 6))).image (fun τ : Equiv.Perm (Fin 6) => fun i => w (τ i))
  let Stab := (Finset.univ : Finset (Equiv.Perm (Fin 6))).filter fun τ => ∀ i, w (τ i) = w i
  have hfib_eq : ∀ f ∈ img,
      ((Finset.univ : Finset (Equiv.Perm (Fin 6))).filter fun τ => (fun i => w (τ i)) = f).card = Stab.card := by
    intro f hf
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hf
    refine Finset.card_bij (fun τ _ => τ * σ⁻¹) ?_ ?_ ?_
    · intro τ hτ
      have hτ' : (fun i => w (τ i)) = fun i => w (σ i) := (Finset.mem_filter.mp hτ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
      have h1 := congrFun hτ' (σ⁻¹ i)
      simpa [Equiv.Perm.mul_apply] using h1
    · intro τ1 _ τ2 _ h; exact mul_right_cancel h
    · intro ρ hρ
      have hρ' : ∀ i, w (ρ i) = w i := (Finset.mem_filter.mp hρ).2
      refine ⟨ρ * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      funext i
      simpa [Equiv.Perm.mul_apply] using hρ' (σ i)
  have hprod : img.card * Stab.card = 720 := by
    have h720 : (Finset.univ : Finset (Equiv.Perm (Fin 6))).card = 720 := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      decide
    rw [← h720]
    have hsum := Finset.card_eq_sum_card_fiberwise
      (f := fun τ : Equiv.Perm (Fin 6) => fun i => w (τ i))
      (s := (Finset.univ : Finset (Equiv.Perm (Fin 6)))) (t := img)
      (fun τ hτ => Finset.mem_image_of_mem _ hτ)
    rw [hsum, Finset.sum_congr rfl hfib_eq, Finset.sum_const, smul_eq_mul]
  set S : Finset ℕ := {w 0, w 1, w 2, w 3, w 4, w 5}
  have hmem : ∀ i : Fin 6, w i ∈ S := by
    intro i; fin_cases i <;> simp [S]
  have hstab_card : Stab.card =
      ∏ x ∈ S, ((Finset.univ : Finset (Fin 6)).filter fun i => w i = x).card.factorial := by
    have hcard_sub : Stab.card = Fintype.card {τ : Equiv.Perm (Fin 6) // ∀ i, w (τ i) = w i} := by
      rw [Fintype.card_subtype]
    rw [hcard_sub]
    let e : {τ : Equiv.Perm (Fin 6) // ∀ i, w (τ i) = w i} ≃
        ∀ x : S, Equiv.Perm {i : Fin 6 // w i = x.1} := {
      toFun := fun ⟨τ, hτ⟩ x => {
        toFun := fun ⟨i, hi⟩ => ⟨τ i, (hτ i).trans hi⟩
        invFun := fun ⟨i, hi⟩ => ⟨τ⁻¹ i, by
          have h1 := hτ (τ⁻¹ i)
          change w (τ (τ.symm i)) = w (τ.symm i) at h1
          rw [τ.apply_symm_apply] at h1
          exact h1.symm.trans hi⟩
        left_inv := fun ⟨i, _⟩ => Subtype.ext (τ.symm_apply_apply i)
        right_inv := fun ⟨i, _⟩ => Subtype.ext (τ.apply_symm_apply i)
      }
      invFun := fun f =>
        have hsymm_cast : ∀ (a b : S) (hab : a = b) (j : Fin 6) (hja : w j = a.1) (hjb : w j = b.1),
            ((f a).symm ⟨j, hja⟩).1 = ((f b).symm ⟨j, hjb⟩).1 := by
          rintro a _ rfl j hja hjb; rfl
        have hto_cast : ∀ (a b : S) (hab : a = b) (j : Fin 6) (hja : w j = a.1) (hjb : w j = b.1),
            ((f a) ⟨j, hja⟩).1 = ((f b) ⟨j, hjb⟩).1 := by
          rintro a _ rfl j hja hjb; rfl
        ⟨{
          toFun := fun i => (f ⟨w i, hmem i⟩ ⟨i, rfl⟩).1
          invFun := fun i => ((f ⟨w i, hmem i⟩).symm ⟨i, rfl⟩).1
          left_inv := fun i => by
            dsimp only
            set y := f ⟨w i, hmem i⟩ ⟨i, rfl⟩
            have hy : w y.1 = w i := y.2
            rw [hsymm_cast ⟨w y.1, hmem y.1⟩ ⟨w i, hmem i⟩ (Subtype.ext hy) y.1 rfl hy]
            have h1 := Equiv.symm_apply_apply (f ⟨w i, hmem i⟩) ⟨i, rfl⟩
            exact congrArg Subtype.val h1
          right_inv := fun i => by
            dsimp only
            set y := (f ⟨w i, hmem i⟩).symm ⟨i, rfl⟩
            have hy : w y.1 = w i := y.2
            rw [hto_cast ⟨w y.1, hmem y.1⟩ ⟨w i, hmem i⟩ (Subtype.ext hy) y.1 rfl hy]
            have h1 := Equiv.apply_symm_apply (f ⟨w i, hmem i⟩) ⟨i, rfl⟩
            exact congrArg Subtype.val h1
        }, fun i => (f ⟨w i, hmem i⟩ ⟨i, rfl⟩).2⟩
      left_inv := fun ⟨τ, _⟩ => by ext i; rfl
      right_inv := fun f => by
        ext x ⟨i, hi⟩
        cases x with | mk val hval =>
        dsimp at hi ⊢
        subst hi
        rfl
    }
    rw [Fintype.card_congr e, Fintype.card_pi]
    simp only [Fintype.card_perm, Fintype.card_subtype]
    exact Finset.prod_coe_sort S (fun x => ((Finset.univ : Finset (Fin 6)).filter fun i => w i = x).card.factorial)
  have hstab_pos : 0 < Stab.card := Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩⟩
  unfold mult6
  dsimp only
  have hw_eq : (![w 0, w 1, w 2, w 3, w 4, w 5] : Fin 6 → ℕ) = w := by
    ext i; fin_cases i <;> rfl
  rw [hw_eq]
  change img.card = 720 / ∏ x ∈ S, ((Finset.univ : Finset (Fin 6)).filter fun i => w i = x).card.factorial
  rw [← hstab_card, ← hprod, Nat.mul_div_cancel _ hstab_pos]

private def aFast (n : ℕ) : ℕ :=
  ∑ a0 ∈ Finset.Icc 1 n,
    ∑ a1 ∈ Finset.Icc a0 n,
      ∑ a2 ∈ Finset.Icc a1 n,
        ∑ a3 ∈ Finset.Icc a2 n,
          ∑ a4 ∈ Finset.Icc a3 n,
            ∑ a5 ∈ Finset.Icc a4 n,
              if isTetraSortedFast a0 a1 a2 a3 a4 a5 then mult6 a0 a1 a2 a3 a4 a5 else 0

private lemma monotone_eq_of_perm {f g : Fin 6 → ℕ} (hf : Monotone f) (hg : Monotone g)
    (ρ : Equiv.Perm (Fin 6)) (hρ : ∀ i, f i = g (ρ i)) : f = g := by
  have hle : ∀ (u v : Fin 6 → ℕ), Monotone u → Monotone v →
      (∃ π : Equiv.Perm (Fin 6), ∀ i, u i = v (π i)) → ∀ i, u i ≤ v i := by
    intro u v hu hv ⟨π, hπ⟩ i
    by_contra hlt
    push Not at hlt
    -- #{j | u j ≤ v i} = #{j | v j ≤ v i} ≥ i + 1, while #{j | u j ≤ v i} ≤ i!
    have hcard_eq : (Finset.univ.filter fun j : Fin 6 => u j ≤ v i).card =
        (Finset.univ.filter fun j : Fin 6 => v j ≤ v i).card := by
      refine Finset.card_bij (fun j _ => π j) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        rwa [← hπ j]
      · intro j1 _ j2 _ h; exact π.injective h
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact ⟨π.symm k, by simp [hπ, hk], π.apply_symm_apply k⟩
    have hge : i.val + 1 ≤ (Finset.univ.filter fun j : Fin 6 => v j ≤ v i).card := by
      have hsub : Finset.Iic i ⊆ Finset.univ.filter fun j : Fin 6 => v j ≤ v i := by
        intro j hj
        simp only [Finset.mem_Iic] at hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hv hj
      calc i.val + 1 = (Finset.Iic i).card := by rw [Fin.card_Iic]
        _ ≤ (Finset.univ.filter fun j : Fin 6 => v j ≤ v i).card := Finset.card_le_card hsub
    have hlt_card : (Finset.univ.filter fun j : Fin 6 => u j ≤ v i).card ≤ i.val := by
      have hsub : (Finset.univ.filter fun j : Fin 6 => u j ≤ v i) ⊆ Finset.Iio i := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_Iio]
        by_contra hji
        push Not at hji
        have : v i < u j := lt_of_lt_of_le hlt (hu hji)
        omega
      calc (Finset.univ.filter fun j : Fin 6 => u j ≤ v i).card
          ≤ (Finset.Iio i).card := Finset.card_le_card hsub
        _ = i.val := Fin.card_Iio i
    omega
  ext i
  exact le_antisymm (hle f g hf hg ⟨ρ, hρ⟩ i)
    (hle g f hg hf ⟨ρ.symm, fun j => by rw [hρ (ρ.symm j), ρ.apply_symm_apply]⟩ i)

open Classical in
private lemma a_eq_aFast (n : ℕ) : a n = aFast n := by
  -- Map each v ∈ (Icc 1 n)^6 with IsTetra v to its monotone rearrangement v ∘ Tuple.sort v!
  let M : Finset (Fin 6 → ℕ) :=
    (Fintype.piFinset fun _ : Fin 6 => Finset.Icc 1 n).filter Monotone
  let S : Finset (Fin 6 → ℕ) :=
    (Fintype.piFinset fun _ : Fin 6 => Finset.Icc 1 n).filter IsTetra
  let sortFn : (Fin 6 → ℕ) → (Fin 6 → ℕ) := fun v => v ∘ Tuple.sort v
  have hmaps : ∀ v ∈ S, sortFn v ∈ M := by
    intro v hv
    have hv1 := (Finset.mem_filter.mp hv).1
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, Tuple.monotone_sort v⟩
    exact Fintype.mem_piFinset.mp hv1 (Tuple.sort v i)
  have hfib : ∀ w ∈ M,
      (S.filter fun v => sortFn v = w).card =
        if IsTetra w then mult6 (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) else 0 := by
    intro w hw
    have hw_in : w ∈ Fintype.piFinset (fun _ : Fin 6 => Finset.Icc 1 n) := (Finset.mem_filter.mp hw).1
    have hw_mono : Monotone w := (Finset.mem_filter.mp hw).2
    have hperm_eq : ∀ v : Fin 6 → ℕ, sortFn v = w ↔ ∃ τ : Equiv.Perm (Fin 6), v = fun i => w (τ i) := by
      intro v
      constructor
      · intro h; exact ⟨(Tuple.sort v)⁻¹, by ext i; simpa [sortFn] using congrFun h ((Tuple.sort v)⁻¹ i)⟩
      · rintro ⟨τ, rfl⟩
        exact monotone_eq_of_perm (Tuple.monotone_sort _) hw_mono (τ * Tuple.sort (fun i => w (τ i)))
          (fun i => rfl)
    by_cases hwt : IsTetra w
    · rw [if_pos hwt, ← card_fiber_sort w hw_mono]
      congr 1
      ext v
      simp only [Finset.mem_filter, S, Finset.mem_image, Finset.mem_univ, true_and, hperm_eq]
      constructor
      · rintro ⟨_, τ, rfl⟩; exact ⟨τ, rfl⟩
      · rintro ⟨τ, rfl⟩
        refine ⟨⟨Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp hw_in (τ i), ?_⟩, τ, rfl⟩
        rcases hwt with ⟨σ, P, hind, hdist⟩
        exact ⟨τ.symm * σ, P, hind, fun e => by simpa [Equiv.Perm.mul_apply] using hdist e⟩
    · rw [if_neg hwt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hvS hsort
      rw [hperm_eq] at hsort
      rcases hsort with ⟨τ, rfl⟩
      rcases (Finset.mem_filter.mp hvS).2 with ⟨σ, P, hind, hdist⟩
      exact hwt ⟨τ * σ, P, hind, fun e => by simpa [Equiv.Perm.mul_apply] using hdist e⟩
  have ha_sum : a n = ∑ w ∈ M, if IsTetra w then mult6 (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) else 0 := by
    change S.card = _
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    exact Finset.sum_congr rfl hfib
  rw [ha_sum]
  -- Now unfold sum over M into the 6 nested Icc sums of aFast n!
  unfold aFast
  -- Bijection between M and the nested sigma type!
  let T6 := (Finset.Icc 1 n).biUnion fun a0 =>
    (Finset.Icc a0 n).biUnion fun a1 =>
      (Finset.Icc a1 n).biUnion fun a2 =>
        (Finset.Icc a2 n).biUnion fun a3 =>
          (Finset.Icc a3 n).biUnion fun a4 =>
            (Finset.Icc a4 n).image fun a5 => (![a0, a1, a2, a3, a4, a5] : Fin 6 → ℕ)
  have hMT : M = T6 := by
    ext w
    simp only [M, T6, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
      Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨hw, hmono⟩
      refine ⟨w 0, hw 0, w 1, ⟨hmono (by decide), (hw 1).2⟩,
        w 2, ⟨hmono (by decide), (hw 2).2⟩, w 3, ⟨hmono (by decide), (hw 3).2⟩,
        w 4, ⟨hmono (by decide), (hw 4).2⟩, w 5, ⟨hmono (by decide), (hw 5).2⟩, ?_⟩
      ext i; fin_cases i <;> rfl
    · rintro ⟨a0, h0, a1, h1, a2, h2, a3, h3, a4, h4, a5, h5, rfl⟩
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · fin_cases i <;> simp <;> omega
      · fin_cases i <;> fin_cases j <;> simp_all <;> omega
  rw [hMT]
  -- Evaluate nested sum using pairwise disjointness!
  have hsum_step : ∀ (f : (Fin 6 → ℕ) → ℕ),
      ∑ w ∈ T6, f w =
      ∑ a0 ∈ Finset.Icc 1 n, ∑ a1 ∈ Finset.Icc a0 n, ∑ a2 ∈ Finset.Icc a1 n,
        ∑ a3 ∈ Finset.Icc a2 n, ∑ a4 ∈ Finset.Icc a3 n, ∑ a5 ∈ Finset.Icc a4 n,
          f ![a0, a1, a2, a3, a4, a5] := by
    intro f
    dsimp only [T6]
    rw [Finset.sum_biUnion (by
      intro x _ y _ hxy
      rw [Function.onFun, Finset.disjoint_left]
      intro w hwx hwy
      simp only [Finset.mem_biUnion, Finset.mem_image] at hwx hwy
      rcases hwx with ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
      rcases hwy with ⟨_, _, _, _, _, _, _, _, _, _, h⟩
      exact hxy (congrFun h 0).symm)]
    refine Finset.sum_congr rfl fun a0 _ => ?_
    rw [Finset.sum_biUnion (by
      intro x _ y _ hxy
      rw [Function.onFun, Finset.disjoint_left]
      intro w hwx hwy
      simp only [Finset.mem_biUnion, Finset.mem_image] at hwx hwy
      rcases hwx with ⟨_, _, _, _, _, _, _, _, rfl⟩
      rcases hwy with ⟨_, _, _, _, _, _, _, _, h⟩
      exact hxy (congrFun h 1).symm)]
    refine Finset.sum_congr rfl fun a1 _ => ?_
    rw [Finset.sum_biUnion (by
      intro x _ y _ hxy
      rw [Function.onFun, Finset.disjoint_left]
      intro w hwx hwy
      simp only [Finset.mem_biUnion, Finset.mem_image] at hwx hwy
      rcases hwx with ⟨_, _, _, _, _, _, rfl⟩
      rcases hwy with ⟨_, _, _, _, _, _, h⟩
      exact hxy (congrFun h 2).symm)]
    refine Finset.sum_congr rfl fun a2 _ => ?_
    rw [Finset.sum_biUnion (by
      intro x _ y _ hxy
      rw [Function.onFun, Finset.disjoint_left]
      intro w hwx hwy
      simp only [Finset.mem_biUnion, Finset.mem_image] at hwx hwy
      rcases hwx with ⟨_, _, _, _, rfl⟩
      rcases hwy with ⟨_, _, _, _, h⟩
      exact hxy (congrFun h 3).symm)]
    refine Finset.sum_congr rfl fun a3 _ => ?_
    rw [Finset.sum_biUnion (by
      intro x _ y _ hxy
      rw [Function.onFun, Finset.disjoint_left]
      intro w hwx hwy
      simp only [Finset.mem_image] at hwx hwy
      rcases hwx with ⟨_, _, rfl⟩
      rcases hwy with ⟨_, _, h⟩
      exact hxy (congrFun h 4).symm)]
    refine Finset.sum_congr rfl fun a4 _ => ?_
    rw [Finset.sum_image (by
      intro x _ y _ h
      exact congrFun h 5)]
  rw [hsum_step]
  refine Finset.sum_congr rfl fun a0 h0 =>
    Finset.sum_congr rfl fun a1 h1 =>
      Finset.sum_congr rfl fun a2 h2 =>
        Finset.sum_congr rfl fun a3 h3 =>
          Finset.sum_congr rfl fun a4 h4 =>
            Finset.sum_congr rfl fun a5 h5 => ?_
  have h1' := (Finset.mem_Icc.mp h1).1
  have h2' := (Finset.mem_Icc.mp h2).1
  have h3' := (Finset.mem_Icc.mp h3).1
  have h4' := (Finset.mem_Icc.mp h4).1
  have h5' := (Finset.mem_Icc.mp h5).1
  have hv0 : (![a0, a1, a2, a3, a4, a5] : Fin 6 → ℕ) 0 = a0 := rfl
  have hv1 : (![a0, a1, a2, a3, a4, a5] : Fin 6 → ℕ) 1 = a1 := rfl
  have hv2 : (![a0, a1, a2, a3, a4, a5] : Fin 6 → ℕ) 2 = a2 := rfl
  have hv3 : (![a0, a1, a2, a3, a4, a5] : Fin 6 → ℕ) 3 = a3 := rfl
  have hv4 : (![a0, a1, a2, a3, a4, a5] : Fin 6 → ℕ) 4 = a4 := rfl
  have hv5 : (![a0, a1, a2, a3, a4, a5] : Fin 6 → ℕ) 5 = a5 := rfl
  rw [hv0, hv1, hv2, hv3, hv4, hv5]
  by_cases ht : IsTetra ![a0, a1, a2, a3, a4, a5]
  · rw [if_pos ht, if_pos ((isTetraSortedFast_iff h1' h2' h3' h4' h5').mpr ht)]
  · rw [if_neg ht, if_neg (mt (isTetraSortedFast_iff h1' h2' h3' h4' h5').mp ht)]

private lemma aFast_vals :
    aFast 0 = 0 ∧ aFast 1 = 1 ∧ aFast 2 = 43 ∧ aFast 3 = 327 ∧
    aFast 4 = 1792 ∧ aFast 5 = 6139 ∧ aFast 6 = 17607 ∧ aFast 7 = 43291 := by
  decide

open Classical in
private lemma a_le_pow6 (n : ℕ) : a n ≤ n ^ 6 := by
  unfold a
  calc ((Fintype.piFinset fun _ : Fin 6 => Finset.Icc 1 n).filter IsTetra).card
      ≤ (Fintype.piFinset fun _ : Fin 6 => Finset.Icc 1 n).card := Finset.card_filter_le _ _
    _ = n ^ 6 := by simp

private lemma diff7_monomial (j : ℕ) (hj : j ≤ 6) :
    ∑ k ∈ Finset.range 8, (-1 : ℚ) ^ k * (Nat.choose 7 k : ℚ) * (k : ℚ) ^ j = 0 := by
  interval_cases j <;> norm_num [Finset.sum_range_succ, Nat.choose]

private lemma diff7_poly (p : Polynomial ℚ) (hdeg : p.natDegree ≤ 6) :
    ∑ k ∈ Finset.range 8, (-1 : ℚ) ^ k * (Nat.choose 7 k : ℚ) * p.eval (k : ℚ) = 0 := by
  have heval : ∀ k : ℕ, p.eval (k : ℚ) = ∑ j ∈ Finset.range 7, p.coeff j * (k : ℚ) ^ j := by
    intro k
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  simp_rw [heval, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj6 : j ≤ 6 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hfac : ∑ k ∈ Finset.range 8, (-1 : ℚ) ^ k * (Nat.choose 7 k : ℚ) * (p.coeff j * (k : ℚ) ^ j) =
      p.coeff j * ∑ k ∈ Finset.range 8, (-1 : ℚ) ^ k * (Nat.choose 7 k : ℚ) * (k : ℚ) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hfac, diff7_monomial j hj6, mul_zero]

private lemma poly_natDegree_le_six (p : Polynomial ℚ) (hp : ∀ n : ℕ, (a n : ℚ) = p.eval (n : ℚ)) :
    p.natDegree ≤ 6 := by
  by_contra hgt
  push Not at hgt
  set d := p.natDegree
  have hd7 : 7 ≤ d := hgt
  have hp0 : p ≠ 0 := by
    intro h0; dsimp only [d] at hd7; rw [h0, Polynomial.natDegree_zero] at hd7; omega
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
  -- For large n, |p.eval n| / n^d → |p.leadingCoeff| > 0, contradicting |p.eval n| ≤ n^6!
  have hbound : ∀ n : ℕ, 0 < n → |p.eval (n : ℚ)| ≤ (n : ℚ) ^ 6 := by
    intro n _
    rw [← hp n, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast a_le_pow6 n
  -- Elementary bound: |p.eval n| ≥ |lc| * n^d - (∑_{j < d} |p.coeff j|) * n^(d - 1)
  set C : ℚ := ∑ j ∈ Finset.range d, |p.coeff j|
  have hest : ∀ n : ℕ, 1 ≤ n →
      |p.leadingCoeff| * (n : ℚ) ^ d - C * (n : ℚ) ^ (d - 1) ≤ |p.eval (n : ℚ)| := by
    intro n hn
    have hsplit : p.eval (n : ℚ) =
        p.leadingCoeff * (n : ℚ) ^ d + ∑ j ∈ Finset.range d, p.coeff j * (n : ℚ) ^ j := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
      rfl
    have htail : |∑ j ∈ Finset.range d, p.coeff j * (n : ℚ) ^ j| ≤ C * (n : ℚ) ^ (d - 1) := by
      calc |∑ j ∈ Finset.range d, p.coeff j * (n : ℚ) ^ j|
          ≤ ∑ j ∈ Finset.range d, |p.coeff j * (n : ℚ) ^ j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.range d, |p.coeff j| * (n : ℚ) ^ j := by
            refine Finset.sum_congr rfl fun j _ => by
              rw [abs_mul, abs_of_nonneg (a := (n : ℚ) ^ j) (pow_nonneg (Nat.cast_nonneg n) j)]
        _ ≤ ∑ j ∈ Finset.range d, |p.coeff j| * (n : ℚ) ^ (d - 1) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjd : j ≤ d - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ (by exact_mod_cast hn) hjd) (abs_nonneg _)
        _ = C * (n : ℚ) ^ (d - 1) := (Finset.sum_mul _ _ _).symm
    rw [hsplit]
    have htri := abs_sub_abs_le_abs_sub (p.leadingCoeff * (n : ℚ) ^ d)
      (-(∑ j ∈ Finset.range d, p.coeff j * (n : ℚ) ^ j))
    rw [sub_neg_eq_add, abs_neg, abs_mul,
      abs_of_nonneg (a := (n : ℚ) ^ d) (pow_nonneg (Nat.cast_nonneg n) d)] at htri
    linarith
  have hlc_pos : 0 < |p.leadingCoeff| := abs_pos.mpr hlc
  obtain ⟨N, hN⟩ := exists_nat_gt ((C + 1) / |p.leadingCoeff|)
  set n : ℕ := max N 1
  have hn1 : 1 ≤ n := le_max_right N 1
  have hn_pos : 0 < n := hn1
  have hn_gt : (C + 1) / |p.leadingCoeff| < (n : ℚ) :=
    lt_of_lt_of_le hN (by exact_mod_cast le_max_left N 1)
  have hmul : C + 1 < |p.leadingCoeff| * (n : ℚ) := by
    rwa [div_lt_iff₀ hlc_pos, mul_comm] at hn_gt
  have hpow_ge : (n : ℚ) ^ 6 ≤ (n : ℚ) ^ (d - 1) :=
    pow_le_pow_right₀ (by exact_mod_cast hn1) (by omega)
  have hnd : (n : ℚ) ^ d = (n : ℚ) * (n : ℚ) ^ (d - 1) := by
    conv_lhs => rw [show d = 1 + (d - 1) by omega, pow_add, pow_one]
  have h1 := hest n hn1
  have h2 := hbound n hn_pos
  have hpow_pos : (0 : ℚ) < (n : ℚ) ^ (d - 1) := pow_pos (by exact_mod_cast hn_pos) _
  have hlt : (n : ℚ) ^ (d - 1) < |p.leadingCoeff| * (n : ℚ) ^ d - C * (n : ℚ) ^ (d - 1) := by
    rw [hnd]
    nlinarith
  linarith

private lemma part2_not_poly : ¬ ∃ p : Polynomial ℚ, ∀ n : ℕ, (a n : ℚ) = p.eval (n : ℚ) := by
  rintro ⟨p, hp⟩
  have hdeg := poly_natDegree_le_six p hp
  have hzero := diff7_poly p hdeg
  have hvals : ∀ k : ℕ, (a k : ℚ) = (aFast k : ℚ) := fun k => by rw [a_eq_aFast]
  have hsum_eq : ∑ k ∈ Finset.range 8, (-1 : ℚ) ^ k * (Nat.choose 7 k : ℚ) * p.eval (k : ℚ) =
      ∑ k ∈ Finset.range 8, (-1 : ℚ) ^ k * (Nat.choose 7 k : ℚ) * (aFast k : ℚ) := by
    refine Finset.sum_congr rfl fun k _ => by rw [← hp k, hvals k]
  rw [hsum_eq] at hzero
  rcases aFast_vals with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  have hval : ∑ k ∈ Finset.range 8, (-1 : ℚ) ^ k * (Nat.choose 7 k : ℚ) * (aFast k : ℚ) = 3210 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      h0, h1, h2, h3, h4, h5, h6, h7]
    norm_num [Nat.choose]
  linarith

theorem main_proof : type_of% @OMA.S_oeis_a346575.main :=
  ⟨part1_limit, part2_not_poly⟩

end OMA.A346575Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a346575.main :=
  OMA.A346575Proof.main_proof

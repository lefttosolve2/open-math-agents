import OMAStatements.S_mo_85126
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Proof of mo-85126 (Ando-Lin chromatic number bound)

We prove that for every finite nonempty simple graph `G` with adjacency matrix `A`,
if `G` is `n`-colorable, then `1 + posSq A hA / negSq A hA ≤ n`.

Using the spectral decomposition `A = Ap - Am` into positive and negative semidefinite
parts and the color-class diagonal projections `P k`, we compare the Frobenius norm
squared of the block-diagonal part `s` against `posSq` via entrywise Cauchy-Schwarz on
`R * P k * Rᵀ`, and against `posSq` and `negSq` via Cauchy-Schwarz on off-diagonal
color pairs using `trace (Ap * Am) = 0`.
-/

open OMA.S_mo_85126
open scoped Matrix

namespace OMA.P_mo_85126

private def frobSq {V : Type} [Fintype V] (M : Matrix V V ℝ) : ℝ :=
  ∑ u, ∑ v, M u v ^ 2

private lemma frobSq_eq_trace_transpose_mul {V : Type} [Fintype V] (M : Matrix V V ℝ) :
    frobSq M = (Mᵀ * M).trace := by
  simp only [frobSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  congr 1; ext u; congr 1; ext v; ring

private lemma frobSq_eq_trace_mul_of_symm {V : Type} [Fintype V] {M : Matrix V V ℝ}
    (hM : Mᵀ = M) : frobSq M = (M * M).trace := by
  rw [frobSq_eq_trace_transpose_mul, hM]

private lemma frobSq_diagonal {V : Type} [Fintype V] [DecidableEq V] (d : V → ℝ) :
    frobSq (Matrix.diagonal d) = ∑ i, d i ^ 2 := by
  simp [frobSq, Matrix.diagonal_apply]

private lemma posSq_eq_sum_max {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (hA : A.IsHermitian) :
    posSq A hA = ∑ i, max (hA.eigenvalues i) 0 ^ 2 := by
  unfold posSq
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [max_eq_left (le_of_lt h)]
  · rw [max_eq_right (not_lt.mp h)]; norm_num

private lemma negSq_eq_sum_max {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (hA : A.IsHermitian) :
    negSq A hA = ∑ i, max (-hA.eigenvalues i) 0 ^ 2 := by
  unfold negSq
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [max_eq_left (by linarith : (0 : ℝ) ≤ -hA.eigenvalues i)]; ring
  · rw [max_eq_right (by linarith : -hA.eigenvalues i ≤ 0)]; norm_num

private lemma posSq_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (hA : A.IsHermitian) : 0 ≤ posSq A hA := by
  rw [posSq_eq_sum_max]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma negSq_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (hA : A.IsHermitian) : 0 ≤ negSq A hA := by
  rw [negSq_eq_sum_max]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

end OMA.P_mo_85126

open OMA.P_mo_85126

theorem OMA.solution : type_of% @OMA.S_mo_85126.main := by
  intro V _ _ _ G _ hA n hcol
  obtain ⟨c⟩ := hcol
  set A : Matrix V V ℝ := G.adjMatrix ℝ
  have hn_pos : 0 < n := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact (c v₀).pos
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  set Spos : ℝ := posSq A hA
  set Sneg : ℝ := negSq A hA
  rcases eq_or_lt_of_le (posSq_nonneg A hA) with hpos0 | hpos
  · simp [Spos, ← hpos0, hn_ge_one]
  rcases eq_or_lt_of_le (negSq_nonneg A hA) with hneg0 | hneg
  · simp [Sneg, ← hneg0, hn_ge_one]
  -- Spectral decomposition A = Ap - Am
  let U : Matrix V V ℝ := (hA.eigenvectorUnitary : Matrix V V ℝ)
  have hU_star : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hUUt : U * Uᵀ = 1 := by
    rw [← hU_star]
    exact Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hUtU : Uᵀ * U = 1 := by
    rw [← hU_star]
    exact Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hA_spec : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
    have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa [U, hU_star, Function.comp_def] using h
  let dp : V → ℝ := fun i => max (hA.eigenvalues i) 0
  let dm : V → ℝ := fun i => max (-hA.eigenvalues i) 0
  let Ap : Matrix V V ℝ := U * Matrix.diagonal dp * Uᵀ
  let Am : Matrix V V ℝ := U * Matrix.diagonal dm * Uᵀ
  let R : Matrix V V ℝ := Matrix.diagonal (fun i => Real.sqrt (dp i)) * Uᵀ
  have hA_eq_sub : A = Ap - Am := by
    have hd : Matrix.diagonal hA.eigenvalues = Matrix.diagonal dp - Matrix.diagonal dm := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.sub_apply, dp, dm]
        rcases le_total (hA.eigenvalues i) 0 with h | h
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · simp [Matrix.diagonal_apply_ne _ hij]
    rw [hA_spec, hd, Matrix.mul_sub, Matrix.sub_mul]
  have hAp_symm : Apᵀ = Ap := by
    simp [Ap, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hAm_symm : Amᵀ = Am := by
    simp [Am, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hAp_eq_R : Ap = Rᵀ * R := by
    have hsq : Matrix.diagonal (fun i => Real.sqrt (dp i)) *
        Matrix.diagonal (fun i => Real.sqrt (dp i)) = Matrix.diagonal dp := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext i
      exact Real.mul_self_sqrt (le_max_right _ _)
    calc Ap = U * Matrix.diagonal dp * Uᵀ := rfl
      _ = U * (Matrix.diagonal (fun i => Real.sqrt (dp i)) *
            Matrix.diagonal (fun i => Real.sqrt (dp i))) * Uᵀ := by rw [hsq]
      _ = (U * Matrix.diagonal (fun i => Real.sqrt (dp i))) *
            (Matrix.diagonal (fun i => Real.sqrt (dp i)) * Uᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = Rᵀ * R := by
          simp [R, Matrix.transpose_mul, Matrix.diagonal_transpose]
  have hRRt_eq : R * Rᵀ = Matrix.diagonal dp := by
    calc R * Rᵀ = Matrix.diagonal (fun i => Real.sqrt (dp i)) * (Uᵀ * U) *
            Matrix.diagonal (fun i => Real.sqrt (dp i)) := by
          simp [R, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => Real.sqrt (dp i)) *
            Matrix.diagonal (fun i => Real.sqrt (dp i)) := by rw [hUtU, Matrix.mul_one]
      _ = Matrix.diagonal dp := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 1; ext i
          exact Real.mul_self_sqrt (le_max_right _ _)
  have hApAm : Ap * Am = 0 := by
    have hd : Matrix.diagonal dp * Matrix.diagonal dm = 0 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply, dp, dm]
        rcases le_total (hA.eigenvalues i) 0 with h | h
        · rw [max_eq_right h, zero_mul]
        · rw [max_eq_right (by linarith : -hA.eigenvalues i ≤ 0), mul_zero]
      · simp [Matrix.diagonal_apply_ne _ hij]
    calc Ap * Am = U * Matrix.diagonal dp * (Uᵀ * U) * Matrix.diagonal dm * Uᵀ := by
          simp [Ap, Am, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal dp * Matrix.diagonal dm) * Uᵀ := by
          rw [hUtU, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = 0 := by rw [hd, Matrix.mul_zero, Matrix.zero_mul]
  have hfrob_Ap : frobSq Ap = Spos := by
    rw [frobSq_eq_trace_mul_of_symm hAp_symm]
    have hmul : Ap * Ap = U * Matrix.diagonal (fun i => dp i ^ 2) * Uᵀ := by
      calc Ap * Ap = U * Matrix.diagonal dp * (Uᵀ * U) * Matrix.diagonal dp * Uᵀ := by
            simp [Ap, Matrix.mul_assoc]
        _ = U * (Matrix.diagonal dp * Matrix.diagonal dp) * Uᵀ := by
            rw [hUtU, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => dp i ^ 2) * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]; simp_rw [sq]
    rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUtU, Matrix.one_mul,
      Matrix.trace_diagonal]
    exact (posSq_eq_sum_max A hA).symm
  have hfrob_Am : frobSq Am = Sneg := by
    rw [frobSq_eq_trace_mul_of_symm hAm_symm]
    have hmul : Am * Am = U * Matrix.diagonal (fun i => dm i ^ 2) * Uᵀ := by
      calc Am * Am = U * Matrix.diagonal dm * (Uᵀ * U) * Matrix.diagonal dm * Uᵀ := by
            simp [Am, Matrix.mul_assoc]
        _ = U * (Matrix.diagonal dm * Matrix.diagonal dm) * Uᵀ := by
            rw [hUtU, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => dm i ^ 2) * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]; simp_rw [sq]
    rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUtU, Matrix.one_mul,
      Matrix.trace_diagonal]
    exact (negSq_eq_sum_max A hA).symm
  have hfrob_RRt : frobSq (R * Rᵀ) = Spos := by
    rw [hRRt_eq, frobSq_diagonal]
    exact (posSq_eq_sum_max A hA).symm
  -- Color-class projections
  let P : Fin n → Matrix V V ℝ := fun k => Matrix.diagonal (fun v => if c v = k then 1 else 0)
  have hP_symm : ∀ k, (P k)ᵀ = P k := fun k => Matrix.diagonal_transpose _
  have hP_idem : ∀ k, P k * P k = P k := by
    intro k
    simp only [P, Matrix.diagonal_mul_diagonal]
    congr 1; ext v
    split_ifs <;> norm_num
  have hP_sum : ∑ k : Fin n, P k = 1 := by
    ext u v
    rw [Matrix.sum_apply]
    by_cases huv : u = v
    · subst huv
      simp [P, Matrix.one_apply_eq]
    · simp [P, Matrix.diagonal_apply_ne _ huv, Matrix.one_apply_ne huv]
  have hA_same_color : ∀ u v, c u = c v → A u v = 0 := by
    intro u v hcv
    simp only [A, SimpleGraph.adjMatrix_apply]
    split_ifs with hadj
    · exact absurd hcv (c.valid hadj)
    · rfl
  have hAp_eq_Am_same_color : ∀ u v, c u = c v → Ap u v = Am u v := by
    intro u v hcv
    have h0 : A u v = 0 := hA_same_color u v hcv
    rw [hA_eq_sub, Matrix.sub_apply] at h0
    linarith
  -- Diagonal color-block sum s
  set s : ℝ := ∑ u : V, ∑ v : V, if c u = c v then Ap u v ^ 2 else 0
  have hP_Ap_P_apply : ∀ k u v,
      (P k * Ap * P k) u v = if c u = k ∧ c v = k then Ap u v else 0 := by
    intro k u v
    simp only [P, Matrix.diagonal_mul, Matrix.mul_diagonal]
    split_ifs <;> simp_all
  have hs_eq_sum_frob : ∑ k : Fin n, frobSq (P k * Ap * P k) = s := by
    simp only [frobSq, hP_Ap_P_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hcv : c u = c v
    · rw [if_pos hcv]
      rw [Finset.sum_eq_single (c u)]
      · simp [hcv]
      · intro k _ hk
        have : ¬ (c u = k ∧ c v = k) := fun h => hk h.1.symm
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hcv]
      refine Finset.sum_eq_zero fun k _ => ?_
      have : ¬ (c u = k ∧ c v = k) := fun h => hcv (h.1.trans h.2.symm)
      simp [this]
  -- Inequality 1: Spos ≤ n * s
  let M : Fin n → Matrix V V ℝ := fun k => R * P k * Rᵀ
  have hM_sum : ∑ k : Fin n, M k = R * Rᵀ := by
    calc ∑ k : Fin n, R * P k * Rᵀ = (∑ k : Fin n, R * P k) * Rᵀ := by
          rw [Finset.sum_mul]
      _ = R * (∑ k : Fin n, P k) * Rᵀ := by rw [Finset.mul_sum]
      _ = R * Rᵀ := by rw [hP_sum, Matrix.mul_one]
  have hM_symm : ∀ k, (M k)ᵀ = M k := by
    intro k
    simp [M, Matrix.transpose_mul, hP_symm k, Matrix.mul_assoc]
  have hM_frob : ∀ k, frobSq (M k) = frobSq (P k * Ap * P k) := by
    intro k
    have hPAP_symm : (P k * Ap * P k)ᵀ = P k * Ap * P k := by
      simp [Matrix.transpose_mul, hP_symm k, hAp_symm, Matrix.mul_assoc]
    rw [frobSq_eq_trace_mul_of_symm (hM_symm k), frobSq_eq_trace_mul_of_symm hPAP_symm]
    calc (M k * M k).trace
        = ((R * P k * Rᵀ * R * P k) * Rᵀ).trace := by simp [M, Matrix.mul_assoc]
      _ = (Rᵀ * (R * P k * Rᵀ * R * P k)).trace := Matrix.trace_mul_comm _ _
      _ = (Ap * P k * Ap * P k).trace := by
          have h1 : Rᵀ * (R * P k * Rᵀ * R * P k) = (Rᵀ * R) * P k * (Rᵀ * R) * P k := by
            simp only [Matrix.mul_assoc]
          rw [h1, ← hAp_eq_R]
      _ = (Ap * (P k * P k) * Ap * (P k * P k)).trace := by rw [hP_idem k]
      _ = ((Ap * P k * P k * Ap * P k) * P k).trace := by simp [Matrix.mul_assoc]
      _ = (P k * (Ap * P k * P k * Ap * P k)).trace := Matrix.trace_mul_comm _ _
      _ = (P k * Ap * P k * (P k * Ap * P k)).trace := by simp [Matrix.mul_assoc]
  have hineq1 : Spos ≤ (n : ℝ) * s := by
    rw [← hfrob_RRt, ← hM_sum, ← hs_eq_sum_frob]
    simp_rw [← hM_frob]
    calc frobSq (∑ k : Fin n, M k)
        = ∑ u : V, ∑ v : V, (∑ k : Fin n, M k u v) ^ 2 := by
          simp only [frobSq, Matrix.sum_apply]
      _ ≤ ∑ u : V, ∑ v : V, (n : ℝ) * ∑ k : Fin n, M k u v ^ 2 := by
          refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
          have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
            (f := fun k => M k u v)
          simpa using hcs
      _ = (n : ℝ) * ∑ k : Fin n, frobSq (M k) := by
          simp only [frobSq, ← Finset.mul_sum]
          congr 1
          calc ∑ u : V, ∑ v : V, ∑ k : Fin n, M k u v ^ 2
              = ∑ u : V, ∑ k : Fin n, ∑ v : V, M k u v ^ 2 :=
                Finset.sum_congr rfl fun u _ => Finset.sum_comm
            _ = ∑ k : Fin n, ∑ u : V, ∑ v : V, M k u v ^ 2 := Finset.sum_comm
  -- Inequality 2: s * (Spos + Sneg) ≤ Spos * Sneg
  have htrace_zero : ∑ p : V × V, Ap p.1 p.2 * Am p.1 p.2 = 0 := by
    have h0 : (Ap * Am).trace = 0 := by rw [hApAm, Matrix.trace_zero]
    rw [Fintype.sum_prod_type]
    rw [← h0]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    have hv : Am v u = Am u v := by
      have := congr_fun (congr_fun hAm_symm u) v
      simpa [Matrix.transpose_apply] using this
    rw [hv]
  let E : Finset (V × V) := Finset.univ.filter (fun p : V × V => c p.1 = c p.2)
  let D : Finset (V × V) := Finset.univ.filter (fun p : V × V => ¬ c p.1 = c p.2)
  have hE_Ap_sq : ∑ p ∈ E, Ap p.1 p.2 ^ 2 = s := by
    simp only [E, Finset.sum_filter, s, Fintype.sum_prod_type]
  have hE_Am_sq : ∑ p ∈ E, Am p.1 p.2 ^ 2 = s := by
    rw [← hE_Ap_sq]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hcp : c p.1 = c p.2 := (Finset.mem_filter.mp hp).2
    rw [hAp_eq_Am_same_color p.1 p.2 hcp]
  have hE_prod : ∑ p ∈ E, Ap p.1 p.2 * Am p.1 p.2 = s := by
    rw [← hE_Ap_sq]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hcp : c p.1 = c p.2 := (Finset.mem_filter.mp hp).2
    rw [← hAp_eq_Am_same_color p.1 p.2 hcp, sq]
  have hD_prod : ∑ p ∈ D, Ap p.1 p.2 * Am p.1 p.2 = -s := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (V × V))
      (fun p : V × V => c p.1 = c p.2) (fun p => Ap p.1 p.2 * Am p.1 p.2)
    change ∑ p ∈ E, Ap p.1 p.2 * Am p.1 p.2 + ∑ p ∈ D, Ap p.1 p.2 * Am p.1 p.2 =
      ∑ p : V × V, Ap p.1 p.2 * Am p.1 p.2 at hsplit
    linarith [hE_prod, htrace_zero]
  have hD_Ap_sq : ∑ p ∈ D, Ap p.1 p.2 ^ 2 = Spos - s := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (V × V))
      (fun p : V × V => c p.1 = c p.2) (fun p => Ap p.1 p.2 ^ 2)
    have htot : ∑ p : V × V, Ap p.1 p.2 ^ 2 = Spos := by
      rw [Fintype.sum_prod_type]; exact hfrob_Ap
    change ∑ p ∈ E, Ap p.1 p.2 ^ 2 + ∑ p ∈ D, Ap p.1 p.2 ^ 2 =
      ∑ p : V × V, Ap p.1 p.2 ^ 2 at hsplit
    linarith [hE_Ap_sq, htot]
  have hD_Am_sq : ∑ p ∈ D, Am p.1 p.2 ^ 2 = Sneg - s := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (V × V))
      (fun p : V × V => c p.1 = c p.2) (fun p => Am p.1 p.2 ^ 2)
    have htot : ∑ p : V × V, Am p.1 p.2 ^ 2 = Sneg := by
      rw [Fintype.sum_prod_type]; exact hfrob_Am
    change ∑ p ∈ E, Am p.1 p.2 ^ 2 + ∑ p ∈ D, Am p.1 p.2 ^ 2 =
      ∑ p : V × V, Am p.1 p.2 ^ 2 at hsplit
    linarith [hE_Am_sq, htot]
  have hineq2 : s * (Spos + Sneg) ≤ Spos * Sneg := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq D (fun p => Ap p.1 p.2) (fun p => Am p.1 p.2)
    rw [hD_prod, hD_Ap_sq, hD_Am_sq] at hcs
    nlinarith
  -- Conclude 1 + Spos / Sneg ≤ n
  have hprod : Spos * (Spos + Sneg) ≤ (n : ℝ) * (Spos * Sneg) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hmain : Spos + Sneg ≤ (n : ℝ) * Sneg := by nlinarith
  have hdiv : Spos / Sneg ≤ (n : ℝ) - 1 := by
    rw [div_le_iff₀ hneg]
    linarith
  linarith

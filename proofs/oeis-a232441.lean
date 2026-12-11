import OMAStatements.S_oeis_a232441
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

namespace Conjectures.PathCosines
open SimpleGraph Matrix Finset Real
open scoped Matrix Classical
noncomputable section

private def up (R : Type*) [Zero R] [One R] (d : ℕ) : Matrix (Fin d) (Fin d) R :=
  fun i j => if i.val + 1 = j.val then 1 else 0

private lemma adj_split (R : Type*) [Semiring R] (d : ℕ) :
    (pathGraph d).adjMatrix R = up R d + (up R d)ᵀ := by
  ext i j
  simp only [adjMatrix_apply, pathGraph_adj, Matrix.add_apply, transpose_apply, up]
  split_ifs <;> simp_all; omega

private def θ {d : ℕ} (j : Fin d) := ((j.val : ℝ) + 1) * π / (d + 1)
private def ev {d : ℕ} (j : Fin d) := 2 * cos (θ j)
private def v {d : ℕ} (j i : Fin d) := sin (((i.val : ℝ) + 1) * θ j)

private lemma θ_bd {d : ℕ} (j : Fin d) : 0 < θ j ∧ θ j < π := by
  have H : (j.val : ℝ) < d := by exact_mod_cast j.isLt
  refine ⟨by unfold θ; positivity, (div_lt_iff₀ (by positivity)).mpr ?_⟩
  nlinarith [mul_pos (sub_pos.mpr H) pi_pos]

private lemma ev_eq {d : ℕ} (j : Fin d) : (pathGraph d).adjMatrix ℝ *ᵥ v j = ev j • v j := by
  rw [adj_split, add_mulVec]; ext i
  have hr : (up ℝ d *ᵥ v j) i = sin (((i.val : ℝ) + 2) * θ j) := by
    change ∑ k, up ℝ d i k * v j k = _
    by_cases h : i.val + 1 < d
    · rw [sum_eq_single ⟨i.val + 1, h⟩]
      · simp [up, v]; congr 2; ring
      · intro k _ ne; rw [up, if_neg (fun e => ne (Fin.ext e.symm)), zero_mul]
      · simp
    · simp only [show ∀ k : Fin d, up ℝ d i k = 0 from fun k => if_neg (by omega), zero_mul, sum_const_zero]
      rw [show ((i.val : ℝ) + 2) * θ j = (j.val + 1 : ℕ) * π by
        have : (i.val : ℝ) + 2 = d + 1 := by exact_mod_cast (show i.val + 2 = d + 1 by omega)
        rw [this, θ]; push_cast; field_simp, sin_nat_mul_pi]
  have hl : ((up ℝ d)ᵀ *ᵥ v j) i = sin ((i.val : ℝ) * θ j) := by
    change ∑ k, up ℝ d k i * v j k = _
    by_cases h : 0 < i.val
    · rw [sum_eq_single ⟨i.val - 1, by omega⟩]
      · rw [up, if_pos (by dsimp; omega), one_mul, v]; congr 2; exact_mod_cast (show i.val - 1 + 1 = i.val by omega)
      · intro k _ ne; rw [up, if_neg (fun e => ne (Fin.ext (by dsimp; omega))), zero_mul]
      · simp
    · simp [show ∀ k : Fin d, up ℝ d k i = 0 from fun k => if_neg (by omega), show i.val = 0 by omega]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hr, hl, v, ev]
  rw [show ((i.val : ℝ) + 2) * θ j = ((i.val : ℝ) + 1) * θ j + θ j by ring,
    show (i.val : ℝ) * θ j = ((i.val : ℝ) + 1) * θ j - θ j by ring, sin_add, sin_sub]; ring

private lemma spec_tr (d s : ℕ) : ((pathGraph d).adjMatrix ℝ ^ s).trace = ∑ j : Fin d, ev j ^ s := by
  have hinj : Function.Injective (@ev d) := fun i j e => by
    have e' := strictAntiOn_cos.injOn ⟨(θ_bd i).1.le, (θ_bd i).2.le⟩ ⟨(θ_bd j).1.le, (θ_bd j).2.le⟩
      (by unfold ev at e; linarith)
    apply Fin.ext
    have h : (i.val : ℝ) + 1 = j.val + 1 :=
      mul_right_cancel₀ pi_ne_zero ((div_left_inj' (by positivity : (d : ℝ) + 1 ≠ 0)).mp e')
    exact_mod_cast add_right_cancel h
  have hind : LinearIndependent ℝ (@v d) := by
    apply Module.End.eigenvectors_linearIndependent' ((pathGraph d).adjMatrix ℝ).mulVecLin _ hinj
    exact fun j => ⟨Module.End.mem_eigenspace_iff.mpr (ev_eq j), fun e =>
      (sin_pos_of_pos_of_lt_pi (θ_bd j).1 (θ_bd j).2).ne'
        (by simpa [v] using congrFun e ⟨0, by have := j.isLt; omega⟩)⟩
  let A := (pathGraph d).adjMatrix ℝ; let V : Matrix (Fin d) (Fin d) ℝ := fun i j => v j i; let D := diagonal (@ev d)
  have hu : IsUnit V.det := V.isUnit_iff_isUnit_det.mp (linearIndependent_cols_iff_isUnit.mp hind)
  have hAV : A * V = V * D := by
    ext i j
    have e := congrFun (ev_eq j) i
    change (∑ k, A i k * V k j) = _ at e
    change (∑ k, A i k * V k j) = (V * D) i j
    rw [mul_diagonal]; exact e.trans (mul_comm ..)
  have hpow : A ^ s * V = V * D ^ s := by
    induction s with | zero => simp | succ s ih => rw [pow_succ, Matrix.mul_assoc, hAV, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]
  have hsim : A ^ s = V * D ^ s * V⁻¹ := by rw [← hpow, Matrix.mul_assoc, mul_nonsing_inv _ hu, mul_one]
  rw [hsim, trace_mul_comm, ← Matrix.mul_assoc, nonsing_inv_mul _ hu, one_mul]
  simp [D, diagonal_pow, Matrix.trace]

private lemma tr_eq (R : Type*) [Semiring R] (d k : ℕ) :
    ((pathGraph d).adjMatrix R ^ (2 * k)).trace = (OMA.S_oeis_a232441.closedCount d k : R) := by
  simp only [OMA.S_oeis_a232441.closedCount, Nat.cast_sum, Matrix.trace, Matrix.diag_apply,
    adjMatrix_pow_apply_eq_card_walk, Nat.card_eq_fintype_card]; rfl

theorem jeffery (n k : ℕ) (hn : 3 ≤ n) :
    OMA.S_oeis_a232441.cosineSum n k = ((OMA.S_oeis_a232441.closedCount (n - 1) k / 2 : ℕ) : ℝ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.succ_sub_one, OMA.S_oeis_a232441.cosineSum, show d + 1 - (d + 1) / 2 - 1 = d / 2 by omega, mul_sum]
  let f (i : ℕ) : ℝ := (2 * cos (((i : ℝ) + 1) * π / (d + 1))) ^ (2 * k)
  have hsum : (∑ i ∈ range (d / 2), 2 ^ (2 * k) * cos (((i : ℝ) + 1) * π / (d + 1 : ℕ)) ^ (2 * k)) =
      ∑ i ∈ range (d / 2), f i := sum_congr rfl fun i _ => by simp [f, mul_pow]
  rw [hsum]
  have htrN : ((pathGraph d).adjMatrix ℕ ^ (2 * k)).trace = OMA.S_oeis_a232441.closedCount d k := by
    simpa using tr_eq ℕ d k
  by_cases hz : k = 0
  · subst k; simp [f, ← htrN, Matrix.trace]
  · have hev : 2 ∣ OMA.S_oeis_a232441.closedCount d k := by
      rw [← htrN, show 2 * k = (2 * k - 1) + 1 by omega]
      let A := (pathGraph d).adjMatrix ℕ; let U := up ℕ d
      refine ⟨(A ^ (2 * k - 1) * U).trace, ?_⟩
      have h : (A ^ (2 * k - 1) * Uᵀ).trace = (A ^ (2 * k - 1) * U).trace := by
        rw [← Matrix.trace_transpose, transpose_mul, transpose_transpose, transpose_pow, isSymm_adjMatrix, trace_mul_comm]
      change (A ^ ((2 * k - 1) + 1)).trace = _
      rw [pow_succ, show A ^ (2 * k - 1) * A = A ^ (2 * k - 1) * (U + Uᵀ) by rw [show A = U + Uᵀ from adj_split ℕ d],
        Matrix.mul_add, trace_add, h, ← two_mul]
    have hfull : (OMA.S_oeis_a232441.closedCount d k : ℝ) = ∑ i ∈ range d, f i := by
      rw [← tr_eq ℝ, spec_tr, ← Fin.sum_univ_eq_sum_range]; rfl
    have hrefl {i : ℕ} (hi : i < d) : f (d - 1 - i) = f i := by
      dsimp [f]
      have th : (((d - 1 - i : ℕ) : ℝ) + 1) * π / (d + 1) = π - ((i : ℝ) + 1) * π / (d + 1) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; field_simp; ring
      rw [th, cos_pi_sub, show 2 * -cos (((i : ℝ) + 1) * π / (d + 1)) = -(2 * cos (((i : ℝ) + 1) * π / (d + 1))) by ring,
        Even.neg_pow (even_two_mul k)]
    have hpair : (OMA.S_oeis_a232441.closedCount d k : ℝ) = 2 * ∑ i ∈ range (d / 2), f i := by
      rw [hfull]
      let h := d / 2
      have refl (off : ℕ) (e : off + h = d) : ∑ i ∈ range h, f (off + i) = ∑ i ∈ range h, f i := by
        rw [← sum_range_reflect f h]
        refine sum_congr rfl fun i hi => ?_
        have hlt := mem_range.mp hi
        simpa [show d - 1 - (off + i) = h - 1 - i by omega] using (hrefl (i := off + i) (by omega)).symm
      rcases (show d = 2 * h ∨ d = 2 * h + 1 by dsimp [h]; omega) with he | ho
      · nth_rw 1 [show d = h + h by omega]; rw [sum_range_add, refl h (by omega), two_mul]
      · nth_rw 1 [show d = (h + 1) + h by omega]
        rw [sum_range_add, refl (h + 1) (by omega), sum_range_succ]
        have z : f h = 0 := by
          dsimp [f]; rw [show ((h : ℝ) + 1) * π / (d + 1) = π / 2 by rw [ho]; push_cast; field_simp; ring,
            cos_pi_div_two, mul_zero, zero_pow (by omega)]
        rw [z, add_zero, two_mul]
    obtain ⟨q, hq⟩ := hev
    rw [hq] at hpair ⊢; rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]; push_cast at hpair; linarith

end
end Conjectures.PathCosines

theorem OMA.solution : type_of% @OMA.S_oeis_a232441.main := Conjectures.PathCosines.jeffery

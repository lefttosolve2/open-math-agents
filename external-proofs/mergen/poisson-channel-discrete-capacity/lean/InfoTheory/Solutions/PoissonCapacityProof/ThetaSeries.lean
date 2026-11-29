import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace InfoTheory.Solutions.PoissonChannelDiscreteCapacity

/-- Bounds a variance-one Gaussian whose argument is the difference of two points
in unit cells with indices separated by `j`. -/
noncomputable def gaussianCellMajorant (j : ℤ) : ℝ :=
  Real.exp (-(max 0 (|(j : ℝ)| - 1)) ^ 2 / 2)

theorem gaussianCellMajorant_nonneg (j : ℤ) : 0 ≤ gaussianCellMajorant j :=
  (Real.exp_pos _).le

theorem summable_gaussianCellMajorant : Summable gaussianCellMajorant := by
  have hgeom : Summable (fun n : ℕ => Real.exp (-(n : ℝ) / 2)) := by
    have hg := summable_geometric_of_norm_lt_one (x := Real.exp (-(1 : ℝ) / 2)) (by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
      norm_num)
    refine hg.congr fun n => ?_
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hint : Summable (fun j : ℤ => Real.exp (1 - |(j : ℝ)| / 2)) := by
    refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
    · refine (hgeom.mul_left (Real.exp 1)).congr fun n => ?_
      simp only [Int.cast_natCast, abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) by positivity), sub_eq_add_neg,
        Real.exp_add, neg_div]
    · refine (hgeom.mul_left (Real.exp 1)).congr fun n => ?_
      simp only [Int.cast_neg, Int.cast_natCast, abs_neg,
        abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) by positivity), sub_eq_add_neg, Real.exp_add, neg_div]
  refine hint.of_nonneg_of_le gaussianCellMajorant_nonneg fun j => ?_
  apply Real.exp_le_exp.mpr
  change -(max 0 (|(j : ℝ)| - 1)) ^ 2 / 2 ≤ 1 - |(j : ℝ)| / 2
  by_cases hj : |(j : ℝ)| ≤ 2
  · nlinarith [sq_nonneg (max 0 (|(j : ℝ)| - 1))]
  · have hnonneg : 0 ≤ |(j : ℝ)| - 1 := by linarith
    rw [max_eq_right hnonneg]
    nlinarith [sq_nonneg (|(j : ℝ)| - 2)]

theorem gaussianCellMajorant_tsum_nonneg : 0 ≤ ∑' j : ℤ, gaussianCellMajorant j :=
  tsum_nonneg gaussianCellMajorant_nonneg

theorem gaussian_le_cellMajorant (t z : ℝ) :
    Real.exp (-(t - z) ^ 2 / 2) ≤ gaussianCellMajorant (⌊z⌋ - ⌊t⌋) := by
  let dt := Int.fract t
  let dz := Int.fract z
  have hdt : 0 ≤ dt ∧ dt < 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hdz : 0 ≤ dz ∧ dz < 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hdiff : |dt - dz| ≤ 1 := abs_le.mpr ⟨by linarith [hdt.1, hdz.2],
    by linarith [hdt.2, hdz.1]⟩
  have habs : |((⌊z⌋ - ⌊t⌋ : ℤ) : ℝ)| ≤ |t - z| + 1 := by
    have heq : (((⌊z⌋ - ⌊t⌋ : ℤ) : ℝ)) = -(t - z) + (dt - dz) := by
      simp only [dt, dz, Int.fract, Int.cast_sub]
      ring
    rw [heq]
    have h := abs_add_le (-(t - z)) (dt - dz)
    rw [abs_neg] at h
    linarith
  have hmax : max 0 (|((⌊z⌋ - ⌊t⌋ : ℤ) : ℝ)| - 1) ≤ |t - z| :=
    max_le (abs_nonneg _) (by linarith)
  have hsquare := pow_le_pow_left₀ (le_max_left 0 _) hmax 2
  rw [sq_abs] at hsquare
  exact Real.exp_le_exp.mpr (by linarith)

theorem summable_gaussian_lattice (L : ℕ) (hL : L ≠ 0) (t z : ℝ) :
    Summable (fun n : ℤ => Real.exp (-(t - (z + (n : ℝ) * (L : ℝ))) ^ 2 / 2)) := by
  let cell (n : ℤ) := ⌊z⌋ + n * (L : ℤ) - ⌊t⌋
  have hcell : Function.Injective cell := by
    intro a b hab
    have heq : a * (L : ℤ) = b * (L : ℤ) := by
      dsimp [cell] at hab
      omega
    exact mul_right_cancel₀ (by exact_mod_cast hL) heq
  refine (summable_gaussianCellMajorant.comp_injective hcell).of_nonneg_of_le
    (fun n => (Real.exp_pos _).le) fun n => ?_
  have hf : ⌊z + (n : ℝ) * (L : ℝ)⌋ = ⌊z⌋ + n * (L : ℤ) := by
    rw [← Int.cast_natCast, ← Int.cast_mul, Int.floor_add_intCast]
  simpa only [Function.comp_apply, cell, ← hf] using
    gaussian_le_cellMajorant t (z + (n : ℝ) * (L : ℝ))

/-- Pointwise bound for a wrapped Gaussian mixture in terms of its input masses in
the unit cells modulo its integral period. Centers at the period count in cell zero. -/
theorem gaussian_sum_bound_of_cell_mass {ι : Type*} [Fintype ι]
    (L : ℕ) (hL : L ≠ 0) (z w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (C : ℝ)
    (hcell : ∀ r : Fin L,
      (∑ i, if ⌊z i⌋ % (L : ℤ) = ((r : ℕ) : ℤ) then w i else 0) ≤ C) (t : ℝ) :
    (∑ i, w i * (∑' n : ℤ, Real.exp (-(t - (z i + (n : ℝ) * (L : ℝ))) ^ 2 / 2))) ≤
      C * (∑' j : ℤ, gaussianCellMajorant j) := by
  classical
  let : NeZero L := ⟨hL⟩
  let q (i : ι) := ((Int.divModEquiv L) ⌊z i⌋).1
  let r (i : ι) := ((Int.divModEquiv L) ⌊z i⌋).2
  have hdecomp (i : ι) : q i * (L : ℤ) + ((r i : ℕ) : ℤ) = ⌊z i⌋ := by
    simpa only [q, r, ← Int.divModEquiv_symm_apply] using
      (Int.divModEquiv L).symm_apply_apply ⌊z i⌋
  have hresidue (i : ι) : ⌊z i⌋ % (L : ℤ) = ((r i : ℕ) : ℤ) := by
    rw [← hdecomp i, add_comm, Int.add_mul_emod_self_right]
    exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (r i).isLt)
  let e : Fin L × ℤ ≃ ℤ :=
    ((Equiv.prodComm (Fin L) ℤ).trans (Int.divModEquiv L).symm).trans (Equiv.subRight ⌊t⌋)
  let part (s : Fin L) (n : ℤ) := gaussianCellMajorant (e (s, n))
  have he (s : Fin L) (n : ℤ) : e (s, n) = n * (L : ℤ) + ((s : ℕ) : ℤ) - ⌊t⌋ := by
    simp [e, Int.divModEquiv_symm_apply]
  have hsprod : Summable (fun p : Fin L × ℤ => part p.1 p.2) :=
    e.summable_iff.mpr summable_gaussianCellMajorant
  have hspart (s : Fin L) : Summable (part s) :=
    hsprod.comp_injective (i := fun n => (s, n)) fun _ _ h => congrArg Prod.snd h
  have htotal : (∑ s : Fin L, ∑' n : ℤ, part s n) = ∑' j : ℤ, gaussianCellMajorant j := by
    calc
      _ = ∑' s : Fin L, ∑' n : ℤ, part s n := (tsum_fintype _).symm
      _ = ∑' p : Fin L × ℤ, part p.1 p.2 := (hsprod.tsum_prod' hspart).symm
      _ = _ := e.tsum_eq gaussianCellMajorant
  have hpos (s : Fin L) : 0 ≤ ∑' n : ℤ, part s n :=
    tsum_nonneg fun n => gaussianCellMajorant_nonneg _
  have hpoint (i : ι) (n : ℤ) :
      Real.exp (-(t - (z i + (n : ℝ) * (L : ℝ))) ^ 2 / 2) ≤ part (r i) (n + q i) := by
    have hf : ⌊z i + (n : ℝ) * (L : ℝ)⌋ = ⌊z i⌋ + n * (L : ℤ) := by
      rw [← Int.cast_natCast, ← Int.cast_mul, Int.floor_add_intCast]
    unfold part
    rw [he, add_mul, add_assoc, hdecomp i, add_comm (n * (L : ℤ)), ← hf]
    exact gaussian_le_cellMajorant t _
  have hinner (i : ι) :
      (∑' n : ℤ, Real.exp (-(t - (z i + (n : ℝ) * (L : ℝ))) ^ 2 / 2)) ≤
        ∑' n : ℤ, part (r i) n := by
    let ei := Equiv.addRight (q i)
    have hs := ei.summable_iff.mpr (hspart (r i))
    have hs' := summable_gaussian_lattice L hL t (z i)
    exact (hs'.tsum_le_tsum (hpoint i) hs).trans_eq (ei.tsum_eq (part (r i)))
  calc
    _ ≤ ∑ i, w i * ∑' n : ℤ, part (r i) n :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hinner i) (hw i)
    _ = ∑ s : Fin L, (∑ i, if r i = s then w i else 0) * ∑' n : ℤ, part s n := by
      simp only [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    _ ≤ ∑ s : Fin L, C * ∑' n : ℤ, part s n := by
      refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right ?_ (hpos s)
      simpa only [hresidue, Int.natCast_inj, Fin.val_inj] using hcell s
    _ = _ := by rw [← Finset.mul_sum, htotal]

/-- A modular unit cell in the closed peak interval contains at most two ordinary
unit cells. The extra contribution can occur at the right endpoint only. -/
theorem modular_cell_mass_le_twice {ι : Type*} [Fintype ι]
    (L : ℕ) (z w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hz : ∀ i, 0 ≤ z i ∧ z i ≤ (L : ℝ)) (C : ℝ)
    (hcell : ∀ j : ℤ, (∑ i, if ⌊z i⌋ = j then w i else 0) ≤ C) (r : Fin L) :
    (∑ i, if ⌊z i⌋ % (L : ℤ) = ((r : ℕ) : ℤ) then w i else 0) ≤ 2 * C := by
  classical
  have hfloor (i : ι) : 0 ≤ ⌊z i⌋ ∧ ⌊z i⌋ ≤ (L : ℤ) := by
    constructor
    · exact Int.le_floor.mpr (by simpa using (hz i).1)
    · exact (Int.floor_mono (hz i).2).trans (by simp)
  calc
    _ ≤ ∑ i, ((if ⌊z i⌋ = ((r : ℕ) : ℤ) then w i else 0) +
        (if ⌊z i⌋ = (L : ℤ) then w i else 0)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hmod : ⌊z i⌋ % (L : ℤ) = ((r : ℕ) : ℤ)
      · rw [ite_eq_left hmod]
        by_cases hlast : ⌊z i⌋ = (L : ℤ)
        · rw [ite_eq_left hlast]
          have hhead : 0 ≤ (if ⌊z i⌋ = ((r : ℕ) : ℤ) then w i else 0) := by
            split <;> first | exact hw i | exact le_rfl
          linarith
        · have hlt : ⌊z i⌋ < (L : ℤ) := lt_of_le_of_ne (hfloor i).2 hlast
          have heq : ⌊z i⌋ = ((r : ℕ) : ℤ) :=
            (Int.emod_eq_of_lt (hfloor i).1 hlt).symm.trans hmod
          rw [ite_eq_left heq, ite_eq_right hlast, add_zero]
      · rw [ite_eq_right hmod]
        exact add_nonneg (by split <;> first | exact hw i | exact le_rfl)
          (by split <;> first | exact hw i | exact le_rfl)
    _ ≤ C + C := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (hcell _) (hcell _)
    _ = _ := by ring

end InfoTheory.Solutions.PoissonChannelDiscreteCapacity

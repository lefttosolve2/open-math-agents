import OMAStatements.S_mo_125096
import Mathlib.Tactic

/-!
# Proof of mo-125096

Proves the iff characterization `2 ≤ d ↔ ...` for the unit cube `[0, 1]^d`.
For `d = 1`, any basis element `b 0 ∈ [0, 1]` forces `|b.repr (fun _ => 1) 0| = 1 / b 0 0 ≥ 1`.
For `d ≥ 2`, applying the upper-triangular shear `e(c)_1 = c_1 + c_0 / 2` (fixing all other
coordinates) to `Pi.basisFun ℝ (Fin d)` yields basis vectors in `[0, 1]^d` with
`|v_0| + |v_1 - v_0 / 2| + ∑_{i ≥ 2} |v_i| ≤ 3/2 + (d - 2) = d - 1/2 < d`.
-/

namespace OMA.Proof.mo_125096

private noncomputable def shearEquiv (d : ℕ) (hd : 2 ≤ d) :
    (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) where
  toFun c j := if j.val = 1 then (1 / 2 : ℝ) * c ⟨0, by omega⟩ + c ⟨1, by omega⟩ else c j
  map_add' a b := by
    ext j
    by_cases hj : j.val = 1
    · simp [hj]; ring
    · simp [hj]
  map_smul' r a := by
    ext j
    by_cases hj : j.val = 1
    · simp [hj]; ring
    · simp [hj]
  invFun v i := if i.val = 1 then v ⟨1, by omega⟩ - (1 / 2 : ℝ) * v ⟨0, by omega⟩ else v i
  left_inv c := by
    ext j
    by_cases hj : j.val = 1
    · have hj0 : (⟨0, by omega⟩ : Fin d).val ≠ 1 := by simp
      have hj1 : j = ⟨1, by omega⟩ := Fin.ext hj
      simp [hj0, hj1]
    · simp [hj]
  right_inv v := by
    ext j
    by_cases hj : j.val = 1
    · have hj0 : (⟨0, by omega⟩ : Fin d).val ≠ 1 := by simp
      have hj1 : j = ⟨1, by omega⟩ := Fin.ext hj
      simp [hj0, hj1]
    · simp [hj]

end OMA.Proof.mo_125096

open OMA.Proof.mo_125096 in
theorem OMA.solution : type_of% @OMA.S_mo_125096.main := by
  intro d hd
  constructor
  · intro hd2
    let e := shearEquiv d hd2
    let b : Module.Basis (Fin d) ℝ (Fin d → ℝ) := (Pi.basisFun ℝ (Fin d)).map e
    refine ⟨b, (d : ℝ) - 1 / 2, by linarith, ?_, ?_⟩
    · intro i j
      have hbi : b i = e (Pi.single i 1) := by
        simp [b, Module.Basis.map_apply, Pi.basisFun_apply]
      rw [hbi]
      dsimp [e, shearEquiv]
      by_cases hj : j.val = 1
      · rw [if_pos hj]
        by_cases hi0 : i = ⟨0, by omega⟩ <;> by_cases hi1 : i = ⟨1, by omega⟩
        · have : (0 : ℕ) = 1 := congrArg Fin.val (hi0.symm.trans hi1)
          omega
        · simp [hi0]; norm_num
        · simp [hi1]
        · simp [hi0, hi1]
      · rw [if_neg hj]
        by_cases hij : i = j <;> simp [hij]
    · intro v hv
      have hrepr : ∀ i : Fin d, b.repr v i = e.symm v i := by
        intro i
        simp [b, Module.Basis.map_repr, Pi.basisFun_repr]
      simp_rw [hrepr]
      let i0 : Fin d := ⟨0, by omega⟩
      let i1 : Fin d := ⟨1, by omega⟩
      have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
      have hsum1 : ∑ i : Fin d, |e.symm v i| =
          |e.symm v i0| + ∑ i ∈ Finset.univ.erase i0, |e.symm v i| :=
        (Finset.add_sum_erase Finset.univ (fun i => |e.symm v i|) (Finset.mem_univ i0)).symm
      have hi1mem : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩
      have hsum2 : ∑ i ∈ Finset.univ.erase i0, |e.symm v i| =
          |e.symm v i1| + ∑ i ∈ (Finset.univ.erase i0).erase i1, |e.symm v i| :=
        (Finset.add_sum_erase _ (fun i => |e.symm v i|) hi1mem).symm
      rw [hsum1, hsum2]
      have h0 : e.symm v i0 = v i0 := by simp [e, shearEquiv, i0]
      have h1 : e.symm v i1 = v i1 - (1 / 2 : ℝ) * v i0 := by simp [e, shearEquiv, i1, i0]
      have hpair : |e.symm v i0| + |e.symm v i1| ≤ 3 / 2 := by
        rw [h0, h1]
        have hv0 := hv i0
        have hv1 := hv i1
        rw [abs_of_nonneg hv0.1]
        rcases le_or_gt 0 (v i1 - (1 / 2 : ℝ) * v i0) with hp | hn
        · rw [abs_of_nonneg hp]; linarith
        · rw [abs_of_neg hn]; linarith
      have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1, |e.symm v i| ≤
          ((Finset.univ.erase i0).erase i1).card • (1 : ℝ) := by
        refine Finset.sum_le_card_nsmul _ _ 1 fun i hi => ?_
        have hi_ne1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
        have hval1 : i.val ≠ 1 := fun h => hi_ne1 (Fin.ext h)
        have hei : e.symm v i = v i := by dsimp [e, shearEquiv]; simp [hval1]
        rw [hei, abs_of_nonneg (hv i).1]
        exact (hv i).2
      have hcard : ((Finset.univ.erase i0).erase i1).card = d - 2 := by
        rw [Finset.card_erase_of_mem hi1mem, Finset.card_erase_of_mem (Finset.mem_univ i0),
          Finset.card_fin]
        omega
      rw [hcard, nsmul_eq_mul, mul_one] at hrest
      have hd_cast : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := Nat.cast_sub hd2
      linarith
  · rintro ⟨b, w, hw, hunit, hbound⟩
    by_contra hd2
    have hd1 : d = 1 := by omega
    subst hd1
    let v : Fin 1 → ℝ := fun _ => 1
    have hsum := b.sum_repr v
    have h0 : b.repr v 0 * b 0 0 = 1 := by
      have hv0 := congrFun hsum 0
      simpa [v, Fin.sum_univ_one, smul_eq_mul] using hv0
    have hb0 : 0 ≤ b 0 0 ∧ b 0 0 ≤ 1 := hunit 0 0
    have hbv : |b.repr v 0| * b 0 0 = 1 := by
      have := congrArg abs h0
      rw [abs_mul, abs_of_nonneg hb0.1, abs_one] at this
      exact this
    have hge1 : 1 ≤ |b.repr v 0| := by
      have : |b.repr v 0| * b 0 0 ≤ |b.repr v 0| * 1 :=
        mul_le_mul_of_nonneg_left hb0.2 (abs_nonneg _)
      linarith
    have hbd := hbound v (fun _ => ⟨zero_le_one, le_rfl⟩)
    rw [Fin.sum_univ_one] at hbd
    simp at hw
    linarith

import OMAStatements.S_mo_358259
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

open OMA.S_mo_358259
open scoped BigOperators

namespace OMA.P_mo_358259

lemma sum_eq (r : Nat) (f : Fin r → Int) :
    finIntSum r f = ∑ j, f j := by
  induction r with
  | zero => simp [finIntSum]
  | succ r ih =>
    rw [finIntSum, ih, Fin.sum_univ_castSucc]
    rfl

lemma pos_nonneg (a : Int) : 0 ≤ OMA.S_mo_358259.posPart a := by
  unfold OMA.S_mo_358259.posPart
  split <;> omega

lemma chi_line (a : Int) : lineH0 a - lineH1 a = a + 1 := by
  simp only [lineH0, lineH1, OMA.S_mo_358259.posPart]
  split <;> split <;> omega

lemma chi_eq {r : Nat} (E : P1Bundle r) :
    bundleChi E = detDeg E + (r : Int) := by
  simp only [bundleChi, bundleH0, bundleH1, detDeg, sum_eq]
  rw [← Finset.sum_sub_distrib]
  simp [chi_line, Finset.sum_add_distrib]

lemma twist_eq {r : Nat} (E : P1Bundle r) (m : Int) :
    detDeg (bundleTwist E m) = detDeg E + (r : Int) * m := by
  simp [detDeg, bundleTwist, sum_eq, Finset.sum_add_distrib, mul_comm]

lemma deg_eq {g p : Nat} {d : Int} {E : P1Bundle (p + 1)}
    (h : IsPencilPushforward g p d E) : detDeg E = d - ((g : Int) + (p : Int)) := by
  unfold IsPencilPushforward curveChi at h
  rw [chi_eq] at h
  omega

lemma det_det {r : Nat} (E : P1Bundle r) : detDeg (detLineBundle E) = detDeg E := by
  simp [detLineBundle, lineBundle, detDeg, finIntSum]

lemma det_h0 {r : Nat} (E : P1Bundle r) :
    bundleH0 (detLineBundle E) = lineH0 (detDeg E) := by
  simp [detLineBundle, lineBundle, bundleH0, finIntSum]

lemma det_h1 {r : Nat} (E : P1Bundle r) :
    bundleH1 (detLineBundle E) = lineH1 (detDeg E) := by
  simp [detLineBundle, lineBundle, bundleH1, finIntSum]

lemma h1_line_zero (a : Int) : lineH1 a = 0 ↔ -1 ≤ a := by
  simp only [lineH1, OMA.S_mo_358259.posPart]
  split <;> omega

lemma h1_zero {r : Nat} (E : P1Bundle r) :
    bundleH1 E = 0 ↔ ∀ j, -1 ≤ E.splits j := by
  simp only [bundleH1, sum_eq]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => (show 0 ≤ lineH1 (E.splits j) from pos_nonneg _))]
  simp [h1_line_zero]

lemma h1_twist_zero {r : Nat} (E : P1Bundle r) :
    bundleH1 (bundleTwist E (-1)) = 0 ↔ ∀ j, 0 ≤ E.splits j := by
  rw [h1_zero]
  constructor <;> intro h j <;> specialize h j <;> change -1 ≤ E.splits j + -1 at * <;> omega

lemma rational_splits {p : Nat} (E : P1Bundle (p + 1))
    (h0 : bundleH0 E = 1) (h1 : bundleH1 E = 0) :
    ∃ i : Fin (p + 1), ∀ j : Fin (p + 1), E.splits j = if j = i then 0 else -1 := by
  classical
  have ha := (h1_zero E).mp h1
  have hf (j : Fin (p + 1)) : lineH0 (E.splits j) = E.splits j + 1 := by
    simp [lineH0, OMA.S_mo_358259.posPart, show 0 ≤ E.splits j + 1 by have := ha j; omega]
  simp only [bundleH0, sum_eq, hf] at h0
  have hn (j : Fin (p + 1)) : 0 ≤ E.splits j + 1 := by have := ha j; omega
  have hp : 0 < ∑ j, (E.splits j + 1) := by omega
  obtain ⟨i, hi, hip⟩ := (Finset.sum_pos_iff_of_nonneg (fun j _ => hn j)).mp hp
  have he := Finset.sum_erase_add Finset.univ (fun j => E.splits j + 1) hi
  rw [h0] at he
  have hz : 0 ≤ ∑ j ∈ Finset.univ.erase i, (E.splits j + 1) :=
    Finset.sum_nonneg (fun j _ => hn j)
  have hzi : (∑ j ∈ Finset.univ.erase i, (E.splits j + 1)) = 0 := by omega
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp hzi
  refine ⟨i, fun j => ?_⟩
  by_cases h : j = i
  · subst j
    simp
    omega
  · have hj := hall j (by simp [h])
    simp [h]
    omega

end OMA.P_mo_358259

open OMA.P_mo_358259

theorem OMA.solution : type_of% @OMA.S_mo_358259.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun r E => chi_eq E, ?_, ?_, ?_⟩
    · intro r E m
      refine ⟨twist_eq E m, ?_⟩
      rw [chi_eq, twist_eq, chi_eq]
      ring
    · intro r E E' h
      rw [chi_eq, chi_eq] at h
      omega
    · intro g p E0 Ed d h0 hd
      rw [deg_eq h0, deg_eq hd]
      ring
  · refine ⟨fun g p d E h => deg_eq h, ?_, ?_⟩
    · intro g p E R h hR
      rw [deg_eq h]
      omega
    · intro g p d R E h hR
      rw [det_det, deg_eq h]
      omega
  · refine ⟨?_, ?_, ?_⟩
    · intro r E
      simp only [bundleH1, bundleH0, bundleTwist, bundleDual, sum_eq, lineH0, lineH1]
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      ring
    · intro g p d E h
      rw [det_h0, det_h1, deg_eq h]
      constructor <;> intro hd <;> constructor <;>
        simp only [lineH0, lineH1, OMA.S_mo_358259.posPart] <;> split <;> omega
    · intro g p d E h
      rw [det_h0, det_det, deg_eq h]
      simp only [lineH0, OMA.S_mo_358259.posPart]
      constructor
      · split <;> omega
      · constructor <;> omega
  · refine ⟨fun r E => ⟨h1_zero E, h1_twist_zero E⟩, ?_, ?_, fun p E => rational_splits E⟩
    · intro r E h
      have ha := (h1_twist_zero E).mp h
      have hz := (h1_zero E).mpr (fun j => by have := ha j; omega)
      have hc := chi_eq E
      unfold bundleChi at hc
      constructor
      · simp only [detDeg, sum_eq]
        exact Finset.sum_nonneg (fun j _ => ha j)
      · omega
    · intro g E h h0
      have hd := deg_eq h
      simp only [detDeg, finIntSum] at hd
      omega

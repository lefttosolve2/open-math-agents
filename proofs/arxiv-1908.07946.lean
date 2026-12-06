import OMAStatements.S_arxiv_1908_07946
import Mathlib

namespace P190807946
open OMA.S_arxiv_1908_07946

theorem l1_eq_sum {X : Type*} (x : X →₀ ℚ) (s : Finset X) (hs : x.support ⊆ s) :
    l1 x = ∑ a ∈ s, |x a| := by
  unfold l1
  exact Finsupp.sum_of_support_subset x hs (fun _ q => |q|) (fun _ _ => abs_zero)

theorem l1_nonneg {X : Type*} (x : X →₀ ℚ) : 0 ≤ l1 x := by
  rw [l1_eq_sum x x.support subset_rfl]
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem l1_add {X : Type*} (x y : X →₀ ℚ) : l1 (x + y) ≤ l1 x + l1 y := by
  classical
  rw [l1_eq_sum (x + y) (x.support ∪ y.support) Finsupp.support_add,
    l1_eq_sum x (x.support ∪ y.support) Finset.subset_union_left,
    l1_eq_sum y (x.support ∪ y.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by rw [Finsupp.add_apply]; exact abs_add_le _ _

theorem l1_smul {X : Type*} (c : ℚ) (x : X →₀ ℚ) : l1 (c • x) = |c| * l1 x := by
  rw [l1_eq_sum (c • x) x.support Finsupp.support_smul, l1_eq_sum x x.support subset_rfl,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [Finsupp.smul_apply, smul_eq_mul, abs_mul]

theorem l1_zero {X : Type*} : l1 (0 : X →₀ ℚ) = 0 := by
  simp [l1]

theorem l1_sum {X ι : Type*} (s : Finset ι) (f : ι → X →₀ ℚ) :
    l1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1 (f i) :=
  Finset.le_sum_of_subadditive l1 l1_zero.le l1_add s f

theorem l1_equiv {X : Type*} (e : X ≃ X) (x : X →₀ ℚ) : l1 (x.equivMapDomain e) = l1 x := by
  unfold l1
  rw [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.sum_mapDomain_index_inj e.injective]

end P190807946

open OMA.S_arxiv_1908_07946 P190807946 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1908_07946.main := by
  intro G X Y _ _ _ R S hR hS φ hφ
  classical
  set M : ℚ := ∑ r ∈ R, l1 (φ (Finsupp.single r 1)) with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun r _ => l1_nonneg _
  have hbound : ∀ a : X, l1 (φ (Finsupp.single a 1)) ≤ M := by
    intro a
    obtain ⟨r, hr, g, rfl⟩ := hR a
    have e : Finsupp.single (g • r) (1 : ℚ) =
        (Finsupp.single r 1).equivMapDomain (MulAction.toPerm g) := by
      rw [Finsupp.equivMapDomain_single]
      rfl
    rw [e, hφ, l1_equiv]
    exact Finset.single_le_sum (f := fun r => l1 (φ (Finsupp.single r 1)))
      (fun r _ => l1_nonneg _) hr
  refine ⟨M + 1, by linarith, fun x => ?_⟩
  have hx : φ x = ∑ a ∈ x.support, x a • φ (Finsupp.single a 1) := by
    conv_lhs => rw [← Finsupp.sum_single x]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← φ.map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hl := l1_nonneg x
  calc l1 (φ x) ≤ ∑ a ∈ x.support, l1 (x a • φ (Finsupp.single a 1)) := by
        rw [hx]; exact l1_sum _ _
    _ = ∑ a ∈ x.support, |x a| * l1 (φ (Finsupp.single a 1)) :=
        Finset.sum_congr rfl fun a _ => l1_smul _ _
    _ ≤ ∑ a ∈ x.support, |x a| * M :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hbound a) (abs_nonneg _)
    _ = M * l1 x := by
        rw [l1_eq_sum x x.support subset_rfl, ← Finset.sum_mul, mul_comm]
    _ ≤ (M + 1) * l1 x := by nlinarith

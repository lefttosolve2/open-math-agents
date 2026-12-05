import OMAStatements.S_arxiv_1908_07946
import Mathlib

lemma OMA.l1_eq_sum {X : Type*} (y : X →₀ ℚ) (s : Finset X) (hs : y.support ⊆ s) :
    OMA.S_arxiv_1908_07946.l1 y = ∑ i ∈ s, |y i| := by
  unfold OMA.S_arxiv_1908_07946.l1
  exact Finsupp.sum_of_support_subset y hs (fun _ q => |q|) (fun _ _ => abs_zero)

lemma OMA.l1_add {X : Type*} (y z : X →₀ ℚ) :
    OMA.S_arxiv_1908_07946.l1 (y + z)
      ≤ OMA.S_arxiv_1908_07946.l1 y + OMA.S_arxiv_1908_07946.l1 z := by
  classical
  rw [OMA.l1_eq_sum (y + z) (y.support ∪ z.support) Finsupp.support_add,
    OMA.l1_eq_sum y (y.support ∪ z.support) Finset.subset_union_left,
    OMA.l1_eq_sum z (y.support ∪ z.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by simpa using abs_add_le (y i) (z i)

lemma OMA.l1_smul {X : Type*} (c : ℚ) (y : X →₀ ℚ) :
    OMA.S_arxiv_1908_07946.l1 (c • y) = |c| * OMA.S_arxiv_1908_07946.l1 y := by
  rw [OMA.l1_eq_sum (c • y) y.support Finsupp.support_smul,
    OMA.l1_eq_sum y y.support subset_rfl, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [abs_mul]

lemma OMA.l1_zero {X : Type*} : OMA.S_arxiv_1908_07946.l1 (0 : X →₀ ℚ) = 0 := by
  simp [OMA.S_arxiv_1908_07946.l1]

lemma OMA.l1_nonneg {X : Type*} (y : X →₀ ℚ) : 0 ≤ OMA.S_arxiv_1908_07946.l1 y :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma OMA.l1_equiv {X : Type*} (e : X ≃ X) (y : X →₀ ℚ) :
    OMA.S_arxiv_1908_07946.l1 (y.equivMapDomain e) = OMA.S_arxiv_1908_07946.l1 y := by
  unfold OMA.S_arxiv_1908_07946.l1
  rw [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.sum_mapDomain_index_inj e.injective]

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_07946.main := by
  intro G X Y _ _ _ R S hR hS φ hφ
  classical
  have hCnn : 0 ≤ ∑ r ∈ R, OMA.S_arxiv_1908_07946.l1 (φ (Finsupp.single r 1)) :=
    Finset.sum_nonneg fun r _ => OMA.l1_nonneg _
  refine ⟨1 + ∑ r ∈ R, OMA.S_arxiv_1908_07946.l1 (φ (Finsupp.single r 1)), by linarith, ?_⟩
  generalize hC : 1 + ∑ r ∈ R, OMA.S_arxiv_1908_07946.l1 (φ (Finsupp.single r 1)) = C
  have hbasis : ∀ x : X, OMA.S_arxiv_1908_07946.l1 (φ (Finsupp.single x 1)) ≤ C := by
    intro x
    obtain ⟨r, hr, g, rfl⟩ := hR x
    have e : (Finsupp.single (g • r) (1 : ℚ))
        = (Finsupp.single r (1 : ℚ)).equivMapDomain (MulAction.toPerm g) := by
      rw [Finsupp.equivMapDomain_single]
      rfl
    rw [e, hφ, OMA.l1_equiv]
    have h1 := Finset.single_le_sum
      (f := fun r => OMA.S_arxiv_1908_07946.l1 (φ (Finsupp.single r 1)))
      (fun r _ => OMA.l1_nonneg _) hr
    linarith
  intro x
  have hx : φ x = ∑ i ∈ x.support, x i • φ (Finsupp.single i 1) := by
    conv_lhs => rw [← Finsupp.sum_single x]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hx]
  calc OMA.S_arxiv_1908_07946.l1 (∑ i ∈ x.support, x i • φ (Finsupp.single i 1))
      ≤ ∑ i ∈ x.support, OMA.S_arxiv_1908_07946.l1 (x i • φ (Finsupp.single i 1)) :=
        Finset.le_sum_of_subadditive _ OMA.l1_zero.le OMA.l1_add _ _
    _ ≤ ∑ i ∈ x.support, C * |x i| := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [OMA.l1_smul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hbasis i) (abs_nonneg _)
    _ = C * OMA.S_arxiv_1908_07946.l1 x := by
        rw [← Finset.mul_sum]
        rfl

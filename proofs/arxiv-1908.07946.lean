import OMAStatements.S_arxiv_1908_07946

open OMA.S_arxiv_1908_07946

private lemma l1_nonneg {X : Type*} (x : X →₀ ℚ) : 0 ≤ l1 x :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma l1_add_le {X : Type*} (x y : X →₀ ℚ) : l1 (x + y) ≤ l1 x + l1 y := by
  classical
  unfold l1
  have hsub : (x + y).support ⊆ x.support ∪ y.support := Finsupp.support_add
  have hx : x.sum (fun _ q => |q|) = ∑ a ∈ x.support ∪ y.support, |x a| := by
    rw [Finsupp.sum]
    refine Finset.sum_subset Finset.subset_union_left ?_
    intro a _ ha
    rw [Finsupp.notMem_support_iff.1 ha, abs_zero]
  have hy : y.sum (fun _ q => |q|) = ∑ a ∈ x.support ∪ y.support, |y a| := by
    rw [Finsupp.sum]
    refine Finset.sum_subset Finset.subset_union_right ?_
    intro a _ ha
    rw [Finsupp.notMem_support_iff.1 ha, abs_zero]
  have hxy : (x + y).sum (fun _ q => |q|) = ∑ a ∈ x.support ∪ y.support, |(x + y) a| := by
    rw [Finsupp.sum]
    refine Finset.sum_subset hsub ?_
    intro a _ ha
    rw [Finsupp.notMem_support_iff.1 ha, abs_zero]
  rw [hx, hy, hxy, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finsupp.add_apply]
  exact abs_add_le (x a) (y a)

private lemma l1_sum_le {ι X : Type*} (s : Finset ι) (f : ι → X →₀ ℚ) :
    l1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1 (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    unfold l1
    rw [Finsupp.sum_zero_index]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (l1_add_le _ _).trans (add_le_add le_rfl ih)

private lemma l1_smul {X : Type*} (q : ℚ) (x : X →₀ ℚ) : l1 (q • x) = |q| * l1 x := by
  classical
  unfold l1
  rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  have h1 : ∑ a ∈ (q • x).support, |(q • x) a| = ∑ a ∈ x.support, |(q • x) a| := by
    refine Finset.sum_subset Finsupp.support_smul ?_
    intro a _ ha
    rw [Finsupp.notMem_support_iff.1 ha, abs_zero]
  rw [h1]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, abs_mul]

private lemma l1_equivMapDomain {X Y : Type*} (e : X ≃ Y) (x : X →₀ ℚ) :
    l1 (x.equivMapDomain e) = l1 x := by
  classical
  unfold l1 Finsupp.sum
  refine Finset.sum_bij (fun b _ => e.symm b) ?_ ?_ ?_ ?_
  · intro b hb
    rw [Finsupp.mem_support_iff] at hb ⊢
    rw [Finsupp.equivMapDomain_apply] at hb
    exact hb
  · intro b1 _ b2 _ h
    exact e.symm.injective h
  · intro a ha
    refine ⟨e a, ?_, e.symm_apply_apply a⟩
    rw [Finsupp.mem_support_iff] at ha ⊢
    rw [Finsupp.equivMapDomain_apply, e.symm_apply_apply]
    exact ha
  · intro b _
    rw [Finsupp.equivMapDomain_apply]

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_07946.main := by
  intro G X Y _ _ _ R S hR _ φ hφ
  let C : ℚ := 1 + ∑ r ∈ R, l1 (φ (Finsupp.single r 1))
  have hCpos : 0 < C :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun r _ => l1_nonneg _)
  refine ⟨C, hCpos, fun x => ?_⟩
  have hsingle : ∀ a : X, l1 (φ (Finsupp.single a 1)) ≤ C := by
    intro a
    obtain ⟨r, hrR, g, hgr⟩ := hR a
    have hmap : (Finsupp.single r (1 : ℚ)).equivMapDomain (MulAction.toPerm g) =
        Finsupp.single a 1 := by
      rw [Finsupp.equivMapDomain_single]
      exact congrArg (fun z => Finsupp.single z (1 : ℚ)) hgr
    rw [← hmap, hφ g, l1_equivMapDomain]
    have hle : l1 (φ (Finsupp.single r 1)) ≤ ∑ r' ∈ R, l1 (φ (Finsupp.single r' 1)) :=
      Finset.single_le_sum (fun r' _ => l1_nonneg _) hrR
    exact hle.trans (le_add_of_nonneg_left zero_le_one)
  have hx : x = ∑ a ∈ x.support, x a • Finsupp.single a (1 : ℚ) := by
    conv_lhs => rw [← Finsupp.sum_single x]
    unfold Finsupp.sum
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  have hφx : φ x = ∑ a ∈ x.support, x a • φ (Finsupp.single a 1) := by
    conv_lhs => rw [hx]
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => map_smul φ (x a) _
  rw [hφx]
  calc
    l1 (∑ a ∈ x.support, x a • φ (Finsupp.single a 1))
        ≤ ∑ a ∈ x.support, l1 (x a • φ (Finsupp.single a 1)) := l1_sum_le _ _
    _ = ∑ a ∈ x.support, |x a| * l1 (φ (Finsupp.single a 1)) :=
          Finset.sum_congr rfl fun a _ => l1_smul _ _
    _ ≤ ∑ a ∈ x.support, |x a| * C :=
          Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left (hsingle a) (abs_nonneg _)
    _ = C * l1 x := by
          rw [← Finset.sum_mul, mul_comm]
          rfl

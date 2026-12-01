import OMAStatements.S_arxiv_1908_07946

open OMA.S_arxiv_1908_07946

private lemma l1_on {X : Type*} (x : X →₀ ℚ) (s : Finset X) (hs : x.support ⊆ s) :
    l1 x = ∑ i ∈ s, |x i| := by
  classical
  unfold l1 Finsupp.sum
  exact Finset.sum_subset hs fun i _ hi => by
    simp [Finsupp.notMem_support_iff.mp hi]

private lemma l1_add_le {X : Type*} (x y : X →₀ ℚ) : l1 (x + y) ≤ l1 x + l1 y := by
  classical
  let s := x.support ∪ y.support
  rw [l1_on (x + y) s Finsupp.support_add, l1_on x s Finset.subset_union_left,
    l1_on y s Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_add_le (x i) (y i)

private lemma l1_smul {X : Type*} (a : ℚ) (x : X →₀ ℚ) : l1 (a • x) = |a| * l1 x := by
  rw [l1_on (a • x) x.support Finsupp.support_smul, l1, Finsupp.sum, Finset.mul_sum]
  simp [abs_mul]

private lemma l1_nonneg {X : Type*} (x : X →₀ ℚ) : 0 ≤ l1 x :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma l1_sum_le {I X : Type*} (s : Finset I) (f : I → X →₀ ℚ) :
    l1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    calc
      l1 (f i + ∑ j ∈ s, f j) ≤ l1 (f i) + l1 (∑ j ∈ s, f j) := l1_add_le _ _
      _ ≤ l1 (f i) + ∑ j ∈ s, l1 (f j) := add_le_add (le_refl _) ih

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_07946.main := by
  classical
  intro G X Y _ _ _ R S hR _ φ hφ
  let C : ℚ := 1 + ∑ r ∈ R, l1 (φ (Finsupp.single r 1))
  refine ⟨C, by dsimp [C]; linarith [Finset.sum_nonneg (fun r (_ : r ∈ R) =>
    l1_nonneg (φ (Finsupp.single r 1)))], ?_⟩
  have hb (x : X) : l1 (φ (Finsupp.single x 1)) ≤ C := by
    obtain ⟨r, hr, g, rfl⟩ := hR x
    rw [← show (Finsupp.single r (1 : ℚ)).equivMapDomain
      (MulAction.toPerm g) = Finsupp.single (g • r) 1 from Finsupp.equivMapDomain_single ..,
      hφ]
    simp only [l1, Finsupp.sum_equivMapDomain]
    change l1 (φ (Finsupp.single r 1)) ≤ C
    have hle := Finset.single_le_sum (f := fun t => l1 (φ (Finsupp.single t 1)))
      (fun t _ => l1_nonneg _) hr
    dsimp [C]
    linarith
  intro x
  have hx : (∑ i ∈ x.support, x i • Finsupp.single i (1 : ℚ)) = x := by
    simpa only [Finsupp.smul_single_one, Finsupp.sum] using Finsupp.sum_single x
  calc
    l1 (φ x) = l1 (∑ i ∈ x.support, x i • φ (Finsupp.single i 1)) := by
      congr 1
      calc
        φ x = φ (∑ i ∈ x.support, x i • Finsupp.single i 1) := congrArg φ hx.symm
        _ = _ := by rw [map_sum]; simp only [map_smul]
    _ ≤ ∑ i ∈ x.support, l1 (x i • φ (Finsupp.single i 1)) := l1_sum_le _ _
    _ ≤ C * l1 x := by
      simp_rw [l1_smul]
      change (∑ i ∈ x.support, |x i| * l1 (φ (Finsupp.single i 1))) ≤
        C * ∑ i ∈ x.support, |x i|
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        rw [mul_comm C]
        exact mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)

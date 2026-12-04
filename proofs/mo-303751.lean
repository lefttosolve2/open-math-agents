import OMAStatements.S_mo_303751
namespace OMA.X_mo_303751

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Metric description of the intrinsic interior. -/
theorem mem_relint_iff {C : Set V} {x : V} :
    x ∈ intrinsicInterior ℝ C ↔
      x ∈ affineSpan ℝ C ∧ ∃ ε > 0, ∀ y ∈ affineSpan ℝ C, dist y x < ε → y ∈ C := by
  rw [mem_intrinsicInterior]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hy
    obtain ⟨ε, hε, hb⟩ := hy
    refine ⟨y.2, ε, hε, fun z hz hd => ?_⟩
    have := hb (show (⟨z, hz⟩ : affineSpan ℝ C) ∈ Metric.ball y ε from hd)
    exact this
  · rintro ⟨hx, ε, hε, h⟩
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    exact ⟨ε, hε, fun z hz => h z.1 z.2 hz⟩

theorem seg {C : Set V} (hC : Convex ℝ C) {x y : V} (hx : x ∈ intrinsicInterior ℝ C)
    (hy : y ∈ C) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (1 - t) • x + t • y ∈ intrinsicInterior ℝ C := by
  rw [mem_relint_iff] at hx ⊢
  obtain ⟨hxA, ε, hε, h⟩ := hx
  have hyA : y ∈ affineSpan ℝ C := subset_affineSpan ℝ C hy
  have hxC : x ∈ C := h x hxA (by simpa using hε)
  have h1t : 0 < 1 - t := by linarith
  have hp : (1 - t) • x + t • y = AffineMap.lineMap x y t := by
    rw [AffineMap.lineMap_apply_module]
  refine ⟨hp ▸ AffineMap.lineMap_mem t hxA hyA, (1 - t) * ε, mul_pos h1t hε, fun q hq hd => ?_⟩
  set p := (1 - t) • x + t • y with hpdef
  have hpA : p ∈ affineSpan ℝ C := hp ▸ AffineMap.lineMap_mem t hxA hyA
  set x' := (1 - t)⁻¹ • (q - p) + x with hx'
  have hx'A : x' ∈ affineSpan ℝ C := by
    have hd : q - p ∈ (affineSpan ℝ C).direction := AffineSubspace.vsub_mem_direction hq hpA
    have := AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.smul_mem _ (1 - t)⁻¹ hd) hxA
    simpa [vadd_eq_add] using this
  have hx'd : dist x' x < ε := by
    rw [hx', dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos h1t, ← dist_eq_norm]
    rw [inv_mul_lt_iff₀ h1t]
    linarith [hd]
  have hx'C := h x' hx'A hx'd
  have hq' : q = (1 - t) • x' + t • y := by
    rw [hx', smul_add, smul_smul, mul_inv_cancel₀ h1t.ne', one_smul, hpdef]
    abel
  rw [hq']
  exact hC hx'C hy h1t.le ht0 (by ring)

theorem zero_mem_relint [FiniteDimensional ℝ V] {C : Set V} (hC : Convex ℝ C)
    (hsym : ∀ v ∈ C, -v ∈ C) (hne : C.Nonempty) : (0 : V) ∈ intrinsicInterior ℝ C := by
  obtain ⟨p, hp⟩ := hne.intrinsicInterior hC
  have hm := seg hC hp (hsym p (intrinsicInterior_subset hp)) (t := 1 / 2) (by norm_num)
    (by norm_num)
  have : (1 - 1 / 2 : ℝ) • p + (1 / 2 : ℝ) • -p = 0 := by
    rw [smul_neg]; norm_num
  rwa [this] at hm

theorem relint_iff [FiniteDimensional ℝ V] {C : Set V} (hC : Convex ℝ C)
    (hsym : ∀ v ∈ C, -v ∈ C) (h0 : (0 : V) ∈ C) (z : V) :
    z ∈ intrinsicInterior ℝ C ↔ ∃ a : ℝ, 1 < a ∧ a • z ∈ C := by
  constructor
  · intro hz
    rw [mem_relint_iff] at hz
    obtain ⟨hzA, ε, hε, h⟩ := hz
    set δ := ε / (2 * (‖z‖ + 1)) with hδ
    have hpos : 0 < ‖z‖ + 1 := by positivity
    have hδp : 0 < δ := by positivity
    refine ⟨1 + δ, by linarith, h _ ?_ ?_⟩
    · have h0A : (0 : V) ∈ affineSpan ℝ C := subset_affineSpan ℝ C h0
      have hd : z - 0 ∈ (affineSpan ℝ C).direction := AffineSubspace.vsub_mem_direction hzA h0A
      have := AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ δ hd) hzA
      simpa [vadd_eq_add, add_smul, add_comm] using this
    · rw [dist_eq_norm, add_smul, one_smul, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hδp, hδ]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg z]
  · rintro ⟨a, ha, haz⟩
    have h0r := zero_mem_relint hC hsym ⟨0, h0⟩
    have hm := seg hC h0r haz (t := a⁻¹) (by positivity) (inv_lt_one_of_one_lt₀ ha)
    have : (1 - a⁻¹) • (0 : V) + a⁻¹ • a • z = z := by
      rw [smul_zero, zero_add, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
    rwa [this] at hm


open OMA.S_mo_303751

theorem ballSet_convex (n : ℕ) (r : ℝ) :
    Convex ℝ {v : Fin n → ℝ | ∑ i, v i ^ 2 ≤ r ^ 2} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  calc ∑ i, (a * x i + b * y i) ^ 2 ≤ ∑ i, (a * x i ^ 2 + b * y i ^ 2) := by
        apply Finset.sum_le_sum; intro i _
        have hb' : b = 1 - a := by linarith
        subst hb'
        nlinarith [sq_nonneg (x i - y i), mul_nonneg ha hb]
    _ = a * ∑ i, x i ^ 2 + b * ∑ i, y i ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ a * r ^ 2 + b * r ^ 2 := by gcongr
    _ = r ^ 2 := by rw [← add_mul, hab, one_mul]

theorem realPoint_neg {n : ℕ} (x : LatticePoint n) : realPoint (-x) = -realPoint x := by
  funext i; simp [realPoint]

theorem realPoint_zero {n : ℕ} : realPoint (0 : LatticePoint n) = 0 := by
  funext i; simp [realPoint]

theorem realPoint_inj {n : ℕ} : Function.Injective (realPoint (n := n)) := by
  intro x y h; funext i; have := congrFun h i; simpa [realPoint] using this

theorem mem_pairs {n : ℕ} {r : ℝ} {P : OppositePair n} :
    P ∈ oppositePairs n r ↔ ∃ x ∈ latticeBall n r, x ≠ 0 ∧ P = {x, -x} := by
  classical
  unfold oppositePairs
  simp only [Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨x, ⟨h0, hx⟩, rfl⟩; exact ⟨x, hx, h0, rfl⟩
  · rintro ⟨x, hx, h0, rfl⟩; exact ⟨x, ⟨h0, hx⟩, rfl⟩

theorem mem_ball {n : ℕ} {r : ℝ} {x : LatticePoint n} :
    x ∈ latticeBall n r ↔ (∀ i, -⌊r⌋ ≤ x i ∧ x i ≤ ⌊r⌋) ∧ ∑ i, ((x i : ℤ) : ℝ) ^ 2 ≤ r ^ 2 := by
  classical
  unfold latticeBall
  simp [Fintype.mem_piFinset]

theorem neg_mem_ball {n : ℕ} {r : ℝ} {x : LatticePoint n} (h : x ∈ latticeBall n r) :
    -x ∈ latticeBall n r := by
  rw [mem_ball] at h ⊢
  refine ⟨fun i => ?_, by simpa using h.2⟩
  have := h.1 i
  simp only [Pi.neg_apply]; constructor <;> linarith [this.1, this.2]


theorem pair_eq_of_mem {n : ℕ} {r : ℝ} {P P' : OppositePair n} (hP : P ∈ oppositePairs n r)
    (hP' : P' ∈ oppositePairs n r) {x : LatticePoint n} (hx : x ∈ P) (hx' : x ∈ P') : P = P' := by
  rw [mem_pairs] at hP hP'
  obtain ⟨y, -, -, rfl⟩ := hP
  obtain ⟨w, -, -, rfl⟩ := hP'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
  rcases hx with rfl | rfl <;> rcases hx' with h | h
  · rw [h]
  · rw [h, neg_neg, Finset.pair_comm]
  · rw [neg_eq_iff_eq_neg] at h; rw [h, neg_neg, Finset.pair_comm]
  · rw [neg_inj] at h; rw [h]

/-- The set built from a family of pairs is symmetric. -/
theorem sym_S {n : ℕ} {r : ℝ} {Q : Finset (OppositePair n)} (hQ : Q ⊆ oppositePairs n r)
    {x : LatticePoint n} (hx : x ∈ insert 0 (Q.biUnion id)) : -x ∈ insert 0 (Q.biUnion id) := by
  simp only [Finset.mem_insert, Finset.mem_biUnion, id] at hx ⊢
  rcases hx with rfl | ⟨P, hPQ, hxP⟩
  · left; simp
  · right; refine ⟨P, hPQ, ?_⟩
    have := hQ hPQ; rw [mem_pairs] at this
    obtain ⟨y, -, -, rfl⟩ := this
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxP ⊢
    rcases hxP with rfl | rfl <;> simp

theorem S_ball {n : ℕ} {r : ℝ} {Q : Finset (OppositePair n)} (hQ : Q ⊆ oppositePairs n r)
    {x : LatticePoint n} (hx : x ∈ insert 0 (Q.biUnion id)) :
    ∑ i, (realPoint x i) ^ 2 ≤ r ^ 2 := by
  simp only [Finset.mem_insert, Finset.mem_biUnion, id] at hx
  rcases hx with rfl | ⟨P, hPQ, hxP⟩
  · simp [realPoint]; positivity
  · have := hQ hPQ; rw [mem_pairs] at this
    obtain ⟨y, hy, -, rfl⟩ := this
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxP
    rcases hxP with rfl | rfl
    · exact (mem_ball.1 hy).2
    · exact (mem_ball.1 (neg_mem_ball hy)).2

theorem geo {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) {Q : Finset (OppositePair n)} (hQ : Q ⊆ oppositePairs n r) :
    (∃ z : LatticePoint n, realPoint z ∈
        intrinsicInterior ℝ (convexHull ℝ (realPoint '' ↑(insert 0 (Q.biUnion id)))) ∧ z ≠ 0) ↔
      ∃ A ⊆ Q, A ∈ forbiddenFamilies n r := by
  classical
  set S := insert 0 (Q.biUnion id) with hS
  set T : Set (Fin n → ℝ) := realPoint '' ↑S with hT
  have hTsym : -T = T := by
    ext v; simp only [Set.mem_neg, hT, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨x, hx, hxv⟩
      exact ⟨-x, sym_S hQ hx, by rw [realPoint_neg, hxv, neg_neg]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨-x, sym_S hQ hx, by rw [realPoint_neg]⟩
  have hCsym : ∀ v ∈ convexHull ℝ T, -v ∈ convexHull ℝ T := by
    intro v hv
    have h := convexHull_neg (𝕜 := ℝ) T
    rw [hTsym] at h
    rw [h]; simpa using hv
  have h0 : (0 : Fin n → ℝ) ∈ convexHull ℝ T :=
    subset_convexHull ℝ T ⟨0, by simp [hS], realPoint_zero⟩
  constructor
  · rintro ⟨z, hz, hz0⟩
    obtain ⟨a, ha, haz⟩ := (relint_iff (convex_convexHull ℝ T) hCsym h0 _).1 hz
    -- ball membership
    have hball : convexHull ℝ T ⊆ {v : Fin n → ℝ | ∑ i, v i ^ 2 ≤ r ^ 2} := by
      apply convexHull_min _ (ballSet_convex n r)
      rintro _ ⟨x, hx, rfl⟩
      exact S_ball hQ hx
    have hzb : ∑ i, (realPoint z i) ^ 2 ≤ r ^ 2 := by
      have h1 := hball haz
      simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, mul_pow] at h1
      rw [← Finset.mul_sum] at h1
      have : 1 ≤ a ^ 2 := by nlinarith
      have hs : 0 ≤ ∑ i, (realPoint z i) ^ 2 := by positivity
      nlinarith
    have hzball : z ∈ latticeBall n r := by
      rw [mem_ball]
      refine ⟨fun i => ?_, by simpa [realPoint] using hzb⟩
      have hi : (realPoint z i) ^ 2 ≤ r ^ 2 :=
        le_trans (Finset.single_le_sum (f := fun j => (realPoint z j) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)) hzb
      have hr : 0 ≤ r ^ 2 := le_trans (sq_nonneg _) hi
      have habs : |realPoint z i| ≤ |r| := sq_le_sq.1 hi
      have hzr : ((z i : ℤ) : ℝ) ≤ |r| ∧ -((z i : ℤ) : ℝ) ≤ |r| := by
        constructor <;> [exact le_trans (le_abs_self _) habs;
          exact le_trans (neg_le_abs _) habs]
      rw [abs_of_nonneg hr0] at hzr
      have e1 : z i ≤ ⌊r⌋ := Int.le_floor.2 hzr.1
      have e2 : -z i ≤ ⌊r⌋ := Int.le_floor.2 (by push_cast; exact hzr.2)
      constructor <;> omega
    rw [convexHull_eq_union] at haz
    simp only [Set.mem_iUnion] at haz
    obtain ⟨t, hts, hai, hat⟩ := haz
    have hcard : t.card ≤ n + 1 := by
      have h1 := hai.card_le_finrank_succ
      have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range ((↑) : t → Fin n → ℝ)))
      simp only [Fintype.card_coe, Module.finrank_fin_fun] at h1 h2
      omega
    refine ⟨Q.filter (fun P => ∃ x ∈ P, realPoint x ∈ t), Finset.filter_subset _ _, ?_⟩
    unfold forbiddenFamilies
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨(Finset.filter_subset _ _).trans hQ, ?_, z, hzball, hz0, a, ha, ?_⟩
    · refine le_trans ?_ hcard
      apply Finset.card_le_card_of_forall_subsingleton (fun P p => ∃ x ∈ P, realPoint x = p)
      · intro P hP
        obtain ⟨x, hxP, hxt⟩ := (Finset.mem_filter.1 hP).2
        exact ⟨_, hxt, x, hxP, rfl⟩
      · intro p _ P1 hP1 P2 hP2
        obtain ⟨hP1A, x1, hx1, h1⟩ := hP1
        obtain ⟨hP2A, x2, hx2, h2⟩ := hP2
        have hx : x1 = x2 := realPoint_inj (h1.trans h2.symm)
        subst hx
        exact pair_eq_of_mem (hQ (Finset.mem_filter.1 hP1A).1) (hQ (Finset.mem_filter.1 hP2A).1)
          hx1 hx2
    · refine convexHull_mono ?_ hat
      intro p hp
      obtain ⟨x, hx, rfl⟩ := hts hp
      refine ⟨x, ?_, rfl⟩
      simp only [hS, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_biUnion,
        id] at hx ⊢
      rcases hx with h | ⟨P, hPQ, hxP⟩
      · exact Or.inl h
      · exact Or.inr ⟨P, Finset.mem_filter.2 ⟨hPQ, x, hxP, hp⟩, hxP⟩
  · rintro ⟨A, hAQ, hA⟩
    unfold forbiddenFamilies at hA
    rw [Finset.mem_filter] at hA
    obtain ⟨-, -, z, -, hz0, a, ha, hmem⟩ := hA
    refine ⟨z, ?_, hz0⟩
    rw [relint_iff (convex_convexHull ℝ T) hCsym h0]
    refine ⟨a, ha, convexHull_mono ?_ hmem⟩
    apply Set.image_mono
    intro x hx
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_biUnion, id] at hx
    simp only [hS, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_biUnion, id]
    rcases hx with h | ⟨P, hP, hxP⟩
    · exact Or.inl h
    · exact Or.inr ⟨P, hAQ hP, hxP⟩


theorem zero_mem_ball {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) : (0 : LatticePoint n) ∈ latticeBall n r := by
  rw [mem_ball]
  have : (0 : ℤ) ≤ ⌊r⌋ := Int.floor_nonneg.2 hr0
  refine ⟨fun i => ⟨by simp; omega, by simpa using this⟩, by simp; positivity⟩

theorem S_sub_ball {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) {Q : Finset (OppositePair n)}
    (hQ : Q ⊆ oppositePairs n r) : insert 0 (Q.biUnion id) ⊆ latticeBall n r := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_biUnion, id] at hx
  rcases hx with rfl | ⟨P, hPQ, hxP⟩
  · exact zero_mem_ball hr0
  · have := hQ hPQ; rw [mem_pairs] at this
    obtain ⟨y, hy, -, rfl⟩ := this
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxP
    rcases hxP with rfl | rfl
    · exact hy
    · exact neg_mem_ball hy

/-- Admissible sets are exactly the sets built from families of pairs with no forbidden
subfamily. -/
theorem adm_iff {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (S : Finset (LatticePoint n)) :
    S ∈ admissible n r ↔ ∃ Q ⊆ oppositePairs n r, S = insert 0 (Q.biUnion id) ∧
      ∀ A ∈ forbiddenFamilies n r, ¬ A ⊆ Q := by
  classical
  unfold admissible
  rw [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hSb, h0, hsym, hfree⟩
    have hSeq : S = insert 0 (((oppositePairs n r).filter (· ⊆ S)).biUnion id) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_filter, id]
      constructor
      · intro hx
        by_cases hx0 : x = 0
        · exact Or.inl hx0
        · right
          refine ⟨{x, -x}, ⟨mem_pairs.2 ⟨x, hSb hx, hx0, rfl⟩, ?_⟩, by simp⟩
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact hx
          · exact hsym _ hx
      · rintro (rfl | ⟨P, ⟨-, hPS⟩, hxP⟩)
        · exact h0
        · exact hPS hxP
    refine ⟨(oppositePairs n r).filter (· ⊆ S), Finset.filter_subset _ _, hSeq, ?_⟩
    intro A hA hAQ
    have hQ : (oppositePairs n r).filter (· ⊆ S) ⊆ oppositePairs n r := Finset.filter_subset _ _
    obtain ⟨z, hz, hz0⟩ := (geo hr0 hQ).2 ⟨A, hAQ, hA⟩
    rw [← hSeq] at hz
    exact hz0 (hfree z hz)
  · rintro ⟨Q, hQ, rfl, hgood⟩
    refine ⟨S_sub_ball hr0 hQ, Finset.mem_insert_self _ _, fun x hx => sym_S hQ hx, ?_⟩
    intro z hz
    by_contra hz0
    obtain ⟨A, hAQ, hA⟩ := (geo hr0 hQ).1 ⟨z, hz, hz0⟩
    exact hgood A hA hAQ

theorem card_superset {β : Type*} [DecidableEq β] (U K : Finset β) (hK : K ⊆ U) :
    (U.powerset.filter (fun W => K ⊆ W)).card = 2 ^ (U \ K).card := by
  rw [← Finset.card_powerset]
  symm
  apply Finset.card_bij (fun W _ => W ∪ K)
  · intro W hW
    rw [Finset.mem_powerset] at hW
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.union_subset (hW.trans Finset.sdiff_subset) hK, Finset.subset_union_right⟩
  · intro W1 h1 W2 h2 he
    rw [Finset.mem_powerset] at h1 h2
    have d1 : Disjoint W1 K := Finset.disjoint_of_subset_left h1 Finset.sdiff_disjoint
    have d2 : Disjoint W2 K := Finset.disjoint_of_subset_left h2 Finset.sdiff_disjoint
    rw [← Finset.union_sdiff_cancel_right d1, ← Finset.union_sdiff_cancel_right d2, he]
  · intro W hW
    rw [Finset.mem_filter, Finset.mem_powerset] at hW
    refine ⟨W \ K, ?_, ?_⟩
    · rw [Finset.mem_powerset]; exact Finset.sdiff_subset_sdiff hW.1 le_rfl
    · exact Finset.sdiff_union_of_subset hW.2

theorem ie {β : Type*} [DecidableEq β] (U : Finset (Finset β))
    (hU : ∀ C ∈ U, ∀ C' ∈ U, ∀ b, b ∈ C → b ∈ C' → C = C')
    (F : Finset (Finset β)) (hF : ∀ A ∈ F, A ⊆ U.biUnion id) :
    ((U.powerset.filter (fun W => ∀ A ∈ F, ¬ A ⊆ W.biUnion id)).card : ℤ) =
      ∑ G ∈ F.powerset, (-1 : ℤ) ^ G.card *
        2 ^ (U.filter (fun C => Disjoint C (G.biUnion id))).card := by
  classical
  have hfac : ∀ W : Finset (Finset β), ∀ A : Finset β,
      ((1 : ℤ) - if A ⊆ W.biUnion id then 1 else 0) =
        (-(if A ⊆ W.biUnion id then (1 : ℤ) else 0)) + 1 := by
    intro W A; ring
  have step1 : ((U.powerset.filter (fun W => ∀ A ∈ F, ¬ A ⊆ W.biUnion id)).card : ℤ) =
      ∑ W ∈ U.powerset, ∏ A ∈ F, ((1 : ℤ) - if A ⊆ W.biUnion id then 1 else 0) := by
    rw [Finset.card_filter]; push_cast
    apply Finset.sum_congr rfl; intro W _
    have h : ∀ A, ((1 : ℤ) - if A ⊆ W.biUnion id then 1 else 0) =
        if ¬ A ⊆ W.biUnion id then 1 else 0 := by
      intro A; split_ifs <;> simp_all
    simp_rw [h]; rw [Finset.prod_boole]
  have step2 : ∀ W : Finset (Finset β),
      ∏ A ∈ F, ((1 : ℤ) - if A ⊆ W.biUnion id then 1 else 0) =
        ∑ G ∈ F.powerset, (-1 : ℤ) ^ G.card *
          if G.biUnion id ⊆ W.biUnion id then 1 else 0 := by
    intro W
    simp_rw [hfac W]
    rw [Finset.prod_add]
    apply Finset.sum_congr rfl; intro G _
    rw [Finset.prod_const_one, mul_one, Finset.prod_neg, Finset.prod_boole]
    congr 2
    simp
  have hK : ∀ G : Finset (Finset β), G ⊆ F →
      U.powerset.filter (fun W => G.biUnion id ⊆ W.biUnion id) =
        U.powerset.filter (fun W => U.filter (fun C => ¬ Disjoint C (G.biUnion id)) ⊆ W) := by
    intro G hG
    apply Finset.filter_congr
    intro W hW
    rw [Finset.mem_powerset] at hW
    constructor
    · intro h C hC
      rw [Finset.mem_filter] at hC
      obtain ⟨hCU, hnd⟩ := hC
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨b, hbC, hbG⟩ := hnd
      have := h hbG
      rw [Finset.mem_biUnion] at this
      obtain ⟨C', hC'W, hbC'⟩ := this
      rw [hU C hCU C' (hW hC'W) b hbC hbC']
      exact hC'W
    · intro h b hb
      have hb' := hb
      rw [Finset.mem_biUnion] at hb
      obtain ⟨A, hAG, hbA⟩ := hb
      have := hF A (hG hAG) hbA
      rw [Finset.mem_biUnion] at this
      obtain ⟨C, hCU, hbC⟩ := this
      have hCW : C ∈ W := h (Finset.mem_filter.2 ⟨hCU,
        Finset.not_disjoint_iff.2 ⟨b, hbC, hb'⟩⟩)
      exact Finset.mem_biUnion.2 ⟨C, hCW, hbC⟩
  rw [step1]
  simp_rw [step2]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro G hG
  rw [Finset.mem_powerset] at hG
  rw [← Finset.mul_sum, Finset.sum_boole, hK G hG, card_superset _ _ (Finset.filter_subset _ _)]
  have hs : U \ U.filter (fun C => ¬ Disjoint C (G.biUnion id)) =
      U.filter (fun C => Disjoint C (G.biUnion id)) := by
    ext C; simp only [Finset.mem_sdiff, Finset.mem_filter, not_and, not_not]; tauto
  rw [hs]; push_cast; rfl


def act {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : LatticePoint n) : LatticePoint n :=
  fun i => x (σ.symm i)

theorem pp_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Finset (LatticePoint n)) :
    permutePoints σ A = A.image (act σ) := rfl

theorem act_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (x : LatticePoint n) :
    act (σ * τ) x = act σ (act τ x) := by
  funext i; simp [act, Equiv.Perm.mul_def]

theorem act_one {n : ℕ} (x : LatticePoint n) : act 1 x = x := by
  funext i; rfl

theorem act_neg {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : LatticePoint n) :
    act σ (-x) = -act σ x := by
  funext i; simp [act]

theorem act_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) : act σ (0 : LatticePoint n) = 0 := by
  funext i; simp [act]

theorem act_inj {n : ℕ} (σ : Equiv.Perm (Fin n)) : Function.Injective (act σ) := by
  intro x y h
  have := congrArg (act σ⁻¹) h
  simpa only [← act_mul, inv_mul_cancel, act_one] using this

theorem act_eq_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) {x : LatticePoint n} :
    act σ x = 0 ↔ x = 0 := by
  rw [← act_zero σ]; exact (act_inj σ).eq_iff

theorem pp_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (A : Finset (LatticePoint n)) :
    permutePoints (σ * τ) A = permutePoints σ (permutePoints τ A) := by
  rw [pp_eq, pp_eq, pp_eq, Finset.image_image]
  congr 1

theorem pp_one {n : ℕ} (A : Finset (LatticePoint n)) : permutePoints 1 A = A := by
  rw [pp_eq]
  have : act 1 = (id : LatticePoint n → LatticePoint n) := funext act_one
  rw [this, Finset.image_id]

theorem pp_pow_mod {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) (A : Finset (LatticePoint n)) :
    permutePoints (σ ^ (k % orderOf σ)) A = permutePoints (σ ^ k) A := by
  rw [pow_mod_orderOf]

theorem act_mem_ball {n : ℕ} {r : ℝ} (σ : Equiv.Perm (Fin n)) {x : LatticePoint n}
    (hx : x ∈ latticeBall n r) : act σ x ∈ latticeBall n r := by
  rw [mem_ball] at hx ⊢
  refine ⟨fun i => hx.1 (σ.symm i), ?_⟩
  have := hx.2
  simp only [act]
  rwa [Equiv.sum_comp σ.symm (fun i => ((x i : ℤ) : ℝ) ^ 2)]

theorem pp_pair {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : LatticePoint n) :
    permutePoints σ {x, -x} = {act σ x, -act σ x} := by
  rw [pp_eq, Finset.image_insert, Finset.image_singleton, act_neg]

theorem pp_mem_pairs {n : ℕ} {r : ℝ} (σ : Equiv.Perm (Fin n)) {P : OppositePair n}
    (hP : P ∈ oppositePairs n r) : permutePoints σ P ∈ oppositePairs n r := by
  rw [mem_pairs] at hP ⊢
  obtain ⟨x, hx, hx0, rfl⟩ := hP
  exact ⟨act σ x, act_mem_ball σ hx, fun h => hx0 ((act_eq_zero σ).1 h), pp_pair σ x⟩


noncomputable def orb {n : ℕ} (σ : Equiv.Perm (Fin n)) (P : OppositePair n) : Finset (OppositePair n) :=
  (Finset.range (orderOf σ)).image fun j => permutePoints (σ ^ j) P

theorem cyc_eq {n : ℕ} (r : ℝ) (σ : Equiv.Perm (Fin n)) :
    cyclesOfPairs r σ = (oppositePairs n r).image (orb σ) := rfl

theorem mem_orb {n : ℕ} {σ : Equiv.Perm (Fin n)} {P Q : OppositePair n} :
    Q ∈ orb σ P ↔ ∃ k : ℕ, Q = permutePoints (σ ^ k) P := by
  unfold orb
  rw [Finset.mem_image]
  constructor
  · rintro ⟨j, -, rfl⟩; exact ⟨j, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k % orderOf σ, Finset.mem_range.2 (Nat.mod_lt _ (orderOf_pos σ)), pp_pow_mod σ k P⟩

theorem self_mem_orb {n : ℕ} (σ : Equiv.Perm (Fin n)) (P : OppositePair n) : P ∈ orb σ P :=
  mem_orb.2 ⟨0, by rw [pow_zero, pp_one]⟩

theorem pp_pow_add {n : ℕ} (σ : Equiv.Perm (Fin n)) (a b : ℕ) (X : Finset (LatticePoint n)) :
    permutePoints (σ ^ a) (permutePoints (σ ^ b) X) = permutePoints (σ ^ (a + b)) X := by
  rw [pow_add, pp_mul]

theorem orb_sub {n : ℕ} {σ : Equiv.Perm (Fin n)} {P P' b : OppositePair n}
    (h1 : b ∈ orb σ P) (h2 : b ∈ orb σ P') : orb σ P ⊆ orb σ P' := by
  intro Q hQ
  obtain ⟨k, rfl⟩ := mem_orb.1 hQ
  obtain ⟨i, hi⟩ := mem_orb.1 h1
  obtain ⟨j, hj⟩ := mem_orb.1 h2
  set m := orderOf σ
  have hP : P = permutePoints (σ ^ ((m - 1) * i)) b := by
    rw [hi, pp_pow_add]
    have : (m - 1) * i + i = m * i := by
      have h1 : 1 ≤ m := orderOf_pos σ
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel h1]
    rw [this, pow_mul, pow_orderOf_eq_one, one_pow, pp_one]
  rw [mem_orb]
  refine ⟨k + (m - 1) * i + j, ?_⟩
  rw [hP, hj, pp_pow_add, pp_pow_add, add_assoc]

theorem orb_eq {n : ℕ} {σ : Equiv.Perm (Fin n)} {P P' b : OppositePair n}
    (h1 : b ∈ orb σ P) (h2 : b ∈ orb σ P') : orb σ P = orb σ P' :=
  Finset.Subset.antisymm (orb_sub h1 h2) (orb_sub h2 h1)

theorem cyc_disj {n : ℕ} {r : ℝ} {σ : Equiv.Perm (Fin n)} :
    ∀ C ∈ cyclesOfPairs r σ, ∀ C' ∈ cyclesOfPairs r σ, ∀ b, b ∈ C → b ∈ C' → C = C' := by
  intro C hC C' hC' b hb hb'
  rw [cyc_eq, Finset.mem_image] at hC hC'
  obtain ⟨P, -, rfl⟩ := hC
  obtain ⟨P', -, rfl⟩ := hC'
  exact orb_eq hb hb'

theorem cyc_sub {n : ℕ} {r : ℝ} {σ : Equiv.Perm (Fin n)} {C : Finset (OppositePair n)}
    (hC : C ∈ cyclesOfPairs r σ) : C ⊆ oppositePairs n r := by
  rw [cyc_eq, Finset.mem_image] at hC
  obtain ⟨P, hP, rfl⟩ := hC
  intro Q hQ
  obtain ⟨k, rfl⟩ := mem_orb.1 hQ
  exact pp_mem_pairs _ hP

theorem forb_sub {n : ℕ} {r : ℝ} {A : Finset (OppositePair n)} (hA : A ∈ forbiddenFamilies n r) :
    A ⊆ oppositePairs n r := by
  classical
  unfold forbiddenFamilies at hA
  exact Finset.mem_powerset.1 (Finset.mem_filter.1 hA).1

theorem forb_cover {n : ℕ} {r : ℝ} (σ : Equiv.Perm (Fin n)) {A : Finset (OppositePair n)}
    (hA : A ∈ forbiddenFamilies n r) : A ⊆ (cyclesOfPairs r σ).biUnion id := by
  intro P hP
  rw [Finset.mem_biUnion]
  exact ⟨orb σ P, by rw [cyc_eq]; exact Finset.mem_image_of_mem _ (forb_sub hA hP),
    self_mem_orb σ P⟩

theorem formula_eq {n : ℕ} (r : ℝ) (σ : Equiv.Perm (Fin n)) :
    (((cyclesOfPairs r σ).powerset.filter
      (fun W => ∀ A ∈ forbiddenFamilies n r, ¬ A ⊆ W.biUnion id)).card : ℤ) =
      fixedCountFormula r σ := by
  classical
  unfold fixedCountFormula
  rw [ie _ cyc_disj _ (fun A hA => forb_cover σ hA)]


theorem Q_recover {n : ℕ} {r : ℝ} {Q : Finset (OppositePair n)} (hQ : Q ⊆ oppositePairs n r) :
    (oppositePairs n r).filter (· ⊆ insert 0 (Q.biUnion id)) = Q := by
  ext P
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hP, hsub⟩
    have hP' := hP
    rw [mem_pairs] at hP'
    obtain ⟨x, -, hx0, rfl⟩ := hP'
    have hx : x ∈ insert 0 (Q.biUnion id) := hsub (by simp)
    simp only [Finset.mem_insert, Finset.mem_biUnion, id] at hx
    rcases hx with h | ⟨P', hP'Q, hxP'⟩
    · exact absurd h hx0
    · rw [pair_eq_of_mem hP (hQ hP'Q) (by simp) hxP']; exact hP'Q
  · intro hP
    refine ⟨hQ hP, fun x hx => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_biUnion, id]
    exact Or.inr ⟨P, hP, hx⟩

theorem pp_Phi {n : ℕ} (σ : Equiv.Perm (Fin n)) (Q : Finset (OppositePair n)) :
    permutePoints σ (insert 0 (Q.biUnion id)) =
      insert 0 ((Q.image (permutePoints σ)).biUnion id) := by
  rw [pp_eq, Finset.image_insert, act_zero, Finset.image_biUnion, Finset.biUnion_image]
  rfl

theorem pp_inj {n : ℕ} (σ : Equiv.Perm (Fin n)) : Function.Injective (permutePoints σ) := by
  intro A B h
  have := congrArg (permutePoints σ⁻¹) h
  simpa only [← pp_mul, inv_mul_cancel, pp_one] using this

theorem cyc_inv {n : ℕ} {r : ℝ} {σ : Equiv.Perm (Fin n)} {C : Finset (OppositePair n)}
    (hC : C ∈ cyclesOfPairs r σ) : C.image (permutePoints σ) = C := by
  rw [cyc_eq, Finset.mem_image] at hC
  obtain ⟨P, -, rfl⟩ := hC
  apply Finset.eq_of_subset_of_card_le
  · intro Q hQ
    rw [Finset.mem_image] at hQ
    obtain ⟨Q', hQ', rfl⟩ := hQ
    obtain ⟨k, rfl⟩ := mem_orb.1 hQ'
    rw [mem_orb]
    exact ⟨1 + k, by rw [← pp_pow_add, pow_one]⟩
  · rw [Finset.card_image_of_injective _ (pp_inj σ)]

theorem W_recover {n : ℕ} {r : ℝ} {σ : Equiv.Perm (Fin n)} {W : Finset (Finset (OppositePair n))}
    (hW : W ⊆ cyclesOfPairs r σ) :
    (cyclesOfPairs r σ).filter (fun C => C ⊆ W.biUnion id) = W := by
  ext C
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hC, hsub⟩
    have hC' := hC
    rw [cyc_eq, Finset.mem_image] at hC'
    obtain ⟨P, -, rfl⟩ := hC'
    have := hsub (self_mem_orb σ P)
    rw [Finset.mem_biUnion] at this
    obtain ⟨C', hC'W, hPC'⟩ := this
    rw [cyc_disj _ hC _ (hW hC'W) P (self_mem_orb σ P) hPC']
    exact hC'W
  · intro hC
    exact ⟨hW hC, Finset.subset_biUnion_of_mem id hC⟩

theorem fixed_card {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (σ : Equiv.Perm (Fin n)) :
    ((admissible n r).filter (fun S => permutePoints σ S = S)).card =
      ((cyclesOfPairs r σ).powerset.filter
        (fun W => ∀ A ∈ forbiddenFamilies n r, ¬ A ⊆ W.biUnion id)).card := by
  classical
  symm
  apply Finset.card_bij (fun W _ => insert 0 ((W.biUnion id).biUnion id))
  · intro W hW
    rw [Finset.mem_filter, Finset.mem_powerset] at hW
    obtain ⟨hWC, hgood⟩ := hW
    have hsub : W.biUnion id ⊆ oppositePairs n r :=
      Finset.biUnion_subset.2 (fun C hC => cyc_sub (hWC hC))
    rw [Finset.mem_filter]
    refine ⟨(adm_iff hr0 _).2 ⟨_, hsub, rfl, hgood⟩, ?_⟩
    have hb : (W.biUnion id).image (permutePoints σ) = W.biUnion id := by
      rw [Finset.biUnion_image]
      exact Finset.biUnion_congr rfl (fun C hC => cyc_inv (hWC hC))
    rw [pp_Phi, hb]
  · intro W1 h1 W2 h2 he
    rw [Finset.mem_filter, Finset.mem_powerset] at h1 h2
    have s1 : W1.biUnion id ⊆ oppositePairs n r :=
      Finset.biUnion_subset.2 (fun C hC => cyc_sub (h1.1 hC))
    have s2 : W2.biUnion id ⊆ oppositePairs n r :=
      Finset.biUnion_subset.2 (fun C hC => cyc_sub (h2.1 hC))
    have hq : W1.biUnion id = W2.biUnion id := by
      rw [← Q_recover s1, ← Q_recover s2, he]
    rw [← W_recover h1.1, ← W_recover h2.1, hq]
  · intro S hS
    rw [Finset.mem_filter] at hS
    obtain ⟨hSa, hfix⟩ := hS
    obtain ⟨Q, hQ, rfl, hgood⟩ := (adm_iff hr0 _).1 hSa
    have hQi : Q.image (permutePoints σ) = Q := by
      have hs : Q.image (permutePoints σ) ⊆ oppositePairs n r := by
        intro P hP; rw [Finset.mem_image] at hP
        obtain ⟨P', hP', rfl⟩ := hP; exact pp_mem_pairs σ (hQ hP')
      rw [← Q_recover hs, ← pp_Phi, hfix, Q_recover hQ]
    have hstep : ∀ P ∈ Q, permutePoints σ P ∈ Q := by
      intro P hP; rw [← hQi]; exact Finset.mem_image_of_mem _ hP
    have hpow : ∀ k : ℕ, ∀ P ∈ Q, permutePoints (σ ^ k) P ∈ Q := by
      intro k
      induction k with
      | zero => intro P hP; rwa [pow_zero, pp_one]
      | succ k ih => intro P hP; rw [pow_succ', pp_mul]; exact hstep _ (ih P hP)
    have hU : ((cyclesOfPairs r σ).filter (fun C => C ⊆ Q)).biUnion id = Q := by
      ext P
      rw [Finset.mem_biUnion]
      constructor
      · rintro ⟨C, hC, hPC⟩; exact (Finset.mem_filter.1 hC).2 hPC
      · intro hP
        refine ⟨orb σ P, Finset.mem_filter.2 ⟨?_, ?_⟩, self_mem_orb σ P⟩
        · rw [cyc_eq]; exact Finset.mem_image_of_mem _ (hQ hP)
        · intro P' hP'
          obtain ⟨k, rfl⟩ := mem_orb.1 hP'
          exact hpow k P hP
    refine ⟨(cyclesOfPairs r σ).filter (fun C => C ⊆ Q), ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.filter_subset _ _, ?_⟩
      rw [hU]; exact hgood
    · simp only [hU]


theorem forb_inv {n : ℕ} {r : ℝ} (τ : Equiv.Perm (Fin n)) {A : Finset (OppositePair n)}
    (hA : A ∈ forbiddenFamilies n r) : A.image (permutePoints τ) ∈ forbiddenFamilies n r := by
  classical
  have hAs := forb_sub hA
  unfold forbiddenFamilies at hA ⊢
  rw [Finset.mem_filter, Finset.mem_powerset] at hA ⊢
  obtain ⟨-, hcard, z, hz, hz0, a, ha, hmem⟩ := hA
  refine ⟨fun P hP => ?_, le_trans Finset.card_image_le hcard, act τ z, act_mem_ball τ hz,
    fun h => hz0 ((act_eq_zero τ).1 h), a, ha, ?_⟩
  · rw [Finset.mem_image] at hP
    obtain ⟨P', hP', rfl⟩ := hP
    exact pp_mem_pairs τ (hAs hP')
  · let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := LinearMap.funLeft ℝ ℝ τ.symm
    have hL : ∀ x : LatticePoint n, realPoint (act τ x) = L (realPoint x) := by
      intro x; funext i; rfl
    have hset : realPoint '' ↑(insert 0 ((A.image (permutePoints τ)).biUnion id)) =
        L '' (realPoint '' ↑(insert 0 (A.biUnion id))) := by
      rw [← pp_Phi, pp_eq, Finset.coe_image, Set.image_image, Set.image_image]
      exact Set.image_congr (fun x _ => hL x)
    rw [hset, ← LinearMap.image_convexHull, hL, ← map_smul]
    exact Set.mem_image_of_mem _ hmem

theorem adm_inv {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (τ : Equiv.Perm (Fin n))
    {S : Finset (LatticePoint n)} (hS : S ∈ admissible n r) :
    permutePoints τ S ∈ admissible n r := by
  obtain ⟨Q, hQ, rfl, hgood⟩ := (adm_iff hr0 _).1 hS
  rw [pp_Phi, adm_iff hr0]
  refine ⟨_, ?_, rfl, ?_⟩
  · intro P hP; rw [Finset.mem_image] at hP
    obtain ⟨P', hP', rfl⟩ := hP; exact pp_mem_pairs τ (hQ hP')
  · intro A hA hAQ
    apply hgood _ (forb_inv τ⁻¹ hA)
    intro P hP
    rw [Finset.mem_image] at hP
    obtain ⟨P', hP', rfl⟩ := hP
    have := hAQ hP'
    rw [Finset.mem_image] at this
    obtain ⟨P'', hP'', he⟩ := this
    rw [← he, ← pp_mul, inv_mul_cancel, pp_one]
    exact hP''


noncomputable def orbF {n : ℕ} (S : Finset (LatticePoint n)) : Finset (Finset (LatticePoint n)) :=
  (Finset.univ : Finset (Equiv.Perm (Fin n))).image fun σ => permutePoints σ S

noncomputable def stab {n : ℕ} (S : Finset (LatticePoint n)) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ => permutePoints σ S = S

theorem orbF_pp {n : ℕ} (τ : Equiv.Perm (Fin n)) (S : Finset (LatticePoint n)) :
    orbF (permutePoints τ S) = orbF S := by
  ext T
  simp only [orbF, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨σ, rfl⟩; exact ⟨σ * τ, by rw [pp_mul]⟩
  · rintro ⟨σ, rfl⟩
    refine ⟨σ * τ⁻¹, ?_⟩
    rw [pp_mul, ← pp_mul τ⁻¹ τ, inv_mul_cancel, pp_one]

theorem self_mem_orbF {n : ℕ} (S : Finset (LatticePoint n)) : S ∈ orbF S := by
  simp only [orbF, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨1, pp_one S⟩

theorem orbit_stab {n : ℕ} (S : Finset (LatticePoint n)) :
    (orbF S).card * (stab S).card = n.factorial := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
    (t := orbF S) (f := fun σ => permutePoints σ S)
    (fun σ _ => Finset.mem_image_of_mem _ (Finset.mem_univ σ))
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h
  rw [h, ← smul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro T hT
  simp only [orbF, Finset.mem_image, Finset.mem_univ, true_and] at hT
  obtain ⟨τ, rfl⟩ := hT
  unfold stab
  symm
  apply Finset.card_bij (fun σ _ => τ⁻¹ * σ)
  · intro σ hσ
    rw [Finset.mem_filter] at hσ ⊢
    exact ⟨Finset.mem_univ _, by rw [pp_mul, hσ.2, ← pp_mul, inv_mul_cancel, pp_one]⟩
  · intro a _ b _ h; exact mul_left_cancel h
  · intro σ hσ
    rw [Finset.mem_filter] at hσ
    refine ⟨τ * σ, ?_, by group⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [pp_mul, hσ.2]⟩

theorem burnside {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) :
    ∑ σ : Equiv.Perm (Fin n), ((admissible n r).filter (fun S => permutePoints σ S = S)).card =
      n.factorial * orbitCount n r := by
  classical
  have e1 : ∑ σ : Equiv.Perm (Fin n),
      ((admissible n r).filter (fun S => permutePoints σ S = S)).card =
      ∑ S ∈ admissible n r, (stab S).card := by
    unfold stab
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [e1]
  rw [← Finset.sum_fiberwise_of_maps_to (s := admissible n r) (t := (admissible n r).image orbF)
    (g := orbF) (fun S hS => Finset.mem_image_of_mem _ hS)]
  have e2 : ∀ o ∈ (admissible n r).image orbF,
      ∑ S ∈ (admissible n r).filter (fun S => orbF S = o), (stab S).card = n.factorial := by
    intro o ho
    rw [Finset.mem_image] at ho
    obtain ⟨S0, hS0, rfl⟩ := ho
    have hfib : (admissible n r).filter (fun S => orbF S = orbF S0) = orbF S0 := by
      ext S
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨-, h⟩; rw [← h]; exact self_mem_orbF S
      · intro hS
        simp only [orbF, Finset.mem_image, Finset.mem_univ, true_and] at hS
        obtain ⟨τ, rfl⟩ := hS
        exact ⟨adm_inv hr0 τ hS0, orbF_pp τ S0⟩
    rw [hfib]
    have hpos : 0 < (orbF S0).card := Finset.card_pos.2 ⟨S0, self_mem_orbF S0⟩
    apply Nat.eq_of_mul_eq_mul_left hpos
    rw [Finset.mul_sum]
    have : ∀ S ∈ orbF S0, (orbF S0).card * (stab S).card = n.factorial := by
      intro S hS
      simp only [orbF, Finset.mem_image, Finset.mem_univ, true_and] at hS
      obtain ⟨τ, rfl⟩ := hS
      rw [← orbF_pp τ S0]; exact orbit_stab _
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
  rw [Finset.sum_congr rfl e2, Finset.sum_const, smul_eq_mul, mul_comm]
  rfl

end OMA.X_mo_303751

theorem OMA.solution : type_of% @OMA.S_mo_303751.main := by
  intro n _ r hr
  constructor
  · rw [← OMA.X_mo_303751.formula_eq r 1, ← OMA.X_mo_303751.fixed_card hr.le 1,
      Finset.filter_true_of_mem (fun S _ => OMA.X_mo_303751.pp_one S)]
  · rw [Finset.sum_congr rfl (fun σ _ => (OMA.X_mo_303751.formula_eq r σ).symm)]
    simp_rw [← OMA.X_mo_303751.fixed_card hr.le]
    exact_mod_cast (OMA.X_mo_303751.burnside hr.le).symm

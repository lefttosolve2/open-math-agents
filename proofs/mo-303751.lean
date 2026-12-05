import OMAStatements.S_mo_303751

/-!
Encode symmetric sets by their opposite pairs. The radial criterion and
Carathéodory's theorem characterize the forbidden families. For each coordinate
permutation, count the fixed sets by inclusion–exclusion on its cycles, and
then apply Burnside's lemma.
-/

open Finset Set
open scoped Pointwise Topology

namespace LatticeCountingProof

/-- On a centrally symmetric convex set, relative interior means that the point
can be scaled outward along its ray while staying in the set. -/
theorem radialInterior {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {C : Set V} (hC : Convex ℝ C) (h0 : 0 ∈ C)
    (hneg : ∀ x ∈ C, -x ∈ C) {x : V} :
    x ∈ intrinsicInterior ℝ C ↔ ∃ a : ℝ, 1 < a ∧ a • x ∈ C := by
  let W := Submodule.span ℝ C
  let P : Set W := (Subtype.val : W → V) ⁻¹' C
  have hspan : affineSpan ℝ C = W.toAffineSubspace := by
    ext 
    have heq := affineSpan_insert_zero (k := ℝ) C
    rw [Set.insert_eq_of_mem h0] at heq
    exact Set.ext_iff.mp heq _
  have hI : intrinsicInterior ℝ C = (Subtype.val : W → V) '' interior P := by
    rw [intrinsicInterior, hspan]
    rfl
  rw [hI]
  have hP : Convex ℝ P := hC.linear_preimage W.subtype
  have hP0 : (0 : W) ∈ interior P := by
    have hne := (Set.nonempty_of_mem h0).intrinsicInterior hC
    rw [hI] at hne
    obtain ⟨z, hz⟩ := Set.image_nonempty.mp hne
    have hPneg : (Homeomorph.neg W) '' P = P := by
      ext w
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact hneg _ hu
      · intro hw
        exact ⟨-w, hneg _ hw, by simp⟩
    have hzin : -z ∈ interior P := by
      rw [← hPneg, ← (Homeomorph.neg W).image_interior]
      exact ⟨z, hz, rfl⟩
    have hm := hP.interior.midpoint_mem hz hzin
    simpa [midpoint_eq_smul_add] using hm
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hcont : Continuous (fun a : ℝ => a • z) := continuous_id.smul continuous_const
    have hev : {a : ℝ | a • z ∈ P} ∈ 𝓝 1 := by
      have hmem : P ∈ 𝓝 ((fun a : ℝ => a • z) 1) := by
        simpa using mem_interior_iff_mem_nhds.mp hz
      exact hcont.continuousAt.preimage_mem_nhds hmem
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp hev
    refine ⟨1 + ε / 2, by linarith, ?_⟩
    have ha : 1 + ε / 2 ∈ Metric.ball (1 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      rw [show 1 + ε / 2 - 1 = ε / 2 by ring, abs_of_pos (by positivity)]
      linarith
    exact hb ha
  · rintro ⟨a, ha, hax⟩
    have ha0 : 0 < a := zero_lt_one.trans ha
    have hxin : x ∈ W := by
      have h := W.smul_mem a⁻¹ (Submodule.subset_span hax)
      rwa [smul_smul, inv_mul_cancel₀ ha0.ne', one_smul] at h
    let z : W := ⟨x, hxin⟩
    have hz : a • z ∈ P := hax
    have hc : (1 - a⁻¹ : ℝ) ∈ Set.Ioc 0 1 :=
      ⟨sub_pos.mpr ((inv_lt_one₀ ha0).mpr ha), sub_le_self _ (inv_nonneg.mpr ha0.le)⟩
    have hw := hP.add_smul_sub_mem_interior hz hP0 hc
    have heq : a • z + (1 - a⁻¹) • (0 - a • z) = z := by
      rw [zero_sub, smul_neg, ← sub_eq_add_neg, smul_smul, ← sub_smul]
      rw [show a - (1 - a⁻¹) * a = 1 by field_simp; ring, one_smul]
    rw [heq] at hw
    exact ⟨z, hw, rfl⟩

open OMA.S_mo_303751

noncomputable def energy {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, (x i) ^ 2

theorem convexEnergyBall (n : ℕ) (r : ℝ) :
    Convex ℝ {x : Fin n → ℝ | energy x ≤ r ^ 2} := by
  intro x hx y hy a b ha hb hab
  change energy x ≤ r ^ 2 at hx
  change energy y ≤ r ^ 2 at hy
  change energy (a • x + b • y) ≤ r ^ 2
  calc
    energy (a • x + b • y) ≤ ∑ i, (a * (x i) ^ 2 + b * (y i) ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      change (a * x i + b * y i) ^ 2 ≤ a * (x i) ^ 2 + b * (y i) ^ 2
      have h : a * (x i) ^ 2 + b * (y i) ^ 2 - (a * x i + b * y i) ^ 2 =
          a * b * (x i - y i) ^ 2 := by
        linear_combination -(a * (x i) ^ 2 + b * (y i) ^ 2) * hab
      have hnonneg : 0 ≤ a * b * (x i - y i) ^ 2 := by positivity
      linarith
    _ = a * energy x + b * energy y := by simp only [energy, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ a * r ^ 2 + b * r ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = r ^ 2 := by rw [← add_mul, hab, one_mul]

theorem realPoint_inj {n : ℕ} : Function.Injective (@realPoint n) := by
  intro x y h
  funext i
  have hi := congrFun h i
  change (x i : ℝ) = (y i : ℝ) at hi
  exact_mod_cast hi

@[simp] theorem realPoint_zero {n : ℕ} : realPoint (0 : LatticePoint n) = 0 := by
  ext i
  simp [realPoint]

@[simp] theorem realPoint_neg {n : ℕ} (x : LatticePoint n) : realPoint (-x) = -realPoint x := by
  ext i
  simp [realPoint]

theorem memBall {n : ℕ} {r : ℝ} (hr : 0 ≤ r) {x : LatticePoint n} :
    x ∈ latticeBall n r ↔ energy (realPoint x) ≤ r ^ 2 := by
  classical
  rw [latticeBall, Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ⟨?_, ?_⟩, h⟩
    all_goals
      have hs : (realPoint x i) ^ 2 ≤ r ^ 2 := by
        refine le_trans (Finset.single_le_sum (fun j _ => sq_nonneg (realPoint x j))
          (Finset.mem_univ i)) h
      have hrange : -(r : ℝ) ≤ (x i : ℝ) ∧ (x i : ℝ) ≤ r :=
        abs_le.mp (abs_le_of_sq_le_sq hs hr)
    · have hfloor : -x i ≤ ⌊r⌋ := Int.le_floor.mpr (by push_cast; linarith [hrange.1])
      omega
    · exact Int.le_floor.mpr hrange.2

theorem zero_mem_ball (n : ℕ) {r : ℝ} (hr : 0 ≤ r) : (0 : LatticePoint n) ∈ latticeBall n r :=
  (memBall hr).mpr (by rw [realPoint_zero]; simpa [energy] using sq_nonneg r)

theorem neg_mem_ball {n : ℕ} {r : ℝ} (hr : 0 ≤ r) {x : LatticePoint n}
    (hx : x ∈ latticeBall n r) : -x ∈ latticeBall n r := by
  apply (memBall hr).mpr
  simpa [energy] using (memBall hr).mp hx

theorem convexHull_in_ball {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {S : Finset (LatticePoint n)} (hS : S ⊆ latticeBall n r) {z : LatticePoint n}
    (hz : realPoint z ∈ convexHull ℝ (realPoint '' (S : Set (LatticePoint n)))) :
    z ∈ latticeBall n r := by
  apply (memBall hr).mpr
  refine convexHull_min (s := realPoint '' (S : Set (LatticePoint n))) ?_
    (convexEnergyBall n r) hz
  rintro _ ⟨x, hx, rfl⟩
  exact (memBall hr).mp (hS hx)

theorem neg_mem_hull {n : ℕ} {S : Finset (LatticePoint n)}
    (hn : ∀ x ∈ S, -x ∈ S) {v : Fin n → ℝ}
    (hv : v ∈ convexHull ℝ (realPoint '' (S : Set (LatticePoint n)))) :
    -v ∈ convexHull ℝ (realPoint '' (S : Set (LatticePoint n))) := by
  let C := convexHull ℝ (realPoint '' (S : Set (LatticePoint n)))
  have hnC : Convex ℝ ((-(LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) ⁻¹' C) :=
    (convex_convexHull ℝ _).linear_preimage _
  refine convexHull_min (s := realPoint '' (S : Set (LatticePoint n))) ?_ hnC hv
  rintro _ ⟨x, hx, rfl⟩
  exact (show -realPoint x ∈ C from
    subset_convexHull ℝ _ ⟨-x, hn x hx, realPoint_neg x⟩)

end LatticeCountingProof

namespace LatticeCountingProof

open OMA.S_mo_303751

noncomputable def pair {n : ℕ} (x : LatticePoint n) : OppositePair n := by
  classical
  exact {x, -x}

noncomputable def pointsOf {n : ℕ} (T : Finset (OppositePair n)) : Finset (LatticePoint n) := by
  classical
  exact insert 0 (T.biUnion id)

noncomputable def pairsOf {n : ℕ} (S : Finset (LatticePoint n)) : Finset (OppositePair n) := by
  classical
  exact (S.erase 0).image pair

theorem pairsOf_ball (n : ℕ) (r : ℝ) : pairsOf (latticeBall n r) = oppositePairs n r := rfl

theorem mem_pair {n : ℕ} {x y : LatticePoint n} : y ∈ pair x ↔ y = x ∨ y = -x := by
  classical
  simp [pair]

@[simp] theorem pair_neg {n : ℕ} (x : LatticePoint n) : pair (-x) = pair x := by
  ext y
  simp [mem_pair, or_comm]

theorem pair_eq_of_mem {n : ℕ} {P : OppositePair n} {T : Finset (OppositePair n)}
    {x : LatticePoint n} {r : ℝ} (hT : T ⊆ oppositePairs n r)
    (hP : P ∈ T) (hx : x ∈ P) : pair x = P := by
  classical
  have hp := hT hP
  rw [← pairsOf_ball] at hp
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hp
  rcases mem_pair.mp hx with rfl | rfl
  · rfl
  · exact pair_neg y

theorem pointsOf_mono {n : ℕ} {T U : Finset (OppositePair n)} (h : T ⊆ U) :
    pointsOf T ⊆ pointsOf U := by
  classical
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact Finset.mem_insert_self _ _
  · obtain ⟨P, hP, hx⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨P, h hP, hx⟩)

theorem pointsOf_subset {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {T : Finset (OppositePair n)} (hT : T ⊆ oppositePairs n r) :
    pointsOf T ⊆ latticeBall n r := by
  classical
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact zero_mem_ball n hr
  · obtain ⟨P, hP, hx⟩ := Finset.mem_biUnion.mp hx
    have hp := hT hP
    rw [← pairsOf_ball] at hp
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp
    have hyB := (Finset.mem_erase.mp hy).2
    rcases mem_pair.mp hx with rfl | rfl
    · exact hyB
    · exact neg_mem_ball hr hyB

theorem pointsOf_symmetric {n : ℕ} {r : ℝ} {T : Finset (OppositePair n)}
    (hT : T ⊆ oppositePairs n r) : ∀ x ∈ pointsOf T, -x ∈ pointsOf T := by
  classical
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · simp [pointsOf]
  · obtain ⟨P, hP, hx⟩ := Finset.mem_biUnion.mp hx
    rw [← pair_eq_of_mem hT hP hx] at hP
    exact Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨pair x, hP, mem_pair.mpr (Or.inr rfl)⟩)

theorem pointsOf_pairsOf {n : ℕ} {S : Finset (LatticePoint n)} (h0 : 0 ∈ S)
    (hneg : ∀ x ∈ S, -x ∈ S) : pointsOf (pairsOf S) = S := by
  classical
  ext x
  constructor
  · intro hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact h0
    · obtain ⟨P, hP, hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hP
      have hyS := (Finset.mem_erase.mp hy).2
      rcases mem_pair.mp hx with rfl | rfl
      · exact hyS
      · exact hneg _ hyS
  · intro hx
    by_cases h : x = 0
    · subst x
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨pair x, Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨h, hx⟩),
          mem_pair.mpr (Or.inl rfl)⟩)

theorem pairsOf_pointsOf {n : ℕ} {r : ℝ} {T : Finset (OppositePair n)}
    (hT : T ⊆ oppositePairs n r) : pairsOf (pointsOf T) = T := by
  classical
  ext P
  constructor
  · intro hP
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨hx0, hx⟩ := Finset.mem_erase.mp hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · contradiction
    · obtain ⟨Q, hQ, hxQ⟩ := Finset.mem_biUnion.mp hx
      rwa [pair_eq_of_mem hT hQ hxQ]
  · intro hP
    have hp := hT hP
    rw [← pairsOf_ball] at hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp hx).1, Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨pair x, hP, mem_pair.mpr (Or.inl rfl)⟩)⟩)

theorem pointsOf_interior_iff {n : ℕ} {r : ℝ} {T : Finset (OppositePair n)}
    (hT : T ⊆ oppositePairs n r) {v : Fin n → ℝ} :
    v ∈ intrinsicInterior ℝ (convexHull ℝ (realPoint '' (pointsOf T : Set (LatticePoint n)))) ↔
      ∃ a : ℝ, 1 < a ∧ a • v ∈ convexHull ℝ (realPoint '' (pointsOf T : Set (LatticePoint n))) := by
  classical
  refine radialInterior (convex_convexHull ℝ _) ?_ (fun _ => neg_mem_hull (pointsOf_symmetric hT))
  exact subset_convexHull ℝ _ ⟨0, Finset.mem_insert_self _ _, realPoint_zero⟩

/-- Carathéodory bounds the number of vertices needed to witness the radial condition.
Keep the opposite pair containing each of those vertices. -/
theorem small_forbidden_of_interior {n : ℕ} {r : ℝ} (hr : 0 ≤ r) {T : Finset (OppositePair n)}
    (hT : T ⊆ oppositePairs n r) {z : LatticePoint n} (hz0 : z ≠ 0)
    (hz : realPoint z ∈ intrinsicInterior ℝ
      (convexHull ℝ (realPoint '' (pointsOf T : Set (LatticePoint n))))) :
    ∃ A ∈ forbiddenFamilies n r, A ⊆ T := by
  classical
  have hzB := convexHull_in_ball hr (pointsOf_subset hr hT) (intrinsicInterior_subset hz)
  obtain ⟨a, ha, hax⟩ := (pointsOf_interior_iff hT).mp hz
  rw [convexHull_eq_union] at hax
  simp only [Set.mem_iUnion, exists_prop] at hax
  obtain ⟨small, hsmall, hind, hax⟩ := hax
  have hdim : small.card ≤ n + 1 := by
    calc
      small.card = Fintype.card small := (Fintype.card_coe _).symm
      _ ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : small → (Fin n → ℝ)))) + 1 :=
        hind.card_le_finrank_succ
      _ ≤ n + 1 := by
        gcongr
        simpa using Submodule.finrank_le (vectorSpan ℝ (Set.range ((↑) : small → (Fin n → ℝ))))
  let smallLat := small.preimage (@realPoint n) realPoint_inj.injOn
  let A := pairsOf smallLat
  have hA : A ⊆ T := by
    intro P hP
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨hx0, hx⟩ := Finset.mem_erase.mp hx
    have hxsmall := Finset.mem_preimage.mp hx
    obtain ⟨y, hy, heq⟩ := hsmall hxsmall
    have hyx : y = x := realPoint_inj heq
    subst y
    rcases Finset.mem_insert.mp hy with rfl | hy
    · contradiction
    · obtain ⟨Q, hQ, hxQ⟩ := Finset.mem_biUnion.mp hy
      rwa [pair_eq_of_mem hT hQ hxQ]
  have hcard : A.card ≤ n + 1 := by
    calc
      A.card ≤ (smallLat.erase 0).card := Finset.card_image_le
      _ ≤ smallLat.card := Finset.card_erase_le
      _ ≤ small.card := by
        rw [Finset.card_preimage]
        exact Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ n + 1 := hdim
  have hsubset : (small : Set (Fin n → ℝ)) ⊆ realPoint '' (pointsOf A : Set (LatticePoint n)) := by
    intro v hv
    obtain ⟨x, _, rfl⟩ := hsmall hv
    refine ⟨x, ?_, rfl⟩
    by_cases hx : x = 0
    · subst x
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨pair x, Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hx, Finset.mem_preimage.mpr hv⟩),
          mem_pair.mpr (Or.inl rfl)⟩)
  exact ⟨A, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (hA.trans hT), hcard, z, hzB, hz0, a, ha,
      convexHull_mono hsubset hax⟩, hA⟩

theorem admissible_points_iff {n : ℕ} {r : ℝ} (hr : 0 ≤ r) {T : Finset (OppositePair n)}
    (hT : T ⊆ oppositePairs n r) :
    pointsOf T ∈ admissible n r ↔ ∀ A ∈ forbiddenFamilies n r, ¬ A ⊆ T := by
  classical
  constructor
  · intro h A hA hAT
    have h' := (Finset.mem_filter.mp h).2.2.2
    obtain ⟨_, _, z, _, hz0, a, ha, haz⟩ := Finset.mem_filter.mp hA
    have hz : realPoint z ∈ intrinsicInterior ℝ
        (convexHull ℝ (realPoint '' (pointsOf T : Set (LatticePoint n)))) :=
      (pointsOf_interior_iff hT).mpr
        ⟨a, ha, convexHull_mono (Set.image_mono (pointsOf_mono hAT)) haz⟩
    exact hz0 (h' z hz)
  · intro h
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (pointsOf_subset hr hT),
      Finset.mem_insert_self _ _, pointsOf_symmetric hT, ?_⟩
    intro z hz
    by_contra hz0
    obtain ⟨A, hA, hAT⟩ := small_forbidden_of_interior hr hT hz0 hz
    exact h A hA hAT

end LatticeCountingProof

namespace LatticeCountingProof

section Cycles

variable {G A : Type*} [Group G] [Finite G] [MulAction G A] [DecidableEq A]

noncomputable def cycleOf (g : G) (x : A) : Finset A :=
  (Finset.range (orderOf g)).image fun j => (g ^ j) • x

noncomputable def cycleSet (g : G) (B : Finset A) : Finset (Finset A) := B.image (cycleOf g)

theorem mem_cycleOf (g : G) (x y : A) :
    y ∈ cycleOf g x ↔ ∃ j : ℕ, (g ^ j) • x = y := by
  constructor
  · intro h
    obtain ⟨j, _, heq⟩ := Finset.mem_image.mp h
    exact ⟨j, heq⟩
  · rintro ⟨j, rfl⟩
    exact Finset.mem_image.mpr ⟨j % orderOf g,
      Finset.mem_range.mpr (Nat.mod_lt _ (orderOf_pos g)), by rw [pow_mod_orderOf]⟩

theorem self_mem_cycleOf (g : G) (x : A) : x ∈ cycleOf g x :=
  (mem_cycleOf g x x).mpr ⟨0, by simp⟩

theorem cycleOf_eq_of_mem {g : G} {x y : A} (hy : y ∈ cycleOf g x) :
    cycleOf g y = cycleOf g x := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
  have hi' : i < orderOf g := Finset.mem_range.mp hi
  ext z
  simp only [mem_cycleOf]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j + i, by rw [pow_add, mul_smul]⟩
  · rintro ⟨j, rfl⟩
    have heq : j + (orderOf g - i) + i = j + orderOf g := by omega
    refine ⟨j + (orderOf g - i), ?_⟩
    rw [← mul_smul, ← pow_add, heq, pow_add, pow_orderOf_eq_one, mul_one]

omit [Finite G] in
theorem pow_smul_finset_eq {g : G} {B : Finset A} (h : g • B = B) (j : ℕ) :
    (g ^ j) • B = B := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', mul_smul, ih, h]

theorem cycleOf_subset {g : G} {B : Finset A} (h : g • B = B) {x : A} (hx : x ∈ B) :
    cycleOf g x ⊆ B := by
  intro z hz
  obtain ⟨i, rfl⟩ := (mem_cycleOf g x z).mp hz
  have hmem : (g ^ i) • x ∈ (g ^ i) • B := Finset.smul_mem_smul_finset hx
  rwa [pow_smul_finset_eq h] at hmem

omit [Finite G] in
theorem cycleSet_mono (g : G) {B B' : Finset A} (h : B ⊆ B') :
    cycleSet g B ⊆ cycleSet g B' := Finset.image_subset_image h

theorem biUnion_cycleSet {g : G} {B : Finset A} (h : g • B = B) :
    (cycleSet g B).biUnion id = B := by
  ext x
  constructor
  · intro hx
    obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hC
    exact cycleOf_subset h hz hxC
  · intro hx
    exact Finset.mem_biUnion.mpr ⟨cycleOf g x, Finset.mem_image_of_mem _ hx, self_mem_cycleOf g x⟩

theorem cycleSet_biUnion {g : G} {B : Finset A} {T : Finset (Finset A)} (hT : T ⊆ cycleSet g B) :
    cycleSet g (T.biUnion id) = T := by
  ext C
  constructor
  · intro hC
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨D, hD, hxD⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (hT hD)
    simpa only [cycleOf_eq_of_mem hxD] using hD
  · intro hC
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (hT hC)
    exact Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨_, hC, self_mem_cycleOf g y⟩)

theorem smul_biUnion_cycleSet {g : G} {B : Finset A} {T : Finset (Finset A)}
    (hT : T ⊆ cycleSet g B) : g • T.biUnion id = T.biUnion id := by
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_smul_finset.mp hz
    obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (hT hC)
    obtain ⟨j, rfl⟩ := (mem_cycleOf g y x).mp hxC
    exact Finset.mem_biUnion.mpr ⟨_, hC, (mem_cycleOf _ _ _).mpr ⟨j + 1, by rw [pow_succ', mul_smul]⟩⟩
  · rw [Finset.smul_finset_def, Finset.card_image_of_injective _ (MulAction.injective g)]

theorem biUnion_cycleSet_subset {g : G} {B : Finset A} (hB : g • B = B)
    {T : Finset (Finset A)} (hT : T ⊆ cycleSet g B) : T.biUnion id ⊆ B := by
  rw [← biUnion_cycleSet hB]
  exact Finset.biUnion_subset_biUnion_of_subset_left _ hT

theorem subset_union_iff_cycles_touching {g : G} {B U : Finset A} (hU : U ⊆ B)
    {T : Finset (Finset A)} (hT : T ⊆ cycleSet g B) :
    U ⊆ T.biUnion id ↔ ((cycleSet g B).filter fun C => ¬ Disjoint C U) ⊆ T := by
  constructor
  · intro h C hC
    obtain ⟨hCB, hCU⟩ := Finset.mem_filter.mp hC
    obtain ⟨x, hxC, hxU⟩ := Finset.not_disjoint_iff.mp hCU
    obtain ⟨D, hD, hxD⟩ := Finset.mem_biUnion.mp (h hxU)
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hCB
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp (hT hD)
    rw [← cycleOf_eq_of_mem hxC, cycleOf_eq_of_mem hxD]
    exact hD
  · intro h x hx
    have hxc := self_mem_cycleOf g x
    have hh : cycleOf g x ∈ ((cycleSet g B).filter fun C => ¬ Disjoint C U) :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (hU hx), Finset.not_disjoint_iff.mpr ⟨x, hxc, hx⟩⟩
    exact Finset.mem_biUnion.mpr ⟨_, h hh, hxc⟩

end Cycles

end LatticeCountingProof

namespace LatticeCountingProof

section Counting

variable {A : Type*} [DecidableEq A]

noncomputable def touching (C : Finset (Finset A)) (U : Finset A) : Finset (Finset A) := by
  classical
  exact C.filter fun S => ¬ Disjoint S U

theorem touching_union_subset (C F : Finset (Finset A)) {T : Finset (Finset A)} :
    touching C (F.biUnion id) ⊆ T ↔ ∀ U ∈ F, touching C U ⊆ T := by
  classical
  constructor
  · intro h U hU S hS
    obtain ⟨hSC, hSU⟩ := Finset.mem_filter.mp hS
    obtain ⟨x, hxS, hxU⟩ := Finset.not_disjoint_iff.mp hSU
    exact h (Finset.mem_filter.mpr ⟨hSC, Finset.not_disjoint_iff.mpr
      ⟨x, hxS, Finset.mem_biUnion.mpr ⟨U, hU, hxU⟩⟩⟩)
  · intro h S hS
    obtain ⟨hSC, hSF⟩ := Finset.mem_filter.mp hS
    obtain ⟨x, hxS, hxF⟩ := Finset.not_disjoint_iff.mp hSF
    obtain ⟨U, hU, hxU⟩ := Finset.mem_biUnion.mp hxF
    exact h U hU (Finset.mem_filter.mpr ⟨hSC, Finset.not_disjoint_iff.mpr ⟨x, hxS, hxU⟩⟩)

theorem card_powerset_contains {B : Type*} [DecidableEq B] {C R : Finset B} (hR : R ⊆ C) :
    ((C.powerset.filter fun T => R ⊆ T).card) = 2 ^ (C \ R).card := by
  classical
  rw [← Finset.card_powerset]
  symm
  refine Finset.card_bij' (fun T _ => R ∪ T) (fun T _ => T \ R) ?_ ?_ ?_ ?_
  · intro T hT
    have hT' := Finset.mem_powerset.mp hT
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.union_subset hR (hT'.trans Finset.sdiff_subset)),
        Finset.subset_union_left⟩
  · intro T hT
    have hTC := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    exact Finset.mem_powerset.mpr (fun x hx => Finset.mem_sdiff.mpr
      ⟨hTC (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩)
  · intro T hT
    exact Finset.union_sdiff_cancel_left (Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hT)
      Finset.disjoint_sdiff)
  · intro T hT
    have hRT := (Finset.mem_filter.mp hT).2
    ext x
    by_cases hx : x ∈ R
    · simp [hx, hRT hx]
    · simp [hx]

theorem card_filter_subtype {B : Type*} [DecidableEq B] (C : Finset B) (p : B → Prop)
    [DecidablePred p] :
    ((Finset.univ : Finset C).filter fun x : ↥C => p x.val).card = (C.filter p).card := by
  refine Finset.card_bij' (fun x _ => x.val)
    (fun x h => ⟨x, (Finset.mem_filter.mp h).1⟩) ?_ ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_filter.mpr ⟨x.property, (Finset.mem_filter.mp hx).2⟩
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  · intro x hx
    exact Subtype.ext rfl
  · intro x hx
    rfl

/-- Inclusion–exclusion on cycle subfamilies. Once the cycles touching a
specified union are forced, all other cycles can be chosen independently. -/
theorem avoid_cycles_count (C F : Finset (Finset A)) :
    ( (C.powerset.filter fun T => ∀ U ∈ F, ¬ touching C U ⊆ T).card : ℤ) =
      ∑ D ∈ F.powerset,
        (-1 : ℤ) ^ D.card * 2 ^ (C.filter fun S => Disjoint S (D.biUnion id)).card := by
  classical
  let Ω := ↥C.powerset
  let bad (U : Finset A) : Finset Ω := Finset.univ.filter fun T => touching C U ⊆ T.val
  have hAvoid : (F.inf fun U => (bad U)ᶜ) =
      (Finset.univ.filter fun T : Ω => ∀ U ∈ F, ¬ touching C U ⊆ T.val) := by
    ext T
    simp [Finset.mem_inf, bad]
  have hCount (D : Finset (Finset A)) : (D.inf bad).card =
      2 ^ (C.filter fun S => Disjoint S (D.biUnion id)).card := by
    have hInter : D.inf bad =
        (Finset.univ.filter fun T : Ω => touching C (D.biUnion id) ⊆ T.val) := by
      ext T
      simp [Finset.mem_inf, bad, touching_union_subset]
    have hR : touching C (D.biUnion id) ⊆ C := Finset.filter_subset _ _
    have hEq : C \ touching C (D.biUnion id) =
        C.filter (fun S => Disjoint S (D.biUnion id)) := by
      ext S
      by_cases hS : S ∈ C <;> simp [touching, hS]
    rw [hInter, card_filter_subtype, card_powerset_contains hR, hEq]
  have heq := Finset.inclusion_exclusion_card_inf_compl F bad
  rw [hAvoid, card_filter_subtype C.powerset
    (fun T : Finset (Finset A) => ∀ U ∈ F, ¬ touching C U ⊆ T)] at heq
  rw [heq]
  apply Finset.sum_congr rfl
  intro D _
  rw [hCount]
  norm_cast

variable {G : Type*} [Group G] [Finite G] [MulAction G A]

theorem card_fixed_subsets_avoiding (g : G) (B : Finset A) (F : Finset (Finset A))
    (hB : g • B = B) (hF : ∀ U ∈ F, U ⊆ B) :
    ((B.powerset.filter fun S => g • S = S ∧ ∀ U ∈ F, ¬ U ⊆ S).card : ℤ) =
      ∑ D ∈ F.powerset,
        (-1 : ℤ) ^ D.card * 2 ^ ((cycleSet g B).filter fun S => Disjoint S (D.biUnion id)).card := by
  classical
  rw [← avoid_cycles_count]
  congr 1
  refine Finset.card_bij' (fun S _ => cycleSet g S) (fun T _ => T.biUnion id) ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨hSB, hfix, hav⟩ := Finset.mem_filter.mp hS
    have hsub := cycleSet_mono g (Finset.mem_powerset.mp hSB)
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, ?_⟩
    intro U hU hbad
    apply hav U hU
    rw [← biUnion_cycleSet hfix]
    exact (subset_union_iff_cycles_touching (hF U hU) hsub).mpr hbad
  · intro T hT
    obtain ⟨hTC, hav⟩ := Finset.mem_filter.mp hT
    have hsub := Finset.mem_powerset.mp hTC
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (biUnion_cycleSet_subset hB hsub), smul_biUnion_cycleSet hsub, ?_⟩
    intro U hU hbad
    exact hav U hU ((subset_union_iff_cycles_touching (hF U hU) hsub).mp hbad)
  · intro S hS
    exact biUnion_cycleSet (Finset.mem_filter.mp hS).2.1
  · intro T hT
    exact cycleSet_biUnion (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)

end Counting

end LatticeCountingProof

namespace LatticeCountingProof

open OMA.S_mo_303751

scoped instance coordAction (n : ℕ) : MulAction (Equiv.Perm (Fin n)) (LatticePoint n) where
  smul σ x i := x (σ.symm i)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp] theorem coord_smul_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : LatticePoint n) (i : Fin n) :
    (σ • x) i = x (σ.symm i) := rfl

@[simp] theorem coord_smul_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ • (0 : LatticePoint n) = 0 := rfl

@[simp] theorem coord_smul_neg {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : LatticePoint n) :
    σ • (-x) = -(σ • x) := rfl

theorem permutePoints_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (LatticePoint n)) :
    permutePoints σ S = σ • S := rfl

def permReal {n : ℕ} (σ : Equiv.Perm (Fin n)) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun x i := x (σ.symm i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem permReal_realPoint {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : LatticePoint n) :
    permReal σ (realPoint x) = realPoint (σ • x) := rfl

theorem energy_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    energy (permReal σ x) = energy x := by
  exact Equiv.sum_comp σ.symm (fun i => (x i) ^ 2)

theorem smul_ball {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (σ : Equiv.Perm (Fin n)) :
    σ • latticeBall n r = latticeBall n r := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_smul_finset.mp hz
    apply (memBall hr).mpr
    rw [← permReal_realPoint, energy_perm]
    exact (memBall hr).mp hx
  · rw [Finset.smul_finset_def, Finset.card_image_of_injective _ (MulAction.injective σ)]

@[simp] theorem smul_pair {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : LatticePoint n) :
    σ • pair x = pair (σ • x) := by
  classical
  simp [pair, Finset.smul_finset_insert, Finset.smul_finset_singleton]

theorem smul_pairsOf {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (LatticePoint n)) :
    σ • pairsOf S = pairsOf (σ • S) := by
  classical
  ext P
  simp only [pairsOf, Finset.mem_smul_finset, Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨Q, ⟨x, ⟨hx0, hx⟩, rfl⟩, rfl⟩
    refine ⟨σ • x, ⟨?_, ⟨x, hx, rfl⟩⟩, (smul_pair σ x).symm⟩
    intro h
    exact hx0 (MulAction.injective σ (by simpa using h))
  · rintro ⟨_, ⟨hz0, x, hx, rfl⟩, rfl⟩
    exact ⟨pair x, ⟨x, ⟨fun h => hz0 (by simp [h]), hx⟩, rfl⟩, smul_pair σ x⟩

theorem smul_oppositePairs {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (σ : Equiv.Perm (Fin n)) :
    σ • oppositePairs n r = oppositePairs n r := by
  rw [← pairsOf_ball, smul_pairsOf, smul_ball hr]

theorem smul_pointsOf {n : ℕ} (σ : Equiv.Perm (Fin n)) (T : Finset (OppositePair n)) :
    σ • pointsOf T = pointsOf (σ • T) := by
  classical
  simp only [pointsOf, Finset.smul_finset_insert, coord_smul_zero]
  congr 1
  ext z
  constructor
  · intro hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_smul_finset.mp hz
    obtain ⟨P, hP, hxP⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨σ • P, Finset.smul_mem_smul_finset hP,
      Finset.smul_mem_smul_finset hxP⟩
  · intro hz
    obtain ⟨Q, hQ, hzQ⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨P, hP, rfl⟩ := Finset.mem_smul_finset.mp hQ
    obtain ⟨x, hxP, rfl⟩ := Finset.mem_smul_finset.mp hzQ
    exact Finset.smul_mem_smul_finset (Finset.mem_biUnion.mpr ⟨P, hP, hxP⟩)

theorem permReal_hull {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (LatticePoint n))
    {v : Fin n → ℝ} (hv : v ∈ convexHull ℝ (realPoint '' (S : Set (LatticePoint n)))) :
    permReal σ v ∈ convexHull ℝ (realPoint '' ((σ • S : Finset (LatticePoint n)) : Set (LatticePoint n))) := by
  classical
  have heq :
      permReal σ '' (realPoint '' (S : Set (LatticePoint n))) =
        realPoint '' ((σ • S : Finset (LatticePoint n)) : Set (LatticePoint n)) := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨σ • x, Finset.smul_mem_smul_finset hx, (permReal_realPoint σ x).symm⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_smul_finset.mp hz
      exact ⟨realPoint x, ⟨x, hx, rfl⟩, permReal_realPoint σ x⟩
  rw [← heq, ← LinearMap.image_convexHull]
  exact ⟨v, hv, rfl⟩

theorem symmetric_hull_interior_iff {n : ℕ} {S : Finset (LatticePoint n)} (h0 : 0 ∈ S)
    (hneg : ∀ x ∈ S, -x ∈ S) {v : Fin n → ℝ} :
    v ∈ intrinsicInterior ℝ (convexHull ℝ (realPoint '' (S : Set (LatticePoint n)))) ↔
      ∃ a : ℝ, 1 < a ∧ a • v ∈ convexHull ℝ (realPoint '' (S : Set (LatticePoint n))) := by
  refine radialInterior (convex_convexHull ℝ _) ?_ (fun _ => neg_mem_hull hneg)
  exact subset_convexHull ℝ _ ⟨0, h0, realPoint_zero⟩

theorem smul_admissible {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (σ : Equiv.Perm (Fin n))
    {S : Finset (LatticePoint n)} (hS : S ∈ admissible n r) : σ • S ∈ admissible n r := by
  classical
  obtain ⟨hSB, h0, hneg, hlat⟩ := Finset.mem_filter.mp hS
  have h0' : 0 ∈ σ • S := by simpa using (Finset.smul_mem_smul_finset (a := σ) h0)
  have hneg' : ∀ x ∈ (σ • S : Finset (LatticePoint n)), -x ∈ (σ • S : Finset (LatticePoint n)) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_smul_finset.mp hz
    simpa using (Finset.smul_mem_smul_finset (a := σ) (hneg x hx))
  have hsub := Finset.smul_finset_subset_smul_finset (a := σ) (Finset.mem_powerset.mp hSB)
  rw [smul_ball hr] at hsub
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, h0', hneg', ?_⟩
  intro z hz
  obtain ⟨a, ha, haz⟩ := (symmetric_hull_interior_iff h0' hneg').mp hz
  have hm := permReal_hull σ⁻¹ (σ • S) haz
  rw [map_smul, permReal_realPoint, inv_smul_smul] at hm
  have hzero := hlat (σ⁻¹ • z) ((symmetric_hull_interior_iff h0 hneg).mpr ⟨a, ha, hm⟩)
  apply MulAction.injective σ⁻¹
  simpa using hzero

end LatticeCountingProof

namespace LatticeCountingProof

section Burnside

variable {G A : Type*} [Group G] [Fintype G] [MulAction G A] [DecidableEq A]

def finOrbit (x : A) : Finset A := Finset.univ.image fun g : G => g • x

theorem finOrbit_eq_iff (a b : A) :
    finOrbit (G := G) a = finOrbit (G := G) b ↔ ∃ g : G, g • b = a := by
  constructor
  · intro h
    have ha : a ∈ finOrbit (G := G) a := Finset.mem_image.mpr ⟨1, Finset.mem_univ _, one_smul _ _⟩
    rw [h] at ha
    obtain ⟨g, _, hg⟩ := Finset.mem_image.mp ha
    exact ⟨g, hg⟩
  · rintro ⟨g, rfl⟩
    ext x
    simp only [finOrbit, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨h * g, mul_smul _ _ _⟩
    · rintro ⟨h, rfl⟩
      exact ⟨h * g⁻¹, by rw [mul_smul, inv_smul_smul]⟩

theorem burnside_finset (B : Finset A) (hB : ∀ (g : G) a, a ∈ B → g • a ∈ B) :
    Fintype.card G * (B.image (finOrbit (G := G))).card =
      ∑ g : G, (B.filter fun a => g • a = a).card := by
  classical
  let _ : MulAction G (↥B) :=
    { smul := fun g a => ⟨g • a.val, hB g a.val a.property⟩
      one_smul := fun a => Subtype.ext (one_smul G a.val)
      mul_smul := fun g h a => Subtype.ext (mul_smul g h a.val) }
  let O := Quotient (MulAction.orbitRel G ↥B)
  let Q := ↥(B.image (finOrbit (G := G)))
  let _ : Fintype O := Fintype.ofFinite _
  let fs (g : G) : Fintype (MulAction.fixedBy (↥B) g) := Fintype.ofFinite _
  let encode : ↥B → Q := fun a => ⟨finOrbit (G := G) a.val, Finset.mem_image_of_mem _ a.property⟩
  let orbitCode : O → Q := Quotient.lift encode (by
    intro a b hab
    apply Subtype.ext
    change MulAction.orbitRel G (↥B) a b at hab
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hab
    obtain ⟨g, hg⟩ := hab
    exact (finOrbit_eq_iff a.val b.val).mpr ⟨g, congrArg Subtype.val hg⟩)
  have hInj : Function.Injective orbitCode := by
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro x y hxy
    apply Quotient.sound
    change MulAction.orbitRel G (↥B) x y
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    have hval := congrArg (fun z : Q => z.val) hxy
    obtain ⟨g, hg⟩ := (finOrbit_eq_iff x.val y.val).mp hval
    exact ⟨g, Subtype.ext hg⟩
  have hSurj : Function.Surjective orbitCode := by
    rintro ⟨T, hT⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hT
    exact ⟨Quotient.mk _ (⟨a, ha⟩ : ↥B), rfl⟩
  have hCard : Fintype.card O = (B.image (finOrbit (G := G))).card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.ofBijective orbitCode ⟨hInj, hSurj⟩)
  have hFix (g : G) : Fintype.card (MulAction.fixedBy (↥B) g) =
      (B.filter fun a => g • a = a).card := by
    classical
    rw [← Fintype.card_coe]
    let e : MulAction.fixedBy (↥B) g ≃ ↥(B.filter fun a => g • a = a) :=
      { toFun := fun a => ⟨a.val.val, Finset.mem_filter.mpr
          ⟨a.val.property, congrArg Subtype.val (MulAction.mem_fixedBy.mp a.property)⟩⟩
        invFun := fun a => ⟨⟨a.val, (Finset.mem_filter.mp a.property).1⟩,
          MulAction.mem_fixedBy.mpr (Subtype.ext (Finset.mem_filter.mp a.property).2)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Fintype.card_congr e
  calc
    _ = Fintype.card O * Fintype.card G := by rw [hCard, mul_comm]
    _ = ∑ g : G, Fintype.card (MulAction.fixedBy (↥B) g) :=
      (MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G (↥B)).symm
    _ = _ := Finset.sum_congr rfl fun g _ => hFix g

end Burnside

end LatticeCountingProof

open scoped LatticeCountingProof

namespace LatticeCountingProof

open OMA.S_mo_303751

theorem pairsOf_subset_opposite {n : ℕ} {r : ℝ} {S : Finset (LatticePoint n)}
    (hS : S ⊆ latticeBall n r) : pairsOf S ⊆ oppositePairs n r := by
  classical
  rw [← pairsOf_ball]
  intro P hP
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hP
  obtain ⟨hx0, hxS⟩ := Finset.mem_erase.mp hx
  exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hx0, hS hxS⟩)

theorem fixedFormula {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (σ : Equiv.Perm (Fin n)) :
    (((admissible n r).filter fun S => σ • S = S).card : ℤ) = fixedCountFormula r σ := by
  classical
  have hforbid : ∀ A ∈ forbiddenFamilies n r, A ⊆ oppositePairs n r :=
    fun A hA => Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
  have hcount := card_fixed_subsets_avoiding σ (oppositePairs n r) (forbiddenFamilies n r)
    (smul_oppositePairs hr σ) hforbid
  change _ = fixedCountFormula r σ at hcount
  rw [← hcount]
  congr 1
  refine Finset.card_bij' (fun S _ => pairsOf S) (fun T _ => pointsOf T) ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨hS, hfix⟩ := Finset.mem_filter.mp hS
    obtain ⟨hSB, hz, hneg, _⟩ := Finset.mem_filter.mp hS
    have hsub := pairsOf_subset_opposite (Finset.mem_powerset.mp hSB)
    have hT : pointsOf (pairsOf S) ∈ admissible n r := by
      rwa [pointsOf_pairsOf hz hneg]
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, ?_,
      (admissible_points_iff hr hsub).mp hT⟩
    rw [smul_pairsOf, hfix]
  · intro T hT
    obtain ⟨hTB, hfix, hav⟩ := Finset.mem_filter.mp hT
    have hsub := Finset.mem_powerset.mp hTB
    exact Finset.mem_filter.mpr ⟨(admissible_points_iff hr hsub).mpr hav,
      by rw [smul_pointsOf, hfix]⟩
  · intro S hS
    have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2
    exact pointsOf_pairsOf h.1 h.2.1
  · intro T hT
    exact pairsOf_pointsOf (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)

end LatticeCountingProof

open OMA.S_mo_303751 LatticeCountingProof

theorem OMA.solution : type_of% @OMA.S_mo_303751.main := by
  classical
  intro n _ r hr
  constructor
  · simpa using fixedFormula hr.le (1 : Equiv.Perm (Fin n))
  · have hBurn := burnside_finset (G := Equiv.Perm (Fin n)) (admissible n r)
      (fun σ _ hS => smul_admissible hr.le σ hS)
    change Fintype.card (Equiv.Perm (Fin n)) * orbitCount n r =
      ∑ σ : Equiv.Perm (Fin n), ((admissible n r).filter fun S => σ • S = S).card at hBurn
    rw [Fintype.card_perm, Fintype.card_fin] at hBurn
    calc
      _ = ((n.factorial * orbitCount n r : ℕ) : ℤ) := by norm_cast
      _ = ((∑ σ : Equiv.Perm (Fin n), ((admissible n r).filter fun S => σ • S = S).card : ℕ) : ℤ) :=
        congrArg (fun x : ℕ => (x : ℤ)) hBurn
      _ = _ := by
        push_cast
        exact Finset.sum_congr rfl fun σ _ => fixedFormula hr.le σ

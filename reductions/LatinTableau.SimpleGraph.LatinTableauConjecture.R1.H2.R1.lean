import OMAReductions.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1

/-!
Reduction LatinTableau.SimpleGraph.LatinTableauConjecture.R1.H2.R1:
structural decomposition of the non-rectangular Latin Tableau Conjecture by the first
missing antidiagonal index `delta_1(mu) = min { i + j | (i, j) not in mu }` and staircases.

Unconditionally proved inside this reduction:
1. `corner_indepNumK_le` (Chow-Tiefenbruck corner upper bound for `indepNumK`).
2. `cdsColorable_transpose` (transpose invariance of `CDSColorable`).
3. `cdsColorable_staircase` (all staircases `c.1 + c.2 < n` via antidiagonal colouring).
4. `cdsColorable_of_delta1_le_three` (all Young diagrams omitting a cell of antidiagonal 3:
   at most 3 rows, at most 3 columns, hooks, fat hooks omitting `(2, 1)` and their transposes,
   including the exceptional diagram `(3, 2, 2)`).

Remaining open frontiers:
- `H1`: non-rectangular, non-staircase diagrams with `delta_1(mu) = 4`
  (containing antidiagonal 3 and omitting at least one cell of antidiagonal 4).
- `H2`: non-rectangular, non-staircase diagrams with `delta_1(mu) >= 5`
  (containing all cells of antidiagonal 4).
-/

namespace OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R1

open SimpleGraph BigOperators

lemma ydGraph_adj_iff (μ : YoungDiagram) (x y : μ.Cell) :
    μ.toSimpleGraph.Adj x y ↔ x ≠ y ∧ (x.val.1 = y.val.1 ∨ x.val.2 = y.val.2) := by
  change (x ≠ y ∧ ((x.val.1 = y.val.1 ∨ x.val.2 = y.val.2) ∨
    (y.val.1 = x.val.1 ∨ y.val.2 = x.val.2))) ↔ _
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, h⟩
    · exact ⟨hne, h.imp Eq.symm Eq.symm⟩
  · rintro ⟨hne, h⟩
    exact ⟨hne, Or.inl h⟩

lemma indepNumK_bddAbove {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    BddAbove {n | ∃ f : Fin k → Set V, (∀ i, G.IsIndepSet (f i)) ∧ (⋃ i, f i).ncard = n} := by
  classical
  refine ⟨Fintype.card V, ?_⟩
  rintro n ⟨f, _, rfl⟩
  rw [Set.ncard_eq_toFinset_card']
  exact Finset.card_le_univ _

lemma ncard_iUnion_fin_eq_sum {V : Type*} [Fintype V] {k : ℕ} (f : Fin k → Set V)
    (hdisj : Pairwise fun i j => Disjoint (f i) (f j)) :
    (⋃ i, f i).ncard = ∑ i : Fin k, (f i).ncard := by
  classical
  have h1 : (⋃ i, f i).toFinset = Finset.univ.biUnion (fun i : Fin k => (f i).toFinset) := by
    ext x
    simp
  rw [Set.ncard_eq_toFinset_card', h1, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Set.ncard_eq_toFinset_card']
  · intro i _ j _ hij
    exact Set.disjoint_toFinset.mpr (hdisj hij)

lemma ncard_iUnion_fin_le_sum {V : Type*} [Fintype V] {k : ℕ} (f : Fin k → Set V) :
    (⋃ i, f i).ncard ≤ ∑ i : Fin k, (f i).ncard := by
  classical
  have h1 : (⋃ i, f i).toFinset = Finset.univ.biUnion (fun i : Fin k => (f i).toFinset) := by
    ext x
    simp
  rw [Set.ncard_eq_toFinset_card', h1]
  refine (Finset.card_biUnion_le).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Set.ncard_eq_toFinset_card']

lemma sum_colorClass_le_indepNumK {V : Type*} [Fintype V] {G : SimpleGraph V}
    (C : G.Coloring ℕ) (k : ℕ) :
    ∑ i < k, (C.colorClass i).ncard ≤ indepNumK G k := by
  rw [Nat.Iio_eq_range]
  apply le_csSup (indepNumK_bddAbove G k)
  refine ⟨fun i => C.colorClass i.val, fun i => C.isIndepSet_colorClass _, ?_⟩
  rw [ncard_iUnion_fin_eq_sum]
  · exact Fin.sum_univ_eq_sum_range (fun i => (C.colorClass i).ncard) k
  · intro i j hij
    refine Set.disjoint_left.mpr fun x hx hy => hij (Fin.ext (hx.symm.trans hy))

lemma cdsColorable_of_coloring_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (C : G.Coloring ℕ)
    (h : ∀ k : ℕ, indepNumK G k ≤ ∑ i < k, (C.colorClass i).ncard) :
    G.CDSColorable :=
  ⟨C, fun k => le_antisymm (sum_colorClass_le_indepNumK C k) (h k)⟩

lemma indepSet_corner_le (μ : YoungDiagram) (i j : ℕ) (A : Set μ.Cell)
    (hA : μ.toSimpleGraph.IsIndepSet A) :
    A.ncard ≤ i + j + (A ∩ {x : μ.Cell | i ≤ x.val.1 ∧ j ≤ x.val.2}).ncard := by
  classical
  let R : Set μ.Cell := A ∩ {x | x.val.1 < i}
  let C : Set μ.Cell := A ∩ {x | x.val.2 < j}
  let M : Set μ.Cell := A ∩ {x | i ≤ x.val.1 ∧ j ≤ x.val.2}
  have hsub : A ⊆ R ∪ C ∪ M := by
    intro x hx
    by_cases h1 : x.val.1 < i
    · exact Or.inl (Or.inl ⟨hx, h1⟩)
    · by_cases h2 : x.val.2 < j
      · exact Or.inl (Or.inr ⟨hx, h2⟩)
      · exact Or.inr ⟨hx, Nat.le_of_not_lt h1, Nat.le_of_not_lt h2⟩
  have hR : R.ncard ≤ i := by
    have hinj : Set.InjOn (fun x : μ.Cell => x.val.1) R := by
      intro x hx y hy hxy
      by_contra hne
      exact hA hx.1 hy.1 hne ((ydGraph_adj_iff μ x y).mpr ⟨hne, Or.inl hxy⟩)
    have hmap : Set.MapsTo (fun x : μ.Cell => x.val.1) R (↑(Finset.range i) : Set ℕ) := by
      intro x hx; exact Finset.mem_coe.mpr (Finset.mem_range.mpr hx.2)
    have := Set.ncard_le_ncard_of_injOn (fun x : μ.Cell => x.val.1) hmap hinj (Set.toFinite _)
    rwa [Set.ncard_coe_finset, Finset.card_range] at this
  have hC : C.ncard ≤ j := by
    have hinj : Set.InjOn (fun x : μ.Cell => x.val.2) C := by
      intro x hx y hy hxy
      by_contra hne
      exact hA hx.1 hy.1 hne ((ydGraph_adj_iff μ x y).mpr ⟨hne, Or.inr hxy⟩)
    have hmap : Set.MapsTo (fun x : μ.Cell => x.val.2) C (↑(Finset.range j) : Set ℕ) := by
      intro x hx; exact Finset.mem_coe.mpr (Finset.mem_range.mpr hx.2)
    have := Set.ncard_le_ncard_of_injOn (fun x : μ.Cell => x.val.2) hmap hinj (Set.toFinite _)
    rwa [Set.ncard_coe_finset, Finset.card_range] at this
  have h1 : A.ncard ≤ (R ∪ C ∪ M).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h2 : (R ∪ C ∪ M).ncard ≤ (R ∪ C).ncard + M.ncard := Set.ncard_union_le _ _
  have h3 : (R ∪ C).ncard ≤ R.ncard + C.ncard := Set.ncard_union_le _ _
  change A.ncard ≤ i + j + M.ncard
  omega

lemma corner_indepNumK_le (μ : YoungDiagram) (i j k : ℕ) :
    indepNumK μ.toSimpleGraph k ≤
      k * (i + j) + (μ.cells.filter fun c => i ≤ c.1 ∧ j ≤ c.2).card := by
  classical
  apply csSup_le
  · exact ⟨0, fun _ => ∅, by simp⟩
  rintro n ⟨f, hf, rfl⟩
  let M : Set μ.Cell := {x : μ.Cell | i ≤ x.val.1 ∧ j ≤ x.val.2}
  have hsplit : (⋃ t : Fin k, f t) ⊆ (⋃ t : Fin k, (f t \ M)) ∪ M := by
    intro x hx
    by_cases hxM : x ∈ M
    · exact Or.inr hxM
    · rcases Set.mem_iUnion.mp hx with ⟨t, hxt⟩
      exact Or.inl (Set.mem_iUnion.mpr ⟨t, hxt, hxM⟩)
  have hU1 : (⋃ t : Fin k, f t).ncard ≤ (⋃ t : Fin k, (f t \ M)).ncard + M.ncard :=
    (Set.ncard_le_ncard hsplit (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  have hU2 : (⋃ t : Fin k, (f t \ M)).ncard ≤ ∑ t : Fin k, (f t \ M).ncard :=
    ncard_iUnion_fin_le_sum _
  have hEach : ∀ t : Fin k, (f t \ M).ncard ≤ i + j := by
    intro t
    have hind : μ.toSimpleGraph.IsIndepSet (f t \ M) := fun x hx y hy hne => hf t hx.1 hy.1 hne
    have hdiff := indepSet_corner_le μ i j (f t \ M) hind
    have hemp : (f t \ M) ∩ M = ∅ := Set.sdiff_inter_self
    simpa [M, hemp] using hdiff
  have hSum : (∑ t : Fin k, (f t \ M).ncard) ≤ k * (i + j) := by
    calc (∑ t : Fin k, (f t \ M).ncard) ≤ ∑ _t : Fin k, (i + j) :=
          Finset.sum_le_sum fun t _ => hEach t
      _ = k * (i + j) := by simp
  have hMcard : M.ncard = (μ.cells.filter fun c => i ≤ c.1 ∧ j ≤ c.2).card := by
    rw [Set.ncard_eq_toFinset_card']
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      simp only [Set.mem_toFinset, M, Set.mem_ofPred_eq] at hx
      exact Finset.mem_filter.mpr ⟨x.2, hx⟩
    · intro x _ y _ hxy
      exact Subtype.ext hxy
    · intro c hc
      rcases Finset.mem_filter.mp hc with ⟨hc1, hc2⟩
      exact ⟨⟨c, hc1⟩, by simp [M, hc2], rfl⟩
  omega

lemma cdsColorable_of_equiv {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (e : V ≃ W) (hAdj : ∀ x y, G.Adj x y ↔ H.Adj (e x) (e y))
    (hH : H.CDSColorable) : G.CDSColorable := by
  classical
  rcases hH with ⟨C, hC⟩
  let C' : G.Coloring ℕ := Coloring.mk (fun x => C (e x)) (fun hxy => C.valid ((hAdj _ _).mp hxy))
  refine ⟨C', fun k => ?_⟩
  have hcls : ∀ i : ℕ, (C'.colorClass i).ncard = (C.colorClass i).ncard := by
    intro i
    have himg : e '' (C'.colorClass i) = C.colorClass i := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hy
        refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
        change C (e (e.symm y)) = i
        rw [e.apply_symm_apply]
        exact hy
    rw [← himg, Set.ncard_image_of_injective _ e.injective]
  have hind : indepNumK G k = indepNumK H k := by
    unfold indepNumK
    congr 1
    ext n
    constructor
    · rintro ⟨f, hf, rfl⟩
      refine ⟨fun i => e '' f i, fun i => ?_, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
        exact fun hadj => hf i hx hy (fun h => hne (congrArg e h)) ((hAdj x y).mpr hadj)
      · rw [← Set.image_iUnion, Set.ncard_image_of_injective _ e.injective]
    · rintro ⟨f, hf, rfl⟩
      refine ⟨fun i => e.symm '' f i, fun i => ?_, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
        exact fun hadj => hf i hx hy (fun h => hne (congrArg e.symm h))
          (by simpa using (hAdj (e.symm x) (e.symm y)).mp hadj)
      · rw [← Set.image_iUnion, Set.ncard_image_of_injective _ e.symm.injective]
  rw [hind, ← hC k]
  exact Finset.sum_congr rfl fun i _ => hcls i

lemma cdsColorable_transpose (μ : YoungDiagram)
    (h : μ.transpose.toSimpleGraph.CDSColorable) : μ.toSimpleGraph.CDSColorable := by
  let e : μ.Cell ≃ μ.transpose.Cell :=
    { toFun := fun x => ⟨(x.val.2, x.val.1), YoungDiagram.mem_transpose.mpr x.2⟩
      invFun := fun y => ⟨(y.val.2, y.val.1), YoungDiagram.mem_transpose.mp y.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  refine cdsColorable_of_equiv e (fun x y => ?_) h
  rw [ydGraph_adj_iff, ydGraph_adj_iff]
  constructor
  · rintro ⟨hne, h1 | h2⟩
    · exact ⟨fun h => hne (e.injective h), Or.inr h1⟩
    · exact ⟨fun h => hne (e.injective h), Or.inl h2⟩
  · rintro ⟨hne, h1 | h2⟩
    · exact ⟨fun h => hne (congrArg e h), Or.inr h1⟩
    · exact ⟨fun h => hne (congrArg e h), Or.inl h2⟩

lemma sum_colorClass_eq_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (C : G.Coloring ℕ) (M : ℕ) (hM : ∀ x, C x < M) :
    ∑ t ∈ Finset.range M, (C.colorClass t).ncard = Fintype.card V := by
  classical
  have hbi : (Finset.univ : Finset V) =
      (Finset.range M).biUnion (fun t => (C.colorClass t).toFinset) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Set.mem_toFinset, true_iff]
    exact ⟨C x, hM x, rfl⟩
  rw [← Finset.card_univ, hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [Set.ncard_eq_toFinset_card']
  · intro t1 _ t2 _ hne
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    rw [Set.mem_toFinset] at hx1 hx2
    exact hne (hx1.symm.trans hx2)

lemma cdsColorable_staircase (μ : YoungDiagram) (n : ℕ)
    (hμ : ∀ c : ℕ × ℕ, c ∈ μ ↔ c.1 + c.2 < n) : μ.toSimpleGraph.CDSColorable := by
  classical
  let C : μ.toSimpleGraph.Coloring ℕ :=
    Coloring.mk (fun x => n - 1 - (x.val.1 + x.val.2)) (by
      intro x y hxy hcol
      rcases (ydGraph_adj_iff μ x y).mp hxy with ⟨hne, h1 | h2⟩
      · have hx : x.val.1 + x.val.2 < n := (hμ x.val).mp x.2
        have hy : y.val.1 + y.val.2 < n := (hμ y.val).mp y.2
        exact hne (Subtype.ext (Prod.ext h1 (by omega)))
      · have hx : x.val.1 + x.val.2 < n := (hμ x.val).mp x.2
        have hy : y.val.1 + y.val.2 < n := (hμ y.val).mp y.2
        exact hne (Subtype.ext (Prod.ext (by omega) h2)))
  refine cdsColorable_of_coloring_le C (fun k => ?_)
  have hcls : ∀ t < n, (C.colorClass t).ncard = n - t := by
    intro t ht
    rw [Set.ncard_eq_toFinset_card', ← Finset.card_range (n - t)]
    refine Finset.card_bij (fun (x : μ.Cell) _ => x.val.1) ?_ ?_ ?_
    · intro x hx
      rw [Set.mem_toFinset] at hx
      change n - 1 - (x.val.1 + x.val.2) = t at hx
      have hlt : x.val.1 + x.val.2 < n := (hμ x.val).mp x.2
      exact Finset.mem_range.mpr (by omega)
    · intro x hx y hy hxy
      rw [Set.mem_toFinset] at hx hy
      change n - 1 - (x.val.1 + x.val.2) = t at hx
      change n - 1 - (y.val.1 + y.val.2) = t at hy
      have hxl : x.val.1 + x.val.2 < n := (hμ x.val).mp x.2
      have hyl : y.val.1 + y.val.2 < n := (hμ y.val).mp y.2
      exact Subtype.ext (Prod.ext hxy (by omega))
    · intro r hr
      have hr' : r < n - t := Finset.mem_range.mp hr
      have hmem : (r, n - 1 - t - r) ∈ μ := (hμ _).mpr (by omega)
      refine ⟨⟨(r, n - 1 - t - r), hmem⟩, ?_, rfl⟩
      rw [Set.mem_toFinset]
      change n - 1 - (r + (n - 1 - t - r)) = t
      omega
  have hsum_range : ∀ m ≤ n, ∑ t ∈ Finset.range m, (C.colorClass t).ncard =
      ∑ t ∈ Finset.range m, (n - t) := fun m hm =>
    Finset.sum_congr rfl fun t ht => hcls t (lt_of_lt_of_le (Finset.mem_range.mp ht) hm)
  by_cases hk : k ≤ n
  · have hcor := corner_indepNumK_le μ (n - k) 0 k
    have hfilt : (μ.cells.filter fun c => n - k ≤ c.1 ∧ 0 ≤ c.2).card =
        ∑ t ∈ Finset.range k, (k - t) := by
      have heq : (μ.cells.filter fun c => n - k ≤ c.1 ∧ 0 ≤ c.2) =
          (Finset.range k).biUnion (fun t => (Finset.range (k - t)).image (fun j => (n - k + t, j))) := by
        ext ⟨r, c⟩
        simp only [Finset.mem_filter, YoungDiagram.mem_cells, hμ, Finset.mem_biUnion,
          Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨hlt, hr, _⟩
          exact ⟨r - (n - k), by omega, c, by omega, by omega, rfl⟩
        · rintro ⟨t, ht, j, hj, rfl, rfl⟩
          exact ⟨by omega, by omega, Nat.zero_le _⟩
      rw [heq, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_range]
      · intro t1 _ t2 _ hne
        refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
        rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨_, _, h2⟩
        exact hne (by have := (Prod.mk.inj h2).1; omega)
    rw [Nat.Iio_eq_range, hsum_range k hk]
    have harith : k * (n - k + 0) + ∑ t ∈ Finset.range k, (k - t) = ∑ t ∈ Finset.range k, (n - t) := by
      have h1 : k * (n - k + 0) = ∑ _t ∈ Finset.range k, (n - k) := by simp
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      have := Finset.mem_range.mp ht
      omega
    omega
  · have hcor := corner_indepNumK_le μ 0 0 k
    have hfilt : (μ.cells.filter fun c => 0 ≤ c.1 ∧ 0 ≤ c.2).card = Fintype.card μ.Cell := by
      have hall : (μ.cells.filter fun c => 0 ≤ c.1 ∧ 0 ≤ c.2) = μ.cells := by ext c; simp
      rw [hall, Fintype.card_coe]
    have htot := sum_colorClass_eq_card C n (fun x => by
      change n - 1 - (x.val.1 + x.val.2) < n
      have := (hμ x.val).mp x.2; omega)
    have hmono : ∑ t ∈ Finset.range n, (C.colorClass t).ncard ≤ ∑ t ∈ Finset.range k, (C.colorClass t).ncard :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    rw [Nat.Iio_eq_range]
    omega

lemma one_le_ncard_of_mem {V : Type*} [Fintype V] {S : Set V} {x : V} (hx : x ∈ S) :
    1 ≤ S.ncard := by
  have h : ({x} : Set V) ⊆ S := Set.singleton_subset_iff.mpr hx
  simpa using Set.ncard_le_ncard h (Set.toFinite S)

lemma two_le_ncard_of_mem {V : Type*} [Fintype V] {S : Set V} {x y : V}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) : 2 ≤ S.ncard := by
  have h : ({x, y} : Set V) ⊆ S := by
    intro z hz
    rcases hz with rfl | rfl <;> assumption
  have hc : ({x, y} : Set V).ncard = 2 := Set.ncard_pair hxy
  exact hc ▸ Set.ncard_le_ncard h (Set.toFinite S)

lemma three_le_ncard_of_mem {V : Type*} [Fintype V] {S : Set V} {x y z : V}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    3 ≤ S.ncard := by
  have h : ({x, y, z} : Set V) ⊆ S := by
    intro w hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have hnot : x ∉ ({y, z} : Set V) := by
    rintro (rfl | rfl)
    · exact hxy rfl
    · exact hxz rfl
  have hc : ({x, y, z} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem hnot (Set.toFinite _), Set.ncard_pair hyz]
  exact hc ▸ Set.ncard_le_ncard h (Set.toFinite S)

lemma cdsColorable_of_three_tier (μ : YoungDiagram) (C : μ.toSimpleGraph.Coloring ℕ)
    (t3 t2 M : ℕ)
    (h3 : ∀ t < t3, 3 ≤ (C.colorClass t).ncard)
    (h2 : ∀ t, t3 ≤ t → t < t3 + t2 → 2 ≤ (C.colorClass t).ncard)
    (h1 : ∀ t, t3 + t2 ≤ t → t < M → 1 ≤ (C.colorClass t).ncard)
    (hlt : ∀ x : μ.Cell, C x < M)
    (hb3 : ∀ k : ℕ, indepNumK μ.toSimpleGraph k ≤ 3 * k)
    (hb2 : ∀ k : ℕ, indepNumK μ.toSimpleGraph k ≤ 2 * k + t3)
    (hb1 : ∀ k : ℕ, indepNumK μ.toSimpleGraph k ≤ k + 2 * t3 + t2) :
    μ.toSimpleGraph.CDSColorable := by
  refine cdsColorable_of_coloring_le C (fun k => ?_)
  rw [Nat.Iio_eq_range]
  by_cases hk1 : k ≤ t3
  · have hs : 3 * k ≤ ∑ t ∈ Finset.range k, (C.colorClass t).ncard := by
      calc 3 * k = ∑ _t ∈ Finset.range k, 3 := by simp [mul_comm]
        _ ≤ ∑ t ∈ Finset.range k, (C.colorClass t).ncard :=
            Finset.sum_le_sum fun t ht => h3 t (lt_of_lt_of_le (Finset.mem_range.mp ht) hk1)
    exact (hb3 k).trans hs
  · by_cases hk2 : k ≤ t3 + t2
    · have hsplit : ∑ t ∈ Finset.range k, (C.colorClass t).ncard =
          (∑ t ∈ Finset.range t3, (C.colorClass t).ncard) +
          (∑ t ∈ Finset.Ico t3 k, (C.colorClass t).ncard) :=
        (Finset.sum_range_add_sum_Ico (fun t => (C.colorClass t).ncard) (by omega : t3 ≤ k)).symm
      have hs1 : 3 * t3 ≤ ∑ t ∈ Finset.range t3, (C.colorClass t).ncard := by
        calc 3 * t3 = ∑ _t ∈ Finset.range t3, 3 := by simp [mul_comm]
          _ ≤ _ := Finset.sum_le_sum fun t ht => h3 t (Finset.mem_range.mp ht)
      have hs2 : 2 * (k - t3) ≤ ∑ t ∈ Finset.Ico t3 k, (C.colorClass t).ncard := by
        calc 2 * (k - t3) = ∑ _t ∈ Finset.Ico t3 k, 2 := by simp [mul_comm]
          _ ≤ _ := Finset.sum_le_sum fun t ht => by
            rcases Finset.mem_Ico.mp ht with ⟨hlo, hhi⟩
            exact h2 t hlo (lt_of_lt_of_le hhi hk2)
      have hb := hb2 k
      omega
    · by_cases hk3 : k ≤ M
      · have hsplit1 : ∑ t ∈ Finset.range k, (C.colorClass t).ncard =
            (∑ t ∈ Finset.range (t3 + t2), (C.colorClass t).ncard) +
            (∑ t ∈ Finset.Ico (t3 + t2) k, (C.colorClass t).ncard) :=
          (Finset.sum_range_add_sum_Ico (fun t => (C.colorClass t).ncard) (by omega : t3 + t2 ≤ k)).symm
        have hsplit0 : ∑ t ∈ Finset.range (t3 + t2), (C.colorClass t).ncard =
            (∑ t ∈ Finset.range t3, (C.colorClass t).ncard) +
            (∑ t ∈ Finset.Ico t3 (t3 + t2), (C.colorClass t).ncard) :=
          (Finset.sum_range_add_sum_Ico (fun t => (C.colorClass t).ncard) (by omega : t3 ≤ t3 + t2)).symm
        have hs1 : 3 * t3 ≤ ∑ t ∈ Finset.range t3, (C.colorClass t).ncard := by
          calc 3 * t3 = ∑ _t ∈ Finset.range t3, 3 := by simp [mul_comm]
            _ ≤ _ := Finset.sum_le_sum fun t ht => h3 t (Finset.mem_range.mp ht)
        have hs2 : 2 * t2 ≤ ∑ t ∈ Finset.Ico t3 (t3 + t2), (C.colorClass t).ncard := by
          calc 2 * t2 = ∑ _t ∈ Finset.Ico t3 (t3 + t2), 2 := by simp [mul_comm]
            _ ≤ _ := Finset.sum_le_sum fun t ht => by
              rcases Finset.mem_Ico.mp ht with ⟨hlo, hhi⟩
              exact h2 t hlo hhi
        have hs3 : (k - (t3 + t2)) ≤ ∑ t ∈ Finset.Ico (t3 + t2) k, (C.colorClass t).ncard := by
          calc k - (t3 + t2) = ∑ _t ∈ Finset.Ico (t3 + t2) k, 1 := by simp
            _ ≤ _ := Finset.sum_le_sum fun t ht => by
              rcases Finset.mem_Ico.mp ht with ⟨hlo, hhi⟩
              exact h1 t hlo (lt_of_lt_of_le hhi hk3)
        have hb := hb1 k
        omega
      · have hcor := corner_indepNumK_le μ 0 0 k
        have hfilt : (μ.cells.filter fun c => 0 ≤ c.1 ∧ 0 ≤ c.2).card = Fintype.card μ.Cell := by
          have hall : (μ.cells.filter fun c => 0 ≤ c.1 ∧ 0 ≤ c.2) = μ.cells := by ext c; simp
          rw [hall, Fintype.card_coe]
        have htot := sum_colorClass_eq_card C M hlt
        have hmono := Finset.sum_le_sum_of_subset (f := fun t => (C.colorClass t).ncard)
          (Finset.range_mono (by omega : M ≤ k))
        omega

lemma filter_row_eq_card (μ : YoungDiagram) (r : ℕ) :
    (μ.cells.filter fun c => c.1 = r).card = μ.rowLen r := by
  have heq : (μ.cells.filter fun c => c.1 = r) =
      (Finset.range (μ.rowLen r)).image (fun j => (r, j)) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, YoungDiagram.mem_cells, Finset.mem_image, Finset.mem_range,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hmem, rfl⟩
      exact ⟨j, YoungDiagram.mem_iff_lt_rowLen.mp hmem, rfl, rfl⟩
    · rintro ⟨j', hj', rfl, rfl⟩
      exact ⟨YoungDiagram.mem_iff_lt_rowLen.mpr hj', rfl⟩
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_range]

lemma lt_rowLen_of_eq {μ : YoungDiagram} {c : ℕ × ℕ} {r : ℕ}
    (hc : c ∈ μ) (hr : c.1 = r) : c.2 < μ.rowLen r := by
  have h := YoungDiagram.mem_iff_lt_rowLen.mp hc
  rwa [hr] at h

lemma lt_rowLen_zero {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ) : c.2 < μ.rowLen 0 :=
  (YoungDiagram.mem_iff_lt_rowLen.mp hc).trans_le (μ.rowLen_anti 0 c.1 (Nat.zero_le _))

lemma cdsColorable_of_rows_le_one (μ : YoungDiagram)
    (hμ : ∀ c : ℕ × ℕ, c ∈ μ → c.1 < 1) : μ.toSimpleGraph.CDSColorable := by
  let a := μ.rowLen 0
  let C : μ.toSimpleGraph.Coloring ℕ := Coloring.mk (fun x => x.val.2) (by
    intro x y hxy hcol
    rcases (ydGraph_adj_iff μ x y).mp hxy with ⟨hne, _⟩
    have hx := hμ x.val x.2
    have hy := hμ y.val y.2
    exact hne (Subtype.ext (Prod.ext (by omega) hcol)))
  refine cdsColorable_of_three_tier μ C 0 0 a
    (fun t ht => by omega) (fun t h1 h2 => by omega)
    (fun t _ ht => by
      have hmem : (0, t) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr ht
      exact one_le_ncard_of_mem (x := ⟨(0, t), hmem⟩) rfl)
    (fun x => lt_rowLen_of_eq x.2 (by have := hμ x.val x.2; omega))
    (fun k => by
      have hc := corner_indepNumK_le μ 1 0 k
      have hemp : (μ.cells.filter fun c => 1 ≤ c.1 ∧ 0 ≤ c.2) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro c hc1 ⟨hc2, _⟩; exact absurd (hμ c hc1) (by omega)
      rw [hemp, Finset.card_empty] at hc; omega)
    (fun k => by
      have hc := corner_indepNumK_le μ 1 0 k
      have hemp : (μ.cells.filter fun c => 1 ≤ c.1 ∧ 0 ≤ c.2) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro c hc1 ⟨hc2, _⟩; exact absurd (hμ c hc1) (by omega)
      rw [hemp, Finset.card_empty] at hc; omega)
    (fun k => by
      have hc := corner_indepNumK_le μ 1 0 k
      have hemp : (μ.cells.filter fun c => 1 ≤ c.1 ∧ 0 ≤ c.2) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro c hc1 ⟨hc2, _⟩; exact absurd (hμ c hc1) (by omega)
      rw [hemp, Finset.card_empty] at hc; omega)

lemma cdsColorable_of_rows_le_two (μ : YoungDiagram)
    (hμ : ∀ c : ℕ × ℕ, c ∈ μ → c.1 < 2) : μ.toSimpleGraph.CDSColorable := by
  let a := μ.rowLen 0
  let b := μ.rowLen 1
  have hba : b ≤ a := μ.rowLen_anti 0 1 (by omega)
  by_cases hb0 : b = 0
  · refine cdsColorable_of_rows_le_one μ (fun c hc => ?_)
    have h1 := hμ c hc
    by_contra h0
    have hlt := lt_rowLen_of_eq hc (by omega : c.1 = 1)
    omega
  by_cases ha1 : a ≤ 1
  · let C : μ.toSimpleGraph.Coloring ℕ := Coloring.mk (fun x => x.val.1) (by
      intro x y hxy hcol
      rcases (ydGraph_adj_iff μ x y).mp hxy with ⟨hne, _⟩
      have hx2 : x.val.2 < a := lt_rowLen_zero x.2
      have hy2 : y.val.2 < a := lt_rowLen_zero y.2
      exact hne (Subtype.ext (Prod.ext hcol (by omega))))
    have hcol1 : ∀ k, indepNumK μ.toSimpleGraph k ≤ k := fun k => by
      have hc := corner_indepNumK_le μ 0 1 k
      have hemp : (μ.cells.filter fun c => 0 ≤ c.1 ∧ 1 ≤ c.2) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro c hc1 ⟨_, hc2⟩
        have := lt_rowLen_zero hc1; omega
      rw [hemp, Finset.card_empty] at hc; omega
    refine cdsColorable_of_three_tier μ C 0 0 2
      (fun t ht => by omega) (fun t h1 h2 => by omega)
      (fun t _ ht => by
        have hmem : (t, 0) ∈ μ := by
          have : t = 0 ∨ t = 1 := by omega
          rcases this with rfl | rfl <;> exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
        exact one_le_ncard_of_mem (x := ⟨(t, 0), hmem⟩) rfl)
      (fun x => hμ x.val x.2)
      (fun k => by have := hcol1 k; omega)
      (fun k => by have := hcol1 k; omega)
      (fun k => by have := hcol1 k; omega)
  let colFn : ℕ × ℕ → ℕ := fun c =>
    if b = 1 then
      if c.1 = 0 then (if c.2 = 0 then 1 else if c.2 = 1 then 0 else c.2) else 0
    else
      if c.1 = 0 then c.2 else (c.2 + 1) % b
  let C : μ.toSimpleGraph.Coloring ℕ := Coloring.mk (fun x => colFn x.val) (by
    intro x y hxy hcol
    rcases (ydGraph_adj_iff μ x y).mp hxy with ⟨hne, hrow | hcolEq⟩
    · have hx1 := hμ x.val x.2
      have hy1 := hμ y.val y.2
      by_cases hb1 : b = 1
      · have hx2 : x.val.1 = 1 → x.val.2 < 1 := fun h => by
          have := lt_rowLen_of_eq x.2 h; omega
        have hy2 : y.val.1 = 1 → y.val.2 < 1 := fun h => by
          have := lt_rowLen_of_eq y.2 h; omega
        simp only [colFn, hb1, ↓reduceIte] at hcol
        split_ifs at hcol <;> exact hne (Subtype.ext (Prod.ext hrow (by omega)))
      · simp only [colFn, hb1, ↓reduceIte] at hcol
        by_cases hx0 : x.val.1 = 0
        · simp only [hx0, ↓reduceIte, hrow ▸ hx0] at hcol
          exact hne (Subtype.ext (Prod.ext hrow hcol))
        · have hx1' : x.val.1 = 1 := by omega
          have hy1' : y.val.1 = 1 := by omega
          have hxb : x.val.2 < b := lt_rowLen_of_eq x.2 hx1'
          have hyb : y.val.2 < b := lt_rowLen_of_eq y.2 hy1'
          simp only [hx0, ↓reduceIte, hrow ▸ hx0] at hcol
          have hmod : x.val.2 = y.val.2 := by
            by_cases h1 : x.val.2 + 1 < b <;> by_cases h2 : y.val.2 + 1 < b
            · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hcol; omega
            · have hy_eq : y.val.2 + 1 = b := by omega
              rw [Nat.mod_eq_of_lt h1, hy_eq, Nat.mod_self] at hcol; omega
            · have hx_eq : x.val.2 + 1 = b := by omega
              rw [hx_eq, Nat.mod_self, Nat.mod_eq_of_lt h2] at hcol; omega
            · omega
          exact hne (Subtype.ext (Prod.ext hrow hmod))
    · have hx1 := hμ x.val x.2
      have hy1 := hμ y.val y.2
      have hne1 : x.val.1 ≠ y.val.1 := fun h => hne (Subtype.ext (Prod.ext h hcolEq))
      by_cases hb1 : b = 1
      · have hx2 : x.val.1 = 1 → x.val.2 = 0 := fun h => by
          have := lt_rowLen_of_eq x.2 h; omega
        have hy2 : y.val.1 = 1 → y.val.2 = 0 := fun h => by
          have := lt_rowLen_of_eq y.2 h; omega
        simp only [colFn, hb1, ↓reduceIte] at hcol
        split_ifs at hcol <;> omega
      · simp only [colFn, hb1, ↓reduceIte] at hcol
        have hbmod : ∀ j < b, (j + 1) % b ≠ j := fun j hj => by
          by_cases h : j + 1 < b
          · rw [Nat.mod_eq_of_lt h]; omega
          · have : j + 1 = b := by omega
            rw [this, Nat.mod_self]; omega
        by_cases hx0 : x.val.1 = 0
        · have hy1' : y.val.1 = 1 := by omega
          have hyb : y.val.2 < b := lt_rowLen_of_eq y.2 hy1'
          simp only [hx0, ↓reduceIte, hy1', Nat.one_ne_zero] at hcol
          exact hbmod y.val.2 hyb (hcol.symm.trans hcolEq)
        · have hx1' : x.val.1 = 1 := by omega
          have hy0 : y.val.1 = 0 := by omega
          have hxb : x.val.2 < b := lt_rowLen_of_eq x.2 hx1'
          simp only [hx0, hy0, ↓reduceIte] at hcol
          exact hbmod x.val.2 hxb (hcol.trans hcolEq.symm))
  refine cdsColorable_of_three_tier μ C 0 b a
    (fun t ht => by omega)
    (fun t _ ht => by
      by_cases hb1 : b = 1
      · have ht0 : t = 0 := by omega
        subst ht0
        have hm1 : (0, 1) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
        have hm2 : (1, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
        refine two_le_ncard_of_mem (x := ⟨(0, 1), hm1⟩) (y := ⟨(1, 0), hm2⟩) ?_ ?_ (by simp)
        · change colFn (0, 1) = 0; simp [colFn, hb1]
        · change colFn (1, 0) = 0; simp [colFn, hb1]
      · have hm1 : (0, t) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
        let j1 := if t = 0 then b - 1 else t - 1
        have hm2 : (1, j1) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by dsimp [j1]; split_ifs <;> omega)
        refine two_le_ncard_of_mem (x := ⟨(0, t), hm1⟩) (y := ⟨(1, j1), hm2⟩) ?_ ?_ (by simp)
        · change colFn (0, t) = t; simp [colFn, hb1]
        · change colFn (1, j1) = t
          simp only [colFn, hb1, ↓reduceIte, Nat.one_ne_zero]
          dsimp [j1]
          split_ifs with h0
          · subst h0; rw [show b - 1 + 1 = b by omega, Nat.mod_self]
          · rw [show t - 1 + 1 = t by omega, Nat.mod_eq_of_lt (by omega)])
    (fun t hlo hhi => by
      by_cases hb1 : b = 1
      · by_cases ht1 : t = 1
        · subst ht1
          have hm : (0, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
          exact one_le_ncard_of_mem (x := ⟨(0, 0), hm⟩) (by change colFn (0, 0) = 1; simp [colFn, hb1])
        · have hm : (0, t) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr hhi
          exact one_le_ncard_of_mem (x := ⟨(0, t), hm⟩) (by
            change colFn (0, t) = t; simp only [colFn, hb1, ↓reduceIte]; split_ifs <;> omega)
      · have hm : (0, t) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr hhi
        exact one_le_ncard_of_mem (x := ⟨(0, t), hm⟩) (by change colFn (0, t) = t; simp [colFn, hb1]))
    (fun x => by
      change colFn x.val < a
      have hx1 := hμ x.val x.2
      by_cases hb1 : b = 1
      · simp only [colFn, hb1, ↓reduceIte]
        split_ifs with h0 h1 h2
        · omega
        · omega
        · exact lt_rowLen_of_eq x.2 h0
        · omega
      · simp only [colFn, hb1, ↓reduceIte]
        split_ifs with h0
        · exact lt_rowLen_of_eq x.2 h0
        · exact (Nat.mod_lt _ (by omega)).trans_le hba)
    (fun k => by
      have hc := corner_indepNumK_le μ 2 0 k
      have hemp : (μ.cells.filter fun c => 2 ≤ c.1 ∧ 0 ≤ c.2) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro c hc1 ⟨hc2, _⟩; exact absurd (hμ c hc1) (by omega)
      rw [hemp, Finset.card_empty] at hc; omega)
    (fun k => by
      have hc := corner_indepNumK_le μ 2 0 k
      have hemp : (μ.cells.filter fun c => 2 ≤ c.1 ∧ 0 ≤ c.2) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro c hc1 ⟨hc2, _⟩; exact absurd (hμ c hc1) (by omega)
      rw [hemp, Finset.card_empty] at hc; omega)
    (fun k => by
      have hc := corner_indepNumK_le μ 1 0 k
      have hfilt : (μ.cells.filter fun c => 1 ≤ c.1 ∧ 0 ≤ c.2) = (μ.cells.filter fun c => c.1 = 1) := by
        ext c; simp only [Finset.mem_filter, YoungDiagram.mem_cells]; constructor
        · rintro ⟨hm, h1, _⟩; exact ⟨hm, by have := hμ c hm; omega⟩
        · rintro ⟨hm, h1⟩; exact ⟨hm, by omega, Nat.zero_le _⟩
      rw [hfilt, filter_row_eq_card] at hc; omega)

lemma cdsColorable_of_hook (μ : YoungDiagram) (h11 : (1, 1) ∉ μ) :
    μ.toSimpleGraph.CDSColorable := by
  let a := μ.rowLen 0
  let h := μ.colLen 0
  by_cases ha1 : a ≤ 1
  · refine cdsColorable_transpose μ (cdsColorable_of_rows_le_one μ.transpose (fun c hc => ?_))
    have hmc : (c.2, c.1) ∈ μ := YoungDiagram.mem_transpose.mp hc
    have := lt_rowLen_zero hmc
    omega
  by_cases hh1 : h ≤ 1
  · refine cdsColorable_of_rows_le_one μ (fun c hc => ?_)
    have := (YoungDiagram.mem_iff_lt_colLen.mp hc).trans_le (μ.colLen_anti 0 c.2 (Nat.zero_le _))
    omega
  suffices hle : ∀ ν : YoungDiagram, (1, 1) ∉ ν → 2 ≤ ν.colLen 0 → ν.colLen 0 ≤ ν.rowLen 0 →
      ν.toSimpleGraph.CDSColorable by
    by_cases hha : h ≤ a
    · exact hle μ h11 (by omega) hha
    · refine cdsColorable_transpose μ (hle μ.transpose (fun hm => h11 (YoungDiagram.mem_transpose.mp hm)) ?_ ?_)
      · rw [YoungDiagram.colLen_transpose]; omega
      · rw [YoungDiagram.colLen_transpose, YoungDiagram.rowLen_transpose]; omega
  clear h11 a h ha1 hh1 μ
  intro μ h11 hh2 hha
  let a := μ.rowLen 0
  let h := μ.colLen 0
  let s := h - 1
  change 2 ≤ h at hh2
  change h ≤ a at hha
  have hcell : ∀ c ∈ μ, c.1 = 0 ∨ c.2 = 0 := by
    intro c hc
    by_contra hne
    push Not at hne
    exact h11 (μ.isLowerSet (show (1, 1) ≤ c from ⟨by omega, by omega⟩) hc)
  let colFn : ℕ × ℕ → ℕ := fun c =>
    if c.1 = 0 then
      if c.2 = 0 then s else if c.2 ≤ s then c.2 - 1 else c.2
    else
      c.1 - 1
  let C : μ.toSimpleGraph.Coloring ℕ := Coloring.mk (fun x => colFn x.val) (by
    intro x y hxy hcol
    rcases (ydGraph_adj_iff μ x y).mp hxy with ⟨hne, hrow | hcolEq⟩
    · by_cases hx0 : x.val.1 = 0
      · have hy0 : y.val.1 = 0 := by omega
        simp only [colFn, hx0, hy0, ↓reduceIte] at hcol
        split_ifs at hcol <;> exact hne (Subtype.ext (Prod.ext hrow (by omega)))
      · have hx2 : x.val.2 = 0 := (hcell x.val x.2).resolve_left hx0
        have hy2 : y.val.2 = 0 := (hcell y.val y.2).resolve_left (by omega)
        exact hne (Subtype.ext (Prod.ext hrow (by omega)))
    · by_cases hx2 : x.val.2 = 0
      · have hy2 : y.val.2 = 0 := by omega
        have hxlt : x.val.1 < h := YoungDiagram.mem_iff_lt_colLen.mp (by rw [← hx2]; exact x.2)
        have hylt : y.val.1 < h := YoungDiagram.mem_iff_lt_colLen.mp (by rw [← hy2]; exact y.2)
        simp only [colFn, hx2, hy2, ↓reduceIte] at hcol
        split_ifs at hcol <;> exact hne (Subtype.ext (Prod.ext (by omega) hcolEq))
      · have hx1 : x.val.1 = 0 := (hcell x.val x.2).resolve_right hx2
        have hy1 : y.val.1 = 0 := (hcell y.val y.2).resolve_right (by omega)
        exact hne (Subtype.ext (Prod.ext (by omega) hcolEq)))
  refine cdsColorable_of_three_tier μ C 0 s a
    (fun t ht => by omega)
    (fun t _ ht => by
      have ht' : t < h - 1 := by simpa [s] using ht
      have hm1 : (0, t + 1) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by
        have h1 : t + 1 < h := by omega
        exact h1.trans_le hha)
      have hm2 : (t + 1, 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (by
        have h1 : t + 1 < h := by omega
        exact h1)
      refine two_le_ncard_of_mem (x := ⟨(0, t + 1), hm1⟩) (y := ⟨(t + 1, 0), hm2⟩) ?_ ?_ (by simp)
      · change colFn (0, t + 1) = t
        simp only [colFn, show t + 1 ≠ 0 by omega, show t + 1 ≤ s by dsimp [s]; omega, ↓reduceIte]; omega
      · change colFn (t + 1, 0) = t; simp only [colFn, Nat.add_one_ne_zero, ↓reduceIte]; omega)
    (fun t hlo hhi => by
      by_cases hts : t = s
      · subst hts
        have hm : (0, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
        exact one_le_ncard_of_mem (x := ⟨(0, 0), hm⟩) (by change colFn (0, 0) = s; simp [colFn])
      · have hm : (0, t) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr hhi
        exact one_le_ncard_of_mem (x := ⟨(0, t), hm⟩) (by
          change colFn (0, t) = t; simp only [colFn, ↓reduceIte]; split_ifs <;> omega))
    (fun x => by
      change colFn x.val < a
      rcases hcell x.val x.2 with hx0 | hx2
      · have hxa : x.val.2 < a := lt_rowLen_of_eq x.2 hx0
        simp only [colFn, hx0, ↓reduceIte]; split_ifs <;> omega
      · have hxh : x.val.1 < h := by
          have := YoungDiagram.mem_iff_lt_colLen.mp x.2; rwa [hx2] at this
        simp only [colFn]; split_ifs <;> omega)
    (fun k => by
      have hc := corner_indepNumK_le μ 1 1 k
      have hemp : (μ.cells.filter fun c => 1 ≤ c.1 ∧ 1 ≤ c.2) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro c hc1 ⟨h1, h2⟩
        rcases hcell c hc1 with h0 | h0 <;> omega
      rw [hemp, Finset.card_empty] at hc; omega)
    (fun k => by
      have hc := corner_indepNumK_le μ 1 1 k
      have hemp : (μ.cells.filter fun c => 1 ≤ c.1 ∧ 1 ≤ c.2) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro c hc1 ⟨h1, h2⟩
        rcases hcell c hc1 with h0 | h0 <;> omega
      rw [hemp, Finset.card_empty] at hc; omega)
    (fun k => by
      have hc := corner_indepNumK_le μ 1 0 k
      have hfilt : (μ.cells.filter fun c => 1 ≤ c.1 ∧ 0 ≤ c.2).card ≤ s := by
        have hsub : (μ.cells.filter fun c => 1 ≤ c.1 ∧ 0 ≤ c.2) ⊆
            (Finset.Ico 1 h).image (fun i => (i, 0)) := by
          intro c hc
          rcases Finset.mem_filter.mp hc with ⟨hm, h1, _⟩
          have hc2 : c.2 = 0 := (hcell c hm).resolve_left (by omega)
          have hch : c.1 < h := by
            have := YoungDiagram.mem_iff_lt_colLen.mp hm; rwa [hc2] at this
          exact Finset.mem_image.mpr ⟨c.1, Finset.mem_Ico.mpr ⟨h1, hch⟩, Prod.ext rfl hc2.symm⟩
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Nat.card_Ico])
      omega)

lemma cdsColorable_of_rows_le_three (μ : YoungDiagram)
    (hμ : ∀ c : ℕ × ℕ, c ∈ μ → c.1 < 3) : μ.toSimpleGraph.CDSColorable := by
  let a := μ.rowLen 0
  let b := μ.rowLen 1
  let c := μ.rowLen 2
  have hba : b ≤ a := μ.rowLen_anti 0 1 (by omega)
  have hcb : c ≤ b := μ.rowLen_anti 1 2 (by omega)
  by_cases hc0 : c = 0
  · refine cdsColorable_of_rows_le_two μ (fun x hx => ?_)
    have h3 := hμ x hx
    by_contra h2
    have hlt := lt_rowLen_of_eq hx (by omega : x.1 = 2)
    omega
  by_cases hb1 : b ≤ 1
  · refine cdsColorable_of_hook μ (fun hm => ?_)
    have := YoungDiagram.mem_iff_lt_rowLen.mp hm
    change 1 < b at this
    omega
  by_cases ha2 : a ≤ 2
  · refine cdsColorable_transpose μ (cdsColorable_of_rows_le_two μ.transpose (fun x hx => ?_))
    have hm : (x.2, x.1) ∈ μ := YoungDiagram.mem_transpose.mp hx
    have := lt_rowLen_zero hm
    omega
  by_cases hex : a = 3 ∧ b = 2 ∧ c = 2
  · rcases hex with ⟨ha3, hb2, hc2⟩
    let colFn : ℕ × ℕ → ℕ := fun p =>
      if p.1 = 0 then (if p.2 = 0 then 2 else if p.2 = 1 then 1 else 0)
      else if p.1 = 1 then (if p.2 = 0 then 1 else 0)
      else (if p.2 = 0 then 0 else 2)
    let C : μ.toSimpleGraph.Coloring ℕ := Coloring.mk (fun x => colFn x.val) (by
      intro x y hxy hcol
      have hx1 := hμ x.val x.2
      have hy1 := hμ y.val y.2
      have hx2 : x.val.2 < (if x.val.1 = 0 then 3 else if x.val.1 = 1 then 2 else 2) := by
        split_ifs with h0 h1
        · have := lt_rowLen_of_eq x.2 h0; omega
        · have := lt_rowLen_of_eq x.2 h1; omega
        · have := lt_rowLen_of_eq x.2 (by omega : x.val.1 = 2); omega
      have hy2 : y.val.2 < (if y.val.1 = 0 then 3 else if y.val.1 = 1 then 2 else 2) := by
        split_ifs with h0 h1
        · have := lt_rowLen_of_eq y.2 h0; omega
        · have := lt_rowLen_of_eq y.2 h1; omega
        · have := lt_rowLen_of_eq y.2 (by omega : y.val.1 = 2); omega
      rcases (ydGraph_adj_iff μ x y).mp hxy with ⟨hne, hrow | hcolEq⟩
      · simp only [colFn] at hcol
        split_ifs at hcol hx2 hy2 <;> exact hne (Subtype.ext (Prod.ext (by omega) (by omega)))
      · simp only [colFn] at hcol
        split_ifs at hcol hx2 hy2 <;> exact hne (Subtype.ext (Prod.ext (by omega) (by omega))))
    refine cdsColorable_of_three_tier μ C 1 2 3
      (fun t ht => by
        have ht0 : t = 0 := by omega
        subst ht0
        have m1 : (0, 2) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
        have m2 : (1, 1) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
        have m3 : (2, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
        refine three_le_ncard_of_mem (x := ⟨(0, 2), m1⟩) (y := ⟨(1, 1), m2⟩) (z := ⟨(2, 0), m3⟩)
          ?_ ?_ ?_ (by simp) (by simp) (by simp) <;> rfl)
      (fun t hlo hhi => by
        have hcases : t = 1 ∨ t = 2 := by omega
        rcases hcases with rfl | rfl
        · have m1 : (0, 1) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
          have m2 : (1, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
          exact two_le_ncard_of_mem (x := ⟨(0, 1), m1⟩) (y := ⟨(1, 0), m2⟩) rfl rfl (by simp)
        · have m1 : (0, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
          have m2 : (2, 1) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
          exact two_le_ncard_of_mem (x := ⟨(0, 0), m1⟩) (y := ⟨(2, 1), m2⟩) rfl rfl (by simp))
      (fun t hlo hhi => by omega)
      (fun x => by change colFn x.val < 3; simp only [colFn]; split_ifs <;> omega)
      (fun k => by
        have hc := corner_indepNumK_le μ 3 0 k
        have hemp : (μ.cells.filter fun p => 3 ≤ p.1 ∧ 0 ≤ p.2) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro p hp ⟨h1, _⟩; exact absurd (hμ p hp) (by omega)
        rw [hemp, Finset.card_empty] at hc; omega)
      (fun k => by
        have hc := corner_indepNumK_le μ 0 2 k
        have hsub : (μ.cells.filter fun p => 0 ≤ p.1 ∧ 2 ≤ p.2) ⊆ {(0, 2)} := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hm, _, h2⟩
          have hp1 := hμ p hm
          have hp0 : p.1 = 0 := by
            by_contra hne
            have : p.1 = 1 ∨ p.1 = 2 := by omega
            rcases this with hr | hr <;> (have := lt_rowLen_of_eq hm hr; omega)
          have hp2 : p.2 = 2 := by have := lt_rowLen_of_eq hm hp0; omega
          exact Finset.mem_singleton.mpr (Prod.ext hp0 hp2)
        have hcard : (μ.cells.filter fun p => 0 ≤ p.1 ∧ 2 ≤ p.2).card ≤ 1 :=
          (Finset.card_le_card hsub).trans (by simp)
        omega)
      (fun k => by
        have hc := corner_indepNumK_le μ 1 0 k
        have hsub : (μ.cells.filter fun p => 1 ≤ p.1 ∧ 0 ≤ p.2) ⊆
            (μ.cells.filter fun p => p.1 = 1) ∪ (μ.cells.filter fun p => p.1 = 2) := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hm, h1, _⟩
          have := hμ p hm
          by_cases hr : p.1 = 1
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, hr⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, by omega⟩)
        have hcard : (μ.cells.filter fun p => 1 ≤ p.1 ∧ 0 ≤ p.2).card ≤ 4 :=
          (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
            (by rw [filter_row_eq_card, filter_row_eq_card]; omega))
        omega)
  let colFn : ℕ × ℕ → ℕ := fun p =>
    if p.1 = 2 then p.2
    else if p.1 = 1 then (p.2 + 1) % b
    else
      if a = b + 1 ∧ p.2 = b - 1 then 1
      else if a = b + 1 ∧ p.2 = b then 0
      else (p.2 + 2) % a
  have hmod1_inj : ∀ j1 j2, j1 < b → j2 < b → (j1 + 1) % b = (j2 + 1) % b → j1 = j2 := by
    intro j1 j2 h1 h2 heq
    by_cases a1 : j1 + 1 < b <;> by_cases a2 : j2 + 1 < b
    · rw [Nat.mod_eq_of_lt a1, Nat.mod_eq_of_lt a2] at heq; omega
    · rw [Nat.mod_eq_of_lt a1, show j2 + 1 = b by omega, Nat.mod_self] at heq; omega
    · rw [show j1 + 1 = b by omega, Nat.mod_self, Nat.mod_eq_of_lt a2] at heq; omega
    · omega
  have hmod2_inj : ∀ j1 j2, j1 < a → j2 < a → (j1 + 2) % a = (j2 + 2) % a → j1 = j2 := by
    intro j1 j2 h1 h2 heq
    by_cases a1 : j1 + 2 < a <;> by_cases a2 : j2 + 2 < a
    · rw [Nat.mod_eq_of_lt a1, Nat.mod_eq_of_lt a2] at heq; omega
    · have : (j2 + 2) % a = j2 + 2 - a := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [Nat.mod_eq_of_lt a1, this] at heq; omega
    · have : (j1 + 2) % a = j1 + 2 - a := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [this, Nat.mod_eq_of_lt a2] at heq; omega
    · have e1 : (j1 + 2) % a = j1 + 2 - a := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have e2 : (j2 + 2) % a = j2 + 2 - a := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [e1, e2] at heq; omega
  have hrow0_inj : ∀ j1 j2, j1 < a → j2 < a → colFn (0, j1) = colFn (0, j2) → j1 = j2 := by
    intro j1 j2 h1 h2 heq
    simp only [colFn, show (0 : ℕ) ≠ 2 by omega, show (0 : ℕ) ≠ 1 by omega, ↓reduceIte] at heq
    by_cases hab1 : a = b + 1
    · simp only [hab1, true_and] at heq
      have hmod0 : ∀ j < a, j ≠ b - 1 → j ≠ b → (j + 2) % (b + 1) = j + 2 := fun j hj hn1 hn2 =>
        Nat.mod_eq_of_lt (by omega)
      by_cases p1 : j1 = b - 1
      · simp only [p1, ↓reduceIte] at heq
        by_cases q1 : j2 = b - 1
        · omega
        · simp only [q1, ↓reduceIte] at heq
          by_cases q2 : j2 = b
          · simp only [q2, ↓reduceIte] at heq; omega
          · simp only [q2, ↓reduceIte] at heq; rw [hmod0 j2 h2 q1 q2] at heq; omega
      · simp only [p1, ↓reduceIte] at heq
        by_cases p2 : j1 = b
        · simp only [p2, ↓reduceIte] at heq
          by_cases q1 : j2 = b - 1
          · simp only [q1, ↓reduceIte] at heq; omega
          · simp only [q1, ↓reduceIte] at heq
            by_cases q2 : j2 = b
            · omega
            · simp only [q2, ↓reduceIte] at heq; rw [hmod0 j2 h2 q1 q2] at heq; omega
        · simp only [p2, ↓reduceIte] at heq
          rw [hmod0 j1 h1 p1 p2] at heq
          by_cases q1 : j2 = b - 1
          · simp only [q1, ↓reduceIte] at heq; omega
          · simp only [q1, ↓reduceIte] at heq
            by_cases q2 : j2 = b
            · simp only [q2, ↓reduceIte] at heq; omega
            · simp only [q2, ↓reduceIte] at heq; rw [hmod0 j2 h2 q1 q2] at heq; omega
    · simp only [hab1, false_and, ↓reduceIte] at heq
      exact hmod2_inj j1 j2 h1 h2 heq
  have hcol_ne01 : ∀ j < b, colFn (0, j) ≠ colFn (1, j) := by
    intro j hj heq
    simp only [colFn, show (0 : ℕ) ≠ 2 by omega, show (0 : ℕ) ≠ 1 by omega,
      show (1 : ℕ) ≠ 2 by omega, ↓reduceIte] at heq
    by_cases hj1 : j + 1 < b
    · rw [Nat.mod_eq_of_lt hj1] at heq
      have hne1 : ¬ (a = b + 1 ∧ j = b - 1) := by omega
      have hne2 : ¬ (a = b + 1 ∧ j = b) := by omega
      simp only [hne1, hne2, ↓reduceIte] at heq
      by_cases h2lt : j + 2 < a
      · rw [Nat.mod_eq_of_lt h2lt] at heq; omega
      · have : (j + 2) % a = j + 2 - a := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [this] at heq; omega
    · have hjb : j = b - 1 := by omega
      rw [show j + 1 = b by omega, Nat.mod_self] at heq
      by_cases hab1 : a = b + 1
      · simp only [hab1, hjb, and_self, ↓reduceIte] at heq; omega
      · have hne1 : ¬ (a = b + 1 ∧ j = b - 1) := by omega
        have hne2 : ¬ (a = b + 1 ∧ j = b) := by omega
        simp only [hne1, hne2, ↓reduceIte] at heq
        by_cases h2lt : j + 2 < a
        · rw [Nat.mod_eq_of_lt h2lt] at heq; omega
        · have : (j + 2) % a = j + 2 - a := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [this] at heq; omega
  have hcol_ne02 : ∀ j < c, colFn (0, j) ≠ colFn (2, j) := by
    intro j hj heq
    simp only [colFn, show (0 : ℕ) ≠ 2 by omega, show (0 : ℕ) ≠ 1 by omega, ↓reduceIte] at heq
    split_ifs at heq with h1 h2
    · omega
    · omega
    · by_cases h2lt : j + 2 < a
      · rw [Nat.mod_eq_of_lt h2lt] at heq; omega
      · have : (j + 2) % a = j + 2 - a := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [this] at heq; omega
  have hcol_ne12 : ∀ j < c, colFn (1, j) ≠ colFn (2, j) := by
    intro j hj heq
    simp only [colFn, show (1 : ℕ) ≠ 2 by omega, ↓reduceIte] at heq
    by_cases h1lt : j + 1 < b
    · rw [Nat.mod_eq_of_lt h1lt] at heq; omega
    · rw [show j + 1 = b by omega, Nat.mod_self] at heq; omega
  let C : μ.toSimpleGraph.Coloring ℕ := Coloring.mk (fun x => colFn x.val) (by
    intro x y hxy hcol
    rcases (ydGraph_adj_iff μ x y).mp hxy with ⟨hne, hrow | hcolEq⟩
    · have hx1 := hμ x.val x.2
      have hrc : x.val.1 = 0 ∨ x.val.1 = 1 ∨ x.val.1 = 2 := by omega
      rcases hrc with hr | hr | hr
      · have hyr : y.val.1 = 0 := by omega
        have hx2 := lt_rowLen_of_eq x.2 hr
        have hy2 := lt_rowLen_of_eq y.2 hyr
        have hcol' : colFn (0, x.val.2) = colFn (0, y.val.2) := by
          rwa [show x.val = (0, x.val.2) from Prod.ext hr rfl,
               show y.val = (0, y.val.2) from Prod.ext hyr rfl] at hcol
        exact hne (Subtype.ext (Prod.ext hrow (hrow0_inj _ _ hx2 hy2 hcol')))
      · have hyr : y.val.1 = 1 := by omega
        have hx2 := lt_rowLen_of_eq x.2 hr
        have hy2 := lt_rowLen_of_eq y.2 hyr
        have hcol' : (x.val.2 + 1) % b = (y.val.2 + 1) % b := by
          simpa [colFn, hr, hyr] using hcol
        exact hne (Subtype.ext (Prod.ext hrow (hmod1_inj _ _ hx2 hy2 hcol')))
      · have hyr : y.val.1 = 2 := by omega
        have hcol' : x.val.2 = y.val.2 := by simpa [colFn, hr, hyr] using hcol
        exact hne (Subtype.ext (Prod.ext hrow hcol'))
    · have hx1 := hμ x.val x.2
      have hy1 := hμ y.val y.2
      have hne1 : x.val.1 ≠ y.val.1 := fun h => hne (Subtype.ext (Prod.ext h hcolEq))
      have hxrc : x.val.1 = 0 ∨ x.val.1 = 1 ∨ x.val.1 = 2 := by omega
      have hyrc : y.val.1 = 0 ∨ y.val.1 = 1 ∨ y.val.1 = 2 := by omega
      rcases hxrc with hx0 | hx0 | hx0 <;> rcases hyrc with hy0 | hy0 | hy0
      · omega
      · have hyb := lt_rowLen_of_eq y.2 hy0
        exact hcol_ne01 y.val.2 hyb (by
          rwa [show x.val = (0, y.val.2) from Prod.ext hx0 hcolEq,
               show y.val = (1, y.val.2) from Prod.ext hy0 rfl] at hcol)
      · have hyc := lt_rowLen_of_eq y.2 hy0
        exact hcol_ne02 y.val.2 hyc (by
          rwa [show x.val = (0, y.val.2) from Prod.ext hx0 hcolEq,
               show y.val = (2, y.val.2) from Prod.ext hy0 rfl] at hcol)
      · have hxb := lt_rowLen_of_eq x.2 hx0
        exact hcol_ne01 x.val.2 hxb (by
          symm; rwa [show x.val = (1, x.val.2) from Prod.ext hx0 rfl,
                     show y.val = (0, x.val.2) from Prod.ext hy0 hcolEq.symm] at hcol)
      · omega
      · have hyc := lt_rowLen_of_eq y.2 hy0
        exact hcol_ne12 y.val.2 hyc (by
          rwa [show x.val = (1, y.val.2) from Prod.ext hx0 hcolEq,
               show y.val = (2, y.val.2) from Prod.ext hy0 rfl] at hcol)
      · have hxc := lt_rowLen_of_eq x.2 hx0
        exact hcol_ne02 x.val.2 hxc (by
          symm; rwa [show x.val = (2, x.val.2) from Prod.ext hx0 rfl,
                     show y.val = (0, x.val.2) from Prod.ext hy0 hcolEq.symm] at hcol)
      · have hxc := lt_rowLen_of_eq x.2 hx0
        exact hcol_ne12 x.val.2 hxc (by
          symm; rwa [show x.val = (2, x.val.2) from Prod.ext hx0 rfl,
                     show y.val = (1, x.val.2) from Prod.ext hy0 hcolEq.symm] at hcol)
      · omega)
  have hrow0_surj : ∀ t < a, ∃ j < a, colFn (0, j) = t := by
    intro t ht
    by_cases hab1 : a = b + 1
    · by_cases ht0 : t = 0
      · refine ⟨b, by omega, ?_⟩
        simp only [colFn, show (0 : ℕ) ≠ 2 by omega, show (0 : ℕ) ≠ 1 by omega, hab1, true_and,
          ↓reduceIte, show b ≠ b - 1 by omega, ht0]
      · by_cases ht1 : t = 1
        · refine ⟨b - 1, by omega, ?_⟩
          simp only [colFn, show (0 : ℕ) ≠ 2 by omega, show (0 : ℕ) ≠ 1 by omega, hab1, true_and,
            ↓reduceIte, ht1]
        · refine ⟨t - 2, by omega, ?_⟩
          simp only [colFn, show (0 : ℕ) ≠ 2 by omega, show (0 : ℕ) ≠ 1 by omega, hab1, true_and,
            ↓reduceIte, show t - 2 ≠ b - 1 by omega, show t - 2 ≠ b by omega]
          rw [show t - 2 + 2 = t by omega, Nat.mod_eq_of_lt (by omega)]
    · by_cases ht2 : 2 ≤ t
      · refine ⟨t - 2, by omega, ?_⟩
        simp only [colFn, show (0 : ℕ) ≠ 2 by omega, show (0 : ℕ) ≠ 1 by omega, hab1, false_and,
          ↓reduceIte]
        rw [show t - 2 + 2 = t by omega, Nat.mod_eq_of_lt ht]
      · refine ⟨t + a - 2, by omega, ?_⟩
        simp only [colFn, show (0 : ℕ) ≠ 2 by omega, show (0 : ℕ) ≠ 1 by omega, hab1, false_and,
          ↓reduceIte]
        rw [show t + a - 2 + 2 = t + a by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
  have hrow1_surj : ∀ t < b, ∃ j < b, colFn (1, j) = t := by
    intro t ht
    by_cases ht0 : t = 0
    · refine ⟨b - 1, by omega, ?_⟩
      simp only [colFn, show (1 : ℕ) ≠ 2 by omega, ↓reduceIte, ht0]
      rw [show b - 1 + 1 = b by omega, Nat.mod_self]
    · refine ⟨t - 1, by omega, ?_⟩
      simp only [colFn, show (1 : ℕ) ≠ 2 by omega, ↓reduceIte]
      rw [show t - 1 + 1 = t by omega, Nat.mod_eq_of_lt ht]
  refine cdsColorable_of_three_tier μ C c (b - c) a
    (fun t ht => by
      obtain ⟨j0, hj0, h0⟩ := hrow0_surj t (by omega)
      obtain ⟨j1, hj1, h1⟩ := hrow1_surj t (by omega)
      have m0 : (0, j0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr hj0
      have m1 : (1, j1) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr hj1
      have m2 : (2, t) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr ht
      refine three_le_ncard_of_mem (x := ⟨(0, j0), m0⟩) (y := ⟨(1, j1), m1⟩) (z := ⟨(2, t), m2⟩)
        h0 h1 (by change colFn (2, t) = t; simp [colFn]) (by simp) (by simp) (by simp))
    (fun t hlo hhi => by
      obtain ⟨j0, hj0, h0⟩ := hrow0_surj t (by omega)
      obtain ⟨j1, hj1, h1⟩ := hrow1_surj t (by omega)
      have m0 : (0, j0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr hj0
      have m1 : (1, j1) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr hj1
      exact two_le_ncard_of_mem (x := ⟨(0, j0), m0⟩) (y := ⟨(1, j1), m1⟩) h0 h1 (by simp))
    (fun t hlo hhi => by
      obtain ⟨j0, hj0, h0⟩ := hrow0_surj t hhi
      have m0 : (0, j0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr hj0
      exact one_le_ncard_of_mem (x := ⟨(0, j0), m0⟩) h0)
    (fun x => by
      change colFn x.val < a
      have hx1 := hμ x.val x.2
      simp only [colFn]
      split_ifs with h2 h1 h3 h4
      · have := lt_rowLen_of_eq x.2 h2; omega
      · exact (Nat.mod_lt _ (by omega)).trans_le hba
      · omega
      · omega
      · exact Nat.mod_lt _ (by omega))
    (fun k => by
      have hc := corner_indepNumK_le μ 3 0 k
      have hemp : (μ.cells.filter fun p => 3 ≤ p.1 ∧ 0 ≤ p.2) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro p hp ⟨h1, _⟩; exact absurd (hμ p hp) (by omega)
      rw [hemp, Finset.card_empty] at hc; omega)
    (fun k => by
      have hc := corner_indepNumK_le μ 2 0 k
      have hfilt : (μ.cells.filter fun p => 2 ≤ p.1 ∧ 0 ≤ p.2) = (μ.cells.filter fun p => p.1 = 2) := by
        ext p; simp only [Finset.mem_filter, YoungDiagram.mem_cells]; constructor
        · rintro ⟨hm, h2, _⟩; exact ⟨hm, by have := hμ p hm; omega⟩
        · rintro ⟨hm, h2⟩; exact ⟨hm, by omega, Nat.zero_le _⟩
      rw [hfilt, filter_row_eq_card] at hc; omega)
    (fun k => by
      have hc := corner_indepNumK_le μ 1 0 k
      have hsub : (μ.cells.filter fun p => 1 ≤ p.1 ∧ 0 ≤ p.2) ⊆
          (μ.cells.filter fun p => p.1 = 1) ∪ (μ.cells.filter fun p => p.1 = 2) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hm, h1, _⟩
        have := hμ p hm
        by_cases hr : p.1 = 1
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, hr⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, by omega⟩)
      have hcard : (μ.cells.filter fun p => 1 ≤ p.1 ∧ 0 ≤ p.2).card ≤ b + c :=
        (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
          (by rw [filter_row_eq_card, filter_row_eq_card]))
      omega)

lemma cdsColorable_of_fat_hook (μ : YoungDiagram) (h21 : (2, 1) ∉ μ) :
    μ.toSimpleGraph.CDSColorable := by
  by_cases h11 : (1, 1) ∉ μ
  · exact cdsColorable_of_hook μ h11
  push Not at h11
  let a := μ.rowLen 0
  let b := μ.rowLen 1
  let h := μ.colLen 0
  have hba : b ≤ a := μ.rowLen_anti 0 1 (by omega)
  have hb2 : 2 ≤ b := by
    have := YoungDiagram.mem_iff_lt_rowLen.mp h11
    change 1 < b at this
    omega
  by_cases hh2 : h ≤ 2
  · refine cdsColorable_of_rows_le_two μ (fun c hc => ?_)
    have := (YoungDiagram.mem_iff_lt_colLen.mp hc).trans_le (μ.colLen_anti 0 c.2 (Nat.zero_le _))
    omega
  by_cases ha2 : a ≤ 2
  · refine cdsColorable_transpose μ (cdsColorable_of_rows_le_two μ.transpose (fun c hc => ?_))
    have hm : (c.2, c.1) ∈ μ := YoungDiagram.mem_transpose.mp hc
    have := lt_rowLen_zero hm
    omega
  have hcell : ∀ c ∈ μ, c.1 < 2 ∨ c.2 = 0 := by
    intro c hc
    by_contra hne
    push Not at hne
    exact h21 (μ.isLowerSet (show (2, 1) ≤ c from ⟨by omega, by omega⟩) hc)
  have hb3 : ∀ k, indepNumK μ.toSimpleGraph k ≤ 3 * k := fun k => by
    have hc := corner_indepNumK_le μ 2 1 k
    have hemp : (μ.cells.filter fun p => 2 ≤ p.1 ∧ 1 ≤ p.2) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro p hp ⟨h1, h2⟩
      rcases hcell p hp with h0 | h0 <;> omega
    rw [hemp, Finset.card_empty] at hc; omega
  have hb1_r : ∀ k, indepNumK μ.toSimpleGraph k ≤ k + (b - 1) + (h - 1) := fun k => by
    have hc := corner_indepNumK_le μ 1 0 k
    have hsub : (μ.cells.filter fun p => 1 ≤ p.1 ∧ 0 ≤ p.2) ⊆
        ((Finset.Ico 1 b).image (fun j => (1, j))) ∪ ((Finset.Ico 1 h).image (fun i => (i, 0))) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hm, h1, _⟩
      by_cases hc0 : p.2 = 0
      · have hph : p.1 < h := by
          have := YoungDiagram.mem_iff_lt_colLen.mp hm; rwa [hc0] at this
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p.1, Finset.mem_Ico.mpr ⟨h1, hph⟩, Prod.ext rfl hc0.symm⟩)
      · have hr1 : p.1 = 1 := by rcases hcell p hm with h0 | h0 <;> omega
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p.2, Finset.mem_Ico.mpr ⟨by omega, lt_rowLen_of_eq hm hr1⟩, Prod.ext hr1.symm rfl⟩)
    have hcard : (μ.cells.filter fun p => 1 ≤ p.1 ∧ 0 ≤ p.2).card ≤ (b - 1) + (h - 1) :=
      (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by
        rw [Finset.card_image_of_injective _ (fun _ _ h0 => (Prod.mk.inj h0).2),
            Finset.card_image_of_injective _ (fun _ _ h0 => (Prod.mk.inj h0).1),
            Nat.card_Ico, Nat.card_Ico]))
    omega
  by_cases hAB : b - 1 ≤ h - 2
  · let t3 := b - 1
    let M := max a h
    let colFn : ℕ × ℕ → ℕ := fun p =>
      if p.1 = 0 then
        if p.2 = 0 then M - 1
        else if t3 = 1 then
          if p.2 = 1 then 1 else if p.2 = 2 then 0 else p.2 - 1
        else
          if p.2 = 1 then t3 - 1 else if p.2 ≤ t3 then p.2 - 2 else p.2 - 1
      else if p.1 = 1 then
        if p.2 = 0 then t3 else p.2 - 1
      else
        if p.1 ≤ t3 + 1 then p.1 - 2 else p.1 - 1
    let C : μ.toSimpleGraph.Coloring ℕ := Coloring.mk (fun x => colFn x.val) (by
      intro x y hxy hcol
      have hrow0_inj : ∀ j1 j2, j1 < a → j2 < a → colFn (0, j1) = colFn (0, j2) → j1 = j2 := by
        intro j1 j2 hj1 hj2 heq
        by_cases ht1 : t3 = 1 <;> (
          simp only [colFn, ht1, ↓reduceIte] at heq
          by_cases p1 : j1 = 0 <;> (
            simp only [p1, ↓reduceIte] at heq
            by_cases p2 : j2 = 0 <;> (
              simp only [p2, ↓reduceIte] at heq
              (try split_ifs at heq) <;> (dsimp [t3, M] at *; omega))))
      have hcol0_ne1 : ∀ j, 0 < j → j < b → colFn (0, j) ≠ colFn (1, j) := by
        intro j hj0 hjb heq
        by_cases ht1 : t3 = 1 <;> (
          simp only [colFn, ht1, show j ≠ 0 by omega, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte] at heq
          split_ifs at heq <;> (dsimp [t3] at *; omega))
      rcases (ydGraph_adj_iff μ x y).mp hxy with ⟨hne, hrow | hcolEq⟩
      · by_cases hx0 : x.val.1 = 0
        · have hy0 : y.val.1 = 0 := by omega
          have hxa := lt_rowLen_of_eq x.2 hx0
          have hya := lt_rowLen_of_eq y.2 hy0
          have hcol' : colFn (0, x.val.2) = colFn (0, y.val.2) := by
            rwa [show x.val = (0, x.val.2) from Prod.ext hx0 rfl,
                 show y.val = (0, y.val.2) from Prod.ext hy0 rfl] at hcol
          exact hne (Subtype.ext (Prod.ext hrow (hrow0_inj _ _ hxa hya hcol')))
        · by_cases hx1 : x.val.1 = 1
          · have hy1 : y.val.1 = 1 := by omega
            simp only [colFn, hx1, hy1, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte] at hcol
            have hxb := lt_rowLen_of_eq x.2 hx1
            have hyb := lt_rowLen_of_eq y.2 hy1
            have heq2 : x.val.2 = y.val.2 := by
              split_ifs at hcol <;> (dsimp [t3] at *; omega)
            exact hne (Subtype.ext (Prod.ext hrow heq2))
          · have hx2 : x.val.2 = 0 := (hcell x.val x.2).resolve_left (by omega)
            have hy2 : y.val.2 = 0 := (hcell y.val y.2).resolve_left (by omega)
            exact hne (Subtype.ext (Prod.ext hrow (by omega)))
      · by_cases hx2 : x.val.2 = 0
        · have hy2 : y.val.2 = 0 := by omega
          have hxh : x.val.1 < h := by
            have := YoungDiagram.mem_iff_lt_colLen.mp x.2; rwa [hx2] at this
          have hyh : y.val.1 < h := by
            have := YoungDiagram.mem_iff_lt_colLen.mp y.2; rwa [hy2] at this
          simp only [colFn, hx2, hy2, ↓reduceIte] at hcol
          have heq1 : x.val.1 = y.val.1 := by
            split_ifs at hcol <;> (dsimp [t3, M] at *; omega)
          exact hne (Subtype.ext (Prod.ext heq1 hcolEq))
        · have hx1 : x.val.1 < 2 := (hcell x.val x.2).resolve_right hx2
          have hy1 : y.val.1 < 2 := (hcell y.val y.2).resolve_right (by omega)
          have hne1 : x.val.1 ≠ y.val.1 := fun h0 => hne (Subtype.ext (Prod.ext h0 hcolEq))
          by_cases hx0 : x.val.1 = 0
          · have hy1' : y.val.1 = 1 := by omega
            have hyb := lt_rowLen_of_eq y.2 hy1'
            exact hcol0_ne1 y.val.2 (by omega) hyb (by
              rwa [show x.val = (0, y.val.2) from Prod.ext hx0 hcolEq,
                   show y.val = (1, y.val.2) from Prod.ext hy1' rfl] at hcol)
          · have hx1' : x.val.1 = 1 := by omega
            have hy0 : y.val.1 = 0 := by omega
            have hxb := lt_rowLen_of_eq x.2 hx1'
            exact hcol0_ne1 x.val.2 (by omega) hxb (by
              symm; rwa [show x.val = (1, x.val.2) from Prod.ext hx1' rfl,
                         show y.val = (0, x.val.2) from Prod.ext hy0 hcolEq.symm] at hcol))
    refine cdsColorable_of_three_tier μ C t3 (min a h - b) M
      (fun t ht => by
        have hm2 : (2 + t, 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (by change 2 + t < h; omega)
        have hm1 : (1, 1 + t) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by change 1 + t < b; omega)
        let j0 := if t3 = 1 then 2 else if t = t3 - 1 then 1 else t + 2
        have hm0 : (0, j0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by
          change j0 < a; dsimp [j0]; split_ifs <;> omega)
        refine three_le_ncard_of_mem (x := ⟨(0, j0), hm0⟩) (y := ⟨(1, 1 + t), hm1⟩)
          (z := ⟨(2 + t, 0), hm2⟩) ?_ ?_ ?_ (by simp)
          (fun h0 => by have := congrArg (fun p : μ.Cell => p.val.1) h0; dsimp at this; omega) (by simp)
        · change colFn (0, j0) = t
          by_cases ht1 : t3 = 1
          · simp only [colFn, j0, ht1]; norm_num; omega
          · by_cases htl : t = t3 - 1
            · simp only [colFn, j0, ht1, htl, ↓reduceIte]; norm_num
            · have hj0 : j0 = t + 2 := by simp [j0, ht1, htl]
              rw [hj0]
              simp only [colFn, ht1, show t + 2 ≠ 0 by omega, show t + 2 ≠ 1 by omega,
                show t + 2 ≤ t3 by omega, ↓reduceIte]
              omega
        · change colFn (1, 1 + t) = t
          simp only [colFn, show (1 : ℕ) ≠ 0 by omega, show 1 + t ≠ 0 by omega, ↓reduceIte]; omega
        · change colFn (2 + t, 0) = t
          simp only [colFn, show 2 + t ≠ 0 by omega, show 2 + t ≠ 1 by omega,
            show 2 + t ≤ t3 + 1 by omega, ↓reduceIte]; omega)
      (fun t hlo hhi => by
        by_cases htb : t = t3
        · subst htb
          have hm1 : (1, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by change 0 < b; omega)
          let j0 := if t3 = 1 then 1 else b
          have hm0 : (0, j0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by
            change j0 < a; dsimp [j0, t3] at *; split_ifs <;> omega)
          refine two_le_ncard_of_mem (x := ⟨(0, j0), hm0⟩) (y := ⟨(1, 0), hm1⟩) ?_ ?_ (by simp)
          · change colFn (0, j0) = t3
            by_cases ht1 : t3 = 1
            · simp only [colFn, j0, ht1, ↓reduceIte]; norm_num
            · have hj0 : j0 = b := by simp [j0, ht1]
              rw [hj0]
              simp only [colFn, ht1, show b ≠ 0 by omega, show b ≠ 1 by omega,
                show ¬ b ≤ t3 by dsimp [t3]; omega, ↓reduceIte]
              rfl
          · change colFn (1, 0) = t3; simp [colFn]
        · have htlt : t + 1 < min a h := by dsimp [t3] at hhi; omega
          have hm0 : (0, t + 1) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (lt_of_lt_of_le htlt (min_le_left _ _))
          have hm2 : (t + 1, 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (lt_of_lt_of_le htlt (min_le_right _ _))
          refine two_le_ncard_of_mem (x := ⟨(0, t + 1), hm0⟩) (y := ⟨(t + 1, 0), hm2⟩) ?_ ?_
            (fun h0 => by have := congrArg (fun p : μ.Cell => p.val.1) h0; dsimp at this; omega)
          · change colFn (0, t + 1) = t
            by_cases ht1 : t3 = 1 <;> (
              simp only [colFn, ht1, show t + 1 ≠ 0 by omega, show t + 1 ≠ 1 by omega, ↓reduceIte]
              split_ifs <;> omega)
          · change colFn (t + 1, 0) = t
            simp only [colFn, show t + 1 ≠ 0 by omega, show t + 1 ≠ 1 by omega,
              show ¬ t + 1 ≤ t3 + 1 by omega, ↓reduceIte]; omega)
      (fun t hlo hhi => by
        by_cases htM : t = M - 1
        · subst htM
          have hm0 : (0, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by change 0 < a; omega)
          exact one_le_ncard_of_mem (x := ⟨(0, 0), hm0⟩) (by change colFn (0, 0) = M - 1; simp [colFn])
        · by_cases htb : t = t3
          · subst htb
            have hm1 : (1, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by change 0 < b; omega)
            exact one_le_ncard_of_mem (x := ⟨(1, 0), hm1⟩) (by change colFn (1, 0) = t3; simp [colFn])
          · by_cases hta : t + 1 < a
            · have hm0 : (0, t + 1) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr hta
              exact one_le_ncard_of_mem (x := ⟨(0, t + 1), hm0⟩) (by
                change colFn (0, t + 1) = t; dsimp [colFn]; split_ifs <;> omega)
            · have hm2 : (t + 1, 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (by
                change t + 1 < h; dsimp [M] at hhi htM; omega)
              exact one_le_ncard_of_mem (x := ⟨(t + 1, 0), hm2⟩) (by
                change colFn (t + 1, 0) = t; dsimp [colFn]; split_ifs <;> omega))
      (fun x => by
        change colFn x.val < M
        rcases hcell x.val x.2 with hx1 | hx2
        · by_cases hx0 : x.val.1 = 0
          · have := lt_rowLen_of_eq x.2 hx0
            simp only [colFn, hx0, ↓reduceIte]; split_ifs <;> (dsimp [M, t3]; omega)
          · have := lt_rowLen_of_eq x.2 (by omega : x.val.1 = 1)
            simp only [colFn, show x.val.1 = 1 by omega, ↓reduceIte]; split_ifs <;> (dsimp [M, t3]; omega)
        · have hxh : x.val.1 < h := by
            have := YoungDiagram.mem_iff_lt_colLen.mp x.2; rwa [hx2] at this
          simp only [colFn, hx2, ↓reduceIte]; split_ifs <;> (dsimp [M, t3]; omega))
      hb3
      (fun k => by
        have hc := corner_indepNumK_le μ 1 1 k
        have hsub : (μ.cells.filter fun p => 1 ≤ p.1 ∧ 1 ≤ p.2) ⊆
            (Finset.Ico 1 b).image (fun j => (1, j)) := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hm, h1, h2⟩
          have hp1 : p.1 = 1 := by rcases hcell p hm with h0 | h0 <;> omega
          have hpb := lt_rowLen_of_eq hm hp1
          exact Finset.mem_image.mpr ⟨p.2, Finset.mem_Ico.mpr ⟨h2, hpb⟩, Prod.ext hp1.symm rfl⟩
        have hcard : (μ.cells.filter fun p => 1 ≤ p.1 ∧ 1 ≤ p.2).card ≤ t3 :=
          (Finset.card_le_card hsub).trans (by
            rw [Finset.card_image_of_injective _ (fun _ _ h0 => (Prod.mk.inj h0).2), Nat.card_Ico])
        omega)
      (fun k => by
        by_cases hah : a ≤ h
        · have hc := corner_indepNumK_le μ 0 1 k
          have hsub : (μ.cells.filter fun p => 0 ≤ p.1 ∧ 1 ≤ p.2) ⊆
              ((Finset.Ico 1 a).image (fun j => (0, j))) ∪ ((Finset.Ico 1 b).image (fun j => (1, j))) := by
            intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hm, _, h2⟩
            have hp1 : p.1 < 2 := (hcell p hm).resolve_right (by omega)
            by_cases hr : p.1 = 0
            · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p.2, Finset.mem_Ico.mpr ⟨h2, lt_rowLen_of_eq hm hr⟩, Prod.ext hr.symm rfl⟩)
            · have hr1 : p.1 = 1 := by omega
              exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p.2, Finset.mem_Ico.mpr ⟨h2, lt_rowLen_of_eq hm hr1⟩, Prod.ext hr1.symm rfl⟩)
          have hcard : (μ.cells.filter fun p => 0 ≤ p.1 ∧ 1 ≤ p.2).card ≤ (a - 1) + (b - 1) :=
            (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by
              rw [Finset.card_image_of_injective _ (fun _ _ h0 => (Prod.mk.inj h0).2),
                  Finset.card_image_of_injective _ (fun _ _ h0 => (Prod.mk.inj h0).2),
                  Nat.card_Ico, Nat.card_Ico]))
          omega
        · have := hb1_r k; omega)
  · let t3 := h - 2
    let colFn : ℕ × ℕ → ℕ := fun p =>
      if p.1 = 0 then
        if p.2 = 0 then b - 1
        else if t3 = 1 then
          if p.2 = 1 then 1
          else if p.2 = 2 then 0
          else if p.2 < b then p.2 - 1
          else p.2
        else
          if p.2 = 1 then t3 - 1
          else if p.2 ≤ t3 then p.2 - 2
          else if p.2 < b then p.2 - 1
          else p.2
      else if p.1 = 1 then
        if p.2 = 0 then t3
        else if p.2 ≤ t3 then p.2 - 1
        else p.2
      else
        p.1 - 2
    let C : μ.toSimpleGraph.Coloring ℕ := Coloring.mk (fun x => colFn x.val) (by
      intro x y hxy hcol
      have hrow0_inj : ∀ j1 j2, j1 < a → j2 < a → colFn (0, j1) = colFn (0, j2) → j1 = j2 := by
        intro j1 j2 hj1 hj2 heq
        by_cases ht1 : t3 = 1 <;> (
          simp only [colFn, ht1, ↓reduceIte] at heq
          by_cases p1 : j1 = 0 <;> (
            simp only [p1, ↓reduceIte] at heq
            by_cases p2 : j2 = 0 <;> (
              simp only [p2, ↓reduceIte] at heq
              (try split_ifs at heq) <;> (dsimp [t3] at *; omega))))
      have hcol0_ne1 : ∀ j, 0 < j → j < b → colFn (0, j) ≠ colFn (1, j) := by
        intro j hj0 hjb heq
        by_cases ht1 : t3 = 1 <;> (
          simp only [colFn, ht1, show j ≠ 0 by omega, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte] at heq
          split_ifs at heq <;> (dsimp [t3] at *; omega))
      rcases (ydGraph_adj_iff μ x y).mp hxy with ⟨hne, hrow | hcolEq⟩
      · by_cases hx0 : x.val.1 = 0
        · have hy0 : y.val.1 = 0 := by omega
          have hxa := lt_rowLen_of_eq x.2 hx0
          have hya := lt_rowLen_of_eq y.2 hy0
          have hcol' : colFn (0, x.val.2) = colFn (0, y.val.2) := by
            rwa [show x.val = (0, x.val.2) from Prod.ext hx0 rfl,
                 show y.val = (0, y.val.2) from Prod.ext hy0 rfl] at hcol
          exact hne (Subtype.ext (Prod.ext hrow (hrow0_inj _ _ hxa hya hcol')))
        · by_cases hx1 : x.val.1 = 1
          · have hy1 : y.val.1 = 1 := by omega
            simp only [colFn, hx1, hy1, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte] at hcol
            have hxb := lt_rowLen_of_eq x.2 hx1
            have hyb := lt_rowLen_of_eq y.2 hy1
            have heq2 : x.val.2 = y.val.2 := by
              split_ifs at hcol <;> (dsimp [t3] at *; omega)
            exact hne (Subtype.ext (Prod.ext hrow heq2))
          · have hx2 : x.val.2 = 0 := (hcell x.val x.2).resolve_left (by omega)
            have hy2 : y.val.2 = 0 := (hcell y.val y.2).resolve_left (by omega)
            exact hne (Subtype.ext (Prod.ext hrow (by omega)))
      · by_cases hx2 : x.val.2 = 0
        · have hy2 : y.val.2 = 0 := by omega
          have hxh : x.val.1 < h := by
            have := YoungDiagram.mem_iff_lt_colLen.mp x.2; rwa [hx2] at this
          have hyh : y.val.1 < h := by
            have := YoungDiagram.mem_iff_lt_colLen.mp y.2; rwa [hy2] at this
          simp only [colFn, hx2, hy2, ↓reduceIte] at hcol
          have heq1 : x.val.1 = y.val.1 := by
            split_ifs at hcol <;> (dsimp [t3] at *; omega)
          exact hne (Subtype.ext (Prod.ext heq1 hcolEq))
        · have hx1 : x.val.1 < 2 := (hcell x.val x.2).resolve_right hx2
          have hy1 : y.val.1 < 2 := (hcell y.val y.2).resolve_right (by omega)
          have hne1 : x.val.1 ≠ y.val.1 := fun h0 => hne (Subtype.ext (Prod.ext h0 hcolEq))
          by_cases hx0 : x.val.1 = 0
          · have hy1' : y.val.1 = 1 := by omega
            have hyb := lt_rowLen_of_eq y.2 hy1'
            exact hcol0_ne1 y.val.2 (by omega) hyb (by
              rwa [show x.val = (0, y.val.2) from Prod.ext hx0 hcolEq,
                   show y.val = (1, y.val.2) from Prod.ext hy1' rfl] at hcol)
          · have hx1' : x.val.1 = 1 := by omega
            have hy0 : y.val.1 = 0 := by omega
            have hxb := lt_rowLen_of_eq x.2 hx1'
            exact hcol0_ne1 x.val.2 (by omega) hxb (by
              symm; rwa [show x.val = (1, x.val.2) from Prod.ext hx1' rfl,
                         show y.val = (0, x.val.2) from Prod.ext hy0 hcolEq.symm] at hcol))
    refine cdsColorable_of_three_tier μ C t3 (b - t3) a
      (fun t ht => by
        have hm2 : (2 + t, 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (by change 2 + t < h; omega)
        have hm1 : (1, 1 + t) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by change 1 + t < b; omega)
        let j0 := if t3 = 1 then 2 else if t = t3 - 1 then 1 else t + 2
        have hm0 : (0, j0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by
          change j0 < a; dsimp [j0]; split_ifs <;> omega)
        refine three_le_ncard_of_mem (x := ⟨(0, j0), hm0⟩) (y := ⟨(1, 1 + t), hm1⟩)
          (z := ⟨(2 + t, 0), hm2⟩) ?_ ?_ ?_ (by simp)
          (fun h0 => by have := congrArg (fun p : μ.Cell => p.val.1) h0; dsimp at this; omega) (by simp)
        · change colFn (0, j0) = t
          by_cases ht1 : t3 = 1
          · simp only [colFn, j0, ht1]; norm_num; omega
          · by_cases htl : t = t3 - 1
            · simp only [colFn, j0, ht1, htl, ↓reduceIte]; norm_num
            · have hj0 : j0 = t + 2 := by simp [j0, ht1, htl]
              rw [hj0]
              simp only [colFn, ht1, show t + 2 ≠ 0 by omega, show t + 2 ≠ 1 by omega,
                show t + 2 ≤ t3 by omega, ↓reduceIte]
              omega
        · change colFn (1, 1 + t) = t
          simp only [colFn, show (1 : ℕ) ≠ 0 by omega, show 1 + t ≠ 0 by omega,
            show 1 + t ≤ t3 by omega, ↓reduceIte]; omega
        · change colFn (2 + t, 0) = t
          simp only [colFn, show 2 + t ≠ 0 by omega, show 2 + t ≠ 1 by omega, ↓reduceIte]; omega)
      (fun t hlo hhi => by
        by_cases htb : t = b - 1
        · subst htb
          have hm0 : (0, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by change 0 < a; omega)
          have hm1 : (1, b - 1) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by change b - 1 < b; omega)
          refine two_le_ncard_of_mem (x := ⟨(0, 0), hm0⟩) (y := ⟨(1, b - 1), hm1⟩) ?_ ?_ (by simp)
          · change colFn (0, 0) = b - 1; simp [colFn]
          · change colFn (1, b - 1) = b - 1
            simp only [colFn, show (1 : ℕ) ≠ 0 by omega, show b - 1 ≠ 0 by omega,
              show ¬ b - 1 ≤ t3 by dsimp [t3]; omega, ↓reduceIte]
        · by_cases htt3 : t = t3
          · subst htt3
            let j0 := if t3 = 1 then 1 else t3 + 1
            have hm0 : (0, j0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by
              change j0 < a; dsimp [j0, t3] at *; split_ifs <;> omega)
            have hm1 : (1, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by change 0 < b; omega)
            refine two_le_ncard_of_mem (x := ⟨(0, j0), hm0⟩) (y := ⟨(1, 0), hm1⟩) ?_ ?_ (by simp)
            · change colFn (0, j0) = t3
              by_cases ht1 : t3 = 1
              · simp only [colFn, j0, ht1, ↓reduceIte]; norm_num
              · have hj0 : j0 = t3 + 1 := by simp [j0, ht1]
                rw [hj0]
                simp only [colFn, ht1, show t3 + 1 ≠ 0 by omega, show t3 + 1 ≠ 1 by omega,
                  show ¬ t3 + 1 ≤ t3 by omega, show t3 + 1 < b by dsimp [t3]; omega, ↓reduceIte]
                omega
            · change colFn (1, 0) = t3; simp [colFn]
          · have hm0 : (0, t + 1) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by change t + 1 < a; dsimp [t3] at *; omega)
            have hm1 : (1, t) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by change t < b; dsimp [t3] at *; omega)
            refine two_le_ncard_of_mem (x := ⟨(0, t + 1), hm0⟩) (y := ⟨(1, t), hm1⟩) ?_ ?_ (by simp)
            · change colFn (0, t + 1) = t
              by_cases ht1 : t3 = 1 <;> (
                simp only [colFn, ht1, show t + 1 ≠ 0 by omega, show t + 1 ≠ 1 by omega,
                  show t + 1 < b by dsimp [t3] at *; omega, ↓reduceIte]
                split_ifs <;> omega)
            · change colFn (1, t) = t
              simp only [colFn, show (1 : ℕ) ≠ 0 by omega, show t ≠ 0 by dsimp [t3] at *; omega,
                show ¬ t ≤ t3 by omega, ↓reduceIte])
      (fun t hlo hhi => by
        have hm0 : (0, t) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr hhi
        exact one_le_ncard_of_mem (x := ⟨(0, t), hm0⟩) (by
          change colFn (0, t) = t
          by_cases ht1 : t3 = 1 <;> (
            simp only [colFn, ht1, show t ≠ 0 by omega, show t ≠ 1 by omega,
              show ¬ t < b by dsimp [t3] at *; omega, ↓reduceIte]
            split_ifs <;> omega)))
      (fun x => by
        change colFn x.val < a
        rcases hcell x.val x.2 with hx1 | hx2
        · by_cases hx0 : x.val.1 = 0
          · have := lt_rowLen_of_eq x.2 hx0
            simp only [colFn, hx0, ↓reduceIte]; split_ifs <;> omega
          · have := lt_rowLen_of_eq x.2 (by omega : x.val.1 = 1)
            simp only [colFn, show x.val.1 = 1 by omega, ↓reduceIte]; split_ifs <;> omega
        · have hxh : x.val.1 < h := by
            have := YoungDiagram.mem_iff_lt_colLen.mp x.2; rwa [hx2] at this
          simp only [colFn, hx2, ↓reduceIte]; split_ifs <;> omega)
      hb3
      (fun k => by
        have hc := corner_indepNumK_le μ 2 0 k
        have hsub : (μ.cells.filter fun p => 2 ≤ p.1 ∧ 0 ≤ p.2) ⊆
            (Finset.Ico 2 h).image (fun i => (i, 0)) := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hm, h1, _⟩
          have hp2 : p.2 = 0 := (hcell p hm).resolve_left (by omega)
          have hph : p.1 < h := by
            have := YoungDiagram.mem_iff_lt_colLen.mp hm; rwa [hp2] at this
          exact Finset.mem_image.mpr ⟨p.1, Finset.mem_Ico.mpr ⟨h1, hph⟩, Prod.ext rfl hp2.symm⟩
        have hcard : (μ.cells.filter fun p => 2 ≤ p.1 ∧ 0 ≤ p.2).card ≤ t3 :=
          (Finset.card_le_card hsub).trans (by
            rw [Finset.card_image_of_injective _ (fun _ _ h0 => (Prod.mk.inj h0).1), Nat.card_Ico])
        omega)
      (fun k => by have := hb1_r k; omega)

lemma cdsColorable_of_delta1_le_three (μ : YoungDiagram)
    (h : ∃ i j : ℕ, i + j = 3 ∧ (i, j) ∉ μ) : μ.toSimpleGraph.CDSColorable := by
  rcases h with ⟨i, j, hij, hnot⟩
  have hcases : (i = 3 ∧ j = 0) ∨ (i = 2 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 0 ∧ j = 3) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine cdsColorable_of_rows_le_three μ (fun c hc => ?_)
    by_contra h3
    exact hnot (μ.isLowerSet (show (3, 0) ≤ c from ⟨by omega, Nat.zero_le _⟩) hc)
  · exact cdsColorable_of_fat_hook μ hnot
  · refine cdsColorable_transpose μ (cdsColorable_of_fat_hook μ.transpose ?_)
    intro hm
    exact hnot (YoungDiagram.mem_transpose.mp hm)
  · refine cdsColorable_transpose μ (cdsColorable_of_rows_le_three μ.transpose (fun c hc => ?_))
    by_contra h3
    have hm : (c.2, c.1) ∈ μ := YoungDiagram.mem_transpose.mp hc
    exact hnot (μ.isLowerSet (show (0, 3) ≤ (c.2, c.1) from ⟨Nat.zero_le _, by omega⟩) hm)

/-- Open frontier 1: non-rectangular, non-staircase Young diagrams with `delta_1(mu) = 4`. -/
def H1 : Prop :=
  ∀ (μ : YoungDiagram),
    (¬ ∃ a b : ℕ, ∀ c : ℕ × ℕ, c ∈ μ ↔ c.1 < a ∧ c.2 < b) →
    (¬ ∃ n : ℕ, ∀ c : ℕ × ℕ, c ∈ μ ↔ c.1 + c.2 < n) →
    (∀ i j : ℕ, i + j = 3 → (i, j) ∈ μ) →
    (∃ i j : ℕ, i + j = 4 ∧ (i, j) ∉ μ) →
    μ.toSimpleGraph.CDSColorable

/-- Open frontier 2: non-rectangular, non-staircase Young diagrams with `delta_1(mu) >= 5`. -/
def H2 : Prop :=
  ∀ (μ : YoungDiagram),
    (¬ ∃ a b : ℕ, ∀ c : ℕ × ℕ, c ∈ μ ↔ c.1 < a ∧ c.2 < b) →
    (¬ ∃ n : ℕ, ∀ c : ℕ × ℕ, c ∈ μ ↔ c.1 + c.2 < n) →
    (∀ i j : ℕ, i + j = 4 → (i, j) ∈ μ) →
    μ.toSimpleGraph.CDSColorable

theorem main : H1 → H2 → OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1.H2 := by
  intro h1 h2 μ hnonrect
  by_cases hst : ∃ n : ℕ, ∀ c : ℕ × ℕ, c ∈ μ ↔ c.1 + c.2 < n
  · rcases hst with ⟨n, hn⟩
    exact cdsColorable_staircase μ n hn
  · by_cases hd3 : ∃ i j : ℕ, i + j = 3 ∧ (i, j) ∉ μ
    · exact cdsColorable_of_delta1_le_three μ hd3
    · push Not at hd3
      by_cases hd4 : ∃ i j : ℕ, i + j = 4 ∧ (i, j) ∉ μ
      · exact h1 μ hnonrect hst hd3 hd4
      · push Not at hd4
        exact h2 μ hnonrect hst hd4

end OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R1

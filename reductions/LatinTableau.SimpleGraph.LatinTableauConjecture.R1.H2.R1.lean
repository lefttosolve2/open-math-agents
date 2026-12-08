import OMAReductions.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1
import Mathlib

-- Reduction LatinTableau.SimpleGraph.LatinTableauConjecture.R1.H2.R1 of R1.H2
-- Credit: @ChenEdward18

/-!
Reduction LatinTableau.SimpleGraph.LatinTableauConjecture.R1.H2.R1:
structural reduction of non-rectangular Young diagrams (R1.H2) after formally proving
transpose invariance, the general nested min-cut upper bound for indepNumK, and
CDS-colorability for all non-rectangular diagrams with at most 2 rows, at most 2 columns,
or of hook shape (not containing cell (1, 1)).

What is proved completely inside this file (zero sorry, standard axioms):
1. cdsColorable_of_transpose: for every Young diagram mu, mu.transpose CDS-colorable implies
   mu CDS-colorable.
2. ncard_iUnion_le_cut: for every Young diagram mu and all a b k : Nat, any union of k
   independent sets of mu.toSimpleGraph has cardinality at most
   k * (a + b) + |{x : mu.Cell | a <= x.1 /\ b <= x.2}|.
3. cdsColorable_of_le_two_rows / cdsColorable_of_le_two_cols: every non-rectangular Young
   diagram with (2, 0) not in mu or (0, 2) not in mu is CDS-colorable.
4. cdsColorable_of_hook: every non-rectangular hook Young diagram ((1, 1) not in mu) is
   CDS-colorable.

Remaining open split of R1.H2 (every remaining diagram satisfies (1, 1), (2, 0), (0, 2) in mu):
- H1: L-shaped diagrams with exactly two distinct positive row lengths.
- H2: Diagrams with at least three distinct positive row lengths.
-/

namespace OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R1

open SimpleGraph BigOperators

private theorem mod_add_eq (a s c : ℕ) (ha : a < c) (hs : s < c) :
    (a + s) % c = if a + s < c then a + s else a + s - c := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem mod_add_inj {a b s c : ℕ} (ha : a < c) (hb : b < c) (hs : s < c)
    (h : (a + s) % c = (b + s) % c) : a = b := by
  rw [mod_add_eq a s c ha hs, mod_add_eq b s c hb hs] at h
  split_ifs at h <;> omega

private theorem adj_iff (μ : YoungDiagram) (x y : μ.Cell) :
    μ.toSimpleGraph.Adj x y ↔ x ≠ y ∧ (x.val.1 = y.val.1 ∨ x.val.2 = y.val.2) := by
  change (x ≠ y ∧ ((x.val.1 = y.val.1 ∨ x.val.2 = y.val.2) ∨
    (y.val.1 = x.val.1 ∨ y.val.2 = x.val.2))) ↔ _
  grind

theorem cdsColorable_of_coloring_bound (μ : YoungDiagram)
    (C : μ.toSimpleGraph.Coloring ℕ)
    (hupper : ∀ (k : ℕ) (f : Fin k → Set μ.Cell),
      (∀ i, μ.toSimpleGraph.IsIndepSet (f i)) →
      (⋃ i, f i).ncard ≤ ∑ i < k, (C.colorClass i).ncard) :
    μ.toSimpleGraph.CDSColorable := by
  classical
  refine ⟨C, fun k => ?_⟩
  let sizes : Set ℕ :=
    {n | ∃ f : Fin k → Set μ.Cell, (∀ i, μ.toSimpleGraph.IsIndepSet (f i)) ∧ (⋃ i, f i).ncard = n}
  have hbound : BddAbove sizes := ⟨Fintype.card μ.Cell, by
    rintro n ⟨f, _, rfl⟩
    calc
      (⋃ i, f i).ncard ≤ (Set.univ : Set μ.Cell).ncard := Set.ncard_le_ncard (Set.subset_univ _)
      _ = Fintype.card μ.Cell := by simp⟩
  change _ = sSup sizes
  apply le_antisymm
  · apply le_csSup hbound
    refine ⟨fun i => C.colorClass i.val, fun i => C.isIndepSet_colorClass _, ?_⟩
    rw [Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) (by
      intro i j hij
      refine Set.disjoint_left.mpr fun x hx hy => hij (Fin.ext (hx.symm.trans hy)))]
    rw [finsum_eq_sum_of_fintype, Nat.Iio_eq_range]
    exact Fin.sum_univ_eq_sum_range (fun i => (C.colorClass i).ncard) k
  · apply csSup_le
    · exact ⟨0, fun _ => ∅, by simp⟩
    · rintro n ⟨f, hf, rfl⟩
      exact hupper k f hf

theorem cdsColorable_of_transpose (μ : YoungDiagram)
    (h : μ.transpose.toSimpleGraph.CDSColorable) :
    μ.toSimpleGraph.CDSColorable := by
  classical
  obtain ⟨C', hC'⟩ := h
  let e : μ.Cell ≃ μ.transpose.Cell :=
    { toFun := fun x => ⟨x.val.swap, by
        simpa [YoungDiagram.mem_transpose] using x.property⟩
      invFun := fun y => ⟨y.val.swap, by
        have hy := y.property
        simpa [YoungDiagram.mem_transpose] using hy⟩
      left_inv := fun x => Subtype.ext (Prod.swap_swap x.val)
      right_inv := fun y => Subtype.ext (Prod.swap_swap y.val) }
  have hAdj : ∀ x y : μ.Cell, μ.toSimpleGraph.Adj x y ↔ μ.transpose.toSimpleGraph.Adj (e x) (e y) := by
    intro x y
    rw [adj_iff, adj_iff]
    have hne : x ≠ y ↔ e x ≠ e y := e.injective.ne_iff.symm
    have h1 : (e x).val.1 = x.val.2 := rfl
    have h2 : (e x).val.2 = x.val.1 := rfl
    have h3 : (e y).val.1 = y.val.2 := rfl
    have h4 : (e y).val.2 = y.val.1 := rfl
    rw [hne, h1, h2, h3, h4, or_comm]
  let C : μ.toSimpleGraph.Coloring ℕ := Coloring.mk (fun x => C' (e x)) (by
    intro x y hxy
    exact C'.valid ((hAdj x y).mp hxy))
  have hclass (i : ℕ) : (C.colorClass i).ncard = (C'.colorClass i).ncard := by
    have himg : e '' (C.colorClass i) = C'.colorClass i := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hy
        exact ⟨e.symm y, by change C' (e (e.symm y)) = i; rw [e.apply_symm_apply]; exact hy, e.apply_symm_apply y⟩
    rw [← himg, Set.ncard_image_of_injective _ e.injective]
  refine cdsColorable_of_coloring_bound μ C fun k f hf => ?_
  have hsum : (∑ i < k, (C.colorClass i).ncard) = (∑ i < k, (C'.colorClass i).ncard) :=
    Finset.sum_congr rfl fun i _ => hclass i
  rw [hsum, hC' k]
  let g : Fin k → Set μ.transpose.Cell := fun i => e '' (f i)
  have hg : ∀ i, μ.transpose.toSimpleGraph.IsIndepSet (g i) := by
    intro i u hu v hv huv
    rcases hu with ⟨x, hx, rfl⟩
    rcases hv with ⟨y, hy, rfl⟩
    intro hadj
    exact hf i hx hy (fun hxy => huv (congrArg e hxy)) ((hAdj x y).mpr hadj)
  have hunion : (⋃ i, g i) = e '' (⋃ i, f i) := by
    ext y
    simp [g]
  have hbound : BddAbove {n | ∃ f' : Fin k → Set μ.transpose.Cell,
      (∀ i, μ.transpose.toSimpleGraph.IsIndepSet (f' i)) ∧ (⋃ i, f' i).ncard = n} :=
    ⟨Fintype.card μ.transpose.Cell, by
      rintro n ⟨f', _, rfl⟩
      calc
        (⋃ i, f' i).ncard ≤ (Set.univ : Set μ.transpose.Cell).ncard := Set.ncard_le_ncard (Set.subset_univ _)
        _ = Fintype.card μ.transpose.Cell := by simp⟩
  have hcard : (⋃ i, g i).ncard = (⋃ i, f i).ncard := by
    rw [hunion, Set.ncard_image_of_injective _ e.injective]
  rw [← hcard]
  exact le_csSup hbound ⟨g, hg, rfl⟩

theorem ncard_iUnion_le_cut (μ : YoungDiagram) (a b k : ℕ)
    (f : Fin k → Set μ.Cell) (hf : ∀ i, μ.toSimpleGraph.IsIndepSet (f i)) :
    (⋃ i, f i).ncard ≤ k * (a + b) + {x : μ.Cell | a ≤ x.val.1 ∧ b ≤ x.val.2}.ncard := by
  classical
  let R : Set μ.Cell := {x | x.val.1 < a}
  let L : Set μ.Cell := {x | x.val.2 < b}
  let T : Set μ.Cell := {x | a ≤ x.val.1 ∧ b ≤ x.val.2}
  have hsub : (⋃ i, f i) ⊆ ((⋃ i, f i ∩ R) ∪ (⋃ i, f i ∩ L)) ∪ T := by
    intro x hx
    by_cases ha : x.val.1 < a
    · rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
      exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨i, hi, ha⟩))
    · by_cases hb : x.val.2 < b
      · rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
        exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i, hi, hb⟩))
      · exact Or.inr ⟨by omega, by omega⟩
  have hR (i : Fin k) : (f i ∩ R).ncard ≤ a := by
    have hmap : ∀ x ∈ f i ∩ R, x.val.1 ∈ (Finset.range a : Set ℕ) := fun x hx => by
      simpa [Finset.mem_coe, Finset.mem_range, R] using hx.2
    have hinj : Set.InjOn (fun x : μ.Cell => x.val.1) (f i ∩ R) := by
      intro x hx y hy hxy
      by_contra hne
      exact hf i hx.1 hy.1 hne ((adj_iff μ x y).mpr ⟨hne, Or.inl hxy⟩)
    calc
      (f i ∩ R).ncard ≤ (Finset.range a : Set ℕ).ncard :=
        Set.ncard_le_ncard_of_injOn (fun x : μ.Cell => x.val.1) hmap hinj (Set.toFinite _)
      _ = a := by simp
  have hL (i : Fin k) : (f i ∩ L).ncard ≤ b := by
    have hmap : ∀ x ∈ f i ∩ L, x.val.2 ∈ (Finset.range b : Set ℕ) := fun x hx => by
      simpa [Finset.mem_coe, Finset.mem_range, L] using hx.2
    have hinj : Set.InjOn (fun x : μ.Cell => x.val.2) (f i ∩ L) := by
      intro x hx y hy hxy
      by_contra hne
      exact hf i hx.1 hy.1 hne ((adj_iff μ x y).mpr ⟨hne, Or.inr hxy⟩)
    calc
      (f i ∩ L).ncard ≤ (Finset.range b : Set ℕ).ncard :=
        Set.ncard_le_ncard_of_injOn (fun x : μ.Cell => x.val.2) hmap hinj (Set.toFinite _)
      _ = b := by simp
  have hUR : (⋃ i, f i ∩ R).ncard ≤ k * a := by
    calc
      (⋃ i, f i ∩ R).ncard ≤ ∑ i : Fin k, (f i ∩ R).ncard := Set.ncard_iUnion_le_of_fintype _
      _ ≤ ∑ _i : Fin k, a := Finset.sum_le_sum fun i _ => hR i
      _ = k * a := by simp
  have hUL : (⋃ i, f i ∩ L).ncard ≤ k * b := by
    calc
      (⋃ i, f i ∩ L).ncard ≤ ∑ i : Fin k, (f i ∩ L).ncard := Set.ncard_iUnion_le_of_fintype _
      _ ≤ ∑ _i : Fin k, b := Finset.sum_le_sum fun i _ => hL i
      _ = k * b := by simp
  calc
    (⋃ i, f i).ncard ≤ (((⋃ i, f i ∩ R) ∪ (⋃ i, f i ∩ L)) ∪ T).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ ((⋃ i, f i ∩ R) ∪ (⋃ i, f i ∩ L)).ncard + T.ncard := Set.ncard_union_le _ _
    _ ≤ ((⋃ i, f i ∩ R).ncard + (⋃ i, f i ∩ L).ncard) + T.ncard := by
      have := Set.ncard_union_le (⋃ i, f i ∩ R) (⋃ i, f i ∩ L)
      omega
    _ ≤ (k * a + k * b) + T.ncard := by omega
    _ = k * (a + b) + T.ncard := by ring

private theorem cdsColorable_of_le_two_rows (μ : YoungDiagram)
    (h_nonrect : ¬ ∃ a b : ℕ, ∀ c : ℕ × ℕ, c ∈ μ ↔ c.1 < a ∧ c.2 < b)
    (h20 : (2, 0) ∉ μ) :
    μ.toSimpleGraph.CDSColorable := by
  classical
  let c₁ : ℕ := μ.rowLen 0
  let c₂ : ℕ := μ.rowLen 1
  have hrow_lt : ∀ p : ℕ × ℕ, p ∈ μ → p.1 < 2 := by
    intro p hp
    by_contra hge
    exact h20 (μ.up_left_mem (by omega) (Nat.zero_le p.2) hp)
  have h10 : (1, 0) ∈ μ := by
    by_contra hno
    apply h_nonrect
    refine ⟨1, c₁, fun p => ?_⟩
    constructor
    · intro hp
      have hp0 : p.1 = 0 := by
        by_contra hne
        exact hno (μ.up_left_mem (by omega) (Nat.zero_le p.2) hp)
      have hj : p.2 < c₁ := by
        have : (0, p.2) ∈ μ := by rwa [← hp0]
        exact YoungDiagram.mem_iff_lt_rowLen.mp this
      exact ⟨by omega, hj⟩
    · rintro ⟨hp1, hp2⟩
      have hp0 : p.1 = 0 := by omega
      have : (0, p.2) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr hp2
      exact (Prod.ext hp0 rfl : p = (0, p.2)) ▸ this
  have hc2_pos : 0 < c₂ := YoungDiagram.mem_iff_lt_rowLen.mp h10
  have hc2_le : c₂ ≤ c₁ := μ.rowLen_anti 0 1 (by omega)
  have hc2_lt : c₂ < c₁ := by
    by_contra hge
    have heq : c₁ = c₂ := by omega
    apply h_nonrect
    refine ⟨2, c₁, fun p => ?_⟩
    constructor
    · intro hp
      have hp1 : p.1 < 2 := hrow_lt p hp
      have hp2 : p.2 < c₁ := by
        have hlen : p.2 < μ.rowLen p.1 := YoungDiagram.mem_iff_lt_rowLen.mp hp
        have h01 : p.1 = 0 ∨ p.1 = 1 := by omega
        rcases h01 with h0 | h1
        · rw [h0] at hlen; exact hlen
        · rw [h1] at hlen; change p.2 < c₂ at hlen; omega
      exact ⟨hp1, hp2⟩
    · rintro ⟨hp1, hp2⟩
      have h01 : p.1 = 0 ∨ p.1 = 1 := by omega
      rcases h01 with h0 | h1
      · have : (0, p.2) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr hp2
        exact (Prod.ext h0 rfl : p = (0, p.2)) ▸ this
      · have : (1, p.2) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by change p.2 < c₂; omega)
        exact (Prod.ext h1 rfl : p = (1, p.2)) ▸ this
  have hcell_bound : ∀ x : μ.Cell, (x.val.1 = 0 ∧ x.val.2 < c₁) ∨ (x.val.1 = 1 ∧ x.val.2 < c₂) := by
    intro x
    have hx1 : x.val.1 < 2 := hrow_lt x.val x.property
    have hx2 : x.val.2 < μ.rowLen x.val.1 := YoungDiagram.mem_iff_lt_rowLen.mp x.property
    by_cases h0 : x.val.1 = 0
    · left; exact ⟨h0, by rwa [h0] at hx2⟩
    · right; have h1 : x.val.1 = 1 := by omega
      exact ⟨h1, by rwa [h1] at hx2⟩
  let colFn : μ.Cell → ℕ := fun x => if x.val.1 = 0 then (x.val.2 + c₂) % c₁ else x.val.2
  let C : μ.toSimpleGraph.Coloring ℕ := Coloring.mk colFn (by
    intro x y hxy hcol
    obtain ⟨hne, hrc⟩ := (adj_iff μ x y).mp hxy
    have hxb := hcell_bound x
    have hyb := hcell_bound y
    apply hne
    apply Subtype.ext
    rcases hrc with hrow | hcol_eq
    · rcases hxb with ⟨hx0, hxj⟩ | ⟨hx1, hxj⟩
      · have hy0 : y.val.1 = 0 := by omega
        have hyj : y.val.2 < c₁ := by rcases hyb with ⟨_, h⟩ | ⟨h, _⟩; exact h; omega
        have hmod : (x.val.2 + c₂) % c₁ = (y.val.2 + c₂) % c₁ := by
          dsimp only [colFn] at hcol; simp only [hx0, hy0, ↓reduceIte] at hcol; exact hcol
        have hjeq : x.val.2 = y.val.2 := mod_add_inj hxj hyj hc2_lt hmod
        exact Prod.ext hrow hjeq
      · have hy1 : y.val.1 = 1 := by omega
        have hjeq : x.val.2 = y.val.2 := by
          dsimp only [colFn] at hcol
          simp only [show x.val.1 ≠ 0 by omega, show y.val.1 ≠ 0 by omega, ↓reduceIte] at hcol
          exact hcol
        exact Prod.ext hrow hjeq
    · rcases hxb with ⟨hx0, hxj⟩ | ⟨hx1, hxj⟩
      · rcases hyb with ⟨hy0, hyj⟩ | ⟨hy1, hyj⟩
        · exact Prod.ext (by omega) hcol_eq
        · have hmod : (x.val.2 + c₂) % c₁ = y.val.2 := by
            dsimp only [colFn] at hcol
            simp only [hx0, show y.val.1 ≠ 0 by omega, ↓reduceIte] at hcol; exact hcol
          rw [mod_add_eq x.val.2 c₂ c₁ hxj hc2_lt] at hmod
          split_ifs at hmod <;> omega
      · rcases hyb with ⟨hy0, hyj⟩ | ⟨hy1, hyj⟩
        · have hmod : x.val.2 = (y.val.2 + c₂) % c₁ := by
            dsimp only [colFn] at hcol
            simp only [show x.val.1 ≠ 0 by omega, hy0, ↓reduceIte] at hcol; exact hcol
          rw [mod_add_eq y.val.2 c₂ c₁ hyj hc2_lt] at hmod
          split_ifs at hmod <;> omega
        · exact Prod.ext (by omega) hcol_eq)
  have hcard_lt (t : ℕ) (ht : t < c₂) : (C.colorClass t).ncard = 2 := by
    let x0 : μ.Cell := ⟨(0, c₁ - c₂ + t), YoungDiagram.mem_iff_lt_rowLen.mpr (by change c₁ - c₂ + t < c₁; omega)⟩
    let x1 : μ.Cell := ⟨(1, t), YoungDiagram.mem_iff_lt_rowLen.mpr (by change t < c₂; omega)⟩
    have hset : C.colorClass t = {x0, x1} := by
      ext x
      simp only [Coloring.colorClass, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hx
        rcases hcell_bound x with ⟨hx0, hxj⟩ | ⟨hx1, hxj⟩
        · left
          have hmod : (x.val.2 + c₂) % c₁ = t := by
            change colFn x = t at hx; dsimp only [colFn] at hx; simp only [hx0, ↓reduceIte] at hx; exact hx
          rw [mod_add_eq x.val.2 c₂ c₁ hxj hc2_lt] at hmod
          apply Subtype.ext
          exact Prod.ext hx0 (by change x.val.2 = c₁ - c₂ + t; split_ifs at hmod <;> omega)
        · right
          have hjeq : x.val.2 = t := by
            change colFn x = t at hx; dsimp only [colFn] at hx
            simp only [show x.val.1 ≠ 0 by omega, ↓reduceIte] at hx; exact hx
          apply Subtype.ext
          exact Prod.ext hx1 hjeq
      · rintro (rfl | rfl)
        · change (c₁ - c₂ + t + c₂) % c₁ = t
          rw [mod_add_eq (c₁ - c₂ + t) c₂ c₁ (by omega) hc2_lt]
          split_ifs <;> omega
        · change t = t; rfl
    have hne : x0 ≠ x1 := by
      intro h
      have := congrArg (fun z : μ.Cell => z.val.1) h
      simp [x0, x1] at this
    rw [hset, Set.ncard_pair hne]
  have hcard_mid (t : ℕ) (ht1 : c₂ ≤ t) (ht2 : t < c₁) : (C.colorClass t).ncard = 1 := by
    let x0 : μ.Cell := ⟨(0, t - c₂), YoungDiagram.mem_iff_lt_rowLen.mpr (by change t - c₂ < c₁; omega)⟩
    have hset : C.colorClass t = {x0} := by
      ext x
      simp only [Coloring.colorClass, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro hx
        rcases hcell_bound x with ⟨hx0, hxj⟩ | ⟨hx1, hxj⟩
        · have hmod : (x.val.2 + c₂) % c₁ = t := by
            change colFn x = t at hx; dsimp only [colFn] at hx; simp only [hx0, ↓reduceIte] at hx; exact hx
          rw [mod_add_eq x.val.2 c₂ c₁ hxj hc2_lt] at hmod
          apply Subtype.ext
          exact Prod.ext hx0 (by change x.val.2 = t - c₂; split_ifs at hmod <;> omega)
        · have hjeq : x.val.2 = t := by
            change colFn x = t at hx; dsimp only [colFn] at hx
            simp only [show x.val.1 ≠ 0 by omega, ↓reduceIte] at hx; exact hx
          omega
      · rintro rfl
        change (t - c₂ + c₂) % c₁ = t
        rw [mod_add_eq (t - c₂) c₂ c₁ (by omega) hc2_lt]
        split_ifs <;> omega
    rw [hset, Set.ncard_singleton]
  have hsum_le_c2 (k : ℕ) (hk : k ≤ c₂) : (∑ i < k, (C.colorClass i).ncard) = 2 * k := by
    rw [Nat.Iio_eq_range]
    calc
      (∑ i ∈ Finset.range k, (C.colorClass i).ncard) = ∑ _i ∈ Finset.range k, 2 :=
        Finset.sum_congr rfl fun i hi => hcard_lt i (by have := Finset.mem_range.mp hi; omega)
      _ = 2 * k := by simp [mul_comm]
  have hsum_mid (k : ℕ) (hk1 : c₂ ≤ k) (hk2 : k ≤ c₁) : (∑ i < k, (C.colorClass i).ncard) = k + c₂ := by
    have hsplit : Finset.range k = Finset.range c₂ ∪ Finset.Ico c₂ k := by
      ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range c₂) (Finset.Ico c₂ k) := by
      rw [Finset.disjoint_left]; intro i hi1 hi2
      have := Finset.mem_range.mp hi1; have := (Finset.mem_Ico.mp hi2).1; omega
    rw [Nat.Iio_eq_range, hsplit, Finset.sum_union hdisj]
    have hs1 : (∑ i ∈ Finset.range c₂, (C.colorClass i).ncard) = 2 * c₂ := by
      rw [← Nat.Iio_eq_range]; exact hsum_le_c2 c₂ le_rfl
    have hs2 : (∑ i ∈ Finset.Ico c₂ k, (C.colorClass i).ncard) = k - c₂ := by
      calc
        (∑ i ∈ Finset.Ico c₂ k, (C.colorClass i).ncard) = ∑ _i ∈ Finset.Ico c₂ k, 1 :=
          Finset.sum_congr rfl fun i hi => hcard_mid i (Finset.mem_Ico.mp hi).1 (by have := (Finset.mem_Ico.mp hi).2; omega)
        _ = k - c₂ := by simp
    omega
  have hcard_row1 : {x : μ.Cell | 1 ≤ x.val.1 ∧ 0 ≤ x.val.2}.ncard ≤ c₂ := by
    have hmap : ∀ x ∈ ({x : μ.Cell | 1 ≤ x.val.1 ∧ 0 ≤ x.val.2} : Set μ.Cell),
        x.val.2 ∈ (Finset.range c₂ : Set ℕ) := by
      intro x hx
      have hx1_ge : 1 ≤ x.val.1 := hx.1
      rcases hcell_bound x with ⟨hx0, _⟩ | ⟨_, hxj⟩
      · omega
      · simpa [Finset.mem_coe, Finset.mem_range] using hxj
    have hinj : Set.InjOn (fun x : μ.Cell => x.val.2) {x : μ.Cell | 1 ≤ x.val.1 ∧ 0 ≤ x.val.2} := by
      intro x hx y hy hxy
      dsimp only at hxy
      have hx1_ge : 1 ≤ x.val.1 := hx.1
      have hy1_ge : 1 ≤ y.val.1 := hy.1
      rcases hcell_bound x with ⟨hx0, _⟩ | ⟨hx1, _⟩
      · omega
      · rcases hcell_bound y with ⟨hy0, _⟩ | ⟨hy1, _⟩
        · omega
        · exact Subtype.ext (Prod.ext (by omega) hxy)
    calc
      {x : μ.Cell | 1 ≤ x.val.1 ∧ 0 ≤ x.val.2}.ncard ≤ (Finset.range c₂ : Set ℕ).ncard :=
        Set.ncard_le_ncard_of_injOn (fun x : μ.Cell => x.val.2) hmap hinj (Set.toFinite _)
      _ = c₂ := by simp
  have hcard_all : {x : μ.Cell | 0 ≤ x.val.1 ∧ 0 ≤ x.val.2}.ncard ≤ c₁ + c₂ := by
    have hsub : {x : μ.Cell | 0 ≤ x.val.1 ∧ 0 ≤ x.val.2} ⊆
        {x : μ.Cell | x.val.1 = 0} ∪ {x : μ.Cell | 1 ≤ x.val.1 ∧ 0 ≤ x.val.2} := by
      intro x _
      by_cases h0 : x.val.1 = 0
      · exact Or.inl h0
      · exact Or.inr ⟨by omega, Nat.zero_le _⟩
    have hrow0 : {x : μ.Cell | x.val.1 = 0}.ncard ≤ c₁ := by
      have hmap : ∀ x ∈ ({x : μ.Cell | x.val.1 = 0} : Set μ.Cell),
          x.val.2 ∈ (Finset.range c₁ : Set ℕ) := by
        intro x hx
        rcases hcell_bound x with ⟨_, hxj⟩ | ⟨hx1, _⟩
        · simpa [Finset.mem_coe, Finset.mem_range] using hxj
        · exact absurd hx (by simp [hx1])
      have hinj : Set.InjOn (fun x : μ.Cell => x.val.2) {x : μ.Cell | x.val.1 = 0} := by
        intro x hx y hy hxy
        exact Subtype.ext (Prod.ext (hx.trans hy.symm) hxy)
      calc
        {x : μ.Cell | x.val.1 = 0}.ncard ≤ (Finset.range c₁ : Set ℕ).ncard :=
          Set.ncard_le_ncard_of_injOn (fun x : μ.Cell => x.val.2) hmap hinj (Set.toFinite _)
        _ = c₁ := by simp
    calc
      {x : μ.Cell | 0 ≤ x.val.1 ∧ 0 ≤ x.val.2}.ncard
          ≤ ({x : μ.Cell | x.val.1 = 0} ∪ {x : μ.Cell | 1 ≤ x.val.1 ∧ 0 ≤ x.val.2}).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ {x : μ.Cell | x.val.1 = 0}.ncard + {x : μ.Cell | 1 ≤ x.val.1 ∧ 0 ≤ x.val.2}.ncard :=
        Set.ncard_union_le _ _
      _ ≤ c₁ + c₂ := by omega
  refine cdsColorable_of_coloring_bound μ C fun k f hf => ?_
  by_cases hk1 : k ≤ c₂
  · rw [hsum_le_c2 k hk1]
    have hcut := ncard_iUnion_le_cut μ 2 0 k f hf
    have hemp : {x : μ.Cell | 2 ≤ x.val.1 ∧ 0 ≤ x.val.2} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hx, _⟩; have := hrow_lt x.val x.property; omega
    rw [hemp, Set.ncard_empty] at hcut
    omega
  · by_cases hk2 : k ≤ c₁
    · rw [hsum_mid k (by omega) hk2]
      have hcut := ncard_iUnion_le_cut μ 1 0 k f hf
      omega
    · have hcut := ncard_iUnion_le_cut μ 0 0 k f hf
      have hge : c₁ + c₂ ≤ ∑ i < k, (C.colorClass i).ncard := by
        have h1 : (∑ i < c₁, (C.colorClass i).ncard) = c₁ + c₂ := hsum_mid c₁ (by omega) le_rfl
        have h2 : (∑ i < c₁, (C.colorClass i).ncard) ≤ ∑ i < k, (C.colorClass i).ncard := by
          rw [Nat.Iio_eq_range, Nat.Iio_eq_range]
          exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
        omega
      omega

private theorem cdsColorable_of_le_two_cols (μ : YoungDiagram)
    (h_nonrect : ¬ ∃ a b : ℕ, ∀ c : ℕ × ℕ, c ∈ μ ↔ c.1 < a ∧ c.2 < b)
    (h02 : (0, 2) ∉ μ) :
    μ.toSimpleGraph.CDSColorable := by
  apply cdsColorable_of_transpose
  apply cdsColorable_of_le_two_rows
  · intro ⟨a, b, hab⟩
    apply h_nonrect
    refine ⟨b, a, fun c => ?_⟩
    have h := hab c.swap
    simpa [YoungDiagram.mem_transpose, Prod.swap, and_comm] using h
  · simpa [YoungDiagram.mem_transpose] using h02

private theorem cdsColorable_of_hook_le (μ : YoungDiagram)
    (h11 : (1, 1) ∉ μ) (h20 : (2, 0) ∈ μ) (h02 : (0, 2) ∈ μ)
    (hle : μ.colLen 0 ≤ μ.rowLen 0) :
    μ.toSimpleGraph.CDSColorable := by
  classical
  let c : ℕ := μ.rowLen 0
  let r : ℕ := μ.colLen 0
  have hc_ge : 3 ≤ c := by
    have : 2 < μ.rowLen 0 := YoungDiagram.mem_iff_lt_rowLen.mp h02
    exact this
  have hr_ge : 3 ≤ r := by
    have : 2 < μ.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp h20
    exact this
  have hcell_bound : ∀ x : μ.Cell, (x.val.1 = 0 ∧ x.val.2 < c) ∨ (1 ≤ x.val.1 ∧ x.val.1 < r ∧ x.val.2 = 0) := by
    intro x
    have hx_mem : (x.val.1, x.val.2) ∈ μ := x.property
    by_cases h0 : x.val.1 = 0
    · left
      have hx2 : x.val.2 < c := by
        have : (0, x.val.2) ∈ μ := h0 ▸ hx_mem
        exact YoungDiagram.mem_iff_lt_rowLen.mp this
      exact ⟨h0, hx2⟩
    · right
      have hj0 : x.val.2 = 0 := by
        by_contra hjne
        exact h11 (μ.up_left_mem (by omega) (by omega) hx_mem)
      have hi : x.val.1 < r := by
        have : (x.val.1, 0) ∈ μ := hj0 ▸ hx_mem
        exact YoungDiagram.mem_iff_lt_colLen.mp this
      exact ⟨by omega, hi, hj0⟩
  let colFn : μ.Cell → ℕ := fun x => if x.val.1 = 0 then (x.val.2 + (r - 1)) % c else x.val.1 - 1
  have hr1_lt : r - 1 < c := by omega
  let C : μ.toSimpleGraph.Coloring ℕ := Coloring.mk colFn (by
    intro x y hxy hcol
    obtain ⟨hne, hrc⟩ := (adj_iff μ x y).mp hxy
    have hxb := hcell_bound x
    have hyb := hcell_bound y
    apply hne
    apply Subtype.ext
    rcases hrc with hrow | hcol_eq
    · rcases hxb with ⟨hx0, hxj⟩ | ⟨hx1, hxr, hxj0⟩
      · have hy0 : y.val.1 = 0 := by omega
        have hyj : y.val.2 < c := by rcases hyb with ⟨_, h⟩ | ⟨h, _, _⟩; exact h; omega
        have hmod : (x.val.2 + (r - 1)) % c = (y.val.2 + (r - 1)) % c := by
          dsimp only [colFn] at hcol; simp only [hx0, hy0, ↓reduceIte] at hcol; exact hcol
        exact Prod.ext hrow (mod_add_inj hxj hyj hr1_lt hmod)
      · rcases hyb with ⟨hy0, _⟩ | ⟨hy1, _, hyj0⟩
        · omega
        · exact Prod.ext hrow (by omega)
    · rcases hxb with ⟨hx0, hxj⟩ | ⟨hx1, hxr, hxj0⟩
      · rcases hyb with ⟨hy0, _⟩ | ⟨hy1, hyr, hyj0⟩
        · exact Prod.ext (by omega) hcol_eq
        · have hx_j0 : x.val.2 = 0 := by omega
          have hmod : (0 + (r - 1)) % c = y.val.1 - 1 := by
            dsimp only [colFn] at hcol
            simp only [hx0, hx_j0, show y.val.1 ≠ 0 by omega, ↓reduceIte] at hcol; exact hcol
          rw [Nat.mod_eq_of_lt (by omega)] at hmod
          omega
      · rcases hyb with ⟨hy0, _⟩ | ⟨hy1, hyr, hyj0⟩
        · have hy_j0 : y.val.2 = 0 := by omega
          have hmod : x.val.1 - 1 = (0 + (r - 1)) % c := by
            dsimp only [colFn] at hcol
            simp only [hy0, hy_j0, show x.val.1 ≠ 0 by omega, ↓reduceIte] at hcol; exact hcol
          rw [Nat.mod_eq_of_lt (by omega)] at hmod
          omega
        · have heq : x.val.1 - 1 = y.val.1 - 1 := by
            dsimp only [colFn] at hcol
            simp only [show x.val.1 ≠ 0 by omega, show y.val.1 ≠ 0 by omega, ↓reduceIte] at hcol
            exact hcol
          exact Prod.ext (by omega) hcol_eq)
  have hcard_lt (t : ℕ) (ht : t < r - 1) : (C.colorClass t).ncard = 2 := by
    let x0 : μ.Cell := ⟨(0, c - (r - 1) + t), YoungDiagram.mem_iff_lt_rowLen.mpr (by change c - (r - 1) + t < c; omega)⟩
    let x1 : μ.Cell := ⟨(t + 1, 0), YoungDiagram.mem_iff_lt_colLen.mpr (by change t + 1 < r; omega)⟩
    have hset : C.colorClass t = {x0, x1} := by
      ext x
      simp only [Coloring.colorClass, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hx
        rcases hcell_bound x with ⟨hx0, hxj⟩ | ⟨hx1, hxr, hxj0⟩
        · left
          have hmod : (x.val.2 + (r - 1)) % c = t := by
            change colFn x = t at hx; dsimp only [colFn] at hx; simp only [hx0, ↓reduceIte] at hx; exact hx
          rw [mod_add_eq x.val.2 (r - 1) c hxj hr1_lt] at hmod
          apply Subtype.ext
          exact Prod.ext hx0 (by change x.val.2 = c - (r - 1) + t; split_ifs at hmod <;> omega)
        · right
          have hieq : x.val.1 - 1 = t := by
            change colFn x = t at hx; dsimp only [colFn] at hx
            simp only [show x.val.1 ≠ 0 by omega, ↓reduceIte] at hx; exact hx
          apply Subtype.ext
          exact Prod.ext (by change x.val.1 = t + 1; omega) hxj0
      · rintro (rfl | rfl)
        · change (c - (r - 1) + t + (r - 1)) % c = t
          rw [mod_add_eq (c - (r - 1) + t) (r - 1) c (by omega) hr1_lt]
          split_ifs <;> omega
        · change t + 1 - 1 = t; omega
    have hne : x0 ≠ x1 := by
      intro h
      have := congrArg (fun z : μ.Cell => z.val.1) h
      simp [x0, x1] at this
    rw [hset, Set.ncard_pair hne]
  have hcard_mid (t : ℕ) (ht1 : r - 1 ≤ t) (ht2 : t < c) : (C.colorClass t).ncard = 1 := by
    let x0 : μ.Cell := ⟨(0, t - (r - 1)), YoungDiagram.mem_iff_lt_rowLen.mpr (by change t - (r - 1) < c; omega)⟩
    have hset : C.colorClass t = {x0} := by
      ext x
      simp only [Coloring.colorClass, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro hx
        rcases hcell_bound x with ⟨hx0, hxj⟩ | ⟨hx1, hxr, _⟩
        · have hmod : (x.val.2 + (r - 1)) % c = t := by
            change colFn x = t at hx; dsimp only [colFn] at hx; simp only [hx0, ↓reduceIte] at hx; exact hx
          rw [mod_add_eq x.val.2 (r - 1) c hxj hr1_lt] at hmod
          apply Subtype.ext
          exact Prod.ext hx0 (by change x.val.2 = t - (r - 1); split_ifs at hmod <;> omega)
        · have hieq : x.val.1 - 1 = t := by
            change colFn x = t at hx; dsimp only [colFn] at hx
            simp only [show x.val.1 ≠ 0 by omega, ↓reduceIte] at hx; exact hx
          omega
      · rintro rfl
        change (t - (r - 1) + (r - 1)) % c = t
        rw [mod_add_eq (t - (r - 1)) (r - 1) c (by omega) hr1_lt]
        split_ifs <;> omega
    rw [hset, Set.ncard_singleton]
  have hsum_le (k : ℕ) (hk : k ≤ r - 1) : (∑ i < k, (C.colorClass i).ncard) = 2 * k := by
    rw [Nat.Iio_eq_range]
    calc
      (∑ i ∈ Finset.range k, (C.colorClass i).ncard) = ∑ _i ∈ Finset.range k, 2 :=
        Finset.sum_congr rfl fun i hi => hcard_lt i (by have := Finset.mem_range.mp hi; omega)
      _ = 2 * k := by simp [mul_comm]
  have hsum_mid (k : ℕ) (hk1 : r - 1 ≤ k) (hk2 : k ≤ c) : (∑ i < k, (C.colorClass i).ncard) = k + (r - 1) := by
    have hsplit : Finset.range k = Finset.range (r - 1) ∪ Finset.Ico (r - 1) k := by
      ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (r - 1)) (Finset.Ico (r - 1) k) := by
      rw [Finset.disjoint_left]; intro i hi1 hi2
      have := Finset.mem_range.mp hi1; have := (Finset.mem_Ico.mp hi2).1; omega
    rw [Nat.Iio_eq_range, hsplit, Finset.sum_union hdisj]
    have hs1 : (∑ i ∈ Finset.range (r - 1), (C.colorClass i).ncard) = 2 * (r - 1) := by
      rw [← Nat.Iio_eq_range]; exact hsum_le (r - 1) le_rfl
    have hs2 : (∑ i ∈ Finset.Ico (r - 1) k, (C.colorClass i).ncard) = k - (r - 1) := by
      calc
        (∑ i ∈ Finset.Ico (r - 1) k, (C.colorClass i).ncard) = ∑ _i ∈ Finset.Ico (r - 1) k, 1 :=
          Finset.sum_congr rfl fun i hi => hcard_mid i (Finset.mem_Ico.mp hi).1 (by have := (Finset.mem_Ico.mp hi).2; omega)
        _ = k - (r - 1) := by simp
    omega
  have hcard_tail : {x : μ.Cell | 1 ≤ x.val.1 ∧ 0 ≤ x.val.2}.ncard ≤ r - 1 := by
    have hmap : ∀ x ∈ ({x : μ.Cell | 1 ≤ x.val.1 ∧ 0 ≤ x.val.2} : Set μ.Cell),
        x.val.1 - 1 ∈ (Finset.range (r - 1) : Set ℕ) := by
      intro x hx
      have hx1_ge : 1 ≤ x.val.1 := hx.1
      rcases hcell_bound x with ⟨hx0, _⟩ | ⟨hx1, hxr, _⟩
      · omega
      · simpa [Finset.mem_coe, Finset.mem_range] using (show x.val.1 - 1 < r - 1 by omega)
    have hinj : Set.InjOn (fun x : μ.Cell => x.val.1 - 1) {x : μ.Cell | 1 ≤ x.val.1 ∧ 0 ≤ x.val.2} := by
      intro x hx y hy hxy
      dsimp only at hxy
      have hx1_ge : 1 ≤ x.val.1 := hx.1
      have hy1_ge : 1 ≤ y.val.1 := hy.1
      rcases hcell_bound x with ⟨hx0, _⟩ | ⟨hx1, _, hxj0⟩
      · omega
      · rcases hcell_bound y with ⟨hy0, _⟩ | ⟨hy1, _, hyj0⟩
        · omega
        · exact Subtype.ext (Prod.ext (by omega) (by omega))
    calc
      {x : μ.Cell | 1 ≤ x.val.1 ∧ 0 ≤ x.val.2}.ncard ≤ (Finset.range (r - 1) : Set ℕ).ncard :=
        Set.ncard_le_ncard_of_injOn (fun x : μ.Cell => x.val.1 - 1) hmap hinj (Set.toFinite _)
      _ = r - 1 := by simp
  have hcard_all : {x : μ.Cell | 0 ≤ x.val.1 ∧ 0 ≤ x.val.2}.ncard ≤ c + (r - 1) := by
    have hsub : {x : μ.Cell | 0 ≤ x.val.1 ∧ 0 ≤ x.val.2} ⊆
        {x : μ.Cell | x.val.1 = 0} ∪ {x : μ.Cell | 1 ≤ x.val.1 ∧ 0 ≤ x.val.2} := by
      intro x _
      by_cases h0 : x.val.1 = 0
      · exact Or.inl h0
      · exact Or.inr ⟨by omega, Nat.zero_le _⟩
    have hrow0 : {x : μ.Cell | x.val.1 = 0}.ncard ≤ c := by
      have hmap : ∀ x ∈ ({x : μ.Cell | x.val.1 = 0} : Set μ.Cell),
          x.val.2 ∈ (Finset.range c : Set ℕ) := by
        intro x hx
        rcases hcell_bound x with ⟨_, hxj⟩ | ⟨hx1, _, _⟩
        · simpa [Finset.mem_coe, Finset.mem_range] using hxj
        · exact absurd hx (by simp; omega)
      have hinj : Set.InjOn (fun x : μ.Cell => x.val.2) {x : μ.Cell | x.val.1 = 0} := by
        intro x hx y hy hxy
        exact Subtype.ext (Prod.ext (hx.trans hy.symm) hxy)
      calc
        {x : μ.Cell | x.val.1 = 0}.ncard ≤ (Finset.range c : Set ℕ).ncard :=
          Set.ncard_le_ncard_of_injOn (fun x : μ.Cell => x.val.2) hmap hinj (Set.toFinite _)
        _ = c := by simp
    calc
      {x : μ.Cell | 0 ≤ x.val.1 ∧ 0 ≤ x.val.2}.ncard
          ≤ ({x : μ.Cell | x.val.1 = 0} ∪ {x : μ.Cell | 1 ≤ x.val.1 ∧ 0 ≤ x.val.2}).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ {x : μ.Cell | x.val.1 = 0}.ncard + {x : μ.Cell | 1 ≤ x.val.1 ∧ 0 ≤ x.val.2}.ncard :=
        Set.ncard_union_le _ _
      _ ≤ c + (r - 1) := by omega
  refine cdsColorable_of_coloring_bound μ C fun k f hf => ?_
  by_cases hk1 : k ≤ r - 1
  · rw [hsum_le k hk1]
    have hcut := ncard_iUnion_le_cut μ 1 1 k f hf
    have hemp : {x : μ.Cell | 1 ≤ x.val.1 ∧ 1 ≤ x.val.2} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hx1, hx2⟩
      exact h11 (μ.up_left_mem hx1 hx2 x.property)
    rw [hemp, Set.ncard_empty] at hcut
    omega
  · by_cases hk2 : k ≤ c
    · rw [hsum_mid k (by omega) hk2]
      have hcut := ncard_iUnion_le_cut μ 1 0 k f hf
      omega
    · have hcut := ncard_iUnion_le_cut μ 0 0 k f hf
      have hge : c + (r - 1) ≤ ∑ i < k, (C.colorClass i).ncard := by
        have h1 : (∑ i < c, (C.colorClass i).ncard) = c + (r - 1) := hsum_mid c (by omega) le_rfl
        have h2 : (∑ i < c, (C.colorClass i).ncard) ≤ ∑ i < k, (C.colorClass i).ncard := by
          rw [Nat.Iio_eq_range, Nat.Iio_eq_range]
          exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
        omega
      omega

private theorem cdsColorable_of_hook (μ : YoungDiagram)
    (h11 : (1, 1) ∉ μ) (h20 : (2, 0) ∈ μ) (h02 : (0, 2) ∈ μ) :
    μ.toSimpleGraph.CDSColorable := by
  by_cases hle : μ.colLen 0 ≤ μ.rowLen 0
  · exact cdsColorable_of_hook_le μ h11 h20 h02 hle
  · apply cdsColorable_of_transpose
    apply cdsColorable_of_hook_le
    · simpa [YoungDiagram.mem_transpose] using h11
    · simpa [YoungDiagram.mem_transpose] using h02
    · simpa [YoungDiagram.mem_transpose] using h20
    · simp only [YoungDiagram.colLen_transpose, YoungDiagram.rowLen_transpose]
      omega

/-- Non-rectangular Young diagrams containing (1, 1), (2, 0), (0, 2) with exactly two distinct
positive row lengths (non-trivial L-shapes). -/
def H1 : Prop :=
  ∀ (μ : YoungDiagram), (1, 1) ∈ μ → (2, 0) ∈ μ → (0, 2) ∈ μ →
    (∃ r₁ r₂ c₁ c₂ : ℕ, 1 ≤ r₁ ∧ 1 ≤ r₂ ∧ 1 ≤ c₂ ∧ c₂ < c₁ ∧
      ∀ p : ℕ × ℕ, p ∈ μ ↔ (p.1 < r₁ ∧ p.2 < c₁) ∨ (r₁ ≤ p.1 ∧ p.1 < r₁ + r₂ ∧ p.2 < c₂)) →
    μ.toSimpleGraph.CDSColorable

/-- Non-rectangular Young diagrams containing (1, 1), (2, 0), (0, 2) with at least three
distinct positive row lengths. -/
def H2 : Prop :=
  ∀ (μ : YoungDiagram), (1, 1) ∈ μ → (2, 0) ∈ μ → (0, 2) ∈ μ →
    (∃ i₁ i₂ i₃ : ℕ, 0 < μ.rowLen i₃ ∧ μ.rowLen i₃ < μ.rowLen i₂ ∧ μ.rowLen i₂ < μ.rowLen i₁) →
    μ.toSimpleGraph.CDSColorable

theorem main : H1 → H2 → OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1.H2 := by
  classical
  intro h1 h2 μ h_nonrect
  by_cases h20 : (2, 0) ∈ μ
  · by_cases h02 : (0, 2) ∈ μ
    · by_cases h11 : (1, 1) ∈ μ
      · let R : ℕ := μ.colLen 0
        let c₁ : ℕ := μ.rowLen 0
        have hR_ge : 3 ≤ R := YoungDiagram.mem_iff_lt_colLen.mp h20
        have hc1_ge : 3 ≤ c₁ := YoungDiagram.mem_iff_lt_rowLen.mp h02
        have hex : ∃ i : ℕ, i < R ∧ μ.rowLen i < c₁ := by
          by_contra hall
          push Not at hall
          apply h_nonrect
          refine ⟨R, c₁, fun p => ?_⟩
          constructor
          · intro hp
            have hp1 : p.1 < R := YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le p.2) hp)
            have hp2 : p.2 < c₁ := by
              have hlen : p.2 < μ.rowLen p.1 := YoungDiagram.mem_iff_lt_rowLen.mp hp
              have hle : μ.rowLen p.1 ≤ c₁ := μ.rowLen_anti 0 p.1 (Nat.zero_le _)
              omega
            exact ⟨hp1, hp2⟩
          · rintro ⟨hp1, hp2⟩
            have hge : c₁ ≤ μ.rowLen p.1 := hall p.1 hp1
            exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
        let r₁ : ℕ := Nat.find hex
        have hr1_spec : r₁ < R ∧ μ.rowLen r₁ < c₁ := Nat.find_spec hex
        have hr1_pos : 1 ≤ r₁ := by
          by_contra h0
          have hr1_eq : r₁ = 0 := by omega
          have := hr1_spec.2
          rw [hr1_eq] at this
          exact lt_irrefl c₁ this
        let c₂ : ℕ := μ.rowLen r₁
        have hc2_pos : 1 ≤ c₂ := by
          have hr1_mem : (r₁, 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr hr1_spec.1
          exact YoungDiagram.mem_iff_lt_rowLen.mp hr1_mem
        have hc2_lt : c₂ < c₁ := hr1_spec.2
        by_cases hex3 : ∃ i₃ : ℕ, i₃ < R ∧ μ.rowLen i₃ < c₂
        · obtain ⟨i₃, hi3_lt, hi3_len⟩ := hex3
          have hi3_pos : 0 < μ.rowLen i₃ := by
            have hmem : (i₃, 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr hi3_lt
            exact YoungDiagram.mem_iff_lt_rowLen.mp hmem
          exact h2 μ h11 h20 h02 ⟨0, r₁, i₃, hi3_pos, hi3_len, hc2_lt⟩
        · push Not at hex3
          apply h1 μ h11 h20 h02
          refine ⟨r₁, R - r₁, c₁, c₂, hr1_pos, by omega, hc2_pos, hc2_lt, fun p => ?_⟩
          have hr_add : r₁ + (R - r₁) = R := by omega
          rw [hr_add]
          constructor
          · intro hp
            have hpR : p.1 < R := YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le p.2) hp)
            have hplen : p.2 < μ.rowLen p.1 := YoungDiagram.mem_iff_lt_rowLen.mp hp
            by_cases hlt : p.1 < r₁
            · left
              have hle : μ.rowLen p.1 ≤ c₁ := μ.rowLen_anti 0 p.1 (Nat.zero_le _)
              exact ⟨hlt, by omega⟩
            · right
              have hle : μ.rowLen p.1 ≤ c₂ := μ.rowLen_anti r₁ p.1 (by omega)
              exact ⟨by omega, hpR, by omega⟩
          · rintro (⟨hlt, hj⟩ | ⟨hge, hpR, hj⟩)
            · have hnot : ¬ (p.1 < R ∧ μ.rowLen p.1 < c₁) := Nat.find_min hex hlt
              have hpR : p.1 < R := by omega
              have hge_c1 : c₁ ≤ μ.rowLen p.1 := by
                by_contra hlt_c1
                exact hnot ⟨hpR, by omega⟩
              exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
            · have hge_c2 : c₂ ≤ μ.rowLen p.1 := hex3 p.1 hpR
              exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
      · exact cdsColorable_of_hook μ h11 h20 h02
    · exact cdsColorable_of_le_two_cols μ h_nonrect h02
  · exact cdsColorable_of_le_two_rows μ h_nonrect h20

end OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R1

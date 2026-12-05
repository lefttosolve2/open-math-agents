import OMAStatements.S_oeis_a261491
import Mathlib

/-!
# Minimum site-perimeter of a polyomino

In diagonal coordinates, the neighbors of each checkerboard class form a
two-axis expansion. This gives the lower bound by counting nonempty rows and
columns and using connectedness. For the upper bound, take two interleaving
rectangles and trim one end of the last diagonal row. Each removed cell exposes
one site while dropping one site from the outer boundary.

The formula is due to Sieben, Theorem 5.3.
https://jan.ucc.nau.edu/~ns46/research/ws.pdf#page=8
-/

-- Credit: @MasonEAX1337

namespace OMA.A261491LowerBound

open Finset
open OMA.S_oeis_a261491


private theorem exists_last_cell {α : Type*} [DecidableEq α]
    (S : Finset (ℤ × α)) {y : α} (hy : y ∈ S.image Prod.snd)
    {s : ℤ} (hs : s ≠ 0) : ∃ x, (x, y) ∈ S ∧ (x + s, y) ∉ S := by
  let F := (S.filter fun z => z.2 = y).image Prod.fst
  have hF (x : ℤ) : x ∈ F ↔ (x, y) ∈ S := by
    constructor
    · intro hx
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨h, hvy⟩ := Finset.mem_filter.mp huv
      change v = y at hvy
      simpa only [hvy] using h
    · intro hx
      exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨hx, rfl⟩, rfl⟩
  obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hy
  have hne : F.Nonempty := ⟨u, (hF u).2 huv⟩
  by_cases hp : 0 < s
  · refine ⟨F.max' hne, (hF _).1 (F.max'_mem hne), ?_⟩
    intro h
    have hle := F.le_max' _ ((hF _).2 h)
    omega
  · refine ⟨F.min' hne, (hF _).1 (F.min'_mem hne), ?_⟩
    intro h
    have hle := F.min'_le _ ((hF _).2 h)
    omega

private def spreadX {α : Type*} [DecidableEq α] (s : ℤ)
    (S : Finset (ℤ × α)) : Finset (ℤ × α) :=
  S ∪ S.image (fun z => (z.1 + s, z.2))

private theorem card_spreadX {α : Type*} [DecidableEq α]
    (S : Finset (ℤ × α)) {s : ℤ} (hs : s ≠ 0) :
    S.card + (S.image Prod.snd).card ≤ (spreadX s S).card := by
  let D := (spreadX s S) \ S
  have hD : (S.image Prod.snd) ⊆ D.image Prod.snd := by
    intro y hy
    obtain ⟨x, hx, hx'⟩ := exists_last_cell S hy hs
    exact mem_image.mpr ⟨(x + s, y), mem_sdiff.mpr
      ⟨mem_union_right _ (mem_image.mpr ⟨(x,y),hx,rfl⟩), hx'⟩, rfl⟩
  have h := (card_le_card hD).trans card_image_le
  have hsub : S ⊆ spreadX s S := subset_union_left
  have hsum : D.card + S.card = (spreadX s S).card := card_sdiff_add_card_eq_card hsub
  omega

private theorem card_spread_columns (S : Finset Cell) (hne : S.Nonempty)
    {s : ℤ} (hs : s ≠ 0) :
    (S.image Prod.fst).card + 1 ≤ ((spreadX s S).image Prod.fst).card := by
  let xs := S.image Prod.fst
  let ys := (spreadX s S).image Prod.fst
  have hsub : xs ⊆ ys := image_subset_image subset_union_left
  have hxs : xs.Nonempty := hne.image _
  have hpoint (x : ℤ) (hx : x ∈ xs) : x + s ∈ ys := by
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨(u+s,v), mem_union_right _ (mem_image.mpr ⟨(u,v),huv,rfl⟩), rfl⟩
  have new : ∃ x ∈ ys, x ∉ xs := by
    by_cases hp : 0 < s
    · refine ⟨xs.max' hxs + s, hpoint _ (xs.max'_mem hxs), ?_⟩
      intro h
      have hle := xs.le_max' _ h
      omega
    · refine ⟨xs.min' hxs + s, hpoint _ (xs.min'_mem hxs), ?_⟩
      intro h
      have hle := xs.min'_le _ h
      omega
  obtain ⟨x, hx, hnot⟩ := new
  rw [← card_insert_of_notMem hnot]
  exact card_le_card (insert_subset hx hsub)

private def swapEmbedding : Cell ↪ Cell := (Equiv.prodComm ℤ ℤ).toEmbedding

private def spreadSquare (s : ℤ) (S : Finset Cell) : Finset Cell :=
  (spreadX s ((spreadX s S).map swapEmbedding)).map swapEmbedding

private theorem card_transposed_rows (S : Finset Cell) :
    ((S.map swapEmbedding).image Prod.snd).card = (S.image Prod.fst).card := by
  rw [Finset.map_eq_image, Finset.image_image]
  rfl

private theorem card_spreadSquare (S : Finset Cell) (hne : S.Nonempty)
    {s : ℤ} (hs : s ≠ 0) :
    (S.card : ℝ) + 2 * Real.sqrt S.card + 1 ≤ (spreadSquare s S).card := by
  have hz := card_spreadX S hs
  have hx := card_spread_columns S hne hs
  have hv := card_spreadX ((spreadX s S).map swapEmbedding) hs
  rw [Finset.card_map, card_transposed_rows] at hv
  have hsum : S.card + (S.image Prod.fst).card + (S.image Prod.snd).card + 1 ≤
      (spreadSquare s S).card := by
    unfold spreadSquare
    rw [Finset.card_map]
    omega
  have hprod : S.card ≤ (S.image Prod.fst).card * (S.image Prod.snd).card := by
    rw [← Finset.card_product]
    exact card_le_card fun x hx => mem_product.mpr ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hx⟩
  have hsumR : (S.card : ℝ) + ((S.image Prod.fst).card : ℝ) + ((S.image Prod.snd).card : ℝ) + 1 ≤
      ((spreadSquare s S).card : ℝ) := by exact_mod_cast hsum
  have hmulR : (S.card : ℝ) ≤ ((S.image Prod.fst).card : ℝ) * ((S.image Prod.snd).card : ℝ) := by
    exact_mod_cast hprod
  let r : ℝ := (S.image Prod.snd).card
  let c : ℝ := (S.image Prod.fst).card
  have hrc : Real.sqrt (S.card : ℝ) ≤ (c + r) / 2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [hmulR, sq_nonneg (c - r)]⟩
  linarith [hsumR, hrc]

private def parity (p : Cell) : ℤ := (p.1 + p.2) % 2
private def sector (S : Finset Cell) (r : ℤ) := S.filter (fun p => parity p = r)
private def shade (S : Finset Cell) := S.biUnion neighbors
private def diag (p : Cell) : Cell := ((p.1 + p.2) / 2, (p.1 - p.2) / 2)

private theorem diag_injective_sector (S : Finset Cell) (r : ℤ) :
    Set.InjOn diag (sector S r : Set Cell) := by
  rintro ⟨x,y⟩ hx ⟨u,v⟩ hy heq
  have hp : (x+y) % 2 = r := (mem_filter.mp hx).2
  have hq : (u+v) % 2 = r := (mem_filter.mp hy).2
  have hu := congrArg Prod.fst heq
  have hv := congrArg Prod.snd heq
  change (x+y)/2 = (u+v)/2 at hu
  change (x-y)/2 = (u-v)/2 at hv
  congr <;> omega

private theorem spreadX_elim (s : ℤ) (S : Finset Cell) {z : Cell}
    (hz : z ∈ spreadX s S) : ∃ p ∈ S, z = p ∨ z = (p.1+s,p.2) := by
  rcases mem_union.mp hz with h | h
  · exact ⟨z,h,Or.inl rfl⟩
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    exact ⟨x, hx, Or.inr rfl⟩

private theorem spreadSquare_elim (s : ℤ) (S : Finset Cell) {z : Cell}
    (hz : z ∈ spreadSquare s S) :
    ∃ p ∈ S, (z.1 = p.1 ∨ z.1 = p.1+s) ∧ (z.2 = p.2 ∨ z.2 = p.2+s) := by
  obtain ⟨u, hu, rfl⟩ := mem_map.mp hz
  obtain ⟨v, hv, hEq⟩ := spreadX_elim s ((spreadX s S).map swapEmbedding) hu
  obtain ⟨w, hw, rfl⟩ := mem_map.mp hv
  obtain ⟨q, hq, hwEq⟩ := spreadX_elim s S hw
  refine ⟨q, hq, ?_⟩
  rcases hwEq with rfl | rfl <;> rcases hEq with rfl | rfl <;>
    simp [swapEmbedding]

private theorem diag_neighbor (p z : Cell) {r : ℤ}
    (hr : r = 0 ∨ r = 1) (hp : parity p = r)
    (h₁ : z.1 = (diag p).1 ∨ z.1 = (diag p).1 + (2*r-1))
    (h₂ : z.2 = (diag p).2 ∨ z.2 = (diag p).2 + (2*r-1)) :
    z ∈ (neighbors p).image diag := by
  rcases p with ⟨x,y⟩
  rcases z with ⟨u,v⟩
  change (x+y) % 2 = r at hp
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · refine mem_image.mpr ⟨(x-(2*r-1),y), ?_, ?_⟩
    · rcases hr with rfl | rfl <;> simp [neighbors]
    · change u = (x+y)/2 at h₁
      change v = (x-y)/2 at h₂
      change ((x-(2*r-1)+y)/2, (x-(2*r-1)-y)/2) = (u,v)
      rcases hr with rfl | rfl <;> congr <;> omega
  · refine mem_image.mpr ⟨(x,y-(2*r-1)), ?_, ?_⟩
    · rcases hr with rfl | rfl <;> simp [neighbors]
    · change u = (x+y)/2 at h₁
      change v = (x-y)/2 + (2*r-1) at h₂
      change ((x+(y-(2*r-1)))/2, (x-(y-(2*r-1)))/2) = (u,v)
      rcases hr with rfl | rfl <;> congr <;> omega
  · refine mem_image.mpr ⟨(x,y+(2*r-1)), ?_, ?_⟩
    · rcases hr with rfl | rfl
      · simp [neighbors]
        omega
      · simp [neighbors]
    · change u = (x+y)/2 + (2*r-1) at h₁
      change v = (x-y)/2 at h₂
      change ((x+(y+(2*r-1)))/2, (x-(y+(2*r-1)))/2) = (u,v)
      rcases hr with rfl | rfl <;> congr <;> omega
  · refine mem_image.mpr ⟨(x+(2*r-1),y), ?_, ?_⟩
    · rcases hr with rfl | rfl
      · simp [neighbors]
        omega
      · simp [neighbors]
    · change u = (x+y)/2 + (2*r-1) at h₁
      change v = (x-y)/2 + (2*r-1) at h₂
      change ((x+(2*r-1)+y)/2, (x+(2*r-1)-y)/2) = (u,v)
      rcases hr with rfl | rfl <;> congr <;> omega

private theorem card_sector_shade (S : Finset Cell) (r : ℤ) (hr : r = 0 ∨ r = 1)
    (hn : (sector S r).Nonempty) :
    ((sector S r).card : ℝ) + 2 * Real.sqrt (sector S r).card + 1 ≤
      ((shade (sector S r)).card : ℝ) := by
  let A := sector S r
  let K := A.image diag
  have hsub : spreadSquare (2*r-1) K ⊆ (shade A).image diag := by
    intro z hz
    obtain ⟨p, hp, h₁, h₂⟩ := spreadSquare_elim _ _ hz
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    obtain ⟨v, hv, rfl⟩ := mem_image.mp (diag_neighbor q z hr (mem_filter.mp hq).2 h₁ h₂)
    exact mem_image.mpr ⟨v, mem_biUnion.mpr ⟨q, hq, hv⟩, rfl⟩
  have hk : K.card = A.card := card_image_of_injOn (diag_injective_sector S r)
  have hs : (2*r-1) ≠ 0 := by omega
  have h := card_spreadSquare K (hn.image _) hs
  rw [hk] at h
  exact h.trans (by exact_mod_cast (card_le_card hsub).trans card_image_le)

private theorem lower_of_checkerboard {a b e : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hbalanced : 2 + 2 * (Real.sqrt a + Real.sqrt b) ≤ e)
    (hunbalanced : b - a + 2 * Real.sqrt b + 1 ≤ e) :
    2 + Real.sqrt (8 * (a + b) - 4) ≤ e := by
  let A := Real.sqrt a
  let B := Real.sqrt b
  have hA : 0 ≤ A := Real.sqrt_nonneg a
  have hB : 0 ≤ B := Real.sqrt_nonneg b
  have hAB : A ≤ B := Real.sqrt_le_sqrt hab
  have hA2 : A ^ 2 = a := Real.sq_sqrt (by linarith)
  have hB2 : B ^ 2 = b := Real.sq_sqrt (by linarith)
  have hB1 : 1 ≤ B := by simpa [B] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ b by linarith)
  by_cases hd : B - A ≤ 1
  · have hdiffSq : (B - A) ^ 2 ≤ 1 ^ 2 := (sq_le_sq₀ (by linarith) (by norm_num)).mpr hd
    have hs : Real.sqrt (8 * (a + b) - 4) ≤ 2 * (A + B) :=
      (Real.sqrt_le_iff).2 ⟨by linarith, by nlinarith only [hA2, hB2, hdiffSq]⟩
    linarith
  · have ha' : a ≤ (B - 1) ^ 2 := by
      rw [← hA2, sq_le_sq₀ hA (by linarith)]
      linarith
    have hs : Real.sqrt (8 * (a + b) - 4) ≤ 4 * B - 2 :=
      (Real.sqrt_le_iff).2 ⟨by linarith, by nlinarith only [hB2, ha']⟩
    linarith [show b - a ≥ 2 * B - 1 by nlinarith only [ha', hB2]]

private theorem mem_neighbors_iff {x y : Cell} : y ∈ neighbors x ↔ Adjacent x y := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  simp [neighbors, Adjacent, Prod.ext_iff]
  omega

private theorem adjacent_symm {x y : Cell} (h : Adjacent x y) : Adjacent y x := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  dsimp [Adjacent] at *
  omega

private theorem parity_neighbor {x y : Cell} (h : y ∈ neighbors x) :
    parity y = 1 - parity x := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  simp [neighbors, Prod.ext_iff] at h
  dsimp [parity]
  omega

private theorem choose_neighbor {S : Finset Cell} (hS : IsPolyomino S) (hcard : 1 < S.card)
    {x : Cell} (hx : x ∈ S) : ∃ y ∈ S, x ∈ neighbors y := by
  obtain ⟨y,hy,hxy⟩ := Finset.exists_mem_ne hcard x
  rcases (hS.2 x hx y hy).cases_head with h | ⟨z,hz,_⟩
  · exact False.elim (hxy h.symm)
  · exact ⟨z, hz.2.1, mem_neighbors_iff.mpr (adjacent_symm hz.2.2)⟩

private theorem cross_subset (S : Finset Cell) (hS : IsPolyomino S) (hcard : 1 < S.card)
    (r : ℤ) : sector S (1-r) ⊆ shade (sector S r) := by
  intro x hx
  obtain ⟨hxS, hxr⟩ := mem_filter.mp hx
  obtain ⟨y, hyS, hxy⟩ := choose_neighbor hS hcard hxS
  have hyr : parity y = r := by linarith [parity_neighbor hxy]
  exact mem_biUnion.mpr ⟨y, mem_filter.mpr ⟨hyS,hyr⟩, hxy⟩

private theorem sector_partition (S : Finset Cell) : sector S 0 ∪ sector S 1 = S := by
  ext x
  simp only [sector, mem_union, mem_filter, ← and_or_left]
  exact and_iff_left (Int.emod_two_eq_zero_or_one _)

private theorem disjoint_sectors (S : Finset Cell) : Disjoint (sector S 0) (sector S 1) := by
  exact disjoint_left.mpr fun p hp hq => by
    have h0 := (mem_filter.mp hp).2
    have h1 := (mem_filter.mp hq).2
    omega

private theorem disjoint_shades (S : Finset Cell) :
    Disjoint (shade (sector S 0)) (shade (sector S 1)) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx
  obtain ⟨b, hb, hxb⟩ := mem_biUnion.mp hy
  have h0 := (mem_filter.mp ha).2
  have h1 := (mem_filter.mp hb).2
  linarith [parity_neighbor hxa, parity_neighbor hxb]

private theorem card_shade (S : Finset Cell) :
    (shade S).card = (shade (sector S 0)).card + (shade (sector S 1)).card := by
  conv_lhs => rw [← sector_partition S]
  rw [shade, Finset.union_biUnion]
  exact Finset.card_union_of_disjoint (disjoint_shades S)

private theorem single_perimeter (p : Cell) : perimeter {p} = 4 := by
  rcases p with ⟨x,y⟩
  have not_inside : (x, y) ∉ neighbors (x, y) := by
    simp [neighbors, Prod.ext_iff]
    omega
  have hdiff : neighbors (x,y) \ {(x,y)} = neighbors (x,y) :=
    sdiff_eq_left.mpr (by simpa [Finset.disjoint_singleton_right] using not_inside)
  change ((({(x,y)} : Finset Cell).biUnion neighbors) \ {(x,y)}).card = 4
  rw [Finset.singleton_biUnion, hdiff]
  simp only [neighbors, Finset.card_insert_eq_ite, mem_insert, mem_singleton, Prod.mk.injEq,
    Finset.card_singleton]
  split_ifs <;> omega

theorem site_perimeter_lower (S : Finset Cell) (hS : IsPolyomino S) :
    2 + Real.sqrt (8 * (S.card : ℝ) - 4) ≤ perimeter S := by
  by_cases hcard : 1 < S.card
  · let X := sector S 0
    let Y := sector S 1
    have hyx : Y ⊆ shade X := by simpa [X,Y] using cross_subset S hS hcard 0
    have hxy : X ⊆ shade Y := by simpa [X,Y] using cross_subset S hS hcard 1
    have hcover : S ⊆ shade S := by
      intro x hx
      obtain ⟨y,hy,h⟩ := choose_neighbor hS hcard hx
      exact mem_biUnion.mpr ⟨y,hy,h⟩
    have hX : X.Nonempty := by
      by_contra hx0
      have hX0 := Finset.not_nonempty_iff_eq_empty.mp hx0
      have hY0 : Y = ∅ := by simpa [hX0,shade] using hyx
      have h := sector_partition S
      change X ∪ Y = S at h
      simp [hX0,hY0] at h
      exact hS.1.ne_empty h.symm
    have hY : Y.Nonempty := by
      by_contra hy0
      have hY0 := Finset.not_nonempty_iff_eq_empty.mp hy0
      have hX0 : X = ∅ := by simpa [hY0,shade] using hxy
      exact hX.ne_empty hX0
    have hx := card_sector_shade S 0 (Or.inl rfl) hX
    have hy := card_sector_shade S 1 (Or.inr rfl) hY
    change (X.card : ℝ) + 2 * Real.sqrt X.card + 1 ≤ (shade X).card at hx
    change (Y.card : ℝ) + 2 * Real.sqrt Y.card + 1 ≤ (shade Y).card at hy
    have hXY : (S.card : ℝ) = (X.card : ℝ) + (Y.card : ℝ) := by
      exact_mod_cast (show S.card = X.card + Y.card by
        conv_lhs => rw [← sector_partition S]
        exact Finset.card_union_of_disjoint (disjoint_sectors S))
    have hE : (perimeter S : ℝ) + (S.card : ℝ) =
        ((shade X).card : ℝ) + ((shade Y).card : ℝ) := by
      exact_mod_cast ((Finset.card_sdiff_add_card_eq_card hcover).trans (card_shade S))
    have hCXY : (X.card : ℝ) ≤ (shade Y).card := by exact_mod_cast card_le_card hxy
    have hCYX : (Y.card : ℝ) ≤ (shade X).card := by exact_mod_cast card_le_card hyx
    rw [hXY]
    rcases le_total (X.card : ℝ) (Y.card : ℝ) with hle | hle
    · exact lower_of_checkerboard (by exact_mod_cast hX.card_pos) hle (by linarith) (by linarith)
    · rw [add_comm (X.card : ℝ) (Y.card : ℝ)]
      exact lower_of_checkerboard (by exact_mod_cast hY.card_pos) hle (by linarith) (by linarith)
  · have h1 : S.card = 1 := by have := hS.1.card_pos; omega
    obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp h1
    rw [single_perimeter]
    norm_num

end OMA.A261491LowerBound

namespace OMA.A261491Construction

open Finset OMA.S_oeis_a261491

private def place (r : ℤ) : Cell ↪ Cell :=
  ⟨fun p => (p.1 + p.2 + r, p.1 - p.2), by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    congr <;> omega⟩

private noncomputable def box (i₀ i₁ j₀ j₁ : ℤ) : Finset Cell :=
  (Icc i₀ i₁).product (Icc j₀ j₁)

private noncomputable def deleted (a lo hi : ℤ) : Finset Cell := ({a} : Finset ℤ).product (Ico lo hi)

private noncomputable def evenCells (a b t : ℤ) : Finset Cell := box 0 a 0 b \ deleted a 0 t

private noncomputable def oddCells (a b d : ℤ) : Finset Cell := box 0 (a-1) 0 (b+d-1)

private noncomputable def shape (a b t d : ℤ) : Finset Cell :=
  (evenCells a b t).map (place 0) ∪ (oddCells a b d).map (place 1)

private noncomputable def outsideEven (a b d : ℤ) : Finset Cell := box 0 a 0 (b+d)

private noncomputable def outsideOdd (a b t : ℤ) : Finset Cell := box (-1) a (-1) b \ deleted a (-1) (t-1)

private theorem disjoint_placed (A B : Finset Cell) :
    Disjoint (A.map (place 0)) (B.map (place 1)) := by
  apply disjoint_left.mpr
  intro z hz hw
  obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_map.mp hz
  obtain ⟨⟨k,l⟩,_,h⟩ := mem_map.mp hw
  change (k+l+1,k-l) = (i+j+0,i-j) at h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  omega

private theorem mem_box {i₀ i₁ j₀ j₁ i j : ℤ} :
    (i,j) ∈ box i₀ i₁ j₀ j₁ ↔ (i₀ ≤ i ∧ i ≤ i₁) ∧ (j₀ ≤ j ∧ j ≤ j₁) := by
  simp [box]

private theorem mem_deleted {a lo hi i j : ℤ} :
    (i,j) ∈ deleted a lo hi ↔ i = a ∧ lo ≤ j ∧ j < hi := by
  simp [deleted, eq_comm, and_comm]

private theorem card_box (i₀ i₁ j₀ j₁ : ℤ) (hi : i₀ ≤ i₁+1) (hj : j₀ ≤ j₁+1) :
    ((box i₀ i₁ j₀ j₁).card : ℤ) = (i₁+1-i₀)*(j₁+1-j₀) := by
  change (((Icc i₀ i₁) ×ˢ (Icc j₀ j₁)).card : ℤ) = _
  rw [Finset.card_product, Nat.cast_mul, Int.card_Icc_of_le i₀ i₁ hi, Int.card_Icc_of_le j₀ j₁ hj]

private theorem card_deleted (a lo hi : ℤ) (h : lo ≤ hi) :
    ((deleted a lo hi).card : ℤ) = hi-lo := by
  change ((({a} : Finset ℤ) ×ˢ (Ico lo hi)).card : ℤ) = _
  rw [Finset.card_product, card_singleton, one_mul, Int.card_Ico_of_le lo hi h]

private theorem card_shape (a b t d : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (ht : 0 ≤ t) (htb : t ≤ b) :
    ((shape a b t d).card : ℤ) = (a+1)*(b+1)+a*(b+d)-t := by
  have hsub : deleted a 0 t ⊆ box 0 a 0 b := by
    rintro ⟨i,j⟩ h
    simp only [mem_deleted] at h
    exact mem_box.mpr (by omega)
  have hE := Finset.card_sdiff_add_card_eq_card hsub
  change (evenCells a b t).card + (deleted a 0 t).card = (box 0 a 0 b).card at hE
  have hEI : ((evenCells a b t).card : ℤ) + ((deleted a 0 t).card : ℤ) =
      ((box 0 a 0 b).card : ℤ) := by exact_mod_cast hE
  rw [card_deleted _ _ _ ht, card_box _ _ _ _ (by omega) (by omega)] at hEI
  have hO : ((oddCells a b d).card : ℤ) = a*(b+d) := by
    rw [oddCells, card_box _ _ _ _ (by omega) (by omega)]
    ring
  rw [shape, Finset.card_union_of_disjoint (disjoint_placed _ _), Finset.card_map, Finset.card_map,
    Nat.cast_add]
  nlinarith

private theorem card_outsideOdd (a b t : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (htb : t ≤ b) :
    ((outsideOdd a b t).card : ℤ) = (a+2)*(b+2)-t := by
  have hsub : deleted a (-1) (t-1) ⊆ box (-1) a (-1) b := by
    rintro ⟨i,j⟩ h
    have := mem_deleted.mp h
    exact mem_box.mpr (by omega)
  have h := Finset.card_sdiff_add_card_eq_card hsub
  change (outsideOdd a b t).card + (deleted a (-1) (t-1)).card = (box (-1) a (-1) b).card at h
  have hI : ((outsideOdd a b t).card : ℤ) + ((deleted a (-1) (t-1)).card : ℤ) =
      ((box (-1) a (-1) b).card : ℤ) := by exact_mod_cast h
  rw [card_deleted _ _ _ (by omega), card_box _ _ _ _ (by omega) (by omega)] at hI
  nlinarith

end OMA.A261491Construction

namespace OMA.A261491Construction

open Finset OMA.S_oeis_a261491

private theorem even_mem {a b t i j : ℤ} :
    (i,j) ∈ evenCells a b t ↔
      (0 ≤ i ∧ i ≤ a) ∧ (0 ≤ j ∧ j ≤ b) ∧ (i < a ∨ t ≤ j) := by
  simp only [evenCells, mem_sdiff, mem_box, mem_deleted]
  omega

private theorem odd_mem {a b d i j : ℤ} :
    (i,j) ∈ oddCells a b d ↔ (0 ≤ i ∧ i < a) ∧ (0 ≤ j ∧ j < b+d) := by
  simp only [oddCells, mem_box]
  omega

private theorem placed_even_mem {a b t d i j : ℤ} (h : (i,j) ∈ evenCells a b t) :
    place 0 (i,j) ∈ shape a b t d := mem_union_left _ (mem_map.mpr ⟨_,h,rfl⟩)

private theorem placed_odd_mem {a b t d i j : ℤ} (h : (i,j) ∈ oddCells a b d) :
    place 1 (i,j) ∈ shape a b t d := mem_union_right _ (mem_map.mpr ⟨_,h,rfl⟩)

private theorem adjacent_placed {i j k l : ℤ} :
    Adjacent (place 0 (i,j)) (place 1 (k,l)) ↔
      (k = i ∨ k = i-1) ∧ (l = j ∨ l = j-1) := by
  change ((i+j+0 = k+l+1 ∧ (i-j = k-l+1 ∨ k-l = i-j+1)) ∨
      (i-j = k-l ∧ (i+j+0 = k+l+1+1 ∨ k+l+1 = i+j+0+1))) ↔ _
  omega

private theorem adj_symm {u v : Cell} (h : Adjacent u v) : Adjacent v u := by
  rcases u with ⟨x,y⟩
  rcases v with ⟨a,b⟩
  dsimp [Adjacent] at *
  omega

private theorem neighbor_iff {u v : Cell} : v ∈ neighbors u ↔ Adjacent u v := by
  rcases u with ⟨x,y⟩
  rcases v with ⟨a,b⟩
  simp [neighbors, Adjacent, Prod.ext_iff]
  omega

private theorem opposite_class {x y : Cell} (h : Adjacent x y) :
    (y.1+y.2)%2 = 1-(x.1+x.2)%2 := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  dsimp [Adjacent] at h ⊢
  omega

private theorem place_of_class (p : Cell) {r : ℤ} (h : (p.1+p.2)%2 = r) :
    place r ((p.1+p.2)/2,(p.1-p.2)/2) = p := by
  rcases p with ⟨x,y⟩
  change ((x+y)/2+(x-y)/2+r,(x+y)/2-(x-y)/2) = (x,y)
  dsimp at h
  congr <;> omega

private def Reach (S : Finset Cell) :=
  Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ Adjacent a b)

private theorem reach_reverse {S : Finset Cell} {x y : Cell} (h : Reach S x y) :
    Reach S y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact (Relation.ReflTransGen.single ⟨hstep.2.1, hstep.1, adj_symm hstep.2.2⟩).trans ih

private theorem odd_reach (a b t d i j : ℤ) (hd : d ≤ 1)
    (hi : 0 ≤ i ∧ i < a) (hj : 0 ≤ j ∧ j < b+d) :
    Reach (shape a b t d) (place 1 (0,0)) (place 1 (i,j)) := by
  have odd_here := placed_odd_mem (t := t) (odd_mem.mpr ⟨hi,hj⟩)
  have even_here := placed_even_mem (d := d) (even_mem.mpr (by omega :
    (0 ≤ i ∧ i ≤ a) ∧ (0 ≤ j ∧ j ≤ b) ∧ (i < a ∨ t ≤ j)))
  by_cases h1 : 0 < i
  · have before := odd_reach a b t d (i-1) j hd (by omega) hj
    have odd_before := placed_odd_mem (t := t) (odd_mem.mpr ⟨by omega, hj⟩ :
      (i-1,j) ∈ oddCells a b d)
    have hleft : Adjacent (place 0 (i,j)) (place 1 (i-1,j)) :=
      adjacent_placed.mpr ⟨Or.inr rfl, Or.inl rfl⟩
    have hright : Adjacent (place 0 (i,j)) (place 1 (i,j)) :=
      adjacent_placed.mpr ⟨Or.inl rfl, Or.inl rfl⟩
    exact (before.tail ⟨odd_before,even_here,adj_symm hleft⟩).tail ⟨even_here,odd_here,hright⟩
  · by_cases h2 : 0 < j
    · have before := odd_reach a b t d i (j-1) hd hi (by omega)
      have odd_before := placed_odd_mem (t := t) (odd_mem.mpr ⟨hi,by omega⟩ :
        (i,j-1) ∈ oddCells a b d)
      have hleft : Adjacent (place 0 (i,j)) (place 1 (i,j-1)) :=
        adjacent_placed.mpr ⟨Or.inl rfl, Or.inr rfl⟩
      have hright : Adjacent (place 0 (i,j)) (place 1 (i,j)) :=
        adjacent_placed.mpr ⟨Or.inl rfl, Or.inl rfl⟩
      exact (before.tail ⟨odd_before,even_here,adj_symm hleft⟩).tail ⟨even_here,odd_here,hright⟩
    · have hi0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      subst i
      subst j
      exact Relation.ReflTransGen.refl
termination_by i.toNat + j.toNat
decreasing_by all_goals omega

private theorem reachable_from_anchor (a b t d : ℤ) (ha : 1 ≤ a) (hb : 1 ≤ b+d)
    (hd : 0 ≤ d ∧ d ≤ 1) (z : Cell) (hz : z ∈ shape a b t d) :
    Reach (shape a b t d) (place 1 (0,0)) z := by
  rcases mem_union.mp hz with hz | hz
  · obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_map.mp hz
    obtain ⟨hi,hj,_⟩ := even_mem.mp h
    let k := min i (a-1)
    let l := min j (b+d-1)
    have hk : 0 ≤ k ∧ k < a := by dsimp [k]; omega
    have hl : 0 ≤ l ∧ l < b+d := by dsimp [l]; omega
    have hadj : Adjacent (place 0 (i,j)) (place 1 (k,l)) := by
      apply adjacent_placed.mpr
      dsimp [k,l]
      omega
    exact (odd_reach a b t d k l hd.2 hk hl).tail
      ⟨placed_odd_mem (odd_mem.mpr ⟨hk,hl⟩),placed_even_mem h,adj_symm hadj⟩
  · obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_map.mp hz
    obtain ⟨hi,hj⟩ := odd_mem.mp h
    exact odd_reach a b t d i j hd.2 hi hj

private theorem connected_shape (a b t d : ℤ) (ha : 1 ≤ a) (hb : 1 ≤ b+d)
    (hd : 0 ≤ d ∧ d ≤ 1) : IsPolyomino (shape a b t d) := by
  refine ⟨⟨place 1 (0,0), placed_odd_mem (odd_mem.mpr (by omega))⟩, ?_⟩
  intro x hx y hy
  exact (reach_reverse (reachable_from_anchor a b t d ha hb hd x hx)).trans
    (reachable_from_anchor a b t d ha hb hd y hy)

end OMA.A261491Construction

namespace OMA.A261491Construction

open Finset OMA.S_oeis_a261491

private noncomputable def envelope (a b t d : ℤ) : Finset Cell :=
  (outsideEven a b d).map (place 0) ∪ (outsideOdd a b t).map (place 1)

private theorem shape_in_envelope (a b t d : ℤ) (hd : 0 ≤ d ∧ d ≤ 1) :
    shape a b t d ⊆ envelope a b t d := by
  intro z hz
  rcases mem_union.mp hz with h | h
  · obtain ⟨⟨i,j⟩,hp,rfl⟩ := mem_map.mp h
    obtain ⟨hi,hj,_⟩ := even_mem.mp hp
    have hbox : (i,j) ∈ outsideEven a b d := mem_box.mpr (by omega)
    exact mem_union_left _ (mem_map.mpr ⟨_,hbox,rfl⟩)
  · obtain ⟨⟨i,j⟩,hp,rfl⟩ := mem_map.mp h
    obtain ⟨hi,hj⟩ := odd_mem.mp hp
    have hbox : (i,j) ∈ outsideOdd a b t :=
      mem_sdiff.mpr ⟨mem_box.mpr (by omega),fun h => by have := mem_deleted.mp h; omega⟩
    exact mem_union_right _ (mem_map.mpr ⟨_,hbox,rfl⟩)

private theorem class_place {i j r : ℤ} (h₀ : 0 ≤ r) (h₁ : r < 2) :
    ((place r (i,j)).1 + (place r (i,j)).2)%2 = r := by
  change (i+j+r+(i-j))%2 = r
  omega

private theorem neighbors_in_envelope (a b t d : ℤ)
    {x y : Cell} (hx : x ∈ shape a b t d) (hy : y ∈ neighbors x) :
    y ∈ envelope a b t d := by
  have hadj := neighbor_iff.mp hy
  let k := (y.1+y.2)/2
  let l := (y.1-y.2)/2
  rcases mem_union.mp hx with h | h
  · obtain ⟨⟨i,j⟩,hp,rfl⟩ := mem_map.mp h
    obtain ⟨hi,hj,ht⟩ := even_mem.mp hp
    have hparity := opposite_class hadj
    rw [class_place (by norm_num) (by norm_num)] at hparity
    have hyPlace : place 1 (k,l) = y := place_of_class y (by omega)
    have hpair := adjacent_placed.mp (show Adjacent (place 0 (i,j)) (place 1 (k,l)) by
      rwa [hyPlace])
    have hbox : (k,l) ∈ outsideOdd a b t :=
      mem_sdiff.mpr ⟨mem_box.mpr (by omega), fun h => by have := mem_deleted.mp h; omega⟩
    exact mem_union_right _ (mem_map.mpr ⟨_,hbox,hyPlace⟩)
  · obtain ⟨⟨i,j⟩,hp,rfl⟩ := mem_map.mp h
    obtain ⟨hi,hj⟩ := odd_mem.mp hp
    have hparity := opposite_class hadj
    rw [class_place (by norm_num) (by norm_num)] at hparity
    have hyPlace : place 0 (k,l) = y := place_of_class y (by omega)
    have hpair := adjacent_placed.mp (show Adjacent (place 0 (k,l)) (place 1 (i,j)) by
      rw [hyPlace]
      exact adj_symm hadj)
    have hbox : (k,l) ∈ outsideEven a b d := mem_box.mpr (by omega)
    exact mem_union_left _ (mem_map.mpr ⟨_,hbox,hyPlace⟩)

private theorem perimeter_shape (a b t d : ℤ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) (htb : t ≤ b)
    (hd : 0 ≤ d ∧ d ≤ 1) :
    (perimeter (shape a b t d) : ℤ) ≤ 2*a+2*b+d+4 := by
  have hshell : boundary (shape a b t d) ⊆ envelope a b t d \ shape a b t d := by
    intro y hy
    obtain ⟨hun,hnot⟩ := mem_sdiff.mp hy
    obtain ⟨x,hx,hy⟩ := mem_biUnion.mp hun
    exact mem_sdiff.mpr ⟨neighbors_in_envelope a b t d hx hy,hnot⟩
  have hbound : (perimeter (shape a b t d) : ℤ) ≤
      ((envelope a b t d \ shape a b t d).card : ℤ) := by
    exact_mod_cast card_le_card hshell
  have hsplit : (((envelope a b t d \ shape a b t d).card : ℤ)) +
      ((shape a b t d).card : ℤ) = ((envelope a b t d).card : ℤ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card (shape_in_envelope a b t d hd)
  have henc : ((envelope a b t d).card : ℤ) =
      (a+1)*(b+d+1)+((a+2)*(b+2)-t) := by
    rw [envelope, Finset.card_union_of_disjoint (disjoint_placed _ _), Finset.card_map,
      Finset.card_map, Nat.cast_add, card_outsideOdd _ _ _ ha hb ht htb, outsideEven,
      card_box _ _ _ _ (by omega) (by omega)]
    ring
  rw [henc, card_shape _ _ _ _ ha hb hd.1 ht htb] at hsplit
  nlinarith only [hbound, hsplit]

end OMA.A261491Construction

namespace OMA.A261491Construction

open Finset OMA.S_oeis_a261491

private theorem choose_shape_parameters {n e : ℤ} (he : 7 ≤ e)
    (hlo : (e-3)^2+4 < 8*n) (hhi : 8*n ≤ (e-2)^2+4) :
    ∃ a b t d : ℤ, 1 ≤ a ∧ 0 ≤ b ∧ 1 ≤ b+d ∧ 0 ≤ t ∧ t ≤ b ∧
      (0 ≤ d ∧ d ≤ 1) ∧ (a+1)*(b+1)+a*(b+d)-t = n ∧ 2*a+2*b+d+4 = e := by
  have build (a b d : ℤ) (ha : 1 ≤ a) (hb : 0 ≤ b) (hab : 1 ≤ b+d)
      (hd : 0 ≤ d ∧ d ≤ 1) (hp : 2*a+2*b+d+4=e)
      (hcapLow : 8*((a+1)*(b+1)+a*(b+d)-b-1) ≤ (e-3)^2+4)
      (hcapHigh : (e-2)^2+4 ≤ 8*((a+1)*(b+1)+a*(b+d))+7) :
      ∃ a b t d : ℤ, 1 ≤ a ∧ 0 ≤ b ∧ 1 ≤ b+d ∧ 0 ≤ t ∧ t ≤ b ∧
        (0 ≤ d ∧ d ≤ 1) ∧ (a+1)*(b+1)+a*(b+d)-t = n ∧ 2*a+2*b+d+4 = e := by
    let C := (a+1)*(b+1)+a*(b+d)
    change 8*(C-b-1) ≤ (e-3)^2+4 at hcapLow
    change (e-2)^2+4 ≤ 8*C+7 at hcapHigh
    have hMin := hcapLow.trans_lt hlo
    have hMax := hhi.trans hcapHigh
    refine ⟨a,b,C-n,d,ha,hb,hab,by omega,by omega,hd,?_,hp⟩
    change C-(C-n)=n
    omega
  let k := e/4
  have hcases : e = 4*k ∨ e = 4*k+1 ∨ e = 4*k+2 ∨ e = 4*k+3 := by
    dsimp [k]
    omega
  rcases hcases with h0 | h1 | h2 | h3
  · apply build (k-1) (k-1) 0 (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [h0]; ring_nf; omega
    · rw [h0]; ring_nf; omega
  · apply build (k-1) (k-1) 1 (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [h1]; ring_nf; omega
    · rw [h1]; ring_nf; omega
  · apply build (k-1) k 0 (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [h2]; ring_nf; omega
    · rw [h2]; ring_nf; omega
  · apply build k (k-1) 1 (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [h3]; ring_nf; omega
    · rw [h3]; ring_nf; omega

private noncomputable def desired (n : ℕ) : ℕ :=
  Nat.ceil (2 + Real.sqrt (8 * (n : ℝ) - 4))

private theorem desired_estimates (n : ℕ) (hn : 3 ≤ n) :
    7 ≤ (desired n : ℤ) ∧
    ((desired n : ℤ)-3)^2 + 4 < 8*(n : ℤ) ∧
    8*(n : ℤ) ≤ ((desired n : ℤ)-2)^2+4 := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h4 : (4 : ℝ) < Real.sqrt (8*(n : ℝ)-4) := (Real.lt_sqrt (by norm_num)).2 (by linarith)
  have h7 : 6 < desired n := Nat.lt_ceil.mpr (by push_cast; linarith)
  have h7I : 7 ≤ (desired n : ℤ) := by exact_mod_cast Nat.succ_le_of_lt h7
  have h7R : 7 ≤ (desired n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h7
  have hlow : (desired n : ℝ) < (2 + Real.sqrt (8*(n : ℝ)-4)) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hhigh : (2 + Real.sqrt (8*(n : ℝ)-4)) ≤ (desired n : ℝ) := Nat.le_ceil _
  have hLo := (Real.lt_sqrt (show 0 ≤ (desired n : ℝ)-3 by linarith)).mp
    (show (desired n : ℝ)-3 < Real.sqrt (8*(n : ℝ)-4) by linarith)
  have hHi := (Real.sqrt_le_iff.mp
    (show Real.sqrt (8*(n : ℝ)-4) ≤ (desired n : ℝ)-2 by linarith)).2
  refine ⟨h7I, ?_, ?_⟩
  · exact_mod_cast (show ((desired n : ℝ)-3)^2+4 < 8*(n : ℝ) by linarith)
  · exact_mod_cast (show 8*(n : ℝ) ≤ ((desired n : ℝ)-2)^2+4 by linarith)

private theorem upper_large (n : ℕ) (hn : 3 ≤ n) :
    ∃ S : Finset Cell, IsPolyomino S ∧ S.card = n ∧ perimeter S ≤ desired n := by
  obtain ⟨h7,hlo,hhi⟩ := desired_estimates n hn
  obtain ⟨a,b,t,d,ha,hb,hab,ht,htb,hd,harea,hperim⟩ := choose_shape_parameters h7 hlo hhi
  refine ⟨shape a b t d, connected_shape a b t d ha hab hd, ?_, ?_⟩
  · have hc := card_shape a b t d (by omega) hb hd.1 ht htb
    rw [harea] at hc
    exact_mod_cast hc
  · have hp := perimeter_shape a b t d (by omega) hb ht htb hd
    rw [hperim] at hp
    exact_mod_cast hp

private theorem upper_one :
    ∃ S : Finset Cell, IsPolyomino S ∧ S.card = 1 ∧ perimeter S ≤ desired 1 := by
  have hp : desired 1 = 4 := by norm_num [desired]
  refine ⟨{(0,0)}, ⟨singleton_nonempty _, ?_⟩, card_singleton _, ?_⟩
  · intro x hx y hy
    rw [mem_singleton.mp hx, mem_singleton.mp hy]
  · rw [hp]; decide

private theorem upper_two :
    ∃ S : Finset Cell, IsPolyomino S ∧ S.card = 2 ∧ perimeter S ≤ desired 2 := by
  have h3 : (3 : ℝ) < Real.sqrt 12 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hp : 5 < desired 2 := Nat.lt_ceil.mpr (by norm_num; linarith)
  refine ⟨{(0,0),(1,0)}, ⟨⟨(0,0), by simp⟩, ?_⟩, by decide, ?_⟩
  · intro x hx y hy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · exact Relation.ReflTransGen.single ⟨by simp, by simp, by norm_num [Adjacent]⟩
    · exact Relation.ReflTransGen.single ⟨by simp, by simp, by norm_num [Adjacent]⟩
    · rfl
  · exact (show perimeter ({(0,0),(1,0)} : Finset Cell) ≤ 6 by decide).trans
      (Nat.succ_le_of_lt hp)

theorem site_perimeter_upper (n : ℕ) (hn : 1 ≤ n) :
    ∃ S : Finset Cell, IsPolyomino S ∧ S.card = n ∧
      perimeter S ≤ Nat.ceil (2 + Real.sqrt (8 * (n : ℝ) - 4)) := by
  by_cases h : 3 ≤ n
  · exact upper_large n h
  · interval_cases n
    · exact upper_one
    · exact upper_two

end OMA.A261491Construction

open OMA.S_oeis_a261491 in
theorem OMA.solution : type_of% @OMA.S_oeis_a261491.main := by
  intro n hn
  obtain ⟨S,hS,hcard,hperim⟩ := OMA.A261491Construction.site_perimeter_upper n hn
  have lower (T : Finset Cell) (hT : IsPolyomino T) (hTcard : T.card = n) :
      Nat.ceil (2 + Real.sqrt (8 * (n : ℝ) - 4)) ≤ perimeter T := by
    rw [Nat.ceil_le]
    simpa only [hTcard] using OMA.A261491LowerBound.site_perimeter_lower T hT
  exact ⟨S,hS,hcard,le_antisymm hperim (lower S hS hcard),lower⟩

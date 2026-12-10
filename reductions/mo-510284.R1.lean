import OMAStatements.S_mo_510284
import Mathlib

/-!
# Containment-minimal polyomino rectangles

The desk note by perturbedmuffin identifies a six-cell tile with two
minimal rectangles. We verify both tilings and their minimality. For
larger cases, we formalize the disjoint downset criterion from
sunidhiashtekar's desk note. It suffices to give tiled rectangles with
no common tiled subrectangles for any distinct pair.
-/

namespace OMA.R_mo_510284_R1

open OMA.S_mo_510284 Finset

private theorem mem_rectangle_iff (r : ℕ × ℕ) (c : Cell) :
    c ∈ rectangle r ↔ 0 ≤ c.1 ∧ c.1 < (r.1 : ℤ) ∧ 0 ≤ c.2 ∧ c.2 < (r.2 : ℤ) := by
  rcases c with ⟨x, y⟩
  change (x, y) ∈ ((range r.1 ×ˢ range r.2).image fun c : ℕ × ℕ => ((c.1 : ℤ), (c.2 : ℤ))) ↔ _
  simp only [mem_image, mem_product, mem_range, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl, rfl⟩
    omega
  · intro h
    exact ⟨x.toNat, y.toNat, ⟨by omega, by omega⟩, by omega, by omega⟩

private theorem place_injective (s x y : Bool) (o : Cell) :
    Function.Injective (place s x y o) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  cases s <;> cases x <;> cases y <;>
    simp [place] at h ⊢ <;> omega

private theorem card_rectangle (r : ℕ × ℕ) : (rectangle r).card = r.1 * r.2 := by
  change ((range r.1 ×ˢ range r.2).image fun c : ℕ × ℕ => ((c.1 : ℤ), (c.2 : ℤ))).card = _
  rw [card_image_of_injective, card_product, card_range, card_range]
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simpa using h

private theorem area_dvd {p : Finset Cell} {r : ℕ × ℕ} (ht : Tiles p (rectangle r)) :
    p.card ∣ r.1 * r.2 := by
  obtain ⟨pieces, hcover, hdisj, hplace⟩ := ht
  have hd : (pieces : Set (Finset Cell)).PairwiseDisjoint id := hdisj
  have hcard : ∀ q ∈ pieces, q.card = p.card := by
    intro q hq
    obtain ⟨s, x, y, o, rfl⟩ := hplace q hq
    exact card_image_of_injective _ (place_injective s x y o)
  have he := congrArg Finset.card hcover
  rw [card_biUnion hd] at he
  change (∑ q ∈ pieces, q.card) = (rectangle r).card at he
  rw [sum_const_nat hcard, card_rectangle] at he
  exact ⟨pieces.card, he.symm.trans (Nat.mul_comm _ _)⟩

private theorem fit_tile {p : Finset Cell} {r : ℕ × ℕ} (h₀ : 0 < r.1) (h₁ : 0 < r.2)
    (ht : Tiles p (rectangle r)) :
    ∃ (s x y : Bool) (o : Cell), ∀ c ∈ p, place s x y o c ∈ rectangle r := by
  obtain ⟨pieces, hcover, _, hplace⟩ := ht
  have hzero : (0, 0) ∈ rectangle r := (mem_rectangle_iff _ _).mpr (by simp [h₀, h₁])
  rw [← hcover, mem_biUnion] at hzero
  obtain ⟨q, hq, _⟩ := hzero
  obtain ⟨s, x, y, o, rfl⟩ := hplace q hq
  refine ⟨s, x, y, o, fun c hc => ?_⟩
  rw [← hcover, mem_biUnion]
  exact ⟨_, hq, mem_image_of_mem _ hc⟩

private theorem rectangle_le_of_tiles {r s : ℕ × ℕ} (hr : 0 < r.1) (hr' : r.1 ≤ r.2)
    (hs : 0 < s.1) (hs' : s.1 ≤ s.2) (ht : Tiles (rectangle r) (rectangle s)) :
    r.1 ≤ s.1 ∧ r.2 ≤ s.2 := by
  obtain ⟨swap, fx, fy, o, hfit⟩ := fit_tile hs (hs.trans_le hs') ht
  have hc₀ : (0, 0) ∈ rectangle r := (mem_rectangle_iff _ _).mpr (by simp [hr, hr.trans_le hr'])
  have hc₁ : ((r.1 : ℤ) - 1, (r.2 : ℤ) - 1) ∈ rectangle r :=
    (mem_rectangle_iff _ _).mpr (by push_cast; omega)
  have h₀ := (mem_rectangle_iff _ _).mp (hfit _ hc₀)
  have h₁ := (mem_rectangle_iff _ _).mp (hfit _ hc₁)
  cases swap <;> cases fx <;> cases fy <;> simp [place] at h₀ h₁ <;> omega

private theorem irreducible_no_tiling {p : Finset Cell} {r s : ℕ × ℕ}
    (hr : Irreducible p r) (hs : Irreducible p s) (hne : r ≠ s) :
    ¬ Tiles (rectangle r) (rectangle s) := by
  intro ht
  have hle := rectangle_le_of_tiles hr.1 hr.2.1 hs.1 hs.2.1 ht
  exact hs.2.2.2 r hr.1 hr.2.1 hle.1 hle.2 hne hr.2.2.1

private def pistol : Finset Cell := {(0, 0), (1, 0), (2, 0), (3, 0), (0, 1), (1, 1)}

private theorem pistol_polyomino : IsPolyomino pistol := by
  refine ⟨⟨(0, 0), by decide⟩, ?_⟩
  let root : {c : Cell // c ∈ pistol} := ⟨(0, 0), by decide⟩
  let a : {c : Cell // c ∈ pistol} := ⟨(1, 0), by decide⟩
  let b : {c : Cell // c ∈ pistol} := ⟨(2, 0), by decide⟩
  let c : {c : Cell // c ∈ pistol} := ⟨(3, 0), by decide⟩
  let d : {c : Cell // c ∈ pistol} := ⟨(0, 1), by decide⟩
  let e : {c : Cell // c ∈ pistol} := ⟨(1, 1), by decide⟩
  let adj (u v : {c : Cell // c ∈ pistol}) :=
    (u.val.1 - v.val.1).natAbs + (u.val.2 - v.val.2).natAbs = 1
  let R := Relation.ReflTransGen adj
  have ra : R root a := Relation.ReflTransGen.single (by decide : adj root a)
  have ab : adj a b := by decide
  have bc : adj b c := by decide
  have rd : adj root d := by decide
  have ae : adj a e := by decide
  have reach (v : {c : Cell // c ∈ pistol}) : R root v := by
    have hv := v.property
    simp only [pistol, mem_insert, mem_singleton] at hv
    rcases hv with hv | hv | hv | hv | hv | hv
    · have : v = root := Subtype.ext hv
      subst v
      exact Relation.ReflTransGen.refl
    · have : v = a := Subtype.ext hv
      subst v
      exact ra
    · have : v = b := Subtype.ext hv
      subst v
      exact ra.tail ab
    · have : v = c := Subtype.ext hv
      subst v
      exact (ra.tail ab).tail bc
    · have : v = d := Subtype.ext hv
      subst v
      exact Relation.ReflTransGen.single rd
    · have : v = e := Subtype.ext hv
      subst v
      exact ra.tail ae
  have reverse {u v} (h : adj u v) : adj v u := by
    unfold adj at *
    rw [← Int.natAbs_neg (v.val.1 - u.val.1), ← Int.natAbs_neg (v.val.2 - u.val.2)]
    simpa only [neg_sub] using h
  have rev {u v} (h : R u v) : R v u := by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact (Relation.ReflTransGen.single (reverse hbc)).trans ih
  exact fun u v => (rev (reach u)).trans (reach v)

private theorem pistol_tiles (w h : ℕ) (hp : (w = 2 ∧ h = 6) ∨ (w = 3 ∧ h = 4)) :
    Tiles pistol (rectangle (w, h)) := by
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let a := pistol.image (place true false false (0, 0))
    let b := pistol.image (place true true true (1, 5))
    refine ⟨{a, b}, by decide, ?_, ?_⟩
    · intro p hp q hq hne
      simp only [mem_insert, mem_singleton] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · exact (hne rfl).elim
      · exact (by decide : Disjoint a b)
      · exact (by decide : Disjoint b a)
      · exact (hne rfl).elim
    · intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · exact ⟨true, false, false, (0, 0), rfl⟩
      · obtain rfl := mem_singleton.mp hp
        exact ⟨true, true, true, (1, 5), rfl⟩
  · let a := pistol.image (place true false false (0, 0))
    let b := pistol.image (place true true true (2, 3))
    refine ⟨{a, b}, by decide, ?_, ?_⟩
    · intro p hp q hq hne
      simp only [mem_insert, mem_singleton] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · exact (hne rfl).elim
      · exact (by decide : Disjoint a b)
      · exact (by decide : Disjoint b a)
      · exact (hne rfl).elim
    · intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · exact ⟨true, false, false, (0, 0), rfl⟩
      · obtain rfl := mem_singleton.mp hp
        exact ⟨true, true, true, (2, 3), rfl⟩

private theorem pistol_area_ge {r : ℕ × ℕ} (hr : 0 < r.1) (hs : r.1 ≤ r.2)
    (ht : Tiles pistol (rectangle r)) : 12 ≤ r.1 * r.2 := by
  obtain ⟨s, fx, fy, o, hf⟩ := fit_tile hr (hr.trans_le hs) ht
  have h₀ := (mem_rectangle_iff _ _).mp (hf (0, 1) (by decide))
  have h₁ := (mem_rectangle_iff _ _).mp (hf (3, 0) (by decide))
  have hshort : 2 ≤ r.1 := by
    cases s <;> cases fx <;> cases fy <;> simp [place] at h₀ h₁ <;> omega
  have hlong : 4 ≤ r.2 := by
    cases s <;> cases fx <;> cases fy <;> simp [place] at h₀ h₁ <;> omega
  have hprod : 8 ≤ r.1 * r.2 := Nat.mul_le_mul hshort hlong
  have hd := area_dvd ht
  change 6 ∣ r.1 * r.2 at hd
  omega

private theorem prod_lt_of_strict_subrectangle {r s : ℕ × ℕ}
    (hr : 0 < r.1) (hr' : 0 < r.2) (h₀ : r.1 ≤ s.1) (h₁ : r.2 ≤ s.2) (hne : r ≠ s) :
    r.1 * r.2 < s.1 * s.2 := by
  by_cases he : r.1 = s.1
  · have hh : r.2 < s.2 := lt_of_le_of_ne h₁ (fun h => hne (Prod.ext he h))
    rw [← he]
    exact Nat.mul_lt_mul_of_pos_left hh hr
  · exact (Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne h₀ he) hr').trans_le (Nat.mul_le_mul_left _ h₁)

private theorem pistol_irreducible {w h : ℕ} (hp : (w = 2 ∧ h = 6) ∨ (w = 3 ∧ h = 4)) :
    Irreducible pistol (w, h) := by
  have harea : w * h = 12 := by rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  refine ⟨by omega, by omega, pistol_tiles w h hp, ?_⟩
  intro r hr hs h₀ h₁ hne ht
  have hlt := prod_lt_of_strict_subrectangle hr (hr.trans_le hs) h₀ h₁ hne
  change r.1 * r.2 < w * h at hlt
  exact (not_lt_of_ge (pistol_area_ge hr hs ht)) (harea ▸ hlt)

private def Below (p : Finset Cell) (r s : ℕ × ℕ) : Prop :=
  0 < s.1 ∧ s.1 ≤ s.2 ∧ s.1 ≤ r.1 ∧ s.2 ≤ r.2 ∧ Tiles p (rectangle s)

private theorem exists_minimal_below {p : Finset Cell} {r : ℕ × ℕ} (h : Below p r r) :
    ∃ s, Below p r s ∧ Irreducible p s := by
  classical
  let good (a : ℕ) := ∃ s, Below p r s ∧ s.1 * s.2 = a
  have he : ∃ a, good a := ⟨_, r, h, rfl⟩
  obtain ⟨s, hs, harea⟩ := Nat.find_spec he
  refine ⟨s, hs, hs.1, hs.2.1, hs.2.2.2.2, ?_⟩
  intro t ht₀ ht₁ h₀ h₁ hne ht
  have hb : Below p r t := ⟨ht₀, ht₁, h₀.trans hs.2.2.1, h₁.trans hs.2.2.2.1, ht⟩
  have hlt := prod_lt_of_strict_subrectangle ht₀ (ht₀.trans_le ht₁) h₀ h₁ hne
  exact (not_lt_of_ge (Nat.find_min' he ⟨t, hb, rfl⟩)) (harea ▸ hlt)

private def Seeds (n : ℕ) : Prop :=
  ∃ (p : Finset Cell) (r : Fin n → ℕ × ℕ), IsPolyomino p ∧ (∀ i, Below p (r i) (r i)) ∧
    ∀ i j, i ≠ j → ¬ ∃ s, Below p (r i) s ∧ Below p (r j) s

private theorem answer_of_seeds {n : ℕ} (h : Seeds n) :
    ∃ (p : Finset Cell) (rects : Finset (ℕ × ℕ)),
      IsPolyomino p ∧ rects.card = n ∧ (∀ r ∈ rects, Irreducible p r) ∧
      ∀ r ∈ rects, ∀ s ∈ rects, r ≠ s → ¬ Tiles (rectangle r) (rectangle s) := by
  obtain ⟨p, r, hp, hr, hd⟩ := h
  choose s hs using fun i => exists_minimal_below (hr i)
  have hinj : Function.Injective s := by
    intro i j he
    by_contra hne
    exact hd i j hne ⟨s i, (hs i).1, he ▸ (hs j).1⟩
  refine ⟨p, univ.image s, hp, by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin], ?_, ?_⟩
  · intro q hq
    obtain ⟨i, _, rfl⟩ := mem_image.mp hq
    exact (hs i).2
  · intro a ha b hb hne
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := mem_image.mp hb
    exact irreducible_no_tiling (hs i).2 (hs j).2 hne

/-- Between three and six seed rectangles with pairwise disjoint tiled downsets. -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n → n ≤ 6 → Seeds n

/-- Seven or more seed rectangles with pairwise disjoint tiled downsets. -/
def H2 : Prop := ∀ n : ℕ, 7 ≤ n → Seeds n

theorem main : H1 → H2 → type_of% @OMA.S_mo_510284.main := by
  intro h₁ h₂ n hn
  have h26 := pistol_irreducible (w := 2) (h := 6) (Or.inl ⟨rfl, rfl⟩)
  have h34 := pistol_irreducible (w := 3) (h := 4) (Or.inr ⟨rfl, rfl⟩)
  by_cases hn₁ : n = 1
  · subst n
    refine ⟨pistol, {(2, 6)}, pistol_polyomino, rfl, ?_, ?_⟩
    · intro r hr
      obtain rfl := mem_singleton.mp hr
      exact h26
    · intro r hr s hs hne
      exact (hne ((mem_singleton.mp hr).trans (mem_singleton.mp hs).symm)).elim
  by_cases hn₂ : n = 2
  · subst n
    refine ⟨pistol, {(2, 6), (3, 4)}, pistol_polyomino, by decide, ?_, ?_⟩
    · intro r hr
      simp only [mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact h26
      · exact h34
    · intro r hr s hs hne
      simp only [mem_insert, mem_singleton] at hr hs
      rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
      · exact (hne rfl).elim
      · exact irreducible_no_tiling h26 h34 hne
      · exact irreducible_no_tiling h34 h26 hne
      · exact (hne rfl).elim
  by_cases hsmall : n ≤ 6
  · exact answer_of_seeds (h₁ n (by omega) hsmall)
  exact answer_of_seeds (h₂ n (by omega))

end OMA.R_mo_510284_R1

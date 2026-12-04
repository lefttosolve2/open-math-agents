import OMAReductions.R_Erdos101_erdos_101_R3_H2_R7_H2_R2_H2_R2
import Mathlib

/-!
# Anchored four-point lines with intersecting anchor pairs

Step `H1` of the reduction `Erdos101.erdos_101.R3.H2.R7.H2.R2.H2.R2`.

Fix a finite set `B` of anchors and a finite set `W` of points, and give every point
`p ∈ W` a pair `{a p, b p} ⊆ B` of anchors whose line contains no other point of `W`
(a *private secant* of `p`).  Then the number of four-point lines of `W` that carry two
distinct points with intersecting anchor pairs is at most `|B|³`.

Every counted line is contained in the image of `B × B × B`:

* a point of `W` is determined by its anchor pair, because two points `p, p'` of `W`
  with `{a p, b p} = {a p', b p'}` both lie on the private secant `line[ℝ, a p, b p]`,
  which meets `W` only in `p`, so `p' = p`.  Hence there is a function `phi` with
  `phi c u = p` whenever `p ∈ W` and `{a p, b p} = {c, u}`;
* a counted line carries `p ≠ q ∈ W` whose anchor pairs meet, say in `c`; writing
  `{a p, b p} = {c, u}` and `{a q, b q} = {c, v}`, the line is
  `line[ℝ, p, q] = line[ℝ, phi c u, phi c v]`.

So the counted lines inject into `B × B × B`, giving the bound `|B|³`.  The argument does
not use that the lines contain *exactly* four points of `W`.
-/

open EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R2 (four_lines_finite line_through)

namespace OMAAnchorTriple

/-- Two points of `W` with the same two-element anchor set coincide: each lies on its
own private secant, and the two secants are the same line, which contains only one point
of `W`. -/
theorem eq_of_anchor_pair_eq {B W : Finset ℝ²} {a b : ℝ² → ℝ²}
    (h : ∀ p ∈ W, a p ∈ B ∧ b p ∈ B ∧ a p ≠ b p ∧
      W.filter (fun x => x ∈ line[ℝ, a p, b p]) = {p})
    {p p' : ℝ²} (hp : p ∈ W) (hp' : p' ∈ W)
    (hsame : ({a p, b p} : Finset ℝ²) = {a p', b p'}) : p = p' := by
  have hline : line[ℝ, a p', b p'] = line[ℝ, a p, b p] := by
    have hset : (({a p', b p'} : Finset ℝ²) : Set ℝ²) = (({a p, b p} : Finset ℝ²) : Set ℝ²) := by
      rw [hsame]
    simpa using congrArg (fun s : Set ℝ² => affineSpan ℝ s) hset
  have hmem' : p' ∈ line[ℝ, a p', b p'] := by
    have h1 : p' ∈ W.filter (fun x => x ∈ line[ℝ, a p', b p']) := by
      rw [(h p' hp').2.2.2]
      exact Finset.mem_singleton_self p'
    exact (Finset.mem_filter.mp h1).2
  have hmem : p' ∈ line[ℝ, a p, b p] := hline ▸ hmem'
  have hfilt : p' ∈ W.filter (fun x => x ∈ line[ℝ, a p, b p]) :=
    Finset.mem_filter.mpr ⟨hp', hmem⟩
  rw [(h p hp).2.2.2] at hfilt
  have hpp' : p' = p := by simpa using hfilt
  exact hpp'.symm

/-- A two-element set is determined by one of its elements together with the other one. -/
theorem pair_eq_of_mem (x y c : ℝ²) (hc : c ∈ ({x, y} : Finset ℝ²)) :
    ({x, y} : Finset ℝ²) = {c, if x = c then y else x} := by
  rcases (by simpa using hc : c = x ∨ c = y) with h1 | h1
  · rw [h1]; simp
  · rw [h1]
    by_cases h : x = y
    · rw [if_pos h]; simp [h]
    · rw [if_neg h]
      exact Finset.pair_comm x y

/-- The number of lines of `W` carrying two distinct points with intersecting anchor
pairs is at most `|B|³`, under the private-secant hypothesis. -/
theorem anchor_triple_bound (B W : Finset ℝ²) (a b : ℝ² → ℝ²)
    (h : ∀ p ∈ W, a p ∈ B ∧ b p ∈ B ∧ a p ≠ b p ∧
      W.filter (fun x => x ∈ line[ℝ, a p, b p]) = {p}) :
    (((four_lines_finite W).toFinset).filter fun l =>
      ∃ p ∈ W, ∃ q ∈ W, p ≠ q ∧ p ∈ l ∧ q ∈ l ∧
        ¬ Disjoint ({a p, b p} : Finset ℝ²) {a q, b q}).card ≤ B.card ^ 3 := by
  classical
  set A : Finset (AffineSubspace ℝ ℝ²) := ((four_lines_finite W).toFinset).filter fun l =>
      ∃ p ∈ W, ∃ q ∈ W, p ≠ q ∧ p ∈ l ∧ q ∈ l ∧
        ¬ Disjoint ({a p, b p} : Finset ℝ²) {a q, b q} with hAdef
  have hA : ∀ l ∈ A, ∃ p ∈ W, ∃ q ∈ W, p ≠ q ∧ p ∈ l ∧ q ∈ l ∧
      ¬ Disjoint ({a p, b p} : Finset ℝ²) {a q, b q} := fun l hl =>
    (Finset.mem_filter.mp hl).2
  have hA4 : ∀ l ∈ A, l ∈ (four_lines_finite W).toFinset := fun l hl =>
    (Finset.mem_filter.mp hl).1
  -- the point of `W` with anchor pair `{c, u}`, if it exists
  let phi : ℝ² → ℝ² → ℝ² := fun c u =>
    if hh : ∃ p ∈ W, ({a p, b p} : Finset ℝ²) = {c, u} then Classical.choose hh else c
  have phi_eq : ∀ (c u p : ℝ²), p ∈ W → ({a p, b p} : Finset ℝ²) = {c, u} → phi c u = p := by
    intro c u p hp hpair
    have hh : ∃ p ∈ W, ({a p, b p} : Finset ℝ²) = {c, u} := ⟨p, hp, hpair⟩
    have hspec := Classical.choose_spec hh
    have huniq : Classical.choose hh = p :=
      eq_of_anchor_pair_eq h hspec.1 hp (hspec.2.trans hpair.symm)
    dsimp only [phi]
    rw [dif_pos hh]
    exact huniq
  -- every counted line is in the image of `B × B × B`
  have himage : A ⊆ (B ×ˢ (B ×ˢ B)).image
      (fun t : ℝ² × ℝ² × ℝ² => line[ℝ, phi t.1 t.2.1, phi t.1 t.2.2]) := by
    intro l hl
    obtain ⟨p, hp, q, hq, hpq, hpl, hql, hnd⟩ := hA l hl
    obtain ⟨c, hcP, hcQ⟩ := Finset.not_disjoint_iff.mp hnd
    have haP : a p ∈ B := (h p hp).1
    have hbP : b p ∈ B := (h p hp).2.1
    have haQ : a q ∈ B := (h q hq).1
    have hbQ : b q ∈ B := (h q hq).2.1
    have hcB : c ∈ B := by
      rcases (by simpa using hcP : c = a p ∨ c = b p) with hc | hc
      · rw [hc]; exact haP
      · rw [hc]; exact hbP
    have huB : (if a p = c then b p else a p) ∈ B := by
      by_cases hc : a p = c
      · rw [if_pos hc]; exact hbP
      · rw [if_neg hc]; exact haP
    have hvB : (if a q = c then b q else a q) ∈ B := by
      by_cases hc : a q = c
      · rw [if_pos hc]; exact hbQ
      · rw [if_neg hc]; exact haQ
    have hl4 : l ∈ linesWithPointsFor 4 (W : Set ℝ²) :=
      (Set.Finite.mem_toFinset _).mp (hA4 l hl)
    have e1 : line[ℝ, p, q] = l := line_through hl4 hpl hql hpq
    have hpu : phi c (if a p = c then b p else a p) = p :=
      phi_eq c _ p hp (pair_eq_of_mem (a p) (b p) c hcP)
    have hqv : phi c (if a q = c then b q else a q) = q :=
      phi_eq c _ q hq (pair_eq_of_mem (a q) (b q) c hcQ)
    refine Finset.mem_image.mpr
      ⟨((c, (if a p = c then b p else a p), (if a q = c then b q else a q)) : ℝ² × ℝ² × ℝ²),
        ?_, ?_⟩
    · refine Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
      · show c ∈ B
        exact hcB
      · show (if a p = c then b p else a p) ∈ B
        exact huB
      · show (if a q = c then b q else a q) ∈ B
        exact hvB
    · show line[ℝ, phi c (if a p = c then b p else a p), phi c (if a q = c then b q else a q)] = l
      rw [hpu, hqv, e1]
  have hprod : (B ×ˢ (B ×ˢ B)).card = B.card ^ 3 := by
    rw [Finset.card_product, Finset.card_product]
    ring
  calc A.card ≤ ((B ×ˢ (B ×ˢ B)).image
        (fun t : ℝ² × ℝ² × ℝ² => line[ℝ, phi t.1 t.2.1, phi t.1 t.2.2])).card :=
        Finset.card_le_card himage
    _ ≤ (B ×ˢ (B ×ˢ B)).card := Finset.card_image_le
    _ = B.card ^ 3 := hprod

end OMAAnchorTriple

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R2_H2_R2.H1 := by
  intro B W a b h
  exact OMAAnchorTriple.anchor_triple_bound B W a b h

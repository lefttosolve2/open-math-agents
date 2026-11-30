import OMAStatements.S_arxiv_2611_11443
import Mathlib

/-!
arxiv-2611.11443: finite independence models for the order axioms of the Hilbert plane
(arXiv 2611.11443, R. Volpe, Section 4, Models 4.1 to 4.3).

* not O2: three points, the three 2-point lines, empty betweenness.
* not O1: three points, the three 2-point lines, full betweenness.
* not O3: the affine plane AG(2,3) on `Fin 9` (point `k` has coordinates `(k / 3, k % 3)`),
  with `Betw x y z` iff `x, y, z` are distinct and collinear, i.e. distinct with coordinatewise
  sum `0` mod `3`. The line through `x ≠ y` is `ln x y`. Off a line `l`, two distinct points are
  on the same side iff they lie on a common parallel of `l`, which gives O4.

The 3-point models are checked by `decide`; for the 9-point model each axiom is reduced by hand
to a quantifier statement over `Fin 9` about the Boolean collinearity table, checked by `decide`.

AI-assisted (Claude). Credit @timlantin.
-/

namespace OMA.P11443

open OMA.S_arxiv_2611_11443 OMA.S_arxiv_2611_11443.IncOrder

def col (x y z : Fin 9) : Bool :=
  x != y && y != z && x != z && (x.val / 3 + y.val / 3 + z.val / 3) % 3 == 0 &&
    (x.val % 3 + y.val % 3 + z.val % 3) % 3 == 0

def on (x y z : Fin 9) : Bool := z == x || z == y || col x z y

def ln (x y : Fin 9) : Finset (Fin 9) := Finset.univ.filter fun z => on x y z = true

def M9 : IncOrder (Fin 9) where
  lines := (Finset.univ.filter fun p : Fin 9 × Fin 9 => p.1 ≠ p.2).image fun p => ln p.1 p.2
  Betw x y z := col x y z = true

def SS (x y A B : Fin 9) : Prop :=
  A = B ∨ ¬ ∃ X, (X = A ∨ X = B ∨ col A X B = true) ∧ on x y X = true

def OS (x y A B : Fin 9) : Prop :=
  A ≠ B ∧ ∃ X, (X = A ∨ X = B ∨ col A X B = true) ∧ on x y X = true

instance (x y A B : Fin 9) : Decidable (SS x y A B) :=
  inferInstanceAs (Decidable (A = B ∨ ¬ ∃ X, (X = A ∨ X = B ∨ col A X B = true) ∧ on x y X = true))

instance (x y A B : Fin 9) : Decidable (OS x y A B) :=
  inferInstanceAs (Decidable (A ≠ B ∧ ∃ X, (X = A ∨ X = B ∨ col A X B = true) ∧ on x y X = true))

theorem mem_ln {x y z : Fin 9} : z ∈ ln x y ↔ on x y z = true := by simp [ln]

theorem mem_lines {l : Finset (Fin 9)} : l ∈ M9.lines ↔ ∃ x y, x ≠ y ∧ l = ln x y := by
  simp only [M9, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨x, y, h, rfl⟩; exact ⟨x, y, h, rfl⟩
  · rintro ⟨x, y, h, rfl⟩; exact ⟨x, y, h, rfl⟩

theorem ss_iff {x y A B : Fin 9} : M9.SameSide (ln x y) A B ↔ SS x y A B := by
  simp only [SameSide, InSeg, M9, mem_ln, SS]

theorem os_iff {x y A B : Fin 9} : M9.OppSide (ln x y) A B ↔ OS x y A B := by
  simp only [OppSide, InSeg, M9, mem_ln, OS]

theorem f1 : ∀ x y : Fin 9, on x y x = true ∧ on x y y = true := by decide

set_option maxRecDepth 100000 in
theorem f2 : ∀ A B x y : Fin 9, A ≠ B → x ≠ y → on x y A = true → on x y B = true →
    ∀ z, on x y z = on A B z := by decide

theorem f3 : ∀ x y : Fin 9, ¬ (on x y 0 = true ∧ on x y 1 = true ∧ on x y 3 = true) := by decide

set_option maxRecDepth 100000 in
theorem f4 : ∀ A B C : Fin 9, col A B C = true → A ≠ B ∧ B ≠ C ∧ A ≠ C ∧ col C B A = true := by
  decide

set_option maxRecDepth 100000 in
theorem f5 : ∀ B D : Fin 9, B ≠ D →
    ∃ t, col t B D = true ∧ col B t D = true ∧ col B D t = true := by decide

set_option maxRecDepth 100000 in
theorem f6 : ∀ x y : Fin 9, x ≠ y → ∀ A B C : Fin 9, on x y A ≠ true → on x y B ≠ true →
    on x y C ≠ true → SS x y A B → SS x y B C → SS x y A C := by decide

set_option maxRecDepth 100000 in
theorem f7 : ∀ x y : Fin 9, x ≠ y → ∀ A B C : Fin 9, on x y A ≠ true → on x y B ≠ true →
    on x y C ≠ true → OS x y A B → OS x y B C → SS x y A C := by decide

theorem m9 : M9.I1 ∧ M9.I2 ∧ M9.I3 ∧ M9.O1 ∧ M9.O2 ∧ M9.O4i ∧ M9.O4ii ∧ ¬ M9.O3 := by
  have hmem : ∀ x y : Fin 9, x ≠ y → ln x y ∈ M9.lines := fun x y h => mem_lines.mpr ⟨x, y, h, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B hAB
    refine ⟨ln A B, hmem A B hAB, mem_ln.mpr (f1 A B).1, mem_ln.mpr (f1 A B).2, ?_⟩
    intro l' hl' hA hB
    obtain ⟨x, y, hxy, rfl⟩ := mem_lines.mp hl'
    ext z
    rw [mem_ln, mem_ln, f2 A B x y hAB hxy (mem_ln.mp hA) (mem_ln.mp hB) z]
  · intro l hl
    obtain ⟨x, y, hxy, rfl⟩ := mem_lines.mp hl
    exact ⟨x, y, hxy, mem_ln.mpr (f1 x y).1, mem_ln.mpr (f1 x y).2⟩
  · refine ⟨0, 1, 3, by decide, by decide, by decide, ?_⟩
    rintro ⟨l, hl, h0, h1, h3⟩
    obtain ⟨x, y, hxy, rfl⟩ := mem_lines.mp hl
    exact f3 x y ⟨mem_ln.mp h0, mem_ln.mp h1, mem_ln.mp h3⟩
  · intro A B C h
    have h' : col A B C = true := h
    obtain ⟨h1, h2, h3, h4⟩ := f4 A B C h'
    refine ⟨⟨h1, h2, h3, ln A C, hmem A C h3, mem_ln.mpr (f1 A C).1, mem_ln.mpr ?_,
      mem_ln.mpr (f1 A C).2⟩, h4⟩
    simp [on, h']
  · intro B D hBD
    obtain ⟨t, h1, h2, h3⟩ := f5 B D hBD
    have ht : t ∈ ln B D := mem_ln.mpr (by simp [on, h2])
    exact ⟨ln B D, hmem B D hBD, mem_ln.mpr (f1 B D).1, mem_ln.mpr (f1 B D).2, t, t, t,
      ht, ht, ht, h1, h2, h3⟩
  · intro l hl A B C hA hB hC h1 h2
    obtain ⟨x, y, hxy, rfl⟩ := mem_lines.mp hl
    rw [mem_ln] at hA hB hC
    exact ss_iff.mpr (f6 x y hxy A B C hA hB hC (ss_iff.mp h1) (ss_iff.mp h2))
  · intro l hl A B C hA hB hC h1 h2
    obtain ⟨x, y, hxy, rfl⟩ := mem_lines.mp hl
    rw [mem_ln] at hA hB hC
    exact ss_iff.mpr (f7 x y hxy A B C hA hB hC (os_iff.mp h1) (os_iff.mp h2))
  · intro h
    have a : M9.Betw 0 1 2 := by show col 0 1 2 = true; decide
    have b : M9.Betw 1 0 2 := by show col 1 0 2 = true; decide
    have hl : (1 : Fin 9) ∈ ln 0 2 := mem_ln.mpr (by decide)
    rcases h 0 1 2 (by decide) (by decide) (by decide)
      ⟨ln 0 2, hmem 0 2 (by decide), mem_ln.mpr (f1 0 2).1, hl, mem_ln.mpr (f1 0 2).2⟩ with
      ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact h b
    · exact h a
    · exact h a

def L3 : Finset (Finset (Fin 3)) := {{0, 1}, {0, 2}, {1, 2}}

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem m3a : let M : IncOrder (Fin 3) := ⟨L3, fun _ _ _ => False⟩
    M.I1 ∧ M.I2 ∧ M.I3 ∧ M.O1 ∧ M.O3 ∧ M.O4i ∧ M.O4ii ∧ ¬ M.O2 := by
  simp only [I1, I2, I3, O1, O2, O3, O4i, O4ii, SameSide, OppSide, InSeg, L3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem m3b : let M : IncOrder (Fin 3) := ⟨L3, fun _ _ _ => True⟩
    M.I1 ∧ M.I2 ∧ M.I3 ∧ M.O2 ∧ M.O3 ∧ M.O4i ∧ M.O4ii ∧ ¬ M.O1 := by
  simp only [I1, I2, I3, O1, O2, O3, O4i, O4ii, SameSide, OppSide, InSeg, L3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

end OMA.P11443

open OMA.S_arxiv_2611_11443 OMA.S_arxiv_2611_11443.IncOrder in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_11443.main :=
  ⟨⟨Fin 3, inferInstance, _, by simp, OMA.P11443.m3a⟩,
   ⟨Fin 3, inferInstance, _, by simp, OMA.P11443.m3b⟩,
   ⟨Fin 9, inferInstance, OMA.P11443.M9, by simp, OMA.P11443.m9⟩⟩

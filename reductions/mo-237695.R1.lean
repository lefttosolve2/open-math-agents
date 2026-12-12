import OMAStatements.S_mo_237695
import Mathlib

-- Credit: @chaselario
-- Source: nim, https://mathoverflow.net/questions/237695
-- Window idea: @JJYYY-JJY, mo-237695 desk note 1682882. See also
-- @hooplajoop, note 1803004. No packet-routing rule is assumed here:
-- the homogeneous routing problem is left explicitly as a hypothesis.

namespace OMA.R_mo_237695_R1

open OMA.S_mo_237695 List

-- Restrict a rail to selected contacts, preserving all list comparisons.
private lemma restrict_sublist {α β : Type} {g : α → β} (hg : Function.Injective g)
    (xs : List β) : (xs.filterMap (Function.partialInv g)).map g <+ xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.filterMap_cons]
    cases he : Function.partialInv g x with
    | none => exact ih.cons x
    | some a =>
      have hax : g a = x := (hg.isPartialInv a x).mp he
      simpa [hax] using ih.cons_cons x

private lemma keep_mem {α β : Type} {g : α → β} (hg : Function.Injective g)
    (xs : List β) (a : α) :
    a ∈ xs.filterMap (Function.partialInv g) ↔ g a ∈ xs := by
  constructor
  · intro h
    exact (restrict_sublist hg xs).subset (List.mem_map_of_mem h)
  · intro h
    exact List.mem_filterMap.mpr ⟨g a, h, Function.partialInv_left hg a⟩

private lemma keep_pair {α β : Type} {g : α → β} (hg : Function.Injective g)
    (xs : List β) (a b : α) :
    [a, b] <+ xs.filterMap (Function.partialInv g) ↔ [g a, g b] <+ xs := by
  constructor
  · intro h
    exact (h.map g).trans (restrict_sublist hg xs)
  · intro h
    simpa [List.filterMap_cons, Function.partialInv_left hg] using
      h.filterMap (Function.partialInv g)

-- Index a retained window by the quotient, and leave the offset unchanged.
private lemma block_bound {L m : ℕ} (a : Fin m) (u : Fin L) :
    u.val + L * a.val < m * L := by
  have h := Nat.mul_le_mul_left L a.isLt
  rw [Nat.mul_succ, Nat.mul_comm L m] at h
  omega

private lemma select_windows {B L m K : ℕ} (hL : 0 < L) (hK : B * L ≤ K)
    (φ : Fin m → Fin B) (hφ : StrictMono φ) :
    ∃ g : Fin (m * L) → Fin K, StrictMono g ∧
      (∀ x y : Fin (m * L), x.val / L = y.val / L →
        (g x).val + y.val = (g y).val + x.val) ∧
      ∀ (a : Fin m) (u : Fin L),
        (g ⟨u.val + L * a.val, block_bound a u⟩).val = u.val + L * (φ a).val := by
  let row := fun x : Fin (m * L) => (⟨x.val / L, (Nat.div_lt_iff_lt_mul hL).mpr x.isLt⟩ : Fin m)
  let off := fun x : Fin (m * L) => (⟨x.val % L, Nat.mod_lt _ hL⟩ : Fin L)
  let g := fun x : Fin (m * L) =>
    (⟨(off x).val + L * (φ (row x)).val, (block_bound _ _).trans_le hK⟩ : Fin K)
  have split (x : Fin (m * L)) : (off x).val + L * (row x).val = x.val :=
    Nat.mod_add_div _ _
  have same (x y : Fin (m * L)) (h : row x = row y) :
      (g x).val + y.val = (g y).val + x.val := by
    have hx := split x
    rw [h] at hx
    dsimp only [g]
    rw [h]
    have hy := split y
    omega
  refine ⟨g, ?_, fun x y h => same x y (Fin.ext h), ?_⟩
  · intro x y hxy
    have h : row x ≤ row y := Nat.div_le_div_right (show x.val ≤ y.val from hxy.le)
    change (g x).val < (g y).val
    rcases h.eq_or_lt with he | ht
    · have := same x y he
      have : x.val < y.val := hxy
      omega
    · have hstep := Nat.mul_le_mul_left L
        (show (φ (row x)).val + 1 ≤ (φ (row y)).val from hφ ht)
      rw [Nat.mul_succ] at hstep
      have hoff := (off x).isLt
      dsimp only [g]
      omega
  · intro a u
    have hr : row ⟨u.val + L * a.val, block_bound a u⟩ = a := by
      apply Fin.ext
      simp [row, Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt u.isLt]
    dsimp only [g]
    rw [hr]
    simp [off, Nat.mod_eq_of_lt u.isLt]

/-- Ordered finite Ramsey with the diagonal retained. The same color
space may encode both window types and inter-window comparisons. -/
def H1 : Prop :=
  ∀ (α : Type) [Fintype α] (m : ℕ), ∃ B : ℕ, ∀ color : Fin B → Fin B → α,
    ∃ φ : Fin m → Fin B, StrictMono φ ∧
      ∀ a b c d : Fin m, a ≤ b → c ≤ d → (a = b ↔ c = d) →
        color (φ a) (φ b) = color (φ c) (φ d)

/-- The routing core is a bounded family of ordered templates for each n.
All windows have the same rail word and internal orders, and all ordered
pairs of windows have the same comparison table. Only spare edges within
one window may be used. No turns are prescribed in advance. -/
def H2 : Prop :=
  ∀ n : ℕ, ∃ L m : ℕ, 1 < L ∧ 2 ≤ m ∧
    ∀ (D : Configuration n) (j : Fin m → Fin L → Fin D.crossings),
      D.WellFormed → D.crossings = m * L →
      (∀ a u, (j a u).val = u.val + L * a.val) →
      (∀ a b c d : Fin m, a ≤ b → c ≤ d → (a = b ↔ c = d) →
        ∀ (i : Fin n) (u v : Fin L),
          (j a u ∈ D.originalOrder i ↔ j c u ∈ D.originalOrder i) ∧
          ([j a u, j b v] <+ D.originalOrder i ↔ [j c u, j d v] <+ D.originalOrder i)) →
      ∃ P : ∀ i, D.EndWalk i, (∀ i, (P i).IsPath) ∧
        (∀ i j, i ≠ j → ∀ e : D.Segment,
          ¬ (D.usesSegment (P i) e ∧ D.usesSegment (P j) e)) ∧
        (∀ i j, i ≠ j → ∀ c : Fin D.crossings,
          ¬ (D.goesStraight (P i) c ∧ D.goesStraight (P j) c)) ∧
        (∀ i (e : D.Segment), D.usesSegment (P i) e → e.val.1 = none →
          ∃ x y : Fin D.crossings, e.val.2 = (.inl x, .inl y) ∧ x.val / L = y.val / L) ∧
        ∃ i, ∃ e : D.Segment, D.usesSegment (P i) e ∧ e.val.1 = none

/-- Subdivision lifting. Expand compressed rail segments through the
omitted contacts; spare segments in use are not stretched. -/
def H3 : Prop :=
  ∀ (n L : ℕ) (C D : Configuration n) (g : Fin D.crossings → Fin C.crossings),
    0 < L → C.WellFormed → D.WellFormed → StrictMono g →
    (∀ x y : Fin D.crossings, x.val / L = y.val / L → (g x).val + y.val = (g y).val + x.val) →
    (∀ i, (D.originalOrder i).map g <+ C.originalOrder i) →
    ∀ P : ∀ i, D.EndWalk i, (∀ i, (P i).IsPath) →
      (∀ i j, i ≠ j → ∀ e : D.Segment,
        ¬ (D.usesSegment (P i) e ∧ D.usesSegment (P j) e)) →
      (∀ i j, i ≠ j → ∀ c : Fin D.crossings,
        ¬ (D.goesStraight (P i) c ∧ D.goesStraight (P j) c)) →
      (∀ i (e : D.Segment), D.usesSegment (P i) e → e.val.1 = none →
        ∃ x y : Fin D.crossings, e.val.2 = (.inl x, .inl y) ∧ x.val / L = y.val / L) →
      ∃ R : ∀ i, C.EndWalk i, (∀ i, (R i).IsPath) ∧
        (∀ i j, i ≠ j → ∀ e : C.Segment,
          ¬ (C.usesSegment (R i) e ∧ C.usesSegment (R j) e)) ∧
        (∀ i j, i ≠ j → ∀ c : Fin C.crossings,
          ¬ (C.goesStraight (R i) c ∧ C.goesStraight (R j) c)) ∧
        ∀ i (e : D.Segment), D.usesSegment (P i) e → e.val.1 = none →
          ∃ e' : C.Segment, C.usesSegment (R i) e' ∧ e'.val.1 = none

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_237695.main := by
  classical
  intro ramsey route expand n
  obtain ⟨L, m, hL, _, hr⟩ := route n
  obtain ⟨B, hb⟩ := ramsey (Fin n → Fin L → Fin L → Bool × Bool) m
  refine ⟨B * L, ?_⟩
  intro C h
  obtain ⟨hC, hK⟩ := h
  let pos := fun (a : Fin B) (u : Fin L) =>
    (⟨u.val + L * a.val, (block_bound a u).trans hK⟩ : Fin C.crossings)
  let color := fun (a b : Fin B) (i : Fin n) (u v : Fin L) =>
    (decide (pos a u ∈ C.originalOrder i),
      decide ([pos a u, pos b v] <+ C.originalOrder i))
  obtain ⟨φ, hφ, uniform⟩ := hb color
  obtain ⟨g, hg, same, offset⟩ := select_windows (by omega : 0 < L) hK.le φ hφ
  let D : Configuration n :=
    ⟨m * L, fun i => (C.originalOrder i).filterMap (Function.partialInv g)⟩
  let j := fun (a : Fin m) (u : Fin L) =>
    (⟨u.val + L * a.val, block_bound a u⟩ : Fin (m * L))
  have point (a : Fin m) (u : Fin L) : g (j a u) = pos (φ a) u :=
    Fin.ext (offset a u)
  have sub (i : Fin n) : (D.originalOrder i).map g <+ C.originalOrder i :=
    restrict_sublist hg.injective _
  have mem (i : Fin n) (x : Fin (m * L)) :
      x ∈ D.originalOrder i ↔ g x ∈ C.originalOrder i := keep_mem hg.injective _ x
  have wf : D.WellFormed := by
    constructor
    · intro i
      exact ((hC.1 i).sublist (sub i)).of_map g
    · intro x
      obtain ⟨i, hi, unique⟩ := hC.2 (g x)
      exact ⟨i, (mem i x).mpr hi, fun k hk => unique k ((mem k x).mp hk)⟩
  have pair (i : Fin n) (x y : Fin (m * L)) :
      [x, y] <+ D.originalOrder i ↔ [g x, g y] <+ C.originalOrder i :=
    keep_pair hg.injective _ x y
  have table : ∀ a b c d : Fin m, a ≤ b → c ≤ d → (a = b ↔ c = d) →
      ∀ (i : Fin n) (u v : Fin L),
        (j a u ∈ D.originalOrder i ↔ j c u ∈ D.originalOrder i) ∧
        ([j a u, j b v] <+ D.originalOrder i ↔ [j c u, j d v] <+ D.originalOrder i) := by
    intro a b c d hab hcd he i u v
    have hc := congrFun (congrFun (congrFun (uniform a b c d hab hcd he) i) u) v
    rw [mem, mem, pair, pair, point, point, point, point]
    simpa [color, Prod.mk.injEq] using hc
  obtain ⟨P, hp, he, hturn, hlocal, i, e, hu, hs⟩ := hr D j wf rfl (fun _ _ => rfl) table
  obtain ⟨R, hpath, hedges, hcross, spare⟩ :=
    expand n L C D g (by omega) hC wf hg same sub P hp he hturn hlocal
  obtain ⟨e', hu', hs'⟩ := spare i e hu hs
  refine ⟨R, hpath, hedges, hcross, ?_⟩
  intro unchanged
  have := (unchanged i e').mp hu'
  rw [hs'] at this
  contradiction

end OMA.R_mo_237695_R1

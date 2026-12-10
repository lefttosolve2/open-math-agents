import OMAReductions.R_opg_decomposing_an_even_tournament_in_directed_paths_R1
import Mathlib

-- Reduction opg-decomposing-an-even-tournament-in-directed-paths.R1.H1.R1
-- Credit: @para1lel

/-!
A balanced cut with every cross arc oriented forward admits one path per
cross arc. Assign each internal arc to the path determined by reversing its
pair of indices, so each path extends at most once at each end.

When all vertices have in- and outdegrees differing by exactly one, add one
vertex to balance them. Deleting that vertex from each Hamilton cycle of the
completion gives the required paths. The proof computes their number from
the original tournament's excess.
-/

namespace OMA.R_opg_decomposing_an_even_tournament_in_directed_paths_R1_H1_R1

open Finset

private def Tour {V : Type} (D : Digraph V) : Prop :=
  (∀ v, ¬ D.Adj v v) ∧ ∀ u v, u ≠ v → (D.Adj u v ↔ ¬ D.Adj v u)

private def GoodPath {V : Type} (D : Digraph V) (l : List V) : Prop :=
  2 ≤ l.length ∧ l.Nodup ∧ ∀ p ∈ l.zip l.tail, D.Adj p.1 p.2

private def gain {V : Type} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (v : V) : ℕ :=
  (univ.filter (fun w => D.Adj v w)).card - (univ.filter (fun w => D.Adj w v)).card

private def Packing {V : Type} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] : Prop :=
  ∃ L : List (List V), L.Nodup ∧ (∀ l ∈ L, GoodPath D l) ∧
    (∀ u v : V, D.Adj u v → ∃! l : List V, l ∈ L ∧ (u,v) ∈ l.zip l.tail) ∧
    L.length = ∑ v, gain D v

private def Cut {V : Type} (D : Digraph V) : Prop :=
  ∃ (k : ℕ) (e : Fin k ⊕ Fin k ≃ V), ∀ i j, D.Adj (e (.inl i)) (e (.inr j))

private def cutPath {V : Type} (D : Digraph V) [DecidableRel D.Adj] {k : ℕ}
    (e : Fin k ⊕ Fin k ≃ V) (i j : Fin k) : List V :=
  let x := e (.inl i)
  let y := e (.inr j)
  let a := e (.inl j)
  let b := e (.inr i)
  (if D.Adj a x then [a] else []) ++ [x,y] ++ (if D.Adj y b then [b] else [])

private theorem cutPath_arcs {V : Type} (D : Digraph V) [DecidableRel D.Adj] {k : ℕ}
    (e : Fin k ⊕ Fin k ≃ V) (i j : Fin k) (u v : V) :
    let l := cutPath D e i j
    (u,v) ∈ l.zip l.tail ↔
      (u = e (.inl i) ∧ v = e (.inr j)) ∨
      (u = e (.inl j) ∧ v = e (.inl i) ∧ D.Adj (e (.inl j)) (e (.inl i))) ∨
      (u = e (.inr j) ∧ v = e (.inr i) ∧ D.Adj (e (.inr j)) (e (.inr i))) := by
  by_cases h₁ : D.Adj (e (.inl j)) (e (.inl i)) <;>
    by_cases h₂ : D.Adj (e (.inr j)) (e (.inr i)) <;>
    simp [cutPath, h₁, h₂, or_comm, or_left_comm, and_comm]

private theorem cutPath_good {V : Type} (D : Digraph V) [DecidableRel D.Adj] {k : ℕ}
    (e : Fin k ⊕ Fin k ≃ V) (t : Tour D)
    (cross : ∀ i j, D.Adj (e (.inl i)) (e (.inr j))) (i j : Fin k) :
    GoodPath D (cutPath D e i j) := by
  have neLeft : D.Adj (e (.inl j)) (e (.inl i)) → e (.inl j) ≠ e (.inl i) := by
    intro h h'
    rw [h'] at h
    exact t.1 _ h
  have neRight : D.Adj (e (.inr j)) (e (.inr i)) → e (.inr j) ≠ e (.inr i) := by
    intro h h'
    rw [h'] at h
    exact t.1 _ h
  refine ⟨?_, ?_, ?_⟩
  · by_cases h₁ : D.Adj (e (.inl j)) (e (.inl i)) <;>
      by_cases h₂ : D.Adj (e (.inr j)) (e (.inr i)) <;> simp [cutPath, h₁, h₂]
  · by_cases h₁ : D.Adj (e (.inl j)) (e (.inl i)) <;>
      by_cases h₂ : D.Adj (e (.inr j)) (e (.inr i)) <;>
      simp_all [cutPath]
  · rintro ⟨u,v⟩ hv
    rcases (cutPath_arcs D e i j u v).mp hv with h | h | h
    · exact h.1.symm ▸ h.2.symm ▸ cross _ _
    · exact h.1.symm ▸ h.2.1.symm ▸ h.2.2
    · exact h.1.symm ▸ h.2.1.symm ▸ h.2.2

private theorem cutPath_cover {V : Type} (D : Digraph V) [DecidableRel D.Adj] {k : ℕ}
    (e : Fin k ⊕ Fin k ≃ V) (t : Tour D)
    (cross : ∀ i j, D.Adj (e (.inl i)) (e (.inr j))) (u v : V) (h : D.Adj u v) :
    ∃! p : Fin k × Fin k, (u,v) ∈ (cutPath D e p.1 p.2).zip (cutPath D e p.1 p.2).tail := by
  obtain ⟨a, rfl⟩ := e.surjective u
  obtain ⟨b, rfl⟩ := e.surjective v
  have inj (i j : Fin k ⊕ Fin k) : e i = e j ↔ i = j := ⟨fun h => e.injective h, congrArg e⟩
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      refine ⟨(j,i), (cutPath_arcs D e j i _ _).mpr (Or.inr (Or.inl ⟨rfl,rfl,h⟩)), ?_⟩
      rintro ⟨x,y⟩ hy
      have hh := (cutPath_arcs D e x y _ _).mp hy
      simp only [inj, Sum.inl.injEq, Sum.inl_ne_inr, false_and, and_false, or_false, false_or] at hh
      exact Prod.ext hh.2.1.symm hh.1.symm
    | inr j =>
      refine ⟨(i,j), (cutPath_arcs D e i j _ _).mpr (Or.inl ⟨rfl,rfl⟩), ?_⟩
      rintro ⟨x,y⟩ hy
      have hh := (cutPath_arcs D e x y _ _).mp hy
      simp only [inj, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl,
        false_and, and_false, or_false] at hh
      exact Prod.ext hh.1.symm hh.2.symm
  | inr i =>
    cases b with
    | inl j =>
      exact False.elim (((t.2 _ _ (fun hd => Sum.inr_ne_inl (e.injective hd))).mp h) (cross _ _))
    | inr j =>
      refine ⟨(j,i), (cutPath_arcs D e j i _ _).mpr (Or.inr (Or.inr ⟨rfl,rfl,h⟩)), ?_⟩
      rintro ⟨x,y⟩ hy
      have hh := (cutPath_arcs D e x y _ _).mp hy
      simp only [inj, Sum.inr.injEq, Sum.inr_ne_inl, false_and, and_false, false_or] at hh
      exact Prod.ext hh.2.1.symm hh.1.symm

private theorem cut_gain {V : Type} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] {k : ℕ}
    (e : Fin k ⊕ Fin k ≃ V) (t : Tour D)
    (cross : ∀ i j, D.Adj (e (.inl i)) (e (.inr j))) :
    (∑ v, gain D v) = k * k := by
  classical
  let A (x y : Fin k ⊕ Fin k) : ℕ := if D.Adj (e x) (e y) then 1 else 0
  have forward (i j : Fin k) : A (.inl i) (.inr j) = 1 := if_pos (cross i j)
  have backward (i j : Fin k) : A (.inr i) (.inl j) = 0 :=
    if_neg ((t.2 _ _ (fun h => Sum.inl_ne_inr (e.injective h))).mp (cross j i))
  have gain_eq (x : Fin k ⊕ Fin k) : gain D (e x) = (∑ y, A x y) - (∑ y, A y x) := by
    unfold gain
    have h₁ := Fintype.sum_equiv e (A x) (fun y => if D.Adj (e x) y then (1 : ℕ) else 0) (fun _ => rfl)
    have h₂ := Fintype.sum_equiv e (fun y => A y x) (fun y => if D.Adj y (e x) then (1 : ℕ) else 0) (fun _ => rfl)
    rw [show (∑ y, A x y) = (univ.filter (fun y => D.Adj (e x) y)).card by
      rw [h₁, ← sum_filter]; simp,
      show (∑ y, A y x) = (univ.filter (fun y => D.Adj y (e x))).card by
        rw [h₂, ← sum_filter]; simp]
  have indeg (x : Fin k ⊕ Fin k) (part : Fin k → Fin k ⊕ Fin k) : (∑ i, A (part i) x) ≤ k := by
    have h (i : Fin k) : A (part i) x ≤ 1 := by unfold A; split <;> omega
    simpa using Finset.sum_le_sum (s := univ) (fun i _ => h i)
  have outdeg (x : Fin k ⊕ Fin k) (part : Fin k → Fin k ⊕ Fin k) : (∑ i, A x (part i)) ≤ k := by
    have h (i : Fin k) : A x (part i) ≤ 1 := by unfold A; split <;> omega
    simpa using Finset.sum_le_sum (s := univ) (fun i _ => h i)
  have gl (i : Fin k) : gain D (e (.inl i)) = ((∑ j, A (.inl i) (.inl j)) + k) - (∑ j, A (.inl j) (.inl i)) := by
    rw [gain_eq, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [forward, backward]
  have gr (i : Fin k) : gain D (e (.inr i)) = 0 := by
    rw [gain_eq, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [forward, backward, sum_const_zero, zero_add, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, mul_one]
    have h := outdeg (.inr i) Sum.inr
    omega
  rw [← Fintype.sum_equiv e (fun x => gain D (e x)) (gain D) (fun _ => rfl), Fintype.sum_sum_type]
  simp only [gl, gr, sum_const_zero, add_zero]
  rw [Finset.sum_tsub_distrib, Finset.sum_add_distrib]
  · have h := Finset.sum_comm (s := (univ : Finset (Fin k))) (t := (univ : Finset (Fin k)))
      (f := fun i j => A (.inl i) (.inl j))
    rw [h]
    simp
  · intro i _
    exact (indeg (.inl i) Sum.inl).trans (Nat.le_add_left _ _)

private theorem balanced {V : Type} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (t : Tour D) (cut : Cut D) : Packing D := by
  classical
  obtain ⟨k,e,cross⟩ := cut
  let Q := Fin k × Fin k
  let paths (p : Q) := cutPath D e p.1 p.2
  let L := (univ : Finset Q).toList.map paths
  have point (p : Q) : (e (.inl p.1), e (.inr p.2)) ∈ (paths p).zip (paths p).tail :=
    (cutPath_arcs D e p.1 p.2 _ _).mpr (Or.inl ⟨rfl,rfl⟩)
  have hinj : Function.Injective paths := by
    intro p q hpq
    obtain ⟨r, _, exactness⟩ := cutPath_cover D e t cross _ _ (cross p.1 p.2)
    exact (exactness p (point p)).trans (exactness q (by
      change (_, _) ∈ (paths q).zip (paths q).tail
      rw [← hpq]
      exact point p)).symm
  have hmem (p : Q) : paths p ∈ L := List.mem_map.mpr ⟨p, by simp, rfl⟩
  refine ⟨L, ((univ : Finset Q).nodup_toList).map hinj, ?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hl
    exact cutPath_good D e t cross p.1 p.2
  · intro u v h
    obtain ⟨p, hp, hu⟩ := cutPath_cover D e t cross u v h
    refine ⟨paths p, ⟨hmem p,hp⟩, ?_⟩
    rintro l ⟨hl,he⟩
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hl
    exact congrArg paths (hu q he)
  · rw [cut_gain D e t cross]
    simp [L, Q]

private def outdeg {V : Type} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (v : V) : ℕ :=
  (univ.filter (fun w => D.Adj v w)).card

private def indeg {V : Type} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (v : V) : ℕ :=
  (univ.filter (fun w => D.Adj w v)).card

private def Near {V : Type} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] : Prop :=
  ∀ v, outdeg D v = indeg D v + 1 ∨ indeg D v = outdeg D v + 1

private def Complete {V : Type} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] : Digraph (Option V) where
  Adj x y := match x, y with
    | none, none => False
    | none, some v => indeg D v < outdeg D v
    | some v, none => ¬ indeg D v < outdeg D v
    | some v, some w => D.Adj v w

private abbrev completeDec {V : Type} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] :
    DecidableRel (Complete D).Adj
  | none, none => isFalse id
  | none, some v => inferInstanceAs (Decidable (indeg D v < outdeg D v))
  | some v, none => inferInstanceAs (Decidable (¬ indeg D v < outdeg D v))
  | some v, some w => inferInstanceAs (Decidable (D.Adj v w))

private theorem complete_tour {V : Type} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (t : Tour D) : Tour (Complete D) := by
  refine ⟨fun v => ?_, fun u v h => ?_⟩
  · cases v with
    | none => exact id
    | some v => exact t.1 v
  · cases u <;> cases v
    · exact (h rfl).elim
    · exact not_not.symm
    · exact Iff.rfl
    · exact t.2 _ _ (fun he => h (congrArg some he))

private theorem degree_indicator {V : Type} [Fintype V] (P : V → Prop) [DecidablePred P] :
    (univ.filter P).card = ∑ v, if P v then (1 : ℕ) else 0 := by
  rw [← sum_filter]
  simp

private theorem degree_sum_eq {V : Type} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] :
    (∑ v, outdeg D v) = ∑ v, indeg D v := by
  simp only [outdeg, indeg, degree_indicator]
  exact Finset.sum_comm

private theorem near_balance {V : Type} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (hn : Near D) :
    (∑ v, if indeg D v < outdeg D v then (1 : ℕ) else 0) =
      ∑ v, if indeg D v < outdeg D v then 0 else 1 := by
  have h (v : V) : outdeg D v + (if indeg D v < outdeg D v then 0 else 1) =
      indeg D v + (if indeg D v < outdeg D v then 1 else 0) := by
    rcases hn v with hn | hn <;> split <;> omega
  have H := Finset.sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => h v)
  simp only [sum_add_distrib] at H
  rw [degree_sum_eq D] at H
  exact (Nat.add_left_cancel H).symm

private theorem completion_regular {V : Type} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (hn : Near D) :
    let _ := completeDec D
    ∀ v, outdeg (Complete D) v = indeg (Complete D) v := by
  intro inst v
  simp only [outdeg, indeg, degree_indicator, Fintype.sum_option]
  cases v with
  | none =>
    change (if False then 1 else 0) + (∑ v, if indeg D v < outdeg D v then 1 else 0) =
      (if False then 1 else 0) + (∑ v, if ¬ indeg D v < outdeg D v then 1 else 0)
    simpa only [if_false, zero_add, ite_not] using near_balance D hn
  | some v =>
    change (if ¬ indeg D v < outdeg D v then 1 else 0) + (∑ w, if D.Adj v w then 1 else 0) =
      (if indeg D v < outdeg D v then 1 else 0) + (∑ w, if D.Adj w v then 1 else 0)
    rw [← degree_indicator, ← degree_indicator]
    change (if ¬ indeg D v < outdeg D v then 1 else 0) + outdeg D v =
      (if indeg D v < outdeg D v then 1 else 0) + indeg D v
    by_cases hv : indeg D v < outdeg D v <;> simp only [hv, not_true, not_false_eq_true, if_true, if_false] <;>
      rcases hn v with h | h <;> omega

private theorem near_excess {V : Type} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (hn : Near D) : (∑ v, gain D v) = Fintype.card V / 2 := by
  have h (v : V) : gain D v = if indeg D v < outdeg D v then 1 else 0 := by
    change outdeg D v - indeg D v = _
    rcases hn v with h | h <;> split <;> omega
  simp only [h]
  have sum (v : V) : (if indeg D v < outdeg D v then (1 : ℕ) else 0) +
      (if indeg D v < outdeg D v then 0 else 1) = 1 := by split <;> rfl
  have H := Finset.sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => sum v)
  simp only [sum_add_distrib, sum_const, card_univ, Nat.nsmul_eq_mul, mul_one] at H
  rw [← near_balance D hn] at H
  omega

private def cycleEdges {V : Type} (l : List V) : List (Option V × Option V) :=
  ((l.head?.map fun v => (none, some v)).toList) ++
    ((l.zip l.tail).map fun p => (some p.1, some p.2)) ++
    ((l.getLast?.map fun v => (some v, none)).toList)

private theorem some_mem_cycle {V : Type} (l : List V) (u v : V) :
    (some u, some v) ∈ cycleEdges l ↔ (u,v) ∈ l.zip l.tail := by
  unfold cycleEdges
  simp only [List.mem_append, List.mem_map, Prod.mk.injEq, Option.some.injEq]
  have h₁ : (some u, some v) ∉ (l.head?.map fun v => (none, some v)).toList := by
    cases l.head? <;> simp
  have h₂ : (some u, some v) ∉ (l.getLast?.map fun v => (some v, none)).toList := by
    cases l.getLast? <;> simp
  simp only [h₁, h₂, false_or, or_false]
  constructor
  · rintro ⟨⟨a,b⟩, h, ha, hb⟩
    exact (congrArg₂ Prod.mk ha hb) ▸ h
  · exact fun h => ⟨(u,v), h, rfl, rfl⟩

private def RegularCycles (V : Type) [Fintype V] (D : Digraph (Option V)) : Prop :=
  ∃ L : List (List V), L.Nodup ∧
    (∀ l ∈ L, l.length = Fintype.card V ∧ l.Nodup ∧ ∀ p ∈ cycleEdges l, D.Adj p.1 p.2) ∧
    (∀ u v, D.Adj u v → ∃! l : List V, l ∈ L ∧ (u,v) ∈ cycleEdges l) ∧
    L.length = Fintype.card V / 2

private theorem remove_extra {V : Type} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (n₂ : 2 ≤ Fintype.card V) (hn : Near D) (cycles : RegularCycles V (Complete D)) : Packing D := by
  obtain ⟨L, nodup, path, edges, count⟩ := cycles
  refine ⟨L, nodup, ?_, ?_, count.trans (near_excess D hn).symm⟩
  · intro l hl
    obtain ⟨hsize, hnd, hadj⟩ := path l hl
    refine ⟨hsize ▸ n₂, hnd, ?_⟩
    rintro ⟨a,b⟩ hab
    exact hadj (some a,some b) ((some_mem_cycle l a b).mpr hab)
  · intro u v h
    obtain ⟨l, ⟨hl, he⟩, uniq⟩ := edges (some u) (some v) h
    refine ⟨l, ⟨hl, (some_mem_cycle l u v).mp he⟩, ?_⟩
    intro l' hl'
    exact uniq l' ⟨hl'.1, (some_mem_cycle l' u v).mpr hl'.2⟩

private def Strong {V : Type} (D : Digraph V) : Prop :=
  ∀ u v, Relation.ReflTransGen D.Adj u v

/-- Hamilton decompositions of regular tournaments with one distinguished vertex. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Digraph (Option V)) [DecidableRel D.Adj],
  Tour D → Even (Fintype.card V) → 2 ≤ Fintype.card V →
  (∀ v, outdeg D v = indeg D v) → RegularCycles V D

/-- Strongly connected tournaments outside the near-regular case. -/
def H2 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj],
  Tour D → Even (Fintype.card V) → Strong D → ¬ Near D → Packing D

/-- Non-strongly-connected tournaments with neither of the proved structures. -/
def H3 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj],
  Tour D → Even (Fintype.card V) → ¬ Strong D → ¬ Near D → ¬ Cut D → Packing D

theorem main : H1 → H2 → H3 →
    OMA.R_opg_decomposing_an_even_tournament_in_directed_paths_R1.H1 := by
  classical
  intro h₁ h₂ h₃ V _ _ D _ t even
  change Packing D
  by_cases cut : Cut D
  · exact balanced D t cut
  by_cases near : Near D
  · have two : 2 ≤ Fintype.card V := by
      by_contra h
      have zero : Fintype.card V = 0 := by rcases even with ⟨k, hk⟩; omega
      let : IsEmpty V := Fintype.card_eq_zero_iff.mp zero
      exact cut ⟨0, Fintype.equivOfCardEq (by simp [zero]), fun i => i.elim0⟩
    let dec := completeDec D
    exact remove_extra D two near
      (h₁ V (Complete D) (complete_tour D t) even two (completion_regular D near))
  · by_cases strong : Strong D
    · exact h₂ V D t even strong near
    · exact h₃ V D t even strong near cut

end OMA.R_opg_decomposing_an_even_tournament_in_directed_paths_R1_H1_R1

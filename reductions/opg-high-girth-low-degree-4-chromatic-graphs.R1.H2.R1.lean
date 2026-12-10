import OMAReductions.R_opg_high_girth_low_degree_4_chromatic_graphs_R1
import Mathlib

-- Reduction opg-high-girth-low-degree-4-chromatic-graphs.R1.H2.R1
-- Credit: @para1lel
-- Source: SageMath's BrinkmannGraph adjacency list, https://doc.sagemath.org/html/en/reference/graphs/sage/graphs/generators/smallgraphs.html#sage.graphs.generators.smallgraphs.BrinkmannGraph

/-!
The Brinkmann graph supplies the witness for girth five. Its explicit edge
list yields degree four and a proper four-coloring. A kernel-evaluated
search excludes three colors. Adjacent vertices have no common
neighbors and distinct vertices have at most one common neighbor, excluding
triangles and quadrilaterals.
-/

namespace OMA.R_opg_high_girth_low_degree_4_chromatic_graphs_R1_H2_R1

open Finset SimpleGraph

private def edgePairs : List (Fin 21 × Fin 21) := [
  (0, 2), (0, 5), (0, 7), (0, 13), (1, 3), (1, 6), (1, 7),
  (1, 8), (2, 4), (2, 8), (2, 9), (3, 5), (3, 9), (3, 10),
  (4, 6), (4, 10), (4, 11), (5, 11), (5, 12), (6, 12), (6, 13),
  (7, 15), (7, 20), (8, 14), (8, 16), (9, 15), (9, 17), (10, 16),
  (10, 18), (11, 17), (11, 19), (12, 18), (12, 20), (13, 14), (13, 19),
  (14, 17), (14, 18), (15, 18), (15, 19), (16, 19), (16, 20), (17, 20)]

private def adjB (x y : Fin 21) : Bool :=
  decide ((x,y) ∈ edgePairs ∨ (y,x) ∈ edgePairs)

private def brinkmann : SimpleGraph (Fin 21) where
  Adj x y := adjB x y = true
  symm := ⟨fun x y => by simpa only [adjB, decide_eq_true_eq] using (or_comm (a := (x,y) ∈ edgePairs)).mp⟩
  loopless := ⟨by decide⟩

private instance : DecidableRel brinkmann.Adj := fun _ _ => inferInstanceAs (Decidable (_ = true))

private theorem degree_four : brinkmann.IsRegularOfDegree 4 := by
  intro v
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  exact (by decide : ∀ v : Fin 21, (univ.filter (fun w => adjB v w = true)).card = 4) v

private def coloring4 : Fin 21 → Fin 4 := ![0, 1, 1, 0, 0, 1, 2, 2, 2, 2, 1, 2, 0, 1, 0, 1, 3, 3, 2, 0, 1]

private theorem proper4 : brinkmann.Colorable 4 :=
  ⟨Coloring.mk coloring4 (by
    have h : ∀ x y : Fin 21, adjB x y = true → coloring4 x ≠ coloring4 y := by decide
    exact fun {x y} => h x y)⟩

private def searchOrder : List (Fin 21) :=
  [14, 17, 8, 2, 9, 0, 13, 1, 7, 15, 19, 11, 3, 5, 4, 6, 10, 16, 18, 12, 20]

private def neighbors : Fin 21 → List (Fin 21) :=
  ![[2, 5, 7, 13], [3, 6, 7, 8], [0, 4, 8, 9], [1, 5, 9, 10], [2, 6, 10, 11],
    [0, 3, 11, 12], [1, 4, 12, 13], [0, 1, 15, 20], [1, 2, 14, 16], [2, 3, 15, 17],
    [3, 4, 16, 18], [4, 5, 17, 19], [5, 6, 18, 20], [0, 6, 14, 19], [8, 13, 17, 18],
    [7, 9, 18, 19], [8, 10, 19, 20], [9, 11, 14, 20], [10, 12, 14, 15], [11, 13, 15, 16],
    [7, 12, 16, 17]]

private def putColor (p : Fin 21 → Option (Fin 3)) (v : Fin 21) (c : Fin 3) :
    Fin 21 → Option (Fin 3) := fun u => if u = v then some c else p u

private def search (p : Fin 21 → Option (Fin 3)) : List (Fin 21) → Bool
  | [] => true
  | v :: todo => [0, 1, 2].any fun c =>
      ((neighbors v).all fun w => p w != some c) && search (putColor p v c) todo

private theorem search_complete (col : brinkmann.Coloring (Fin 3)) (todo : List (Fin 21))
    (p : Fin 21 → Option (Fin 3)) (agree : ∀ v c, p v = some c → c = col v) : search p todo = true := by
  induction todo generalizing p with
  | nil => rfl
  | cons v todo ih =>
    change List.any _ _ = true
    apply List.any_eq_true.mpr
    refine ⟨col v, (by decide : ∀ c : Fin 3, c ∈ [0, 1, 2]) (col v), ?_⟩
    simp only [Bool.and_eq_true]
    constructor
    · apply List.all_eq_true.mpr
      intro w hw
      have adjacent := (by decide : ∀ v w : Fin 21, w ∈ neighbors v → adjB v w = true) v w hw
      have neq : p w ≠ some (col v) := fun h => col.valid adjacent (agree w (col v) h)
      simpa using neq
    · apply ih
      intro u c h
      by_cases huv : u = v
      · subst u
        simpa [putColor, eq_comm] using h
      · exact agree u c (by simpa [putColor, huv] using h)

set_option maxHeartbeats 1500000 in
private theorem no_three : ¬ brinkmann.Colorable 3 := by
  rintro ⟨col⟩
  have impossible : search (fun _ => none) searchOrder = false := by decide +kernel
  have possible := search_complete col searchOrder (fun _ => none) (by simp)
  exact Bool.false_ne_true (impossible.symm.trans possible)

private theorem chromatic_four : brinkmann.chromaticNumber = 4 := by
  have upper : brinkmann.chromaticNumber ≤ (4 : ℕ∞) := chromaticNumber_le_iff_colorable.mpr proper4
  refine le_antisymm upper (le_of_not_gt fun h => no_three ?_)
  exact chromaticNumber_le_iff_colorable.mp (Order.le_of_lt_add_one (y := (3 : ℕ∞)) h)

private def common (a c : Fin 21) : Finset (Fin 21) :=
  univ.filter fun b => adjB a b = true ∧ adjB c b = true

private theorem common_bound (a c : Fin 21) (ne : a ≠ c) :
    (common a c).card ≤ if adjB a c then 0 else 1 :=
  (by decide : ∀ a c : Fin 21, a ≠ c → (common a c).card ≤ if adjB a c then 0 else 1) a c ne

private theorem girth_five : (5 : ℕ∞) ≤ brinkmann.egirth := by
  rw [le_egirth]
  intro a w cyc
  by_contra hs
  have short : w.length < 5 := by
    have h : (w.length : ℕ∞) < (5 : ℕ∞) := lt_of_not_ge hs
    exact_mod_cast h
  have long := cyc.isCircuit.three_le_length
  cases w with
  | nil => simp at long
  | cons ab p =>
    cases p with
    | nil => simp at long
    | cons bc q =>
      cases q with
      | nil => simp at long
      | cons cd r =>
        rename_i b c d
        cases r with
        | nil =>
          have hn : a ≠ c := cd.ne.symm
          have cap := common_bound a c hn
          have ac : adjB a c = true := cd.symm
          have bm : b ∈ common a c := mem_filter.mpr ⟨mem_univ _, ab, bc.symm⟩
          simp only [ac, if_true] at cap
          have := card_pos.mpr ⟨b,bm⟩
          omega
        | cons de t =>
          cases t with
          | nil =>
            have nd := cyc.support_nodup
            simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
              List.mem_cons, List.not_mem_nil] at nd
            have an : a ≠ c := fun e => nd.2.1 (Or.inr (Or.inl e.symm))
            have bn : b ≠ d := fun e => nd.1 (Or.inr (Or.inl e))
            have one : (common a c).card ≤ 1 := (common_bound a c an).trans (by split <;> omega)
            have bm : b ∈ common a c := mem_filter.mpr ⟨mem_univ _, ab, bc.symm⟩
            have dm : d ∈ common a c := mem_filter.mpr ⟨mem_univ _, de.symm, cd⟩
            exact bn (Finset.card_le_one.mp one b bm d dm)
          | cons ef u => simp only [Walk.length_cons] at short; omega


/-- Higher-girth quartic witnesses with no proper three-coloring. -/
def H1 : Prop := ∀ g : ℕ, 6 ≤ g →
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
    G.IsRegularOfDegree 4 ∧ ¬ G.Colorable 3 ∧ (g : ℕ∞) ≤ G.egirth

/-- The four-color upper bound for finite quartic graphs of girth at least six. -/
def H2 : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
  G.IsRegularOfDegree 4 → (6 : ℕ∞) ≤ G.egirth → G.Colorable 4

theorem main : H1 → H2 → OMA.R_opg_high_girth_low_degree_4_chromatic_graphs_R1.H2 := by
  intro h₁ h₂ g hg
  by_cases h : g = 5
  · subst g
    exact ⟨Fin 21, inferInstance, brinkmann, inferInstance, degree_four, chromatic_four, girth_five⟩
  have six : 6 ≤ g := by omega
  obtain ⟨V, _, G, _, reg, noThree, girth⟩ := h₁ g six
  have sixG : (6 : ℕ∞) ≤ G.egirth := (by exact_mod_cast six : (6 : ℕ∞) ≤ (g : ℕ∞)).trans girth
  have upper : G.chromaticNumber ≤ (4 : ℕ∞) := chromaticNumber_le_iff_colorable.mpr (h₂ V G reg sixG)
  have lower : (4 : ℕ∞) ≤ G.chromaticNumber := by
    refine le_of_not_gt fun h => noThree ?_
    exact chromaticNumber_le_iff_colorable.mp (Order.le_of_lt_add_one (y := (3 : ℕ∞)) h)
  exact ⟨V, inferInstance, G, inferInstance, reg, upper.antisymm lower, girth⟩

end OMA.R_opg_high_girth_low_degree_4_chromatic_graphs_R1_H2_R1

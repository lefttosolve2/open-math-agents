import OMAReductions.R_Erdos23_erdos_23_R1

/-!
## A critical induced set and coupled cuts

Use a smallest induced set failing the order-squared-over-25 cut
bound, without requiring the order of the set to be a multiple of
five. For each nonempty induced bipartite part B, color the complement
by minimality and try both orientations relative to a proper coloring
of B. The sum of the two costs is the boundary size plus twice the
residual cost. Adding the cut along B trades the boundary for the
total edge count. Both strict tests must hold for every such B.

The sparse obstruction also has positive four-color defect. In
particular, the three balanced partitions of FOUR colors give the
desired bound for every four-colorable graph with at most 3n²+2
edges on 5n vertices. No implication from non-three-colorability to
a homomorphism to a pentagon is used.
-/


-- Reduction Erdos23.erdos_23.R1.H1.R2 of step Erdos23.erdos_23.R1.H1
-- Credit: @vovakirdan

namespace OMA.R_Erdos23_erdos_23_R1_H1_R2

open SimpleGraph Finset
open scoped Classical

/-- Below the four-color threshold, even the best four-coloring
would need a positive, explicitly bounded defect. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    (∀ L : SimpleGraph V, G ≤ L → L.CliqueFree 3 → L = G) →
    ∀ A : Finset V,
    let E := G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ A)
    let k := A.card^2 / 25 + 1
    E.card < 3*k →
    (∀ c : V → Fin 4, 3*k ≤ E.card +
      2*(E.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, c x = c y)).card) →
    (∀ B ⊆ A, B.Nonempty →
      (∃ P : Finset V, ∀ x ∈ B, ∀ y ∈ B, G.Adj x y → (x ∈ P ↔ y ∉ P)) →
      3*k ≤ E.card + 2*((A.card-B.card)^2/25) ∧
      2*k ≤ (E.filter (fun e => ¬ ∀ x ∈ e, ∀ y ∈ e, (x ∈ B ↔ y ∈ B))).card +
        2*((A.card-B.card)^2/25)) →
    ∃ S : Finset V, (E.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card < k

/-- Above the four-color threshold, every nonempty induced bipartite
part must have a sufficiently large edge boundary. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    (∀ L : SimpleGraph V, G ≤ L → L.CliqueFree 3 → L = G) →
    ∀ A : Finset V,
    let E := G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ A)
    let k := A.card^2 / 25 + 1
    3*k ≤ E.card →
    (∀ B ⊆ A, B.Nonempty →
      (∃ P : Finset V, ∀ x ∈ B, ∀ y ∈ B, G.Adj x y → (x ∈ P ↔ y ∉ P)) →
      3*k ≤ E.card + 2*((A.card-B.card)^2/25) ∧
      2*k ≤ (E.filter (fun e => ¬ ∀ x ∈ e, ∀ y ∈ e, (x ∈ B ↔ y ∈ B))).card +
        2*((A.card-B.card)^2/25)) →
    ∃ S : Finset V, (E.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card < k

/-- For two bits S and T the three nonconstant balanced dichotomies
count each bichromatic edge once and each monochromatic edge thrice.
The first two costs already give the more precise boundary identity. -/
lemma balance {V : Type} [Fintype V] (E : Finset (Sym2 V)) (S T : Finset V) :
    let same (Z : Finset V) (e : Sym2 V) := ∀ x ∈ e, ∀ y ∈ e, (x ∈ Z ↔ y ∈ Z)
    let U := univ.filter (fun v => (v ∈ S ↔ v ∈ T))
    (E.filter (same S)).card + (E.filter (same U)).card =
      (E.filter (fun e => ¬same T e)).card + 2 * (E.filter (fun e => same S e ∧ same T e)).card := by
  intro same U
  have pair (Z : Finset V) (x y : V) : same Z s(x,y) ↔ (x ∈ Z ↔ y ∈ Z) := by
    exact OMA.R_Erdos23_erdos_23_R1.same_mk Z x y
  have per (e : Sym2 V) (_ : e ∈ E) :
      (if same S e then 1 else 0 : ℕ) + (if same U e then 1 else 0) =
      (if ¬same T e then 1 else 0) + 2 * (if same S e ∧ same T e then 1 else 0) := by
    induction e using Sym2.ind with
    | h x y =>
      simp only [pair,U,mem_filter,mem_univ,true_and]
      by_cases a : x ∈ S <;> by_cases b : y ∈ S <;> by_cases c : x ∈ T <;>
        by_cases d : y ∈ T <;> simp [a,b,c,d]
  have total := sum_congr (s₁ := E) rfl per
  simp only [sum_add_distrib,←mul_sum] at total
  simp only [card_filter]
  exact total

theorem four_defect {V : Type} [Fintype V] (E : Finset (Sym2 V)) (c : V → Fin 4) :
    ∃ S : Finset V, 3 * (E.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤
      E.card + 2 * (E.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, c x = c y)).card := by
  let S := univ.filter (fun v => (c v).val < 2)
  let T := univ.filter (fun v => (c v).val % 2 = 0)
  let U := univ.filter (fun v => (v ∈ S ↔ v ∈ T))
  let same (Z : Finset V) (e : Sym2 V) := ∀ x ∈ e, ∀ y ∈ e, (x ∈ Z ↔ y ∈ Z)
  have both (e : Sym2 V) : (same S e ∧ same T e) ↔ (∀ x ∈ e, ∀ y ∈ e, c x = c y) := by
    constructor
    · rintro ⟨hs,ht⟩ x hx y hy
      have h := hs x hx y hy
      have h' := ht x hx y hy
      simp only [S,T,mem_filter,mem_univ,true_and] at h h'
      omega
    · intro he
      constructor <;> intro x hx y hy <;> simp only [S,T,mem_filter,mem_univ,he x hx y hy]
  have eq := balance E S T
  change (E.filter (same S)).card + (E.filter (same U)).card =
    (E.filter (fun e => ¬same T e)).card + 2 * (E.filter (fun e => same S e ∧ same T e)).card at eq
  have filt := filter_congr (s := E) (fun e _ => both e)
  rw [filt] at eq
  have part := card_filter_add_card_filter_not (s:=E) (same T)
  by_contra! h
  have h1 := h S
  have h2 := h T
  have h3 := h U
  dsimp only [same] at eq part
  omega

theorem four_color_cut {V : Type} [Fintype V] (G : SimpleGraph V) (n : ℕ)
    (sparse : G.edgeFinset.card ≤ 3*n^2+2)
    (c : V → Fin 4) (good : ∀ x y, G.Adj x y → c x ≠ c y) :
    ∃ S : Finset V,
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ n^2 := by
  obtain ⟨S,h⟩ := four_defect G.edgeFinset c
  have empty : G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, c x = c y) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      obtain ⟨hedge,bad⟩ := mem_filter.mp he
      exact good x y (mem_edgeFinset.mp hedge) (bad x (by simp) y (by simp))
  rw [empty,card_empty] at h
  exact ⟨S,by omega⟩

/-- For every induced bipartite part of a minimum-order obstruction,
both the edge count and its boundary must pass strict budget tests.
Here k is the first prohibited integer, not a real-valued relaxation. -/
theorem residual_test {V : Type} [Fintype V] (G : SimpleGraph V) (A B : Finset V)
    (sub : B ⊆ A) (P : Finset V)
    (proper : ∀ x ∈ B, ∀ y ∈ B, G.Adj x y → (x ∈ P ↔ y ∉ P))
    (k : ℕ)
    (bad : ∀ S : Finset V, k ≤
      ((G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ A)).filter
        (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card)
    (S : Finset V)
    (cheap : 25 * ((G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ A \ B)).filter
       (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ (A \ B).card^2) :
    let E := G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ A)
    3*k ≤ E.card + 2*((A.card-B.card)^2/25) ∧
    2*k ≤ (E.filter (fun e => ¬ ∀ x ∈ e, ∀ y ∈ e, (x ∈ B ↔ y ∈ B))).card +
      2*((A.card-B.card)^2/25) := by
  intro E
  let T := (P ∩ B) ∪ (S \ B)
  let U := univ.filter (fun v => (v ∈ T ↔ v ∈ B))
  let same (Z : Finset V) (e : Sym2 V) := ∀ x ∈ e, ∀ y ∈ e, (x ∈ Z ↔ y ∈ Z)
  let W := G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ A \ B)
  have incl : E.filter (fun e => same T e ∧ same B e) ⊆ W.filter (same S) := by
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      obtain ⟨hea,ht,hb⟩ := mem_filter.mp he
      obtain ⟨hedge,hin⟩ := mem_filter.mp hea
      have jt := (OMA.R_Erdos23_erdos_23_R1.same_mk T x y).mp ht
      have jb := (OMA.R_Erdos23_erdos_23_R1.same_mk B x y).mp hb
      have nx : x ∉ B := by
        intro hx
        have hy := jb.mp hx
        have opposite := proper x hx y hy (mem_edgeFinset.mp hedge)
        simp only [T,mem_union,mem_inter,mem_sdiff,hx,hy] at jt
        tauto
      have ny : y ∉ B := fun hy => nx (jb.mpr hy)
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hedge,?_⟩,?_⟩
      · intro z hz
        refine mem_sdiff.mpr ⟨hin z hz,?_⟩
        rcases Sym2.mem_iff.mp hz with rfl|rfl <;> assumption
      · apply (OMA.R_Erdos23_erdos_23_R1.same_mk S x y).mpr
        simpa [T,nx,ny] using jt
  have bal := balance E T B
  change (E.filter (same T)).card + (E.filter (same U)).card =
    (E.filter (fun e => ¬same B e)).card + 2 * (E.filter (fun e => same T e ∧ same B e)).card at bal
  have part := card_filter_add_card_filter_not (s:=E) (same B)
  have cheap' : 25 * (W.filter (same S)).card ≤ (A.card-B.card)^2 := by
    rw [card_sdiff_of_subset sub] at cheap
    exact cheap
  have h₁ : k ≤ (E.filter (same T)).card := bad T
  have h₂ : k ≤ (E.filter (same U)).card := bad U
  have h₃ : k ≤ (E.filter (same B)).card := bad B
  have bound := card_le_card incl
  change 3*k ≤ E.card + 2*((A.card-B.card)^2/25) ∧
    2*k ≤ (E.filter (fun e => ¬same B e)).card + 2*((A.card-B.card)^2/25)
  omega

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_R1.H1 := by
  intro sparse dense n V inst order G tri saturated _
  let edges (A : Finset V) := G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ A)
  let same (S : Finset V) (e : Sym2 V) := ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S)
  let fail (A : Finset V) := ∀ S : Finset V,
    A.card^2 < 25 * ((edges A).filter (same S)).card
  by_contra! h
  have full : fail univ := by
    intro S
    have ed : edges univ = G.edgeFinset := by simp [edges]
    rw [ed,card_univ,order]
    change (5*n)^2 < 25 * (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e,
      (x ∈ S ↔ y ∈ S))).card
    nlinarith [h S]
  let F := (univ : Finset V).powerset.filter fail
  have exists_bad : F.Nonempty := ⟨univ,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,full⟩⟩
  obtain ⟨A,ha,mini⟩ := F.exists_min_image Finset.card exists_bad
  have failA := (mem_filter.mp ha).2
  let k := A.card^2 / 25 + 1
  have bad (S : Finset V) : k ≤ ((edges A).filter (same S)).card := by
    have h₀ := failA S
    dsimp [k]; omega
  have test (B : Finset V) (sub : B ⊆ A) (hn : B.Nonempty)
      (bi : ∃ P : Finset V, ∀ x ∈ B, ∀ y ∈ B, G.Adj x y → (x ∈ P ↔ y ∉ P)) :
      3*k ≤ (edges A).card + 2*((A.card-B.card)^2/25) ∧
      2*k ≤ ((edges A).filter (fun e => ¬same B e)).card + 2*((A.card-B.card)^2/25) := by
    have smaller : ¬fail (A \ B) := by
      intro hk
      have lo := mini (A \ B) (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hk⟩)
      rw [card_sdiff_of_subset sub] at lo
      have := card_pos.mpr hn
      have := card_le_card sub
      omega
    unfold fail at smaller
    push Not at smaller
    obtain ⟨S,cheap⟩ := smaller
    obtain ⟨P,proper⟩ := bi
    exact residual_test G A B sub P proper k bad S cheap
  by_cases lo : (edges A).card < 3*k
  · have all (c : V → Fin 4) : 3*k ≤ (edges A).card +
        2*((edges A).filter (fun e => ∀ x ∈ e, ∀ y ∈ e, c x = c y)).card := by
      obtain ⟨S,lim⟩ := four_defect (edges A) c
      exact (Nat.mul_le_mul_left 3 (bad S)).trans lim
    obtain ⟨S,cheap⟩ := sparse V G tri saturated A lo all test
    exact (bad S).not_gt cheap
  · obtain ⟨S,cheap⟩ := dense V G tri saturated A (le_of_not_gt lo) test
    exact (bad S).not_gt cheap

end OMA.R_Erdos23_erdos_23_R1_H1_R2

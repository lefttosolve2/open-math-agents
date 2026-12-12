import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2
import Mathlib

-- Reduction Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.H3.R2.H2.R2 of step Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.H3.R2.H2
-- Credit: @ihor-sokoliuk
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.H3.R2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.lean

/-! # Nine antipodal classes and a weighted conic bound for Erdős 827

On a rectangular conic call a point paired in Z if the opposite point also lies in Z
and is distinct. Let P be the number of paired points. There are |Z| − P/2 antipodal
classes. The first hypothesis concerns a single conic in any nontrilinear set. The
second is the remaining 37-point case with the conic estimate 2 |Z| ≤ 16 + P.
This includes the bounds 8 for representatives and 16 for arbitrary subsets.

To pass between the two, put each unpaired point in both halves. Send paired
points to the half determined by the lexicographic sign of their displacement
from the centre. Each half separately avoids antipodal pairs. -/

namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2_H2_R2
open Finset EuclideanGeometry Erdos827
open scoped Classical

/-- Split a finite set along a two-colouring which separates opposite points. -/
private lemma halves {α : Type*} (Z : Finset α) (R : α → α → Prop) (C : α → Prop)
    (Q : α → Prop) [DecidablePred Q] (hQ : ∀ p, Q p ↔ ∃ q ∈ Z, R p q)
    (sym : ∀ p q, R p q → R q p)
    (sep : ∀ p q, R p q → ¬ (C p ↔ C q))
    (bound : ∀ S ⊆ Z, (∀ p ∈ S, ∀ q ∈ S, ¬ R p q) → S.card ≤ 8) :
    2 * Z.card ≤ 16 + (Z.filter Q).card := by
  let P := fun p => ∃ q ∈ Z, R p q
  let L := Z.filter (fun p => P p → C p)
  let U := Z.filter (fun p => P p → ¬ C p)
  have l : L.card ≤ 8 := by
    apply bound L (filter_subset _ _)
    intro p hp q hq h
    obtain ⟨pz,pc⟩ := mem_filter.mp hp
    obtain ⟨qz,qc⟩ := mem_filter.mp hq
    exact sep p q h (iff_of_true (pc ⟨q,qz,h⟩) (qc ⟨p,pz,sym p q h⟩))
  have u : U.card ≤ 8 := by
    apply bound U (filter_subset _ _)
    intro p hp q hq h
    obtain ⟨pz,pc⟩ := mem_filter.mp hp
    obtain ⟨qz,qc⟩ := mem_filter.mp hq
    exact sep p q h (iff_of_false (pc ⟨q,qz,h⟩) (qc ⟨p,pz,sym p q h⟩))
  have un : L ∪ U = Z := by
    ext p
    simp only [L,U,mem_union,mem_filter]
    tauto
  have inter : L ∩ U = Z.filter (fun p => ¬P p) := by
    ext p
    simp only [L,U,mem_inter,mem_filter]
    exact ⟨fun ⟨⟨hz,hc⟩,_,hn⟩ => ⟨hz,fun hp => hn hp (hc hp)⟩,
      fun ⟨hz,hn⟩ => ⟨⟨hz, fun hp => (hn hp).elim⟩, hz, fun hp => (hn hp).elim⟩⟩
  have h := card_union_add_card_inter L U
  rw [un,inter] at h
  have part := card_filter_add_card_filter_not (s := Z) P
  have heq : Z.filter Q = Z.filter P := filter_congr (fun p _ => hQ p)
  rw [heq]
  omega

private lemma separation {K M N : ℝ} (hk : 0 < K) (p q : ℝ²)
    (ne : p ≠ q) (hx : K*(p 0+q 0)+M = 0) (hy : K*(p 1+q 1)-N = 0)
    (h : (0 < 2*K*p 0+M ∨ (2*K*p 0+M = 0 ∧ 0 ≤ 2*K*p 1-N)) ↔
      (0 < 2*K*q 0+M ∨ (2*K*q 0+M = 0 ∧ 0 ≤ 2*K*q 1-N))) : False := by
  apply ne
  have eq : K*(p 0 - q 0) = 0 ∧ K*(p 1 - q 1) = 0 := by
    by_cases hl : 0 < 2*K*p 0+M ∨ (2*K*p 0+M = 0 ∧ 0 ≤ 2*K*p 1-N)
    · have hr := h.mp hl
      rcases hl with hl | ⟨hl,hp⟩ <;> rcases hr with hr | ⟨hr,hq⟩ <;>
        constructor <;> linarith
    · have hr := mt h.mpr hl
      push Not at hl hr
      have hl' : 2*K*p 0+M = 0 := by linarith [hl.1,hr.1]
      have hr' : 2*K*q 0+M = 0 := by linarith [hl.1,hr.1]
      linarith [hl.2 hl',hr.2 hr']
  ext i
  fin_cases i
  · exact sub_eq_zero.mp ((mul_eq_zero.mp eq.1).resolve_left hk.ne')
  · exact sub_eq_zero.mp ((mul_eq_zero.mp eq.2).resolve_left hk.ne')

/-- Nine points on a rectangular conic without an antipodal pair give a rainbow five. -/
def H1 : Prop := ∀ (Z : Finset ℝ²), NonTrilinear (Z : Set ℝ²) → 9 ≤ Z.card →
  ∀ (A B D E F : ℝ), (A ≠ 0 ∨ B ≠ 0) →
  (∀ p ∈ Z, A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0) →
  (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q →
    (A ^ 2 + B ^ 2) * (p 0 + q 0) + (A * D + B * E) ≠ 0 ∨
    (A ^ 2 + B ^ 2) * (p 1 + q 1) - (A * E - B * D) ≠ 0) →
  ∃ Y ⊆ Z, Y.card = 5 ∧ HasDistinctCircumradii Y

/-- The dense case with at most eight classes on each rectangular conic.
All the counting, hull, fan and two-radius hypotheses are inherited. -/
def H2 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  (∀ (A B D E F : ℝ), (A ≠ 0 ∨ B ≠ 0) → ∀ Z ⊆ X,
    (∀ p ∈ Z, A * (p 0 ^ 2 - p 1 ^ 2) + 2 * B * (p 0 * p 1) + D * p 0 + E * p 1 + F = 0) →
    2 * Z.card ≤ 16 + (Z.filter (fun p => ∃ q ∈ Z, p ≠ q ∧
      (A^2+B^2)*(p 0+q 0)+(A*D+B*E) = 0 ∧
      (A^2+B^2)*(p 1+q 1)-(A*E-B*D) = 0)).card) →
  23310 + 21 * (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
  ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
  ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤
  ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
  (((X.powersetCard 3).filter (fun U => a ∈ U ∧
  ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12) →
  38 * (X.filter (fun x => x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))).card ≤
  222 + ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
  ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
  ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card) →
  778554 ≤ 46 * ((X.powersetCard 4).filter (fun Q => ¬ HasDistinctCircumradii Q)).card +
  ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
  (((X.powersetCard 3).filter (fun U => a ∈ U ∧
  ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 1) →
  (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
  (((X.powersetCard 3).filter (fun U => a ∈ U ∧
  ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 1)) +
  18 * (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
  ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
  ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤ 803862 →
  (∃ a ∈ X, ∃ r s : ℝ, r ≠ s ∧
  13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) r)).card ∧
  13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) s)).card) →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

theorem main : H1 → H2 → OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2.H2 := by
  intro rich core X size gp _ count hull energy fan two
  by_contra bad
  apply bad
  refine core X size gp ?_ count hull energy fan two
  intro A B D E F hn Z sub hc
  let K := A^2+B^2
  let M := A*D+B*E
  let N := A*E-B*D
  have hk : 0 < K := by unfold K; rcases hn with h|h <;> positivity
  let R := fun p q : ℝ² => p ≠ q ∧ K*(p 0+q 0)+M = 0 ∧ K*(p 1+q 1)-N = 0
  let C := fun p : ℝ² => 0 < 2*K*p 0+M ∨ (2*K*p 0+M = 0 ∧ 0 ≤ 2*K*p 1-N)
  refine halves Z R C _ (fun _ => Iff.rfl) ?_ ?_ ?_
  · rintro p q ⟨h,hx,hy⟩
    exact ⟨h.symm, by rwa [add_comm (q 0)], by rwa [add_comm (q 1)]⟩
  · rintro p q ⟨ne,hx,hy⟩
    exact separation hk p q ne hx hy
  · intro S ss free
    have sx := ss.trans sub
    by_contra! hs
    have gpS : NonTrilinear (S : Set ℝ²) :=
      fun _ hx _ hy _ hz => gp.1 (sx hx) (sx hy) (sx hz)
    obtain ⟨Y,ys,h5,hy⟩ := rich S gpS hs A B D E F hn (fun p hp => hc p (ss hp))
      (by
        intro p hp q hq ne
        by_contra! he
        exact free p hp q hq ⟨ne,he⟩)
    exact bad ⟨Y,ys.trans sx,h5,hy⟩

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1_H3_R2_H2_R2

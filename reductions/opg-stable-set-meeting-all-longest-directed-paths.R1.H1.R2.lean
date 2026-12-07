import OMAReductions.R_opg_stable_set_meeting_all_longest_directed_paths_R1
import Mathlib.Tactic

namespace OMA.R_opg_stable_set_meeting_all_longest_directed_paths_R1_H1_R2
open OMA.S_opg_stable_set_meeting_all_longest_directed_paths

/-- Splicing a prefix and a disjoint suffix across an arc forces the rank to increase. -/
def H1 : Prop := ∀ (N n : ℕ) (D : Digraph (Fin N)) (p q : Fin (n+1) → Fin N),
  IsDirectedPath D p → IsDirectedPath D q →
  (∀ (m : ℕ) (s : Fin (m+1) → Fin N), IsDirectedPath D s → m ≤ n) →
  ∀ i j, D.Adj (p i) (q j) → (∀ a ≤ i, ∀ b ≥ j, p a ≠ q b) → i < j

/-- Residual strongly connected instances have an arc between two distinct vertices at every
rank on longest paths. The paths must also intersect at different ranks across that cut. -/
def H2 : Prop := ∀ (N : ℕ) (D : Digraph (Fin N)), 4 ≤ N →
  (∀ v, ¬ D.Adj v v) → (∀ u v, Relation.ReflTransGen D.Adj u v) →
  (∀ v : Fin N, ∃ (n : ℕ) (p : Fin (n+1) → Fin N), IsDirectedPath D p ∧
    (∀ (m : ℕ) (s : Fin (m+1) → Fin N), IsDirectedPath D s → m ≤ n) ∧ ∃ i, p i = v) →
  (∃ p : Fin 4 → Fin N, IsDirectedPath D p) →
  (∃ (k : ℕ) (c : Fin (2*k+3) → Fin N), IsDirectedPath D c ∧ D.Adj (c (Fin.last (2*k+2))) (c 0)) →
  (¬∃ K : Set (Fin N), K.Pairwise (fun u v => ¬ D.Adj u v) ∧ ∀ u, u ∉ K → ∃ w ∈ K, D.Adj u w) →
  (¬∃ K : Set (Fin N), K.Pairwise (fun u v => ¬ D.Adj u v) ∧ ∀ u, u ∉ K → ∃ w ∈ K, D.Adj w u) →
  ∀ n, (∀ (m : ℕ) (s : Fin (m+1) → Fin N), IsDirectedPath D s → m ≤ n) →
  (∀ r : Fin (n+1), ∃ (p q : Fin (n+1) → Fin N) (a b : Fin (n+1)),
    IsDirectedPath D p ∧ IsDirectedPath D q ∧ p r ≠ q r ∧ D.Adj (p r) (q r) ∧
    a ≤ r ∧ r ≤ b ∧ a < b ∧ p a = q b) →
  ∃ S : Set (Fin N), S.Pairwise (fun u v => ¬ D.Adj u v) ∧
    ∀ p : Fin (n+1) → Fin N, IsDirectedPath D p → ∃ i, p i ∈ S

theorem main : H1 → H2 → OMA.R_opg_stable_set_meeting_all_longest_directed_paths_R1.H1 := by
  classical
  intro splice residual N D hN hloop hstrong hcover hfour hodd hk hrk
  obtain ⟨n,p,hp,hm,_⟩ := hcover ⟨0,by omega⟩
  let L (r : Fin (n+1)) : Set (Fin N) := {v | ∃ q : Fin (n+1) → Fin N, IsDirectedPath D q ∧ q r = v}
  suffices hs : ∃ S : Set (Fin N), S.Pairwise (fun u v => ¬D.Adj u v) ∧
      ∀ q : Fin (n+1) → Fin N, IsDirectedPath D q → ∃ i, q i ∈ S by
    obtain ⟨S,hS,hits⟩ := hs
    refine ⟨S,hS, fun m q hq hmax => ?_⟩
    obtain rfl := le_antisymm (hm m q hq) (hmax n p hp)
    exact hits q hq
  by_cases h : ∃ r, (L r).Pairwise (fun u v => ¬D.Adj u v)
  · obtain ⟨r,hr⟩ := h
    exact ⟨L r,hr,fun q hq => ⟨r,q,hq,rfl⟩⟩
  apply residual N D hN hloop hstrong hcover hfour hodd hk hrk n hm
  intro r
  have hn : ¬(L r).Pairwise (fun u v => ¬D.Adj u v) := fun hr => h ⟨r,hr⟩
  simp only [Set.Pairwise, not_forall, not_not] at hn
  obtain ⟨x,⟨s,hs,rfl⟩,y,⟨t,ht,rfl⟩,hne,ha⟩ := hn
  have hi : ¬ (∀ a ≤ r, ∀ b ≥ r, s a ≠ t b) := fun hall => (lt_irrefl _) (splice N n D s t hs ht hm r r ha hall)
  push Not at hi
  obtain ⟨a,har,b,hrb,hab⟩ := hi
  refine ⟨s,t,a,b,hs,ht,hne,ha,har,hrb,lt_of_le_of_ne (har.trans hrb) ?_,hab⟩
  rintro rfl
  obtain rfl := le_antisymm har hrb
  exact hne hab

end OMA.R_opg_stable_set_meeting_all_longest_directed_paths_R1_H1_R2

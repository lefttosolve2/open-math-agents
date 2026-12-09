import FullEdgeRaySources
import AllRaysCount

open Fig8 TriLower.LatticeTable TriLower.DissectionEdges TriLower.JunctionValence
namespace TriLower.JunctionRay

/-- Given the two inward rays at each three-corner fan, the sixfold and three-corner
sources together force at least 6k+12 tiles in a perfect dissection. -/
theorem touching_pair_bound_of_local_fans {n D k : ℕ} {T : Fin n → Tile}
    (C : CertifiedTable D T) (hn : 2≤n) (p : Fin k ↪ Point)
    (six : ∀ j, ∃ J : Fin 6 ↪ Fin n, ∀ u, atVertex (T (J u)) (p j).1 (p j).2)
    (junction : ∀ x ∈ junctionPoints C, ∃ R : Fin 2 → FanRay T x,
      Function.Injective (fun i => (R i).labels) ∧ ∀ i,(R i).inward D)
    (boundary : ∀ x, LatticeBoundary.OpenBoundary D x → (∃ i, atVertex (T i) x.1 x.2) →
      ∃ R : Fin 2 → FanRay T x, Function.Injective (fun i => (R i).labels) ∧ ∀ i,(R i).inward D) :
    3*k+5 ≤ (FullMatch.touchingPairs T).card := by
  classical
  obtain ⟨b,hb⟩ := LatticeBoundary.five_boundary_breaks C hn
  let A := sixfold_source_rays C p six
  choose jr ji jw using fun x : ↥(junctionPoints C) => junction x.val x.property
  choose br bi bw using fun i => boundary (b i) (hb i).1 (hb i).2
  let B := RayFamily.atPoints (Function.Embedding.subtype (·∈junctionPoints C)) jr ji jw
  let Z := RayFamily.atPoints b br bi bw
  have ab (x y) : A.point x≠B.point y := by
    change p x.1 ≠ y.1.val
    intro same
    obtain ⟨J,marks⟩ := six x.1
    have through := ((mem_junctionPoints C y.1.val).mp y.1.property).2.2
    exact sixfold_not_through C J marks (same ▸ through)
  let both := A.merge B ab
  have internal (x : _) : InteriorPoint D (both.point x) := by
    rcases x with x|y
    · obtain ⟨J,hit⟩ := six x.1
      exact marked_interior C J hit
    · exact ((mem_junctionPoints C y.1.val).mp y.1.property).1
  have cross (x y) : both.point x ≠ Z.point y := by
    intro eq
    change both.point x = b y.1 at eq
    have z := internal x
    rw [eq] at z
    have edge := (hb y.1).1
    unfold InteriorPoint at z; unfold LatticeBoundary.OpenBoundary at edge
    omega
  let rays := both.merge Z cross
  have count := all_rays_touching_count C rays.point rays.ray rays.unique rays.inward
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] at count
  omega

theorem full_edge_bound_of_local_fans {n D k : ℕ} {T : Fin n → Tile}
    (C : CertifiedTable D T) (hn : 2≤n) (p : Fin k ↪ Point)
    (six : ∀ j, ∃ J : Fin 6 ↪ Fin n, ∀ u, atVertex (T (J u)) (p j).1 (p j).2)
    (junction : ∀ x ∈ junctionPoints C, ∃ R : Fin 2 → FanRay T x,
      Function.Injective (fun i => (R i).labels) ∧ ∀ i,(R i).inward D)
    (boundary : ∀ x, LatticeBoundary.OpenBoundary D x → (∃ i, atVertex (T i) x.1 x.2) →
      ∃ R : Fin 2 → FanRay T x, Function.Injective (fun i => (R i).labels) ∧ ∀ i,(R i).inward D) :
    6*k+12 ≤ n := by
  have lower := touching_pair_bound_of_local_fans C hn p six junction boundary
  have subset := Finset.card_le_card (FullMatch.touchingPairs_subset T)
  have budget := FullMatch.pairs_budget C hn
  omega

end TriLower.JunctionRay

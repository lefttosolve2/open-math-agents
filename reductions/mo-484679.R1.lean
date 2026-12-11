import OMAStatements.S_mo_484679
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
Stereographic projection from a member of a dense rational-distance set on the sphere
produces a dense rational-distance set in Euclidean space. The spherical existence problem
is split into a construction in dimension three and a dimension-raising principle.
For the chord-distance formula and related rational sets, see C. P. Anil Kumar,
On Rational Sets in Euclidean Spaces and Spheres, §3 (https://arxiv.org/abs/1612.02171).
-/

namespace OMA.R_mo_484679_R1

open Metric Set
open scoped EuclideanSpace InnerProductSpace

private theorem stereo_eq_inversion_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v x : sphere (0 : E) 1) (hx : x ≠ v) :
    ((stereographic (norm_eq_of_mem_sphere v) x : (ℝ ∙ (v : E))ᗮ) : E) =
      EuclideanGeometry.inversion (v : E) 2 (x : E) + (v : E) := by
  have hxv : (x : E) ≠ (v : E) := fun h => hx (Subtype.ext h)
  have hd : dist (x : E) (v : E) ≠ 0 := dist_ne_zero.mpr hxv
  have hsq : dist (x : E) (v : E) ^ 2 = 2 * (1 - inner ℝ (v : E) (x : E)) := by
    rw [dist_comm, dist_eq_norm, norm_sub_sq_real, norm_eq_of_mem_sphere v,
      norm_eq_of_mem_sphere x]
    ring
  have hb : 1 - inner ℝ (v : E) (x : E) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hsq
    exact pow_ne_zero 2 hd hsq
  let c : ℝ := 2 / (1 - inner ℝ (v : E) (x : E))
  have hc : c = (2 / dist (x : E) (v : E)) ^ 2 := by
    dsimp [c]
    rw [div_pow, hsq]
    field_simp
  have hcoef : c - c * inner ℝ (v : E) (x : E) = 2 := by
    dsimp [c]
    field_simp
  have hproj : (ℝ ∙ (v : E))ᗮ.starProjection (x : E) =
      (x : E) - inner ℝ (v : E) (x : E) • (v : E) := by
    have h := (ℝ ∙ (v : E)).starProjection_add_starProjection_orthogonal (x : E)
    rw [Submodule.starProjection_unit_singleton ℝ (norm_eq_of_mem_sphere v)] at h
    exact eq_sub_of_add_eq (by simpa only [add_comm] using h)
  rw [stereographic_apply]
  change c • (ℝ ∙ (v : E))ᗮ.starProjection (x : E) =
    ((2 / dist (x : E) (v : E)) ^ 2 • ((x : E) - (v : E)) + (v : E)) + (v : E)
  rw [← hc, hproj, smul_sub, smul_sub, smul_smul]
  calc
    _ = c • (x : E) - c • (v : E) + (c - c * inner ℝ (v : E) (x : E)) • (v : E) := by
      rw [sub_smul]
      abel
    _ = _ := by rw [hcoef, two_smul, add_assoc]

/-- In the stereographic chart, distances are chord distances times a rational factor
whenever the two distances to the pole are rational. -/
private theorem stereo_dist {n : ℕ} (v x y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (hx : x ≠ v) (hy : y ≠ v) :
    dist (stereographic' n v x) (stereographic' n v y) =
      4 / (dist x v * dist y v) * dist x y := by
  let hv := norm_eq_of_mem_sphere v
  let e := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n
    (ne_zero_of_mem_unit_sphere v)).repr
  change dist (e (stereographic hv x)) (e (stereographic hv y)) = _
  rw [e.isometry.dist_eq]
  change dist (↑(stereographic hv x) : EuclideanSpace ℝ (Fin (n + 1)))
    ↑(stereographic hv y) = _
  rw [stereo_eq_inversion_add v x hx, stereo_eq_inversion_add v y hy, dist_add_right]
  have hxv : (x : EuclideanSpace ℝ (Fin (n + 1))) ≠ v := fun h => hx (Subtype.ext h)
  have hyv : (y : EuclideanSpace ℝ (Fin (n + 1))) ≠ v := fun h => hy (Subtype.ext h)
  change _ = 4 / (dist (x : EuclideanSpace ℝ (Fin (n + 1))) (v : EuclideanSpace ℝ (Fin (n + 1))) *
    dist (y : EuclideanSpace ℝ (Fin (n + 1))) (v : EuclideanSpace ℝ (Fin (n + 1)))) *
    dist (x : EuclideanSpace ℝ (Fin (n + 1))) (y : EuclideanSpace ℝ (Fin (n + 1)))
  simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using
    EuclideanGeometry.dist_inversion_inversion hxv hyv 2

private theorem euclidean_of_spherical {n : ℕ}
    {S : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)}
    (hS : Dense S) (hr : S.Pairwise (fun x y => dist x y ∈ Set.range (Rat.cast : ℚ → ℝ))) :
    ∃ T : Set (EuclideanSpace ℝ (Fin n)), Dense T ∧
      T.Pairwise (fun x y => dist x y ∈ Set.range (Rat.cast : ℚ → ℝ)) := by
  let : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
  obtain ⟨v, hv⟩ := hS.nonempty
  let e := stereographic' n v
  have ht : e.target = Set.univ := stereographic'_target (n := n) v
  have hs : e.source = {v}ᶜ := stereographic'_source (n := n) v
  have hm (a : EuclideanSpace ℝ (Fin n)) : a ∈ e.target := ht ▸ Set.mem_univ a
  have hn (a : EuclideanSpace ℝ (Fin n)) : e.symm a ≠ v := by
    have h := e.map_target (hm a)
    rwa [hs, Set.mem_compl_iff, Set.mem_singleton_iff] at h
  refine ⟨e.symm ⁻¹' S, hS.preimage (e.symm.isOpenEmbedding ht).isOpenMap, ?_⟩
  intro a ha b hb hab
  have hab' : e.symm a ≠ e.symm b := fun h => hab (by
    rw [← e.right_inv (hm a), ← e.right_inv (hm b), h])
  obtain ⟨qa, hqa⟩ := hr ha hv (hn a)
  obtain ⟨qb, hqb⟩ := hr hb hv (hn b)
  obtain ⟨qab, hqab⟩ := hr ha hb hab'
  refine ⟨4 / (qa * qb) * qab, ?_⟩
  have h := stereo_dist v (e.symm a) (e.symm b) (hn a) (hn b)
  change dist (e (e.symm a)) (e (e.symm b)) = _ at h
  rw [e.right_inv (hm a), e.right_inv (hm b), ← hqa, ← hqb, ← hqab] at h
  push_cast
  exact h.symm

/-- The three-dimensional unit sphere has a dense set with rational chord distances. -/
def H1 : Prop :=
  ∃ S : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), Dense S ∧
    S.Pairwise (fun x y => dist x y ∈ Set.range (Rat.cast : ℚ → ℝ))

/-- Spherical rational-distance density propagates from dimension `n` to `n + 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    (∃ S : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1), Dense S ∧
      S.Pairwise (fun x y => dist x y ∈ Set.range (Rat.cast : ℚ → ℝ))) →
    ∃ T : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1), Dense T ∧
      T.Pairwise (fun x y => dist x y ∈ Set.range (Rat.cast : ℚ → ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_mo_484679.main := by
  intro h1 h2 n hn
  have hs : ∃ S : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1), Dense S ∧
      S.Pairwise (fun x y => dist x y ∈ Set.range (Rat.cast : ℚ → ℝ)) := by
    induction n, hn using Nat.le_induction with
    | base => exact h1
    | succ k hk ih => exact h2 k hk ih
  obtain ⟨S, hS, hr⟩ := hs
  exact euclidean_of_spherical hS hr

end OMA.R_mo_484679_R1

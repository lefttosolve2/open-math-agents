import OMAStatements.S_mo_365159
import Mathlib

-- Credit: @treybeathard-jpg
/-!
## Geometric interpretation of the two tests

Use nonconstant marked closed geodesics of a closed smooth Riemannian
manifold of dimension n, including all powers. Take A to be the pairs (v,T)
of a unit vector and a positive time with geodesic flow returning v at T.
Their lengths are T. Such times are bounded away from zero by the positive
injectivity radius. Thus the sublevel sets of T in A are compact by continuity
of the flow. Positive return times on an orbit are multiples of its primitive
period since the stabilizer in ℝ is a discrete closed subgroup. Iteration
replaces T by mT for positive m. Set the unused zeroth iterate to the identity.

Write I for the periodic index and D for the index with endpoints fixed.
The latter counts interior conjugate points to the initial point with
multiplicity by the Morse index theorem. Fixed-endpoint fields are a subspace
of codimension n among periodic H¹ fields by evaluation at the seam, giving
D ≤ I ≤ D+n. If an m-period segment has a negative subspace of dimension D_m,
insert copies on r successive disjoint blocks in an s-period segment for
s ≥ rm. Extension by zero preserves H¹, and the index form pairs different
blocks to zero. This gives the blocks inequality. Strict negativity on a
fixed test field persists on nearby segments: rescale to a fixed interval
and identify components by parallel frames. Curvature and the geodesic
and frame equations depend continuously on the C² metric and initial data.
Smooth fixed-endpoint test fields suffice by density. Hence the unstable sets
are open. These geometric inputs verify Returns.

Consequently the exact criterion, requiring no test of periodic Hessians, is

* At each fixed cap on the number of interior conjugate points, the lengths
  of prime marked periods satisfying the cap are bounded.
* Every periodic lift eventually has a conjugate point to its starting
  point. Equivalently some finite multiple of its period admits a strictly
  negative fixed-endpoint variation. An endpoint conjugate point becomes
  interior on a longer segment.

For the second test it suffices to check prime periods with every marking,
since sufficiently many copies of any multiple contain the unstable segment.
The compactness step in Lean turns pointwise eventual instability into a
uniform repetition bound on a short-period sublevel. Neither test alone
handles both long prime orbits and repetitions of short ones.

## Existence and perturbations

A sufficient condition is that every unit-speed forward geodesic has some
strictly unstable segment starting at time zero. Use the reference unit
sphere bundle as V, identifying directions for nearby metrics by normalization.
In the C² topology take U j to be the strictly unstable locus for segments
of length j+1. It is open by the argument above and increasing by zero
extension. If it includes every direction at a metric, r disjoint blocks of
that length give periodic index at least r. The second theorem uses compactness
of V and the tube lemma to give one length/index bound throughout a neighborhood.

For example, more generally than pointwise positive Ricci, it suffices that
for some T,c>0 the integral of Ric(γ',γ') on every unit-speed T-segment is
at least c. On a long segment take the piecewise linear cutoff increasing
from 0 to 1 in one unit of time, then constant for mT and decreasing to 0
in one unit. Sum the index forms of the cutoff times a parallel orthonormal
normal frame. The total is at most 2(n-1)+2 sup|Ric(v,v)|−mc for unit v,
negative for large m. This proves the sufficient condition in dimension
at least two. Products of round spheres of dimensions at least two furnish
simply connected examples. For the classical positive Ricci case compare
Y. Sun, Index bounded relative symplectic cohomology, Lemma 5.4.
The numerical estimates work before any nondegeneracy assumption. Restrict
to Morse–Bott metrics as in the question, or choose nearby smooth bumpy
metrics by the bumpy metric theorem.

There are failures even on S². Insert a rotational collar dr² + cosh²(r)dθ²
at a waist, extending its positive warping function smoothly to round caps
using smooth interpolation away from the axis. The waist is a geodesic
with curvature -1 along it. Its periodic index and that of every repetition
is zero by the index form, while lengths diverge. The transverse Jacobi
equation at the waist has multipliers exp(±2π), so a nearby closed orbit
persists by the implicit function theorem on a transverse section. It stays
in negative curvature. Thus a nearby smooth bumpy metric gives the same
failure with the nondegeneracy convention respected.

These applications are in prose. Lean proves the two stated abstract
results. This gives metric criteria and an open sufficient condition, leaving
the general topological classification of manifolds admitting one open.
-/
open OMA.S_mo_365159 Set Filter Topology
theorem OMA.solution : type_of% @OMA.S_mo_365159.main := by
  constructor
  · intro A _ L I D prim it n R
    constructor
    · intro h
      have bound (k : ℕ) : ∃ B : ℝ, ∀ a, I a ≤ k → L a ≤ B := by
        induction k with
        | zero =>
          obtain ⟨b, hb⟩ := h 0
          exact ⟨b+1, fun a ha => by nlinarith [hb a (by omega), sq_nonneg (L a - 1)]⟩
        | succ k ih =>
          obtain ⟨b, hb⟩ := h (k+1)
          obtain ⟨c, hc⟩ := ih
          refine ⟨max (b+1) c, ?_⟩
          intro a ha
          by_cases he : I a = k+1
          · exact le_max_of_le_left (by nlinarith [hb a he, sq_nonneg (L a - 1)])
          · exact le_max_of_le_right (hc a (by omega))
      constructor
      · intro k
        obtain ⟨b, hb⟩ := bound (k+n)
        exact ⟨b, fun a _ ha => hb a ((R.upper a).trans (Nat.add_le_add_right ha _))⟩
      · intro a
        obtain ⟨b, hb⟩ := bound n
        obtain ⟨m, hm⟩ := exists_nat_gt (b / L a)
        refine ⟨m, ?_⟩
        by_contra! bad
        have e := hb (it a (m+1)) (by have := R.upper (it a (m+1)); omega)
        rw [R.scale _ _ (by omega), Nat.cast_add, Nat.cast_one] at e
        nlinarith [R.pos a, (div_lt_iff₀ (R.pos a)).mp hm]
    · rintro ⟨hp, hu⟩ k
      obtain ⟨B, hB⟩ := hp k
      let U := fun m : ℕ => {a | 0 < D (it a (m+1))}
      have mono : Monotone U := by
        intro i j hij a ha
        have h := R.blocks a (i+1) 1 (j+1) (by omega) (by omega) (by omega)
        change 0 < D (it a (i+1)) at ha
        change 0 < D (it a (j+1))
        omega
      obtain ⟨m, hm⟩ := (R.compact B).elim_directed_cover U R.unstable
        (fun a _ => mem_iUnion.mpr (hu a)) mono.directed_le
      refine ⟨(↑((k+1)*(m+1) : ℕ) * B) ^ 2, ?_⟩
      intro a ha
      obtain ⟨b, pb, s, hs, rfl⟩ := R.generate a
      have hi := (R.lower (it b s)).trans ha.le
      have hd := R.blocks b 1 1 s Nat.zero_lt_one Nat.zero_lt_one (by omega)
      rw [R.first, one_mul] at hd
      have hl := hB b pb (hd.trans hi)
      have hv : 0 < D (it b (m+1)) := hm hl
      have hlt : s < (k+1)*(m+1) := by
        by_contra! hge
        have hk := R.blocks b (m+1) (k+1) s (by omega) (by omega) hge
        have hf := Nat.mul_le_mul_left (k+1) hv
        omega
      rw [R.scale _ _ hs]
      exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (R.pos b).le)
        (mul_le_mul (Nat.cast_le.mpr hlt.le) hl (R.pos b).le (Nat.cast_nonneg _)) _
  · intro P V _ _ _ A L I U g₀ ho hmon hu hb
    have cov : ({g₀} : Set P) ×ˢ (univ : Set V) ⊆ ⋃ j, U j := by
      rintro ⟨g,x⟩ ⟨rfl : g = g₀, _⟩
      exact mem_iUnion.mpr (hu x)
    obtain ⟨j, hj⟩ := (isCompact_singleton.prod isCompact_univ).elim_directed_cover
      U ho cov hmon.directed_le
    obtain ⟨W, Z, wo, _, hw, hz, hsub⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ (ho j) hj
    refine ⟨j, ?_⟩
    filter_upwards [wo.mem_nhds (hw (mem_singleton g₀))] with g hg
    intro a
    by_contra! hle
    have h := hb g j (fun x => hsub ⟨hg, hz (mem_univ x)⟩) a (I g a+1) (by simpa using hle)
    omega

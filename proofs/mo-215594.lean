import OMAStatements.S_mo_215594
import Mathlib

-- Credit: @treybeathard-jpg
/-!
## Complete case and the missing completeness hypothesis

Let the spaces be connected, with the Riemannian length distance.
For a free ultrafilter on the positive integers, every cofinite set belongs
to it, giving F ≤ atTop. The quotient map on bounded sequences has the two
properties Limit by definition. The pointed limit base is q o. The theorem
gives a strictly increasing subsequence for this very limit. There is no
assertion that the set of selected indices belongs to the ultrafilter.

For complete spaces in dimension n≥2, Ric ≥ -1 implies Ric ≥ -(n-1).
Take points mutually farther than ε in the closed R-ball about o. Their
open ε/2-balls are disjoint inside B(o,R+ε/2). The latter lies in
B(x,2R+ε) at each selected x. Bishop–Gromov comparison gives a lower
bound V_{-1}(ε/2)/V_{-1}(2R+ε) for the ratio of each small ball volume
to the volume of B(o,R+ε/2). Thus greedy selection terminates at a
uniformly bounded number, gives a net and may be padded by o. For n=1,
use the same argument with the line as model, or intervals in a line or
circle. This proves UniformNets. No noncollapse assumption is needed.

For clarity about the pointed GH convention, add the basepoint pair to
the list of matched centers in Paired. Match each point in either m-ball
to the opposite center for a net point within ε. These pairs together
with the basepoint pair cover both m-balls and have distortion at most
3ε by the triangle inequality. Thus the expanding-ball approximations
are precisely sufficient for pointed convergence. If centers must lie
within closed balls of a specified radius R, pairs meeting those balls
have opposite endpoint at distance at most R+3ε. Move it radially inward
up to 3ε in geodesic spaces (the ultralimit is geodesic by taking limits
of constant-speed segments). This changes distortion by at most 6ε.

If completeness is not understood, take a constant sequence of the open
flat plane domain obtained by adjoining to (0,1)×(0,1) the strips
(2^(-j-1), 3·2^(-j-2))×(1/2,2) for integers j≥0. The teeth are disjoint
above height 1. At height 7/4 choose the midpoint of each tooth. Any path
between different chosen points descends below 1, so distances exceed 1.
All points of this domain are within distance 4 of (1/2,3/4) by travel at
height 3/4 and vertical travel. It has zero Ricci and is separable with
the intrinsic metric, since that metric induces the usual local topology.
The bounded ultralimit has diameter at most 8. Lean proves it admits no
map to any separable metric space with additive distortion ≤ 1/2, by
encoding all subsets of the naturals in the teeth using finite prefixes.
This obstructs even the version of pointed convergence by approximations
on bounded balls with any choice of limit basepoint. In the convention
restricting pointed GH to proper spaces, this incomplete example lies
outside the definition.

The geometric constructions above justify the inputs. The transfer of
nets, diagonal choice and separation obstruction are checked below.
-/
open OMA.S_mo_215594 Filter Topology TopologicalSpace
theorem OMA.solution : type_of% @OMA.S_mo_215594.main := by
  intro X _ M _ o F _ hf q h
  classical
  constructor
  · intro hn
    have bo : Bdd o o := ⟨0, fun i => (dist_self _).le⟩
    have good (m : ℕ) :
        ∀ᶠ i in F, Paired (q o) (o i) m (1 / (m + 1 : ℝ)) := by
      let ε : ℝ := 1 / (m + 1 : ℝ)
      have ep : 0 < ε := by unfold ε; positivity
      obtain ⟨N, hh⟩ := hn (m + 1) ε (by positivity) ep
      choose a ha hb using hh
      let u : Fin N → ∀ i, M i := fun j i => a i j
      have bu (j) : Bdd o (u j) := ⟨m + 1, fun i => ha i j⟩
      have cover (x : X) (hx : dist x (q o) ≤ m) :
          ∃ j, dist x (q (u j)) ≤ ε := by
        obtain ⟨v, bv, rfl⟩ := h.onto x
        by_contra! bad
        have ev : ∀ᶠ i in F, ∀ j, ε < dist (v i) (u j i) :=
          eventually_all.mpr fun j => (h.metric v (u j) bv (bu j)).eventually
            (lt_mem_nhds (bad j))
        have ev' : ∀ᶠ i in F, dist (v i) (o i) < (m:ℝ) + 1 :=
          (h.metric v o bv bo).eventually (gt_mem_nhds (by linarith))
        obtain ⟨i, hi, hi'⟩ := (ev.and ev').exists
        obtain ⟨j, hj⟩ := hb i (v i) hi'.le
        exact (hi j).not_ge hj
      have near (v w : ∀ i, M i) (bv : Bdd o v) (bw : Bdd o w) :
          ∀ᶠ i in F, |dist (q v) (q w) - dist (v i) (w i)| ≤ ε := by
        filter_upwards [Metric.tendsto_nhds.mp (h.metric v w bv bw) ε ep] with i hi
        rw [abs_sub_comm]
        exact (Real.dist_eq _ _ ▸ hi : |dist (v i) (w i) - dist (q v) (q w)| < ε).le
      have e₁ := eventually_all.mpr fun j => near (u j) o (bu j) bo
      have e₂ := eventually_all.mpr fun j => eventually_all.mpr fun k =>
        near (u j) (u k) (bu j) (bu k)
      filter_upwards [e₁, e₂] with i hi hj
      refine ⟨N, fun j => q (u j), a i, cover, ?_, hi, hj⟩
      exact fun y hy => hb i y (by linarith)
    have step (m n : ℕ) : ∃ i, n < i ∧ Paired (q o) (o i) m (1 / (m + 1 : ℝ)) :=
      ((eventually_gt_atTop n |>.filter_mono hf).and (good m)).exists
    choose g hg hk using step
    let φ : ℕ → ℕ := Nat.rec (g 0 0) (fun m i => g (m+1) i)
    refine ⟨φ, strictMono_nat_of_lt_succ (fun m => hg (m+1) (φ m)), ?_⟩
    rintro (_|m)
    · exact hk 0 0
    · exact hk (m+1) (φ m)
  · intro a ha hb Y _ _ f hsmall
    let : Nonempty Y := ⟨f (q o)⟩
    let code (s : Set ℕ) (i : ℕ) := Encodable.encode ((Finset.range i).filter (· ∈ s))
    let w (s : Set ℕ) : ∀ i, M i := fun i => a i (code s i)
    have bw (s) : Bdd o (w s) := ⟨4, fun i => ha i _⟩
    have sep (s t : Set ℕ) (hne : s ≠ t) : 1 ≤ dist (q (w s)) (q (w t)) := by
      obtain ⟨k, hk⟩ : ∃ k, ¬(k ∈ s ↔ k ∈ t) := by
        by_contra! bad
        exact hne (Set.ext bad)
      apply ge_of_tendsto (h.metric _ _ (bw s) (bw t))
      filter_upwards [(eventually_gt_atTop k).filter_mono hf] with i hi
      apply hb
      intro e
      have hset := Encodable.encode_injective e
      apply hk
      have he : k ∈ (Finset.range i).filter (· ∈ s) ↔
          k ∈ (Finset.range i).filter (· ∈ t) := by rw [hset]
      simpa only [Finset.mem_filter, Finset.mem_range, hi, true_and] using he
    obtain ⟨d, hd⟩ := exists_dense_seq Y
    choose index hi using fun s : Set ℕ =>
      Metric.denseRange_iff.mp hd (f (q (w s))) (1/4) (by norm_num)
    apply Function.cantor_injective index
    intro s t heq
    by_contra hne
    have hs := hi s
    rw [heq] at hs
    have ht := hi t
    rw [dist_comm] at ht
    have hu := dist_triangle (f (q (w s))) (d (index t)) (f (q (w t)))
    linarith [(abs_le.mp (hsmall (q (w s)) (q (w t)))).1, sep s t hne]

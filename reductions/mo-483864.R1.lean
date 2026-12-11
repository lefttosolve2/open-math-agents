import OMAStatements.S_mo_483864

/-!
A finite cover by small closed balls turns control of fibers into finitely many
separation conditions on images of compact pieces. If two points have the
same image, any two cover pieces containing them must intersect. The resulting
three-segment distance bound uses a point in that intersection.
-/

namespace OMA.R_mo_483864_R1

open Set Metric
open scoped ContDiff Manifold

private theorem diam_fiber_of_separated_pieces {M : Type} [MetricSpace M] {N ι : Type}
    (f : M → N) (U : ι → Set M) (c : ι → M) {r : ℝ} (hr : 0 ≤ r)
    (hcover : ∀ x, ∃ i, x ∈ U i) (hball : ∀ i, U i ⊆ closedBall (c i) r)
    (hsep : ∀ i j, Disjoint (U i) (U j) → Disjoint (f '' U i) (f '' U j)) (y : N) :
    diam (f ⁻¹' {y}) ≤ 4 * r := by
  apply diam_le_of_forall_dist_le (by positivity)
  intro x hx z hz
  obtain ⟨i, hi⟩ := hcover x
  obtain ⟨j, hj⟩ := hcover z
  have hx' : f x = y := hx
  have hz' : f z = y := hz
  have hmeet : ¬ Disjoint (U i) (U j) := by
    intro hd
    exact (hsep i j hd).notMem_of_mem_left ⟨x, hi, hx'⟩ ⟨z, hj, hz'⟩
  obtain ⟨w, hwi, hwj⟩ := Set.not_disjoint_iff_nonempty_inter.mp hmeet
  have hxi := mem_closedBall.mp (hball i hi)
  have hwi' := mem_closedBall.mp (hball i hwi)
  have hzj := mem_closedBall.mp (hball j hj)
  have hwj' := mem_closedBall.mp (hball j hwj)
  have h1 := dist_triangle x (c i) w
  have h2 := dist_triangle w (c j) z
  rw [dist_comm (c i) w] at h1
  rw [dist_comm (c j) z] at h2
  linarith [dist_triangle x w z]

/-- Find a nonembeddable manifold pair with compatible maps on each finite
closed ball cover, separating the images of disjoint pieces. -/
def H1 : Prop :=
  ∃ (n : ℕ) (_ : NeZero n) (M N : Type)
    (_ : MetricSpace M) (_ : CompactSpace M)
    (_ : ChartedSpace (EuclideanHalfSpace n) M) (_ : IsManifold (𝓡∂ n) ∞ M)
    (_ : TopologicalSpace N) (_ : T2Space N) (_ : SecondCountableTopology N)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N) (_ : IsManifold (𝓡 n) ∞ N),
    (¬ ∃ g : M → N, Topology.IsEmbedding g) ∧
    ∀ (r : ℝ), 0 < r → ∀ (s : Finset M), (∀ x : M, ∃ i : s, x ∈ closedBall (i : M) r) →
      let U (i : s) := closedBall (i : M) r
      ∃ g : (i : s) → U i → N,
        (∀ i, Continuous (g i)) ∧
        (∀ i j (x : M) (hi : x ∈ U i) (hj : x ∈ U j), g i ⟨x, hi⟩ = g j ⟨x, hj⟩) ∧
        ∀ i j, Disjoint (U i) (U j) → Disjoint (range (g i)) (range (g j))

/-- The finite closed-cover gluing principle with prescribed restrictions. -/
def H2 : Prop :=
  ∀ (M N ι : Type) [TopologicalSpace M] [TopologicalSpace N] [Finite ι]
    (U : ι → Set M) (g : (i : ι) → U i → N),
    (∀ i, IsClosed (U i)) → (∀ x, ∃ i, x ∈ U i) → (∀ i, Continuous (g i)) →
    (∀ i j (x : M) (hi : x ∈ U i) (hj : x ∈ U j), g i ⟨x, hi⟩ = g j ⟨x, hj⟩) →
    ∃ f : M → N, Continuous f ∧ ∀ i (x : U i), f x.val = g i x

theorem main : H1 → H2 → type_of% @OMA.S_mo_483864.main := by
  classical
  rintro ⟨n, hn, M, N, mm, hm, hmchart, hmman, nt, hnt2, hncount, hnchart, hnman, hno, hlocal⟩ hglue
  refine ⟨n, hn, M, N, mm, hm, hmchart, hmman, nt, hnt2, hncount, hnchart, hnman, hno, ?_⟩
  intro ε hε
  let r := ε / 8
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨s, _, hsfin, hs⟩ := finite_cover_balls_of_compact (isCompact_univ : IsCompact (univ : Set M)) hr
  let U (i : hsfin.toFinset) : Set M := closedBall (i : M) r
  have hcover : ∀ x : M, ∃ i : hsfin.toFinset, x ∈ U i := by
    intro x
    have hx := hs (mem_univ x)
    simp only [mem_iUnion] at hx
    obtain ⟨a, has, hxa⟩ := hx
    exact ⟨⟨a, hsfin.mem_toFinset.mpr has⟩, ball_subset_closedBall hxa⟩
  obtain ⟨g, hcont, hoverlap, hsep⟩ := hlocal r hr hsfin.toFinset hcover
  obtain ⟨f, hf, heq⟩ := hglue M N _ U g (fun _ => isClosed_closedBall) hcover hcont hoverlap
  have himage (i : hsfin.toFinset) : f '' U i = range (g i) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, (heq i ⟨x, hx⟩).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, x.property, heq i x⟩
  refine ⟨f, hf, fun y => ?_⟩
  have hdiam := diam_fiber_of_separated_pieces f U (fun i => (i : M)) hr.le hcover
    (fun _ => Subset.rfl) (fun i j hij => by simpa only [himage] using hsep i j hij) y
  exact hdiam.trans_lt (by dsimp [r]; linarith)

end OMA.R_mo_483864_R1

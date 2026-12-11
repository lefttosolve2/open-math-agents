import OMAStatements.S_oeis_a379732

-- Reduction oeis-a379732.R2 of A379732: Decimal expansion of 207/208.
-- Credit: @Aranduil
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a379732_R2

open OMA.S_oeis_a379732
open Set Filter MeasureTheory Metric

set_option maxHeartbeats 800000 in
lemma solid_interior : (interior truncatedTetrahedron).Nonempty := by
  apply (convex_convexHull ℝ vertices).interior_nonempty_iff_affineSpan_eq_top.mpr
  let A := affineSpan ℝ truncatedTetrahedron
  have inc : ∀ v ∈ vertices, v ∈ A :=
    fun v hv => subset_affineSpan ℝ _ (subset_convexHull ℝ _ hv)
  let a : EuclideanSpace ℝ (Fin 3) := !₂[3,1,1]
  let b : EuclideanSpace ℝ (Fin 3) := !₂[3,-1,-1]
  let c : EuclideanSpace ℝ (Fin 3) := !₂[-3,1,-1]
  let d : EuclideanSpace ℝ (Fin 3) := !₂[-3,-1,1]
  have ha : a ∈ A := inc a (by simp [a, vertices])
  have hb : b ∈ A := inc b (by simp [b, vertices])
  have hc : c ∈ A := inc c (by simp [c, vertices])
  have hd : d ∈ A := inc d (by simp [d, vertices])
  change A = ⊤
  apply top_unique
  intro x _
  apply (AffineSubspace.vsub_right_mem_direction_iff_mem ha x).mp
  let u := (3 - x 0) / 6
  let v := (1 - x 1) / 2
  let w := (1 - x 2) / 2
  have e : x -ᵥ a = ((v+w-u)/2) • (b -ᵥ a) +
      ((u+w-v)/2) • (c -ᵥ a) + ((u+v-w)/2) • (d -ᵥ a) := by
    ext i
    fin_cases i <;> norm_num [a,b,c,d,u,v,w, vsub_eq_sub] <;> ring_nf
    rfl
  rw [e]
  exact A.direction.add_mem (A.direction.add_mem
    (A.direction.smul_mem _ (AffineSubspace.vsub_mem_direction hb ha))
    (A.direction.smul_mem _ (AffineSubspace.vsub_mem_direction hc ha)))
    (A.direction.smul_mem _ (AffineSubspace.vsub_mem_direction hd ha))

lemma local_finiteness (P : Set (Set (EuclideanSpace ℝ (Fin 3)))) (h : IsPacking P)
    (r : ℝ) : {T ∈ P | (T ∩ ball 0 r).Nonempty}.Finite := by
  obtain ⟨u,hu⟩ := solid_interior
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu)
  have hc : IsCompact truncatedTetrahedron :=
    (show vertices.Finite by simp [vertices]).isCompact_convexHull ℝ
  obtain ⟨B,_,hB⟩ := hc.isBounded.exists_pos_norm_le
  obtain ⟨q,hq,hcover⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (B + B + r)).totallyBounded ε hε
  have one (v : EuclideanSpace ℝ (Fin 3)) :
      {T ∈ P | v ∈ interior T}.Subsingleton := by
    intro S hS T hT
    by_contra e
    exact Set.disjoint_left.mp (h.2 S hS.1 T hT.1 e) hS.2 hT.2
  apply (hq.biUnion (t := fun v => {T ∈ P | v ∈ interior T}) fun v _ => (one v).finite).subset
  rintro T ⟨hT, t, ht, htr⟩
  obtain ⟨g,rfl⟩ := h.1 T hT
  obtain ⟨x,hx,rfl⟩ := ht
  have bd : dist u x ≤ B + B := by
    have := dist_triangle u 0 x
    rw [dist_zero_right, dist_zero_left] at this
    exact this.trans (add_le_add (hB u (interior_subset hu)) (hB x hx))
  have hg : g u ∈ closedBall 0 (B + B + r) := by
    apply mem_closedBall.mpr
    apply (dist_triangle (g u) (g x) 0).trans
    rw [g.isometry.dist_eq]
    exact add_le_add bd (mem_ball.mp htr).le
  obtain ⟨v,hv,hvu⟩ := Set.mem_iUnion₂.mp (hcover hg)
  have hi : ball (g u) ε ⊆ g '' truncatedTetrahedron := by
    intro y hy
    refine ⟨g.symm y, hball (mem_ball.mpr ?_), g.apply_symm_apply y⟩
    rw [← g.isometry.dist_eq, g.apply_symm_apply]
    exact mem_ball.mp hy
  exact Set.mem_iUnion₂.mpr ⟨v,hv,hT,
    mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_comm.mp hvu)) hi)⟩

/- Both estimates involve only finite packings. In the lower estimate the
   inner hole may be prescribed, while the outer radius is free. The upper
   estimate is uniform over all finite configurations, including those
   crossing the observation sphere. -/

def H1 : Prop :=
  ∀ (R ε : ℝ), 0 < ε → ∃ (S : ℝ) (Q : Set (Set (EuclideanSpace ℝ (Fin 3)))),
    R + 1 ≤ S ∧ Q.Finite ∧ IsPacking Q ∧
    (⋃₀ Q) ⊆ ball 0 S \ ball 0 R ∧
    207 / 208 - ε ≤ (volume (⋃₀ Q)).toReal /
      (volume (ball (0 : EuclideanSpace ℝ (Fin 3)) S)).toReal

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ S : ℝ, R ≤ S →
    ∀ Q : Set (Set (EuclideanSpace ℝ (Fin 3))), Q.Finite → IsPacking Q →
      (volume ((⋃₀ Q) ∩ ball 0 S)).toReal /
        (volume (ball (0 : EuclideanSpace ℝ (Fin 3)) S)).toReal ≤ 207 / 208 + ε

lemma upper (h₂ : H2) (P : Set (Set (EuclideanSpace ℝ (Fin 3)))) (h : IsPacking P) :
    upperDensity P ≤ 207 / 208 := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨R,hR⟩ := h₂ ε he
  unfold upperDensity
  refine limsup_le_of_le (isCoboundedUnder_le_of_le (x := (0 : ℝ)) _ ?_) ?_
  · intro r
    exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  · filter_upwards [eventually_ge_atTop R] with S hS
    let Q := {T ∈ P | (T ∩ ball 0 S).Nonempty}
    have hp : IsPacking Q :=
      ⟨fun T hT => h.1 T hT.1, fun T hT U hU => h.2 T hT.1 U hU.1⟩
    have eq : (⋃₀ P) ∩ ball 0 S = (⋃₀ Q) ∩ ball 0 S := by
      ext x
      constructor
      · rintro ⟨⟨T,hT,hx⟩,hs⟩
        exact ⟨⟨T,⟨hT,x,hx,hs⟩,hx⟩,hs⟩
      · rintro ⟨⟨T,hT,hx⟩,hs⟩
        exact ⟨⟨T,hT.1,hx⟩,hs⟩
    rw [eq]
    exact hR S hS Q (local_finiteness P h S) hp

lemma patch_union (Q : ℕ → Set (Set (EuclideanSpace ℝ (Fin 3)))) (r : ℕ → ℝ)
    (hr : Monotone r) (hp : ∀ n, IsPacking (Q n))
    (hs : ∀ n, (⋃₀ Q n) ⊆ ball 0 (r (n+1)) \ ball 0 (r n)) :
    IsPacking (⋃ n, Q n) := by
  have sep {i j : ℕ} (h : i < j) {S T : Set (EuclideanSpace ℝ (Fin 3))}
      (hS : S ∈ Q i) (hT : T ∈ Q j) : Disjoint (interior S) (interior T) := by
    refine Set.disjoint_left.mpr ?_
    intro x h₁ h₂
    have h₃ := (hs i (show x ∈ ⋃₀ Q i from ⟨S,hS,interior_subset h₁⟩)).1
    have h₄ := (hs j (show x ∈ ⋃₀ Q j from ⟨T,hT,interior_subset h₂⟩)).2
    exact h₄ (ball_subset_ball (hr h) h₃)
  constructor
  · intro S hS
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hS
    exact (hp i).1 S hi
  · intro S hS T hT hne
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hS
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hT
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact sep hij hi hj
    · exact (hp i).2 S hi T hj hne
    · exact (sep hji hj hi).symm

lemma lower (h₁ : H1) :
    ∃ P : Set (Set (EuclideanSpace ℝ (Fin 3))), IsPacking P ∧ 207 / 208 ≤ upperDensity P := by
  have ex (n : ℕ) (R : ℝ) := h₁ R (1 / ((n : ℝ) + 1)) (by positivity)
  choose s q step using ex
  let r : ℕ → ℝ := Nat.rec (motive := fun _ => ℝ) 0 (fun n t => s n t)
  let Q : ℕ → Set (Set (EuclideanSpace ℝ (Fin 3))) := fun n => q n (r n)
  have grow (n : ℕ) : r n + 1 ≤ r (n+1) := (step n (r n)).1
  have mono : Monotone r := monotone_nat_of_le_succ (fun n => by linarith [grow n])
  have large (n : ℕ) : (n : ℝ) ≤ r n := by
    induction n with
    | zero => change ((0 : ℕ) : ℝ) ≤ 0; simp
    | succ n ih => push_cast; linarith [grow n]
  let P := ⋃ i, Q i
  have hP : IsPacking P := patch_union Q r mono
    (fun n => (step n (r n)).2.2.1) (fun n => (step n (r n)).2.2.2.1)
  refine ⟨P,hP,?_⟩
  apply le_of_forall_lt_imp_le_of_dense
  intro b hb
  unfold upperDensity
  refine le_limsup_of_frequently_le (frequently_atTop.mpr ?_) ?_
  · intro A
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt (show 0 < (207:ℝ)/208 - b by linarith)
    obtain ⟨j,hj⟩ := exists_nat_gt A
    let n := max j k
    have hn : (j : ℝ) ≤ n := by exact_mod_cast (le_max_left j k)
    have hnk : (k : ℝ) ≤ n := by exact_mod_cast (le_max_right j k)
    refine ⟨r (n+1),by linarith [large n,grow n],?_⟩
    have hsmall : 1 / ((n:ℝ)+1) ≤ 1 / ((k:ℝ)+1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hinc : (⋃₀ Q n) ⊆ (⋃₀ P) ∩ ball 0 (r (n+1)) :=
      fun x hx => ⟨Set.sUnion_mono (Set.subset_iUnion Q n) hx, ((step n (r n)).2.2.2.1 hx).1⟩
    have hfin : volume ((⋃₀ P) ∩ ball 0 (r (n+1))) ≠ ⊤ :=
      ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
    apply le_trans (b := 207/208 - 1 / ((n:ℝ)+1)) (by linarith)
    apply le_trans (step n (r n)).2.2.2.2
    exact div_le_div_of_nonneg_right (ENNReal.toReal_mono hfin (measure_mono hinc))
      ENNReal.toReal_nonneg
  · refine isBoundedUnder_of_eventually_le (a := (1:ℝ)) (Eventually.of_forall ?_)
    intro t
    exact div_le_one_of_le₀ (ENNReal.toReal_mono measure_ball_lt_top.ne
      (measure_mono inter_subset_right)) ENNReal.toReal_nonneg

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a379732.main := by
  intro h₁ h₂
  obtain ⟨P,hP,hlo⟩ := lower h₁
  refine ⟨⟨P,hP, le_antisymm hlo (upper h₂ P hP)⟩,?_⟩
  rintro ρ ⟨Q,hQ,rfl⟩
  exact upper h₂ Q hQ

end OMA.R_oeis_a379732_R2

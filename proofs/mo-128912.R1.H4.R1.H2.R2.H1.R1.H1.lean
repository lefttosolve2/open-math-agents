import OMAReductions.R_mo_128912_R1_H4_R1_H2_R2_H1_R1


/-! Brouwer fixed points from harfe/fixed-point-theorems-lean4, revision 0684d5803ab318f7c02b0878928bc0cd0d655d9d. The five theorem files are combined under the pinned Lean 4.33.1 toolchain.

Copyright (c) 2026 harfe

Permission is hereby granted, free of charge, to any person obtaining a copy of this software and associated documentation files (the "Software"), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.

-/

/-!
The TJK planar arc and Jordan crosscut lemmas are copyright the TJK
formalization project led by Micah Warren. This file uses excerpts from
https://github.com/micah541/kaczynski-mathematical-works at revision
f1836ae5f3cafb467a3553fe0848f2494ba1978a, under the Apache 2.0 license.
Imports and section boundaries have been adapted for the standalone file.
-/

/- Module GilbertDetour -/
section
namespace OMA.S_mo_128912.Geometry

open Set Metric

theorem straight_dist_le_walk_length {s : Set Plane} {u v : vertices s}
    (w : (gilbert s).Walk u v) : dist (u : Plane) (v : Plane) ≤ (w.length : ℝ) := by
  induction w with
  | nil => simp
  | @cons a b c hab p ih =>
    have hstep : dist (a : Plane) (b : Plane) < 1 := hab.2
    have htri := dist_triangle (a : Plane) (b : Plane) (c : Plane)
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

end OMA.S_mo_128912.Geometry
end

/- Module Recentered -/
section
namespace OMA.S_mo_128912.Geometry

open Set Metric

def recenteredSites (S : Set Plane) (u : Plane) : Set Plane :=
  {x | x + u ∈ S ∧ x ≠ 0}

def unrootedGilbert (S : Set Plane) : SimpleGraph S where
  Adj x y := x ≠ y ∧ dist (x : Plane) (y : Plane) < 1
  symm := ⟨fun x y h => ⟨h.1.symm, (dist_comm (x : Plane) y) ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem translate_dist (a b u : Plane) : dist (a - u) (b - u) = dist a b := by
  simp only [dist_eq_norm]
  congr 1
  abel

end OMA.S_mo_128912.Geometry
end

/- Module OccupiedChains -/
section
namespace OMA.S_mo_128912.Geometry

open Set Metric

def openOccupied (S : Set Plane) : Set Plane := ⋃ w : S, ball (w : Plane) (1/2)

def closedOccupied (S : Set Plane) : Set Plane := ⋃ w : S, closedBall (w : Plane) (1/2)

private def regions {S : Set Plane} (D : S → Set Plane) (P : S → Prop) : Set Plane :=
  ⋃ w : {q : S // P q}, D w.val

private theorem mem_regions {S : Set Plane} {D : S → Set Plane} {P : S → Prop} {p : Plane} :
    p ∈ regions D P ↔ ∃ w : S, P w ∧ p ∈ D w := by
  simp [regions]

private theorem reachable_of_grain_cover {S K : Set Plane} (D : S → Set Plane)
    {u v : S} (hcover : K ⊆ ⋃ w : S, D w)
    (hsep : ∀ P : S → Prop,
      K ⊆ regions D P ∪ regions D (fun w => ¬ P w) →
      (K ∩ regions D P).Nonempty → (K ∩ regions D (fun w => ¬ P w)).Nonempty →
      (K ∩ (regions D P ∩ regions D (fun w => ¬ P w))).Nonempty)
    (hoverlap : ∀ r b : S, (D r ∩ D b).Nonempty → (unrootedGilbert S).Reachable r b)
    (hKu : (K ∩ D u).Nonempty) (hKv : (K ∩ D v).Nonempty) :
    (unrootedGilbert S).Reachable u v := by
  classical
  by_contra hbad
  let P (q : S) := (unrootedGilbert S).Reachable u q
  have hcov : K ⊆ regions D P ∪ regions D (fun w => ¬ P w) := by
    intro p hp
    obtain ⟨w, hw⟩ := Set.mem_iUnion.mp (hcover hp)
    by_cases h : P w
    · exact Or.inl (mem_regions.mpr ⟨w, h, hw⟩)
    · exact Or.inr (mem_regions.mpr ⟨w, h, hw⟩)
  obtain ⟨x, hx, hxu⟩ := hKu
  obtain ⟨y, hy, hyv⟩ := hKv
  obtain ⟨p, _, hpr, hpb⟩ := hsep P hcov
    ⟨x, hx, mem_regions.mpr ⟨u, .rfl, hxu⟩⟩
    ⟨y, hy, mem_regions.mpr ⟨v, hbad, hyv⟩⟩
  obtain ⟨r, hr, hgr⟩ := mem_regions.mp hpr
  obtain ⟨b, hb, hgb⟩ := mem_regions.mp hpb
  exact hb (hr.trans (hoverlap r b ⟨p, hgr, hgb⟩))

theorem reachable_of_dist_lt_one {S : Set Plane} {u v : S}
    (hd : dist (u : Plane) (v : Plane) < 1) : (unrootedGilbert S).Reachable u v := by
  by_cases he : u = v
  · subst v
    exact .rfl
  · exact (show (unrootedGilbert S).Adj u v from ⟨he, hd⟩).reachable

theorem reachable_of_open_occupied_arm {S K : Set Plane} {u v : S}
    (hK : IsPreconnected K) (hcover : K ⊆ openOccupied S)
    (hu : (K ∩ ball (u : Plane) (1/2)).Nonempty)
    (hv : (K ∩ ball (v : Plane) (1/2)).Nonempty) :
    (unrootedGilbert S).Reachable u v := by
  apply reachable_of_grain_cover (fun w : S => ball (w : Plane) (1/2)) hcover _ _ hu hv
  · intro P
    apply hK
    · exact isOpen_iUnion (fun _ => isOpen_ball)
    · exact isOpen_iUnion (fun _ => isOpen_ball)
  · intro r b
    rintro ⟨z, hr, hb⟩
    apply reachable_of_dist_lt_one
    change dist z (r : Plane) < 1/2 at hr
    change dist z (b : Plane) < 1/2 at hb
    have ht := dist_triangle (r : Plane) z (b : Plane)
    rw [dist_comm (r : Plane) z] at ht
    linarith

theorem reachable_of_closed_occupied_arm {S K : Set Plane} {u v : S}
    (hfinite : S.Finite) (hnotangent : ∀ a b : S, dist (a : Plane) (b : Plane) ≠ 1)
    (hK : IsPreconnected K) (hcover : K ⊆ closedOccupied S)
    (hu : (K ∩ closedBall (u : Plane) (1/2)).Nonempty)
    (hv : (K ∩ closedBall (v : Plane) (1/2)).Nonempty) :
    (unrootedGilbert S).Reachable u v := by
  classical
  let := hfinite.fintype
  apply reachable_of_grain_cover (fun w : S => closedBall (w : Plane) (1/2)) hcover _ _ hu hv
  · intro P
    apply (isPreconnected_closed_iff.mp hK)
    · exact isClosed_iUnion_of_finite (fun _ => isClosed_closedBall)
    · exact isClosed_iUnion_of_finite (fun _ => isClosed_closedBall)
  · intro r b
    rintro ⟨z, hr, hb⟩
    apply reachable_of_dist_lt_one
    apply lt_of_le_of_ne _ (hnotangent r b)
    change dist z (r : Plane) ≤ 1/2 at hr
    change dist z (b : Plane) ≤ 1/2 at hb
    have ht := dist_triangle (r : Plane) z (b : Plane)
    rw [dist_comm (r : Plane) z] at ht
    linarith

theorem joinedIn_openOccupied_of_reachable {S : Set Plane} {u v : S}
    (h : (unrootedGilbert S).Reachable u v) :
    JoinedIn (openOccupied S) (u : Plane) (v : Plane) := by
  have hrad : (0 : ℝ) < 1/2 := by norm_num
  have hsub (q : S) : ball (q : Plane) (1/2) ⊆ openOccupied S :=
    subset_iUnion (fun w : S => ball (w : Plane) (1/2)) q
  obtain ⟨w⟩ := h
  induction w with
  | @nil a =>
    exact JoinedIn.refl (hsub a (mem_ball_self hrad))
  | @cons a b c hab walk ih =>
    have ha : dist (midpoint ℝ (a : Plane) (b : Plane)) (a : Plane) < 1/2 := by
      rw [dist_midpoint_left, Real.norm_two]
      linarith [hab.2]
    have hb : dist (midpoint ℝ (a : Plane) (b : Plane)) (b : Plane) < 1/2 := by
      rw [dist_midpoint_right, Real.norm_two]
      linarith [hab.2]
    have h1 := JoinedIn.of_segment_subset <|
      (convex_ball (a : Plane) (1/2)).segment_subset (mem_ball_self hrad) ha
    have h2 := JoinedIn.of_segment_subset <|
      (convex_ball (b : Plane) (1/2)).segment_subset hb (mem_ball_self hrad)
    exact ((h1.mono (hsub a)).trans (h2.mono (hsub b))).trans ih

end OMA.S_mo_128912.Geometry
end

/- Module HopMeasurability -/
section
namespace OMA.S_mo_128912

open MeasureTheory

open scoped ENNReal NNReal unitInterval

abbrev VertexLabel := Option (Cell × ℕ)

noncomputable def labelPoint : VertexLabel → Sample → Plane
  | none, _ => 0
  | some (z, j), ω => if j < (ω z).1 then position z ((ω z).2 j) else 0

lemma measurable_position (z : Cell) : Measurable (position z) := by
  apply (WithLp.measurable_toLp 2 _).comp
  apply measurable_pi_lambda
  intro i
  fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop

lemma measurable_labelPoint (i : VertexLabel) : Measurable (labelPoint i) := by
  rcases i with _ | ⟨z,j⟩
  · exact measurable_const
  · change Measurable (fun ω : Sample => if j < (ω z).1 then position z ((ω z).2 j) else 0)
    apply Measurable.ite
    · exact measurableSet_lt measurable_const ((measurable_pi_apply z).fst)
    · exact (measurable_position z).comp ((measurable_pi_apply j).comp (measurable_pi_apply z).snd)
    · exact measurable_const

lemma labelPoint_mem (i : VertexLabel) (ω : Sample) : labelPoint i ω ∈ vertices (sites ω) := by
  rcases i with _ | ⟨z,j⟩
  · exact Set.mem_insert _ _
  · by_cases h : j < (ω z).1
    · exact Set.mem_insert_of_mem _ ⟨z, j, h, by simp [labelPoint, h]⟩
    · simp [labelPoint, h, vertices]

lemma exists_labelPoint_iff (ω : Sample) (x : Plane) :
    (∃ i, labelPoint i ω = x) ↔ x ∈ vertices (sites ω) := by
  constructor
  · rintro ⟨i, rfl⟩
    exact labelPoint_mem i ω
  · rintro (rfl | ⟨z,j,h,rfl⟩)
    · exact ⟨none, rfl⟩
    · exact ⟨some (z,j), by simp [labelPoint, h]⟩

private lemma edist_le_succ_iff_step {V : Type*} (G : SimpleGraph V) (u v : V) (n : ℕ) :
    G.edist u v ≤ ((n + 1 : ℕ) : ℕ∞) ↔
      ∃ z, (G.Adj u z ∨ u = z) ∧ G.edist z v ≤ (n : ℕ∞) := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top _) h)
    have hl : p.length ≤ n + 1 := by
      exact_mod_cast (show (p.length : ℕ∞) ≤ ↑(n + 1) from hp.trans_le h)
    cases p with
    | nil => exact ⟨_, Or.inr rfl, by simp⟩
    | @cons u z v huz p =>
      refine ⟨z, Or.inl huz, p.edist_le.trans ?_⟩
      exact_mod_cast (show p.length ≤ n by simpa using hl)
  · rintro ⟨z, h, hz⟩
    calc
      G.edist u v ≤ G.edist u z + G.edist z v := G.edist_triangle
      _ ≤ 1 + (n : ℕ∞) := add_le_add (SimpleGraph.edist_le_one_iff_adj_or_eq.mpr h) hz
      _ = ↑(n + 1) := by simp [add_comm]

def labelReach (ω : Sample) : ℕ → VertexLabel → Prop
  | 0, i => labelPoint i ω = 0
  | n + 1, i => ∃ j, dist (labelPoint i ω) (labelPoint j ω) < 1 ∧ labelReach ω n j

lemma measurableSet_labelReach (n : ℕ) (i : VertexLabel) :
    MeasurableSet {ω | labelReach ω n i} := by
  induction n generalizing i with
  | zero => exact measurableSet_eq_fun (measurable_labelPoint i) measurable_const
  | succ n ih =>
    change MeasurableSet {ω | ∃ j, dist (labelPoint i ω) (labelPoint j ω) < 1 ∧ labelReach ω n j}
    rw [Set.ofPred_exists]
    exact .iUnion fun j => (measurableSet_lt ((measurable_labelPoint i).dist (measurable_labelPoint j))
      measurable_const).inter (ih j)

noncomputable def labelVertex (ω : Sample) (i : VertexLabel) : vertices (sites ω) :=
  ⟨labelPoint i ω, labelPoint_mem i ω⟩

lemma labelReach_iff_edist (ω : Sample) (n : ℕ) (i : VertexLabel) :
    labelReach ω n i ↔ (gilbert (sites ω)).edist (labelVertex ω i) (labelVertex ω none) ≤ ↑n := by
  induction n generalizing i with
  | zero => simp [labelReach, labelVertex, labelPoint, Subtype.ext_iff]
  | succ n ih =>
    rw [edist_le_succ_iff_step]
    constructor
    · rintro ⟨j, hd, hj⟩
      refine ⟨labelVertex ω j, ?_, (ih j).mp hj⟩
      by_cases he : labelVertex ω i = labelVertex ω j
      · exact Or.inr he
      · exact Or.inl ⟨he, hd⟩
    · rintro ⟨z, hz, hd⟩
      obtain ⟨j, hj⟩ := (exists_labelPoint_iff ω z.val).mpr z.property
      have he : labelVertex ω j = z := Subtype.ext hj
      refine ⟨j, ?_, (ih j).mpr (he ▸ hd)⟩
      rcases hz with h | h
      · simpa only [hj] using (show dist (labelPoint i ω) z.val < 1 from h.2)
      · have huv : labelPoint i ω = labelPoint j ω := congrArg Subtype.val (h.trans he.symm)
        simp [huv]

lemma hops_le_iff_labelReach (ω : Sample) (y : Plane) (n : ℕ) :
    hops (sites ω) y ≤ ↑n ↔ ∃ i, labelPoint i ω = y ∧ labelReach ω n i := by
  classical
  by_cases hy : y ∈ vertices (sites ω)
  · obtain ⟨i, rfl⟩ := (exists_labelPoint_iff ω y).mpr hy
    rw [hops, dif_pos hy, SimpleGraph.edist_comm]
    change (gilbert (sites ω)).edist (labelVertex ω i) (labelVertex ω none) ≤ ↑n ↔ _
    constructor
    · exact fun h => ⟨i, rfl, (labelReach_iff_edist ω n i).mpr h⟩
    · rintro ⟨j, hj, hh⟩
      have he : labelVertex ω j = labelVertex ω i := Subtype.ext hj
      simpa only [← he] using (labelReach_iff_edist ω n j).mp hh
  · rw [hops, dif_neg hy]
    constructor
    · simp
    · rintro ⟨i, hi, _⟩
      exact (hy ((exists_labelPoint_iff ω y).mp ⟨i, hi⟩)).elim

lemma measurableSet_hops_le (y : Sample → Plane) (hy : Measurable y) (n : ℕ) :
    MeasurableSet {ω | hops (sites ω) (y ω) ≤ ↑n} := by
  simp only [hops_le_iff_labelReach, Set.ofPred_exists]
  exact .iUnion fun i => (measurableSet_eq_fun (measurable_labelPoint i) hy).inter
    (measurableSet_labelReach n i)

private lemma enat_eq_succ_iff (d : ℕ∞) (n : ℕ) :
    d = ↑(n + 1) ↔ d ≤ ↑(n + 1) ∧ ¬ d ≤ ↑n := by
  have hs : d < ↑(n + 1) ↔ d ≤ ↑n := by
    simpa only [Nat.cast_add, Nat.cast_one] using (ENat.lt_natCast_add_one_iff (m := d) (n := n))
  rw [le_antisymm_iff, ← hs, not_lt]

theorem measurable_hops (y : Sample → Plane) (hy : Measurable y) :
    Measurable (fun ω => hops (sites ω) (y ω)) := by
  apply ENat.measurable_iff.mpr
  intro n
  change MeasurableSet {ω | hops (sites ω) (y ω) = ↑n}
  cases n with
  | zero => simpa using measurableSet_hops_le y hy 0
  | succ n =>
    simp only [enat_eq_succ_iff]
    exact (measurableSet_hops_le y hy (n+1)).diff (measurableSet_hops_le y hy n)

theorem measurableSet_hops_ne_top (y : Sample → Plane) (hy : Measurable y) :
    MeasurableSet {ω | hops (sites ω) (y ω) ≠ ⊤} :=
  (measurableSet_eq_fun (measurable_hops y hy) measurable_const).compl

theorem measurableSet_connectionEvent (choose : Set Plane → Plane)
    (hc : Measurable (fun ω => choose (sites ω))) : MeasurableSet (connectionEvent choose) :=
  measurableSet_hops_ne_top _ hc

theorem mem_percolationEvent_iff_labels (ω : Sample) :
    ω ∈ percolationEvent ↔ ∀ F : Finset VertexLabel, ∃ i,
      hops (sites ω) (labelPoint i ω) ≠ ⊤ ∧ ∀ j ∈ F, labelPoint i ω ≠ labelPoint j ω := by
  classical
  let f (i : VertexLabel) := labelPoint i ω
  let C : Set Plane := {x | hops (sites ω) x ≠ ⊤}
  change C.Infinite ↔ ∀ F : Finset VertexLabel, ∃ i, f i ∈ C ∧ ∀ j ∈ F, f i ≠ f j
  have hsub : C ⊆ f '' Set.univ := by
    intro x hx
    have hv : x ∈ vertices (sites ω) := by
      by_contra hn
      exact hx (by simp [hops, hn])
    obtain ⟨i, hi⟩ := (exists_labelPoint_iff ω x).mpr hv
    exact ⟨i, Set.mem_univ _, hi⟩
  constructor
  · intro h F
    obtain ⟨x,hx,hF⟩ := h.exists_notMem_finset (F.image f)
    obtain ⟨i,-,rfl⟩ := hsub hx
    exact ⟨i, hx, fun j hj he => hF (Finset.mem_image.mpr ⟨j, hj, he.symm⟩)⟩
  · intro h hfin
    obtain ⟨t, -, ht, hcov⟩ := hfin.exists_subset_finite_image_eq hsub
    obtain ⟨i, hi, hneq⟩ := h ht.toFinset
    have hmem : f i ∈ f '' t := by rw [hcov]; exact hi
    obtain ⟨j, hj, he⟩ := hmem
    exact hneq j (ht.mem_toFinset.mpr hj) he.symm

theorem measurableSet_percolationEvent : MeasurableSet percolationEvent := by
  change MeasurableSet {ω | ω ∈ percolationEvent}
  simp only [mem_percolationEvent_iff_labels, Set.ofPred_forall, Set.ofPred_exists]
  refine .iInter fun F => .iUnion fun i => (measurableSet_hops_ne_top _ (measurable_labelPoint i)).inter ?_
  change MeasurableSet {ω | ∀ j ∈ F, labelPoint i ω ≠ labelPoint j ω}
  rw [Set.ofPred_forall]
  refine .iInter fun j => ?_
  by_cases hj : j ∈ F
  · simp only [hj, true_implies]
    exact (measurableSet_eq_fun (measurable_labelPoint i) (measurable_labelPoint j)).compl
  · simp [hj]

end OMA.S_mo_128912
end

/- Module WindowRoutes -/
section
namespace OMA.S_mo_128912.Geometry

open MeasureTheory Set Metric SimpleGraph

abbrev SiteIndex := Cell × ℕ

def siteAt (i : SiteIndex) (ω : Sample) := position i.1 ((ω i.1).2 i.2)

def present (i : SiteIndex) (ω : Sample) : Prop := i.2 < (ω i.1).1

theorem measurable_siteAt (i : SiteIndex) : Measurable (siteAt i) :=
  (measurable_position i.1).comp ((measurable_pi_apply i.2).comp (measurable_pi_apply i.1).snd)

theorem measurable_present (i : SiteIndex) : MeasurableSet {ω | present i ω} :=
  measurableSet_lt measurable_const (measurable_pi_apply i.1).fst

theorem mem_site_iff (ω : Sample) (x : Plane) : x ∈ sites ω ↔ ∃ i : SiteIndex, present i ω ∧ siteAt i ω = x := by
  constructor
  · rintro ⟨z,j,hj,rfl⟩
    exact ⟨(z,j),hj,rfl⟩
  · rintro ⟨⟨z,j⟩,hj,rfl⟩
    exact ⟨z,j,hj,rfl⟩

end OMA.S_mo_128912.Geometry
end

/- Module DelaunayMeasurability -/
section
namespace OMA.S_mo_128912

open MeasureTheory Filter TopologicalSpace

open scoped Topology InnerProductSpace unitInterval

private lemma cell_coord_bounds {N k : ℤ} (a : unitInterval)
    (h : |(k : ℝ) + a| ≤ (N : ℝ)) : -N - 1 ≤ k ∧ k ≤ N := by
  obtain ⟨h1,h2⟩ := abs_le.mp h
  constructor
  · exact_mod_cast (show -(N : ℝ) - 1 ≤ (k : ℝ) by linarith [a.2.2])
  · exact_mod_cast (show (k : ℝ) ≤ (N : ℝ) by linarith [a.2.1])

theorem finite_sites_inter_closedBall_zero (ω : Sample) (R : ℝ) :
    (sites ω ∩ Metric.closedBall 0 R).Finite := by
  classical
  obtain ⟨N, hN⟩ := exists_int_ge R
  let coordRange := Finset.Icc (-N-1) N
  let cells := coordRange.product coordRange
  let F : Finset Plane := cells.biUnion fun z =>
    (Finset.range (ω z).1).image (fun j => position z ((ω z).2 j))
  refine F.finite_toSet.subset ?_
  rintro x ⟨⟨z,j,hj,rfl⟩, hR⟩
  have hx : ‖position z ((ω z).2 j)‖ ≤ (N : ℝ) := by
    exact (show ‖position z ((ω z).2 j)‖ ≤ R by simpa [Metric.mem_closedBall] using hR).trans hN
  have h0 := (PiLp.norm_apply_le (position z ((ω z).2 j)) (0 : Fin 2)).trans hx
  have h1 := (PiLp.norm_apply_le (position z ((ω z).2 j)) (1 : Fin 2)).trans hx
  have hI0 : z.1 ∈ coordRange := Finset.mem_Icc.mpr (cell_coord_bounds ((ω z).2 j).1
    (by simpa [position, Real.norm_eq_abs] using h0))
  have hI1 : z.2 ∈ coordRange := Finset.mem_Icc.mpr (cell_coord_bounds ((ω z).2 j).2
    (by simpa [position, Real.norm_eq_abs] using h1))
  exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_product.mpr ⟨hI0,hI1⟩,
    Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩⟩

theorem finite_sites_inter_closedBall (ω : Sample) (c : Plane) (R : ℝ) :
    (sites ω ∩ Metric.closedBall c R).Finite := by
  refine (finite_sites_inter_closedBall_zero ω (R + dist c 0)).subset ?_
  rintro x ⟨hx, hc⟩
  exact ⟨hx, (dist_triangle x c 0).trans (add_le_add (Metric.mem_closedBall.mp hc) le_rfl)⟩

end OMA.S_mo_128912
end

/- Module TJK.Defs -/
section
open Set Filter Topology

namespace TJK

universe u v

section Sets

variable {X : Type u} [TopologicalSpace X]

end Sets

section Functions

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

end Functions

section Arcs

variable {E : Type u} [TopologicalSpace E] {Y : Type v} [TopologicalSpace Y]

def IsArc (γ : Set E) (a b : E) : Prop :=
  ∃ p : Path a b, Function.Injective p ∧ range p = γ

def IsArcAt (Ω : Set E) (x : E) (γ : Set E) : Prop :=
  ∃ b, IsArc γ x b ∧ γ \ {x} ⊆ Ω

end Arcs

abbrev disc : Set ℂ := Metric.ball 0 1

abbrev circle : Set ℂ := Metric.sphere 0 1

end TJK
end

/- Module TJK.Plane.Arc -/
section
namespace TJK

open _root_.Set Filter Topology Function unitInterval

namespace ArcAux

variable {X : Type*} [TopologicalSpace X] [T2Space X]

omit [T2Space X] in
theorem exists_injective_path_of_monotone (f : I → X) (hf : Continuous f) (h : I → ℝ)
    (hh : Continuous h) (hmono : Monotone h) (hfh : ∀ x y, h x = h y ↔ f x = f y)
    (h01 : f 0 ≠ f 1) :
    ∃ q : Path (f 0) (f 1), Injective q ∧ range q ⊆ range f := by
  have hlt : h 0 < h 1 :=
    lt_of_le_of_ne (hmono (zero_le_one)) fun e => h01 ((hfh 0 1).1 e)
  set c := h 1 - h 0 with hc
  have hcpos : 0 < c := sub_pos.2 hlt
  have hmem : ∀ t, (h t - h 0) / c ∈ Icc (0 : ℝ) 1 := by
    intro t
    have h0t := hmono (show (0 : I) ≤ t from unitInterval.nonneg')
    have ht1 := hmono (show t ≤ (1 : I) from unitInterval.le_one')
    constructor
    · exact div_nonneg (sub_nonneg.2 h0t) hcpos.le
    · rw [div_le_one hcpos]; linarith
  let k : I → I := fun t => ⟨(h t - h 0) / c, hmem t⟩
  have hk : Continuous k :=
    Continuous.subtype_mk ((hh.sub continuous_const).div_const c) _
  have hks : Surjective k := by
    intro τ
    have hτ : (τ : ℝ) * c + h 0 ∈ Icc (h 0) (h 1) := by
      have h1 := τ.2.1
      have h2 := τ.2.2
      constructor <;> nlinarith
    obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 hh hτ
    refine ⟨t, Subtype.ext ?_⟩
    simp only [k, ht]
    field_simp
    ring
  have hkq : IsQuotientMap k := hk.isClosedMap.isQuotientMap hk hks
  have hkeq : ∀ s t, k s = k t ↔ f s = f t := by
    intro s t
    rw [← hfh, Subtype.ext_iff]
    simp only [k]
    rw [div_left_inj' hcpos.ne', sub_left_inj]
  let sec := surjInv hks
  let q : I → X := fun τ => f (sec τ)
  have hqk : q ∘ k = f := funext fun t => (hkeq _ _).1 (surjInv_eq hks (k t))
  have hq : Continuous q := hkq.continuous_iff.2 (hqk ▸ hf)
  have hk0 : k 0 = 0 := Subtype.ext (by simp [k])
  have hk1 : k 1 = 1 := Subtype.ext (by simp only [k]; exact div_self hcpos.ne')
  have hq0 : q 0 = f 0 := by
    calc q 0 = q (k 0) := by rw [hk0]
      _ = f 0 := congrFun hqk 0
  have hq1 : q 1 = f 1 := by
    calc q 1 = q (k 1) := by rw [hk1]
      _ = f 1 := congrFun hqk 1
  refine ⟨⟨⟨q, hq⟩, hq0, hq1⟩, ?_, ?_⟩
  · intro τ τ' e
    have := (hkeq _ _).2 e
    rwa [surjInv_eq hks, surjInv_eq hks] at this
  · rintro _ ⟨τ, rfl⟩
    exact ⟨sec τ, rfl⟩

theorem exists_sep (f : I → X) (hf : Continuous f)
    (hconv : ∀ x w y : I, x ≤ w → w ≤ y → f x = f y → f w = f x) (p p' : ℝ) :
    ∃ φ : I → ℝ, Continuous φ ∧ Monotone φ ∧ (∀ t, φ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ x y, f x = f y → φ x = φ y) ∧
      (Disjoint (f '' {s | (s : ℝ) ≤ p}) (f '' {s | p' ≤ (s : ℝ)}) →
        (∀ t : I, (t : ℝ) ≤ p → φ t = 0) ∧ (∀ t : I, p' ≤ (t : ℝ) → φ t = 1)) := by
  by_cases hd : Disjoint (f '' {s | (s : ℝ) ≤ p}) (f '' {s | p' ≤ (s : ℝ)})
  swap
  · exact ⟨fun _ => 0, continuous_const, monotone_const, fun _ => ⟨le_rfl, zero_le_one⟩,
      fun _ _ _ => rfl, fun h => absurd h hd⟩
  have : CompactSpace (range f) := isCompact_iff_compactSpace.mp (isCompact_range hf)
  let F : I → range f := rangeFactorization f
  have hF : Continuous F := hf.subtype_mk _
  have hK : IsClosed (F '' {s | (s : ℝ) ≤ p}) :=
    ((isClosed_le continuous_subtype_val continuous_const).isCompact.image hF).isClosed
  have hL : IsClosed (F '' {s | p' ≤ (s : ℝ)}) :=
    ((isClosed_le continuous_const continuous_subtype_val).isCompact.image hF).isClosed
  have hKL : Disjoint (F '' {s | (s : ℝ) ≤ p}) (F '' {s | p' ≤ (s : ℝ)}) := by
    rw [_root_.Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨s', hs', he⟩
    exact _root_.Set.disjoint_left.1 hd ⟨s, hs, rfl⟩ ⟨s', hs', congrArg Subtype.val he⟩
  obtain ⟨u, hu0, hu1, hu⟩ := exists_continuous_zero_one_of_isClosed hK hL hKL
  let w : I → ℝ := fun s => u (F s)
  have hw : Continuous w := u.continuous.comp hF
  have hwf : ∀ s s', f s = f s' → w s = w s' := fun s s' e => by
    simp only [w]; congr 1; exact Subtype.ext e
  have hw01 : ∀ s, w s ∈ Icc (0 : ℝ) 1 := fun s => hu _
  let φ : I → ℝ := fun t => sSup ((fun s => w (min s t)) '' univ)
  have hbdd : ∀ t, BddAbove ((fun s => w (min s t)) '' univ) := fun t =>
    ⟨1, by rintro _ ⟨s, -, rfl⟩; exact (hw01 _).2⟩
  have hle : ∀ t s, w (min s t) ≤ φ t := fun t s => le_csSup (hbdd t) ⟨s, trivial, rfl⟩
  have hge : ∀ t c, (∀ s, w (min s t) ≤ c) → φ t ≤ c := fun t c hc =>
    csSup_le (image_nonempty.2 univ_nonempty) (by rintro _ ⟨s, -, rfl⟩; exact hc s)
  have hwt : ∀ t, w t ≤ φ t := fun t => by simpa using hle t t
  have hmono : Monotone φ := fun t t' htt' => hge t _ fun s => by
    have := hle t' (min s t)
    rwa [min_assoc, min_eq_left htt'] at this
  refine ⟨φ, ?_, hmono, ?_, ?_, ?_⟩
  · have := isCompact_univ.continuous_sSup (f := fun t s => w (min s t))
      (hw.comp (continuous_min.comp continuous_swap))
    exact this
  · intro t
    exact ⟨(hw01 t).1.trans (hwt t), hge t 1 fun s => (hw01 _).2⟩
  · have key : ∀ x y, x ≤ y → f x = f y → φ y ≤ φ x := by
      intro x y hxy e
      refine hge y _ fun s => ?_
      rcases le_total s x with hsx | hxs
      · rw [min_eq_left (hsx.trans hxy)]
        have := hle x s
        rwa [min_eq_left hsx] at this
      · have : f (min s y) = f x := hconv x (min s y) y (le_min hxs hxy) (min_le_right _ _) e
        rw [hwf _ _ this]
        exact hwt x
    intro x y e
    rcases le_total x y with h | h
    · exact le_antisymm (hmono h) (key x y h e)
    · exact le_antisymm (key y x h e.symm) (hmono h)
  · intro _
    refine ⟨fun t ht => le_antisymm (hge t 0 fun s => ?_) ((hw01 t).1.trans (hwt t)),
      fun t ht => le_antisymm (hge t 1 fun s => (hw01 _).2) ?_⟩
    · have hst : ((min s t : I) : ℝ) ≤ p := le_trans (min_le_right s t) ht
      have : w (min s t) = 0 := by simpa using hu0 ⟨min s t, hst, rfl⟩
      exact this.le
    · have : w t = 1 := by simpa using hu1 ⟨t, ht, rfl⟩
      rw [← this]
      exact hwt t

theorem exists_separating_monotone (f : I → X) (hf : Continuous f)
    (hconv : ∀ x w y : I, x ≤ w → w ≤ y → f x = f y → f w = f x) :
    ∃ h : I → ℝ, Continuous h ∧ Monotone h ∧ ∀ x y, h x = h y ↔ f x = f y := by
  choose Φ hΦc hΦm hΦ01 hΦf hΦs using
    fun pq : ℚ × ℚ => exists_sep f hf hconv (pq.1 : ℝ) (pq.2 : ℝ)
  obtain ⟨e, he⟩ := exists_surjective_nat (ℚ × ℚ)
  let h : I → ℝ := fun t => ∑' n : ℕ, (1 / 2 : ℝ) ^ n * Φ (e n) t
  have hterm : ∀ n t, 0 ≤ (1 / 2 : ℝ) ^ n * Φ (e n) t ∧ (1 / 2 : ℝ) ^ n * Φ (e n) t ≤ (1 / 2) ^ n :=
    fun n t => ⟨mul_nonneg (by positivity) (hΦ01 _ t).1,
      mul_le_of_le_one_right (by positivity) (hΦ01 _ t).2⟩
  have hsum : ∀ t, Summable fun n => (1 / 2 : ℝ) ^ n * Φ (e n) t := fun t =>
    summable_geometric_two.of_nonneg_of_le (fun n => (hterm n t).1) (fun n => (hterm n t).2)
  have main : ∀ x y : I, x < y → f x ≠ f y → h x < h y := by
    intro x y hxy hne
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hne
    obtain ⟨ε₁, hε₁, hU'⟩ := Metric.isOpen_iff.1 (hU.preimage hf) x hxU
    obtain ⟨ε₂, hε₂, hV'⟩ := Metric.isOpen_iff.1 (hV.preimage hf) y hyV
    have hxy' : (x : ℝ) < y := hxy
    set η := min (min ε₁ ε₂) (((y : ℝ) - x) / 2) with hη
    have hηpos : 0 < η := lt_min (lt_min hε₁ hε₂) (by linarith)
    have hη1 : η ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hη2 : η ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
    have hη3 : η ≤ ((y : ℝ) - x) / 2 := min_le_right _ _
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show (x : ℝ) < x + η by linarith)
    obtain ⟨p', hp'1, hp'2⟩ := exists_rat_btwn (show (y : ℝ) - η < y by linarith)
    have hx0 := x.2.1
    have hy1 := y.2.2
    let P : I := ⟨p, by linarith, by linarith⟩
    let P' : I := ⟨p', by linarith, by linarith⟩
    have hPU : f P ∈ U := hU' (by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      constructor <;> simp only [P] <;> linarith)
    have hP'V : f P' ∈ V := hV' (by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      constructor <;> simp only [P'] <;> linarith)
    have hdisj : Disjoint (f '' {s | (s : ℝ) ≤ (p : ℝ)}) (f '' {s | ((p' : ℚ) : ℝ) ≤ (s : ℝ)}) := by
      rw [_root_.Set.disjoint_left]
      rintro _ ⟨s, hs, rfl⟩ ⟨s', hs', he⟩
      have h1 : f P = f s := hconv s P s' hs (show (P : ℝ) ≤ s' by
        simp only [P] at *; simp only [mem_ofPred_eq] at hs'; linarith) he.symm
      have h2 : f P' = f s := hconv s P' s' (show (s : ℝ) ≤ P' by
        simp only [P'] at *; simp only [mem_ofPred_eq] at hs; linarith) hs' he.symm
      exact _root_.Set.disjoint_left.1 hUV hPU (by rw [h1, ← h2]; exact hP'V)
    obtain ⟨n, hen⟩ := he (p, p')
    have hx : Φ (e n) x = 0 := by
      rw [hen]; exact (hΦs (p, p') hdisj).1 x (by simp only; linarith)
    have hy : Φ (e n) y = 1 := by
      rw [hen]; exact (hΦs (p, p') hdisj).2 y (by simp only; linarith)
    refine Summable.tsum_lt_tsum (i := n) (fun m => ?_) ?_ (hsum x) (hsum y)
    · exact mul_le_mul_of_nonneg_left (hΦm _ hxy.le) (by positivity)
    · rw [hx, hy, mul_zero, mul_one]
      positivity
  refine ⟨h, ?_, ?_, ?_⟩
  · refine continuous_tsum (fun n => continuous_const.mul (hΦc _)) summable_geometric_two
      fun n t => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hterm n t).1]
    exact (hterm n t).2
  · intro x y hxy
    exact Summable.tsum_le_tsum
      (fun n => mul_le_mul_of_nonneg_left (hΦm _ hxy) (by positivity)) (hsum x) (hsum y)
  · intro x y
    constructor
    · intro hxy
      by_contra hne
      rcases lt_trichotomy x y with hl | rfl | hl
      · exact (main x y hl hne).ne hxy
      · exact hne rfl
      · exact (main y x hl (Ne.symm hne)).ne hxy.symm
    · intro hxy
      exact tsum_congr fun n => by rw [hΦf _ x y hxy]

def Admissible (g : ℝ → X) (S : Set ℝ) : Prop :=
  IsClosed S ∧ S ⊆ Icc 0 1 ∧ (0 : ℝ) ∈ S ∧ (1 : ℝ) ∈ S ∧
    ∀ x ∈ S, ∀ y ∈ S, x < y → (∀ z ∈ S, z ≤ x ∨ y ≤ z) → g x = g y

omit [TopologicalSpace X] [T2Space X] in
theorem admissible_Icc (g : ℝ → X) : Admissible g (Icc 0 1) := by
  refine ⟨isClosed_Icc, subset_rfl, ⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩, ?_⟩
  intro x hx y hy hxy hgap
  rcases hgap ((x + y) / 2) ⟨by linarith [hx.1], by linarith [hy.2]⟩ with h | h <;>
    linarith

theorem admissible_sInter (g : ℝ → X) (hg : Continuous g) (c : Set (Set ℝ))
    (hc : c ⊆ {S | Admissible g S}) (hch : IsChain (· ⊆ ·) c) (hne : c.Nonempty) :
    Admissible g (⋂₀ c) := by
  obtain ⟨S₀, hS₀⟩ := hne
  refine ⟨isClosed_sInter fun S hS => (hc hS).1, (sInter_subset_of_mem hS₀).trans (hc hS₀).2.1,
    mem_sInter.2 fun S hS => (hc hS).2.2.1, mem_sInter.2 fun S hS => (hc hS).2.2.2.1, ?_⟩
  intro x hx y hy hxy hgap
  by_contra hne
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hne
  obtain ⟨ε₁, hε₁, hU'⟩ := Metric.isOpen_iff.1 (hU.preimage hg) x hxU
  obtain ⟨ε₂, hε₂, hV'⟩ := Metric.isOpen_iff.1 (hV.preimage hg) y hyV
  set ε := min (min ε₁ ε₂) ((y - x) / 2) with hε
  have hεpos : 0 < ε := lt_min (lt_min hε₁ hε₂) (by linarith)
  have hε1 : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε ≤ (y - x) / 2 := min_le_right _ _

  have : Nonempty c := ⟨⟨S₀, hS₀⟩⟩
  obtain ⟨⟨S, hSc⟩, hSK⟩ :=
    (isCompact_Icc (a := x + ε / 2) (b := y - ε / 2)).elim_directed_family_closed
    (fun i : c => (i : Set ℝ)) (fun i => (hc i.2).1)
    (by
      ext z
      simp only [mem_inter_iff, mem_iInter, mem_empty_iff_false, iff_false, not_and]
      intro hz hzc
      have : z ∈ ⋂₀ c := mem_sInter.2 fun S hS => hzc ⟨S, hS⟩
      rcases hgap z this with h | h <;> linarith [hz.1, hz.2])
    (by
      intro i j
      rcases hch.total i.2 j.2 with h | h
      · exact ⟨i, le_rfl, h⟩
      · exact ⟨j, h, le_rfl⟩)
  have hS := hc hSc
  have hxS : x ∈ S := mem_sInter.1 hx S hSc
  have hyS : y ∈ S := mem_sInter.1 hy S hSc
  set m := (x + y) / 2 with hmdef
  set α := sSup (S ∩ Icc x m)
  set β := sInf (S ∩ Icc m y)
  have hbα : BddAbove (S ∩ Icc x m) := bddAbove_Icc.mono inter_subset_right
  have hbβ : BddBelow (S ∩ Icc m y) := bddBelow_Icc.mono inter_subset_right
  have hα : α ∈ S ∩ Icc x m := (hS.1.inter isClosed_Icc).csSup_mem
    ⟨x, hxS, le_rfl, by linarith⟩ hbα
  have hβ : β ∈ S ∩ Icc m y := (hS.1.inter isClosed_Icc).csInf_mem
    ⟨y, hyS, by linarith, le_rfl⟩ hbβ
  have hgα : g α = g β := by
    rcases eq_or_lt_of_le (hα.2.2.trans hβ.2.1) with h | h
    · rw [h]
    · refine hS.2.2.2.2 α hα.1 β hβ.1 h fun z hz => ?_
      rcases le_total z m with hzm | hzm
      · left
        rcases lt_or_ge z x with hzx | hzx
        · exact hzx.le.trans hα.2.1
        · exact le_csSup hbα ⟨hz, hzx, hzm⟩
      · right
        rcases le_or_gt z y with hzy | hzy
        · exact csInf_le hbβ ⟨hz, hzm, hzy⟩
        · exact hβ.2.2.trans hzy.le
  have hαlt : α < x + ε / 2 := by
    by_contra h
    push Not at h
    have : α ∈ Icc (x + ε / 2) (y - ε / 2) ∩ S := ⟨⟨h, by linarith [hα.2.2]⟩, hα.1⟩
    rw [hSK] at this
    exact this
  have hβgt : y - ε / 2 < β := by
    by_contra h
    push Not at h
    have : β ∈ Icc (x + ε / 2) (y - ε / 2) ∩ S := ⟨⟨by linarith [hβ.2.1], h⟩, hβ.1⟩
    rw [hSK] at this
    exact this
  have hαU : g α ∈ U := hU' (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hα.2.1])
  have hβV : g β ∈ V := hV' (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hβ.2.2])
  exact _root_.Set.disjoint_left.1 hUV hαU (hgα ▸ hβV)

theorem exists_minimal_admissible (g : ℝ → X) (hg : Continuous g) :
    ∃ m, Admissible g m ∧ ∀ S, Admissible g S → S ⊆ m → m ⊆ S := by
  obtain ⟨m, hm⟩ := zorn_superset {S | Admissible g S} fun c hc hch => by
    rcases c.eq_empty_or_nonempty with rfl | hne
    · exact ⟨Icc 0 1, admissible_Icc g, fun s hs => absurd hs (notMem_empty s)⟩
    · exact ⟨⋂₀ c, admissible_sInter g hg c hc hch hne, fun s hs => sInter_subset_of_mem hs⟩
  exact ⟨m, hm.1, fun S hS hSm => hm.2 hS hSm⟩

omit [TopologicalSpace X] [T2Space X] in

theorem gap_of_minimal {g : ℝ → X} {m : Set ℝ} (hm : Admissible g m)
    (hmin : ∀ S, Admissible g S → S ⊆ m → m ⊆ S) {x y : ℝ} (hx : x ∈ m) (hy : y ∈ m)
    (hxy : x < y) (he : g x = g y) : ∀ z ∈ m, z ≤ x ∨ y ≤ z := by
  have hx01 := hm.2.1 hx
  have hy01 := hm.2.1 hy
  have hS' : Admissible g (m \ Ioo x y) := by
    refine ⟨hm.1.sdiff isOpen_Ioo, sdiff_subset.trans hm.2.1,
      ⟨hm.2.2.1, fun h => by linarith [h.1, hx01.1]⟩,
      ⟨hm.2.2.2.1, fun h => by linarith [h.2, hy01.2]⟩, ?_⟩
    intro u hu v hv huv hgap
    by_cases hall : ∀ z ∈ m, z ≤ u ∨ v ≤ z
    · exact hm.2.2.2.2 u hu.1 v hv.1 huv hall
    push Not at hall
    obtain ⟨z, hz, hzu, hzv⟩ := hall
    have hzI : z ∈ Ioo x y := by
      by_contra h
      rcases hgap z ⟨hz, h⟩ with h' | h' <;> linarith
    have hxS : x ∈ m \ Ioo x y := ⟨hx, fun h => lt_irrefl _ h.1⟩
    have hyS : y ∈ m \ Ioo x y := ⟨hy, fun h => lt_irrefl _ h.2⟩
    have hu' : u ∉ Ioo x y := hu.2
    have hv' : v ∉ Ioo x y := hv.2
    simp only [mem_Ioo, not_and, not_lt] at hu' hv'
    have h1 := hgap x hxS
    have h2 := hgap y hyS
    have hux : u = x := by
      rcases h1 with h1 | h1
      · rcases le_or_gt u x with h | h
        · exact le_antisymm h h1
        · linarith [hu' h, hzI.2]
      · linarith [hzI.1]
    have hvy : v = y := by
      rcases h2 with h2 | h2
      · linarith [hzI.2]
      · rcases le_or_gt y v with h | h
        · exact le_antisymm h2 h
        · linarith [hv' (by linarith [hzI.1]), hzI.1]
    rw [hux, hvy]
    exact he
  have hsub := hmin _ hS' sdiff_subset
  intro z hz
  by_contra h
  push Not at h
  exact (hsub hz).2 ⟨h.1, h.2⟩

noncomputable def lastBefore (m : Set ℝ) (t : ℝ) : ℝ := sSup (m ∩ Iic t)

noncomputable def firstAfter (m : Set ℝ) (t : ℝ) : ℝ := sInf (m ∩ Ici t)

section Collapse

variable {m : Set ℝ} (hmc : IsClosed m) (h0 : (0 : ℝ) ∈ m) (h1 : (1 : ℝ) ∈ m)

include hmc

include h0 in
theorem lastBefore_mem {t : ℝ} (ht : 0 ≤ t) : lastBefore m t ∈ m ∩ Iic t :=
  (hmc.inter isClosed_Iic).csSup_mem ⟨0, h0, ht⟩ ⟨t, fun _ hz => hz.2⟩

omit hmc in
theorem le_lastBefore {t z : ℝ} (hz : z ∈ m) (hzt : z ≤ t) : z ≤ lastBefore m t :=
  le_csSup ⟨t, fun _ hz => hz.2⟩ ⟨hz, hzt⟩

include h1 in
theorem firstAfter_mem {t : ℝ} (ht : t ≤ 1) : firstAfter m t ∈ m ∩ Ici t :=
  (hmc.inter isClosed_Ici).csInf_mem ⟨1, h1, ht⟩ ⟨t, fun _ hz => hz.2⟩

omit hmc in
theorem firstAfter_le {t z : ℝ} (hz : z ∈ m) (htz : t ≤ z) : firstAfter m t ≤ z :=
  csInf_le ⟨t, fun _ hz => hz.2⟩ ⟨hz, htz⟩

include h0 in
theorem continuousWithinAt_lastBefore {t : ℝ} (ht : 0 ≤ t) :
    ContinuousWithinAt (lastBefore m) (Ici t) t := by
  by_cases htm : t ∈ m
  · have hrt : lastBefore m t = t :=
      le_antisymm (lastBefore_mem hmc h0 ht).2 (le_lastBefore htm le_rfl)
    rw [ContinuousWithinAt, hrt]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) ?_ ?_
    · exact eventually_nhdsWithin_of_forall fun s (hs : t ≤ s) =>
        le_lastBefore htm hs
    · exact eventually_nhdsWithin_of_forall fun s (hs : t ≤ s) =>
        (lastBefore_mem hmc h0 (ht.trans hs)).2
  · obtain ⟨l, u, ⟨hlt, htu⟩, hsub⟩ :=
      mem_nhds_iff_exists_Ioo_subset.1 (hmc.isOpen_compl.mem_nhds htm)
    refine tendsto_const_nhds.congr' (Filter.mem_of_superset (Ico_mem_nhdsGE htu) ?_)
    intro s hs
    show lastBefore m t = lastBefore m s
    unfold lastBefore
    congr 1
    ext z
    simp only [mem_inter_iff, mem_Iic]
    constructor
    · rintro ⟨hz, hzt⟩
      exact ⟨hz, hzt.trans hs.1⟩
    · rintro ⟨hz, hzs⟩
      refine ⟨hz, ?_⟩
      by_contra hzt
      push Not at hzt
      exact hsub ⟨by linarith, by linarith [hs.2]⟩ hz

include h1 in
theorem continuousWithinAt_firstAfter {t : ℝ} (ht : t ≤ 1) :
    ContinuousWithinAt (firstAfter m) (Iic t) t := by
  by_cases htm : t ∈ m
  · have hrt : firstAfter m t = t :=
      le_antisymm (firstAfter_le htm le_rfl) (firstAfter_mem hmc h1 ht).2
    rw [ContinuousWithinAt, hrt]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) tendsto_const_nhds ?_ ?_
    · exact eventually_nhdsWithin_of_forall fun s (hs : s ≤ t) =>
        (firstAfter_mem hmc h1 (hs.trans ht)).2
    · exact eventually_nhdsWithin_of_forall fun s (hs : s ≤ t) =>
        firstAfter_le htm hs
  · obtain ⟨l, u, ⟨hlt, htu⟩, hsub⟩ :=
      mem_nhds_iff_exists_Ioo_subset.1 (hmc.isOpen_compl.mem_nhds htm)
    refine tendsto_const_nhds.congr' (Filter.mem_of_superset (Ioc_mem_nhdsLE hlt) ?_)
    intro s hs
    show firstAfter m t = firstAfter m s
    unfold firstAfter
    congr 1
    ext z
    simp only [mem_inter_iff, mem_Ici]
    constructor
    · rintro ⟨hz, hzt⟩
      exact ⟨hz, hs.2.trans hzt⟩
    · rintro ⟨hz, hzs⟩
      refine ⟨hz, ?_⟩
      by_contra hzt
      push Not at hzt
      exact hsub ⟨by linarith [hs.1], by linarith⟩ hz

end Collapse

omit [T2Space X] in

theorem collapse_properties {g : ℝ → X} (hg : Continuous g) {m : Set ℝ} (hm : Admissible g m)
    (hmin : ∀ S, Admissible g S → S ⊆ m → m ⊆ S) :
    Continuous (fun t : I => g (lastBefore m t)) ∧
      (∀ x w y : I, x ≤ w → w ≤ y → g (lastBefore m x) = g (lastBefore m y) →
        g (lastBefore m w) = g (lastBefore m x)) ∧
      g (lastBefore m 0) = g 0 ∧ g (lastBefore m 1) = g 1 := by
  obtain ⟨hmc, hm01, h0, h1, hgap⟩ := hm
  have hmem : ∀ t : I, lastBefore m t ∈ m ∩ Iic (t : ℝ) := fun t =>
    lastBefore_mem hmc h0 t.2.1
  have key : ∀ t ∈ Icc (0 : ℝ) 1, g (lastBefore m t) = g (firstAfter m t) := by
    intro t ht
    have hr := lastBefore_mem hmc h0 ht.1
    have hr' := firstAfter_mem hmc h1 ht.2
    rcases eq_or_lt_of_le ((mem_Iic.1 hr.2).trans (mem_Ici.1 hr'.2)) with h | h
    · rw [h]
    · refine hgap _ hr.1 _ hr'.1 h fun z hz => ?_
      rcases le_total z t with hzt | hzt
      · exact Or.inl (le_lastBefore hz hzt)
      · exact Or.inr (firstAfter_le hz hzt)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hcont : ContinuousOn (fun t => g (lastBefore m t)) (Icc 0 1) := by
      intro t ht
      rw [continuousWithinAt_iff_continuous_left_right]
      constructor
      · have := (hg.continuousAt (x := firstAfter m t)).comp_continuousWithinAt
          (continuousWithinAt_firstAfter hmc h1 ht.2)
        exact (this.mono inter_subset_right).congr (fun s hs => key s hs.1) (key t ht)
      · exact ((hg.continuousAt).comp_continuousWithinAt
          (continuousWithinAt_lastBefore hmc h0 ht.1)).mono inter_subset_right
    exact hcont.domRestrict
  · intro x w y hxw hwy he
    have hrx := hmem x
    have hry := hmem y
    have hrw := hmem w
    have hxw' : lastBefore m x ≤ lastBefore m w := le_lastBefore hrx.1 (hrx.2.trans hxw)
    have hwy' : lastBefore m w ≤ lastBefore m y := le_lastBefore hrw.1 (hrw.2.trans hwy)
    rcases eq_or_lt_of_le (hxw'.trans hwy') with h | h
    · rw [le_antisymm hxw' (h ▸ hwy')]
    · rcases gap_of_minimal ⟨hmc, hm01, h0, h1, hgap⟩ hmin hrx.1 hry.1 h he _ hrw.1 with
        h' | h'
      · rw [le_antisymm h' hxw']
      · rw [le_antisymm hwy' h', he]
  · congr 1
    exact le_antisymm (lastBefore_mem hmc h0 le_rfl).2 (le_lastBefore h0 le_rfl)
  · congr 1
    exact le_antisymm (lastBefore_mem hmc h0 zero_le_one).2 (le_lastBefore h1 le_rfl)

end ArcAux

open ArcAux in


theorem exists_arc_in_path' {E : Type*} [TopologicalSpace E] [T2Space E] {a b : E}
    (g : Path a b) (hab : a ≠ b) : ∃ γ ⊆ range g, IsArc γ a b := by
  obtain ⟨m, hm, hmin⟩ := exists_minimal_admissible g.extend g.continuous_extend
  obtain ⟨hf, hconv, hf0, hf1⟩ := collapse_properties g.continuous_extend hm hmin
  set f : I → E := fun t => g.extend (lastBefore m t) with hfdef
  rw [Path.extend_zero] at hf0
  rw [Path.extend_one] at hf1
  replace hf0 : f 0 = a := by
    show g.extend (lastBefore m ((0 : I) : ℝ)) = a
    rw [Set.Icc.coe_zero]; exact hf0
  replace hf1 : f 1 = b := by
    show g.extend (lastBefore m ((1 : I) : ℝ)) = b
    rw [Set.Icc.coe_one]; exact hf1
  have hfg : range f ⊆ range g := by
    rw [← Path.extend_range]
    rintro _ ⟨t, rfl⟩
    exact ⟨_, rfl⟩
  obtain ⟨h, hh, hmono, hfh⟩ := exists_separating_monotone f hf hconv
  obtain ⟨q, hq, hqr⟩ := exists_injective_path_of_monotone f hf h hh hmono hfh
    (by rw [hf0, hf1]; exact hab)
  exact ⟨range q, hqr.trans hfg, q.cast hf0.symm hf1.symm, hq, rfl⟩

end TJK
end

/- Module TJK.Plane.JordanCrosscut -/
section
namespace TJK

namespace JordanCrosscut

open _root_.Set Filter Topology Metric Function Complex

open scoped Real

noncomputable def expI' (t : ℝ) : ℂ := Complex.exp (t * I)

def circleArc' (θ ℓ : ℝ) : Set ℂ := expI' '' Icc θ (θ + ℓ)

def circleArcOpen' (θ ℓ : ℝ) : Set ℂ := expI' '' Ioo θ (θ + ℓ)

section Basics

theorem arc_left_mem {γ : Set ℂ} {a b : ℂ} (h : IsArc γ a b) : a ∈ γ := by
  obtain ⟨p, -, rfl⟩ := h; exact ⟨0, p.source⟩

theorem arc_right_mem {γ : Set ℂ} {a b : ℂ} (h : IsArc γ a b) : b ∈ γ := by
  obtain ⟨p, -, rfl⟩ := h; exact ⟨1, p.target⟩

theorem arc_isCompact {γ : Set ℂ} {a b : ℂ} (h : IsArc γ a b) : IsCompact γ := by
  obtain ⟨p, -, rfl⟩ := h; exact isCompact_range p.continuous

theorem expI'_mem_circle (t : ℝ) : expI' t ∈ circle := by
  rw [mem_sphere_zero_iff_norm, expI', Complex.norm_exp_ofReal_mul_I]

theorem circleArc'_subset_circle (θ ℓ : ℝ) : circleArc' θ ℓ ⊆ circle := by
  rintro _ ⟨t, -, rfl⟩; exact expI'_mem_circle t

theorem circleArcOpen'_subset (θ ℓ : ℝ) : circleArcOpen' θ ℓ ⊆ circleArc' θ ℓ :=
  image_mono Ioo_subset_Icc_self

theorem expI'_add_two_pi (t : ℝ) : expI' (t + 2 * π) = expI' t := by
  rw [expI', expI', show ((t + 2 * π : ℝ) : ℂ) * I = t * I + 2 * π * I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem expI'_eq_expI' {s t : ℝ} (h : expI' s = expI' t) : ∃ n : ℤ, s = t + n * (2 * π) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simpa using this

theorem expI'_add_int_mul (t : ℝ) (k : ℤ) : expI' (t + k * (2 * π)) = expI' t := by
  rw [expI', expI', show ((t + k * (2 * π) : ℝ) : ℂ) * I = t * I + k * (2 * π * I) by
    push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem exists_expI'_Ico (θ : ℝ) {w : ℂ} (hw : w ∈ circle) :
    ∃ t ∈ Ico θ (θ + 2 * π), expI' t = w := by
  have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
  have harg : expI' (arg w) = w := by
    have := Complex.norm_mul_exp_arg_mul_I w
    rwa [hw1, ofReal_one, one_mul] at this
  have hk := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos θ (arg w)
  rw [zsmul_eq_mul] at hk
  refine ⟨toIcoMod Real.two_pi_pos θ (arg w), toIcoMod_mem_Ico _ _ _, ?_⟩
  calc expI' (toIcoMod Real.two_pi_pos θ (arg w))
      = expI' (toIcoMod Real.two_pi_pos θ (arg w) +
          (toIcoDiv Real.two_pi_pos θ (arg w) : ℝ) * (2 * π)) := (expI'_add_int_mul _ _).symm
    _ = expI' (arg w) := by rw [hk]
    _ = w := harg

theorem endpoints_not_mem_circleArcOpen' {θ ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ ≤ 2 * π) :
    expI' θ ∉ circleArcOpen' θ ℓ ∧ expI' (θ + ℓ) ∉ circleArcOpen' θ ℓ := by
  have key : ∀ u, (u = θ ∨ u = θ + ℓ) → expI' u ∉ circleArcOpen' θ ℓ := by
    rintro u hu ⟨t, ht, htu⟩
    obtain ⟨n, hn⟩ := expI'_eq_expI' htu
    have hπ := Real.pi_pos
    rcases hu with rfl | rfl
    · have h1 : (0 : ℝ) < n * (2 * π) := by linarith [ht.1]
      have h2 : (n : ℝ) * (2 * π) < 2 * π := by linarith [ht.2]
      have h1' : (0 : ℝ) < n := by nlinarith
      have h2' : (n : ℝ) < 1 := by nlinarith
      have : (0 : ℤ) < n := by exact_mod_cast h1'
      have : n < (1 : ℤ) := by exact_mod_cast h2'
      omega
    · have h1 : (-2 * π : ℝ) < n * (2 * π) := by linarith [ht.1]
      have h2 : (n : ℝ) * (2 * π) < 0 := by linarith [ht.2]
      have h1' : (-1 : ℝ) < n := by nlinarith
      have h2' : (n : ℝ) < 0 := by nlinarith
      have : (-1 : ℤ) < n := by exact_mod_cast h1'
      have : n < (0 : ℤ) := by exact_mod_cast h2'
      omega
  exact ⟨key θ (Or.inl rfl), key (θ + ℓ) (Or.inr rfl)⟩

theorem circle_diff_subset {θ ℓ : ℝ} (_hℓ : 0 < ℓ) (_hℓ' : ℓ < 2 * π) :
    circle \ {expI' θ, expI' (θ + ℓ)} ⊆
      circleArcOpen' θ ℓ ∪ circleArcOpen' (θ + ℓ) (2 * π - ℓ) := by
  rintro w ⟨hw, hwab⟩
  obtain ⟨t, ht, rfl⟩ := exists_expI'_Ico θ hw
  rcases ht.1.eq_or_lt with h | h
  · exact absurd (by rw [← h]; exact Or.inl rfl) hwab
  rcases lt_trichotomy t (θ + ℓ) with h' | h' | h'
  · exact Or.inl ⟨t, ⟨h, h'⟩, rfl⟩
  · exact absurd (by rw [h']; exact Or.inr rfl) hwab
  · exact Or.inr ⟨t, ⟨h', by linarith [ht.2]⟩, rfl⟩

theorem circleArc'_subset_closure {θ ℓ : ℝ} (hℓ : 0 < ℓ) :
    circleArc' θ ℓ ⊆ closure (circleArcOpen' θ ℓ) := by
  have hc : Continuous expI' := by unfold expI'; fun_prop
  rw [circleArc', circleArcOpen', ← closure_Ioo (by linarith : θ ≠ θ + ℓ)]
  exact image_closure_subset_closure_image hc

theorem mem_closure_ball_inter_disc {p : ℂ} (hp : p ∈ circle) {r : ℝ} (hr : 0 < r) :
    p ∈ closure (ball p r ∩ disc) := by
  have hp1 : ‖p‖ = 1 := mem_sphere_zero_iff_norm.1 hp
  rw [Metric.mem_closure_iff]
  intro ε hε
  set δ : ℝ := min ε (min r 1) / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδε : δ < ε := by
    have := min_le_left ε (min r 1); linarith
  have hδr : δ < r := by
    have := min_le_left r 1; have := min_le_right ε (min r 1); linarith
  have hδ1 : δ < 1 := by
    have := min_le_right r 1; have := min_le_right ε (min r 1); linarith
  have hdist : dist p ((1 - δ : ℝ) • p) = δ := by
    rw [dist_eq_norm, show p - (1 - δ : ℝ) • p = (δ : ℝ) • p by
      rw [sub_smul, one_smul]; abel, norm_smul, hp1, mul_one, Real.norm_of_nonneg hδ0.le]
  refine ⟨(1 - δ : ℝ) • p, ⟨?_, ?_⟩, by rw [hdist]; exact hδε⟩
  · rw [mem_ball, dist_comm, hdist]; exact hδr
  · rw [mem_ball_zero_iff, norm_smul, hp1, mul_one, Real.norm_of_nonneg (by linarith)]
    linarith

end Basics

section Log

def HasLogOn (g : ℂ → ℂ) (K : Set ℂ) : Prop :=
  ∃ f : ℂ → ℂ, ContinuousOn f K ∧ ∀ w ∈ K, exp (f w) = g w

def AdmitsLogs (K : Set ℂ) : Prop :=
  ∀ g : ℂ → ℂ, ContinuousOn g K → (∀ w ∈ K, g w ≠ 0) → HasLogOn g K

theorem HasLogOn.mono {g : ℂ → ℂ} {K L : Set ℂ} (h : HasLogOn g K) (hLK : L ⊆ K) :
    HasLogOn g L := by
  obtain ⟨f, hf, hfg⟩ := h
  exact ⟨f, hf.mono hLK, fun w hw => hfg w (hLK hw)⟩

theorem HasLogOn.congr {g g' : ℂ → ℂ} {K : Set ℂ} (h : HasLogOn g K) (hgg' : EqOn g g' K) :
    HasLogOn g' K := by
  obtain ⟨f, hf, hfg⟩ := h
  exact ⟨f, hf, fun w hw => (hfg w hw).trans (hgg' hw)⟩

theorem HasLogOn.mul {g h : ℂ → ℂ} {K : Set ℂ} (hg : HasLogOn g K) (hh : HasLogOn h K) :
    HasLogOn (fun w => g w * h w) K := by
  obtain ⟨f, hf, hfg⟩ := hg
  obtain ⟨k, hk, hkh⟩ := hh
  exact ⟨fun w => f w + k w, hf.add hk, fun w hw => by rw [exp_add, hfg w hw, hkh w hw]⟩

theorem HasLogOn.inv {g : ℂ → ℂ} {K : Set ℂ} (hg : HasLogOn g K) :
    HasLogOn (fun w => (g w)⁻¹) K := by
  obtain ⟨f, hf, hfg⟩ := hg
  exact ⟨fun w => -f w, hf.neg, fun w hw => by rw [exp_neg, hfg w hw]⟩

theorem hasLogOn_const {c : ℂ} (hc : c ≠ 0) (K : Set ℂ) : HasLogOn (fun _ => c) K :=
  ⟨fun _ => log c, continuousOn_const, fun _ _ => exp_log hc⟩

theorem hasLogOn_of_mem_slitPlane {g : ℂ → ℂ} {K : Set ℂ} (hg : ContinuousOn g K)
    (hK : ∀ w ∈ K, g w ∈ slitPlane) : HasLogOn g K :=
  ⟨fun w => log (g w), hg.clog hK, fun w hw => exp_log (slitPlane_ne_zero (hK w hw))⟩

theorem HasLogOn.of_homotopy {K : Set ℂ} {H : ℝ → ℂ → ℂ}
    (hH : ContinuousOn (fun x : ℝ × ℂ => H x.1 x.2) (Icc 0 1 ×ˢ K))
    (hH0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w ∈ K, H s w ≠ 0) (h0 : HasLogOn (H 0) K) :
    HasLogOn (H 1) K := by
  classical
  obtain ⟨f, hf, hfg⟩ := h0
  have hc : Continuous fun x : unitInterval × K => ((x.1 : ℝ), (x.2 : ℂ)) := by fun_prop
  let Hc : C(unitInterval × K, {z : ℂ // z ≠ 0}) :=
    ⟨fun x => ⟨H x.1 x.2, hH0 x.1 x.1.2 x.2 x.2.2⟩,
      (hH.comp_continuous hc fun x => ⟨x.1.2, x.2.2⟩).subtype_mk _⟩
  let f0 : C(K, ℂ) := ⟨K.domRestrict f, (continuousOn_iff_continuous_domRestrict).1 hf⟩
  have H_0 : ∀ a, Hc (0, a) = (fun z : ℂ ↦ (⟨_, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) (f0 a) := by
    intro a; ext; exact (hfg a a.2).symm
  set L := isCoveringMap_exp.liftHomotopy Hc f0 H_0
  have hL := isCoveringMap_exp.liftHomotopy_lifts Hc f0 H_0
  refine ⟨fun w => if h : w ∈ K then L (1, ⟨w, h⟩) else 0, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : K.domRestrict (fun w => if h : w ∈ K then L (1, ⟨w, h⟩) else 0) =
        fun a => L (1, a) := by
      ext a; simp only [Set.domRestrict_apply, dif_pos a.2]
    rw [this]; fun_prop
  · intro w hw
    have := congrArg Subtype.val (congrFun hL (1, ⟨w, hw⟩))
    simp only [dif_pos hw]
    exact this

theorem eq_of_exp_eq_one {α : Type*} [TopologicalSpace α] {S : Set α} (hS : IsPreconnected S)
    {h : α → ℂ} (hc : ContinuousOn h S) (h1 : ∀ x ∈ S, exp (h x) = 1) {x y : α} (hx : x ∈ S)
    (hy : y ∈ S) : h x = h y := by
  refine hS.constant_of_mapsTo (T := (AddSubgroup.zmultiples (2 * π * I) : Set ℂ))
    (isDiscrete_iff_discreteTopology.2 (NormedSpace.discreteTopology_zmultiples _)) hc
    (fun x hx => ?_) hx hy
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 (h1 x hx)
  exact ⟨n, by simp only [hn, zsmul_eq_mul]⟩

theorem not_hasLogOn_sub_sphere (c : ℂ) {r : ℝ} (hr : 0 < r) :
    ¬ HasLogOn (fun w => w - c) (sphere c r) := by
  rintro ⟨f, hf, hfg⟩
  set γ : ℝ → ℂ := fun t => c + r * exp (t * I)
  have hγ : Continuous γ := by fun_prop
  have hγS : ∀ t, γ t ∈ sphere c r := fun t => by
    rw [mem_sphere_iff_norm, show γ t - c = r * exp (t * I) by simp [γ], norm_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  have key := eq_of_exp_eq_one isPreconnected_univ
    (h := fun t : ℝ => f (γ t) - (t * I + log r))
    ((hf.comp_continuous hγ hγS).sub (by fun_prop)).continuousOn
    (fun t _ => by
      rw [exp_sub, hfg _ (hγS t), exp_add, exp_log hr0]
      simp only [γ, add_sub_cancel_left]
      field_simp)
    (mem_univ 0) (mem_univ (2 * π))
  have hγ2 : γ (2 * π) = γ 0 := by
    simp only [γ]; congr 2
    rw [show ((2 * π : ℝ) : ℂ) * I = 2 * π * I by push_cast; ring, exp_two_pi_mul_I]; simp
  simp only [hγ2] at key
  have : ((2 * π : ℝ) : ℂ) * I = 0 := by
    push_cast at key ⊢
    linear_combination key
  simp [Real.pi_ne_zero, I_ne_zero] at this

theorem admitsLogs_image_Icc {γ : ℝ → ℂ} {s t : ℝ} (hγ : ContinuousOn γ (Icc s t))
    (hinj : InjOn γ (Icc s t)) : AdmitsLogs (γ '' Icc s t) := by
  classical
  intro g hg hg0
  set K := γ '' Icc s t
  rcases (Icc s t).eq_empty_or_nonempty with he | ⟨s₀, hs₀⟩
  · rw [show K = ∅ by simp [K, he]]
    exact ⟨fun _ => 0, continuousOn_empty _, fun w hw => hw.elim⟩
  have hst : s ≤ t := hs₀.1.trans hs₀.2

  have : CompactSpace (Icc s t) := isCompact_iff_compactSpace.1 isCompact_Icc
  let e : Icc s t → K := fun x => ⟨γ x, mem_image_of_mem _ x.2⟩
  have he_cont : Continuous e :=
    ((continuousOn_iff_continuous_domRestrict.1 hγ)).subtype_mk _
  have he_bij : Bijective e := by
    refine ⟨fun x y hxy => Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val hxy)), ?_⟩
    rintro ⟨w, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  set E := Equiv.ofBijective e he_bij
  have hE : Continuous E.symm := he_cont.continuous_symm_of_equiv_compact_to_t2 (f := E)
  set ψ : ℂ → ℝ := fun w => if h : w ∈ K then (E.symm ⟨w, h⟩ : ℝ) else s
  have hψK : ∀ w ∈ K, ψ w ∈ Icc s t := fun w hw => by
    simp only [ψ, dif_pos hw]; exact (E.symm ⟨w, hw⟩).2
  have hγψ : ∀ w ∈ K, γ (ψ w) = w := fun w hw => by
    simp only [ψ, dif_pos hw]
    exact congrArg Subtype.val (E.apply_symm_apply ⟨w, hw⟩)
  have hψ : ContinuousOn ψ K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : K.domRestrict ψ = fun w => (E.symm w : ℝ) := by
      ext w; simp only [Set.domRestrict_apply, ψ, dif_pos w.2]
    rw [this]; fun_prop

  set H : ℝ → ℂ → ℂ := fun u w => g (γ (s + u * (ψ w - s)))
  have hmem : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ K, s + x.1 * (ψ x.2 - s) ∈ Icc s t := by
    rintro ⟨u, w⟩ ⟨hu, hw⟩
    have h1 := hψK w hw
    have h2 : 0 ≤ u * (ψ w - s) := mul_nonneg hu.1 (by linarith [h1.1])
    have h3 : u * (ψ w - s) ≤ 1 * (ψ w - s) :=
      mul_le_mul_of_nonneg_right hu.2 (by linarith [h1.1])
    constructor <;> simp only at h2 h3 ⊢ <;> linarith [h1.2]
  have hH : ContinuousOn (fun x : ℝ × ℂ => H x.1 x.2) (Icc 0 1 ×ˢ K) := by
    have hlin : ContinuousOn (fun x : ℝ × ℂ => s + x.1 * (ψ x.2 - s)) (Icc 0 1 ×ˢ K) :=
      continuousOn_const.add (continuousOn_fst.mul
        ((hψ.comp continuousOn_snd fun x hx => hx.2).sub continuousOn_const))
    exact hg.comp (hγ.comp hlin hmem) fun x hx => mem_image_of_mem _ (hmem x hx)
  have hH0 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ w ∈ K, H u w ≠ 0 := fun u hu w hw =>
    hg0 _ (mem_image_of_mem _ (hmem (u, w) ⟨hu, hw⟩))
  have hstart : HasLogOn (H 0) K := by
    refine (hasLogOn_const (c := g (γ s)) (hg0 _ (mem_image_of_mem _ ⟨le_rfl, hst⟩)) K).congr ?_
    intro w _; simp [H]
  refine (HasLogOn.of_homotopy hH hH0 hstart).congr fun w hw => ?_
  simp only [H, one_mul, add_sub_cancel, hγψ w hw]

theorem admitsLogs_of_isArc {σ : Set ℂ} {a b : ℂ} (hσ : IsArc σ a b) : AdmitsLogs σ := by
  obtain ⟨p, hinj, rfl⟩ := hσ
  rw [← p.image_extend_of_subset subset_rfl]
  refine admitsLogs_image_Icc p.continuous_extend.continuousOn fun x hx y hy hxy => ?_
  rw [Path.extend_apply _ hx, Path.extend_apply _ hy] at hxy
  exact congrArg Subtype.val (hinj hxy)

theorem HasLogOn.union_of_inter_eq_singleton {g : ℂ → ℂ} {K L : Set ℂ} {p : ℂ}
    (hK : IsClosed K) (hL : IsClosed L) (hKL : K ∩ L = {p}) (h₁ : HasLogOn g K)
    (h₂ : HasLogOn g L) : HasLogOn g (K ∪ L) := by
  classical
  obtain ⟨f₁, hf₁, hfg₁⟩ := h₁
  obtain ⟨f₂, hf₂, hfg₂⟩ := h₂
  have hpK : p ∈ K := (hKL.symm ▸ mem_singleton p : p ∈ K ∩ L).1
  have hpL : p ∈ L := (hKL.symm ▸ mem_singleton p : p ∈ K ∩ L).2
  set c := f₁ p - f₂ p
  have hc : exp c = 1 := by
    have h0 : g p ≠ 0 := by rw [← hfg₁ p hpK]; exact exp_ne_zero _
    rw [exp_sub, hfg₁ p hpK, hfg₂ p hpL, div_self h0]
  set F : ℂ → ℂ := fun w => if w ∈ K then f₁ w else f₂ w + c
  have hFK : EqOn F f₁ K := fun w hw => by simp [F, hw]
  have hFL : EqOn F (fun w => f₂ w + c) L := by
    intro w hw
    by_cases hwK : w ∈ K
    · have : w = p := by
        have : w ∈ K ∩ L := ⟨hwK, hw⟩
        rwa [hKL, mem_singleton_iff] at this
      subst this; simp [F, hwK, c]
    · simp [F, hwK]
  refine ⟨F, ?_, ?_⟩
  · exact ContinuousOn.union_of_isClosed (hf₁.congr hFK)
      ((hf₂.add continuousOn_const).congr hFL) hK hL
  · rintro w (hw | hw)
    · rw [hFK hw, hfg₁ w hw]
    · rw [hFL hw, exp_add, hc, mul_one, hfg₂ w hw]

theorem HasLogOn.sub_eq_const {g f₁ f₂ : ℂ → ℂ} {S : Set ℂ} (hS : IsPreconnected S)
    (hf₁ : ContinuousOn f₁ S) (hf₂ : ContinuousOn f₂ S)
    (h₁ : ∀ w ∈ S, exp (f₁ w) = g w) (h₂ : ∀ w ∈ S, exp (f₂ w) = g w) {x y : ℂ}
    (hx : x ∈ S) (hy : y ∈ S) : f₁ x - f₂ x = f₁ y - f₂ y := by
  refine eq_of_exp_eq_one hS (h := fun w => f₁ w - f₂ w) (hf₁.sub hf₂) (fun w hw => ?_) hx hy
  have h0 : g w ≠ 0 := by rw [← h₁ w hw]; exact exp_ne_zero _
  rw [exp_sub, h₁ w hw, h₂ w hw, div_self h0]

theorem hasLogOn_div_of_joinedIn {K : Set ℂ} {z z' : ℂ} (h : JoinedIn Kᶜ z' z) :
    HasLogOn (fun w => (w - z) / (w - z')) K := by
  set γ := h.somePath
  have hγK : ∀ u ∈ Icc (0 : ℝ) 1, γ.extend u ∉ K := fun u hu => by
    rw [Path.extend_apply _ hu]; exact h.somePath_mem _
  have hz'K : z' ∉ K := by simpa using hγK 0 ⟨le_rfl, zero_le_one⟩
  have hne : ∀ w ∈ K, w - z' ≠ 0 := fun w hw => sub_ne_zero.2 fun h => hz'K (h ▸ hw)
  set H : ℝ → ℂ → ℂ := fun u w => (w - γ.extend u) / (w - z')
  have hH : ContinuousOn (fun x : ℝ × ℂ => H x.1 x.2) (Icc 0 1 ×ˢ K) := by
    refine ContinuousOn.div (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop)) fun x hx => hne x.2 hx.2
  have hH0 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ w ∈ K, H u w ≠ 0 := fun u hu w hw =>
    div_ne_zero (sub_ne_zero.2 fun h => hγK u hu (h ▸ hw)) (hne w hw)
  have hstart : HasLogOn (H 0) K :=
    (hasLogOn_const one_ne_zero K).congr fun w hw => by
      simp only [H, Path.extend_zero, div_self (hne w hw)]
  exact (HasLogOn.of_homotopy hH hH0 hstart).congr fun w _ => by simp [H]

theorem mem_connectedComponentIn_of_hasLogOn_aux {K : Set ℂ} (hK : IsCompact K) {z z' : ℂ}
    (hz : z ∉ K) (hz' : z' ∉ K) (h : HasLogOn (fun w => (w - z) / (w - z')) K) {R : ℝ}
    (hR : connectedComponentIn Kᶜ z ⊆ closedBall 0 R) :
    z' ∈ connectedComponentIn Kᶜ z := by
  classical
  by_contra hz'U
  set U := connectedComponentIn Kᶜ z with hUdef
  have hKo : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  have hUo : IsOpen U := hKo.connectedComponentIn
  obtain ⟨f, hf, hfg⟩ := h
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq hK.isClosed
    (⟨K.domRestrict f, hf.domRestrict⟩ : C(K, ℂ))
  have hFK : ∀ w ∈ K, F w = f w := fun w hw => by
    have := congrArg (fun g : C(K, ℂ) => g ⟨w, hw⟩) hF
    exact this
  have hfr : frontier U ⊆ K := by
    intro a ha
    by_contra haK
    rw [hUo.frontier_eq] at ha
    obtain ⟨x, hx1, hx2⟩ := mem_closure_iff.1 ha.1 _ hKo.connectedComponentIn
      (mem_connectedComponentIn (F := Kᶜ) haK)
    apply ha.2
    rw [hUdef, connectedComponentIn_eq hx2, ← connectedComponentIn_eq hx1]
    exact mem_connectedComponentIn haK
  set φ : ℂ → ℂ := fun w => if w ∈ U then exp (F w) * (w - z') else w - z
  have hφ : Continuous φ := by
    refine Continuous.if (fun a ha => ?_) (by fun_prop) (by fun_prop)
    have haK : a ∈ K := hfr ha
    rw [hFK a haK, hfg a haK, div_mul_cancel₀ _ (sub_ne_zero.2 fun e : a = z' => hz' (e ▸ haK))]
  have hφ0 : ∀ w, φ w ≠ 0 := by
    intro w
    by_cases hw : w ∈ U
    · simp only [φ, if_pos hw]
      exact mul_ne_zero (exp_ne_zero _) (sub_ne_zero.2 fun e => hz'U (e ▸ hw))
    · simp only [φ, if_neg hw]
      exact sub_ne_zero.2 fun e => hw (e ▸ mem_connectedComponentIn (F := Kᶜ) hz)
  set r : ℝ := |R| + ‖z‖ + 1
  have hr : 0 < r := by positivity
  have hsph : ∀ w ∈ sphere z r, w ∉ U := fun w hw hwU => by
    have h1 := mem_closedBall_zero_iff.1 (hR hwU)
    have h2 := mem_sphere_iff_norm.1 hw
    have h3 := norm_sub_le w z
    linarith [le_abs_self R]
  set H : ℝ → ℂ → ℂ := fun s w => φ (z + s * (w - z))
  have hlog := HasLogOn.of_homotopy (K := sphere z r) (H := H)
    (Continuous.continuousOn (by fun_prop)) (fun s _ w _ => hφ0 _)
    ((hasLogOn_const (hφ0 z) _).congr fun w _ => by simp [H])
  exact not_hasLogOn_sub_sphere z hr (hlog.congr fun w hw => by
    simp only [H, ofReal_one, one_mul, add_sub_cancel, φ, if_neg (hsph w hw)])

theorem mem_connectedComponentIn_of_hasLogOn {K : Set ℂ} (hK : IsCompact K) {z z' : ℂ}
    (hz : z ∉ K) (hz' : z' ∉ K) (h : HasLogOn (fun w => (w - z) / (w - z')) K) :
    z' ∈ connectedComponentIn Kᶜ z := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  set ρ : ℝ := |R| + 1
  have hρ : 0 < ρ := by positivity

  set S : Set ℂ := exp '' {x : ℂ | Real.log ρ < x.re}
  have hSc : IsPreconnected S :=
    (convex_halfSpace_re_gt _).isPreconnected.image _ continuous_exp.continuousOn
  have hSK : S ⊆ Kᶜ := by
    rintro _ ⟨x, hx, rfl⟩ hxK
    have h1 := mem_closedBall_zero_iff.1 (hR hxK)
    rw [norm_exp] at h1
    have h2 : Real.exp (Real.log ρ) < Real.exp x.re := Real.exp_lt_exp.2 hx
    rw [Real.exp_log hρ] at h2
    linarith [le_abs_self R]
  have hbig : ∀ w : ℂ, ρ < ‖w‖ → w ∈ S := fun w hw => by
    have hw0 : w ≠ 0 := by rintro rfl; rw [norm_zero] at hw; linarith
    exact ⟨log w, by
      show Real.log ρ < (log w).re
      rw [log_re]; exact Real.log_lt_log hρ hw,
      exp_log hw0⟩

  have hdich : ∀ y, y ∉ K → connectedComponentIn Kᶜ y ⊆ closedBall 0 ρ ∨
      ∀ w ∈ S, w ∈ connectedComponentIn Kᶜ y := by
    intro y _
    by_cases hsub : connectedComponentIn Kᶜ y ⊆ closedBall 0 ρ
    · exact Or.inl hsub
    · right
      obtain ⟨w, hw, hwρ⟩ := not_subset.1 hsub
      have hwS : w ∈ S := hbig w (by simpa using hwρ)
      intro v hv
      rw [connectedComponentIn_eq hw]
      exact hSc.subset_connectedComponentIn hwS hSK hv
  have hp : ((ρ + 1 : ℝ) : ℂ) ∈ S := hbig _ (by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith)
  rcases hdich z hz with h1 | h1
  · exact mem_connectedComponentIn_of_hasLogOn_aux hK hz hz' h h1
  rcases hdich z' hz' with h2 | h2
  · have := mem_connectedComponentIn_of_hasLogOn_aux hK hz' hz
      (h.inv.congr fun w _ => by simp only [inv_div]) h2
    rw [← connectedComponentIn_eq this]
    exact mem_connectedComponentIn hz'
  · rw [connectedComponentIn_eq (h1 _ hp), ← connectedComponentIn_eq (h2 _ hp)]
    exact mem_connectedComponentIn hz'

theorem not_hasLogOn_circle_div {z z' : ℂ} (hz : z ∈ disc) (hz' : 1 < ‖z'‖) :
    ¬ HasLogOn (fun w => (w - z) / (w - z')) circle := by
  intro hlog
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have hz'0 : z' ≠ 0 := by rintro rfl; norm_num at hz'
  have hz'n : 0 < ‖z'‖ := by linarith
  have hne : ∀ w ∈ circle, w - z' ≠ 0 := fun w hw h => by
    rw [sub_eq_zero] at h
    have := mem_sphere_zero_iff_norm.1 hw
    rw [h] at this; linarith

  have hw' : HasLogOn (fun w => w - z') circle := by
    refine ((hasLogOn_const (neg_ne_zero.2 hz'0) circle).mul
      (hasLogOn_of_mem_slitPlane (g := fun w => 1 + -(w / z')) (by fun_prop)
        fun w hw => mem_slitPlane_of_norm_lt_one ?_)).congr fun w _ => ?_
    · rw [norm_neg, norm_div, mem_sphere_zero_iff_norm.1 hw, div_lt_one hz'n]; exact hz'
    · simp only; field_simp; ring
  have hsub : HasLogOn (fun w => w - z) circle :=
    (hlog.mul hw').congr fun w hw => by simp only; exact div_mul_cancel₀ _ (hne w hw)

  set H : ℝ → ℂ → ℂ := fun u w => w - (1 - u) * z
  have hH : ContinuousOn (fun x : ℝ × ℂ => H x.1 x.2) (Icc 0 1 ×ˢ circle) :=
    Continuous.continuousOn (by fun_prop)
  have hH0 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ w ∈ circle, H u w ≠ 0 := fun u hu w hw h => by
    rw [sub_eq_zero] at h
    have h1 := mem_sphere_zero_iff_norm.1 hw
    have h2 : ‖((1 - u : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hu.2])]; linarith [hu.1]
    have h3 : ‖((1 - u : ℝ) : ℂ) * z‖ < 1 := by
      rw [norm_mul]
      calc ‖((1 - u : ℝ) : ℂ)‖ * ‖z‖ ≤ 1 * ‖z‖ :=
            mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact hz1
    push_cast at h3
    rw [h] at h1; linarith
  have hend := HasLogOn.of_homotopy hH hH0 (hsub.congr fun w _ => by simp [H])
  exact not_hasLogOn_sub_sphere 0 one_pos (hend.congr fun w _ => by simp [H])

end Log

section NonSeparation

theorem isPreconnected_of_hasLogOn {K S : Set ℂ} (hK : IsCompact K) (hSK : S ⊆ Kᶜ)
    (hSo : IsOpen S) (hScl : closure S ∩ Kᶜ ⊆ S)
    (h : ∀ z ∈ S, ∀ z' ∈ S, HasLogOn (fun w => (w - z) / (w - z')) K) : IsPreconnected S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact isPreconnected_empty
  refine isPreconnected_of_forall x fun y hy => ⟨connectedComponentIn Kᶜ x, ?_,
    mem_connectedComponentIn (hSK hx),
    mem_connectedComponentIn_of_hasLogOn hK (hSK hx) (hSK hy) (h x hx y hy),
    isPreconnected_connectedComponentIn⟩
  refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hSo
    ⟨x, mem_connectedComponentIn (hSK hx), hx⟩ ?_
  exact fun w ⟨hw, hwc⟩ => hScl ⟨hw, connectedComponentIn_subset _ _ hwc⟩

theorem isPreconnected_compl_arc {σ : Set ℂ} {a b : ℂ} (hσ : IsArc σ a b) :
    IsPreconnected σᶜ := by
  have hK := arc_isCompact hσ
  refine isPreconnected_of_hasLogOn hK subset_rfl hK.isClosed.isOpen_compl
    (fun w hw => hw.2) fun z hz z' hz' => ?_
  refine admitsLogs_of_isArc hσ _ ?_ fun w hw => ?_
  · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw => ?_
    exact sub_ne_zero.2 fun h => hz' (h ▸ hw)
  · exact div_ne_zero (sub_ne_zero.2 fun h => hz (h ▸ hw))
      (sub_ne_zero.2 fun h => hz' (h ▸ hw))

theorem isPreconnected_disc_diff {β₁ β₂ : Set ℂ} {a b : ℂ} (hc₁ : IsCompact β₁)
    (hc₂ : IsCompact β₂) (hl₁ : AdmitsLogs β₁) (hl₂ : AdmitsLogs β₂) (ha : a ∈ β₁)
    (hb : b ∈ β₂) (haC : a ∈ circle) (hbC : b ∈ circle) (h₁D : β₁ \ {a} ⊆ disc)
    (h₂D : β₂ \ {b} ⊆ disc) (h₁₂ : Disjoint β₁ β₂) : IsPreconnected (disc \ (β₁ ∪ β₂)) := by
  have hdC : ∀ w, w ∈ disc → w ∉ circle := fun w h1 h2 => by
    have h1' : ‖w‖ < 1 := mem_ball_zero_iff.1 h1
    have h2' : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 h2
    linarith
  have hiC₁ : circle ∩ β₁ = {a} := by
    ext w; constructor
    · rintro ⟨hwC, hw⟩
      by_contra hwa
      exact hdC w (h₁D ⟨hw, hwa⟩) hwC
    · rintro rfl; exact ⟨haC, ha⟩
  have hiC₂ : (circle ∪ β₁) ∩ β₂ = {b} := by
    ext w; constructor
    · rintro ⟨hw | hw, hw₂⟩
      · by_contra hwb
        exact hdC w (h₂D ⟨hw₂, hwb⟩) hw
      · exact absurd hw₂ (disjoint_left.1 h₁₂ hw)
    · rintro rfl; exact ⟨Or.inl hbC, hb⟩
  set K := (circle ∪ β₁) ∪ β₂ with hKdef
  have hK : IsCompact K := ((isCompact_sphere 0 1).union hc₁).union hc₂
  have hS : disc \ (β₁ ∪ β₂) = disc ∩ Kᶜ := by
    ext w
    simp only [K, Set.mem_sdiff, mem_inter_iff, mem_compl_iff, mem_union]
    constructor
    · rintro ⟨hw, hw'⟩
      refine ⟨hw, ?_⟩
      rintro ((h | h) | h)
      · exact hdC w hw h
      · exact hw' (Or.inl h)
      · exact hw' (Or.inr h)
    · rintro ⟨hw, hw'⟩
      exact ⟨hw, fun h => hw' (h.elim (fun h => Or.inl (Or.inr h)) Or.inr)⟩
  rw [hS]
  refine isPreconnected_of_hasLogOn hK inter_subset_right
    (isOpen_ball.inter hK.isClosed.isOpen_compl) ?_ fun z hz z' hz' => ?_
  · rintro w ⟨hw, hwK⟩
    refine ⟨?_, hwK⟩
    have : w ∈ closedBall (0 : ℂ) 1 := by
      rw [← closure_ball (0 : ℂ) one_ne_zero]; exact closure_mono inter_subset_left hw
    rcases (mem_closedBall_zero_iff.1 this).lt_or_eq with h | h
    · exact mem_ball_zero_iff.2 h
    · exact absurd (Or.inl (Or.inl (mem_sphere_zero_iff_norm.2 h))) hwK
  · have hg : ∀ L : Set ℂ, L ⊆ K → ContinuousOn (fun w => (w - z) / (w - z')) L ∧
        ∀ w ∈ L, (w - z) / (w - z') ≠ 0 := fun L hL => by
      refine ⟨ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw => ?_, fun w hw => ?_⟩
      · exact sub_ne_zero.2 fun h => hz'.2 (h ▸ hL hw)
      · exact div_ne_zero (sub_ne_zero.2 fun h => hz.2 (h ▸ hL hw))
          (sub_ne_zero.2 fun h => hz'.2 (h ▸ hL hw))
    have hC : HasLogOn (fun w => (w - z) / (w - z')) circle := by
      refine hasLogOn_div_of_joinedIn ?_
      refine ((convex_ball (0 : ℂ) 1).isPathConnected ⟨z, hz.1⟩).joinedIn z' hz'.1 z hz.1
        |>.mono fun w hw => hdC w hw
    have h1 := hl₁ _ (hg β₁ (by intro w hw; exact Or.inl (Or.inr hw))).1
      (hg β₁ (by intro w hw; exact Or.inl (Or.inr hw))).2
    have h2 := hl₂ _ (hg β₂ (by intro w hw; exact Or.inr hw)).1
      (hg β₂ (by intro w hw; exact Or.inr hw)).2
    exact (hC.union_of_inter_eq_singleton isClosed_sphere hc₁.isClosed hiC₁ h1)
      |>.union_of_inter_eq_singleton (isClosed_sphere.union hc₁.isClosed) hc₂.isClosed hiC₂ h2

end NonSeparation

section Crosscut

theorem disc_diff_isOpen {σ : Set ℂ} (hσ : IsClosed σ) : IsOpen (disc \ σ) :=
  isOpen_ball.sdiff hσ

theorem mem_component_of_mem_closure {σ : Set ℂ} (hσ : IsClosed σ) {z y : ℂ}
    (hy : y ∈ closure (connectedComponentIn (disc \ σ) z)) (hyD : y ∈ disc \ σ) :
    y ∈ connectedComponentIn (disc \ σ) z := by
  obtain ⟨x, hx1, hx2⟩ := mem_closure_iff.1 hy _ ((disc_diff_isOpen hσ).connectedComponentIn)
    (mem_connectedComponentIn hyD)
  rw [connectedComponentIn_eq hx2, ← connectedComponentIn_eq hx1]
  exact mem_connectedComponentIn hyD

theorem component_eq_of_mem_closure {σ : Set ℂ} {z z₀ p : ℂ} {r : ℝ}
    (hp : p ∈ closure (connectedComponentIn (disc \ σ) z)) (hr : 0 < r)
    (hsub : ball p r ∩ disc ⊆ connectedComponentIn (disc \ σ) z₀) :
    connectedComponentIn (disc \ σ) z = connectedComponentIn (disc \ σ) z₀ := by
  obtain ⟨y, hy, hyz⟩ := mem_closure_iff.1 hp _ isOpen_ball (mem_ball_self hr)
  have hyD : y ∈ disc := (connectedComponentIn_subset _ _ hyz).1
  rw [connectedComponentIn_eq hyz, ← connectedComponentIn_eq (hsub ⟨hy, hyD⟩)]

theorem component_disjoint {F : Set ℂ} {z₁ z₂ : ℂ} (hz₂ : z₂ ∈ F)
    (hne : z₂ ∉ connectedComponentIn F z₁) :
    Disjoint (connectedComponentIn F z₁) (connectedComponentIn F z₂) := by
  refine disjoint_left.2 fun y hy1 hy2 => hne ?_
  rw [connectedComponentIn_eq hy1, ← connectedComponentIn_eq hy2]
  exact mem_connectedComponentIn hz₂

theorem exists_component_near_arc {σ : Set ℂ} (hσc : IsClosed σ) {θ ℓ : ℝ} (hℓ : 0 < ℓ)
    (hdisj : Disjoint σ (circleArcOpen' θ ℓ)) :
    ∃ z₀ ∈ disc \ σ, ∀ p ∈ circleArcOpen' θ ℓ, ∃ r > 0,
      ball p r ∩ disc ⊆ connectedComponentIn (disc \ σ) z₀ := by
  have hc : Continuous expI' := by unfold expI'; fun_prop

  have hscale : ∀ {q : ℂ}, ‖q‖ = 1 → ∀ {ε : ℝ}, 0 < ε → ε < 2 →
      ((1 - ε / 2 : ℝ) : ℂ) * q ∈ ball q ε ∩ disc := by
    intro q hq ε hε hε2
    constructor
    · rw [mem_ball, dist_eq_norm, show ((1 - ε / 2 : ℝ) : ℂ) * q - q = ((-(ε / 2) : ℝ) : ℂ) * q by
        push_cast; ring, norm_mul, Complex.norm_real, hq, mul_one, Real.norm_eq_abs, abs_neg,
        abs_of_pos (by linarith)]
      linarith
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, hq, mul_one,
        Real.norm_of_nonneg (by linarith)]
      linarith
  have hnorm : ∀ s, ‖expI' s‖ = 1 := fun s => mem_sphere_zero_iff_norm.1 (expI'_mem_circle s)
  have hconv : ∀ q ε, IsPreconnected (ball q ε ∩ disc) := fun q ε =>
    ((convex_ball q ε).inter (convex_ball 0 1)).isPreconnected
  have ht₀ : θ + ℓ / 2 ∈ Ioo θ (θ + ℓ) := ⟨by linarith, by linarith⟩
  set t₀ := θ + ℓ / 2
  have hp₀σ : expI' t₀ ∉ σ := fun h => disjoint_left.1 hdisj h ⟨t₀, ht₀, rfl⟩
  obtain ⟨δ, hδ, hδσ⟩ := Metric.isOpen_iff.1 hσc.isOpen_compl _ hp₀σ
  set δ' := min δ 1
  have hδ' : 0 < δ' := lt_min hδ one_pos
  have hδ'1 : δ' ≤ 1 := min_le_right _ _
  set z₀ := ((1 - δ' / 2 : ℝ) : ℂ) * expI' t₀
  have hz₀ := hscale (hnorm t₀) hδ' (by linarith)
  have hB0 : ball (expI' t₀) δ' ∩ disc ⊆ connectedComponentIn (disc \ σ) z₀ :=
    (hconv _ _).subset_connectedComponentIn hz₀
      fun w hw => ⟨hw.2, hδσ (ball_subset_ball (min_le_left _ _) hw.1)⟩
  refine ⟨z₀, ⟨hz₀.2, hδσ (ball_subset_ball (min_le_left _ _) hz₀.1)⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have hIsub : uIcc t₀ t ⊆ Ioo θ (θ + ℓ) := ordConnected_Ioo.uIcc_subset ht₀ ht
  obtain ⟨ρ, hρ, hρσ⟩ := (isCompact_uIcc.image hc).exists_thickening_subset_open
    hσc.isOpen_compl (by
      rintro _ ⟨s, hs, rfl⟩ h
      exact disjoint_left.1 hdisj h ⟨s, hIsub hs, rfl⟩)
  set ε := min ρ δ'
  have hε : 0 < ε := lt_min hρ hδ'
  have hε2 : ε < 2 := by have := min_le_right ρ δ'; linarith
  have hball : ∀ s ∈ uIcc t₀ t, ball (expI' s) ε ⊆ σᶜ := fun s hs =>
    (ball_subset_ball (min_le_left _ _)).trans
      ((ball_subset_thickening (mem_image_of_mem _ hs) _).trans hρσ)
  have hq₀ : ((1 - ε / 2 : ℝ) : ℂ) * expI' t₀ ∈ connectedComponentIn (disc \ σ) z₀ := by
    have := hscale (hnorm t₀) hε hε2
    exact hB0 ⟨ball_subset_ball (min_le_right _ _) this.1, this.2⟩
  have hT : (fun s => ((1 - ε / 2 : ℝ) : ℂ) * expI' s) '' uIcc t₀ t ⊆
      connectedComponentIn (disc \ σ) z₀ := by
    rw [connectedComponentIn_eq hq₀]
    refine (isPreconnected_uIcc.image _ (continuous_const.mul hc).continuousOn)
      |>.subset_connectedComponentIn ⟨t₀, left_mem_uIcc, rfl⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    have := hscale (hnorm s) hε hε2
    exact ⟨this.2, hball s hs this.1⟩
  have hq := hT ⟨t, right_mem_uIcc, rfl⟩
  refine ⟨ε, hε, ?_⟩
  rw [connectedComponentIn_eq hq]
  exact (hconv _ _).subset_connectedComponentIn (hscale (hnorm t) hε hε2)
    fun w hw => ⟨hw.2, hball t right_mem_uIcc hw.1⟩

theorem disjoint_arcOpen {σ : Set ℂ} {θ ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ < 2 * π)
    (hσD : σ \ {expI' θ, expI' (θ + ℓ)} ⊆ disc) :
    Disjoint σ (circleArcOpen' θ ℓ) ∧ Disjoint σ (circleArcOpen' (θ + ℓ) (2 * π - ℓ)) := by
  have h₁ := endpoints_not_mem_circleArcOpen' (θ := θ) hℓ hℓ'.le
  have h₂ := endpoints_not_mem_circleArcOpen' (θ := θ + ℓ) (by linarith : 0 < 2 * π - ℓ)
    (by linarith)
  rw [show θ + ℓ + (2 * π - ℓ) = θ + 2 * π by ring, expI'_add_two_pi] at h₂
  have key : ∀ A : Set ℂ, A ⊆ circle → expI' θ ∉ A → expI' (θ + ℓ) ∉ A → Disjoint σ A := by
    intro A hAC ha hb
    refine disjoint_left.2 fun w hw hwA => ?_
    by_cases hab : w = expI' θ ∨ w = expI' (θ + ℓ)
    · rcases hab with rfl | rfl
      · exact ha hwA
      · exact hb hwA
    · push Not at hab
      have h1 : ‖w‖ < 1 := mem_ball_zero_iff.1 (hσD ⟨hw, by simp [hab.1, hab.2]⟩)
      have h2 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 (hAC hwA)
      linarith
  exact ⟨key _ ((circleArcOpen'_subset θ ℓ).trans (circleArc'_subset_circle θ ℓ)) h₁.1 h₁.2,
    key _ ((circleArcOpen'_subset _ _).trans (circleArc'_subset_circle _ _)) h₂.2 h₂.1⟩

theorem closure_component_meets_circle {σ : Set ℂ} {a b : ℂ} (hσ : IsArc σ a b)
    (haC : a ∈ circle) (hbC : b ∈ circle) (hσD : σ \ {a, b} ⊆ disc) {z : ℂ} (hz : z ∈ disc \ σ) :
    ∃ p ∈ closure (connectedComponentIn (disc \ σ) z), p ∈ circle ∧ p ∉ ({a, b} : Set ℂ) := by
  have hσc : IsClosed σ := (arc_isCompact hσ).isClosed
  set V := connectedComponentIn (disc \ σ) z
  have hVD : V ⊆ disc \ σ := connectedComponentIn_subset _ _
  by_contra hcon
  push Not at hcon
  have hsub : σᶜ ⊆ V := by
    refine (isPreconnected_compl_arc hσ).subset_of_closure_inter_subset
      (disc_diff_isOpen hσc).connectedComponentIn ⟨z, hz.2, mem_connectedComponentIn hz⟩ ?_
    rintro y ⟨hy, hyσ⟩
    have hyB : y ∈ closedBall (0 : ℂ) 1 := by
      rw [← closure_ball (0 : ℂ) one_ne_zero]
      exact closure_mono (fun w hw => (hVD hw).1) hy
    rcases (mem_closedBall_zero_iff.1 hyB).lt_or_eq with h | h
    · exact mem_component_of_mem_closure hσc hy ⟨mem_ball_zero_iff.2 h, hyσ⟩
    · have := hcon y hy (mem_sphere_zero_iff_norm.2 h)
      rcases this with rfl | rfl
      · exact absurd (arc_left_mem hσ) hyσ
      · exact absurd (arc_right_mem hσ) hyσ
  have h2 : (2 : ℂ) ∉ σ := by
    intro h2σ
    by_cases h : (2 : ℂ) = a ∨ (2 : ℂ) = b
    · rcases h with h | h
      · have := mem_sphere_zero_iff_norm.1 (h ▸ haC); norm_num at this
      · have := mem_sphere_zero_iff_norm.1 (h ▸ hbC); norm_num at this
    · push Not at h
      have := mem_ball_zero_iff.1 (hσD ⟨h2σ, by simp [h.1, h.2]⟩)
      norm_num at this
  have := (hVD (hsub h2)).1
  rw [mem_ball_zero_iff] at this
  norm_num at this

theorem circleArc'_inter_subset {θ ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ < 2 * π) :
    circleArc' θ ℓ ∩ circleArc' (θ + ℓ) (2 * π - ℓ) ⊆ {expI' θ, expI' (θ + ℓ)} := by
  rintro _ ⟨⟨t, ht, rfl⟩, ⟨s, hs, hst⟩⟩
  obtain ⟨n, hn⟩ := expI'_eq_expI' hst
  have hπ := Real.pi_pos
  have h1 : (0 : ℝ) ≤ n * (2 * π) := by linarith [ht.2, hs.1]
  have h2 : (n : ℝ) * (2 * π) ≤ 2 * π := by linarith [ht.1, hs.2]
  have h1' : (0 : ℝ) ≤ n := by nlinarith
  have h2' : (n : ℝ) ≤ 1 := by nlinarith
  have h1'' : (0 : ℤ) ≤ n := by exact_mod_cast h1'
  have h2'' : n ≤ (1 : ℤ) := by exact_mod_cast h2'
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
  · have : t = θ + ℓ := by
      simp only [Int.cast_zero, zero_mul, add_zero] at hn; linarith [ht.2, hs.1]
    rw [this]; exact Or.inr rfl
  · have : t = θ := by
      simp only [Int.cast_one, one_mul] at hn; linarith [ht.1, hs.2]
    rw [this]; exact Or.inl rfl

theorem exists_joinedIn_two {K : Set ℂ} (hK : IsClosed K) (hKB : K ⊆ closedBall 0 1) {p : ℂ}
    (hpC : p ∈ circle) (hpK : p ∉ K) : ∃ ρ > 0, ∀ z ∈ ball p ρ, JoinedIn Kᶜ z 2 := by
  obtain ⟨ρ, hρ, hρK⟩ := Metric.isOpen_iff.1 hK.isOpen_compl p hpK
  have hp1 : ‖p‖ = 1 := mem_sphere_zero_iff_norm.1 hpC
  set ρ' := min ρ 1
  have hρ' : 0 < ρ' := lt_min hρ one_pos
  set u : ℂ := ((1 + ρ' / 2 : ℝ) : ℂ) * p
  have hu1 : 1 < ‖u‖ := by
    rw [norm_mul, Complex.norm_real, hp1, mul_one, Real.norm_of_nonneg (by positivity)]
    linarith
  have huB : u ∈ ball p ρ := by
    rw [mem_ball, dist_eq_norm, show u - p = ((ρ' / 2 : ℝ) : ℂ) * p by
      simp only [u]; push_cast; ring, norm_mul, Complex.norm_real, hp1, mul_one,
      Real.norm_of_nonneg (by positivity)]
    have := min_le_left ρ 1; linarith
  set S : Set ℂ := exp '' {x : ℂ | 0 < x.re}
  have hSc : IsPathConnected S :=
    ((convex_halfSpace_re_gt 0).isPathConnected ⟨1, by simp⟩).image continuous_exp
  have hbig : ∀ w : ℂ, 1 < ‖w‖ → w ∈ S := fun w hw => by
    have hw0 : w ≠ 0 := by rintro rfl; rw [norm_zero] at hw; linarith
    exact ⟨log w, by show 0 < (log w).re; rw [log_re]; exact Real.log_pos hw, exp_log hw0⟩
  have hSK : S ⊆ Kᶜ := by
    rintro _ ⟨x, hx, rfl⟩ hxK
    have h1 := mem_closedBall_zero_iff.1 (hKB hxK)
    rw [norm_exp] at h1
    have h2 := Real.exp_lt_exp.2 (show (0 : ℝ) < x.re from hx)
    rw [Real.exp_zero] at h2
    linarith
  refine ⟨ρ, hρ, fun z hz => ?_⟩
  have h1 : JoinedIn Kᶜ z u :=
    (((convex_ball p ρ).isPathConnected ⟨p, mem_ball_self hρ⟩).joinedIn z hz u huB).mono hρK
  have h2 : JoinedIn Kᶜ u 2 :=
    (hSc.joinedIn u (hbig u hu1) 2 (hbig 2 (by norm_num))).mono hSK
  exact h1.trans h2

theorem joinedIn_of_mem_component {U : Set ℂ} (hU : IsOpen U) {x y : ℂ} (hx : x ∈ U)
    (hy : y ∈ connectedComponentIn U x) : JoinedIn (connectedComponentIn U x) x y :=
  (hU.connectedComponentIn.isConnected_iff_isPathConnected.1
    (isConnected_connectedComponentIn_iff.2 hx)).joinedIn x (mem_connectedComponentIn hx) y hy

theorem not_mem_component_of_sides {σ : Set ℂ} {θ ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ < 2 * π)
    (hσ : IsArc σ (expI' θ) (expI' (θ + ℓ))) (hσD : σ \ {expI' θ, expI' (θ + ℓ)} ⊆ disc)
    {z₁ z₂ : ℂ} (_hz₁ : z₁ ∈ disc \ σ) (_hz₂ : z₂ ∈ disc \ σ)
    (h₁ : ∀ p ∈ circleArcOpen' θ ℓ, ∃ r > 0,
      ball p r ∩ disc ⊆ connectedComponentIn (disc \ σ) z₁)
    (h₂ : ∀ p ∈ circleArcOpen' (θ + ℓ) (2 * π - ℓ), ∃ r > 0,
      ball p r ∩ disc ⊆ connectedComponentIn (disc \ σ) z₂) :
    z₂ ∉ connectedComponentIn (disc \ σ) z₁ := by
  classical
  intro hz₂W
  have hσc : IsClosed σ := (arc_isCompact hσ).isClosed
  obtain ⟨hd₁, hd₂⟩ := disjoint_arcOpen hℓ hℓ' hσD
  have hc : Continuous expI' := by unfold expI'; fun_prop
  set A₁ := circleArc' θ ℓ with hA₁def
  set A₂ := circleArc' (θ + ℓ) (2 * π - ℓ) with hA₂def
  have hA₁c : IsClosed A₁ := (isCompact_Icc.image hc).isClosed
  have hA₂c : IsClosed A₂ := (isCompact_Icc.image hc).isClosed
  have hA₁C : A₁ ⊆ circle := circleArc'_subset_circle _ _
  have hA₂C : A₂ ⊆ circle := circleArc'_subset_circle _ _
  have hinter := circleArc'_inter_subset (θ := θ) hℓ hℓ'
  have hCB : circle ⊆ closedBall (0 : ℂ) 1 := sphere_subset_closedBall
  have hσB : σ ⊆ closedBall 0 1 := by
    intro w hw
    by_cases hwab : w ∈ ({expI' θ, expI' (θ + ℓ)} : Set ℂ)
    · simp only [mem_insert_iff, mem_singleton_iff] at hwab
      rcases hwab with h | h <;> rw [h] <;> exact hCB (expI'_mem_circle _)
    · exact ball_subset_closedBall (hσD ⟨hw, hwab⟩)
  have hdC : ∀ w, w ∈ disc → w ∉ circle := fun w h1 h2 => by
    have h1' : ‖w‖ < 1 := mem_ball_zero_iff.1 h1
    have h2' : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 h2
    linarith
  have he₁ := endpoints_not_mem_circleArcOpen' (θ := θ) hℓ hℓ'.le
  have he₂ := endpoints_not_mem_circleArcOpen' (θ := θ + ℓ) (by linarith : 0 < 2 * π - ℓ)
    (by linarith)
  rw [show θ + ℓ + (2 * π - ℓ) = θ + 2 * π by ring, expI'_add_two_pi] at he₂
  have hp : expI' (θ + ℓ / 2) ∈ circleArcOpen' θ ℓ :=
    ⟨θ + ℓ / 2, ⟨by linarith, by linarith⟩, rfl⟩
  have hq : expI' (θ + ℓ + (2 * π - ℓ) / 2) ∈ circleArcOpen' (θ + ℓ) (2 * π - ℓ) :=
    ⟨θ + ℓ + (2 * π - ℓ) / 2, ⟨by linarith, by linarith⟩, rfl⟩
  set p := expI' (θ + ℓ / 2)
  set q := expI' (θ + ℓ + (2 * π - ℓ) / 2)
  have hpK₂ : p ∉ σ ∪ A₂ := by
    rintro (h | h)
    · exact disjoint_left.1 hd₁ h hp
    · have h' := hinter ⟨circleArcOpen'_subset _ _ hp, h⟩
      simp only [mem_insert_iff, mem_singleton_iff] at h'
      rcases h' with h' | h'
      · exact he₁.1 (h' ▸ hp)
      · exact he₁.2 (h' ▸ hp)
  have hqK₁ : q ∉ σ ∪ A₁ := by
    rintro (h | h)
    · exact disjoint_left.1 hd₂ h hq
    · have h' := hinter ⟨h, circleArcOpen'_subset _ _ hq⟩
      simp only [mem_insert_iff, mem_singleton_iff] at h'
      rcases h' with h' | h'
      · exact he₂.2 (h' ▸ hq)
      · exact he₂.1 (h' ▸ hq)
  obtain ⟨r₁, hr₁, hsub₁⟩ := h₁ p hp
  obtain ⟨r₂, hr₂, hsub₂⟩ := h₂ q hq
  obtain ⟨ρ₁, hρ₁, hJ₁⟩ := exists_joinedIn_two (hσc.union hA₂c)
    (union_subset hσB (hA₂C.trans hCB)) (expI'_mem_circle _) hpK₂
  obtain ⟨ρ₂, hρ₂, hJ₂⟩ := exists_joinedIn_two (hσc.union hA₁c)
    (union_subset hσB (hA₁C.trans hCB)) (expI'_mem_circle _) hqK₁
  obtain ⟨z, hzB, hzD⟩ : (ball p (min r₁ ρ₁) ∩ disc).Nonempty :=
    closure_nonempty_iff.1 ⟨p, mem_closure_ball_inter_disc (expI'_mem_circle _) (lt_min hr₁ hρ₁)⟩
  obtain ⟨z', hz'B, hz'D⟩ : (ball q (min r₂ ρ₂) ∩ disc).Nonempty :=
    closure_nonempty_iff.1 ⟨q, mem_closure_ball_inter_disc (expI'_mem_circle _) (lt_min hr₂ hρ₂)⟩
  have hzW : z ∈ connectedComponentIn (disc \ σ) z₁ :=
    hsub₁ ⟨ball_subset_ball (min_le_left _ _) hzB, hzD⟩
  have hz'W : z' ∈ connectedComponentIn (disc \ σ) z₁ := by
    rw [connectedComponentIn_eq hz₂W]
    exact hsub₂ ⟨ball_subset_ball (min_le_left _ _) hz'B, hz'D⟩

  have hL₂ : HasLogOn (fun w => (w - z) / (w - 2)) (σ ∪ A₂) :=
    hasLogOn_div_of_joinedIn (hJ₁ z (ball_subset_ball (min_le_right _ _) hzB)).symm

  have hWK : ∀ x, connectedComponentIn (disc \ σ) x ⊆ (σ ∪ A₁)ᶜ := fun x w hw => by
    have := connectedComponentIn_subset _ _ hw
    rintro (h | h)
    · exact this.2 h
    · exact hdC w this.1 (hA₁C h)
  have hzz' : JoinedIn (σ ∪ A₁)ᶜ z z' := by
    have := joinedIn_of_mem_component (disc_diff_isOpen hσc)
      (connectedComponentIn_subset _ _ hzW) (y := z')
      (by rw [← connectedComponentIn_eq hzW]; exact hz'W)
    exact this.mono (hWK z)
  have hL₁ : HasLogOn (fun w => (w - z) / (w - 2)) (σ ∪ A₁) :=
    hasLogOn_div_of_joinedIn
      (hzz'.trans (hJ₂ z' (ball_subset_ball (min_le_right _ _) hz'B))).symm

  obtain ⟨F₁, hF₁, hFg₁⟩ := hL₁
  obtain ⟨F₂, hF₂, hFg₂⟩ := hL₂
  have hσpc : IsPreconnected σ := by
    obtain ⟨γ, -, hγ⟩ := hσ
    rw [← hγ]; exact (isConnected_range γ.continuous).isPreconnected
  have ha : expI' θ ∈ σ := arc_left_mem hσ
  set c := F₂ (expI' θ) - F₁ (expI' θ) with hcdef
  have hcσ : ∀ w ∈ σ, F₂ w - F₁ w = c := fun w hw =>
    HasLogOn.sub_eq_const hσpc (hF₂.mono subset_union_left) (hF₁.mono subset_union_left)
      (fun w hw => hFg₂ w (Or.inl hw)) (fun w hw => hFg₁ w (Or.inl hw)) hw ha
  have hc1 : exp c = 1 := by
    have h0 : (expI' θ - z) / (expI' θ - 2) ≠ 0 := by
      exact fun h => exp_ne_zero (F₁ (expI' θ)) ((hFg₁ _ (Or.inl ha)).trans h)
    rw [hcdef, exp_sub, hFg₂ _ (Or.inl ha), hFg₁ _ (Or.inl ha)]
    exact div_self h0
  set H : ℂ → ℂ := fun w => if w ∈ A₂ then F₂ w else F₁ w + c
  have hH₂ : EqOn H F₂ A₂ := fun w hw => by simp only [H, if_pos hw]
  have hH₁ : EqOn H (fun w => F₁ w + c) A₁ := by
    intro w hw
    by_cases hw₂ : w ∈ A₂
    · have hwσ : w ∈ σ := by
        have h' := hinter ⟨hw, hw₂⟩
        simp only [mem_insert_iff, mem_singleton_iff] at h'
        rcases h' with h | h
        · rw [h]; exact arc_left_mem hσ
        · rw [h]; exact arc_right_mem hσ
      simp only [H, if_pos hw₂]
      have := hcσ w hwσ
      linear_combination this
    · simp only [H, if_neg hw₂]
  have hlog : HasLogOn (fun w => (w - z) / (w - 2)) (A₁ ∪ A₂) := by
    refine ⟨H, ContinuousOn.union_of_isClosed
      (((hF₁.mono subset_union_right).add continuousOn_const).congr hH₁)
      ((hF₂.mono subset_union_right).congr hH₂) hA₁c hA₂c, ?_⟩
    rintro w (hw | hw)
    · rw [hH₁ hw, exp_add, hc1, mul_one, hFg₁ w (Or.inr hw)]
    · rw [hH₂ hw, hFg₂ w (Or.inr hw)]
  have hcirc : circle ⊆ A₁ ∪ A₂ := by
    intro w hw
    by_cases hwab : w ∈ ({expI' θ, expI' (θ + ℓ)} : Set ℂ)
    · left
      simp only [mem_insert_iff, mem_singleton_iff] at hwab
      rcases hwab with h | h
      · rw [h]; exact ⟨θ, ⟨le_rfl, by linarith⟩, rfl⟩
      · rw [h]; exact ⟨θ + ℓ, ⟨by linarith, le_rfl⟩, rfl⟩
    · rcases circle_diff_subset hℓ hℓ' ⟨hw, hwab⟩ with h | h
      · exact Or.inl (circleArcOpen'_subset _ _ h)
      · exact Or.inr (circleArcOpen'_subset _ _ h)
  exact not_hasLogOn_circle_div hzD (by norm_num) (hlog.mono hcirc)

theorem diff_subset_closure_component {σ : Set ℂ} {a b : ℂ} (hσ : IsArc σ a b)
    (haC : a ∈ circle) (hbC : b ∈ circle) (hσD : σ \ {a, b} ⊆ disc) {z y : ℂ}
    (hz : z ∈ disc \ σ) (hy : y ∈ disc \ σ) (hyz : y ∉ connectedComponentIn (disc \ σ) z) :
    σ \ {a, b} ⊆ closure (connectedComponentIn (disc \ σ) z) := by
  classical
  have hσc : IsClosed σ := (arc_isCompact hσ).isClosed
  obtain ⟨p, hinj, rfl⟩ := hσ
  set W := connectedComponentIn (disc \ range p) z with hW
  have hWo : IsOpen W := (disc_diff_isOpen hσc).connectedComponentIn
  rintro w ⟨⟨u, rfl⟩, hwab⟩
  by_contra hwW
  have hu0 : (u : ℝ) ≠ 0 := fun h => hwab (Or.inl (by
    rw [show u = 0 from Subtype.ext h, p.source]))
  have hu1 : (u : ℝ) ≠ 1 := fun h => hwab (Or.inr (by
    rw [show u = 1 from Subtype.ext h, p.target]; rfl))
  set t₀ : ℝ := (u : ℝ) with ht₀def
  have ht₀ : 0 < t₀ ∧ t₀ < 1 := ⟨lt_of_le_of_ne u.2.1 (Ne.symm hu0), lt_of_le_of_ne u.2.2 hu1⟩
  have hO : IsOpen (p.extend ⁻¹' (closure W)ᶜ) :=
    isClosed_closure.isOpen_compl.preimage p.continuous_extend
  have ht₀O : t₀ ∈ p.extend ⁻¹' (closure W)ᶜ := by
    show p.extend u ∉ closure W
    rw [Path.extend_extends']; exact hwW
  obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.1 hO t₀ ht₀O
  set δ' := min δ (min t₀ (1 - t₀)) / 2 with hδ'def
  have hm : 0 < min δ (min t₀ (1 - t₀)) := lt_min hδ (lt_min ht₀.1 (by linarith))
  have hδ'0 : 0 < δ' := by positivity
  have hδ'δ : δ' < δ := by have := min_le_left δ (min t₀ (1 - t₀)); linarith
  have hδ't : δ' < t₀ := by
    have := min_le_right δ (min t₀ (1 - t₀)); have := min_le_left t₀ (1 - t₀); linarith
  have hδ't' : δ' < 1 - t₀ := by
    have := min_le_right δ (min t₀ (1 - t₀)); have := min_le_right t₀ (1 - t₀); linarith
  set β₁ := p.extend '' Icc 0 (t₀ - δ')
  set β₂ := p.extend '' Icc (t₀ + δ') 1
  have hinjE : InjOn p.extend (Icc 0 1) := fun x hx y hy hxy => by
    rw [Path.extend_apply _ hx, Path.extend_apply _ hy] at hxy
    exact congrArg Subtype.val (hinj hxy)
  have hsub₁ : Icc 0 (t₀ - δ') ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl (by linarith)
  have hsub₂ : Icc (t₀ + δ') 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc (by linarith) le_rfl
  have hl₁ := admitsLogs_image_Icc p.continuous_extend.continuousOn (hinjE.mono hsub₁)
  have hl₂ := admitsLogs_image_Icc p.continuous_extend.continuousOn (hinjE.mono hsub₂)
  have hc₁ : IsCompact β₁ := isCompact_Icc.image p.continuous_extend
  have hc₂ : IsCompact β₂ := isCompact_Icc.image p.continuous_extend
  have ha : a ∈ β₁ := ⟨0, ⟨le_rfl, by linarith⟩, p.extend_zero⟩
  have hb : b ∈ β₂ := ⟨1, ⟨by linarith, le_rfl⟩, p.extend_one⟩
  have hβσ : ∀ s ∈ Icc (0 : ℝ) 1, p.extend s ∈ range p := fun s hs =>
    ⟨⟨s, hs⟩, (Path.extend_apply _ hs).symm⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h₁D : β₁ \ {a} ⊆ disc := by
    rintro _ ⟨⟨s, hs, rfl⟩, hsa⟩
    refine hσD ⟨hβσ s (hsub₁ hs), ?_⟩
    rintro (h | h)
    · exact hsa h
    · have := hinjE (hsub₁ hs) h11 (h.trans p.extend_one.symm)
      linarith [hs.2]
  have h₂D : β₂ \ {b} ⊆ disc := by
    rintro _ ⟨⟨s, hs, rfl⟩, hsb⟩
    refine hσD ⟨hβσ s (hsub₂ hs), ?_⟩
    rintro (h | h)
    · have := hinjE (hsub₂ hs) h01 (h.trans p.extend_zero.symm)
      linarith [hs.1]
    · exact hsb h
  have h₁₂ : Disjoint β₁ β₂ := by
    rw [disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨s', hs', hss'⟩
    have := hinjE (hsub₂ hs') (hsub₁ hs) hss'
    linarith [hs.2, hs'.1]
  have hβ : β₁ ∪ β₂ ⊆ range p := by
    rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact hβσ s (hsub₁ hs)
    · exact hβσ s (hsub₂ hs)
  have hpre := isPreconnected_disc_diff hc₁ hc₂ hl₁ hl₂ ha hb haC hbC h₁D h₂D h₁₂
  have hsubW := hpre.subset_of_closure_inter_subset hWo
    ⟨z, ⟨hz.1, fun h => hz.2 (hβ h)⟩, mem_connectedComponentIn hz⟩ ?_
  · exact hyz (hsubW ⟨hy.1, fun h => hy.2 (hβ h)⟩)
  rintro x ⟨hxcl, hxD, hxβ⟩
  by_cases hxσ : x ∈ range p
  · exfalso
    obtain ⟨v, rfl⟩ := hxσ
    have hxe : p.extend v = p v := Path.extend_extends' _ _
    rcases le_or_gt (v : ℝ) (t₀ - δ') with h | h
    · exact hxβ (Or.inl ⟨v, ⟨v.2.1, h⟩, hxe⟩)
    rcases le_or_gt (t₀ + δ') v with h' | h'
    · exact hxβ (Or.inr ⟨v, ⟨h', v.2.2⟩, hxe⟩)
    have hv : (v : ℝ) ∈ ball t₀ δ := by
      rw [Real.ball_eq_Ioo]; constructor <;> linarith
    exact hδO hv (hxe.symm ▸ hxcl)
  · exact mem_component_of_mem_closure hσc hxcl ⟨hxD, hxσ⟩

theorem frontier_component_eq {σ A Ao Bo : Set ℂ} (hσc : IsClosed σ) {z₀ z₂ : ℂ}
    (h₀ : ∀ p ∈ Ao, ∃ r > 0, ball p r ∩ disc ⊆ connectedComponentIn (disc \ σ) z₀)
    (h₂ : ∀ p ∈ Bo, ∃ r > 0, ball p r ∩ disc ⊆ connectedComponentIn (disc \ σ) z₂)
    (hdisj : Disjoint (connectedComponentIn (disc \ σ) z₀) (connectedComponentIn (disc \ σ) z₂))
    (hcirc : circle ⊆ A ∪ Bo) (hAC : A ⊆ circle) (hAoC : Ao ⊆ circle) (hAcl : A ⊆ closure Ao)
    (hσcl : σ ⊆ closure (connectedComponentIn (disc \ σ) z₀)) :
    frontier (connectedComponentIn (disc \ σ) z₀) = σ ∪ A := by
  set V := connectedComponentIn (disc \ σ) z₀
  have hVD : V ⊆ disc \ σ := connectedComponentIn_subset _ _
  have hdC : ∀ w, w ∈ disc → w ∉ circle := fun w h1 h2 => by
    have h1' : ‖w‖ < 1 := mem_ball_zero_iff.1 h1
    have h2' : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 h2
    linarith
  rw [(disc_diff_isOpen hσc).connectedComponentIn.frontier_eq]
  ext x
  constructor
  · rintro ⟨hxcl, hxV⟩
    by_cases hxσ : x ∈ σ
    · exact Or.inl hxσ
    have hxB : x ∈ closedBall (0 : ℂ) 1 := by
      rw [← closure_ball (0 : ℂ) one_ne_zero]
      exact closure_mono (fun w hw => (hVD hw).1) hxcl
    rcases (mem_closedBall_zero_iff.1 hxB).lt_or_eq with h | h
    · exact absurd (mem_component_of_mem_closure hσc hxcl ⟨mem_ball_zero_iff.2 h, hxσ⟩) hxV
    rcases hcirc (mem_sphere_zero_iff_norm.2 h) with hxA | hxB'
    · exact Or.inr hxA
    obtain ⟨r, hr, hsub⟩ := h₂ x hxB'
    obtain ⟨y, hy, hyV⟩ := mem_closure_iff.1 hxcl _ isOpen_ball (mem_ball_self hr)
    exact absurd (hsub ⟨hy, (hVD hyV).1⟩) (disjoint_left.1 hdisj hyV)
  · have hAocl : Ao ⊆ closure V := fun p hp => by
      obtain ⟨r, hr, hsub⟩ := h₀ p hp
      exact closure_mono hsub (mem_closure_ball_inter_disc (hAoC hp) hr)
    rintro (hx | hx)
    · exact ⟨hσcl hx, fun h => (hVD h).2 hx⟩
    · refine ⟨closure_minimal hAocl isClosed_closure (hAcl hx), fun h => ?_⟩
      exact hdC x (hVD h).1 (hAC hx)

theorem crosscut_theorem' {σ : Set ℂ} {θ ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ < 2 * π)
    (hσ : IsArc σ (expI' θ) (expI' (θ + ℓ))) (hσD : σ \ {expI' θ, expI' (θ + ℓ)} ⊆ disc) :
    ∃ z₁ ∈ disc \ σ, ∃ z₂ ∈ disc \ σ,
      Disjoint (connectedComponentIn (disc \ σ) z₁) (connectedComponentIn (disc \ σ) z₂) ∧
      (∀ z ∈ disc \ σ, connectedComponentIn (disc \ σ) z = connectedComponentIn (disc \ σ) z₁ ∨
        connectedComponentIn (disc \ σ) z = connectedComponentIn (disc \ σ) z₂) ∧
      frontier (connectedComponentIn (disc \ σ) z₁) = σ ∪ circleArc' θ ℓ ∧
      frontier (connectedComponentIn (disc \ σ) z₂) = σ ∪ circleArc' (θ + ℓ) (2 * π - ℓ) := by
  have hσc : IsClosed σ := (arc_isCompact hσ).isClosed
  have hℓ₂ : 0 < 2 * π - ℓ := by linarith
  have haC := expI'_mem_circle θ
  have hbC := expI'_mem_circle (θ + ℓ)
  have hend : θ + ℓ + (2 * π - ℓ) = θ + 2 * π := by ring
  obtain ⟨hd₁, hd₂⟩ := disjoint_arcOpen hℓ hℓ' hσD
  obtain ⟨z₁, hz₁, h₁⟩ := exists_component_near_arc hσc hℓ hd₁
  obtain ⟨z₂, hz₂, h₂⟩ := exists_component_near_arc hσc hℓ₂ hd₂
  have hne := not_mem_component_of_sides hℓ hℓ' hσ hσD hz₁ hz₂ h₁ h₂
  have hdisj := component_disjoint hz₂ hne
  have hne' : z₁ ∉ connectedComponentIn (disc \ σ) z₂ := fun h =>
    disjoint_left.1 hdisj (mem_connectedComponentIn hz₁) h
  have hcirc := circle_diff_subset (θ := θ) hℓ hℓ'

  have hAcl : ∀ {θ' ℓ' : ℝ} {z₀ : ℂ}, 0 < ℓ' →
      (∀ p ∈ circleArcOpen' θ' ℓ', ∃ r > 0,
        ball p r ∩ disc ⊆ connectedComponentIn (disc \ σ) z₀) →
      circleArc' θ' ℓ' ⊆ closure (connectedComponentIn (disc \ σ) z₀) := by
    intro θ' ℓ' z₀ hl h p hp
    refine closure_minimal (fun q hq => ?_) isClosed_closure (circleArc'_subset_closure hl hp)
    obtain ⟨r, hr, hsub⟩ := h q hq
    exact closure_mono hsub (mem_closure_ball_inter_disc
      ((circleArcOpen'_subset _ _).trans (circleArc'_subset_circle _ _) hq) hr)
  have hab₁ : ({expI' θ, expI' (θ + ℓ)} : Set ℂ) ⊆ circleArc' θ ℓ := by
    rintro _ (rfl | rfl)
    · exact ⟨θ, ⟨le_rfl, by linarith⟩, rfl⟩
    · exact ⟨θ + ℓ, ⟨by linarith, le_rfl⟩, rfl⟩
  have hab₂ : ({expI' θ, expI' (θ + ℓ)} : Set ℂ) ⊆ circleArc' (θ + ℓ) (2 * π - ℓ) := by
    rintro _ (rfl | rfl)
    · exact ⟨θ + 2 * π, ⟨by linarith, by linarith⟩, expI'_add_two_pi θ⟩
    · exact ⟨θ + ℓ, ⟨le_rfl, by linarith⟩, rfl⟩
  have hσcl : ∀ {z₀ y : ℂ} (A : Set ℂ), z₀ ∈ disc \ σ → y ∈ disc \ σ →
      y ∉ connectedComponentIn (disc \ σ) z₀ → ({expI' θ, expI' (θ + ℓ)} : Set ℂ) ⊆ A →
      A ⊆ closure (connectedComponentIn (disc \ σ) z₀) →
      σ ⊆ closure (connectedComponentIn (disc \ σ) z₀) := by
    intro z₀ y A hz₀ hy hyz habA hA w hw
    by_cases hwab : w ∈ ({expI' θ, expI' (θ + ℓ)} : Set ℂ)
    · exact hA (habA hwab)
    · exact diff_subset_closure_component hσ haC hbC hσD hz₀ hy hyz ⟨hw, hwab⟩
  refine ⟨z₁, hz₁, z₂, hz₂, hdisj, fun z hz => ?_, ?_, ?_⟩
  · obtain ⟨p, hpcl, hpC, hpab⟩ := closure_component_meets_circle hσ haC hbC hσD hz
    rcases hcirc ⟨hpC, hpab⟩ with hp | hp
    · obtain ⟨r, hr, hsub⟩ := h₁ p hp
      exact Or.inl (component_eq_of_mem_closure hpcl hr hsub)
    · obtain ⟨r, hr, hsub⟩ := h₂ p hp
      exact Or.inr (component_eq_of_mem_closure hpcl hr hsub)
  · refine frontier_component_eq hσc h₁ h₂ hdisj ?_ (circleArc'_subset_circle _ _)
      ((circleArcOpen'_subset _ _).trans (circleArc'_subset_circle _ _))
      (circleArc'_subset_closure hℓ)
      (hσcl _ hz₁ hz₂ hne hab₁ (hAcl hℓ h₁))
    intro w hw
    by_cases hwab : w ∈ ({expI' θ, expI' (θ + ℓ)} : Set ℂ)
    · exact Or.inl (hab₁ hwab)
    · rcases hcirc ⟨hw, hwab⟩ with h | h
      · exact Or.inl (circleArcOpen'_subset _ _ h)
      · exact Or.inr h
  · refine frontier_component_eq hσc h₂ h₁ hdisj.symm ?_ (circleArc'_subset_circle _ _)
      ((circleArcOpen'_subset _ _).trans (circleArc'_subset_circle _ _))
      (circleArc'_subset_closure hℓ₂)
      (hσcl _ hz₂ hz₁ hne' hab₂ (hAcl hℓ₂ h₂))
    intro w hw
    by_cases hwab : w ∈ ({expI' θ, expI' (θ + ℓ)} : Set ℂ)
    · exact Or.inl (hab₂ hwab)
    · rcases hcirc ⟨hw, hwab⟩ with h | h
      · exact Or.inr h
      · exact Or.inl (circleArcOpen'_subset _ _ h)

end Crosscut

end JordanCrosscut

end TJK
end

/- Module TJK.Plane.Basic -/
section
namespace TJK

open _root_.Set Filter Topology Metric Function

section Arcs

variable {E : Type*} [TopologicalSpace E] {E' : Type*} [TopologicalSpace E']

theorem IsArc.isCompact {γ : Set E} {a b : E} (h : IsArc γ a b) : IsCompact γ := by
  obtain ⟨q, -, rfl⟩ := h
  exact isCompact_range q.continuous

theorem IsArcAt.subset {Ω : Set E} {x : E} {γ : Set E} (h : IsArcAt Ω x γ) : γ ⊆ insert x Ω :=
  fun z hz => by
    obtain ⟨b, -, hΩ⟩ := h
    by_cases hzx : z = x
    · exact Or.inl hzx
    · exact Or.inr (hΩ ⟨hz, hzx⟩)

theorem Path.injOn_extend_of_injective {a b : E} {q : Path a b} (hq : Injective q) :
    InjOn q.extend (Icc 0 1) := fun x hx y hy hxy => by
  rw [q.extend_apply hx, q.extend_apply hy] at hxy
  exact congrArg Subtype.val (hq hxy)

theorem IsArc.initial {a b : E} {q : Path a b} (hq : Injective q) {δ : ℝ} (h0 : 0 < δ)
    (h1 : δ ≤ 1) : IsArc (q.extend '' Icc 0 δ) a (q.extend δ) := by
  have hm : ∀ s : unitInterval, δ * (s : ℝ) ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨mul_nonneg h0.le s.2.1, by nlinarith [s.2.1, s.2.2]⟩
  refine ⟨⟨⟨fun s => q.extend (δ * s),
    q.continuous_extend.comp (continuous_const.mul continuous_subtype_val)⟩, by simp, by simp⟩,
    ?_, ?_⟩
  · intro s t hst
    have := Path.injOn_extend_of_injective hq (hm s) (hm t) hst
    exact Subtype.ext (mul_left_cancel₀ h0.ne' this)
  · ext z
    simp only [Path.coe_mk_mk, mem_range, mem_image]
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨δ * s, ⟨(hm s).1, by nlinarith [s.2.2]⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨⟨t / δ, div_nonneg ht.1 h0.le, (div_le_one h0).2 ht.2⟩, ?_⟩
      simp only
      rw [mul_div_cancel₀ _ h0.ne']

end Arcs

section PathArc

variable {E : Type*} [TopologicalSpace E] [T2Space E]

end PathArc

section Cluster

variable {E : Type*} [TopologicalSpace E] [T2Space E] {Y : Type*} [TopologicalSpace Y]
  {Ω : Set E} {x : E} {γ : Set E}

end Cluster

section Transfer

variable {E : Type*} [TopologicalSpace E] [T2Space E] {E' : Type*} [TopologicalSpace E']
  [T2Space E']

omit [T2Space E] [T2Space E'] in

theorem Path.exists_map_of_injOn {a b : E} (q : Path a b) (hq : Injective q) {ψ : E → E'}
    (hc : ContinuousOn ψ (range q)) (hi : InjOn ψ (range q)) :
    ∃ q' : Path (ψ a) (ψ b), Injective q' ∧ range q' = ψ '' range q ∧
      q'.extend = ψ ∘ q.extend := by
  refine ⟨⟨⟨ψ ∘ q, hc.comp_continuous q.continuous fun t => mem_range_self t⟩, by simp, by simp⟩,
    fun s t hst => hq (hi (mem_range_self s) (mem_range_self t) hst), ?_, ?_⟩
  · ext z; simp [range_comp]
  · funext t
    simp only [Path.extend, comp_apply]
    rfl

omit [T2Space E] [T2Space E'] in
theorem IsArc.image {γ : Set E} {a b : E} (h : IsArc γ a b) {ψ : E → E'} (hc : ContinuousOn ψ γ)
    (hi : InjOn ψ γ) : IsArc (ψ '' γ) (ψ a) (ψ b) := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨q', hq', hr, -⟩ := Path.exists_map_of_injOn q hq hc hi
  exact ⟨q', hq', hr⟩

omit [T2Space E] [T2Space E'] in
theorem IsArcAt.image {Ω : Set E} {Ω' : Set E'} {x : E} {γ : Set E} (h : IsArcAt Ω x γ)
    {ψ : E → E'} (hc : ContinuousOn ψ γ) (hi : InjOn ψ γ) (hΩ : MapsTo ψ Ω Ω') :
    IsArcAt Ω' (ψ x) (ψ '' γ) := by
  obtain ⟨b, hb, hγΩ⟩ := h
  refine ⟨ψ b, hb.image hc hi, ?_⟩
  rintro _ ⟨⟨z, hz, rfl⟩, hzx⟩
  exact hΩ (hγΩ ⟨hz, fun h => hzx (by rw [mem_singleton_iff] at h ⊢; rw [h])⟩)

namespace IsChart

omit [T2Space E] [T2Space E']

variable {e : PartialHomeomorph E E'} {Ω B : Set E} {Ω' B' : Set E'}

end IsChart

variable {e : PartialHomeomorph E E'} {Ω B : Set E} {Ω' B' : Set E'}

end Transfer

section Charts

open Complex

open scoped Real

end Charts

section StripExp

open Complex

open scoped Real

end StripExp

section DiscGeometry

open Complex MeasureTheory

open scoped Real

noncomputable def expI (t : ℝ) : ℂ := Complex.exp (t * I)

theorem norm_expI (t : ℝ) : ‖expI t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

theorem expI_mem_circle (t : ℝ) : expI t ∈ circle := mem_sphere_zero_iff_norm.2 (norm_expI t)

theorem expI_add (s t : ℝ) : expI (s + t) = expI s * expI t := by
  rw [expI, expI, expI, ← Complex.exp_add]; push_cast; ring_nf

theorem expI_add_int_mul (t : ℝ) (k : ℤ) : expI (t + k * (2 * π)) = expI t := by
  have : expI (k * (2 * π)) = 1 := by
    rw [expI, show ((k * (2 * π) : ℝ) : ℂ) * I = k * (2 * π * I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  rw [expI_add, this, mul_one]

theorem expI_arg {x : ℂ} (hx : ‖x‖ = 1) : expI (arg x) = x := by
  have := Complex.norm_mul_exp_arg_mul_I x
  rwa [hx, ofReal_one, one_mul] at this

def circleArc (θ ℓ : ℝ) : Set ℂ := expI '' Icc θ (θ + ℓ)

theorem circleArc_subset_circle (θ ℓ : ℝ) : circleArc θ ℓ ⊆ circle := by
  rintro _ ⟨t, -, rfl⟩; exact expI_mem_circle t

theorem left_mem_circleArc {θ ℓ : ℝ} (hℓ : 0 ≤ ℓ) : expI θ ∈ circleArc θ ℓ :=
  ⟨θ, ⟨le_rfl, by linarith⟩, rfl⟩

theorem right_mem_circleArc {θ ℓ : ℝ} (hℓ : 0 ≤ ℓ) : expI (θ + ℓ) ∈ circleArc θ ℓ :=
  ⟨θ + ℓ, ⟨by linarith, le_rfl⟩, rfl⟩

end DiscGeometry

section Crosscut

open scoped Real

theorem crosscut_theorem {σ : Set ℂ} {θ ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ < 2 * π)
    (hσ : IsArc σ (expI θ) (expI (θ + ℓ))) (hσD : σ \ {expI θ, expI (θ + ℓ)} ⊆ disc) :
    ∃ z₁ ∈ disc \ σ, ∃ z₂ ∈ disc \ σ,
      Disjoint (connectedComponentIn (disc \ σ) z₁) (connectedComponentIn (disc \ σ) z₂) ∧
      (∀ z ∈ disc \ σ, connectedComponentIn (disc \ σ) z = connectedComponentIn (disc \ σ) z₁ ∨
        connectedComponentIn (disc \ σ) z = connectedComponentIn (disc \ σ) z₂) ∧
      frontier (connectedComponentIn (disc \ σ) z₁) = σ ∪ circleArc θ ℓ ∧
      frontier (connectedComponentIn (disc \ σ) z₂) = σ ∪ circleArc (θ + ℓ) (2 * π - ℓ) :=
  JordanCrosscut.crosscut_theorem' hℓ hℓ' hσ hσD

theorem closure_inter_circle_of_frontier {σ U : Set ℂ} {θ ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hσD : σ \ {expI θ, expI (θ + ℓ)} ⊆ disc) (hU : U ⊆ disc)
    (hfr : frontier U = σ ∪ circleArc θ ℓ) :
    closure U ∩ circle = circleArc θ ℓ ∧ σ ⊆ closure U := by
  have hcl : closure U = interior U ∪ frontier U := by
    rw [frontier, union_sdiff_cancel interior_subset_closure]
  have hdc : Disjoint disc circle := disjoint_left.2 fun z h1 h2 => by
    have h1' : ‖z‖ < 1 := mem_ball_zero_iff.1 h1
    have h2' : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 h2
    linarith
  refine ⟨?_, fun z hz => hcl ▸ Or.inr (hfr ▸ Or.inl hz)⟩
  ext z
  constructor
  · rintro ⟨hz, hzC⟩
    rw [hcl] at hz
    rcases hz with hz | hz
    · exact absurd hzC (disjoint_left.1 hdc (hU (interior_subset hz)))
    · rw [hfr] at hz
      rcases hz with hz | hz
      · by_cases hab : z = expI θ ∨ z = expI (θ + ℓ)
        · rcases hab with rfl | rfl
          · exact left_mem_circleArc hℓ
          · exact right_mem_circleArc hℓ
        · push Not at hab
          exact absurd hzC (disjoint_left.1 hdc (hσD ⟨hz, by simp [hab.1, hab.2]⟩))
      · exact hz
  · intro hz
    exact ⟨hcl ▸ Or.inr (hfr ▸ Or.inr hz), circleArc_subset_circle θ ℓ hz⟩

end Crosscut

end TJK
end

/- Module TJK.Plane.Crosscut -/
section
namespace TJK

open _root_.Set Filter Topology Metric Function Complex

open scoped Real

section ArcInterior

variable {E : Type*} [TopologicalSpace E]

end ArcInterior

theorem expI_eq_expI_iff {s t : ℝ} : expI s = expI t ↔ ∃ k : ℤ, s = t + k * (2 * π) := by
  rw [expI, expI, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have := congrArg Complex.im hk
    simp at this
    linarith
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; ring⟩

theorem int_eq_zero_of_mul_two_pi_mem {k : ℤ} (h1 : -(2 * π) < k * (2 * π))
    (h2 : k * (2 * π) < 2 * π) : k = 0 := by
  have hp := Real.two_pi_pos
  have a1 : (k : ℝ) < 1 := by nlinarith
  have a2 : (-1 : ℝ) < k := by nlinarith
  have b1 : k < 1 := by exact_mod_cast a1
  have b2 : -1 < k := by exact_mod_cast a2
  omega

theorem expI_injOn_Ico (c : ℝ) : InjOn expI (Ico c (c + 2 * π)) := by
  intro s hs t ht hst
  obtain ⟨k, hk⟩ := expI_eq_expI_iff.1 hst
  have : k = 0 := int_eq_zero_of_mul_two_pi_mem (by linarith [hs.1, ht.2]) (by linarith [hs.2, ht.1])
  rw [hk, this]; simp

theorem crosscut_components {σ : Set ℂ} {θ ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ < 2 * π)
    (hσ : IsArc σ (expI θ) (expI (θ + ℓ))) (hσD : σ \ {expI θ, expI (θ + ℓ)} ⊆ disc) :
    ∃ U V : Set ℂ, IsOpen U ∧ IsOpen V ∧ IsConnected U ∧ IsConnected V ∧ Disjoint U V ∧
      disc \ σ = U ∪ V ∧ closure U ∩ circle = circleArc θ ℓ ∧
      closure V ∩ circle = circleArc (θ + ℓ) (2 * π - ℓ) ∧ σ ⊆ closure U ∧ σ ⊆ closure V := by
  obtain ⟨z₁, hz₁, z₂, hz₂, hdisj, hcov, hfr₁, hfr₂⟩ := crosscut_theorem hℓ hℓ' hσ hσD
  have ho : IsOpen (disc \ σ) := isOpen_ball.sdiff hσ.isCompact.isClosed
  have hsub : ∀ z, connectedComponentIn (disc \ σ) z ⊆ disc := fun z =>
    (connectedComponentIn_subset _ _).trans sdiff_subset
  obtain ⟨h1, h1'⟩ := closure_inter_circle_of_frontier hℓ.le hσD (hsub z₁) hfr₁
  have hσD' : σ \ {expI (θ + ℓ), expI (θ + ℓ + (2 * π - ℓ))} ⊆ disc := by
    have : expI (θ + ℓ + (2 * π - ℓ)) = expI θ := by
      rw [show θ + ℓ + (2 * π - ℓ) = θ + ((1 : ℤ) : ℝ) * (2 * π) by push_cast; ring,
        expI_add_int_mul]
    rw [this, pair_comm]; exact hσD
  obtain ⟨h2, h2'⟩ := closure_inter_circle_of_frontier (by linarith) hσD' (hsub z₂) hfr₂
  refine ⟨_, _, ho.connectedComponentIn, ho.connectedComponentIn,
    isConnected_connectedComponentIn_iff.2 hz₁, isConnected_connectedComponentIn_iff.2 hz₂, hdisj,
    ?_, h1, h2, h1', h2'⟩
  ext z
  constructor
  · intro hz
    rcases hcov z hz with h | h
    · exact Or.inl (h ▸ mem_connectedComponentIn hz)
    · exact Or.inr (h ▸ mem_connectedComponentIn hz)
  · rintro (h | h) <;> exact connectedComponentIn_subset _ _ h

end TJK
end

/- Module AnnularSeparation -/
section
namespace OMA.S_mo_128912.Geometry

open Set Metric TJK

open scoped Convex

theorem crosscut_meets_opposite_boundary_traces {θ ℓ : ℝ} (hℓ : 0 < ℓ)
    (hℓ' : ℓ < 2 * Real.pi)
    (δ : Path (expI θ) (expI (θ + ℓ)))
    (hδ : range δ \ {expI θ, expI (θ+ℓ)} ⊆ disc)
    {K : Set ℂ} (hK : IsPreconnected K) (hKD : K ⊆ disc) {p q : ℂ}
    (hp : p ∈ closure K) (hq : q ∈ closure K) (hpC : p ∈ circle) (hqC : q ∈ circle)
    (hpopp : p ∉ circleArc (θ+ℓ) (2*Real.pi-ℓ)) (hqopp : q ∉ circleArc θ ℓ) :
    (K ∩ range δ).Nonempty := by
  classical
  have hne : expI θ ≠ expI (θ+ℓ) := by
    intro e
    have h := expI_injOn_Ico θ
      (show θ ∈ Ico θ (θ + 2*Real.pi) from ⟨le_rfl, by linarith [Real.pi_pos]⟩)
      (show θ+ℓ ∈ Ico θ (θ + 2*Real.pi) from ⟨by linarith, by linarith⟩) e
    linarith
  obtain ⟨σ, hs, harc⟩ := TJK.exists_arc_in_path' δ hne
  have hsD : σ \ {expI θ, expI (θ+ℓ)} ⊆ disc := fun _ h => hδ ⟨hs h.1, h.2⟩
  obtain ⟨U, V, hU, hV, _, _, hd, huv, hUc, hVc, _, _⟩ :=
    TJK.crosscut_components hℓ hℓ' harc hsD
  by_contra hmiss
  have hcov : K ⊆ U ∪ V := by
    rw [← huv]
    exact fun z hz => ⟨hKD hz, fun hσ => hmiss ⟨z, hz, hs hσ⟩⟩
  rcases hK.subset_or_subset hU hV hd hcov with hleft | hright
  · apply hqopp
    rw [← hUc]
    exact ⟨closure_mono hleft hq, hqC⟩
  · apply hpopp
    rw [← hVc]
    exact ⟨closure_mono hright hp, hpC⟩

end OMA.S_mo_128912.Geometry
end

/- Module ArmClipping -/
section
namespace OMA.S_mo_128912.Geometry

open Set Metric

open scoped unitInterval

theorem clip_continuous_levels (g : unitInterval → ℝ) (hg : Continuous g)
    {r R : ℝ} (hr : g 0 ≤ r) (hgap : r < R) (hR : R ≤ g 1) :
    ∃ a b : unitInterval, a < b ∧ g a = r ∧ g b = R ∧
      ∀ t ∈ Icc a b, r ≤ g t ∧ g t ≤ R := by
  let T := {t : unitInterval | g t = R}
  have hT : IsCompact T := (isClosed_eq hg continuous_const).isCompact
  have hnT : T.Nonempty := by
    obtain ⟨z, hz⟩ := intermediate_value_univ (0 : unitInterval) 1 hg
      (show R ∈ Icc (g 0) (g 1) from ⟨hr.trans hgap.le, hR⟩)
    exact ⟨z, hz⟩
  obtain ⟨b, hbT, hfirst⟩ := hT.exists_isLeast hnT
  change g b = R at hbT
  let U := Icc (0 : unitInterval) b ∩ {t | g t = r}
  have hU : IsCompact U := isCompact_Icc.inter_right (isClosed_eq hg continuous_const)
  have hnU : U.Nonempty := by
    have hm : r ∈ Icc (g 0) (g b) := ⟨hr, hbT ▸ hgap.le⟩
    obtain ⟨a, ha, he⟩ := intermediate_value_Icc (show (0 : unitInterval) ≤ b from bot_le)
      hg.continuousOn hm
    exact ⟨a, ha, he⟩
  obtain ⟨a, ha, hlast⟩ := hU.exists_isGreatest hnU
  obtain ⟨haI, har⟩ := ha
  have hab : a < b := haI.2.lt_of_ne (fun h => by subst a; change g b = r at har; linarith)
  refine ⟨a, b, hab, har, hbT, ?_⟩
  intro t ht
  constructor
  · by_contra! hlt
    have hm : r ∈ Icc (g t) (g b) := ⟨hlt.le, hbT ▸ hgap.le⟩
    obtain ⟨z, hz, hez⟩ := intermediate_value_Icc ht.2 hg.continuousOn hm
    have hza := hlast (show z ∈ U from ⟨⟨bot_le, hz.2⟩, hez⟩)
    have hta : t = a := le_antisymm (hz.1.trans hza) ht.1
    rw [hta] at hlt
    change g a = r at har
    linarith
  · by_contra! hgt
    have hm : R ∈ Icc (g 0) (g t) := ⟨hr.trans hgap.le, hgt.le⟩
    obtain ⟨z, hz, hez⟩ := intermediate_value_Icc (show (0 : unitInterval) ≤ t from bot_le)
      hg.continuousOn hm
    have hbz := hfirst (show z ∈ T from hez)
    have htb : t = b := le_antisymm ht.2 (hbz.trans hz.2)
    rw [htb, hbT] at hgt
    exact lt_irrefl _ hgt

end OMA.S_mo_128912.Geometry
end

/- Module PoissonPaths -/
section
namespace OMA.S_mo_128912.PoissonPaths

open MeasureTheory ProbabilityTheory Set

open scoped ENNReal NNReal BigOperators

private instance (lam : ℝ≥0) : IsProbabilityMeasure (cellLaw lam) := by
  unfold cellLaw
  infer_instance

theorem poisson_tail_le (lam : ℝ≥0) (r : ℕ) :
    poissonMeasure lam (Ici r) ≤ (lam : ℝ≥0∞) ^ r := by
  have sets : Ici r = ⋃ j : ℕ, ({j + r} : Set ℕ) := by
    ext k
    simp only [mem_Ici, mem_iUnion, mem_singleton_iff]
    constructor
    · exact fun hk => ⟨k-r, by omega⟩
    · rintro ⟨j, rfl⟩
      omega
  have allNat : (⋃ j : ℕ, ({j} : Set ℕ)) = Set.univ := by ext k; simp
  have mass : (∑' j : ℕ, poissonMeasure lam {j}) = 1 := by
    calc
      _ = poissonMeasure lam (⋃ j : ℕ, ({j} : Set ℕ)) :=
        (measure_iUnion (fun i j h => Set.disjoint_singleton.mpr h) (fun j => measurableSet_singleton j)).symm
      _ = 1 := by rw [allNat, measure_univ]
  calc
    poissonMeasure lam (Ici r) ≤ ∑' j : ℕ, poissonMeasure lam {j + r} := by
      rw [sets]
      apply measure_iUnion_le
    _ ≤ ∑' j : ℕ, (lam : ℝ≥0∞)^r * poissonMeasure lam {j} := by
      apply ENNReal.tsum_le_tsum
      intro j
      rw [poissonMeasure_singleton, poissonMeasure_singleton,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [pow_add]
      have fac : (j.factorial : ℝ) ≤ ((j + r).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.le_add_right _ _)
      calc
        _ ≤ Real.exp (-(lam : ℝ)) * ((lam : ℝ)^j * (lam : ℝ)^r) / j.factorial := by
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) fac
        _ = _ := by ring
    _ = _ := by rw [ENNReal.tsum_mul_left, mass, mul_one]

def demand {n : ℕ} (c : Fin n → Cell) : Set Sample :=
  ((Finset.univ.image c : Finset Cell) : Set Cell).pi (fun z =>
    {u : CellSample | (Finset.univ.filter fun i => c i = z).card ≤ u.1})

theorem cellLaw_count (lam : ℝ≥0) (k : ℕ) :
    cellLaw lam {u : CellSample | k ≤ u.1} = poissonMeasure lam (Ici k) := by
  change cellLaw lam (Prod.fst ⁻¹' (Ici k)) = _
  rw [← Set.prod_univ, cellLaw, Measure.prod_prod, measure_univ, mul_one]

theorem empty_cells_probability (lam : ℝ≥0) (F : Finset Cell) :
    processLaw lam {ω | ∀ z ∈ F, (ω z).1 = 0} =
      (ENNReal.ofReal (Real.exp (-(lam : ℝ))))^F.card := by
  let U : Set CellSample := Prod.fst ⁻¹' ({0} : Set ℕ)
  have hU : MeasurableSet U := measurable_fst (measurableSet_singleton _)
  have hval : cellLaw lam U = ENNReal.ofReal (Real.exp (-(lam : ℝ))) := by
    dsimp only [U]
    rw [← Set.prod_univ, cellLaw, Measure.prod_prod, measure_univ, mul_one, poissonMeasure_singleton]
    simp
  change (Measure.infinitePi (fun _ : Cell => cellLaw lam)) ((F : Set Cell).pi (fun _ => U)) = _
  rw [Measure.infinitePi_pi (fun _ : Cell => cellLaw lam) (s := F) (t := fun _ => U) (fun _ _ => hU)]
  simp [hval]

theorem measure_demand_le (lam : ℝ≥0) {n : ℕ} (c : Fin n → Cell) :
    processLaw lam (demand c) ≤ (lam : ℝ≥0∞)^n := by
  classical
  let S := Finset.univ.image c
  let count := fun z => (Finset.univ.filter fun i => c i = z).card
  have total : ∑ z ∈ S, count z = n := by
    simpa [S, count] using
      (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin n)))
        (t := S) (g := c) (fun i _ => Finset.mem_image_of_mem c (Finset.mem_univ i))
        (fun _ => (1 : ℕ)))
  let U := fun z => {u : CellSample | count z ≤ u.1}
  have hU (z : Cell) : MeasurableSet (U z) :=
    measurable_fst (measurableSet_Ici (a := count z))
  change (Measure.infinitePi (fun _ : Cell => cellLaw lam)) ((S : Set Cell).pi U) ≤ _
  rw [Measure.infinitePi_pi (fun _ : Cell => cellLaw lam) (s := S) (t := U) (fun z _ => hU z)]
  calc
    _ ≤ ∏ z ∈ S, (lam : ℝ≥0∞)^(count z) := by
      apply Finset.prod_le_prod'
      intro z _
      change cellLaw lam {u : CellSample | count z ≤ u.1} ≤ _
      rw [cellLaw_count]
      exact poisson_tail_le _ _
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum, total]

noncomputable def steps (z : Cell) : Finset Cell :=
  (Finset.Icc (z.1-1) (z.1+1)) ×ˢ (Finset.Icc (z.2-1) (z.2+1))

@[simp] theorem card_steps (z : Cell) : (steps z).card = 9 := by
  simp only [steps, Finset.card_product, Int.card_Icc]
  have h (a : ℤ) : a + 1 + 1 - (a - 1) = 3 := by ring
  rw [h, h]
  decide

private def prependCell {n : ℕ} (a : Cell) (c : Fin n → Cell) : Fin (n+1) → Cell := Fin.cons a c

noncomputable def traceFamily : (n : ℕ) → Cell → Finset (Fin n → Cell)
  | 0, _ => {fun i => Fin.elim0 i}
  | n+1, z => (steps z).biUnion (fun a => (traceFamily n a).image (prependCell a))

noncomputable abbrev traces (z : Cell) (n : ℕ) := traceFamily n z

theorem card_traces_le (z : Cell) (n : ℕ) : (traces z n).card ≤ 9^n := by
  induction n generalizing z with
  | zero => simp [traces, traceFamily]
  | succ n ih =>
    calc
      (traces z (n+1)).card ≤ ∑ a ∈ steps z, ((traces a n).image (prependCell a)).card := by
        exact (Finset.card_biUnion_le (s := steps z)
          (t := fun a => (traces a n).image (prependCell a)))
      _ ≤ ∑ _a ∈ steps z, 9 ^ n :=
        Finset.sum_le_sum (fun _ _ => Finset.card_image_le.trans (ih _))
      _ = _ := by simp [pow_succ, Nat.mul_comm]

theorem mem_traces_of_steps {n : ℕ} (c : Fin (n+1) → Cell)
    (hc : ∀ i : Fin n, c i.succ ∈ steps (c i.castSucc)) :
    Fin.tail c ∈ traces (c 0) n := by
  induction n with
  | zero =>
    simp only [traces, traceFamily, Finset.mem_singleton]
    exact Subsingleton.elim _ _
  | succ n ih =>
    simp only [traces, traceFamily, Finset.mem_biUnion, Finset.mem_image]
    refine ⟨c 1, hc 0, Fin.tail (Fin.tail c), ih (Fin.tail c) (fun i => hc i.succ), ?_⟩
    exact Fin.cons_self_tail (Fin.tail c)

def InCell (x : Plane) (z : Cell) : Prop :=
  (z.1 : ℝ) ≤ x 0 ∧ x 0 ≤ (z.1 : ℝ) + 1 ∧
  (z.2 : ℝ) ≤ x 1 ∧ x 1 ≤ (z.2 : ℝ) + 1

theorem position_inCell (z : Cell) (u : Mark) : InCell (position z u) z := by
  change ((z.1 : ℝ) ≤ z.1 + (u.1 : ℝ)) ∧
    (z.1 + (u.1 : ℝ) ≤ z.1 + 1) ∧ ((z.2 : ℝ) ≤ z.2 + (u.2 : ℝ)) ∧
    (z.2 + (u.2 : ℝ) ≤ z.2 + 1)
  exact ⟨le_add_of_nonneg_right u.1.2.1, add_le_add_right u.1.2.2 _,
    le_add_of_nonneg_right u.2.2.1, add_le_add_right u.2.2.2 _⟩

private theorem coord_step {a b : ℤ} {x y : ℝ} (hx : (a : ℝ) ≤ x)
    (hx' : x ≤ (a : ℝ) + 1) (hy : (b : ℝ) ≤ y) (hy' : y ≤ (b : ℝ) + 1)
    (hd : |x-y| < 1) : a-1 ≤ b ∧ b ≤ a+1 := by
  rcases abs_lt.mp hd with ⟨hl, hu⟩
  have h1 : (a : ℝ) - 2 < b := by linarith
  have h2 : (b : ℝ) < a + 2 := by linarith
  have h3 : a - 2 < b := by exact_mod_cast h1
  have h4 : b < a + 2 := by exact_mod_cast h2
  omega

theorem cell_step_of_dist {x y : Plane} {a b : Cell} (hx : InCell x a)
    (hy : InCell y b) (hd : dist x y < 1) : b ∈ steps a := by
  have h (i : Fin 2) : |x i - y i| < 1 := by
    rw [← Real.dist_eq]
    exact (PiLp.dist_apply_le x y i).trans_lt hd
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (coord_step hx.1 hx.2.1 hy.1 hy.2.1 (h 0)),
    Finset.mem_Icc.mpr (coord_step hx.2.2.1 hx.2.2.2 hy.2.2.1 hy.2.2.2 (h 1))⟩

theorem trace_of_points {n : ℕ} (ω : Sample) (v : Fin (n+1) → Plane)
    (hzero : v 0 = 0) (hinj : Function.Injective v)
    (hs : ∀ i : Fin n, v i.succ ∈ sites ω)
    (hd : ∀ i : Fin n, dist (v i.castSucc) (v i.succ) < 1) :
    ∃ c ∈ traces (0,0) n, ω ∈ demand c := by
  classical
  choose c j hj hp using hs
  let C : Fin (n+1) → Cell := Fin.cons (0,0) c
  have hc (i : Fin (n+1)) : InCell (v i) (C i) := by
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [hzero, C, InCell]
    · rw [hp k]
      simpa [C] using position_inCell (c k) ((ω (c k)).2 (j k))
  refine ⟨c, ?_, ?_⟩
  · simpa [C] using mem_traces_of_steps C (fun i => cell_step_of_dist (hc _) (hc _) (hd i))
  · intro z _
    change (Finset.univ.filter fun i => c i = z).card ≤ (ω z).1
    rw [← Finset.card_range ((ω z).1)]
    apply Finset.card_le_card_of_injOn j
    · intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      apply Finset.mem_range.mpr
      simpa [hi'] using hj i
    · intro i hi k hk hij
      have hi' := (Finset.mem_filter.mp hi).2
      have hk' := (Finset.mem_filter.mp hk).2
      apply Fin.succ_injective
      apply hinj
      rw [hp i, hp k, hi', hk', hij]

def longHop (n : ℕ) : Set Sample := {ω | ∃ y, n ≤ (hops (sites ω) y).toNat}

theorem longHop_subset_cylinders (n : ℕ) (hn : 0 < n) :
    longHop n ⊆ ⋃ c ∈ traces (0,0) n, demand c := by
  rintro ω ⟨y, hy⟩
  have hv : y ∈ vertices (sites ω) := by
    by_contra h
    simp [hops, h] at hy
    omega
  let a : vertices (sites ω) := ⟨0, Set.mem_insert _ _⟩
  let b : vertices (sites ω) := ⟨y, hv⟩
  have hd : n ≤ (gilbert (sites ω)).dist a b := by
    simpa [SimpleGraph.dist, hops, a, b, hv] using hy
  obtain ⟨p, hp, hlen⟩ := (SimpleGraph.Reachable.of_dist_ne_zero (by omega :
    (gilbert (sites ω)).dist a b ≠ 0)).exists_path_of_dist
  have hnlen : n ≤ p.length := hlen ▸ hd
  let v : Fin (n+1) → Plane := fun i => (p.getVert i.val).val
  have hzero : v 0 = 0 := by simp [v, a]
  have hi : Function.Injective v := by
    intro i j h
    apply Fin.ext
    apply hp.getVert_injOn (show (i : ℕ) ≤ p.length by omega)
      (show (j : ℕ) ≤ p.length by omega)
    exact Subtype.ext h
  have hsites (i : Fin n) : v i.succ ∈ sites ω := by
    have hv' : v i.succ ∈ vertices (sites ω) := (p.getVert i.succ.val).property
    rcases Set.mem_insert_iff.mp hv' with h|h
    · have he : i.succ = 0 := hi (h.trans hzero.symm)
      exact (Fin.succ_ne_zero _ he).elim
    · exact h
  have hstep (i : Fin n) : dist (v i.castSucc) (v i.succ) < 1 :=
    (p.adj_getVert_succ (show i.val < p.length by omega)).2
  obtain ⟨c, hmem, hc⟩ := trace_of_points ω v hzero hi hsites hstep
  exact Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨hmem, hc⟩⟩

theorem measure_longHop_le (lam : ℝ≥0) (n : ℕ) :
    processLaw lam (longHop n) ≤ (9 * (lam : ℝ≥0∞))^n := by
  classical
  rcases n.eq_zero_or_pos with rfl|hn
  · simpa using (prob_le_one (μ := processLaw lam) (s := longHop 0))
  let T := traces (0,0) n
  calc
    _ ≤ processLaw lam (⋃ c ∈ T, demand c) := measure_mono (longHop_subset_cylinders n hn)
    _ ≤ ∑ c ∈ T, processLaw lam (demand c) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _c ∈ T, (lam : ℝ≥0∞)^n := Finset.sum_le_sum (fun c _ => measure_demand_le lam c)
    _ = (T.card : ℝ≥0∞) * (lam : ℝ≥0∞)^n := by simp
    _ ≤ (9 : ℝ≥0∞)^n * (lam : ℝ≥0∞)^n := by
      gcongr
      exact_mod_cast card_traces_le (0,0) n
    _ = _ := (mul_pow _ _ _).symm

end OMA.S_mo_128912.PoissonPaths
end

/- Module CellMecke -/
section
namespace OMA.S_mo_128912.Mecke

open MeasureTheory ProbabilityTheory Set

open scoped ENNReal NNReal BigOperators

noncomputable abbrev markLaw : Measure Mark := (volume : Measure unitInterval).prod volume

noncomputable abbrev sequenceLaw : Measure (ℕ → Mark) := Measure.infinitePi (fun _ : ℕ => markLaw)

private instance (lam : ℝ≥0) : IsProbabilityMeasure (cellLaw lam) := by
  unfold cellLaw
  infer_instance

theorem resample_preserving {ι α : Type*} [DecidableEq ι] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (i : ι) :
    MeasurePreserving (fun p : (ι → α) × α => Function.update p.1 i p.2)
      ((Measure.infinitePi (fun _ : ι => μ)).prod μ)
      (Measure.infinitePi (fun _ : ι => μ)) := by
  have hm : Measurable (fun p : (ι → α) × α => Function.update p.1 i p.2) :=
    measurable_update'
  refine ⟨hm, Measure.eq_infinitePi _ (fun S T hT => ?_)⟩
  rw [Measure.map_apply hm (.pi S.countable_toSet (fun k _ => hT k))]
  let U := (↑(S.erase i) : Set ι).pi T
  let V := if i ∈ S then T i else Set.univ
  have hbox : (fun p : (ι → α) × α => Function.update p.1 i p.2) ⁻¹' ((S : Set ι).pi T)
      = U ×ˢ V := by
    ext p
    change (∀ j ∈ S, Function.update p.1 i p.2 j ∈ T j) ↔
      (∀ j ∈ S.erase i, p.1 j ∈ T j) ∧ p.2 ∈ V
    constructor
    · intro h
      refine ⟨fun j hj => ?_, ?_⟩
      · simpa only [Function.update_of_ne (Finset.mem_erase.mp hj).1] using h j (Finset.mem_erase.mp hj).2
      · by_cases hi : i ∈ S
        · simpa [V, hi] using h i hi
        · simp [V, hi]
    · rintro ⟨hr, hi⟩ j hj
      by_cases he : j = i
      · subst j
        simpa [V, hj] using hi
      · rw [Function.update_of_ne he]
        exact hr j (Finset.mem_erase.mpr ⟨he, hj⟩)
  rw [hbox, Measure.prod_prod, show Measure.infinitePi (fun _ : ι => μ) U =
    ∏ j ∈ S.erase i, μ (T j) from Measure.infinitePi_pi _ (fun j hj =>
      hT j)]
  by_cases hi : i ∈ S
  · simpa [V, hi, mul_comm] using (Finset.mul_prod_erase S (fun j => μ (T j)) hi)
  · simp [V, hi]

theorem swap_marks_preserving (j n : ℕ) :
    MeasurePreserving (fun m : ℕ → Mark => fun k => m (Equiv.swap j n k)) sequenceLaw sequenceLaw := by
  let e := Equiv.swap j n
  have he := Measure.infinitePi_map_piCongrLeft (fun _ : ℕ => markLaw) e
  refine ⟨by fun_prop, ?_⟩
  convert! he using 2
  funext m k
  simpa [e] using (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ℕ => Mark)
    e m (e k)).symm

abbrev configuration (ω : Sample) (z : Cell) (n : ℕ) (m : ℕ → Mark) : Set Plane :=
  sites (Function.update ω z (n,m))

theorem mem_configuration (ω : Sample) (z : Cell) (n : ℕ) (m : ℕ → Mark) (x : Plane) :
    x ∈ configuration ω z n m ↔
      (∃ j < n, x = position z (m j)) ∨
      ∃ a ≠ z, ∃ j < (ω a).1, x = position a ((ω a).2 j) := by
  constructor
  · rintro ⟨a,j,hj,hx⟩
    by_cases ha : a = z
    · subst a
      exact Or.inl ⟨j, by simpa using hj, by simpa using hx⟩
    · exact Or.inr ⟨a,ha,j, by simpa [Function.update_of_ne ha] using hj,
        by simpa [Function.update_of_ne ha] using hx⟩
  · rintro (⟨j,hj,hx⟩|⟨a,ha,j,hj,hx⟩)
    · exact ⟨z,j, by simpa using hj, by simpa using hx⟩
    · exact ⟨a,j, by simpa [Function.update_of_ne ha] using hj,
        by simpa [Function.update_of_ne ha] using hx⟩

theorem configuration_swap (ω : Sample) (z : Cell) (n j : ℕ) (hj : j ≤ n) (m : ℕ → Mark) :
    configuration ω z (n+1) (fun k => m (Equiv.swap j n k)) =
      configuration ω z (n+1) m := by
  have hbound (k : ℕ) (hk : k < n+1) : Equiv.swap j n k < n+1 := by
    by_cases h1 : k = j
    · subst k; simp
    by_cases h2 : k = n
    · subst k; simpa using Nat.lt_succ_of_le hj
    simpa [Equiv.swap_apply_of_ne_of_ne h1 h2] using hk
  ext x
  rw [mem_configuration, mem_configuration]
  apply or_congr_left
  constructor
  · rintro ⟨k, hk, hx⟩
    exact ⟨_, hbound k hk, hx⟩
  · rintro ⟨k, hk, hx⟩
    exact ⟨_, hbound k hk, by simpa using hx⟩

theorem configuration_insert (ω : Sample) (z : Cell) (n : ℕ) (m : ℕ → Mark) (u : Mark) :
    configuration ω z (n+1) (Function.update m n u) =
      insert (position z u) (configuration ω z n m) := by
  ext x
  rw [Set.mem_insert_iff, mem_configuration, mem_configuration]
  constructor
  · rintro (⟨k,hk,hx⟩|hr)
    · by_cases he : k = n
      · subst k
        exact Or.inl (by simpa using hx)
      · exact Or.inr (Or.inl ⟨k, by omega, by simpa [Function.update_of_ne he] using hx⟩)
    · exact Or.inr (Or.inr hr)
  · rintro (h|⟨k,hk,hx⟩|hr)
    · exact Or.inl ⟨n,by omega,by simpa using h⟩
    · exact Or.inl ⟨k,by omega,by simpa [Function.update_of_ne (Nat.ne_of_lt hk)] using hx⟩
    · exact Or.inr hr

theorem poisson_size_bias (lam : ℝ≥0) (n : ℕ) :
    (((n+1 : ℕ) : ℝ≥0∞) * poissonMeasure lam {n+1}) =
      (lam : ℝ≥0∞) * poissonMeasure lam {n} := by
  rw [poissonMeasure_singleton, poissonMeasure_singleton,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
  rw [← ENNReal.ofReal_natCast (n+1),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

private theorem measurable_fixed (z : Cell) (ω : Sample) (n j : ℕ)
    (F : Mark → Set Plane → ℝ≥0∞)
    (hF : Measurable (fun q : Mark × Sample => F q.1 (sites q.2))) :
    Measurable (fun m : ℕ → Mark => F (m j) (configuration ω z n m)) :=
  hF.comp (show Measurable (fun m : ℕ → Mark => (m j, Function.update ω z (n,m))) by fun_prop)

private theorem measurable_insert_fixed (z : Cell) (ω : Sample) (n : ℕ)
    (F : Mark → Set Plane → ℝ≥0∞)
    (hF : Measurable (fun q : Mark × Sample => F q.1 (sites q.2))) :
    Measurable (fun p : (ℕ → Mark) × Mark =>
      F p.2 (insert (position z p.2) (configuration ω z n p.1))) := by
  have hm := hF.comp (show Measurable (fun p : (ℕ → Mark) × Mark =>
    (p.2, Function.update ω z (n+1, Function.update p.1 n p.2))) by fun_prop)
  change Measurable (fun p : (ℕ → Mark) × Mark => F p.2 (configuration ω z (n+1) (Function.update p.1 n p.2))) at hm
  simpa only [configuration_insert] using hm

theorem fixed_count_insertion (z : Cell) (ω : Sample) (n : ℕ)
    (F : Mark → Set Plane → ℝ≥0∞)
    (hF : Measurable (fun q : Mark × Sample => F q.1 (sites q.2))) :
    (∫⁻ m, ∑ j ∈ Finset.range (n+1), F (m j) (configuration ω z (n+1) m) ∂sequenceLaw)
    = ((n+1 : ℕ) : ℝ≥0∞) * ∫⁻ m, ∫⁻ u, F u (insert (position z u) (configuration ω z n m))
      ∂markLaw ∂sequenceLaw := by
  let f := fun j (m : ℕ → Mark) => F (m j) (configuration ω z (n+1) m)
  have hm (j) : Measurable (f j) := measurable_fixed z ω _ j F hF
  have hswap (j) (hj : j ≤ n) :
      (∫⁻ m, f j m ∂sequenceLaw) = ∫⁻ m, f n m ∂sequenceLaw := by
    rw [← (swap_marks_preserving j n).lintegral_comp (hm j)]
    apply lintegral_congr
    intro m
    simp [f, configuration_swap ω z n j hj]
  have hlast : (∫⁻ m, f n m ∂sequenceLaw) = ∫⁻ m, ∫⁻ u,
      F u (insert (position z u) (configuration ω z n m)) ∂markLaw ∂sequenceLaw := by
    rw [← (resample_preserving markLaw n).lintegral_comp (hm n),
      lintegral_prod (fun p : (ℕ → Mark) × Mark => f n (Function.update p.1 n p.2))
        ((hm n).comp (measurable_update' (a := n))).aemeasurable]
    apply lintegral_congr
    intro m
    apply lintegral_congr
    intro u
    simp [f, configuration_insert]
  change (∫⁻ m, ∑ j ∈ Finset.range (n+1), f j m ∂sequenceLaw) = _
  rw [lintegral_finsetSum _ (fun j _ => hm j)]
  calc
    _ = ∑ _j ∈ Finset.range (n+1), ∫⁻ m, f n m ∂sequenceLaw :=
      Finset.sum_congr rfl (fun j hj => hswap j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    _ = _ := by simp [hlast]

theorem fixed_environment_insertion (lam : ℝ≥0) (z : Cell) (ω : Sample)
    (F : Mark → Set Plane → ℝ≥0∞)
    (hF : Measurable (fun q : Mark × Sample => F q.1 (sites q.2))) :
    (∫⁻ q : CellSample, ∑ j ∈ Finset.range q.1, F (q.2 j) (configuration ω z q.1 q.2) ∂cellLaw lam)
    = (lam : ℝ≥0∞) * ∫⁻ q : CellSample, ∫⁻ u, F u (insert (position z u) (configuration ω z q.1 q.2))
      ∂markLaw ∂cellLaw lam := by
  let A := fun q : CellSample => ∑ j ∈ Finset.range q.1, F (q.2 j) (configuration ω z q.1 q.2)
  let B := fun q : CellSample => ∫⁻ u, F u (insert (position z u) (configuration ω z q.1 q.2)) ∂markLaw
  have hA : Measurable A := measurable_from_prod_countable_right (fun n =>
    Finset.measurable_fun_sum (Finset.range n) (fun j _ => measurable_fixed z ω n j F hF))
  have hB : Measurable B := measurable_from_prod_countable_right
    (fun n => (measurable_insert_fixed z ω n F hF).lintegral_prod_right')
  change (∫⁻ q, A q ∂(poissonMeasure lam).prod sequenceLaw) =
    (lam : ℝ≥0∞) * ∫⁻ q, B q ∂(poissonMeasure lam).prod sequenceLaw
  rw [lintegral_prod _ hA.aemeasurable, lintegral_prod _ hB.aemeasurable,
    lintegral_countable', lintegral_countable']
  let a := fun n : ℕ => (∫⁻ m, A (n,m) ∂sequenceLaw) * poissonMeasure lam {n}
  let b := fun n : ℕ => (∫⁻ m, B (n,m) ∂sequenceLaw) * poissonMeasure lam {n}
  change ∑' n, a n = (lam : ℝ≥0∞) * ∑' n, b n
  calc
    _ = ∑' n, a (n+1) := by
      calc
        _ = a 0 + ∑' n, a (n+1) := tsum_eq_zero_add' ENNReal.summable
        _ = _ := by simp [a, A]
    _ = ∑' n, (lam : ℝ≥0∞) * b n := by
      apply tsum_congr
      intro n
      dsimp only [a, b, A, B]
      rw [fixed_count_insertion z ω n F hF]
      calc
        _ = ((((n+1 : ℕ) : ℝ≥0∞) * poissonMeasure lam {n+1}) *
          ∫⁻ m, ∫⁻ u, F u (insert (position z u) (configuration ω z n m)) ∂markLaw ∂sequenceLaw) := by ac_rfl
        _ = _ := by rw [poisson_size_bias]; ac_rfl
    _ = _ := ENNReal.tsum_mul_left

end OMA.S_mo_128912.Mecke
end

/- Module WindowMecke -/
section
namespace OMA.S_mo_128912.Mecke

open MeasureTheory ProbabilityTheory Set

open scoped ENNReal NNReal BigOperators

private instance (lam : ℝ≥0) : IsProbabilityMeasure (cellLaw lam) := by
  unfold cellLaw
  infer_instance

def addSample (z : Cell) (ω : Sample) (u : Mark) : Sample :=
  Function.update ω z ((ω z).1 + 1, Function.update (ω z).2 (ω z).1 u)

theorem measurable_addSample (z : Cell) :
    Measurable (fun p : Sample × Mark => addSample z p.1 p.2) := by
  let g := fun q : ℕ × (Sample × Mark) =>
    Function.update q.2.1 z (q.1+1, Function.update (q.2.1 z).2 q.1 q.2.2)
  have hm : Measurable g := by
    apply measurable_from_prod_countable_right
    intro n
    dsimp [g]
    fun_prop
  exact hm.comp (show Measurable (fun p : Sample × Mark => ((p.1 z).1,p)) by fun_prop)

@[simp] theorem sites_addSample (z : Cell) (ω : Sample) (u : Mark) :
    sites (addSample z ω u) = insert (position z u) (sites ω) := by
  simpa [configuration, addSample, Function.update_eq_self] using
    (configuration_insert ω z (ω z).1 (ω z).2 u)

noncomputable def cellSum (z : Cell) (F : Mark → Set Plane → ℝ≥0∞) (ω : Sample) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (ω z).1, F ((ω z).2 j) (sites ω)

theorem measurable_cellSum (z : Cell) (F : Mark → Set Plane → ℝ≥0∞)
    (hF : Measurable (fun p : Mark × Sample => F p.1 (sites p.2))) :
    Measurable (cellSum z F) := by
  let g := fun q : ℕ × Sample => ∑ j ∈ Finset.range q.1, F ((q.2 z).2 j) (sites q.2)
  have hg : Measurable g := by
    apply measurable_from_prod_countable_right
    intro n
    exact Finset.measurable_fun_sum (Finset.range n) (fun j _ => hF.comp
      (show Measurable (fun ω : Sample => ((ω z).2 j, ω)) by fun_prop))
  exact hg.comp (show Measurable (fun ω : Sample => ((ω z).1,ω)) by fun_prop)

theorem measurable_palm (z : Cell) (F : Mark → Set Plane → ℝ≥0∞)
    (hF : Measurable (fun p : Mark × Sample => F p.1 (sites p.2))) :
    Measurable (fun p : Sample × Mark => F p.2 (insert (position z p.2) (sites p.1))) := by
  have h := hF.comp (measurable_snd.prodMk (measurable_addSample z))
  simpa only [Function.comp_def, sites_addSample] using h

theorem cell_mecke (lam : ℝ≥0) (z : Cell) (F : Mark → Set Plane → ℝ≥0∞)
    (hF : Measurable (fun p : Mark × Sample => F p.1 (sites p.2))) :
    (∫⁻ ω, cellSum z F ω ∂processLaw lam) =
      (lam : ℝ≥0∞) * ∫⁻ u, ∫⁻ ω, F u (insert (position z u) (sites ω)) ∂processLaw lam ∂markLaw := by
  let R := fun ω : Sample => ∫⁻ u, F u (insert (position z u) (sites ω)) ∂markLaw
  have hp := measurable_palm z F hF
  have hR : Measurable R := hp.lintegral_prod_right'
  have resample (g : Sample → ℝ≥0∞) (hg : Measurable g) :
      (∫⁻ ω, g ω ∂processLaw lam) =
        ∫⁻ ω, ∫⁻ q, g (Function.update ω z q) ∂cellLaw lam ∂processLaw lam := by
    calc
      _ = ∫⁻ p : Sample × CellSample, g (Function.update p.1 z p.2)
          ∂(processLaw lam).prod (cellLaw lam) :=
        ((resample_preserving (cellLaw lam) z).lintegral_comp hg).symm
      _ = _ := lintegral_prod _ (hg.comp (measurable_update' (a := z))).aemeasurable
  have hfix (ω : Sample) :
      (∫⁻ q, cellSum z F (Function.update ω z q) ∂cellLaw lam) =
        (lam : ℝ≥0∞) * ∫⁻ q, R (Function.update ω z q) ∂cellLaw lam := by
    simpa [cellSum, R, configuration] using fixed_environment_insertion lam z ω F hF
  calc
    _ = ∫⁻ ω, ∫⁻ q, cellSum z F (Function.update ω z q) ∂cellLaw lam ∂processLaw lam :=
      resample _ (measurable_cellSum z F hF)
    _ = ∫⁻ ω, (lam : ℝ≥0∞) * ∫⁻ q, R (Function.update ω z q) ∂cellLaw lam ∂processLaw lam :=
      lintegral_congr hfix
    _ = (lam : ℝ≥0∞) * ∫⁻ ω, R ω ∂processLaw lam := by
      rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, ← resample _ hR]
    _ = _ := congrArg ((lam : ℝ≥0∞) * ·) (lintegral_lintegral_swap hp.aemeasurable)

theorem finite_window_mecke (lam : ℝ≥0) (S : Finset Cell) (F : Plane → Set Plane → ℝ≥0∞)
    (hF : ∀ z ∈ S, Measurable (fun p : Mark × Sample => F (position z p.1) (sites p.2))) :
    (∫⁻ ω, ∑ z ∈ S, cellSum z (fun u s => F (position z u) s) ω ∂processLaw lam) =
      (lam : ℝ≥0∞) * ∑ z ∈ S, ∫⁻ u, ∫⁻ ω,
        F (position z u) (insert (position z u) (sites ω)) ∂processLaw lam ∂markLaw := by
  rw [lintegral_finsetSum _ (fun z hz => measurable_cellSum z _ (hF z hz)), Finset.mul_sum]
  exact Finset.sum_congr rfl (fun z hz => cell_mecke lam z _ (hF z hz))

end OMA.S_mo_128912.Mecke
end

/- Module PalmArea -/
section
namespace OMA.S_mo_128912.Mecke

open MeasureTheory ProbabilityTheory Set

open scoped ENNReal NNReal

def cellSquare (z : Cell) : Set Plane := {x | PoissonPaths.InCell x z}

theorem measurableSet_cellSquare (z : Cell) : MeasurableSet (cellSquare z) := by
  have h (i : Fin 2) : Measurable (fun x : Plane => x i) :=
    (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)
  exact (measurableSet_le measurable_const (h 0)).inter
    ((measurableSet_le (h 0) measurable_const).inter
      ((measurableSet_le measurable_const (h 1)).inter (measurableSet_le (h 1) measurable_const)))

theorem position_preserving_area (z : Cell) :
    MeasurePreserving (position z) markLaw (volume.restrict (cellSquare z)) := by
  let g := fun p : ℝ × ℝ => (!₂[(z.1 : ℝ) + p.1, (z.2 : ℝ) + p.2] : Plane)
  let U : Set (ℝ × ℝ) := (Icc 0 1) ×ˢ (Icc 0 1)
  have hg : MeasurePreserving g volume volume := by
    have hadd := (measurePreserving_add_left (volume : Measure ℝ) (z.1 : ℝ)).prod
      (measurePreserving_add_left (volume : Measure ℝ) (z.2 : ℝ))
    have hh := (PiLp.volume_preserving_toLp (Fin 2)).comp
      ((volume_preserving_finTwoArrow ℝ).symm.comp hadd)
    convert! hh using 1
  have hpre : g ⁻¹' cellSquare z = U := by
    ext p
    change (((z.1 : ℝ) ≤ z.1+p.1 ∧ z.1+p.1 ≤ z.1+1 ∧
      (z.2 : ℝ) ≤ z.2+p.2 ∧ z.2+p.2 ≤ z.2+1) ↔
      (0 ≤ p.1 ∧ p.1 ≤ 1) ∧ 0 ≤ p.2 ∧ p.2 ≤ 1)
    simp [and_assoc]
  have hR := hg.restrict_preimage (measurableSet_cellSquare z)
  rw [hpre] at hR
  have hu : MeasurePreserving (fun u : Mark => ((u.1 : ℝ),(u.2 : ℝ))) markLaw
      ((volume : Measure (ℝ × ℝ)).restrict U) := by
    have hi := unitInterval.measurePreserving_coe.prod unitInterval.measurePreserving_coe
    rw [Measure.prod_restrict] at hi
    exact hi
  exact hR.comp hu

end OMA.S_mo_128912.Mecke
end

/- Module WindowWitness -/
section
namespace OMA.S_mo_128912.Mecke

open MeasureTheory ProbabilityTheory Set

open scoped ENNReal NNReal BigOperators

def witnessed (S : Finset Cell) (B : Plane → Set Plane → Prop) : Set Sample :=
  {ω | ∃ z ∈ S, ∃ j < (ω z).1, B (position z ((ω z).2 j)) (sites ω)}

theorem measure_witnessed_le_ae (lam : ℝ≥0) (S : Finset Cell) (B : Plane → Set Plane → Prop)
    (hB : ∀ z ∈ S, MeasurableSet {p : Mark × Sample | B (position z p.1) (sites p.2)})
    (q : ℝ≥0∞)
    (hpalm : ∀ z ∈ S, ∀ᵐ u : Mark ∂markLaw, processLaw lam
      {ω | B (position z u) (insert (position z u) (sites ω))} ≤ q) :
    processLaw lam (witnessed S B) ≤ (lam : ℝ≥0∞) * S.card * q := by
  classical
  let F := fun x s => if B x s then (1 : ℝ≥0∞) else 0
  have hF z (hz : z ∈ S) : Measurable (fun p : Mark × Sample => F (position z p.1) (sites p.2)) :=
    Measurable.ite (hB z hz) measurable_const measurable_const
  let X := fun ω => ∑ z ∈ S, cellSum z (fun u s => F (position z u) s) ω
  have hX : Measurable X := Finset.measurable_fun_sum _ (fun z hz => measurable_cellSum z _ (hF z hz))
  have hle (ω : Sample) (hω : ω ∈ witnessed S B) : 1 ≤ X ω := by
    obtain ⟨z,hz,j,hj,h⟩ := hω
    have h1 : 1 ≤ cellSum z (fun u s => F (position z u) s) ω := by
      unfold cellSum
      have hsingle := Finset.single_le_sum (s := Finset.range (ω z).1)
        (f := fun k => F (position z ((ω z).2 k)) (sites ω))
        (fun _ _ => zero_le) (Finset.mem_range.mpr hj)
      simpa only [F, if_pos h] using hsingle
    exact h1.trans (Finset.single_le_sum (f := fun a => cellSum a (fun u s => F (position a u) s) ω) (fun _ _ => zero_le) hz)
  have hpoint z (hz : z ∈ S) : ∀ᵐ u : Mark ∂markLaw, (∫⁻ ω,
      F (position z u) (insert (position z u) (sites ω)) ∂processLaw lam) ≤ q := by
    filter_upwards [hpalm z hz] with u hu
    apply le_trans _ hu
    apply lintegral_le_meas
    · intro ω
      by_cases h : B (position z u) (insert (position z u) (sites ω)) <;> simp [F, h]
    · intro ω h
      exact if_neg h
  calc
    _ ≤ ∫⁻ ω, X ω ∂processLaw lam := meas_le_lintegral₀ hX.aemeasurable hle
    _ = (lam : ℝ≥0∞) * ∑ z ∈ S, ∫⁻ u, ∫⁻ ω,
        F (position z u) (insert (position z u) (sites ω)) ∂processLaw lam ∂markLaw :=
      finite_window_mecke lam S F hF
    _ ≤ (lam : ℝ≥0∞) * ∑ _z ∈ S, q := by
      gcongr with z hz
      exact (lintegral_mono_ae (hpoint z hz)).trans_eq (by simp)
    _ = _ := by simp [mul_assoc]

theorem measure_witnessed_le (lam : ℝ≥0) (S : Finset Cell) (B : Plane → Set Plane → Prop)
    (hB : ∀ z ∈ S, MeasurableSet {p : Mark × Sample | B (position z p.1) (sites p.2)})
    (q : ℝ≥0∞) (hpalm : ∀ z ∈ S, ∀ u : Mark, processLaw lam
      {ω | B (position z u) (insert (position z u) (sites ω))} ≤ q) :
    processLaw lam (witnessed S B) ≤ (lam : ℝ≥0∞) * S.card * q :=
  measure_witnessed_le_ae lam S B hB q (fun z hz => Filter.Eventually.of_forall (hpalm z hz))

noncomputable def cellBox (N : ℕ) : Finset Cell :=
  (Finset.Icc (-(N : ℤ)-1) (N : ℤ)) ×ˢ (Finset.Icc (-(N : ℤ)-1) (N : ℤ))

@[simp] theorem card_cellBox (N : ℕ) : (cellBox N).card = (2*N+2)^2 := by
  simp only [cellBox, Finset.card_product, Int.card_Icc, pow_two]
  have h : ((N : ℤ) + 1 - (-((N : ℤ))-1)).toNat = 2*N+2 := by omega
  rw [h]

theorem cellBox_of_near (N : ℕ) (z : Cell) (u : Mark) (h : dist 0 (position z u) ≤ (N : ℝ)) :
    z ∈ cellBox N := by
  let y := position z u
  have hwithin := PoissonPaths.position_inCell z u
  have hc (i : Fin 2) : |y i| ≤ (N : ℝ) := by
    have h0 := (PiLp.dist_apply_le (0 : Plane) y i).trans h
    simpa [Real.dist_eq] using h0
  have bound {k : ℤ} {x : ℝ} (h1 : (k : ℝ) ≤ x) (h2 : x ≤ k+1) (h3 : |x| ≤ (N : ℝ)) :
      k ∈ Finset.Icc (-(N : ℤ)-1) (N : ℤ) := by
    obtain ⟨hl, hu⟩ := abs_le.mp h3
    have hlo : -(N : ℝ)-1 ≤ k := by linarith
    have hhi : (k : ℝ) ≤ N := by linarith
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  exact Finset.mem_product.mpr ⟨bound hwithin.1 hwithin.2.1 (hc 0),
    bound hwithin.2.2.1 hwithin.2.2.2 (hc 1)⟩

end OMA.S_mo_128912.Mecke
end

/- Module NoTangent -/
section
namespace OMA.S_mo_128912.Geometry

open MeasureTheory ProbabilityTheory Set Metric

open scoped ENNReal NNReal

private theorem label_position_law (lam : ℝ≥0) (z : Cell) (j : ℕ) :
    MeasurePreserving (fun ω : Sample => position z ((ω z).2 j)) (processLaw lam)
      (volume.restrict (Mecke.cellSquare z)) := by
  let _ : IsProbabilityMeasure (cellLaw lam) := by unfold cellLaw; infer_instance
  have hc : MeasurePreserving (fun ω : Sample => ω z) (processLaw lam) (cellLaw lam) :=
    measurePreserving_eval_infinitePi _ _
  have hm : MeasurePreserving (Prod.snd : CellSample → (ℕ → Mark)) (cellLaw lam) Mecke.sequenceLaw :=
    measurePreserving_snd
  have he : MeasurePreserving (fun f : ℕ → Mark => f j) Mecke.sequenceLaw Mecke.markLaw :=
    measurePreserving_eval_infinitePi _ _
  exact ((Mecke.position_preserving_area z).comp he).comp (hm.comp hc)

theorem ae_sites_avoid_unit_sphere (lam : ℝ≥0) (o : Plane) :
    ∀ᵐ ω ∂processLaw lam, ∀ y ∈ sites ω, dist o y ≠ 1 := by
  have each (z : Cell) (j : ℕ) : ∀ᵐ ω ∂processLaw lam, position z ((ω z).2 j) ∉ sphere o 1 := by
    rw [ae_iff]
    simp only [not_not]
    change processLaw lam ((fun ω => position z ((ω z).2 j)) ⁻¹' (sphere o 1)) = 0
    rw [(label_position_law lam z j).measure_preimage isClosed_sphere.measurableSet.nullMeasurableSet]
    exact (Measure.restrict_le_self (μ := volume) (s := Mecke.cellSquare z) (sphere o 1)).trans_eq
      (Measure.addHaar_sphere (volume : Measure Plane) o 1) |>.antisymm zero_le
  filter_upwards [ae_all_iff.2 (fun z => ae_all_iff.2 (each z))] with ω h
  rintro _ ⟨z,j,_,rfl⟩
  simpa only [mem_sphere, dist_comm o] using h z j

private def hasUnitNeighbor (x : Plane) (S : Set Plane) : Prop := ∃ y ∈ S, dist x y = 1

private theorem measurable_unit_pair (z : Cell) :
    MeasurableSet {p : Mark × Sample | hasUnitNeighbor (position z p.1) (sites p.2)} := by
  have heq : {p : Mark × Sample | hasUnitNeighbor (position z p.1) (sites p.2)} =
    {p : Mark × Sample | ∃ w j, j < (p.2 w).1 ∧ dist (position z p.1) (position w ((p.2 w).2 j)) = 1} := by
    ext p
    constructor
    · rintro ⟨_,⟨w,j,hj,rfl⟩,h⟩
      exact ⟨w,j,hj,h⟩
    · rintro ⟨w,j,hj,h⟩
      exact ⟨_,⟨w,j,hj,rfl⟩,h⟩
  rw [heq]
  simp only [Set.ofPred_exists]
  refine .iUnion fun w => .iUnion fun j => MeasurableSet.inter ?_ ?_
  · have hw : Measurable (fun v : Mark × Sample => v.2 w) :=
      (measurable_pi_apply w).comp measurable_snd
    exact measurableSet_lt measurable_const hw.fst
  · have hpos (w : Cell) := (Mecke.position_preserving_area w).measurable
    apply measurableSet_eq_fun _ measurable_const
    exact (hpos z |>.comp measurable_fst).dist ((hpos w).comp
      ((measurable_pi_apply j).comp ((measurable_pi_apply w).comp measurable_snd).snd))

theorem ae_no_tangent_sites (lam : ℝ≥0) :
    ∀ᵐ ω ∂processLaw lam, ∀ x ∈ sites ω, ∀ y ∈ sites ω, dist x y ≠ 1 := by
  have each (z : Cell) : ∀ᵐ ω ∂processLaw lam, ω ∉ Mecke.witnessed {z} hasUnitNeighbor := by
    rw [ae_iff]
    simp only [not_not]
    change processLaw lam (Mecke.witnessed {z} hasUnitNeighbor) = 0
    apply le_antisymm _ zero_le
    have h := Mecke.measure_witnessed_le lam {z} hasUnitNeighbor
      (fun w _ => measurable_unit_pair w) 0 (fun w _ u => ?_)
    · simpa using h
    · apply le_of_eq
      apply measure_mono_null (t := {ω | ¬ ∀ y ∈ sites ω, dist (position w u) y ≠ 1})
      · rintro ω ⟨y,hy,hd⟩ havoid
        rcases hy with hself | hsite
        · simp [hself] at hd
        · exact havoid _ hsite hd
      · exact ae_iff.mp (ae_sites_avoid_unit_sphere lam (position w u))
  filter_upwards [ae_all_iff.2 each] with ω h
  rintro x ⟨z,j,hj,rfl⟩ y hy hd
  exact h z ⟨z,by simp,j,hj,y,hy,hd⟩

end OMA.S_mo_128912.Geometry
end

/- Module LocalThinning -/
section
namespace OMA.S_mo_128912.Geometry

open MeasureTheory ProbabilityTheory Set

open scoped ENNReal NNReal BigOperators

abbrev Label := Cell × ℕ

abbrev Coins := Label → Bool

noncomputable def fairBits : Measure Coins :=
  Measure.infinitePi (fun _ : Label => uniformOn (Set.univ : Set Bool))

private instance : IsProbabilityMeasure fairBits := by unfold fairBits; infer_instance

private instance (lam : ℝ≥0) : IsProbabilityMeasure (cellLaw lam) := by
  unfold cellLaw
  infer_instance

theorem poisson_tilt_singleton (lam t : ℝ≥0) (n : ℕ) :
    (t : ℝ≥0∞)^n * poissonMeasure lam {n} =
      ENNReal.ofReal (Real.exp (((t : ℝ) - 1) * (lam : ℝ))) * poissonMeasure (t * lam) {n} := by
  rw [poissonMeasure_singleton, poissonMeasure_singleton, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  rw [mul_pow]
  have hpow := Real.exp_add (((t : ℝ) - 1) * (lam : ℝ)) (-((t : ℝ) * (lam : ℝ)))
  have he : Real.exp (((t : ℝ) - 1) * (lam : ℝ)) * Real.exp (-((t : ℝ) * (lam : ℝ))) =
      Real.exp (-(lam : ℝ)) := by rw [← hpow]; congr 1; ring
  rw [← he]
  ring

theorem poisson_probability_generating_function (lam t : ℝ≥0) :
    ∫⁻ n : ℕ, (t : ℝ≥0∞)^n ∂poissonMeasure lam =
      ENNReal.ofReal (Real.exp (((t : ℝ) - 1) * (lam : ℝ))) := by
  rw [lintegral_countable']
  simp_rw [poisson_tilt_singleton]
  rw [ENNReal.tsum_mul_left]
  have hm : ∑' n : ℕ, poissonMeasure (t * lam) {n} = 1 := by
    simpa using (lintegral_countable' (μ := poissonMeasure (t * lam))
      (fun _ : ℕ => (1 : ℝ≥0∞))).symm
  rw [hm, mul_one]

end OMA.S_mo_128912.Geometry
end

/- Module SparseThreshold -/
section
namespace OMA.S_mo_128912.PoissonPaths

open MeasureTheory ProbabilityTheory Set

open scoped ENNReal NNReal

theorem finite_window (ω : Sample) (N : ℕ) :
    {x : Plane | x ∈ vertices (sites ω) ∧ dist 0 x ≤ (N : ℝ)}.Finite := by
  classical
  let I := Finset.Icc (-(N : ℤ) - 1) (N : ℤ)
  let Z : Finset Cell := I ×ˢ I
  let V := Z.biUnion fun z => (Finset.range (ω z).1).image
    (fun j => position z ((ω z).2 j))
  apply (V.finite_toSet.insert 0).subset
  rintro x ⟨hx, hd⟩
  rcases Set.mem_insert_iff.mp hx with rfl|h
  · exact Set.mem_insert _ _
  · obtain ⟨z, j, hj, rfl⟩ := h
    let y := position z ((ω z).2 j)
    have hwithin : InCell y z := position_inCell z _
    have hc (i : Fin 2) : |y i| ≤ (N : ℝ) := by
      have h0 := (PiLp.dist_apply_le (0 : Plane) y i).trans hd
      simpa [Real.dist_eq] using h0
    have memI {k : ℤ} {x : ℝ} (h1 : (k : ℝ) ≤ x) (h2 : x ≤ k + 1)
        (h3 : |x| ≤ (N : ℝ)) : k ∈ I := by
      obtain ⟨hl,hu⟩ := abs_le.mp h3
      have hlo : -(N : ℝ) - 1 ≤ k := by linarith
      have hhi : (k : ℝ) ≤ N := by linarith
      apply Finset.mem_Icc.mpr
      exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
    apply Set.mem_insert_of_mem
    apply Finset.mem_biUnion.mpr
    refine ⟨z, Finset.mem_product.mpr ⟨memI hwithin.1 hwithin.2.1 (hc 0),
      memI hwithin.2.2.1 hwithin.2.2.2 (hc 1)⟩, ?_⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)

theorem percolation_subset_longHop (n : ℕ) : percolationEvent ⊆ longHop n := by
  intro ω hinf
  by_contra hlong
  have hshort (y : Plane) : (hops (sites ω) y).toNat < n :=
    lt_of_not_ge (fun hy => hlong ⟨y,hy⟩)
  apply hinf
  apply (finite_window ω n).subset
  intro y hy
  change hops (sites ω) y ≠ ⊤ at hy
  have hv : y ∈ vertices (sites ω) := by
    by_contra h
    simp [hops, h] at hy
  let a : vertices (sites ω) := ⟨0, Set.mem_insert _ _⟩
  let b : vertices (sites ω) := ⟨y, hv⟩
  have hconn : (gilbert (sites ω)).Reachable a b :=
    SimpleGraph.reachable_of_edist_ne_top (by simpa [hops, hv, a, b] using hy)
  obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist
  have hl : w.length ≤ n := by
    rw [hw]
    simpa [SimpleGraph.dist, hops, hv, a, b] using (hshort y).le
  exact ⟨hv, (Geometry.straight_dist_le_walk_length w).trans (by exact_mod_cast hl)⟩

theorem percolation_null_of_sparse {lam : ℝ≥0} (h : 9 * (lam : ℝ≥0∞) < 1) :
    processLaw lam percolationEvent = 0 := by
  apply le_antisymm _ bot_le
  apply ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h)
  intro n
  exact (measure_mono (percolation_subset_longHop n)).trans (measure_longHop_le lam n)

theorem one_ninth_le_criticalIntensity : (1/9 : ℝ≥0∞) ≤ criticalIntensity := by
  apply le_sInf
  rintro t ⟨lam, rfl, hp⟩
  by_contra! hlt
  have h' : (lam : ℝ) < 1/9 := by
    simpa [ENNReal.toReal_div] using (ENNReal.toReal_lt_toReal (ENNReal.coe_ne_top (r := lam))
      (by norm_num : (1/9 : ℝ≥0∞) ≠ ⊤)).2 hlt
  have h9 : (9 : ℝ) * (lam : ℝ) < 1 := by linarith
  have h9' : 9 * (lam : ℝ≥0∞) < 1 := by exact_mod_cast h9
  exact hp.ne' (percolation_null_of_sparse h9')

end OMA.S_mo_128912.PoissonPaths
end

/- Module ClosedDiskCrossing -/
section
namespace OMA.S_mo_128912.Geometry

open Set Metric TJK

open scoped unitInterval

private noncomputable def moveInside {a b : ℂ} (γ : Path a b) (e : ℝ) : Path a b where
  toFun t := (1-e*(t:ℝ)*(1-(t:ℝ))) • γ t
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

private theorem pull_bounds {a b : ℂ} (γ : Path a b) {e : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hD : range γ ⊆ closedBall 0 1) (t : unitInterval) :
    dist (moveInside γ e t) (γ t) ≤ e ∧
      (t ∈ Ioo 0 1 → moveInside γ e t ∈ disc) := by
  let f := e*(t:ℝ)*(1-(t:ℝ))
  have ht : 0 ≤ (t:ℝ) := t.property.1
  have ht' : (t:ℝ) ≤ 1 := t.property.2
  have hf₀ : 0 ≤ f := mul_nonneg (mul_nonneg he.le ht) (sub_nonneg.mpr ht')
  have hfe : f ≤ e := by
    change e*(t:ℝ)*(1-(t:ℝ)) ≤ e
    calc
      _ ≤ e * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left ht' he.le) (by linarith) (by linarith) (by positivity)
      _ = e := by ring
  have hf1 : f ≤ 1 := hfe.trans he1
  have hs : ‖γ t‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using hD (mem_range_self t)
  change dist ((1-f) • γ t) (γ t) ≤ e ∧ _
  constructor
  · have hh : (1-f) • γ t - γ t = (-f) • γ t := by rw [sub_smul,one_smul,neg_smul]; abel
    rw [dist_eq_norm,hh,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg hf₀]
    exact (mul_le_mul_of_nonneg_left hs hf₀).trans (by simpa using hfe)
  · intro h
    have ht0 : (0:ℝ) < (t:ℝ) := h.1
    have ht1 : (t:ℝ) < 1 := h.2
    have hf : 0 < f := mul_pos (mul_pos he ht0) (sub_pos.mpr ht1)
    change dist ((1-f) • γ t) 0 < 1
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hf1)]
    exact (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hf1)).trans_lt (by linarith)

theorem intersect_paths_closed_disk {θ ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ < 2*Real.pi)
    {p q : ℂ} (hpC : p ∈ circle) (hqC : q ∈ circle)
    (hpopp : p ∉ circleArc (θ+ℓ) (2*Real.pi-ℓ)) (hqopp : q ∉ circleArc θ ℓ)
    (γ : Path p q) (δ : Path (expI θ) (expI (θ+ℓ)))
    (hγ : range γ ⊆ closedBall 0 1) (hδ : range δ ⊆ closedBall 0 1) :
    (range γ ∩ range δ).Nonempty := by
  by_contra hmiss
  let f (k : unitInterval × unitInterval) := dist (γ k.1) (δ k.2)
  have hfc : Continuous f := (γ.continuous.comp continuous_fst).dist (δ.continuous.comp continuous_snd)
  obtain ⟨k,_,hk⟩ := isCompact_univ.exists_isMinOn (f := f) Set.univ_nonempty hfc.continuousOn
  have hfpos : 0 < f k := dist_pos.mpr (fun e => hmiss ⟨γ k.1,mem_range_self k.1,⟨k.2,e.symm⟩⟩)
  let e := min 1 (f k / 4)
  have hepos : 0 < e := lt_min zero_lt_one (by positivity)
  have he1 : e ≤ 1 := min_le_left _ _
  have he4 : e ≤ f k / 4 := min_le_right _ _
  let P := moveInside γ e
  let D := moveInside δ e
  let A := P '' Ioo 0 1
  have hA : IsPreconnected A := isPreconnected_Ioo.image _ P.continuous.continuousOn
  have hAD : A ⊆ disc := by
    rintro _ ⟨t,ht,rfl⟩
    exact (pull_bounds γ hepos he1 hγ t).2 ht
  have hproper : range D \ {expI θ, expI (θ+ℓ)} ⊆ disc := by
    rintro _ ⟨⟨t,rfl⟩,hn⟩
    by_cases h0 : t = 0
    · exact (hn (Or.inl (h0 ▸ D.source))).elim
    by_cases h1 : t = 1
    · exact (hn (Or.inr (h1 ▸ D.target))).elim
    exact (pull_bounds δ hepos he1 hδ t).2 ⟨bot_lt_iff_ne_bot.mpr h0,lt_top_iff_ne_top.mpr h1⟩
  have hcl (t : unitInterval) : P t ∈ closure A := by
    apply image_closure_subset_closure_image P.continuous (mem_image_of_mem _ ?_)
    rw [closure_Ioo (show (0 : unitInterval) ≠ 1 from fun h => by exact zero_ne_one (congrArg Subtype.val h))]
    exact ⟨bot_le,le_top⟩
  obtain ⟨z,⟨s,_,hzs⟩,t,hzt⟩ := crosscut_meets_opposite_boundary_traces hℓ hℓ' D hproper hA hAD
    (show p ∈ closure A by simpa using hcl 0) (show q ∈ closure A by simpa using hcl 1)
    hpC hqC hpopp hqopp
  have hs := (pull_bounds γ hepos he1 hγ s).1
  have ht := (pull_bounds δ hepos he1 hδ t).1
  have hlow := hk (Set.mem_univ (s,t))
  change f k ≤ dist (γ s) (δ t) at hlow
  change dist (P s) (γ s) ≤ e at hs
  change dist (D t) (δ t) ≤ e at ht
  rw [hzs,dist_comm z] at hs
  rw [hzt] at ht
  linarith [dist_triangle (γ s) z (δ t)]

end OMA.S_mo_128912.Geometry
end

/- Module ObservableCandidate -/
section
namespace OMA.S_mo_128912.Geometry

open MeasureTheory Set Metric

open scoped ENNReal NNReal

theorem measurable_exists_site (P : Plane → Sample → Prop)
    (h : ∀ i : SiteIndex, MeasurableSet {ω | P (siteAt i ω) ω}) :
    MeasurableSet {ω | ∃ x ∈ sites ω, P x ω} := by
  have he : {ω | ∃ x ∈ sites ω, P x ω} = {ω | ∃ i, present i ω ∧ P (siteAt i ω) ω} := by
    ext ω
    constructor
    · rintro ⟨x,hx,hp⟩
      obtain ⟨i,hi,rfl⟩ := (mem_site_iff ω x).mp hx
      exact ⟨i,hi,hp⟩
    · rintro ⟨i,hi,hp⟩
      exact ⟨_,(mem_site_iff ω _).2 ⟨i,hi,rfl⟩,hp⟩
  rw [he,Set.ofPred_exists]
  exact .iUnion fun i => (measurable_present i).inter (h i)

end OMA.S_mo_128912.Geometry
end

/- Module CellArea -/
section
open MeasureTheory Set

open scoped ENNReal NNReal unitInterval

namespace OMA.S_mo_128912.Mecke

def tile (z : Cell) : Set Plane := {x | (⌊x 0⌋, ⌊x 1⌋) = z}

lemma measurableSet_tile (z : Cell) : MeasurableSet (tile z) := by
  have h (i : Fin 2) : Measurable (fun x : Plane => x i) :=
    (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)
  exact (measurableSet_eq_fun ((Int.measurable_floor.comp (h 0)).prodMk (Int.measurable_floor.comp (h 1))) measurable_const)

lemma tile_subset_cellSquare (z : Cell) : tile z ⊆ cellSquare z := by
  intro x hx
  change (⌊x 0⌋, ⌊x 1⌋) = z at hx
  subst z
  exact ⟨Int.floor_le _, (Int.lt_floor_add_one _).le, Int.floor_le _, (Int.lt_floor_add_one _).le⟩

lemma ae_mem_tile (z : Cell) : ∀ᵐ u ∂markLaw, position z u ∈ tile z := by
  have h1 : ∀ᵐ a : unitInterval ∂volume, a ≠ 1 := volume.ae_ne 1
  have hx : ∀ᵐ u ∂markLaw, u.1 ≠ 1 := (measurePreserving_fst ..).quasiMeasurePreserving.ae h1
  have hy : ∀ᵐ u ∂markLaw, u.2 ≠ 1 := (measurePreserving_snd ..).quasiMeasurePreserving.ae h1
  filter_upwards [hx,hy] with u hu hv
  have hf (k : ℤ) (w : unitInterval) (hw : w ≠ 1) : ⌊(k:ℝ)+(w:ℝ)⌋ = k := by
    apply Int.floor_eq_iff.mpr
    have hw' : (w:ℝ) < 1 := lt_of_le_of_ne w.2.2 fun he => hw (Subtype.ext he)
    exact ⟨le_add_of_nonneg_right w.2.1, by linarith⟩
  change (⌊(z.1:ℝ)+(u.1:ℝ)⌋, ⌊(z.2:ℝ)+(u.2:ℝ)⌋) = z
  rw [hf _ _ hu, hf _ _ hv]

lemma mark_probability_eq_tile (z : Cell) {U : Set Plane} (hU : MeasurableSet U) :
    markLaw (position z ⁻¹' U) = volume (U ∩ tile z) := by
  have hd : (position z ⁻¹' U) =ᵐ[markLaw] (position z ⁻¹' (U ∩ tile z)) := by
    filter_upwards [ae_mem_tile z] with u hu
    exact propext ⟨fun h => ⟨h,hu⟩, fun h => h.1⟩
  rw [measure_congr hd, (position_preserving_area z).measure_preimage
    (hU.inter (measurableSet_tile z)).nullMeasurableSet,
    Measure.restrict_apply (hU.inter (measurableSet_tile z))]
  exact congrArg volume (Set.inter_eq_self_of_subset_left (fun _ hx => tile_subset_cellSquare z hx.2))

end OMA.S_mo_128912.Mecke
end

/- Module PoissonAvoidance -/
section
namespace OMA.S_mo_128912.Mecke

open Set MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal

def avoids (U : Set Plane) (ω : Sample) : Prop := Disjoint (sites ω) U

private def cellAvoid (z : Cell) (U : Set Plane) : Set CellSample :=
  {c | ∀ j < c.1, position z (c.2 j) ∉ U}

private lemma measurable_cellAvoid (z : Cell) {U : Set Plane} (hU : MeasurableSet U) :
    MeasurableSet (cellAvoid z U) := by
  change MeasurableSet {c : CellSample | ∀ j : ℕ, j < c.1 → position z (c.2 j) ∉ U}
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  simp only [imp_iff_not_or]
  exact (measurableSet_lt measurable_const measurable_fst).compl.union
    (((measurable_position z).comp ((measurable_pi_apply j).comp measurable_snd)) hU).compl

private theorem cellAvoid_probability (lam : ℝ≥0) (z : Cell) {U : Set Plane} (hU : MeasurableSet U) :
    cellLaw lam (cellAvoid z U) =
      ENNReal.ofReal (Real.exp (-(lam:ℝ) * (markLaw.real (position z ⁻¹' U)))) := by
  let A := position z ⁻¹' U
  have hm : MeasurableSet A := (measurable_position z) hU
  let t := (markLaw Aᶜ).toNNReal
  have ht : (t : ℝ≥0∞) = markLaw Aᶜ := ENNReal.coe_toNNReal (measure_ne_top _ _)
  rw [cellLaw, Measure.prod_apply (measurable_cellAvoid _ hU)]
  calc
    _ = ∫⁻ n : ℕ, (t:ℝ≥0∞)^n ∂poissonMeasure lam := by
      apply lintegral_congr
      intro n
      change sequenceLaw (Prod.mk n ⁻¹' cellAvoid z U) = _
      have he : Prod.mk n ⁻¹' cellAvoid z U =
          ((Finset.range n : Finset ℕ) : Set ℕ).pi (fun _ => Aᶜ) := by
        ext m
        simp [cellAvoid, A, Set.mem_pi]
      rw [he, ht]
      unfold sequenceLaw
      rw [Measure.infinitePi_pi (fun _ : ℕ => markLaw) (s := Finset.range n) (t := fun _ => Aᶜ)
        (fun _ _ => hm.compl)]
      simp
    _ = _ := by
      rw [Geometry.poisson_probability_generating_function]
      have hh := measureReal_add_measureReal_compl₀ (μ := markLaw) hm.nullMeasurableSet
      have ht' : (t:ℝ) = markLaw.real Aᶜ := rfl
      rw [ht']
      simp only [probReal_univ] at hh
      congr 2
      dsimp [A] at *
      nlinarith

private instance (lam : ℝ≥0) : IsProbabilityMeasure (cellLaw lam) := by
  unfold cellLaw
  infer_instance

theorem finite_window_avoid (lam : ℝ≥0) (S : Finset Cell) {U : Set Plane} (hU : MeasurableSet U) :
    processLaw lam {ω | ∀ z ∈ S, ω z ∈ cellAvoid z U} =
      ENNReal.ofReal (Real.exp (-(lam:ℝ) * ∑ z ∈ S, markLaw.real (position z ⁻¹' U))) := by
  change (Measure.infinitePi (fun _ : Cell => cellLaw lam)) ((S : Set Cell).pi (fun z => cellAvoid z U)) = _
  rw [Measure.infinitePi_pi (fun _ : Cell => cellLaw lam) (s := S) (t := fun z => cellAvoid z U)
    (fun z _ => measurable_cellAvoid z hU)]
  simp_rw [cellAvoid_probability lam _ hU]
  rw [Finset.mul_sum, Real.exp_sum]
  symm
  exact ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)

theorem avoids_probability (lam : ℝ≥0) {U : Set Plane} (hU : MeasurableSet U)
    {N : ℕ} (hN : ∀ x ∈ U, dist 0 x ≤ N) :
    processLaw lam {ω | avoids U ω} = ENNReal.ofReal (Real.exp (-(lam:ℝ)*volume.real U)) := by
  let S := cellBox N
  have hEq : {ω | avoids U ω} = {ω | ∀ z ∈ S, ω z ∈ cellAvoid z U} := by
    ext ω
    constructor
    · intro hd z _ j hj hx
      exact Set.disjoint_left.mp hd ⟨z,j,hj,rfl⟩ hx
    · rintro hall
      apply Set.disjoint_left.mpr
      rintro x ⟨z,j,hj,rfl⟩ hx
      exact hall z (cellBox_of_near N z _ (hN _ hx)) j hj hx
  rw [hEq, finite_window_avoid lam S hU]
  congr 3
  have hcover : U = ⋃ z ∈ S, U ∩ tile z := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hx
      let z : Cell := (⌊x 0⌋,⌊x 1⌋)
      have htile : x ∈ tile z := rfl
      have hc (i : Fin 2) : |x i| ≤ (N:ℝ) := by
        simpa [Real.dist_eq] using (PiLp.dist_apply_le (0:Plane) x i).trans (hN _ hx)
      have hbound (i : Fin 2) : ⌊x i⌋ ∈ Finset.Icc (-(N:ℤ)-1) (N:ℤ) := by
        have hlo := (abs_le.mp (hc i)).1
        have hhi := (abs_le.mp (hc i)).2
        have hl := Int.lt_floor_add_one (x i)
        have hu := Int.floor_le (x i)
        apply Finset.mem_Icc.mpr
        constructor
        · exact_mod_cast (show -(N:ℝ)-1 ≤ (⌊x i⌋:ℝ) by linarith)
        · exact Int.floor_le_floor hhi |>.trans_eq (Int.floor_natCast N)
      exact ⟨z,Finset.mem_product.mpr ⟨hbound 0,hbound 1⟩,hx,htile⟩
    · rintro ⟨z,_,hx,_⟩
      exact hx
  have hp : (S : Set Cell).PairwiseDisjoint (fun z => U ∩ tile z) := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hij (hx.2.symm.trans hy.2)
  have he : volume U = ∑ z ∈ S, markLaw (position z ⁻¹' U) := by
    calc
      volume U = volume (⋃ z ∈ S, U ∩ tile z) := congrArg volume hcover
      _ = _ := by rw [measure_biUnion_finset hp (fun z _ => hU.inter (measurableSet_tile z))]; simp_rw [mark_probability_eq_tile _ hU]
  simpa only [measureReal_def, ENNReal.toReal_sum (fun z _ => measure_ne_top markLaw _)] using congrArg ENNReal.toReal he.symm

end OMA.S_mo_128912.Mecke
end

/- Module Configurations -/
section
namespace OMA.S_mo_128912.ConfigLaw

open Set MeasureTheory MeasureTheory.Measure MeasurableSpace Filter Metric

open scoped ENNReal Topology unitInterval

structure Config where
  points : Set Plane
  finite_window : ∀ c R, (points ∩ closedBall c R).Finite

theorem ext_points {a b : Config} (h : a.points = b.points) : a = b := by cases a; cases b; congr

def miss (U : Set Plane) : Set Config := {s | Disjoint s.points U}

def gen : Set (Set Config) :=
  {A | ∃ U : Set Plane, MeasurableSet U ∧ Bornology.IsBounded U ∧ A = miss U}

instance : MeasurableSpace Config := generateFrom gen

theorem measurableSet_miss {U : Set Plane} (hu : MeasurableSet U) (hb : Bornology.IsBounded U) :
    MeasurableSet (miss U) := measurableSet_generateFrom ⟨U,hu,hb,rfl⟩

theorem isPiSystem_gen : IsPiSystem gen := by
  rintro _ ⟨U,hu,bu,rfl⟩ _ ⟨V,hv,bv,rfl⟩ _
  exact ⟨U ∪ V,hu.union hv,bu.union bv,by ext s; simp [miss,disjoint_union_right]⟩

def ofSample (ω : Sample) : Config := ⟨sites ω, finite_sites_inter_closedBall ω⟩

private theorem measurable_sites_disjoint {U : Set Plane} (hu : MeasurableSet U) :
    MeasurableSet {ω : Sample | Disjoint (sites ω) U} := by
  have he : {ω : Sample | Disjoint (sites ω) U} =
      (⋃ i : Cell × ℕ, {ω | i.2 < (ω i.1).1 ∧ position i.1 ((ω i.1).2 i.2) ∈ U})ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, Set.disjoint_left]
    constructor
    · rintro h ⟨i,hi,hy⟩
      exact h ⟨i.1,i.2,hi,rfl⟩ hy
    · rintro h x ⟨z,j,hj,rfl⟩ hy
      exact h ⟨(z,j),hj,hy⟩
  rw [he]
  apply MeasurableSet.compl
  refine .iUnion fun i => ?_
  have hm : Measurable (fun ω : Sample => (ω i.1).1) := (measurable_pi_apply i.1).fst
  apply (measurableSet_lt (measurable_const (a:=i.2)) hm).inter
  exact ((measurable_position i.1).comp ((measurable_pi_apply i.2).comp (measurable_pi_apply i.1).snd)) hu

theorem measurable_ofSample : Measurable ofSample := by
  apply measurable_generateFrom
  rintro _ ⟨U,hu,_,rfl⟩
  exact measurable_sites_disjoint hu

theorem points_closed (s : Config) : IsClosed s.points := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have h : x ∉ s.points ∩ closedBall x 1 := fun h => hx h.1
  filter_upwards [(s.finite_window x 1).isClosed.isOpen_compl.mem_nhds h,
    Metric.closedBall_mem_nhds x (by norm_num : (0:ℝ)<1)] with y hy hyb
  exact fun hs => hy ⟨hs,hyb⟩

private noncomputable def ballAt (i : ℕ × ℕ) : Set Plane :=
  ball (TopologicalSpace.denseSeq Plane i.1) (1/((i.2:ℝ)+1))

private theorem subset_of_same_avoidance (a b : Config)
    (hs : ∀ i, a ∈ miss (ballAt i) ↔ b ∈ miss (ballAt i)) : a.points ⊆ b.points := by
  intro x hx
  by_contra hn
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp (points_closed b).isOpen_compl x hn
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt (half_pos hε)
  have hr : 0 < 1/((m:ℝ)+1) := by positivity
  obtain ⟨n,hn'⟩ := Metric.denseRange_iff.mp (TopologicalSpace.denseRange_denseSeq Plane) x _ hr
  have hmiss : b ∈ miss (ballAt (n,m)) := by
    apply Set.disjoint_left.mpr
    intro y hy hym
    have hd : dist y (TopologicalSpace.denseSeq Plane n) < 1/((m:ℝ)+1) := hym
    have hxy := dist_triangle y (TopologicalSpace.denseSeq Plane n) x
    rw [dist_comm (TopologicalSpace.denseSeq Plane n) x] at hxy
    exact hsub (show y ∈ ball x ε from by change dist y x < ε; linarith) hy
  exact Set.disjoint_left.mp ((hs _).2 hmiss) hx hn'

instance : CountablySeparated Config := by
  refine ⟨⟨Set.range (fun i => miss (ballAt i)), Set.countable_range _, ?_, ?_⟩⟩
  · rintro _ ⟨i,rfl⟩
    exact measurableSet_miss Metric.isOpen_ball.measurableSet Metric.isBounded_ball
  · intro x _ y _ h
    have hi (i : ℕ × ℕ) : x ∈ miss (ballAt i) ↔ y ∈ miss (ballAt i) :=
      h _ ⟨i,rfl⟩
    exact ext_points (Set.Subset.antisymm (subset_of_same_avoidance _ _ hi)
      (subset_of_same_avoidance _ _ (fun i => (hi i).symm)))

private theorem mark_of_tile {z : Cell} {x : Plane} (hx : x ∈ Mecke.tile z) :
    ∃ u : Mark, position z u = x := by
  obtain ⟨h0,h1,h2,h3⟩ := Mecke.tile_subset_cellSquare z hx
  let u : Mark := (⟨x 0 - z.1,by constructor <;> linarith⟩,⟨x 1 - z.2,by constructor <;> linarith⟩)
  use u
  ext i
  fin_cases i <;> simp [u,position]

private theorem continuous_position (z : Cell) : Continuous (position z) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop

theorem ofSample_surjective : Function.Surjective ofSample := by
  classical
  intro s
  have hf (z : Cell) : (s.points ∩ Mecke.tile z).Finite := by
    have hh := (isCompact_range (continuous_position z)).isBounded
    obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall (0:Plane)).mp hh
    exact (s.finite_window 0 r).subset (fun x hx => ⟨hx.1,hr (mark_of_tile hx.2)⟩)
  let V (z : Cell) := (hf z).toFinset
  let e (z : Cell) := Fintype.equivFinOfCardEq (n := (V z).card) (α := ↥(V z)) (by simp)
  have hmem (z : Cell) (x : V z) : x.1 ∈ s.points ∩ Mecke.tile z :=
    (hf z).mem_toFinset.mp x.2
  choose mark hmark using fun z (x : V z) => mark_of_tile (hmem z x).2
  let ω : Sample := fun z => ((V z).card,fun j => if h : j < (V z).card then mark z ((e z).symm ⟨j,h⟩) else 0)
  use ω
  apply ext_points
  ext x
  constructor
  · rintro ⟨z,j,hj,rfl⟩
    change j < (V z).card at hj
    simp only [ω, dif_pos hj, hmark]
    exact (hmem z _).1
  · intro hx
    let z : Cell := (⌊x 0⌋,⌊x 1⌋)
    let v : V z := ⟨x,(hf z).mem_toFinset.mpr ⟨hx,rfl⟩⟩
    let j := e z v
    refine ⟨z,j.val,j.isLt,?_⟩
    simp [ω, j, hmark, v]

end OMA.S_mo_128912.ConfigLaw
end

/- Module Stationarity -/
section
namespace OMA.S_mo_128912.ConfigLaw

open Set MeasureTheory MeasurableSpace Metric

open scoped ENNReal NNReal Topology unitInterval

def translate (v : Plane) (s : Config) : Config where
  points := (fun x : Plane => x + v) '' s.points
  finite_window c R := by
    apply ((s.finite_window (c-v) R).image (fun x : Plane => x+v)).subset
    rintro y ⟨⟨x,hx,rfl⟩,hd⟩
    refine ⟨x,⟨hx,?_⟩,rfl⟩
    simpa [Metric.mem_closedBall, dist_eq_norm, sub_sub_eq_add_sub, add_sub_assoc,
      sub_add_eq_add_sub, add_comm, add_left_comm, add_assoc] using hd

theorem preimage_miss (v : Plane) (U : Set Plane) :
    translate v ⁻¹' miss U = miss ((fun x : Plane => x+v) ⁻¹' U) := by
  ext s
  change Disjoint ((fun x : Plane => x+v) '' s.points) U ↔ Disjoint s.points _
  exact Set.disjoint_image_left

private theorem bounded_preimage_add (v : Plane) {U : Set Plane} (h : Bornology.IsBounded U) :
    Bornology.IsBounded ((fun x : Plane => x+v) ⁻¹' U) := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Plane)).mp h
  refine (Metric.isBounded_iff_subset_closedBall (0 : Plane)).mpr ⟨R + ‖v‖,?_⟩
  intro x hx
  have ha : dist (x+v) 0 ≤ R := hR hx
  have hb := dist_triangle x (x+v) 0
  have hc : dist x (x+v) = ‖v‖ := by simp [dist_eq_norm]
  change dist x 0 ≤ _
  linarith

theorem measurable_translate (v : Plane) : Measurable (translate v) := by
  apply measurable_generateFrom
  rintro _ ⟨U,hu,hb,rfl⟩
  rw [preimage_miss]
  exact measurableSet_miss ((measurable_id.add_const v) hu) (bounded_preimage_add v hb)

theorem avoid_bounded (lam : ℝ≥0) {U : Set Plane} (hu : MeasurableSet U)
    (hb : Bornology.IsBounded U) :
    processLaw lam (ofSample ⁻¹' miss U) = ENNReal.ofReal (Real.exp (-(lam:ℝ) * volume.real U)) := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Plane)).mp hb
  obtain ⟨N,hN⟩ := exists_nat_ge R
  apply Mecke.avoids_probability lam hu (N := N)
  intro x hx
  rw [dist_comm]
  exact (hR hx).trans hN

theorem translate_law (lam : ℝ≥0) (v : Plane) :
    (processLaw lam).map (translate v ∘ ofSample) = (processLaw lam).map ofSample := by
  have hm := (measurable_translate v).comp measurable_ofSample
  apply MeasureTheory.ext_of_generate_finite gen rfl isPiSystem_gen
  · rintro _ ⟨U,hu,hb,rfl⟩
    rw [Measure.map_apply hm (measurableSet_miss hu hb),
      Measure.map_apply measurable_ofSample (measurableSet_miss hu hb),
      Set.preimage_comp, preimage_miss]
    have hp : MeasurableSet ((fun x : Plane => x+v) ⁻¹' U) := (measurable_id.add_const v) hu
    rw [avoid_bounded lam hp (bounded_preimage_add v hb), avoid_bounded lam hu hb]
    simp only [measureReal_def, measure_preimage_add_right]
  · simp [Measure.map_apply, hm, measurable_ofSample]

theorem measurable_event {E : Set Plane → Prop} (h : MeasurableSet {ω : Sample | E (sites ω)}) :
    MeasurableSet {s : Config | E s.points} := by
  let _ : StandardBorelSpace (Set.Icc (0:ℝ) 1) := measurableSet_Icc.standardBorel
  let _ : StandardBorelSpace Mark := StandardBorelSpace.prod
  let _ : StandardBorelSpace (ℕ → Mark) := inferInstance
  let _ : StandardBorelSpace CellSample := StandardBorelSpace.prod
  let _ : StandardBorelSpace Sample := inferInstanceAs (StandardBorelSpace (Cell → CellSample))
  exact (measurable_ofSample.measurableSet_preimage_iff_of_surjective ofSample_surjective).mp h

theorem measure_translated_sites (lam : ℝ≥0) (v : Plane) {E : Set Plane → Prop}
    (hE : MeasurableSet {ω : Sample | E (sites ω)}) :
    processLaw lam {ω | E ((fun x : Plane => x+v) '' sites ω)} = processLaw lam {ω | E (sites ω)} := by
  let A := {s : Config | E s.points}
  have ha : MeasurableSet A := measurable_event hE
  have he := congrArg (fun μ : Measure Config => μ A) (translate_law lam v)
  change (processLaw lam) ((translate v ∘ ofSample) ⁻¹' A) = (processLaw lam) (ofSample ⁻¹' A)
  simpa only [Measure.map_apply ((measurable_translate v).comp measurable_ofSample) ha,
    Measure.map_apply measurable_ofSample ha] using he

end OMA.S_mo_128912.ConfigLaw
end

/- Module CircuitEvent -/
section
namespace OMA.S_mo_128912.Geometry

open MeasureTheory ProbabilityTheory Set Metric TopologicalSpace

open scoped ENNReal NNReal

abbrev BallCode := ℕ × ℕ

noncomputable def basisCenter (i : BallCode) := denseSeq Plane i.1

noncomputable def basisRadius (i : BallCode) : ℝ := 1/(i.2+1 : ℝ)

noncomputable def basisBall (i : BallCode) := ball (basisCenter i) (basisRadius i)

end OMA.S_mo_128912.Geometry
end

/- Module RectangleCrossing -/
section
namespace OMA.S_mo_128912.Geometry

open Set Metric MeasureTheory TopologicalSpace

open scoped ENNReal NNReal

def crossingRectangle (lo hi : Plane) : Set Plane := {z | ∀ j, lo j ≤ z j ∧ z j ≤ hi j}

def rectCross (O : Set Plane) (lo hi : Plane) (i : Fin 2) : Prop :=
  ∃ a b : Plane, a i = lo i ∧ b i = hi i ∧
    ∃ γ : Path a b, range γ ⊆ O ∩ crossingRectangle lo hi

theorem rectCross_mono {P Q : Set Plane} (h : P ⊆ Q) {lo hi : Plane} {i : Fin 2} :
    rectCross P lo hi i → rectCross Q lo hi i := by
  rintro ⟨a,b,ha,hb,γ,hγ⟩
  exact ⟨a,b,ha,hb,γ,fun z hz => ⟨h (hγ hz).1,(hγ hz).2⟩⟩

private theorem finite_rectCross {I : Type*} (D : I → Set Plane) (ho : ∀ i, IsOpen (D i))
    (P : I → Prop) (lo hi : Plane) (j : Fin 2) :
    rectCross (⋃ i : {i // P i}, D i.val) lo hi j ↔
      ∃ F : Finset I, (∀ i ∈ F, P i) ∧ rectCross (⋃ i ∈ F, D i) lo hi j := by
  classical
  constructor
  · rintro ⟨a,b,ha,hb,γ,hγ⟩
    obtain ⟨F,hF⟩ := (isCompact_range γ.continuous).elim_finite_subcover
      (fun i : {i // P i} => D i.val) (fun i => ho i.val) (fun z hz => (hγ hz).1)
    refine ⟨F.image Subtype.val,?_,a,b,ha,hb,γ,?_⟩
    · rintro i hi
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
      exact a.property
    · intro z hz
      obtain ⟨i,hi',hz'⟩ := mem_iUnion₂.mp (hF hz)
      exact ⟨mem_iUnion₂.mpr ⟨i.val,Finset.mem_image_of_mem _ hi',hz'⟩,(hγ hz).2⟩
  · rintro ⟨F,hF,hx⟩
    apply rectCross_mono _ hx
    rintro z hz
    obtain ⟨i,hi,hz'⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion.mpr ⟨⟨i,hF i hi⟩,hz'⟩

private theorem measurable_rectCross_basis (O : Sample → Set Plane) (good : BallCode → Sample → Prop)
    (hG : ∀ i, MeasurableSet {ω | good i ω})
    (hO : ∀ ω, O ω = ⋃ i : {i // good i ω}, basisBall i.val)
    (lo hi : Plane) (j : Fin 2) : MeasurableSet {ω | rectCross (O ω) lo hi j} := by
  simp only [hO,finite_rectCross basisBall (fun _ => isOpen_ball),Set.ofPred_exists]
  refine .iUnion fun F => MeasurableSet.inter ?_ (MeasurableSet.const _)
  change MeasurableSet {ω | ∀ i ∈ F, good i ω}
  simp only [Set.ofPred_forall]
  refine .iInter fun i => ?_
  by_cases hi : i ∈ F
  · simpa [hi] using hG i
  · simp [hi]

private def vacantBall (S : Set Plane) (i : BallCode) : Prop :=
  ∀ w ∈ S, basisRadius i + 1/2 ≤ dist (basisCenter i) w

private theorem vacant_clearance {ω : Sample} {x : Plane} (hx : x ∉ closedOccupied (sites ω)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ sites ω, 1/2+ε ≤ dist x w := by
  let T := sites ω ∩ closedBall x 2
  have hT : T.Finite := finite_sites_inter_closedBall ω x 2
  have hfar (w : Plane) (hw : w ∈ sites ω) : 1/2 < dist x w := by
    by_contra! h
    exact hx (mem_iUnion.mpr ⟨⟨w,hw⟩,h⟩)
  by_cases hn : T.Nonempty
  · obtain ⟨z,hz,hm⟩ := Set.exists_min_image T (dist x) hT hn
    let ε := min 1 (dist x z-1/2)
    refine ⟨ε,lt_min (by norm_num) (sub_pos.mpr (hfar _ hz.1)),?_⟩
    intro w hw
    by_cases hwT : w ∈ T
    · have he : ε ≤ dist x z-1/2 := min_le_right _ _
      linarith [hm w hwT]
    · have he : ε ≤ 1 := min_le_left _ _
      have hd : 2 < dist w x := lt_of_not_ge (fun h => hwT ⟨hw,h⟩)
      linarith [dist_comm w x]
  · refine ⟨1,by norm_num,?_⟩
    intro w hw
    have hd : 2 < dist w x := lt_of_not_ge (fun h => hn ⟨w,hw,h⟩)
    linarith [dist_comm w x]

private theorem vacant_eq_basis (ω : Sample) :
    (closedOccupied (sites ω))ᶜ = ⋃ i : {i // vacantBall (sites ω) i}, basisBall i.val := by
  ext x
  constructor
  · intro hx
    obtain ⟨ε,hε,hgap⟩ := vacant_clearance hx
    obtain ⟨l,hl⟩ := exists_nat_one_div_lt (show 0 < ε/3 by linarith)
    let r : ℝ := 1/(l+1:ℝ)
    have hr : 0 < r := by dsimp [r]; positivity
    obtain ⟨k,hk⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq Plane) x r hr
    have hv : vacantBall (sites ω) (k,l) := by
      intro w hw
      change r + 1/2 ≤ dist (denseSeq Plane k) w
      change r < ε/3 at hl
      linarith [hgap w hw,dist_triangle x (denseSeq Plane k) w]
    exact mem_iUnion.mpr ⟨⟨(k,l),hv⟩,hk⟩
  · intro hx hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨w,hw⟩ := mem_iUnion.mp hz
    change dist x (basisCenter i.val) < basisRadius i.val at hi
    change dist x (w:Plane) ≤ 1/2 at hw
    linarith [i.property w.val w.property,dist_triangle (basisCenter i.val) x w.val,dist_comm (basisCenter i.val) x]

theorem measurable_rectCross_vacant (lo hi : Plane) (j : Fin 2) :
    MeasurableSet {ω | rectCross ((closedOccupied (sites ω))ᶜ) lo hi j} := by
  apply measurable_rectCross_basis _ (fun i ω => vacantBall (sites ω) i) _ vacant_eq_basis
  intro i
  have hn : MeasurableSet {ω | ∃ w ∈ sites ω, dist (basisCenter i) w < basisRadius i + 1/2} :=
    measurable_exists_site _ fun k => measurableSet_lt (measurable_const.dist (measurable_siteAt k)) measurable_const
  convert hn.compl using 1
  ext ω
  simp [vacantBall,not_lt]

end OMA.S_mo_128912.Geometry
end

/- Module RectangleIntersection -/
section
namespace OMA.S_mo_128912.Geometry

open Set Metric TJK

open scoped unitInterval

private def squareCore : Set ℂ := {z | |z.re| ≤ 1/4 ∧ |z.im| ≤ 1/4}

private lemma core_in_disc : squareCore ⊆ closedBall (0:ℂ) 1 := by
  intro z hz
  change dist z 0 ≤ 1
  rw [dist_zero_right]
  linarith [Complex.norm_le_abs_re_add_abs_im z,hz.1,hz.2]

private lemma extend_end (F H : ℂ →ₗ[ℝ] ℝ) (T : Set ℂ) {e c : ℂ}
    (he : e ∈ T) (heD : e ∈ closedBall 0 1) (hcD : c ∈ closedBall 0 1)
    (hside : (F e = 1/4 ∧ F c = 1) ∨ (F e = -(1/4) ∧ F c = -1))
    (hH : |H e| ≤ 1/4) (hcz : H c = 0) :
    JoinedIn (closedBall 0 1 ∩ (T ∪ {z | 1/4 < |F z| ∧ |H z| ≤ 1/4})) e c := by
  apply JoinedIn.of_segment_subset
  intro z hz
  refine ⟨(convex_closedBall (0:ℂ) 1).segment_subset heD hcD hz,?_⟩
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨t,ht,rfl⟩ := hz
  by_cases ht0 : t = 0
  · simpa [ht0] using (Or.inl he : e ∈ (T ∪ {z | 1/4 < |F z| ∧ |H z| ≤ 1/4}))
  right
  have htpos : 0 < t := ht.1.lt_of_ne' ht0
  have h0 : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have h1 : 1-t ≤ 1 := by linarith [ht.1]
  change 1/4 < |F (AffineMap.lineMap e c t)| ∧ |H (AffineMap.lineMap e c t)| ≤ 1/4
  rw [AffineMap.lineMap_apply_module]
  simp only [map_add,map_smul,smul_eq_mul,hcz,mul_zero,add_zero,abs_mul,abs_of_nonneg h0]
  constructor
  · rcases hside with ⟨he,hc⟩ | ⟨he,hc⟩
    · exact lt_of_lt_of_le (by rw [he,hc]; linarith) (le_abs_self _)
    · exact lt_of_lt_of_le (by rw [he,hc]; linarith) (neg_le_abs _)
  · exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans (by simpa using hH)

private lemma cardinal_cross (F H : ℂ →ₗ[ℝ] ℝ) {e w c d : ℂ} (γ : Path e w)
    (hdisc : range γ ⊆ closedBall 0 1)
    (he : F e = 1/4) (hw : F w = -(1/4)) (heH : |H e| ≤ 1/4) (hwH : |H w| ≤ 1/4)
    (hc : F c = 1) (hd : F d = -1) (hcH : H c = 0) (hdH : H d = 0)
    (hcD : c ∈ closedBall 0 1) (hdD : d ∈ closedBall 0 1) :
    JoinedIn (closedBall 0 1 ∩ (range γ ∪ {z | 1/4 < |F z| ∧ |H z| ≤ 1/4})) c d := by
  have e1 := extend_end F H (range γ) γ.source_mem_range (hdisc γ.source_mem_range) hcD
    (Or.inl ⟨he,hc⟩) heH hcH
  have e2 := extend_end F H (range γ) γ.target_mem_range (hdisc γ.target_mem_range) hdD
    (Or.inr ⟨hw,hd⟩) hwH hdH
  exact e1.symm.trans ((show JoinedIn (closedBall 0 1 ∩ (range γ ∪ {z | 1/4 < |F z| ∧ |H z| ≤ 1/4})) e w from ⟨γ,fun t =>
    ⟨hdisc (mem_range_self _),Or.inl (mem_range_self _)⟩⟩).trans e2)

private theorem semicircle_sign :
    Complex.I ∉ circleArc (0+Real.pi) (2*Real.pi-Real.pi) ∧
    -Complex.I ∉ circleArc 0 Real.pi := by
  constructor
  · rintro ⟨t,ht,he⟩
    have hi := congrArg Complex.im he
    simp [expI,Complex.exp_mul_I] at hi
    change Real.sin t = 1 at hi
    have h1 : Real.pi ≤ t := by linarith [ht.1]
    have h2 : t-Real.pi ≤ Real.pi := by linarith [ht.2]
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr h1) h2
    rw [Real.sin_sub] at hsin
    simp at hsin
    linarith
  · rintro ⟨t,ht,he⟩
    have hi := congrArg Complex.im he
    simp [expI,Complex.exp_mul_I] at hi
    change Real.sin t = -1 at hi
    have hn := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by simpa using ht.2)
    linarith

private theorem intersect_square_complex {a b c d : ℂ} (γ : Path a b) (δ : Path c d)
    (ha : a.re = 1/4) (hb : b.re = -(1/4)) (hc : c.im = 1/4) (hd : d.im = -(1/4))
    (hg : range γ ⊆ squareCore) (hδ : range δ ⊆ squareCore) :
    (range γ ∩ range δ).Nonempty := by
  have hγ := cardinal_cross Complex.reCLM.toLinearMap Complex.imCLM.toLinearMap γ
    (hg.trans core_in_disc) ha hb (hg γ.source_mem_range).2 (hg γ.target_mem_range).2
    (c := (1:ℂ)) (d := (-1:ℂ)) (by simp) (by simp) (by simp) (by simp)
    (by simp [Metric.mem_closedBall]) (by simp [Metric.mem_closedBall])
  have hs := cardinal_cross Complex.imCLM.toLinearMap Complex.reCLM.toLinearMap δ
    (hδ.trans core_in_disc) hc hd (hδ δ.source_mem_range).1 (hδ δ.target_mem_range).1
    (c := Complex.I) (d := -Complex.I) (by simp) (by simp) (by simp) (by simp)
    (by simp [Metric.mem_closedBall]) (by simp [Metric.mem_closedBall])
  have hγ' : JoinedIn (closedBall 0 1 ∩ (range γ ∪ {z : ℂ | 1/4 < |z.re| ∧ |z.im| ≤ 1/4}))
      (expI 0) (expI (0+Real.pi)) := by simpa [expI,Complex.exp_mul_I] using hγ
  obtain ⟨Γ,hΓ⟩ := hγ'
  obtain ⟨Δ,hΔ⟩ := hs
  obtain ⟨z,hzD,hzG⟩ := intersect_paths_closed_disk Real.pi_pos (by linarith [Real.pi_pos] : Real.pi < 2*Real.pi)
    (p := Complex.I) (q := -Complex.I) (by simp [circle,Metric.mem_sphere]) (by simp [circle,Metric.mem_sphere])
    semicircle_sign.1 semicircle_sign.2 Δ Γ (by rintro _ ⟨t,rfl⟩; exact (hΔ t).1)
    (by rintro _ ⟨t,rfl⟩; exact (hΓ t).1)
  obtain ⟨t,ht⟩ := hzD
  obtain ⟨u,hu⟩ := hzG
  have hV : z ∈ range δ ∨ (1/4 < |z.im| ∧ |z.re| ≤ 1/4) := ht ▸ (hΔ t).2
  have hH : z ∈ range γ ∨ (1/4 < |z.re| ∧ |z.im| ≤ 1/4) := hu ▸ (hΓ u).2
  rcases hH with hz | hz <;> rcases hV with hz' | hz'
  · exact ⟨z,hz,hz'⟩
  · exact (not_lt_of_ge (hg hz).2 hz'.1).elim
  · exact (not_lt_of_ge (hδ hz').1 hz.1).elim
  · exact (not_lt_of_ge hz'.2 hz.1).elim

private noncomputable def rescaleCoord (a b x : ℝ) := (x-a)/(2*(b-a))-1/4

private lemma scale_faces {a b : ℝ} (h : a < b) :
    rescaleCoord a b a = -(1/4) ∧ rescaleCoord a b b = 1/4 := by
  constructor
  · simp [rescaleCoord]
  · unfold rescaleCoord
    field_simp [sub_ne_zero.mpr h.ne']; ring

private lemma scale_bounds {a b x : ℝ} (hw : a < b) (hx : a ≤ x ∧ x ≤ b) :
    |rescaleCoord a b x| ≤ 1/4 := by
  have hden : 0 < 2*(b-a) := by linarith
  have h0 := div_nonneg (sub_nonneg.mpr hx.1) hden.le
  have h1 : (x-a)/(2*(b-a)) ≤ 1/2 := (div_le_iff₀ hden).mpr (by linarith [hx.2])
  exact abs_le.mpr ⟨by dsimp [rescaleCoord]; linarith,by dsimp [rescaleCoord]; linarith⟩

private noncomputable def rectMap (lo hi z : Plane) : ℂ :=
  ⟨rescaleCoord (lo 0) (hi 0) (z 0),rescaleCoord (lo 1) (hi 1) (z 1)⟩

private theorem rectMap_continuous (lo hi : Plane) : Continuous (rectMap lo hi) := by
  unfold rectMap rescaleCoord
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

private theorem rectMap_injective {lo hi : Plane} (hw : ∀ i, lo i < hi i) :
    Function.Injective (rectMap lo hi) := by
  intro x y h
  have coord {a b x y : ℝ} (hh : a < b) (he : rescaleCoord a b x = rescaleCoord a b y) : x = y := by
    unfold rescaleCoord at he
    field_simp [sub_ne_zero.mpr hh.ne'] at he
    linarith
  ext i
  fin_cases i
  · exact coord (hw 0) (congrArg Complex.re h)
  · exact coord (hw 1) (congrArg Complex.im h)

private theorem rectMap_core {lo hi z : Plane} (hw : ∀ i, lo i < hi i)
    (hz : z ∈ crossingRectangle lo hi) : rectMap lo hi z ∈ squareCore :=
  ⟨scale_bounds (hw 0) (hz 0),scale_bounds (hw 1) (hz 1)⟩

theorem rectCross_intersect {P Q : Set Plane} {lo hi : Plane} (hwh : ∀ i, lo i < hi i)
    (hp : rectCross P lo hi 0) (hq : rectCross Q lo hi 1) :
    (P ∩ Q ∩ crossingRectangle lo hi).Nonempty := by
  obtain ⟨a,b,ha,hb,γ,hγ⟩ := hp
  obtain ⟨c,d,hc,hd,δ,hδ⟩ := hq
  let f := rectMap lo hi
  let Γ := γ.symm.map (rectMap_continuous lo hi)
  let Δ := δ.symm.map (rectMap_continuous lo hi)
  have hΓ : range Γ ⊆ squareCore := by
    rintro _ ⟨t,rfl⟩
    apply rectMap_core hwh
    exact (hγ (γ.symm_range ▸ mem_range_self (f := γ.symm) t)).2
  have hΔ : range Δ ⊆ squareCore := by
    rintro _ ⟨t,rfl⟩
    apply rectMap_core hwh
    exact (hδ (δ.symm_range ▸ mem_range_self (f := δ.symm) t)).2
  have ha' : (f b).re = 1/4 := by change rescaleCoord _ _ (b 0) = _; rw [hb]; exact (scale_faces (hwh 0)).2
  have hb' : (f a).re = -(1/4) := by change rescaleCoord _ _ (a 0) = _; rw [ha]; exact (scale_faces (hwh 0)).1
  have hc' : (f d).im = 1/4 := by change rescaleCoord _ _ (d 1) = _; rw [hd]; exact (scale_faces (hwh 1)).2
  have hd' : (f c).im = -(1/4) := by change rescaleCoord _ _ (c 1) = _; rw [hc]; exact (scale_faces (hwh 1)).1
  obtain ⟨z,⟨u,hu⟩,v,hv⟩ := intersect_square_complex Γ Δ ha' hb' hc' hd' hΓ hΔ
  have hz : γ.symm u = δ.symm v := rectMap_injective hwh (hu.trans hv.symm)
  have hu' := hγ (γ.symm_range ▸ mem_range_self (f := γ.symm) u)
  have hv' := hδ (δ.symm_range ▸ mem_range_self (f := δ.symm) v)
  exact ⟨γ.symm u,⟨hu'.1,hz ▸ hv'.1⟩,hu'.2⟩

theorem rectCross_clip_path {a b : Plane} (γ : Path a b) (lo hi : Plane) (i : Fin 2)
    (ha : a i ≤ lo i) (hw : lo i < hi i) (hb : hi i ≤ b i)
    (hs : ∀ z ∈ range γ, ∀ j, j ≠ i → lo j ≤ z j ∧ z j ≤ hi j) :
    rectCross (range γ) lo hi i := by
  let g (t : unitInterval) := (γ t) i
  have hg : Continuous g := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).comp γ.continuous
  obtain ⟨u,v,huv,hu,hv,hbnd⟩ := clip_continuous_levels g hg
    (by simpa [g] using ha) hw (by simpa [g] using hb)
  refine ⟨γ u,γ v,hu,hv,γ.subpath u v,?_⟩
  rw [Path.range_subpath_of_le _ _ _ huv.le]
  rintro _ ⟨t,ht,rfl⟩
  refine ⟨mem_range_self t,fun j => ?_⟩
  by_cases hji : j = i
  · subst j; exact hbnd _ ht
  · exact hs _ (mem_range_self _) j hji

end OMA.S_mo_128912.Geometry
end

/- Module CrossingGlue -/
section
namespace OMA.S_mo_128912.Geometry

open Set

open scoped unitInterval

noncomputable def axisCorner (i : Fin 2) (a b : ℝ) : Plane :=
  WithLp.toLp 2 (fun k => if k = i then a else b)

@[simp] theorem axisCorner_apply (i k : Fin 2) (a b : ℝ) :
    axisCorner i a b k = if k = i then a else b := rfl

def axisCross (O : Set Plane) (i : Fin 2) (l r b t : ℝ) : Prop :=
  rectCross O (axisCorner i l b) (axisCorner i r t) i

theorem axisCorner_swap {i j : Fin 2} (hij : i ≠ j) (a b : ℝ) :
    axisCorner j a b = axisCorner i b a := by
  ext k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

private lemma axisRect_sub (i : Fin 2) {l r l' r' b t b' t' : ℝ}
    (hl : l' ≤ l) (hr : r ≤ r') (hb : b' ≤ b) (ht : t ≤ t') :
    crossingRectangle (axisCorner i l b) (axisCorner i r t) ⊆
      crossingRectangle (axisCorner i l' b') (axisCorner i r' t') := by
  intro z hz k
  have hk := hz k
  by_cases he : k = i <;> simp only [axisCorner_apply,he,if_pos,if_neg] at hk ⊢
  · exact ⟨hl.trans hk.1,hk.2.trans hr⟩
  · exact ⟨hb.trans hk.1,hk.2.trans ht⟩

private theorem clip_axis_trace {i : Fin 2} {l r l' r' b t : ℝ} {a c : Plane}
    (γ : Path a c) (ha : a i = l) (hc : c i = r)
    (hs : range γ ⊆ crossingRectangle (axisCorner i l b) (axisCorner i r t))
    (hl : l ≤ l') (hw : l' < r') (hr : r' ≤ r) :
    axisCross (range γ) i l' r' b t := by
  apply rectCross_clip_path
  · simpa [ha] using hl
  · simpa using hw
  · simpa [hc] using hr
  · intro z hz j hji
    simpa [hji] using hs hz j

theorem axisCross_shorten {O : Set Plane} {i : Fin 2} {l r l' r' b t : ℝ}
    (h : axisCross O i l r b t) (hl : l ≤ l') (hw : l' < r') (hr : r' ≤ r) :
    axisCross O i l' r' b t := by
  obtain ⟨a,c,ha,hc,γ,hγ⟩ := h
  apply rectCross_mono (fun z hz => (hγ hz).1)
  exact clip_axis_trace γ (by simpa using ha) (by simpa using hc) (fun z hz => (hγ hz).2) hl hw hr

theorem axisCross_widen {O : Set Plane} {i : Fin 2} {l r b t b' t' : ℝ}
    (h : axisCross O i l r b t) (hb : b' ≤ b) (ht : t ≤ t') : axisCross O i l r b' t' := by
  obtain ⟨a,c,ha,hc,γ,hγ⟩ := h
  refine ⟨a,c,by simpa using ha,by simpa using hc,γ,?_⟩
  exact fun z hz => ⟨(hγ hz).1,axisRect_sub i le_rfl le_rfl hb ht (hγ hz).2⟩

private theorem axes_intersect {P Q : Set Plane} {i j : Fin 2} (hij : i ≠ j) {l r b t : ℝ}
    (hl : l < r) (hb : b < t) (hP : axisCross P i l r b t) (hQ : axisCross Q j b t l r) :
    (P ∩ Q).Nonempty := by
  have hQ' : rectCross Q (axisCorner i l b) (axisCorner i r t) j := by
    unfold axisCross at hQ
    simpa only [axisCorner_swap hij] using hQ
  have hwh : ∀ k, axisCorner i l b k < axisCorner i r t k := by
    intro k; by_cases he : k=i <;> simp [he,hl,hb]
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · obtain ⟨z,h,-⟩ := rectCross_intersect hwh hP hQ'
    exact ⟨z,h⟩
  · obtain ⟨z,⟨hq,hp⟩,-⟩ := rectCross_intersect hwh hQ' hP
    exact ⟨z,hp,hq⟩
  · exact (hij rfl).elim

theorem axisCross_glue {O : Set Plane} {i j : Fin 2} (hij : i ≠ j) {a b c d u v : ℝ}
    (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) (huv : u < v)
    (hp : axisCross O i a c u v) (hq : axisCross O i b d u v)
    (hs : axisCross O j u v b c) : axisCross O i a d u v := by
  obtain ⟨p,p',hp1,hp2,P,hP⟩ := hp
  obtain ⟨q,q',hq1,hq2,Q,hQ⟩ := hq
  obtain ⟨s,s',hs1,hs2,S,hS⟩ := hs
  have hPc := clip_axis_trace P (by simpa using hp1) (by simpa using hp2)
    (fun z hz => (hP hz).2) hab hbc le_rfl
  have hQc := clip_axis_trace Q (by simpa using hq1) (by simpa using hq2)
    (fun z hz => (hQ hz).2) le_rfl hbc hcd
  have hSc : axisCross (range S) j u v b c :=
    ⟨s,s',hs1,hs2,S,fun z hz => ⟨hz,(hS hz).2⟩⟩
  obtain ⟨x,hxP,hxS⟩ := axes_intersect hij hbc huv hPc hSc
  obtain ⟨y,hyQ,hyS⟩ := axes_intersect hij hbc huv hQc hSc
  let D := O ∩ crossingRectangle (axisCorner i a u) (axisCorner i d v)
  have hP' : range P ⊆ D := fun z hz => ⟨(hP hz).1,axisRect_sub i le_rfl hcd le_rfl le_rfl (hP hz).2⟩
  have hQ' : range Q ⊆ D := fun z hz => ⟨(hQ hz).1,axisRect_sub i hab le_rfl le_rfl le_rfl (hQ hz).2⟩
  have hS' : range S ⊆ D := by
    intro z hz
    refine ⟨(hS hz).1,axisRect_sub i hab hcd le_rfl le_rfl ?_⟩
    simpa only [axisCorner_swap hij] using (hS hz).2
  have conn {a b : Plane} (γ : Path a b) {x y : Plane} (hx : x ∈ range γ) (hy : y ∈ range γ) : JoinedIn (range γ) x y := by
    obtain ⟨t,rfl⟩ := hx
    obtain ⟨u,rfl⟩ := hy
    exact ⟨γ.subpath t u,fun z => mem_range_self (f := γ) (Set.Icc.convexComb t u z)⟩
  have p1 := (conn P P.source_mem_range hxP).mono hP'
  have p2 := (conn S hxS hyS).mono hS'
  have p3 := (conn Q hyQ Q.target_mem_range).mono hQ'
  obtain ⟨γ,hγ⟩ := (p1.trans p2).trans p3
  exact ⟨p,q',hp1,hq2,γ,fun _ ⟨t,ht⟩ => ht ▸ hγ t⟩

theorem nine_strip_of_seven {O : Set Plane} {i j : Fin 2} (hij : i ≠ j) (x y r : ℝ) (hr : 0 < r)
    (hH : ∀ k : Fin 4, axisCross O i (x+2*(k:ℝ)*r) (x+(2*(k:ℝ)+3)*r) y (y+r))
    (hV : ∀ k : Fin 3, axisCross O j (y-r) (y+2*r) (x+(2*(k:ℝ)+2)*r) (x+(2*(k:ℝ)+3)*r)) :
    axisCross O i x (x+9*r) y (y+r) := by
  have h0 := hH 0
  have h1 := hH 1
  have h2 := hH 2
  have h3 := hH 3
  have v0 := axisCross_shorten (hV 0) (l' := y) (r' := y+r) (by linarith) (by linarith) (by linarith)
  have v1 := axisCross_shorten (hV 1) (l' := y) (r' := y+r) (by linarith) (by linarith) (by linarith)
  have v2 := axisCross_shorten (hV 2) (l' := y) (r' := y+r) (by linarith) (by linarith) (by linarith)
  norm_num at h0 h1 h2 h3 v0 v1 v2
  have join1 := axisCross_glue hij (by linarith) (by linarith) (by linarith) (by linarith) h0 h1 v0
  have join2 := axisCross_glue hij (by linarith) (by linarith) (by linarith) (by linarith) join1 h2 v1
  exact axisCross_glue hij (by linarith) (by linarith) (by linarith) (by linarith) join2 h3 v2

end OMA.S_mo_128912.Geometry
end

/- Module CrossingIndependence -/
section
namespace OMA.S_mo_128912.Geometry

open Set Metric MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal

private instance (lam : ℝ≥0) : IsProbabilityMeasure (cellLaw lam) := by unfold cellLaw; infer_instance

noncomputable def rectangleCells (lo hi : Plane) : Finset Cell :=
  Finset.Icc (⌊lo 0⌋-2) (⌊hi 0⌋+2) ×ˢ Finset.Icc (⌊lo 1⌋-2) (⌊hi 1⌋+2)

private def cellCoord (k : Cell) (i : Fin 2) : ℤ := if i = 0 then k.1 else k.2

private lemma cellCoord_mem {k : Cell} {lo hi : Plane} (h : k ∈ rectangleCells lo hi) (i : Fin 2) :
    ⌊lo i⌋ - 2 ≤ cellCoord k i ∧ cellCoord k i ≤ ⌊hi i⌋+2 := by
  simp only [rectangleCells,Finset.mem_product,Finset.mem_Icc] at h
  fin_cases i <;> simp [cellCoord,h.1,h.2]

private lemma supporting_cell {lo hi x : Plane} (hx : x ∈ crossingRectangle lo hi)
    (k : Cell) (u : Mark) (hd : dist x (position k u) ≤ 1) : k ∈ rectangleCells lo hi := by
  have hm := PoissonPaths.position_inCell k u
  have bound (j : Fin 2) (n : ℤ) (h1 : (n:ℝ) ≤ position k u j) (h2 : position k u j ≤ n+1) :
      ⌊lo j⌋ - 2 ≤ n ∧ n ≤ ⌊hi j⌋+2 := by
    have hh : |x j - position k u j| ≤ 1 := by
      simpa [Real.dist_eq] using (PiLp.dist_apply_le x (position k u) j).trans hd
    obtain ⟨hl,hr⟩ := abs_le.mp hh
    obtain ⟨hx1,hx2⟩ := hx j
    constructor
    · exact_mod_cast (show (⌊lo j⌋:ℝ) - 2 ≤ n by linarith [Int.floor_le (lo j)])
    · exact_mod_cast (show (n:ℝ) ≤ ⌊hi j⌋+2 by linarith [Int.lt_floor_add_one (hi j)])
  exact Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr (bound 0 k.1 hm.1 hm.2.1),Finset.mem_Icc.mpr (bound 1 k.2 hm.2.2.1 hm.2.2.2)⟩

private lemma site_in_other {lo hi x w : Plane} {s t : Sample}
    (h : ∀ k ∈ rectangleCells lo hi, s k = t k) (hr : x ∈ crossingRectangle lo hi)
    (hw : w ∈ sites s) (hd : dist x w ≤ 1) : w ∈ sites t := by
  obtain ⟨k,j,hj,he⟩ := hw
  have hk := supporting_cell hr k ((s k).2 j) (he ▸ hd)
  exact ⟨k,j,by simpa [← h k hk] using hj,by simpa [← h k hk] using he⟩

private theorem depends_grain_event (O : Set Plane → Set Plane) (lo hi : Plane) (i : Fin 2)
    (hmono : ∀ {s t : Sample}, (∀ k ∈ rectangleCells lo hi, s k = t k) →
      O (sites s) ∩ crossingRectangle lo hi ⊆ O (sites t) ∩ crossingRectangle lo hi) :
    DependsOn (fun ω : Sample => rectCross (O (sites ω)) lo hi i) (rectangleCells lo hi : Set Cell) := by
  intro s t h
  change rectCross (O (sites s)) lo hi i = rectCross (O (sites t)) lo hi i
  unfold rectCross
  rw [Set.Subset.antisymm (hmono h) (hmono (fun k hk => (h k hk).symm))]

theorem depends_closed_crossing (lo hi : Plane) (i : Fin 2) :
    DependsOn (fun ω : Sample => rectCross (closedOccupied (sites ω)) lo hi i) (rectangleCells lo hi : Set Cell) := by
  apply depends_grain_event
  rintro s t h x ⟨hx,hr⟩
  obtain ⟨w,hw⟩ := mem_iUnion.mp hx
  change dist x (w:Plane) ≤ 1/2 at hw
  exact ⟨mem_iUnion.mpr ⟨⟨w.val,site_in_other h hr w.property (by linarith)⟩,hw⟩,hr⟩

theorem depends_vacant_crossing (lo hi : Plane) (i : Fin 2) :
    DependsOn (fun ω : Sample => rectCross (closedOccupied (sites ω))ᶜ lo hi i) (rectangleCells lo hi : Set Cell) := by
  apply depends_grain_event (fun S => (closedOccupied S)ᶜ)
  rintro s t h x ⟨hx,hr⟩
  refine ⟨fun ht => ?_,hr⟩
  obtain ⟨w,hw⟩ := mem_iUnion.mp ht
  change dist x (w:Plane) ≤ 1/2 at hw
  exact hx (mem_iUnion.mpr ⟨⟨w.val,site_in_other (fun k hk => (h k hk).symm) hr w.property (by linarith)⟩,hw⟩)

private def blankCell : CellSample := (0,fun _ => (0,0))

private noncomputable def fillCells (W : Finset Cell) (s : W → CellSample) (i : Cell) : CellSample :=
  if h : i ∈ W then s ⟨i,h⟩ else blankCell

private lemma measurable_fillCells (W : Finset Cell) : Measurable (fillCells W) := by
  classical
  apply measurable_pi_lambda
  intro i
  by_cases h : i ∈ W
  · simpa [fillCells,h] using (measurable_pi_apply (a := ⟨i,h⟩) (X := fun _ : W => CellSample))
  · simpa [fillCells,h] using (measurable_const (a := blankCell) : Measurable (fun _ : W → CellSample => blankCell))

private theorem independent_local (lam : ℝ≥0) (A B : Set Sample) (W V : Finset Cell)
    (hW : Disjoint W V) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hdA : DependsOn (fun ω : Sample => ω ∈ A) (W : Set Cell))
    (hdB : DependsOn (fun ω : Sample => ω ∈ B) (V : Set Cell)) :
    processLaw lam (A ∩ B) = processLaw lam A * processLaw lam B := by
  classical
  let read (F : Finset Cell) (s : Sample) (i : F) := s i.val
  have fact (F : Finset Cell) (D : Set Sample) (hD : DependsOn (fun ω : Sample => ω ∈ D) (F : Set Cell)) :
      D = read F ⁻¹' (fillCells F ⁻¹' D) := by
    ext ω
    apply Iff.of_eq
    exact hD (x := ω) (y := fillCells F (read F ω)) (fun i hi => by
      simp [fillCells,show i ∈ F from hi,read])
  have hi : iIndepFun (fun (k : Cell) (ω : Sample) => ω k) (processLaw lam) :=
    iIndepFun_infinitePi (P := fun _ : Cell => cellLaw lam) (X := fun _ x => x) (fun _ => measurable_id)
  have hind : IndepFun (read W) (read V) (processLaw lam) := hi.indepFun_finset W V hW (fun k => measurable_pi_apply k)
  rw [fact W A hdA,fact V B hdB]
  exact hind.measure_inter_preimage_eq_mul _ _ (measurable_fillCells W hA) (measurable_fillCells V hB)

private theorem separated_cells {i j : Fin 2} (hij : i ≠ j) (x y r : ℝ)  :
    Disjoint (rectangleCells (axisCorner i x y) (axisCorner i (x+9*r) (y+r)))
      (rectangleCells (axisCorner i x (y+r+8)) (axisCorner i (x+9*r) (y+2*r+8))) := by
  apply Finset.disjoint_left.mpr
  intro k h1 h2
  have hleft := (cellCoord_mem h1 j).2
  have hright := (cellCoord_mem h2 j).1
  simp only [axisCorner_apply,if_neg hij.symm] at hleft hright
  have hgap : (⌊y+r+8⌋ : ℝ)-2 ≤ (⌊y+r⌋ : ℝ)+2 := by exact_mod_cast hright.trans hleft
  linarith [Int.floor_le (y+r),Int.lt_floor_add_one (y+r+8)]

theorem measure_parallel_strip_failures (O : Sample → Set Plane)
    (hm : ∀ lo hi i, MeasurableSet {ω | rectCross (O ω) lo hi i})
    (hdep : ∀ lo hi i, DependsOn (fun ω => rectCross (O ω) lo hi i) (rectangleCells lo hi : Set Cell))
    (lam : ℝ≥0) {i j : Fin 2} (hij : i ≠ j) (x y r : ℝ)  :
    let A := {ω : Sample | ¬ axisCross (O ω) i x (x+9*r) y (y+r)}
    let B := {ω : Sample | ¬ axisCross (O ω) i x (x+9*r) (y+r+8) (y+2*r+8)}
    processLaw lam (A ∩ B) = processLaw lam A * processLaw lam B := by
  intro A B
  apply independent_local lam A B _ _ (separated_cells hij x y r)
    (hm _ _ _).compl (hm _ _ _).compl
  · intro s t h
    exact congrArg Not (hdep _ _ _ h)
  · intro s t h
    exact congrArg Not (hdep _ _ _ h)

end OMA.S_mo_128912.Geometry
end

/- Module CrossingAmplification -/
section
namespace OMA.S_mo_128912.Geometry

open Set MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal

def hardBound (lam : ℝ≥0) (O : Sample → Set Plane) (r p : ℝ) : Prop :=
  ∀ (i : Fin 2) (x y : ℝ),
    processLaw lam {ω | ¬ axisCross (O ω) i x (x+3*r) y (y+r)} ≤ ENNReal.ofReal p

theorem nine_strip_failure {lam : ℝ≥0} {O : Sample → Set Plane} {r p : ℝ}
    (hr : 0 < r) (hp : 0 ≤ p) (hb : hardBound lam O r p) (i : Fin 2) (x y : ℝ) :
    processLaw lam {ω | ¬ axisCross (O ω) i x (x+9*r) y (y+r)} ≤ ENNReal.ofReal (7*p) := by
  let j := i.rev
  have hij : i ≠ j := by fin_cases i <;> decide
  let H (k : Fin 4) := {ω : Sample | ¬ axisCross (O ω) i (x+2*(k:ℝ)*r) (x+(2*(k:ℝ)+3)*r) y (y+r)}
  let V (k : Fin 3) := {ω : Sample | ¬ axisCross (O ω) j (y-r) (y+2*r) (x+(2*(k:ℝ)+2)*r) (x+(2*(k:ℝ)+3)*r)}
  have hH (k : Fin 4) : processLaw lam (H k) ≤ ENNReal.ofReal p := by
    have h := hb i (x+2*(k:ℝ)*r) y
    rwa [show x+2*(k:ℝ)*r+3*r = x+(2*(k:ℝ)+3)*r by ring] at h
  have hV (k : Fin 3) : processLaw lam (V k) ≤ ENNReal.ofReal p := by
    have h := hb j (y-r) (x+(2*(k:ℝ)+2)*r)
    rwa [show y-r+3*r = y+2*r by ring,show x+(2*(k:ℝ)+2)*r+r = x+(2*(k:ℝ)+3)*r by ring] at h
  calc
    _ ≤ processLaw lam ((⋃ k, H k) ∪ ⋃ k, V k) := by
      apply measure_mono
      intro ω hω
      by_contra hn
      apply hω
      apply nine_strip_of_seven hij x y r hr
      · intro k; by_contra hh; exact hn (Or.inl (mem_iUnion.mpr ⟨k,hh⟩))
      · intro k; by_contra hh; exact hn (Or.inr (mem_iUnion.mpr ⟨k,hh⟩))
    _ ≤ _ := measure_union_le _ _
    _ ≤ (∑ k, processLaw lam (H k)) + ∑ k, processLaw lam (V k) :=
      add_le_add (measure_iUnion_fintype_le _ _) (measure_iUnion_fintype_le _ _)
    _ ≤ (∑ _ : Fin 4, ENNReal.ofReal p) + ∑ _ : Fin 3, ENNReal.ofReal p :=
      add_le_add (Finset.sum_le_sum (fun k _ => hH k)) (Finset.sum_le_sum (fun k _ => hV k))
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 7)]
      norm_num only [ENNReal.ofReal_ofNat]
      rw [← add_mul]
      norm_num

theorem hardBound_step {lam : ℝ≥0} {O : Sample → Set Plane} {r p : ℝ}
    (hm : ∀ lo hi i, MeasurableSet {ω | rectCross (O ω) lo hi i})
    (hdep : ∀ lo hi i, DependsOn (fun ω => rectCross (O ω) lo hi i) (rectangleCells lo hi : Set Cell))
    (hr : 32 ≤ r) (hp : 0 ≤ p) (hb : hardBound lam O r p) :
    hardBound lam O (2*r+8) (49*p^2) := by
  intro i x y
  let A := {ω : Sample | ¬ axisCross (O ω) i x (x+9*r) y (y+r)}
  let B := {ω : Sample | ¬ axisCross (O ω) i x (x+9*r) (y+r+8) (y+2*r+8)}
  have hij : i ≠ i.rev := by fin_cases i <;> decide
  have hA := nine_strip_failure (by linarith : 0 < r) hp hb i x y
  have hB := nine_strip_failure (by linarith : 0 < r) hp hb i x (y+r+8)
  rw [show y+r+8+r=y+2*r+8 by ring] at hB
  calc
    _ ≤ processLaw lam (A ∩ B) := by
      apply measure_mono
      intro ω hω
      constructor
      · intro h
        exact hω (axisCross_widen (axisCross_shorten h le_rfl (by linarith) (by linarith)) le_rfl (by linarith))
      · intro h
        exact hω (axisCross_widen (axisCross_shorten h le_rfl (by linarith) (by linarith)) (by linarith) (by linarith))
    _ = _ := measure_parallel_strip_failures O hm hdep lam hij x y r
    _ ≤ ENNReal.ofReal (7*p) * ENNReal.ofReal (7*p) := mul_le_mul' hA hB
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

noncomputable def doublingRadius (r : ℝ) (k : ℕ) : ℝ := (r+8)*(2:ℝ)^k-8

theorem doublingRadius_ge {r : ℝ} (hr : 32 ≤ r) (k : ℕ) : r ≤ doublingRadius r k := by
  unfold doublingRadius
  have h := mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k)) (by linarith : 0 ≤ r+8)
  linarith

theorem doublingRadius_succ (r : ℝ) (k : ℕ) : doublingRadius r (k+1) = 2*doublingRadius r k+8 := by
  unfold doublingRadius
  rw [pow_succ]
  ring

theorem amplify_one_scale {lam : ℝ≥0} {O : Sample → Set Plane} {r : ℝ}
    (hm : ∀ lo hi i, MeasurableSet {ω | rectCross (O ω) lo hi i})
    (hdep : ∀ lo hi i, DependsOn (fun ω => rectCross (O ω) lo hi i) (rectangleCells lo hi : Set Cell))
    (hr : 32 ≤ r) (hb : hardBound lam O r (1/100)) (k : ℕ) :
    hardBound lam O (doublingRadius r k) ((1/50)*(1/2:ℝ)^(2^k)) := by
  induction k with
  | zero => convert hb using 1 <;> norm_num [doublingRadius]
  | succ k ih =>
    rw [doublingRadius_succ]
    have hs := hardBound_step hm hdep (hr.trans (doublingRadius_ge hr k)) (by positivity) ih
    intro i x y
    apply (hs i x y).trans
    apply ENNReal.ofReal_le_ofReal
    rw [show 2^(k+1)=2^k*2 by rw [pow_succ],pow_mul]
    nlinarith [sq_nonneg ((1/2:ℝ)^(2^k))]

end OMA.S_mo_128912.Geometry
end

/- Module SquareCircuits -/
section
namespace OMA.S_mo_128912.Geometry

open MeasureTheory ProbabilityTheory Set Metric

open scoped ENNReal NNReal

def boxRadius (w : Plane) : ℝ := max |w 0| |w 1|

def squareCircuit (O : Set Plane) (r : ℝ) : Prop :=
  ∃ (a : Plane) (γ : Path a a), range γ ⊆ O ∧
    (∀ w ∈ range γ, r ≤ boxRadius w ∧ boxRadius w ≤ 2*r) ∧
    0 ∉ range γ ∧ Bornology.IsBounded (connectedComponentIn (range γ)ᶜ 0)

end OMA.S_mo_128912.Geometry
end

/- Module FourStrips -/
section
namespace OMA.S_mo_128912.Geometry

open Set Metric MeasureTheory Filter

open scoped unitInterval ENNReal NNReal

def sideLo (r : ℝ) (neg : Bool) := if neg then -2*r else r

def sideHi (r : ℝ) (neg : Bool) := if neg then -r else 2*r

def stripLo (r : ℝ) (i : Fin 2) (neg : Bool) : Plane :=
  WithLp.toLp 2 fun j => if j = i then -2*r else sideLo r neg

def stripHi (r : ℝ) (i : Fin 2) (neg : Bool) : Plane :=
  WithLp.toLp 2 fun j => if j = i then 2*r else sideHi r neg

def fourStripCrossings (O : Set Plane) (r : ℝ) : Prop :=
  ∀ (i : Fin 2) (b : Bool), rectCross O (stripLo r i b) (stripHi r i b) i

private theorem axis_swap_ne (i : Fin 2) : i.rev ≠ i := by fin_cases i <;> decide

private theorem interval_bounds {r : ℝ} (hr : 0 < r) (b : Bool) :
    -2*r ≤ sideLo r b ∧ sideLo r b < sideHi r b ∧ sideHi r b ≤ 2*r := by
  cases b <;> dsimp [sideLo,sideHi] <;> exact ⟨by linarith,by linarith,by linarith⟩

private theorem strip_width {r : ℝ} (hr : 0 < r) (i : Fin 2) (b : Bool) (j : Fin 2) :
    stripLo r i b j < stripHi r i b j := by
  by_cases he : j = i
  · simp [stripLo,stripHi,PiLp.toLp_apply,he]; linarith
  · simpa [stripLo,stripHi,PiLp.toLp_apply,he] using (interval_bounds hr b).2.1

private theorem clip_cross {O : Set Plane} {a b c d : Plane} {i : Fin 2}
    (h : rectCross O a b i) (h1 : a i ≤ c i) (h2 : c i < d i) (h3 : d i ≤ b i)
    (hs : ∀ j, j ≠ i → c j ≤ a j ∧ b j ≤ d j) : rectCross O c d i := by
  obtain ⟨x,y,hx,hy,γ,hγ⟩ := h
  apply rectCross_mono (fun z hz => (hγ hz).1)
  apply rectCross_clip_path γ _ _ i (hx ▸ h1) h2 (hy ▸ h3)
  intro z hz j hj
  exact ⟨(hs j hj).1.trans ((hγ hz).2 j).1,((hγ hz).2 j).2.trans (hs j hj).2⟩

private theorem adjacent_crossings_meet {r : ℝ} (hr : 0 < r) (b d : Bool) {P Q : Set Plane}
    (hp : rectCross P (stripLo r 0 b) (stripHi r 0 b) 0)
    (hq : rectCross Q (stripLo r 1 d) (stripHi r 1 d) 1) : (P ∩ Q).Nonempty := by
  let lo : Plane := !₂[sideLo r d, sideLo r b]
  let hi : Plane := !₂[sideHi r d, sideHi r b]
  have hw : ∀ i, lo i < hi i := by
    intro i
    fin_cases i
    · exact (interval_bounds hr d).2.1
    · exact (interval_bounds hr b).2.1
  have hp' : rectCross P lo hi 0 := by
    apply clip_cross hp (by exact (interval_bounds hr d).1) (hw 0) (by exact (interval_bounds hr d).2.2)
    intro j hj
    fin_cases j <;> simp_all [lo,hi,stripLo,stripHi,PiLp.toLp_apply]
  have hq' : rectCross Q lo hi 1 := by
    apply clip_cross hq (by exact (interval_bounds hr b).1) (hw 1) (by exact (interval_bounds hr b).2.2)
    intro j hj
    fin_cases j <;> simp_all [lo,hi,stripLo,stripHi,PiLp.toLp_apply]
  exact (rectCross_intersect hw hp' hq').mono inter_subset_left

private theorem abs_coord_le (x : Plane) (i : Fin 2) : |x i| ≤ boxRadius x := by
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

private theorem abs_coord_eq (x : Plane) : ∃ i : Fin 2, |x i| = boxRadius x := by
  by_cases h : |x 0| ≤ |x 1|
  · exact ⟨1,(max_eq_right h).symm⟩
  · exact ⟨0,(max_eq_left (le_of_not_ge h)).symm⟩

private theorem continuous_boxRadius : Continuous boxRadius :=
  ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).abs).max
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).abs)

private theorem crosses_short_side {a b : Plane} (γ : Path a b) {r : ℝ} (hr : 0 < r)
    (ha : boxRadius a = 0) (hb : boxRadius b = 2*r)
    (hband : ∀ z ∈ range γ, boxRadius z ≤ 2*r) :
    ∃ (i : Fin 2) (neg : Bool), rectCross (range γ) (stripLo r i neg) (stripHi r i neg) i.rev := by
  obtain ⟨j,hj⟩ := abs_coord_eq b
  have hjb := hj.trans hb
  have hja : a j = 0 := abs_eq_zero.mp ((abs_coord_le a j).trans_eq ha |>.antisymm (abs_nonneg _))
  have hne : j ≠ j.rev := (axis_swap_ne j).symm
  have horth (z : Plane) (hz : z ∈ range γ) (k : Fin 2) (hk : k ≠ j) (neg : Bool) :
      stripLo r j.rev neg k ≤ z k ∧ z k ≤ stripHi r j.rev neg k := by
    have he : k = j.rev := by fin_cases j <;> fin_cases k <;> simp_all
    simpa only [stripLo,stripHi,PiLp.toLp_apply,if_pos he,neg_mul] using
      abs_le.mp ((abs_coord_le z k).trans (hband z hz))
  by_cases hsign : 0 ≤ b j
  · refine ⟨j.rev,false,?_⟩
    rw [Fin.rev_rev]
    apply rectCross_clip_path γ _ _ j
    · simp [stripLo,PiLp.toLp_apply,hne,sideLo,hja,hr.le]
    · exact strip_width hr _ _ j
    · simpa [stripHi,PiLp.toLp_apply,hne,sideHi,abs_of_nonneg hsign] using hjb.ge
    · exact fun z hz k hk => horth z hz k hk false
  · refine ⟨j.rev,true,?_⟩
    rw [Fin.rev_rev,← γ.symm_range]
    apply rectCross_clip_path γ.symm _ _ j
    · simp only [stripLo,PiLp.toLp_apply,if_neg hne,sideLo,ite_true]
      rw [abs_of_neg (lt_of_not_ge hsign)] at hjb
      linarith
    · exact strip_width hr _ _ j
    · simp [stripHi,PiLp.toLp_apply,hne,sideHi,hja,hr.le]
    · intro z hz k hk
      exact horth z (γ.symm_range ▸ hz) k hk true

private theorem escaping_path_crosses {w : Plane} (γ : Path 0 w) {r : ℝ} (hr : 0 < r)
    (hw : 2*r ≤ boxRadius w) :
    ∃ (i : Fin 2) (neg : Bool), rectCross (range γ) (stripLo r i neg) (stripHi r i neg) i.rev := by
  let g (t : unitInterval) := boxRadius (γ t)
  obtain ⟨a,b,hab,ha,hb,hband⟩ := clip_continuous_levels g (continuous_boxRadius.comp γ.continuous)
    (r := 0) (by simp [g,boxRadius]) (show 0 < 2*r by positivity) (by simpa [g] using hw)
  let δ := γ.subpath a b
  have hd : range δ = γ '' Icc a b := Path.range_subpath_of_le _ _ _ hab.le
  obtain ⟨i,neg,hc⟩ := crosses_short_side δ hr ha hb (by
    rw [hd]
    rintro _ ⟨t,ht,rfl⟩
    exact (hband _ ht).2)
  exact ⟨i,neg,rectCross_mono (hd ▸ image_subset_range _ _) hc⟩

private theorem strip_radial_bounds {r : ℝ} (hr : 0 < r) {i : Fin 2} {b : Bool} {z : Plane}
    (hz : z ∈ crossingRectangle (stripLo r i b) (stripHi r i b)) : r ≤ boxRadius z ∧ boxRadius z ≤ 2*r := by
  have h : ∀ j, -2*r ≤ z j ∧ z j ≤ 2*r := by
    intro j
    have hj := hz j
    by_cases e : j = i
    · simpa [stripLo,stripHi,PiLp.toLp_apply,e] using hj
    · simp only [stripLo,stripHi,PiLp.toLp_apply,if_neg e] at hj
      exact ⟨(interval_bounds hr b).1.trans hj.1,hj.2.trans (interval_bounds hr b).2.2⟩
  have he := hz i.rev
  simp only [stripLo,stripHi,PiLp.toLp_apply,if_neg (axis_swap_ne i)] at he
  have hl : r ≤ |z i.rev| := by
    cases b
    · exact he.1.trans (le_abs_self _)
    · have hv : z i.rev ≤ -r := he.2
      linarith [neg_abs_le (z i.rev)]
  exact ⟨hl.trans (abs_coord_le _ _),max_le (abs_le.mpr (by simpa only [neg_mul] using h 0))
    (abs_le.mpr (by simpa only [neg_mul] using h 1))⟩

private theorem bounded_of_box {K : Set Plane} {r : ℝ} (hr : 0 < r) (h : ∀ z ∈ K, boxRadius z ≤ 2*r) :
    Bornology.IsBounded K := by
  apply (isBounded_iff_subset_closedBall 0).2 ⟨4*r,?_⟩
  intro z hz
  have ha := (abs_coord_le z 0).trans (h z hz)
  have hb := (abs_coord_le z 1).trans (h z hz)
  rw [mem_closedBall,dist_zero_right,EuclideanSpace.norm_eq,Fin.sum_univ_two,Real.sqrt_le_iff]
  simp only [Real.norm_eq_abs]
  exact ⟨by positivity,by nlinarith [mul_self_le_mul_self (abs_nonneg _) ha,mul_self_le_mul_self (abs_nonneg _) hb,sq_nonneg r]⟩

private theorem loop_of_finite_traces {Idx : Type*} [Fintype Idx] {a b : Idx → Plane} (γ : ∀ i, Path (a i) (b i))
    {K : Set Plane} (hconn : IsPathConnected K) (hK : K = ⋃ i, range (γ i)) :
    ∃ x : Plane, ∃ δ : Path x x, range δ = K := by
  classical
  obtain ⟨x,hx⟩ := hconn.nonempty
  have initial (i : Idx) : ∃ δ : Path x x, range (γ i) ⊆ range δ ∧ range δ ⊆ K := by
    have hi : range (γ i) ⊆ K := hK ▸ subset_iUnion (fun i => range (γ i)) i
    obtain ⟨α,hα⟩ := hconn.joinedIn x hx (a i) (hi (γ i).source_mem_range)
    obtain ⟨β,hβ⟩ := hconn.joinedIn (b i) (hi (γ i).target_mem_range) x hx
    refine ⟨(α.trans (γ i)).trans β,?_,?_⟩
    · simp only [Path.trans_range]
      exact subset_union_right.trans subset_union_left
    · simp only [Path.trans_range]
      exact union_subset (union_subset (by rintro _ ⟨t,rfl⟩; exact hα t) hi) (by rintro _ ⟨t,rfl⟩; exact hβ t)
  have coverLoop (F : Finset Idx) : ∃ δ : Path x x, (∀ i ∈ F, range (γ i) ⊆ range δ) ∧ range δ ⊆ K := by
    induction F using Finset.induction_on with
    | empty => exact ⟨Path.refl x,by simp,by simpa only [Path.refl_range,singleton_subset_iff] using hx⟩
    | insert i F _ ih =>
      obtain ⟨u,hu,huK⟩ := initial i
      obtain ⟨v,hv,hvK⟩ := ih
      refine ⟨u.trans v,?_,?_⟩
      · intro j hj
        rw [Path.trans_range]
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact hu.trans subset_union_left
        · exact (hv _ hj).trans subset_union_right
      · rw [Path.trans_range]
        exact union_subset huK hvK
  obtain ⟨δ,hd,hsub⟩ := coverLoop Finset.univ
  exact ⟨x,δ,hsub.antisymm (hK ▸ iUnion_subset (fun i => hd i (Finset.mem_univ _)))⟩

theorem four_strip_crossings_square_circuit {O : Set Plane} {r : ℝ} (hr : 0 < r)
    (hc : fourStripCrossings O r) : squareCircuit O r := by
  classical
  let Idx := Fin 2 × Bool
  have witnesses : ∀ (j : Idx), ∃ (a b : Plane) (γ : Path a b),
      a j.1 = stripLo r j.1 j.2 j.1 ∧ b j.1 = stripHi r j.1 j.2 j.1 ∧
      range γ ⊆ O ∩ crossingRectangle (stripLo r j.1 j.2) (stripHi r j.1 j.2) := by
    intro j
    obtain ⟨a,b,ha,hb,γ,hγ⟩ := hc j.1 j.2
    exact ⟨a,b,γ,ha,hb,hγ⟩
  choose a b γ ha hb hin using witnesses
  let S (j : Idx) := range (γ j)
  let K := ⋃ j, S j
  have hS (j : Idx) : S j ⊆ K := subset_iUnion _ _
  have hcross (j : Idx) : rectCross (S j) (stripLo r j.1 j.2) (stripHi r j.1 j.2) j.1 :=
    ⟨a j,b j,ha j,hb j,γ j,fun z hz => ⟨hz,(hin j hz).2⟩⟩
  have hadj (s t : Bool) : (S (0,s) ∩ S (1,t)).Nonempty := adjacent_crossings_meet hr s t (hcross _) (hcross _)
  have hpath (j : Idx) : IsPathConnected (S j) := by
    refine ⟨γ j 0,mem_range_self _,?_⟩
    rintro _ ⟨t,rfl⟩
    refine ⟨(γ j).subpath 0 t,fun k => ?_⟩
    have hm : range ((γ j).subpath 0 t) ⊆ range (γ j) := by
      rw [Path.range_subpath]
      exact image_subset_range _ _
    exact hm (mem_range_self k)
  have hp0 := (hpath (0,false)).union (hpath (1,false)) (hadj false false)
  have hp1 := hp0.union (hpath (0,true)) (by
    obtain ⟨z,hz,hz'⟩ := hadj true false
    exact ⟨z,Or.inr hz',hz⟩)
  have hp2 := hp1.union (hpath (1,true)) (by
    obtain ⟨z,hz,hz'⟩ := hadj true true
    exact ⟨z,Or.inr hz,hz'⟩)
  have hEq : K = ((S (0,false) ∪ S (1,false)) ∪ S (0,true)) ∪ S (1,true) := by
    ext z
    constructor
    · intro hz
      obtain ⟨⟨i,c⟩,hi⟩ := mem_iUnion.mp hz
      fin_cases i <;> cases c <;> simp only [mem_union] <;> tauto
    · rintro (((h|h)|h)|h)
      all_goals exact hS _ h
  have hcomp : IsCompact K := isCompact_iUnion (fun j => isCompact_range (γ j).continuous)
  have hbound : ∀ z ∈ K, r ≤ boxRadius z ∧ boxRadius z ≤ 2*r := by
    intro z hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz
    exact strip_radial_bounds hr (hin j hj).2
  have h0 : (0:Plane) ∉ K := by
    intro hz
    have h := (hbound _ hz).1
    simp [boxRadius] at h
    linarith
  let U := connectedComponentIn Kᶜ 0
  have hUop : IsOpen U := hcomp.isClosed.isOpen_compl.connectedComponentIn
  have hU0 : (0:Plane) ∈ U := mem_connectedComponentIn h0
  have hUpath : IsPathConnected U := hUop.isConnected_iff_isPathConnected.mp (isConnected_connectedComponentIn_iff.2 h0)
  have hUout : ∀ z ∈ U, boxRadius z ≤ 2*r := by
    intro z hz
    by_contra! hlarge
    obtain ⟨ξ,hξ⟩ := hUpath.joinedIn 0 hU0 z hz
    obtain ⟨i,c,he⟩ := escaping_path_crosses ξ hr hlarge.le
    have hh := hcross (i,c)
    have hm : (range ξ ∩ S (i,c)).Nonempty := by
      fin_cases i
      · obtain ⟨x,⟨hs,hx⟩,_⟩ := rectCross_intersect (strip_width hr 0 c) hh he
        exact ⟨x,hx,hs⟩
      · obtain ⟨x,⟨hx,hs⟩,_⟩ := rectCross_intersect (strip_width hr 1 c) he hh
        exact ⟨x,hx,hs⟩
    obtain ⟨_,⟨t,rfl⟩,hs⟩ := hm
    exact (connectedComponentIn_subset Kᶜ 0 (hξ t)) (hS _ hs)
  obtain ⟨x,δ,hδ⟩ := loop_of_finite_traces γ (hEq.symm ▸ hp2) (show K = ⋃ i, range (γ i) from rfl)
  refine ⟨x,δ,?_,hδ ▸ hbound,hδ ▸ h0,hδ ▸ bounded_of_box hr hUout⟩
  rw [hδ]
  exact iUnion_subset (fun j => (hin j).trans inter_subset_left)

end OMA.S_mo_128912.Geometry
end

/- Module RectangleClosedMeasure -/
section
namespace OMA.S_mo_128912.Geometry

open Set Metric MeasureTheory Filter TopologicalSpace

theorem isCompact_crossingRectangle (lo hi : Plane) : IsCompact (crossingRectangle lo hi) := by
  let box := pi univ fun i : Fin 2 => Icc (lo i) (hi i)
  have he : crossingRectangle lo hi = (WithLp.toLp 2 : (Fin 2 → ℝ) → Plane) '' box := by
    ext z
    constructor
    · intro hz
      exact ⟨z.ofLp,fun i _ => hz i,rfl⟩
    · rintro ⟨w,hw,rfl⟩ i
      exact hw i (mem_univ i)
  rw [he]
  exact (isCompact_univ_pi (fun i : Fin 2 => isCompact_Icc (α := ℝ) (a := lo i) (b := hi i))).image
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ))

theorem convex_crossingRectangle (lo hi : Plane) : Convex ℝ (crossingRectangle lo hi) := by
  intro x hx y hy a b ha hb hab i
  exact convex_Icc (𝕜 := ℝ) (lo i) (hi i) (hx i) (hy i) ha hb hab

private def grainTouch (K : Set Plane) (u v : Plane) : Prop :=
  ∃ z ∈ K, dist z u ≤ 1/2 ∧ dist z v ≤ 1/2

private theorem closed_grainTouch {K : Set Plane} (hc : IsCompact K) :
    IsClosed {p : Plane × Plane | grainTouch K p.1 p.2} := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let D : Set ((Plane × Plane) × K) := {q | dist (q.2 : Plane) q.1.1 ≤ 1/2 ∧ dist (q.2:Plane) q.1.2 ≤ 1/2}
  have hd : IsClosed D := (isClosed_le ((continuous_subtype_val.comp continuous_snd).dist (continuous_fst.comp continuous_fst))
    continuous_const).inter (isClosed_le ((continuous_subtype_val.comp continuous_snd).dist
      (continuous_snd.comp continuous_fst)) continuous_const)
  have he : {p : Plane × Plane | grainTouch K p.1 p.2} = Prod.fst '' D := by
    ext p
    exact ⟨fun ⟨z,hz,hl,hr⟩ => ⟨(p,⟨z,hz⟩),⟨hl,hr⟩,rfl⟩,
      fun ⟨⟨q,z⟩,hh,he⟩ => he ▸ ⟨z,z.property,hh.1,hh.2⟩⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace D hd

private def clippedEdge (S K : Set Plane) (u v : Plane) : Prop := u ∈ S ∧ v ∈ S ∧ grainTouch K u v

private abbrev clippedReach (S K : Set Plane) := Relation.ReflTransGen (clippedEdge S K)

private theorem chain_of_preconnected {S T K L : Set Plane} (hT : T ⊆ S) (hfin : T.Finite)
    (hK : IsClosed K) (hL : IsPreconnected L)
    (hcover : L ⊆ ⋃ w : T, K ∩ closedBall (w:Plane) (1/2)) {u v : T}
    (hu : (L ∩ (K ∩ closedBall (u:Plane) (1/2))).Nonempty)
    (hv : (L ∩ (K ∩ closedBall (v:Plane) (1/2))).Nonempty) : clippedReach S K u v := by
  classical
  let := hfin.fintype
  let D (w : T) := K ∩ closedBall (w:Plane) (1/2)
  let reach (w : T) := clippedReach S K u w
  let A := ⋃ w : {q : T // reach q}, D w.val
  let B := ⋃ w : {q : T // ¬ reach q}, D w.val
  have ha : IsClosed A := isClosed_iUnion_of_finite (fun _ => hK.inter isClosed_closedBall)
  have hb : IsClosed B := isClosed_iUnion_of_finite (fun _ => hK.inter isClosed_closedBall)
  by_contra hn
  have hcov : L ⊆ A ∪ B := by
    intro x hx
    obtain ⟨w,hw⟩ := mem_iUnion.mp (hcover hx)
    by_cases h : reach w
    · exact Or.inl (mem_iUnion.mpr ⟨⟨w,h⟩,hw⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨w,h⟩,hw⟩)
  obtain ⟨x,hx,hu'⟩ := hu
  obtain ⟨y,hy,hv'⟩ := hv
  obtain ⟨z,_,hzA,hzB⟩ := (isPreconnected_closed_iff.mp hL) A B ha hb hcov
    ⟨x,hx,mem_iUnion.mpr ⟨⟨u,.refl⟩,hu'⟩⟩ ⟨y,hy,mem_iUnion.mpr ⟨⟨v,hn⟩,hv'⟩⟩
  obtain ⟨a,ha⟩ := mem_iUnion.mp hzA
  obtain ⟨b,hb⟩ := mem_iUnion.mp hzB
  exact b.property (a.property.tail ⟨hT a.val.property,hT b.val.property,z,ha.1,ha.2,hb.2⟩)

private theorem joined_of_chain {S K : Set Plane} (hconv : Convex ℝ K) {u v : Plane} (hu : u ∈ S)
    (h : clippedReach S K u v) {x y : Plane}
    (hx : x ∈ K ∩ closedBall u (1/2)) (hy : y ∈ K ∩ closedBall v (1/2)) :
    JoinedIn (closedOccupied S ∩ K) x y := by
  have join (w : Plane) (hw : w ∈ S) {a b : Plane} (ha : a ∈ K ∩ closedBall w (1/2))
      (hb : b ∈ K ∩ closedBall w (1/2)) : JoinedIn (closedOccupied S ∩ K) a b := by
    apply (JoinedIn.of_segment_subset ((hconv.inter (convex_closedBall w (1/2))).segment_subset ha hb)).mono
    exact fun z hz => ⟨mem_iUnion.mpr ⟨⟨w,hw⟩,hz.2⟩,hz.1⟩
  induction h generalizing y with
  | refl => exact join u hu hx hy
  | tail hxy hyz ih =>
    obtain ⟨_,hv,z,hK,ha,hb⟩ := hyz
    exact (ih ⟨hK,ha⟩).trans (join _ hv ⟨hK,hb⟩ hy)

private def face (K : Set Plane) (i : Fin 2) (a : ℝ) := K ∩ {z | z i = a}

private theorem compact_face {K : Set Plane} (hc : IsCompact K) (i : Fin 2) (t : ℝ) : IsCompact (face K i t) :=
  hc.inter_right (isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i) continuous_const)

private theorem closed_cross_iff (ω : Sample) (lo hi : Plane) (i : Fin 2) :
    let K := crossingRectangle lo hi
    rectCross (closedOccupied (sites ω)) lo hi i ↔ ∃ u ∈ sites ω, ∃ v ∈ sites ω,
      grainTouch (face K i (lo i)) u u ∧ grainTouch (face K i (hi i)) v v ∧ clippedReach (sites ω) K u v := by
  let K := crossingRectangle lo hi
  let S := sites ω
  have hc := isCompact_crossingRectangle lo hi
  obtain ⟨N,hN⟩ := hc.isBounded.subset_closedBall 0
  let T := S ∩ closedBall (0:Plane) (N+1)
  have hfin : T.Finite := finite_sites_inter_closedBall_zero ω (N+1)
  have centers {z w : Plane} (hz : z ∈ K) (hw : w ∈ S) (hd : dist z w ≤ 1/2) : w ∈ T := by
    refine ⟨hw,?_⟩
    change dist w 0 ≤ N+1
    have hm : dist z 0 ≤ N := hN hz
    linarith [dist_triangle w z 0,dist_comm w z]
  constructor
  · rintro ⟨a,b,ha,hb,γ,hγ⟩
    have haa := hγ γ.source_mem_range
    have hbb := hγ γ.target_mem_range
    obtain ⟨u,hu⟩ := mem_iUnion.mp haa.1
    obtain ⟨v,hv⟩ := mem_iUnion.mp hbb.1
    have huT := centers haa.2 u.property hu
    have hvT := centers hbb.2 v.property hv
    refine ⟨u,u.property,v,v.property,⟨a,⟨haa.2,ha⟩,hu,hu⟩,⟨b,⟨hbb.2,hb⟩,hv,hv⟩,?_⟩
    apply chain_of_preconnected (u := ⟨u,huT⟩) (v := ⟨v,hvT⟩) inter_subset_left hfin hc.isClosed
      (isPreconnected_range γ.continuous) _ ⟨a,γ.source_mem_range,haa.2,hu⟩ ⟨b,γ.target_mem_range,hbb.2,hv⟩
    intro z hz
    obtain ⟨w,hw⟩ := mem_iUnion.mp (hγ hz).1
    exact mem_iUnion.mpr ⟨⟨w,centers (hγ hz).2 w.property hw⟩,(hγ hz).2,hw⟩
  · rintro ⟨u,hu,v,_,⟨a,ha,ha',_⟩,⟨b,hb,hb',_⟩,h⟩
    obtain ⟨γ,hγ⟩ := joined_of_chain (convex_crossingRectangle lo hi) hu h ⟨ha.1,ha'⟩ ⟨hb.1,hb'⟩
    exact ⟨a,b,ha.2,hb.2,γ,by rintro _ ⟨t,rfl⟩; exact hγ t⟩

private def edgeRoute (K : Set Plane) (ω : Sample) : ℕ → Plane → Plane → Prop
  | 0,a,b => a=b
  | n+1,a,b => ∃ j : SiteIndex, present j ω ∧ edgeRoute K ω n a (siteAt j ω) ∧ grainTouch K (siteAt j ω) b

private theorem reach_iff_routes (K : Set Plane) (ω : Sample) {u v : Plane} (_hu : u ∈ sites ω) (hv : v ∈ sites ω) :
    clippedReach (sites ω) K u v ↔ ∃ n, edgeRoute K ω n u v := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0,rfl⟩
    | tail hxy hyz ih =>
      obtain ⟨hw,_,he⟩ := hyz
      obtain ⟨j,hj,hj'⟩ := (mem_site_iff ω _).mp hw
      obtain ⟨n,hn⟩ := ih hw
      exact ⟨n+1,j,hj,hj' ▸ hn,hj' ▸ he⟩
  · rintro ⟨n,hn⟩
    induction n generalizing v with
    | zero => change u=v at hn; subst v; exact .refl
    | succ n ih =>
      obtain ⟨j,hj,hr,ht⟩ := hn
      have hw := (mem_site_iff ω _).mpr ⟨j,hj,rfl⟩
      exact (ih hw hr).tail ⟨hw,hv,ht⟩

private theorem measurable_touch {K : Set Plane} (hc : IsCompact K)
    {a b : Sample → Plane} (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {ω | grainTouch K (a ω) (b ω)} :=
  (ha.prodMk hb) (closed_grainTouch hc).measurableSet

private theorem measurable_edgeRoute {K : Set Plane} (hc : IsCompact K) (n : ℕ)
    (a b : Sample → Plane) (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {ω | edgeRoute K ω n (a ω) (b ω)} := by
  induction n generalizing b with
  | zero => exact measurableSet_eq_fun ha hb
  | succ n ih =>
    simp only [edgeRoute,Set.ofPred_exists]
    exact .iUnion fun j => (measurable_present j).inter ((ih _ (measurable_siteAt j)).inter
      (measurable_touch hc (measurable_siteAt j) hb))

theorem measurable_rectCross_closedOccupied (lo hi : Plane) (i : Fin 2) :
    MeasurableSet {ω | rectCross (closedOccupied (sites ω)) lo hi i} := by
  let K := crossingRectangle lo hi
  have hc := isCompact_crossingRectangle lo hi
  have hform (ω : Sample) : rectCross (closedOccupied (sites ω)) lo hi i ↔
      ∃ u ∈ sites ω, ∃ v ∈ sites ω, grainTouch (face K i (lo i)) u u ∧ grainTouch (face K i (hi i)) v v ∧
        ∃ n, edgeRoute K ω n u v := by
    apply (closed_cross_iff ω lo hi i).trans
    exact exists_congr fun u => and_congr_right fun hu => exists_congr fun v => and_congr_right fun hv =>
      and_congr_right fun _ => and_congr_right fun _ => reach_iff_routes K ω hu hv
  simp only [hform]
  apply measurable_exists_site; intro a
  apply measurable_exists_site; intro b
  refine (measurable_touch (compact_face hc _ _) (measurable_siteAt a) (measurable_siteAt a)).inter ?_
  refine (measurable_touch (compact_face hc _ _) (measurable_siteAt b) (measurable_siteAt b)).inter ?_
  change MeasurableSet {ω : Sample | ∃ n, edgeRoute K ω n (siteAt a ω) (siteAt b ω)}
  rw [Set.ofPred_exists]
  exact .iUnion fun n => measurable_edgeRoute hc n _ _ (measurable_siteAt a) (measurable_siteAt b)

end OMA.S_mo_128912.Geometry
end

/- Module SingleScaleMoments -/
section
namespace OMA.S_mo_128912.Geometry

open Set MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal

private lemma physical_scale {r s : ℝ} (hr : 32 ≤ r) (hs : r ≤ s) :
    ∃ k : ℕ, doublingRadius r k ≤ s ∧ s < 2*doublingRadius r k+8 ∧
      (s+8)/(2*(r+8)) ≤ (2:ℝ)^k := by
  have hd : 0 < r+8 := by linarith
  have ha : 1 ≤ (s+8)/(r+8) := (le_div_iff₀ hd).mpr (by linarith)
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near ha (by norm_num : (1:ℝ)<2)
  have hlow := (le_div_iff₀ hd).mp hk
  have hup := (div_lt_iff₀ hd).mp hk'
  rw [pow_succ] at hup
  refine ⟨k,?_,?_,?_⟩
  · unfold doublingRadius; nlinarith
  · unfold doublingRadius; nlinarith
  · apply (div_le_iff₀ (by linarith : 0 < 2*(r+8))).mpr
    linarith

theorem four_strip_failure_from_seed {lam : ℝ≥0} {O : Sample → Set Plane} {r s : ℝ}
    (hm : ∀ lo hi i, MeasurableSet {ω | rectCross (O ω) lo hi i})
    (hdep : ∀ lo hi i, DependsOn (fun ω => rectCross (O ω) lo hi i) (rectangleCells lo hi : Set Cell))
    (hr : 32 ≤ r) (hb : hardBound lam O r (1/100)) (hs : r ≤ s) (i : Fin 2) (x y : ℝ) :
    processLaw lam {ω | ¬ axisCross (O ω) i x (x+4*s) y (y+s)} ≤
      ENNReal.ofReal ((7/50)*(1/2:ℝ)^((s+8)/(2*(r+8)))) := by
  obtain ⟨k,hlo,hhi,hexp⟩ := physical_scale hr hs
  let R := doublingRadius r k
  have hR : 32 ≤ R := hr.trans (doublingRadius_ge hr k)
  have hh := amplify_one_scale hm hdep hr hb k
  have h9 := nine_strip_failure (by linarith : 0<R) (by positivity) hh i x y
  apply le_trans (measure_mono ?_) (h9.trans ?_)
  · intro ω hω hnine
    exact hω (axisCross_widen (axisCross_shorten hnine le_rfl (by linarith) (by change x+4*s ≤ x+9*R; change s < 2*R+8 at hhi; linarith))
      le_rfl (by linarith))
  · apply ENNReal.ofReal_le_ofReal
    have hpow := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ) < 1/2) (by norm_num) hexp
    rw [show (2:ℝ)^k=((2^k:ℕ):ℝ) by push_cast; rfl,Real.rpow_natCast] at hpow
    linarith

end OMA.S_mo_128912.Geometry
end

/- Module RigidMotion -/
section
namespace OMA.S_mo_128912.ConfigLaw

open Set MeasureTheory MeasurableSpace Metric

open scoped ENNReal NNReal

def rigid (e : Plane ≃ᵢ Plane) (s : Config) : Config where
  points := e '' s.points
  finite_window c R := by
    apply ((s.finite_window (e.symm c) R).image e).subset
    rintro y ⟨⟨x,hx,rfl⟩,hy⟩
    refine ⟨x,⟨hx,?_⟩,rfl⟩
    rw [← e.preimage_closedBall c R]
    exact hy

private theorem rigid_bounded_preimage (e : Plane ≃ᵢ Plane) {U : Set Plane}
    (hb : Bornology.IsBounded U) : Bornology.IsBounded (e ⁻¹' U) := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0:Plane)).1 hb
  apply (Metric.isBounded_iff_subset_closedBall (e.symm 0)).2
  refine ⟨R,?_⟩
  rw [← e.preimage_closedBall]
  exact preimage_mono hR

theorem preimage_rigid_miss (e : Plane ≃ᵢ Plane) (U : Set Plane) :
    rigid e ⁻¹' miss U = miss (e ⁻¹' U) := by
  ext s
  change Disjoint (e '' s.points) U ↔ Disjoint s.points _
  exact Set.disjoint_image_left

theorem measurable_rigid (e : Plane ≃ᵢ Plane) : Measurable (rigid e) := by
  apply measurable_generateFrom
  rintro _ ⟨U,hu,hb,rfl⟩
  rw [preimage_rigid_miss]
  exact measurableSet_miss (e.continuous.measurable hu) (rigid_bounded_preimage e hb)

private theorem volume_preserving_rigid (e : Plane ≃ᵢ Plane) :
    MeasurePreserving (e : Plane → Plane) := by
  have h := (measurePreserving_add_right (volume : Measure Plane) (e 0)).comp
    e.toRealLinearIsometryEquiv.measurePreserving
  have eq : (fun x => e.toRealLinearIsometryEquiv x + e 0) = (e : Plane → Plane) := by
    funext x
    simp
  exact eq ▸ h

theorem rigid_law (lam : ℝ≥0) (e : Plane ≃ᵢ Plane) :
    (processLaw lam).map (rigid e ∘ ofSample) = (processLaw lam).map ofSample := by
  have hm := (measurable_rigid e).comp measurable_ofSample
  apply MeasureTheory.ext_of_generate_finite gen rfl isPiSystem_gen
  · rintro _ ⟨U,hu,hb,rfl⟩
    rw [Measure.map_apply hm (measurableSet_miss hu hb),
      Measure.map_apply measurable_ofSample (measurableSet_miss hu hb),
      Set.preimage_comp,preimage_rigid_miss,avoid_bounded lam (e.continuous.measurable hu)
        (rigid_bounded_preimage e hb),avoid_bounded lam hu hb]
    rw [measureReal_def,measureReal_def,(volume_preserving_rigid e).measure_preimage hu.nullMeasurableSet]
  · simp [Measure.map_apply,hm,measurable_ofSample]

theorem measure_rigid_sites (lam : ℝ≥0) (e : Plane ≃ᵢ Plane) {E : Set Plane → Prop}
    (hE : MeasurableSet {ω : Sample | E (sites ω)}) :
    processLaw lam {ω | E (e '' sites ω)} = processLaw lam {ω | E (sites ω)} := by
  let A := {s : Config | E s.points}
  have ha : MeasurableSet A := measurable_event hE
  have h := congrArg (fun μ : Measure Config => μ A) (rigid_law lam e)
  change (processLaw lam) ((rigid e ∘ ofSample) ⁻¹' A) = (processLaw lam) (ofSample ⁻¹' A)
  simpa only [Measure.map_apply ((measurable_rigid e).comp measurable_ofSample) ha,
    Measure.map_apply measurable_ofSample ha] using h

end OMA.S_mo_128912.ConfigLaw
end

/- Module RigidCrossings -/
section
namespace OMA.S_mo_128912.Geometry

open Set Metric MeasureTheory

open scoped ENNReal NNReal

noncomputable def permShift (p : Equiv.Perm (Fin 2)) (v : Plane) : Plane ≃ᵢ Plane :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ p).toIsometryEquiv.trans (IsometryEquiv.addRight v)

theorem permShift_coord (p : Equiv.Perm (Fin 2)) (v x : Plane) (j : Fin 2) :
    permShift p v x (p j) = x j + v (p j) := by
  change x (p.symm (p j)) + v (p j) = _
  rw [p.symm_apply_apply]

theorem rectCross_permShift (p : Equiv.Perm (Fin 2)) (v : Plane) (O : Set Plane)
    (lo hi : Plane) (i : Fin 2) :
    rectCross ((permShift p v) '' O) (permShift p v lo) (permShift p v hi) (p i) ↔
      rectCross O lo hi i := by
  let e := permShift p v
  have co (x : Plane) (j : Fin 2) : e x (p j) = x j+v (p j) := permShift_coord p v x j
  have box (x : Plane) : e x ∈ crossingRectangle (e lo) (e hi) ↔ x ∈ crossingRectangle lo hi := by
    constructor
    · intro h j
      have h' := h (p j)
      simpa only [co,add_le_add_iff_right] using h'
    · intro h j
      obtain ⟨j,rfl⟩ := p.surjective j
      simpa only [co,add_le_add_iff_right] using h j
  constructor
  · rintro ⟨a,b,ha,hb,γ,hγ⟩
    refine ⟨e.symm a,e.symm b,?_,?_,γ.map e.symm.continuous,?_⟩
    · have h := co (e.symm a) i
      change a (p i) = e lo (p i) at ha
      rw [e.apply_symm_apply,ha,co] at h
      linarith
    · have h := co (e.symm b) i
      change b (p i) = e hi (p i) at hb
      rw [e.apply_symm_apply,hb,co] at h
      linarith
    · rintro y ⟨t,rfl⟩
      have hh := hγ (mem_range_self t)
      change e.symm (γ t) ∈ O ∩ crossingRectangle lo hi
      obtain ⟨x,hx,hxy⟩ := hh.1
      change e x = γ t at hxy
      refine ⟨by rwa [← hxy,e.symm_apply_apply],(box _).1 ?_⟩
      simpa only [e.apply_symm_apply] using hh.2
  · rintro ⟨a,b,ha,hb,γ,hγ⟩
    refine ⟨e a,e b,by change e a (p i) = e lo (p i); simp only [co,ha],
      by change e b (p i) = e hi (p i); simp only [co,hb],γ.map e.continuous,?_⟩
    rintro y ⟨t,rfl⟩
    have hh := hγ (mem_range_self t)
    exact ⟨⟨γ t,hh.1,rfl⟩,(box _).2 hh.2⟩

theorem rigid_closedOccupied (e : Plane ≃ᵢ Plane) (s : Set Plane) :
    closedOccupied (e '' s) = e '' closedOccupied s := by
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [e.injective.mem_set_image]
  constructor
  · intro h
    obtain ⟨w,hw⟩ := mem_iUnion.mp h
    obtain ⟨z,hz,he⟩ := w.property
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,by simpa only [Metric.mem_closedBall,← he,e.dist_eq] using hw⟩
  · intro h
    obtain ⟨z,hz⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨⟨e z,⟨z,z.property,rfl⟩⟩,by simpa only [Metric.mem_closedBall,e.dist_eq] using hz⟩

theorem rigid_vacant (e : Plane ≃ᵢ Plane) (s : Set Plane) :
    (closedOccupied (e '' s))ᶜ = e '' (closedOccupied s)ᶜ := by
  rw [rigid_closedOccupied]
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  simp only [mem_compl_iff,e.injective.mem_set_image]

theorem measure_rectCross_permShift (lam : ℝ≥0) (O : Set Plane → Set Plane)
    (hm : ∀ lo hi j, MeasurableSet {ω : Sample | rectCross (O (sites ω)) lo hi j})
    (hO : ∀ (e : Plane ≃ᵢ Plane) s, O (e '' s) = e '' O s)
    (p : Equiv.Perm (Fin 2)) (v lo hi : Plane) (i : Fin 2) :
    processLaw lam {ω | rectCross (O (sites ω)) (permShift p v lo) (permShift p v hi) (p i)} =
      processLaw lam {ω | rectCross (O (sites ω)) lo hi i} := by
  let e := permShift p v
  have he := ConfigLaw.measure_rigid_sites lam e (E := fun s => rectCross (O s) (e lo) (e hi) (p i))
    (hm (e lo) (e hi) (p i))
  rw [← he]
  congr 1
  ext ω
  change rectCross (O (e '' sites ω)) (e lo) (e hi) (p i) ↔ _
  rw [hO]
  exact rectCross_permShift p v (O (sites ω)) lo hi i

private theorem permShift_axisCorner (i : Fin 2) (x y a b : ℝ) :
    permShift (Equiv.swap (0:Fin 2) i) (axisCorner i x y) (axisCorner 0 a b) =
      axisCorner i (x+a) (y+b) := by
  let p := Equiv.swap (0:Fin 2) i
  ext j
  obtain ⟨j,rfl⟩ := p.surjective j
  rw [show permShift (Equiv.swap (0:Fin 2) i) (axisCorner i x y) (axisCorner 0 a b) (p j) =
    (axisCorner 0 a b) j+(axisCorner i x y) (p j) from permShift_coord p _ _ j]
  have hp : p 0 = i := Equiv.swap_apply_left _ _
  by_cases hj : j = 0
  · subst j; simp [hp,add_comm]
  · have hn : p j ≠ i := by simpa only [← hp,p.injective.ne_iff] using hj
    simp [axisCorner_apply,hj,hn,add_comm]

theorem measure_axisCross_shift (lam : ℝ≥0) (O : Set Plane → Set Plane)
    (hm : ∀ lo hi j, MeasurableSet {ω : Sample | rectCross (O (sites ω)) lo hi j})
    (hO : ∀ (e : Plane ≃ᵢ Plane) s, O (e '' s) = e '' O s)
    (i : Fin 2) (x y a b : ℝ) :
    processLaw lam {ω | axisCross (O (sites ω)) i x (x+a) y (y+b)} =
      processLaw lam {ω | axisCross (O (sites ω)) 0 0 a 0 b} := by
  have h := measure_rectCross_permShift lam O hm hO (Equiv.swap (0:Fin 2) i)
    (axisCorner i x y) (axisCorner 0 0 0) (axisCorner 0 a b) 0
  simpa only [axisCross,permShift_axisCorner,add_zero,Equiv.swap_apply_left] using h

theorem hardBound_closed_of_origin (lam : ℝ≥0) (r p : ℝ)
    (h : processLaw lam {ω | ¬axisCross (closedOccupied (sites ω)) 0 0 (3*r) 0 r} ≤ ENNReal.ofReal p) :
    hardBound lam (fun ω => closedOccupied (sites ω)) r p := by
  intro i x y
  have hp := measure_axisCross_shift lam closedOccupied measurable_rectCross_closedOccupied
    rigid_closedOccupied i x y (3*r) r
  have hc (i : Fin 2) (x y : ℝ) : MeasurableSet {ω : Sample |
      axisCross (closedOccupied (sites ω)) i x (x+3*r) y (y+r)} := measurable_rectCross_closedOccupied _ _ _
  have hc' : MeasurableSet {ω : Sample | axisCross (closedOccupied (sites ω)) 0 0 (3*r) 0 r} :=
    measurable_rectCross_closedOccupied _ _ _
  rw [show {ω : Sample | ¬axisCross (closedOccupied (sites ω)) i x (x+3*r) y (y+r)} =
    {ω : Sample | axisCross (closedOccupied (sites ω)) i x (x+3*r) y (y+r)}ᶜ from rfl,
    measure_compl (hc i x y) (measure_ne_top _ _),hp]
  rwa [show {ω : Sample | ¬axisCross (closedOccupied (sites ω)) 0 0 (3*r) 0 r} =
    {ω : Sample | axisCross (closedOccupied (sites ω)) 0 0 (3*r) 0 r}ᶜ from rfl,
    measure_compl hc' (measure_ne_top _ _)] at h

end OMA.S_mo_128912.Geometry
end

/- Module Sprinkling -/
section
namespace OMA.S_mo_128912.Sprinkling

open MeasureTheory ProbabilityTheory Set

open scoped NNReal ENNReal BigOperators

private instance (lam : ℝ≥0) : IsProbabilityMeasure (cellLaw lam) := by
  unfold cellLaw
  infer_instance

theorem zip_preserving {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving (fun p : (ι → α) × (ι → β) => fun i => (p.1 i,p.2 i))
      ((Measure.infinitePi (fun _ : ι => μ)).prod (Measure.infinitePi (fun _ : ι => ν)))
      (Measure.infinitePi (fun _ : ι => μ.prod ν)) := by
  classical
  have hzip : Measurable (fun p : (ι → α) × (ι → β) => fun i => (p.1 i,p.2 i)) := by fun_prop
  refine ⟨hzip, Measure.eq_infinitePi _ (fun S T hT => ?_)⟩
  have hA : MeasurePreserving (S.restrict (π := fun _ : ι => α)) (Measure.infinitePi fun _ => μ)
      (Measure.pi (fun _ : S => μ)) := ⟨measurable_restrict _, Measure.infinitePi_map_restrict _⟩
  have hB : MeasurePreserving (S.restrict (π := fun _ : ι => β)) (Measure.infinitePi fun _ => ν)
      (Measure.pi (fun _ : S => ν)) := ⟨measurable_restrict _, Measure.infinitePi_map_restrict _⟩
  have hP := (measurePreserving_arrowProdEquivProdArrow α β S (fun _ => μ) (fun _ => ν)).symm.comp
    (hA.prod hB)
  let H := fun p : (ι → α) × (ι → β) => fun i : S => (p.1 i,p.2 i)
  have hp : MeasurePreserving H _ (Measure.pi (fun _ : S => μ.prod ν)) := hP
  let B := (Set.univ : Set S).pi (fun i : S => T i)
  have mB : MeasurableSet B := MeasurableSet.univ_pi (fun i => hT i)
  rw [Measure.map_apply hzip (.pi S.countable_toSet (fun i _ => hT i))]
  have he : (fun p : (ι → α) × (ι → β) => fun i => (p.1 i,p.2 i)) ⁻¹' ((S : Set ι).pi T)
      = H ⁻¹' B := by
    ext p
    change (∀ i ∈ S, (p.1 i,p.2 i) ∈ T i) ↔ ∀ i : S, i ∈ Set.univ → (p.1 i,p.2 i) ∈ T i
    simp
  rw [he, hp.measure_preimage mB.nullMeasurableSet]
  change Measure.pi _ ((Set.univ : Set S).pi _) = _
  rw [Measure.pi_pi, Finset.univ_eq_attach]
  exact Finset.prod_attach S (fun i => (μ.prod ν) (T i))

abbrev Counts := Cell → ℕ

noncomputable abbrev countLaw (t : ℝ≥0) : Measure Counts := Measure.infinitePi (fun _ : Cell => poissonMeasure t)

def raiseCell (p : CellSample × ℕ) : CellSample := (p.1.1+p.2,p.1.2)

def raise (ω : Sample) (k : Counts) : Sample := fun z => raiseCell (ω z,k z)

theorem sites_subset_raise (ω : Sample) (k : Counts) : sites ω ⊆ sites (raise ω k) := by
  rintro x ⟨z,j,hj,hpos⟩
  exact ⟨z,j,hj.trans_le (Nat.le_add_right _ _),hpos⟩

theorem raiseCell_preserving (l t : ℝ≥0) :
    MeasurePreserving raiseCell ((cellLaw l).prod (poissonMeasure t)) (cellLaw (l+t)) := by
  let P := poissonMeasure l
  let Q := poissonMeasure t
  let M := Mecke.sequenceLaw
  have hA : MeasurePreserving (fun p : ℕ × ℕ => p.1+p.2) (P.prod Q) (poissonMeasure (l+t)) :=
    ⟨by fun_prop, (poissonMeasure_conv_poissonMeasure l t)⟩
  have h1 := measurePreserving_prodAssoc P M Q
  have h2 := (MeasurePreserving.id P).prod (Measure.measurePreserving_swap (μ := M) (ν := Q))
  have h3 := (measurePreserving_prodAssoc P Q M).symm
  exact (hA.prod (MeasurePreserving.id M)).comp (h3.comp (h2.comp h1))

theorem raise_preserving (l t : ℝ≥0) :
    MeasurePreserving (fun p : Sample × Counts => raise p.1 p.2)
      ((processLaw l).prod (countLaw t)) (processLaw (l+t)) := by
  have hzip := zip_preserving (ι := Cell) (cellLaw l) (poissonMeasure t)
  have hcell := raiseCell_preserving l t
  have hm : MeasurePreserving (fun p : Cell → CellSample × ℕ => fun z => raiseCell (p z))
      (Measure.infinitePi fun _ : Cell => (cellLaw l).prod (poissonMeasure t)) (processLaw (l+t)) := by
    refine ⟨measurable_pi_lambda _ (fun i => hcell.measurable.comp (measurable_pi_apply i)), ?_⟩
    rw [Measure.infinitePi_map_pi _ (fun _ => hcell.measurable), hcell.map_eq]
    rfl
  exact hm.comp hzip

theorem probability_increasing (l t : ℝ≥0) (E : Set Plane → Prop)
    (hm : MeasurableSet {ω : Sample | E (sites ω)})
    (hinc : ∀ s u : Set Plane, s ⊆ u → E s → E u) :
    processLaw l {ω | E (sites ω)} ≤ processLaw (l+t) {ω | E (sites ω)} := by
  let T := {ω : Sample | E (sites ω)}
  have hf : MeasurePreserving Prod.fst ((processLaw l).prod (countLaw t)) (processLaw l) :=
    measurePreserving_fst
  change processLaw l T ≤ processLaw (l+t) T
  rw [← hf.measure_preimage hm.nullMeasurableSet, ← (raise_preserving l t).measure_preimage hm.nullMeasurableSet]
  exact measure_mono (fun p h => hinc _ _ (sites_subset_raise p.1 p.2) h)

end OMA.S_mo_128912.Sprinkling
end

/- Module CriticalThresholdLaw -/
section
namespace OMA.S_mo_128912.Sprinkling

open MeasureTheory ProbabilityTheory Set Filter

open scoped ENNReal NNReal Topology

theorem connected_mono {s u : Set Plane} (hs : s ⊆ u) {y : Plane} (hy : hops s y ≠ ⊤) :
    hops u y ≠ ⊤ := by
  have hv : y ∈ vertices s := by by_contra h; simp [hops,h] at hy
  have hi : vertices s ⊆ vertices u := Set.insert_subset_insert hs
  have hy' : y ∈ vertices u := hi hv
  let f : gilbert s →g gilbert u :=
    { toFun := fun x => ⟨x.val, hi x.property⟩
      map_rel' := fun h => ⟨fun hxy => h.1 (Subtype.ext (congrArg (fun v : vertices u => v.val) hxy)), h.2⟩ }
  simp only [hops, dif_pos hv] at hy
  simp only [hops, dif_pos hy']
  exact SimpleGraph.edist_ne_top_iff_reachable.mpr ((SimpleGraph.reachable_of_edist_ne_top hy).map f)

theorem monotone_percolation : Monotone (fun l : ℝ≥0 => processLaw l percolationEvent) := by
  intro l r hl
  obtain ⟨t,rfl⟩ := exists_add_of_le hl
  exact probability_increasing l t (fun s => {y : Plane | hops s y ≠ ⊤}.Infinite) measurableSet_percolationEvent
    (fun s u hsu hinf => hinf.mono (fun _ hy => connected_mono hsu hy))

theorem percolation_null_of_lt_critical {l : ℝ≥0} (hl : (l : ℝ≥0∞) < criticalIntensity) :
    processLaw l percolationEvent = 0 := by
  by_contra! hn
  exact (not_le_of_gt hl) (sInf_le (show (l : ℝ≥0∞) ∈
    {t : ℝ≥0∞ | ∃ r : ℝ≥0, t = (r : ℝ≥0∞) ∧ 0 < processLaw r percolationEvent}
    from ⟨l,rfl,pos_iff_ne_zero.mpr hn⟩))

theorem percolation_pos_of_critical_lt {l : ℝ≥0} (hl : criticalIntensity < l) :
    0 < processLaw l percolationEvent := by
  obtain ⟨t,⟨r,rfl,hr⟩,ht⟩ := sInf_lt_iff.mp hl
  exact hr.trans_le (monotone_percolation (by exact_mod_cast ht.le))

end OMA.S_mo_128912.Sprinkling
end

/- Module PivotalBound -/
section
namespace OMA.S_mo_128912.Sprinkling

open MeasureTheory ProbabilityTheory Set

open scoped ENNReal NNReal BigOperators

def raiseOne (z : Cell) (ω : Sample) : Sample := Function.update ω z ((ω z).1+1,(ω z).2)

theorem measurable_raiseOne (z : Cell) : Measurable (raiseOne z) := by
  unfold raiseOne
  fun_prop

def pivotal (E : Set Plane → Prop) (z : Cell) : Set Sample :=
  {ω | E (sites (raiseOne z ω)) ∧ ¬ E (sites ω)}

theorem measurableSet_pivotal {E : Set Plane → Prop} (hm : MeasurableSet {ω : Sample | E (sites ω)})
    (z : Cell) : MeasurableSet (pivotal E z) :=
  (hm.preimage (measurable_raiseOne z)).inter hm.compl

def isolatedIncrement (S : Finset Cell) (z : Cell) : Set Counts :=
  (S : Set Cell).pi (fun a => if a = z then {1} else {0})

theorem measurableSet_increment (S : Finset Cell) (z : Cell) :
    MeasurableSet (isolatedIncrement S z) :=
  MeasurableSet.pi S.countable_toSet (fun a _ => by by_cases h : a=z <;> simp [h])

theorem measure_increment (t : ℝ≥0) (S : Finset Cell) (z : Cell) (hz : z ∈ S) :
    countLaw t (isolatedIncrement S z) =
      ((ENNReal.ofReal (Real.exp (-(t:ℝ))))^S.card) * (t : ℝ≥0∞) := by
  classical
  let b := ENNReal.ofReal (Real.exp (-(t:ℝ)))
  have h0 : poissonMeasure t {0} = b := by simp [poissonMeasure_singleton,b]
  have h1 : poissonMeasure t {1} = b * (t : ℝ≥0∞) := by
    rw [poissonMeasure_singleton]; simp [b, ENNReal.ofReal_mul (Real.exp_pos _).le]
  unfold isolatedIncrement countLaw
  rw [Measure.infinitePi_pi _ (fun a _ => by by_cases h : a=z <;> simp [h])]
  calc
    _ = ∏ a ∈ S, b * (if a=z then (t:ℝ≥0∞) else 1) := by
      apply Finset.prod_congr rfl
      intro a _
      by_cases h : a=z <;> simp [h,h0,h1]
    _ = _ := by rw [Finset.prod_mul_distrib]; simp [hz,b]

theorem increment_disjoint {S : Finset Cell} {z w : Cell} (hz : z ∈ S) (h : z ≠ w) :
    Disjoint (isolatedIncrement S z) (isolatedIncrement S w) := by
  rw [Set.disjoint_left]
  intro k hk hk'
  have h1 : k z = 1 := by simpa using hk z hz
  have h0 : k z = 0 := by simpa [h] using hk' z hz
  omega

theorem sites_raiseOne_subset (z : Cell) (ω : Sample) (k : Counts) (hk : 1 ≤ k z) :
    sites (raiseOne z ω) ⊆ sites (raise ω k) := by
  rintro x ⟨a,j,hj,hx⟩
  by_cases h : a=z
  · subst a
    simp only [raiseOne, Function.update_self] at hj hx
    exact ⟨z,j,hj.trans_le (Nat.add_le_add_left hk _),hx⟩
  · simp only [raiseOne, Function.update_of_ne h] at hj hx
    exact ⟨a,j,hj.trans_le (Nat.le_add_right _ _),hx⟩

theorem probability_increment_lower (l t : ℝ≥0) (S : Finset Cell) (E : Set Plane → Prop)
    (hm : MeasurableSet {ω : Sample | E (sites ω)})
    (hinc : ∀ s u : Set Plane, s ⊆ u → E s → E u) :
    processLaw l {ω | E (sites ω)} +
      ((ENNReal.ofReal (Real.exp (-(t:ℝ))))^S.card * (t : ℝ≥0∞)) *
        (∑ z ∈ S, processLaw l (pivotal E z)) ≤ processLaw (l+t) {ω | E (sites ω)} := by
  classical
  let T := {ω : Sample | E (sites ω)}
  let P := (processLaw l).prod (countLaw t)
  let B := fun z => pivotal E z ×ˢ isolatedIncrement S z
  let U := ⋃ z ∈ S, B z
  have hB z : MeasurableSet (B z) := (measurableSet_pivotal hm z).prod (measurableSet_increment _ _)
  have hUd : (S : Set Cell).PairwiseDisjoint B := by
    intro z hz w hw hzw
    exact Set.disjoint_left.mpr (fun p hp hp' => Set.disjoint_left.mp (increment_disjoint hz hzw) hp.2 hp'.2)
  have hU : P U = ∑ z ∈ S, P (B z) := measure_biUnion_finset hUd (fun z _ => hB z)
  have hTU : Disjoint (T ×ˢ (univ : Set Counts)) U := by
    apply Set.disjoint_left.mpr
    intro p hp h
    obtain ⟨z,hz,hz'⟩ := Set.mem_iUnion₂.mp h
    exact hz'.1.2 hp.1
  have hcover : (T ×ˢ (univ : Set Counts)) ∪ U ⊆
      (fun p : Sample × Counts => raise p.1 p.2) ⁻¹' T := by
    rintro p (h|h)
    · exact hinc _ _ (sites_subset_raise p.1 p.2) h.1
    · obtain ⟨z,hz,hz'⟩ := Set.mem_iUnion₂.mp h
      have h1 : p.2 z=1 := by simpa using hz'.2 z hz
      exact hinc _ _ (sites_raiseOne_subset z p.1 p.2 h1.ge) hz'.1.1
  have hmU : MeasurableSet U := MeasurableSet.biUnion S.countable_toSet (fun z _ => hB z)
  have he := (measure_mono (μ := P) hcover).trans_eq
    ((raise_preserving l t).measure_preimage hm.nullMeasurableSet)
  rw [measure_union hTU hmU, hU] at he
  change P (T ×ˢ (univ : Set Counts)) + _ ≤ _ at he
  unfold P B at he
  simp only [Measure.prod_prod, measure_univ, mul_one] at he
  change processLaw l T + _ ≤ processLaw (l+t) T
  convert he using 2
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun z hz => by rw [measure_increment t S z hz, mul_comm])

end OMA.S_mo_128912.Sprinkling
end

/- Module RussoLower -/
section
namespace OMA.S_mo_128912.Sprinkling

open MeasureTheory ProbabilityTheory Set Filter

open scoped ENNReal NNReal Topology

theorem secant_pivotal_lower (l : ℝ≥0) (h : ℝ) (hh : 0 < h) (S : Finset Cell)
    (E : Set Plane → Prop) (hm : MeasurableSet {ω : Sample | E (sites ω)})
    (hinc : ∀ s u : Set Plane, s ⊆ u → E s → E u) :
    Real.exp (-h)^S.card * (∑ z ∈ S, (processLaw l).real (pivotal E z)) ≤
      ((processLaw (l + h.toNNReal)).real {ω | E (sites ω)} -
        (processLaw l).real {ω | E (sites ω)}) / h := by
  have he := ENNReal.toReal_mono (measure_ne_top _ _)
    (probability_increment_lower l h.toNNReal S E hm hinc)
  rw [ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top) (ENNReal.sum_ne_top.mpr (fun _ _ => measure_ne_top _ _)))] at he
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.coe_toReal, Real.coe_toNNReal h hh.le, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at he
  apply (le_div_iff₀ hh).2
  change _ ≤ (processLaw (l+h.toNNReal) {ω | E (sites ω)}).toReal -
    (processLaw l {ω | E (sites ω)}).toReal
  change Real.exp (-h)^S.card * (∑ z ∈ S, (processLaw l (pivotal E z)).toReal) * h ≤ _
  linarith

end OMA.S_mo_128912.Sprinkling
end

/- Module FiniteRusso -/
section
namespace OMA.S_mo_128912.Sprinkling

open MeasureTheory ProbabilityTheory Set Filter

open scoped ENNReal NNReal Topology BigOperators

def twoAt (z w : Cell) : Set Counts :=
  if z=w then {k | 2 ≤ k z} else {k | 1 ≤ k z ∧ 1 ≤ k w}

def multipleIn (S : Finset Cell) : Set Counts := ⋃ a ∈ S ×ˢ S, twoAt a.1 a.2

theorem measure_twoAt_le (t : ℝ≥0) (z w : Cell) : countLaw t (twoAt z w) ≤ (t : ℝ≥0∞)^2 := by
  by_cases h : z=w
  · have hp := measurePreserving_eval_infinitePi (fun _ : Cell => poissonMeasure t) z
    rw [twoAt,if_pos h]
    change countLaw t ((fun k : Counts => k z) ⁻¹' Ici 2) ≤ _
    rw [hp.measure_preimage measurableSet_Ici.nullMeasurableSet]
    exact PoissonPaths.poisson_tail_le t 2
  · have hp : MeasurePreserving (fun k : Counts => (k z,k w)) (countLaw t)
          ((poissonMeasure t).prod (poissonMeasure t)) :=
      ⟨by fun_prop,Measure.infinitePi_map_eval_prod h⟩
    rw [twoAt,if_neg h]
    change countLaw t ((fun k : Counts => (k z,k w)) ⁻¹' ((Ici 1) ×ˢ (Ici 1))) ≤ _
    rw [hp.measure_preimage ((measurableSet_Ici.prod measurableSet_Ici).nullMeasurableSet),
      Measure.prod_prod,pow_two]
    have hu : poissonMeasure t (Ici 1) ≤ (t : ℝ≥0∞) := by simpa using PoissonPaths.poisson_tail_le t 1
    gcongr

theorem measure_multipleIn_le (t : ℝ≥0) (S : Finset Cell) :
    countLaw t (multipleIn S) ≤ (S.card : ℝ≥0∞)^2 * (t : ℝ≥0∞)^2 := by
  calc
    _ ≤ ∑ a ∈ S ×ˢ S, countLaw t (twoAt a.1 a.2) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _a ∈ S ×ˢ S, (t : ℝ≥0∞)^2 := Finset.sum_le_sum (fun _ _ => measure_twoAt_le t _ _)
    _ = _ := by simp [pow_two, mul_assoc]

private theorem zero_or_single_of_not_multiple (S : Finset Cell) (k : Counts) (hm : k ∉ multipleIn S) :
    (∀ z ∈ S, k z = 0) ∨ ∃ z ∈ S, k ∈ isolatedIncrement S z := by
  classical
  by_cases h : ∀ z ∈ S, k z = 0
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨z,hz,hk⟩ := h
  refine ⟨z,hz,fun a ha => ?_⟩
  have hnot (u v : Cell) (hu : u ∈ S) (hv : v ∈ S) : k ∉ twoAt u v :=
    fun hv' => hm (Set.mem_iUnion₂.mpr ⟨(u,v),Finset.mem_product.mpr ⟨hu,hv⟩,hv'⟩)
  by_cases he : a=z
  · subst a
    have hl : ¬2 ≤ k z := by simpa [twoAt] using hnot z z hz hz
    simp only [if_true, mem_singleton_iff]
    omega
  · have hl := hnot a z ha hz
    simp only [twoAt, if_neg he, mem_ofPred_eq, not_and] at hl
    simp only [if_neg he, mem_singleton_iff]
    by_contra hn
    exact hl (by omega) (by omega)

theorem probability_increment_upper (l t : ℝ≥0) (S : Finset Cell) (E : Set Plane → Prop)
    (hm : MeasurableSet {ω : Sample | E (sites ω)})
    (hS : DependsOn (fun ω : Sample => E (sites ω)) (S : Set Cell)) :
    processLaw (l+t) {ω | E (sites ω)} ≤ processLaw l {ω | E (sites ω)} +
      ((ENNReal.ofReal (Real.exp (-(t:ℝ))))^S.card * (t : ℝ≥0∞)) *
        (∑ z ∈ S, processLaw l (pivotal E z)) + (S.card : ℝ≥0∞)^2 * (t : ℝ≥0∞)^2 := by
  classical
  let T := {ω : Sample | E (sites ω)}
  let P := (processLaw l).prod (countLaw t)
  let B := fun z => pivotal E z ×ˢ isolatedIncrement S z
  let U := ⋃ z ∈ S, B z
  let V := (Set.univ : Set Sample) ×ˢ multipleIn S
  have hcover : (fun p : Sample × Counts => raise p.1 p.2) ⁻¹' T ⊆
      ((T ×ˢ (univ : Set Counts)) ∪ U) ∪ V := by
    intro p h
    by_cases hv : p.2 ∈ multipleIn S
    · exact Or.inr ⟨Set.mem_univ _,hv⟩
    apply Or.inl
    by_cases ht : E (sites p.1)
    · exact Or.inl ⟨ht,Set.mem_univ _⟩
    rcases zero_or_single_of_not_multiple S p.2 hv with hzero|⟨z,hz,his⟩
    · have he : E (sites (raise p.1 p.2)) = E (sites p.1) :=
        hS (fun i hi => by simp [raise,raiseCell,hzero i hi])
      exact (ht (he ▸ h)).elim
    · have he : E (sites (raise p.1 p.2)) = E (sites (raiseOne z p.1)) := by
        apply hS
        intro i hi
        have hki := his i hi
        by_cases heq : i=z
        · subst i
          have h1 : p.2 z=1 := by simpa using hki
          simp [raise,raiseCell,raiseOne,h1]
        · have h0 : p.2 i=0 := by simpa [heq] using hki
          simp [raise,raiseCell,raiseOne,h0,Function.update_of_ne heq]
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨z,hz,⟨⟨he ▸ h,ht⟩,his⟩⟩)
  calc
    _ = P ((fun p : Sample × Counts => raise p.1 p.2) ⁻¹' T) :=
      ((raise_preserving l t).measure_preimage hm.nullMeasurableSet).symm
    _ ≤ P (((T ×ˢ (univ : Set Counts)) ∪ U) ∪ V) := measure_mono hcover
    _ ≤ (P (T ×ˢ (univ : Set Counts)) + P U) + P V :=
      (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ ≤ (P (T ×ˢ (univ : Set Counts)) + ∑ z ∈ S, P (B z)) + P V := by
      gcongr
      exact measure_biUnion_finset_le _ _
    _ ≤ _ := by
      unfold P B V
      simp only [Measure.prod_prod,measure_univ,mul_one,one_mul]
      rw [Finset.mul_sum]
      have he : (∑ z ∈ S, processLaw l (pivotal E z) * countLaw t (isolatedIncrement S z)) =
          ∑ _z ∈ S, (ENNReal.ofReal (Real.exp (-(t:ℝ))))^S.card * (t:ℝ≥0∞) *
            processLaw l (pivotal E _z) :=
        Finset.sum_congr rfl (fun z hz => by rw [measure_increment t S z hz,mul_comm])
      rw [he]
      exact add_le_add_right (measure_multipleIn_le t S) _

theorem secant_pivotal_upper (l : ℝ≥0) (h : ℝ) (hh : 0 < h) (S : Finset Cell)
    (E : Set Plane → Prop) (hm : MeasurableSet {ω : Sample | E (sites ω)})
    (hS : DependsOn (fun ω : Sample => E (sites ω)) (S : Set Cell)) :
    ((processLaw (l + h.toNNReal)).real {ω | E (sites ω)} -
        (processLaw l).real {ω | E (sites ω)}) / h ≤
      Real.exp (-h)^S.card * (∑ z ∈ S, (processLaw l).real (pivotal E z)) + (S.card : ℝ)^2*h := by
  let t := h.toNNReal
  let T : Set Sample := {ω | E (sites ω)}
  let w : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(t:ℝ)))^S.card * (t : ℝ≥0∞)
  let r : ℝ≥0∞ := (S.card : ℝ≥0∞)^2 * (t : ℝ≥0∞)^2
  let a : ℝ≥0∞ := ∑ z ∈ S, processLaw l (pivotal E z)
  have hw : w ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
  have hr : r ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp)) (ENNReal.pow_ne_top ENNReal.coe_ne_top)
  have ha : a ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun _ _ => measure_ne_top _ _)
  have hwa := ENNReal.mul_ne_top hw ha
  have hl := ENNReal.add_ne_top.mpr ⟨measure_ne_top (processLaw l) T,hwa⟩
  have hu : processLaw (l+t) T ≤ processLaw l T + w*a + r := probability_increment_upper l t S E hm hS
  have he := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hl,hr⟩) hu
  rw [ENNReal.toReal_add hl hr, ENNReal.toReal_add (measure_ne_top _ _) hwa] at he
  dsimp only [t,w,r,a] at he
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.coe_toReal, Real.coe_toNNReal h hh.le, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _),
    ENNReal.toReal_natCast] at he
  apply (div_le_iff₀ hh).2
  change (processLaw (l + h.toNNReal) T).toReal - (processLaw l T).toReal ≤
    (Real.exp (-h)^S.card * (∑ z ∈ S, (processLaw l (pivotal E z)).toReal) + (S.card : ℝ)^2*h)*h
  linarith

end OMA.S_mo_128912.Sprinkling
end

/- Module OneArmRusso -/
section
namespace OMA.S_mo_128912.Sprinkling

open MeasureTheory ProbabilityTheory Set Filter

open scoped ENNReal NNReal Topology

def oneArm (r : ℝ) (s : Set Plane) : Prop :=
  ∃ y : Plane, r ≤ dist 0 y ∧ hops s y ≠ ⊤

theorem oneArm_mono (r : ℝ) {s t : Set Plane} (h : s ⊆ t) :
    oneArm r s → oneArm r t := fun ⟨y,hy,hc⟩ => ⟨y,hy,connected_mono h hc⟩

theorem measurableSet_oneArm (r : ℝ) : MeasurableSet {ω : Sample | oneArm r (sites ω)} := by
  have he : {ω : Sample | oneArm r (sites ω)} =
      ⋃ i : VertexLabel, {ω | r ≤ dist 0 (labelPoint i ω) ∧ hops (sites ω) (labelPoint i ω) ≠ ⊤} := by
    ext ω
    constructor
    · rintro ⟨y,hy,hc⟩
      have hv : y ∈ vertices (sites ω) := by by_contra h; simp [hops,h] at hc
      obtain ⟨i,rfl⟩ := (exists_labelPoint_iff ω y).mpr hv
      exact mem_iUnion.mpr ⟨i,hy,hc⟩
    · intro h
      obtain ⟨i,hy,hc⟩ := mem_iUnion.mp h
      exact ⟨labelPoint i ω,hy,hc⟩
  rw [he]
  exact .iUnion fun i => (measurableSet_le measurable_const
    (measurable_const.dist (measurable_labelPoint i))).inter (measurableSet_hops_ne_top _ (measurable_labelPoint i))

private theorem transfer_walk_to_crossing {s t : Set Plane} {r : ℝ}
    (hkeep : ∀ x ∈ vertices s, dist 0 x ≤ r+1 → x ∈ vertices t)
    {u v : vertices s} (w : (gilbert s).Walk u v)
    (hu : u.val ∈ vertices t) (hv : r ≤ dist 0 v.val) :
    ∃ z : vertices t, r ≤ dist 0 z.val ∧ (gilbert t).Reachable ⟨u.val,hu⟩ z := by
  induction w with
  | @nil a => exact ⟨⟨a.val,hu⟩,hv,SimpleGraph.Reachable.rfl⟩
  | @cons a b c hab w ih =>
    by_cases ha : r ≤ dist 0 a.val
    · exact ⟨⟨a.val,hu⟩,ha,SimpleGraph.Reachable.rfl⟩
    have hb : b.val ∈ vertices t := hkeep _ b.property (by
      have hd : dist a.val b.val < 1 := hab.2
      linarith [dist_triangle (0 : Plane) a.val b.val])
    obtain ⟨z,hz,hc⟩ := ih hb hv
    have he : (gilbert t).Adj ⟨a.val,hu⟩ ⟨b.val,hb⟩ :=
      ⟨fun h => hab.1 (Subtype.ext (congrArg (fun x : vertices t => x.val) h)),hab.2⟩
    exact ⟨z,hz,he.reachable.trans hc⟩

theorem oneArm_of_local_inclusion {s t : Set Plane} {r : ℝ}
    (hkeep : ∀ x ∈ vertices s, dist 0 x ≤ r+1 → x ∈ vertices t) :
    oneArm r s → oneArm r t := by
  rintro ⟨y,hy,hc⟩
  have hv : y ∈ vertices s := by by_contra h; simp [hops,h] at hc
  have hco : (gilbert s).Reachable ⟨0,Set.mem_insert _ _⟩ ⟨y,hv⟩ :=
    SimpleGraph.reachable_of_edist_ne_top (by simpa [hops,hv] using hc)
  obtain ⟨w⟩ := hco
  obtain ⟨z,hz,hr⟩ := transfer_walk_to_crossing hkeep w (Set.mem_insert _ _) hy
  refine ⟨z.val,hz,?_⟩
  simpa [hops,z.property] using SimpleGraph.edist_ne_top_iff_reachable.mpr hr

private theorem vertices_in_ball_of_agree {N : ℕ} {ω η : Sample}
    (he : ∀ i ∈ Mecke.cellBox (N+1), ω i = η i)
    (x : Plane) (hx : x ∈ vertices (sites ω)) (hd : dist 0 x ≤ (N : ℝ)+1) :
    x ∈ vertices (sites η) := by
  rcases Set.mem_insert_iff.mp hx with rfl|⟨i,j,hj,rfl⟩
  · exact Set.mem_insert _ _
  · have hi := Mecke.cellBox_of_near (N+1) i ((ω i).2 j) (by simpa using hd)
    exact Set.mem_insert_of_mem _ ⟨i,j,he i hi ▸ hj,by rw [he i hi]⟩

theorem oneArm_dependsOn (N : ℕ) :
    DependsOn (fun ω : Sample => oneArm (N : ℝ) (sites ω)) (Mecke.cellBox (N+1) : Set Cell) := by
  intro ω η h
  exact propext ⟨oneArm_of_local_inclusion (vertices_in_ball_of_agree h),
    oneArm_of_local_inclusion (vertices_in_ball_of_agree fun i hi => (h i hi).symm)⟩

theorem percolation_eq_iInter_oneArm :
    percolationEvent = ⋂ n : ℕ, {ω | oneArm (n : ℝ) (sites ω)} := by
  ext ω
  constructor
  · intro hi
    apply mem_iInter.mpr
    intro n
    by_contra hn
    apply hi
    apply (PoissonPaths.finite_window ω n).subset
    intro y hy
    change hops (sites ω) y ≠ ⊤ at hy
    have hv : y ∈ vertices (sites ω) := by by_contra h; simp [hops,h] at hy
    exact ⟨hv,le_of_lt (lt_of_not_ge fun h => hn ⟨y,h,hy⟩)⟩
  · intro ha
    by_contra hf
    have hfin : {y : Plane | hops (sites ω) y ≠ ⊤}.Finite := by simpa [percolationEvent] using hf
    obtain ⟨b,hb⟩ := (hfin.image (fun y => dist (0 : Plane) y)).bddAbove
    obtain ⟨n,hn⟩ := exists_nat_gt b
    obtain ⟨y,hr,hy⟩ := mem_iInter.mp ha n
    exact (not_le_of_gt hn) (hr.trans (hb ⟨y,hy,rfl⟩))

theorem tendsto_oneArm_percolation (l : ℝ≥0) :
    Tendsto (fun n : ℕ => processLaw l {ω | oneArm (n : ℝ) (sites ω)})
      atTop (𝓝 (processLaw l percolationEvent)) := by
  rw [percolation_eq_iInter_oneArm]
  exact tendsto_measure_iInter_atTop (fun n => (measurableSet_oneArm n).nullMeasurableSet)
    (fun n m h _ ⟨y,hy,hc⟩ => ⟨y,(Nat.cast_le.mpr h).trans hy,hc⟩) ⟨0,measure_ne_top _ _⟩

end OMA.S_mo_128912.Sprinkling
end

/- Module SpatialArm -/
section
namespace OMA.S_mo_128912.Sprinkling

open MeasureTheory ProbabilityTheory Set Metric

open scoped ENNReal NNReal

def pointGraph (s : Set Plane) : SimpleGraph s where
  Adj x y := x ≠ y ∧ dist (x:Plane) (y:Plane) < 1
  symm := ⟨fun x y h => ⟨h.1.symm,(dist_comm (x:Plane) (y:Plane)) ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable def cellCenter (z : Cell) : Plane := !₂[(z.1:ℝ)+1/2,(z.2:ℝ)+1/2]

theorem dist_center_lt_one {z : Cell} {x : Plane} (hx : x ∈ Mecke.cellSquare z) :
    dist x (cellCenter z) < 1 := by
  obtain ⟨ha,hb,hc,hd⟩ := hx
  have h0 : |x 0 - ((z.1:ℝ)+1/2)| ≤ 1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have h1 : |x 1 - ((z.2:ℝ)+1/2)| ≤ 1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have he : dist x (cellCenter z)^2 =
      |x 0 - ((z.1:ℝ)+1/2)|^2 + |x 1 - ((z.2:ℝ)+1/2)|^2 := by
    simp [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two,Real.dist_eq,cellCenter]
  have h0' := pow_le_pow_left₀ (abs_nonneg _) h0 2
  have h1' := pow_le_pow_left₀ (abs_nonneg _) h1 2
  nlinarith [dist_nonneg (x := x) (y := cellCenter z)]

theorem oneArm_of_attachment {s : Set Plane} (c : Plane) {r : ℝ} {x y : s}
    (ha : dist x.val c < 1) (hy : r ≤ dist c y.val) (hc : (pointGraph s).Reachable x y) :
    oneArm r ((fun p : Plane => p + -c) '' s) := by
  let t := (fun p : Plane => p + -c) '' s
  let F : pointGraph s →g gilbert t :=
    { toFun := fun a => ⟨a.val + -c,Set.mem_insert_of_mem _ ⟨a.val,a.property,rfl⟩⟩
      map_rel' := by
        rintro a b ⟨hne,hd⟩
        refine ⟨fun e => hne (Subtype.ext ?_),?_⟩
        · exact add_right_cancel (congrArg (fun v : vertices t => v.val) e)
        · simpa using hd }
  let o : vertices t := ⟨0,Set.mem_insert _ _⟩
  have hxo : (gilbert t).Reachable o (F x) := by
    by_cases e : o=F x
    · exact e ▸ SimpleGraph.Reachable.rfl
    · apply SimpleGraph.Adj.reachable (G := gilbert t)
      refine ⟨e,?_⟩
      change dist (0:Plane) (x.val + -c) < 1
      simpa only [dist_zero_left,←sub_eq_add_neg,←dist_eq_norm] using ha
  have hcy := hxo.trans (hc.map F)
  refine ⟨y.val + -c,?_,?_⟩
  · rw [dist_zero_left,←sub_eq_add_neg,←dist_eq_norm,dist_comm]
    exact hy
  · change hops t (F y).val ≠ ⊤
    simp only [hops,dif_pos (F y).property]
    exact SimpleGraph.edist_ne_top_iff_reachable.mpr hcy

def shellContact (z : Cell) (k w : ℝ) (s : Set Plane) : Prop :=
  ∃ x y : s, x.val ∈ Mecke.cellSquare z ∧ |dist 0 y.val-k| ≤ w ∧ (pointGraph s).Reachable x y

theorem shellContact_subset (z : Cell) (k w : ℝ) (s : Set Plane) (h : shellContact z k w s) :
    oneArm (|dist 0 (cellCenter z)-k| - w) ((fun p : Plane => p + -(cellCenter z)) '' s) := by
  obtain ⟨x,y,hx,hy,hc⟩ := h
  apply oneArm_of_attachment _ (dist_center_lt_one hx) _ hc
  have hr : |dist 0 (cellCenter z)-dist 0 y.val| ≤ dist (cellCenter z) y.val := by
    simpa only [dist_comm (0:Plane) (cellCenter z),dist_comm (0:Plane) y.val] using
      abs_dist_sub_le (cellCenter z) y.val 0
  have ht := abs_sub_le (dist 0 (cellCenter z)) (dist 0 y.val) k
  linarith

theorem measure_shellContact_le (l : ℝ≥0) (z : Cell) (k w : ℝ) :
    processLaw l {ω | shellContact z k w (sites ω)} ≤
      processLaw l {ω | oneArm (|dist 0 (cellCenter z)-k|-w) (sites ω)} := by
  refine (measure_mono (fun ω h => shellContact_subset z k w (sites ω) h)).trans_eq ?_
  exact ConfigLaw.measure_translated_sites l (-(cellCenter z)) (measurableSet_oneArm _)

end OMA.S_mo_128912.Sprinkling
end

/- Module RawPaths -/
section
namespace OMA.S_mo_128912.Sprinkling

open Set MeasureTheory ProbabilityTheory

open scoped ENNReal

def pointGraphHom {s t : Set Plane} (h : s ⊆ t) : pointGraph s →g pointGraph t where
  toFun := fun a => ⟨a.val,h a.property⟩
  map_rel' := fun hadj => ⟨fun he => hadj.1 (Subtype.ext (congrArg (fun a : t => a.val) he)), hadj.2⟩

theorem shellContact_mono {s t : Set Plane} (hs : s ⊆ t) (z : Cell) (k w : ℝ) :
    shellContact z k w s → shellContact z k w t := by
  rintro ⟨x,y,hx,hy,hc⟩
  exact ⟨⟨x.val,hs x.property⟩,⟨y.val,hs y.property⟩,hx,hy,hc.map (pointGraphHom hs)⟩

def labelSite (i : Cell × ℕ) (ω : Sample) : Plane := position i.1 ((ω i.1).2 i.2)

def activeLabel (i : Cell × ℕ) (ω : Sample) : Prop := i.2 < (ω i.1).1

theorem labelSite_mem {ω : Sample} {i : Cell × ℕ} (h : activeLabel i ω) : labelSite i ω ∈ sites ω :=
  ⟨i.1,i.2,h,rfl⟩

theorem measurable_labelSite (i : Cell × ℕ) : Measurable (labelSite i) :=
  (measurable_position i.1).comp ((measurable_pi_apply i.2).comp (measurable_pi_apply i.1).snd)

theorem measurableSet_activeLabel (i : Cell × ℕ) : MeasurableSet {ω | activeLabel i ω} :=
  measurableSet_lt measurable_const (measurable_pi_apply i.1).fst

def links (ω : Sample) : ℕ → Plane → Plane → Prop
  | 0,x,y => x=y
  | n+1,x,y => ∃ i, activeLabel i ω ∧ dist x (labelSite i ω) < 1 ∧ links ω n (labelSite i ω) y

theorem measurableSet_links {Ω : Type*} [MeasurableSpace Ω] (w : Ω → Sample) (hw : Measurable w)
    (n : ℕ) (x y : Ω → Plane) (hx : Measurable x) (hy : Measurable y) :
    MeasurableSet {a | links (w a) n (x a) (y a)} := by
  induction n generalizing x with
  | zero => exact measurableSet_eq_fun hx hy
  | succ n ih =>
    change MeasurableSet {a | ∃ i, activeLabel i (w a) ∧ dist (x a) (labelSite i (w a)) < 1 ∧
      links (w a) n (labelSite i (w a)) (y a)}
    simp only [Set.ofPred_exists]
    refine .iUnion fun i => ((measurableSet_activeLabel i).preimage hw).inter ?_
    have hi := (measurable_labelSite i).comp hw
    exact (measurableSet_lt (hx.dist hi) measurable_const).inter (ih _ hi)

private theorem links_of_walk {ω : Sample} {u v : sites ω} (w : (pointGraph (sites ω)).Walk u v) :
    links ω w.length u.val v.val := by
  induction w with
  | nil => rfl
  | @cons a b c hab w ih =>
    obtain ⟨z,j,hj,hx⟩ := b.property
    refine ⟨(z,j),hj,?_,?_⟩
    · simpa [labelSite,←hx] using hab.2
    · simpa [labelSite,←hx] using ih

private theorem reach_of_links {ω : Sample} (n : ℕ) {u v : sites ω} (h : links ω n u.val v.val) :
    (pointGraph (sites ω)).Reachable u v := by
  induction n generalizing u with
  | zero => exact (Subtype.ext h : u=v) ▸ SimpleGraph.Reachable.rfl
  | succ n ih =>
    obtain ⟨i,hi,hd,hl⟩ := h
    let a : sites ω := ⟨labelSite i ω,labelSite_mem hi⟩
    have ha := ih (u := a) hl
    by_cases he : u=a
    · exact he ▸ ha
    · exact (show (pointGraph (sites ω)).Adj u a from ⟨he,hd⟩).reachable.trans ha

theorem measurableSet_shellContact (z : Cell) (k w : ℝ) :
    MeasurableSet {ω : Sample | shellContact z k w (sites ω)} := by
  have h (ω : Sample) : shellContact z k w (sites ω) ↔
      ∃ (i j : Cell × ℕ) (n : ℕ), activeLabel i ω ∧ activeLabel j ω ∧
        labelSite i ω ∈ Mecke.cellSquare z ∧ |dist 0 (labelSite j ω)-k| ≤ w ∧
        links ω n (labelSite i ω) (labelSite j ω) := by
    constructor
    · rintro ⟨x,y,hx,hy,⟨p⟩⟩
      obtain ⟨i,m,hm,hpos⟩ := x.property
      obtain ⟨j,n,hn,hpos'⟩ := y.property
      refine ⟨(i,m),(j,n),p.length,hm,hn,?_,?_,?_⟩
      · simpa [labelSite,←hpos] using hx
      · simpa [labelSite,←hpos'] using hy
      · simpa [labelSite,←hpos,←hpos'] using links_of_walk p
    · rintro ⟨i,j,n,hi,hj,hx,hy,hc⟩
      exact ⟨⟨_,labelSite_mem hi⟩,⟨_,labelSite_mem hj⟩,hx,hy,reach_of_links n hc⟩
  simp only [h,Set.ofPred_exists]
  refine .iUnion fun i => .iUnion fun j => .iUnion fun n => (measurableSet_activeLabel i).inter
    ((measurableSet_activeLabel j).inter (((measurable_labelSite i) (Mecke.measurableSet_cellSquare z)).inter ?_))
  exact (measurableSet_le ((measurable_const.dist (measurable_labelSite j)).sub_const k).abs measurable_const).inter
    (measurableSet_links id measurable_id n _ _ (measurable_labelSite i) (measurable_labelSite j))

def rawAttached (s : Set Plane) (b : Plane) : Prop :=
  ∃ (x y : s), y.val=b ∧ dist 0 x.val < 1 ∧ (pointGraph s).Reachable x y

private theorem rawAttached_step {s : Set Plane} {a b : vertices s} (h : (gilbert s).Adj a b)
    (ha : a.val=0 ∨ rawAttached s a.val) : b.val=0 ∨ rawAttached s b.val := by
  by_cases hb : b.val=0
  · exact Or.inl hb
  have hb' : b.val∈s := (Set.mem_insert_iff.mp b.property).resolve_left hb
  right
  rcases ha with h0|⟨x,y,hy,hx,hc⟩
  · exact ⟨⟨_,hb'⟩,⟨_,hb'⟩,rfl,h0 ▸ h.2,SimpleGraph.Reachable.rfl⟩
  · have he : (pointGraph s).Adj y ⟨b.val,hb'⟩ := by
      refine ⟨fun he => h.1 (Subtype.ext ?_),?_⟩
      · exact hy.symm.trans (congrArg (fun r : s => r.val) he)
      · simpa [hy] using h.2
    exact ⟨x,⟨_,hb'⟩,rfl,hx,hc.trans he.reachable⟩

private theorem rawAttached_walk {s : Set Plane} {a b : vertices s} (w : (gilbert s).Walk a b)
    (ha : a.val=0 ∨ rawAttached s a.val) : b.val=0 ∨ rawAttached s b.val := by
  induction w with
  | nil => exact ha
  | cons h w ih => exact ih (rawAttached_step h ha)

theorem rawAttached_of_oneArm {r : ℝ} (hr : 0 < r) {s : Set Plane} (h : oneArm r s) :
    ∃ b, r ≤ dist 0 b ∧ rawAttached s b := by
  obtain ⟨b,hb,hc⟩ := h
  have hv : b ∈ vertices s := by by_contra hv; simp [hops,hv] at hc
  have hrb : b ≠ 0 := by intro H; simp [H] at hb; linarith
  have hreach : (gilbert s).Reachable ⟨0,Set.mem_insert _ _⟩ ⟨b,hv⟩ :=
    SimpleGraph.reachable_of_edist_ne_top (by simpa [hops,hv] using hc)
  obtain ⟨p⟩ := hreach
  exact ⟨b,hb,(rawAttached_walk p (Or.inl rfl)).resolve_left hrb⟩

end OMA.S_mo_128912.Sprinkling
end

/- Module CellInfluence -/
section
namespace OMA.S_mo_128912.Sprinkling

open MeasureTheory ProbabilityTheory Set

open scoped ENNReal NNReal

private instance (l : ℝ≥0) : IsProbabilityMeasure (cellLaw l) := by unfold cellLaw; infer_instance

noncomputable def influenceConstant (l : ℝ≥0) : ℝ≥0∞ := ENNReal.ofReal ((l:ℝ)*Real.exp l)

theorem poisson_tail_to_atom (l : ℝ≥0) (j : ℕ) :
    poissonMeasure l (Ioi j) ≤ influenceConstant l * poissonMeasure l {j} := by
  have hset : Ioi j = ⋃ k : ℕ, ({j+k+1} : Set ℕ) := by
    ext n
    simp only [mem_Ioi,mem_iUnion,mem_singleton_iff]
    constructor
    · exact fun h => ⟨n-j-1,by omega⟩
    · rintro ⟨k,rfl⟩
      omega
  have hatom (k : ℕ) : poissonMeasure l {j+k+1} ≤
      (influenceConstant l * poissonMeasure l {j}) * poissonMeasure l {k} := by
    simp only [poissonMeasure_singleton,influenceConstant]
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hf0 := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add j k)
    have hf : (j.factorial:ℝ)*k.factorial ≤ ((j+k+1).factorial:ℝ) := by
      exact_mod_cast hf0.trans (Nat.factorial_le (Nat.le_succ _))
    rw [pow_succ,pow_add]
    calc
      _ ≤ Real.exp (-(l:ℝ))*((l:ℝ)^j*l^k*l)/(j.factorial*k.factorial) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hf
      _ = _ := by rw [Real.exp_neg]; field_simp
  have hall : (⋃ k : ℕ, ({k} : Set ℕ)) = univ := by ext; simp
  have hsum : (∑' k : ℕ, poissonMeasure l {k}) = 1 := by
    rw [← measure_iUnion (fun i j h => disjoint_singleton.mpr h) (fun i : ℕ => measurableSet_singleton i),
      hall,measure_univ]
  rw [hset]
  exact (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum hatom).trans_eq (by rw [ENNReal.tsum_mul_left,hsum,mul_one]))

private theorem count_crossing {Ω : Type*} [MeasurableSpace Ω] (l : ℝ≥0) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (D : ℕ → Set Ω) (hD : ∀ n, MeasurableSet (D n)) :
    ((poissonMeasure l).prod μ) {p | p.2 ∈ D p.1 ∧ p.2 ∉ D 0} ≤
      influenceConstant l * ((poissonMeasure l).prod μ) {p | p.2 ∈ D (p.1+1) ∧ p.2 ∉ D p.1} := by
  let B := fun j => D (j+1) \ D j
  let P := (poissonMeasure l).prod μ
  have hB j : MeasurableSet (B j) := (hD _).diff (hD _)
  have hex (n : ℕ) (x : Ω) (hx : x ∈ D n) (h0 : x ∉ D 0) : ∃ j<n, x ∈ B j := by
    induction n with
    | zero => exact (h0 hx).elim
    | succ n ih =>
      by_cases h : x ∈ D n
      · obtain ⟨j,hj,hjj⟩ := ih h
        exact ⟨j,hj.trans (Nat.lt_succ_self n),hjj⟩
      · exact ⟨n,Nat.lt_succ_self _,hx,h⟩
  have hp : {p : ℕ × Ω | p.2 ∈ D (p.1+1) ∧ p.2 ∉ D p.1} = ⋃ j : ℕ, ({j}:Set ℕ) ×ˢ B j := by
    ext p
    simp [B]
  have hd : Pairwise (fun i j : ℕ => Disjoint (({i}:Set ℕ) ×ˢ B i) (({j}:Set ℕ) ×ˢ B j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr (fun p hi hj => hij (hi.1.symm.trans hj.1))
  calc
    _ ≤ P (⋃ j : ℕ, Ioi j ×ˢ B j) := by
      apply measure_mono
      rintro ⟨n,x⟩ ⟨hx,h0⟩
      obtain ⟨j,hj,hb⟩ := hex n x hx h0
      exact mem_iUnion.mpr ⟨j,hj,hb⟩
    _ ≤ ∑' j : ℕ, P (Ioi j ×ˢ B j) := measure_iUnion_le _
    _ ≤ ∑' j : ℕ, influenceConstant l * P (({j}:Set ℕ) ×ˢ B j) := by
      apply ENNReal.tsum_le_tsum
      intro j
      change ((poissonMeasure l).prod μ) _ ≤ _ * ((poissonMeasure l).prod μ) _
      rw [Measure.prod_prod,Measure.prod_prod,← mul_assoc]
      exact mul_le_mul_left (α := ℝ≥0∞) (poisson_tail_to_atom l j) _
    _ = _ := by rw [ENNReal.tsum_mul_left,hp,measure_iUnion hd (fun j => (measurableSet_singleton j).prod (hB j))]

def clearCell (z : Cell) (ω : Sample) : Sample := Function.update ω z (0,(ω z).2)

theorem measurable_clearCell (z : Cell) : Measurable (clearCell z) := by
  unfold clearCell
  fun_prop

def gainedInCell (E : Set Plane → Prop) (z : Cell) : Set Sample :=
  {ω | E (sites ω) ∧ ¬ E (sites (clearCell z ω))}

private theorem gained_fixed_bound (l : ℝ≥0) (z : Cell) (E : Set Plane → Prop)
    (hm : MeasurableSet {ω : Sample | E (sites ω)}) (ω : Sample) :
    cellLaw l {q | Function.update ω z q ∈ gainedInCell E z} ≤
      influenceConstant l * cellLaw l {q | Function.update ω z q ∈ pivotal E z} := by
  let D := fun (n : ℕ) => {m : ℕ → Mark | E (Mecke.configuration ω z n m)}
  have mD n : MeasurableSet (D n) := hm.preimage (show Measurable (fun m : ℕ → Mark =>
    Function.update ω z (n,m)) by fun_prop)
  have h := count_crossing l Mecke.sequenceLaw D mD
  convert! h using 2
  · ext q
    simp [gainedInCell,clearCell,Mecke.configuration,D]
  · congr 1
    ext q
    simp [pivotal,raiseOne,Mecke.configuration,D]

theorem measure_gainedInCell_le (l : ℝ≥0) (z : Cell) (E : Set Plane → Prop)
    (hm : MeasurableSet {ω : Sample | E (sites ω)}) :
    processLaw l (gainedInCell E z) ≤ influenceConstant l * processLaw l (pivotal E z) := by
  have hg : MeasurableSet (gainedInCell E z) := hm.inter (hm.preimage (measurable_clearCell z)).compl
  have hres (T : Set Sample) (hT : MeasurableSet T) :
      processLaw l T = ∫⁻ ω, cellLaw l {q | Function.update ω z q ∈ T} ∂processLaw l := by
    have hu : MeasurePreserving (fun p : Sample × CellSample => Function.update p.1 z p.2)
      ((processLaw l).prod (cellLaw l)) (processLaw l) := Mecke.resample_preserving (cellLaw l) z
    rw [← hu.measure_preimage hT.nullMeasurableSet,
      Measure.prod_apply (hT.preimage (measurable_update' (a := z)))]
    rfl
  rw [hres _ hg,hres _ (measurableSet_pivotal hm z),← lintegral_const_mul' _ _
    (show influenceConstant l ≠ ⊤ from ENNReal.ofReal_ne_top)]
  exact lintegral_mono (gained_fixed_bound l z E hm)

private theorem sites_clear_subset (z : Cell) (ω : Sample) : sites (clearCell z ω) ⊆ sites ω := by
  rintro x ⟨i,j,hj,hx⟩
  by_cases hi : i=z
  · subst i
    simp [clearCell] at hj
  · exact ⟨i,j,by simpa [clearCell,Function.update_of_ne hi] using hj,
      by simpa [clearCell,Function.update_of_ne hi] using hx⟩

private theorem sites_clear_update (z : Cell) (ω : Sample) (q : CellSample) :
    sites (clearCell z (Function.update ω z q)) = sites (clearCell z ω) := by
  ext x
  change x ∈ Mecke.configuration (Function.update ω z q) z 0 _ ↔ x ∈ Mecke.configuration ω z 0 _
  simp only [Mecke.mem_configuration,not_lt_zero,false_and,exists_const, false_or]
  constructor <;> rintro ⟨a,ha,j,hj,hx⟩ <;> exact ⟨a,ha,j,by simpa [Function.update_of_ne ha] using hj,
    by simpa [Function.update_of_ne ha] using hx⟩

theorem cell_resampling_influence_le (l : ℝ≥0) (z : Cell) (E : Set Plane → Prop)
    (hm : MeasurableSet {ω : Sample | E (sites ω)})
    (hinc : ∀ s t : Set Plane, s ⊆ t → E s → E t) :
    ((processLaw l).prod (cellLaw l)) {p | E (sites p.1) ≠ E (sites (Function.update p.1 z p.2))} ≤
      2*influenceConstant l * processLaw l (pivotal E z) := by
  let T := gainedInCell E z
  let up := fun p : Sample × CellSample => Function.update p.1 z p.2
  have hT : MeasurableSet T := hm.inter (hm.preimage (measurable_clearCell z)).compl
  have hf : MeasurePreserving (Prod.fst : Sample × CellSample → Sample)
      ((processLaw l).prod (cellLaw l)) (processLaw l) := measurePreserving_fst
  have hcov : {p : Sample × CellSample | E (sites p.1) ≠ E (sites (up p))} ⊆
      (Prod.fst ⁻¹' T) ∪ (up ⁻¹' T) := by
    intro p hp
    have he : sites (clearCell z (up p)) = sites (clearCell z p.1) := sites_clear_update _ _ _
    have h0 : ¬ E (sites (clearCell z p.1)) := by
      intro h
      exact hp (propext ⟨fun _ => hinc _ _ (sites_clear_subset z (up p)) (he ▸ h),
        fun _ => hinc _ _ (sites_clear_subset z p.1) h⟩)
    by_cases h : E (sites p.1)
    · exact Or.inl ⟨h,h0⟩
    have h' : E (sites (up p)) := by by_contra hn; exact hp (propext (iff_of_false h hn))
    exact Or.inr ⟨h',he ▸ h0⟩
  refine (measure_mono hcov).trans ((measure_union_le _ _).trans ?_)
  have hup : MeasurePreserving up ((processLaw l).prod (cellLaw l)) (processLaw l) :=
    Mecke.resample_preserving (cellLaw l) z
  rw [hf.measure_preimage hT.nullMeasurableSet, hup.measure_preimage hT.nullMeasurableSet]
  have hp := measure_gainedInCell_le l z E hm
  change processLaw l (gainedInCell E z) + _ ≤ _
  exact (add_le_add hp hp).trans_eq (by ring)

end OMA.S_mo_128912.Sprinkling
end

/- Module AdaptiveSwap -/
section
namespace OMA.S_mo_128912.Sprinkling

open MeasureTheory ProbabilityTheory Set

open scoped ENNReal NNReal

private instance (l : ℝ≥0) : IsProbabilityMeasure (cellLaw l) := by unfold cellLaw; infer_instance

def mix (S : Finset Cell) (x y : Sample) : Sample := fun i => if i ∈ S then y i else x i

def swapCells (S : Finset Cell) (p : Sample × Sample) : Sample × Sample :=
  (mix S p.1 p.2,mix S p.2 p.1)

theorem measurable_mix (S : Finset Cell) : Measurable (fun p : Sample × Sample => mix S p.1 p.2) := by
  apply measurable_pi_lambda
  intro i
  by_cases h : i ∈ S
  · simp only [mix,if_pos h]
    fun_prop
  · simp only [mix,if_neg h]
    fun_prop

theorem swapCells_preserving (l : ℝ≥0) (S : Finset Cell) :
    MeasurePreserving (swapCells S) ((processLaw l).prod (processLaw l))
      ((processLaw l).prod (processLaw l)) := by
  let Z := fun p : Sample × Sample => fun i => (p.1 i,p.2 i)
  let unzip := fun w : Cell → CellSample × CellSample => (fun i => (w i).1,fun i => (w i).2)
  let law := Measure.infinitePi (fun _ : Cell => (cellLaw l).prod (cellLaw l))
  let P := (processLaw l).prod (processLaw l)
  have hz : MeasurePreserving Z P law := zip_preserving (cellLaw l) (cellLaw l)
  have mu : Measurable unzip := by dsimp [unzip]; fun_prop
  have hu : MeasurePreserving unzip law P := by
    refine ⟨mu,?_⟩
    rw [← hz.map_eq,Measure.map_map mu hz.measurable]
    exact Measure.map_id
  let flip := fun (i : Cell) (p : CellSample × CellSample) => if i ∈ S then p.swap else p
  have hi (i : Cell) : MeasurePreserving (flip i) ((cellLaw l).prod (cellLaw l))
      ((cellLaw l).prod (cellLaw l)) := by
    by_cases h : i ∈ S
    · simpa [flip,h] using (Measure.measurePreserving_swap (μ := cellLaw l) (ν := cellLaw l))
    · simp only [flip,if_neg h]
      exact MeasurePreserving.id _
  have hflip : MeasurePreserving (fun w : Cell → CellSample × CellSample => fun i => flip i (w i)) law law := by
    refine ⟨measurable_pi_lambda _ (fun i => (hi i).measurable.comp (measurable_pi_apply i)),?_⟩
    dsimp only [law]
    rw [Measure.infinitePi_map_pi _ (fun i => (hi i).measurable)]
    exact congrArg Measure.infinitePi (funext fun i => (hi i).map_eq)
  convert! hu.comp (hflip.comp hz) using 1
  funext p
  apply Prod.ext <;> funext i <;> by_cases h : i ∈ S <;> simp [swapCells,mix,unzip,Z,flip,h]

def flipAt (E : Set Sample) (z : Cell) : Set (Sample × CellSample) :=
  {p | (p.1 ∈ E) ≠ (Function.update p.1 z p.2 ∈ E)}

private theorem measurableSet_unequal {Ω : Type*} [MeasurableSpace Ω] {A B : Set Ω}
    (ha : MeasurableSet A) (hb : MeasurableSet B) :
    MeasurableSet {x | (x ∈ A) ≠ (x ∈ B)} := by
  have he : {x | (x ∈ A) ≠ (x ∈ B)} = (A \ B) ∪ (B \ A) := by
    ext x
    change ((x ∈ A) ≠ (x ∈ B)) ↔ (x ∈ A ∧ x ∉ B) ∨ (x ∈ B ∧ x ∉ A)
    by_cases h : x ∈ A <;> by_cases h' : x ∈ B <;> simp [h,h']
  rw [he]
  exact (ha.diff hb).union (hb.diff ha)

theorem measurableSet_flipAt {E : Set Sample} (hE : MeasurableSet E) (z : Cell) :
    MeasurableSet (flipAt E z) := measurableSet_unequal (hE.preimage measurable_fst)
      (hE.preimage (measurable_update' (a := z)))

private theorem measure_separate_query (l : ℝ≥0) (S : Finset Cell) (z : Cell) (hz : z ∉ S)
    (A E : Set Sample) (hA : MeasurableSet A) (hE : MeasurableSet E)
    (hdep : DependsOn (fun x : Sample => x ∈ A) (S : Set Cell)) :
    ((processLaw l).prod (processLaw l))
      {p | p.2 ∈ A ∧ (p.1,p.2 z) ∈ flipAt E z} =
      processLaw l A * ((processLaw l).prod (cellLaw l)) (flipAt E z) := by
  let P := processLaw l
  let Q := cellLaw l
  let T := flipAt E z
  let F := fun p : Sample × (Sample × CellSample) => (p.1,Function.update p.2.1 z p.2.2)
  have hu : MeasurePreserving (fun p : Sample × CellSample => Function.update p.1 z p.2)
      (P.prod Q) P := Mecke.resample_preserving Q z
  have hF : MeasurePreserving F (P.prod (P.prod Q)) (P.prod P) := (MeasurePreserving.id P).prod hu
  have hT : MeasurableSet T := measurableSet_flipAt hE z
  have hD : MeasurableSet {p : Sample × Sample | p.2 ∈ A ∧ (p.1,p.2 z) ∈ T} :=
    (hA.preimage measurable_snd).inter (hT.preimage (by fun_prop))
  have he : F ⁻¹' {p : Sample × Sample | p.2 ∈ A ∧ (p.1,p.2 z) ∈ T} =
      {p : Sample × (Sample × CellSample) | p.2.1 ∈ A ∧ (p.1,p.2.2) ∈ T} := by
    ext p
    change (Function.update p.2.1 z p.2.2 ∈ A ∧ (p.1,Function.update p.2.1 z p.2.2 z) ∈ T) ↔ _
    have h : (Function.update p.2.1 z p.2.2 ∈ A) = (p.2.1 ∈ A) :=
      hdep (fun i (hi : i ∈ S) => Function.update_of_ne (show i ≠ z from fun e => hz (e ▸ hi)) _ _)
    simp [h]
  have hprod : MeasurableSet {p : Sample × (Sample × CellSample) | p.2.1 ∈ A ∧ (p.1,p.2.2) ∈ T} :=
    (hA.preimage (measurable_fst.comp measurable_snd)).inter (hT.preimage (by fun_prop))
  change (P.prod P) _ = P A * (P.prod Q) T
  rw [← hF.measure_preimage hD.nullMeasurableSet,he,Measure.prod_apply hprod,
    Measure.prod_apply hT,← lintegral_const_mul' _ _ (measure_ne_top P A)]
  apply lintegral_congr
  intro x
  exact Measure.prod_prod A ((fun q => (x,q)) ⁻¹' T)

theorem hybrid_query_factor (l : ℝ≥0) (S : Finset Cell) (z : Cell) (hz : z ∉ S)
    (A E : Set Sample) (hA : MeasurableSet A) (hE : MeasurableSet E)
    (hdep : DependsOn (fun x : Sample => x ∈ A) (S : Set Cell)) :
    ((processLaw l).prod (processLaw l)) {p | p.1 ∈ A ∧
      (mix S p.1 p.2 ∈ E) ≠ (mix (insert z S) p.1 p.2 ∈ E)} =
      processLaw l A * ((processLaw l).prod (cellLaw l)) (flipAt E z) := by
  let T := {p : Sample × Sample | p.2 ∈ A ∧ (p.1,p.2 z) ∈ flipAt E z}
  have hT : MeasurableSet T := (hA.preimage measurable_snd).inter
    ((measurableSet_flipAt hE z).preimage (by fun_prop))
  have he : {p : Sample × Sample | p.1 ∈ A ∧
      (mix S p.1 p.2 ∈ E) ≠ (mix (insert z S) p.1 p.2 ∈ E)} = swapCells S ⁻¹' T := by
    ext p
    have h : (mix S p.2 p.1 ∈ A) = (p.1 ∈ A) := hdep (fun i (hi : i ∈ S) => by simp [mix,hi])
    have hmix : mix (insert z S) p.1 p.2 = Function.update (mix S p.1 p.2) z (mix S p.2 p.1 z) := by
      funext i
      by_cases hi : i=z
      · subst i; simp [mix,hz]
      · simp [mix,hi]
    change _ ↔ (mix S p.2 p.1 ∈ A ∧ (mix S p.1 p.2 ∈ E) ≠
      (Function.update (mix S p.1 p.2) z (mix S p.2 p.1 z) ∈ E))
    rw [h,←hmix]
    rfl
  rw [he,(swapCells_preserving l S).measure_preimage hT.nullMeasurableSet]
  exact measure_separate_query l S z hz A E hA hE hdep

end OMA.S_mo_128912.Sprinkling
end

/- Module PoissonOSSS -/
section
namespace OMA.S_mo_128912.Sprinkling

open MeasureTheory ProbabilityTheory Set

open scoped ENNReal NNReal

private instance (l : ℝ≥0) : IsProbabilityMeasure (cellLaw l) := by unfold cellLaw; infer_instance

def queryPrefix (read : Sample → List Cell) (L : List Cell) (z : Cell) : Set Sample :=
  {ω | (L ++ [z]).IsPrefix (read ω)}

def successfulLeaf (read : Sample → List Cell) (E : Set Sample) (L : List Cell) : Set Sample :=
  {ω | read ω = L ∧ ω ∈ E}

private theorem first_hybrid_change (L : List Cell) (x y : Sample) (E : Set Sample)
    (hx : x ∈ E) (hlast : mix L.toFinset x y ∉ E) :
    ∃ M z, (M ++ [z]).IsPrefix L ∧
      (mix M.toFinset x y ∈ E) ≠ (mix (insert z M.toFinset) x y ∈ E) := by
  induction L using List.reverseRecOn with
  | nil =>
    have h0 : mix ∅ x y = x := by funext i; simp [mix]
    exact (hlast (by simpa only [List.toFinset_nil,h0] using hx)).elim
  | append_singleton L z ih =>
    by_cases h : mix L.toFinset x y ∈ E
    · refine ⟨L,z,⟨[],by simp⟩,?_⟩
      have he : (L++[z]).toFinset = insert z L.toFinset := by ext; simp
      rw [he] at hlast
      exact fun eq => hlast (eq ▸ h)
    · obtain ⟨M,v,hpre,hflip⟩ := ih h
      exact ⟨M,v,hpre.trans (show L.IsPrefix (L++[z]) from ⟨[z],rfl⟩),hflip⟩

private theorem hybrid_leaf_factor (l : ℝ≥0) (S : Finset Cell) (A B : Set Sample)
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hdep : DependsOn (fun x : Sample => x ∈ A) (S : Set Cell)) :
    ((processLaw l).prod (processLaw l)) {p | p.1 ∈ A ∧ mix S p.1 p.2 ∈ B} =
      processLaw l A * processLaw l B := by
  have he : {p : Sample × Sample | p.1 ∈ A ∧ mix S p.1 p.2 ∈ B} = swapCells S ⁻¹' (B ×ˢ A) := by
    ext p
    have ha : (mix S p.2 p.1 ∈ A) = (p.1 ∈ A) := hdep (fun i (hi : i ∈ S) => by simp [mix,hi])
    change _ ↔ mix S p.1 p.2 ∈ B ∧ mix S p.2 p.1 ∈ A
    rw [ha]
    exact and_comm
  rw [he,(swapCells_preserving l S).measure_preimage (hB.prod hA).nullMeasurableSet,
    Measure.prod_prod,mul_comm]

theorem osss_poisson_cells (l : ℝ≥0) (E : Set Sample) (hE : MeasurableSet E)
    (read : Sample → List Cell)
    (hmLeaf : ∀ L, MeasurableSet (successfulLeaf read E L))
    (hlocLeaf : ∀ L, DependsOn (fun x : Sample => x ∈ successfulLeaf read E L) (L.toFinset : Set Cell))
    (hmQuery : ∀ L z, MeasurableSet (queryPrefix read L z))
    (hlocQuery : ∀ L z, DependsOn (fun x : Sample => x ∈ queryPrefix read L z) (L.toFinset : Set Cell)) :
    processLaw l E * processLaw l Eᶜ ≤ ∑' z : Cell,
      (∑' L : List Cell, processLaw l (queryPrefix read L z)) *
        ((processLaw l).prod (cellLaw l)) (flipAt E z) := by
  let P := processLaw l
  let D := P.prod P
  let A := fun L : List Cell => successfulLeaf read E L
  let B := fun L : List Cell => {p : Sample × Sample | p.1 ∈ A L ∧ mix L.toFinset p.1 p.2 ∈ Eᶜ}
  let Q := fun L z => queryPrefix read L z
  let T := fun (z : Cell) (L : List Cell) => {p : Sample × Sample | p.1 ∈ Q L z ∧
    (mix L.toFinset p.1 p.2 ∈ E) ≠ (mix (insert z L.toFinset) p.1 p.2 ∈ E)}
  have hB (L) : MeasurableSet (B L) := ((hmLeaf L).preimage measurable_fst).inter
    (hE.compl.preimage (measurable_mix L.toFinset))
  have hdA : Pairwise (fun L M => Disjoint (A L) (A M)) := by
    intro L M h
    exact Set.disjoint_left.mpr (fun x hx hy => h (hx.1.symm.trans hy.1))
  have hdB : Pairwise (fun L M => Disjoint (B L) (B M)) := by
    intro L M h
    exact Set.disjoint_left.mpr (fun x hx hy => (Set.disjoint_left.mp (hdA h)) hx.1 hy.1)
  have he : E = ⋃ L, A L := by
    ext x
    exact ⟨fun h => mem_iUnion.mpr ⟨read x,rfl,h⟩,fun h => (mem_iUnion.mp h).elim (fun _ hh => hh.2)⟩
  have hhit : (⋃ L, B L) ⊆ ⋃ z, ⋃ L, T z L := by
    intro p h
    obtain ⟨L,⟨hL,he⟩,hno⟩ := mem_iUnion.mp h
    obtain ⟨M,z,hpre,hf⟩ := first_hybrid_change L p.1 p.2 E he hno
    have hq : p.1 ∈ Q M z := by change (M++[z]).IsPrefix (read p.1); rwa [hL]
    exact mem_iUnion.mpr ⟨z,mem_iUnion.mpr ⟨M,hq,hf⟩⟩
  have hT (z : Cell) (L : List Cell) :
      D (T z L) ≤ P (Q L z) * (P.prod (cellLaw l)) (flipAt E z) := by
    by_cases hz : z ∈ L.toFinset
    · have he' : T z L = ∅ := by
        ext p
        simp only [T,Finset.insert_eq_of_mem hz,ne_self_iff_false,and_false,Set.ofPred_false]
      simp [he']
    · exact (hybrid_query_factor l L.toFinset z hz _ E (hmQuery L z) hE (hlocQuery L z)).le
  calc
    _ = (∑' L, P (A L)) * P Eᶜ := by
      change P E * _ = _
      rw [← measure_iUnion hdA hmLeaf,←he]
    _ = ∑' L, D (B L) := by
      rw [← ENNReal.tsum_mul_right]
      exact tsum_congr (fun L => (hybrid_leaf_factor l L.toFinset _ _ (hmLeaf L) hE.compl (hlocLeaf L)).symm)
    _ = D (⋃ L, B L) := (measure_iUnion hdB hB).symm
    _ ≤ D (⋃ z, ⋃ L, T z L) := measure_mono hhit
    _ ≤ ∑' z, ∑' L, D (T z L) :=
      (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun z => measure_iUnion_le _)
    _ ≤ ∑' z, ∑' L, P (Q L z) * (P.prod (cellLaw l)) (flipAt E z) :=
      ENNReal.tsum_le_tsum fun z => ENNReal.tsum_le_tsum (hT z)
    _ = _ := tsum_congr (fun z => ENNReal.tsum_mul_right)

private theorem unique_query_prefix {K L M : List Cell} {z : Cell} (hn : K.Nodup)
    (hL : (L++[z]).IsPrefix K) (hM : (M++[z]).IsPrefix K) : L=M := by
  have hlen {A : List Cell} (hA : (A++[z]).IsPrefix K) : A.length < K.length := by
    obtain ⟨B,rfl⟩ := hA
    simp
  have hget {A : List Cell} (hA : (A++[z]).IsPrefix K) : K[A.length]'(hlen hA) = z := by
    obtain ⟨B,rfl⟩ := hA
    simp
  have htake {A : List Cell} (hA : (A++[z]).IsPrefix K) : K.take A.length = A := by
    obtain ⟨B,rfl⟩ := hA
    simp [List.append_assoc]
  have he : L.length = M.length := hn.getElem_inj_iff.mp ((hget hL).trans (hget hM).symm)
  exact (htake hL).symm.trans ((congrArg (fun n => K.take n) he).trans (htake hM))

theorem tsum_queryPrefix_eq_revealment (l : ℝ≥0) (read : Sample → List Cell)
    (hn : ∀ x, (read x).Nodup) (z : Cell) (hm : ∀ L, MeasurableSet (queryPrefix read L z)) :
    (∑' L, processLaw l (queryPrefix read L z)) = processLaw l {x | z ∈ read x} := by
  have hd : Pairwise (fun L M => Disjoint (queryPrefix read L z) (queryPrefix read M z)) := by
    intro L M h
    exact Set.disjoint_left.mpr (fun x hx hy => h (unique_query_prefix (hn x) hx hy))
  rw [← measure_iUnion hd hm]
  congr 1
  ext x
  constructor
  · intro h
    obtain ⟨L,⟨s,hs⟩⟩ := mem_iUnion.mp h
    change z ∈ read x
    rw [←hs]
    simp
  · intro h
    obtain ⟨L,M,hs⟩ := List.mem_iff_append.mp h
    exact mem_iUnion.mpr ⟨L,⟨M,by simpa [List.append_assoc] using hs.symm⟩⟩

theorem osss_add_one (l : ℝ≥0) (B : Set Plane → Prop) (hE : MeasurableSet {x : Sample | B (sites x)})
    (hinc : ∀ s t : Set Plane, s ⊆ t → B s → B t) (read : Sample → List Cell)
    (hn : ∀ x, (read x).Nodup)
    (hmLeaf : ∀ L, MeasurableSet (successfulLeaf read {x | B (sites x)} L))
    (hlocLeaf : ∀ L, DependsOn (fun x : Sample => x ∈ successfulLeaf read {u | B (sites u)} L)
      (L.toFinset : Set Cell))
    (hmQuery : ∀ L z, MeasurableSet (queryPrefix read L z))
    (hlocQuery : ∀ L z, DependsOn (fun x : Sample => x ∈ queryPrefix read L z) (L.toFinset : Set Cell)) :
    processLaw l {x | B (sites x)} * processLaw l {x | ¬B (sites x)} ≤
      (2*influenceConstant l) * ∑' z : Cell, processLaw l {x | z ∈ read x} * processLaw l (pivotal B z) := by
  refine (osss_poisson_cells l _ hE read hmLeaf hlocLeaf hmQuery hlocQuery).trans ?_
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro z
  rw [tsum_queryPrefix_eq_revealment l read hn z (fun L => hmQuery L z)]
  exact (mul_le_mul_right (cell_resampling_influence_le l z B hE hinc) _).trans_eq (by ring)

end OMA.S_mo_128912.Sprinkling
end

/- Module CellSearch -/
section
namespace OMA.S_mo_128912.CellSearch

open Set MeasureTheory

private instance : MeasurableSpace (Option Cell) := ⊤

private instance : DiscreteMeasurableSpace (Option Cell) := ⟨fun _ => trivial⟩

noncomputable def first : List Cell → (Cell → Prop) → Option Cell
  | [],_ => none
  | z::rest,test => by classical exact if test z then some z else first rest test

theorem first_some {L : List Cell} {test : Cell → Prop} {z : Cell}
    (h : first L test = some z) : z ∈ L ∧ test z := by
  classical
  induction L with
  | nil => simp [first] at h
  | cons a L ih =>
    by_cases ha : test a
    · simpa [first,ha] using (show (some a : Option Cell)=some z → z∈a::L ∧ test z from fun eq => by
        obtain rfl := Option.some.inj eq; simp [ha]) (by simpa [first,ha] using h)
    · obtain ⟨hz,ht⟩ := ih (by simpa [first,ha] using h)
      exact ⟨List.mem_cons_of_mem _ hz,ht⟩

theorem first_none {L : List Cell} {test : Cell → Prop} (h : first L test = none) :
    ∀ z ∈ L, ¬test z := by
  classical
  induction L with
  | nil => simp
  | cons a L ih =>
    by_cases ha : test a
    · simp [first,ha] at h
    · simpa [ha] using (show ∀ z, z=a ∨ z∈L → ¬test z from fun z hz => hz.elim
        (fun e => e ▸ ha) (ih (by simpa [first,ha] using h) z))

theorem first_measurable {T : Cell → Sample → Prop} (hT : ∀ z, MeasurableSet {ω | T z ω})
    (L : List Cell) : Measurable (fun ω => first L (fun z => T z ω)) := by
  classical
  induction L with
  | nil => exact measurable_const
  | cons z L ih => exact Measurable.ite (hT z) measurable_const ih

noncomputable def next (F : Finset Cell) (T : Finset Cell → Cell → Sample → Prop)
    (L : List Cell) (ω : Sample) : Option Cell :=
  first F.toList (fun z => z ∉ L ∧ T L.toFinset z ω)

theorem next_measurable (F : Finset Cell) {T : Finset Cell → Cell → Sample → Prop}
    (hT : ∀ S z, MeasurableSet {ω | T S z ω}) (L : List Cell) : Measurable (next F T L) :=
  first_measurable (fun z => (MeasurableSet.const _).inter (hT _ z)) _

theorem next_depends (F : Finset Cell) {T : Finset Cell → Cell → Sample → Prop}
    (hT : ∀ S z, DependsOn (T S z) (S : Set Cell)) (L : List Cell) :
    DependsOn (next F T L) (L.toFinset : Set Cell) := by
  intro x y h
  unfold next
  congr 1
  funext z
  rw [hT _ z h]

noncomputable def explore (F : Finset Cell) (T : Finset Cell → Cell → Sample → Prop) :
    ℕ → List Cell → Sample → List Cell
  | 0,_,_ => []
  | n+1,L,ω => match next F T L ω with
    | none => []
    | some z => z :: explore F T n (L++[z]) ω

theorem measurableSet_explore_eq (F : Finset Cell) {T : Finset Cell → Cell → Sample → Prop}
    (hT : ∀ S z, MeasurableSet {ω | T S z ω}) (n : ℕ) (L M : List Cell) :
    MeasurableSet {ω | explore F T n L ω = M} := by
  induction n generalizing L M with
  | zero => exact MeasurableSet.const (([] : List Cell)=M)
  | succ n ih =>
    have hm := next_measurable F hT L
    cases M with
    | nil =>
      have h (ω : Sample) : explore F T (n+1) L ω = [] ↔ next F T L ω = none := by
        cases H : next F T L ω <;> simp [explore,H]
      simp only [h]
      exact measurableSet_eq_fun hm measurable_const
    | cons z M =>
      have h (ω : Sample) : explore F T (n+1) L ω = z::M ↔
          next F T L ω = some z ∧ explore F T n (L++[z]) ω = M := by
        cases H : next F T L ω with
        | none => simp [explore,H]
        | some a => by_cases ha : a=z <;> simp [explore,H,ha]
      simp only [h]
      exact (measurableSet_eq_fun hm measurable_const).inter (ih _ _)

theorem explore_congr (F : Finset Cell) {T : Finset Cell → Cell → Sample → Prop}
    (hT : ∀ S z, DependsOn (T S z) (S : Set Cell)) (n : ℕ) (L : List Cell) (x y : Sample)
    (h : ∀ i ∈ L++explore F T n L x, x i = y i) :
    explore F T n L x = explore F T n L y := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have hp : next F T L x = next F T L y := next_depends F hT L (fun i hi => h i
      (List.mem_append_left _ (List.mem_toFinset.mp hi)))
    cases H : next F T L x with
    | none => simp [explore,H,←hp]
    | some z =>
      have hy := hp.symm.trans H
      simp only [explore,H,hy,List.cons.injEq,true_and]
      apply ih
      simpa [explore,H,List.append_assoc] using h

theorem prefix_transfer (F : Finset Cell) {T : Finset Cell → Cell → Sample → Prop}
    (hT : ∀ S z, DependsOn (T S z) (S : Set Cell)) (n : ℕ) (L M : List Cell) (z : Cell)
    (x y : Sample) (hp : (M++[z]).IsPrefix (explore F T n L x))
    (h : ∀ i ∈ L++M, x i=y i) : (M++[z]).IsPrefix (explore F T n L y) := by
  induction n generalizing L M with
  | zero => simpa [explore] using hp
  | succ n ih =>
    have hn : next F T L x = next F T L y := next_depends F hT L
      (fun i hi => h i (List.mem_append_left _ (List.mem_toFinset.mp hi)))
    cases H : next F T L x with
    | none => simpa [explore,H,←hn] using hp
    | some a =>
      have hy := hn.symm.trans H
      simp only [explore,H] at hp
      simp only [explore,hy]
      cases M with
      | nil => simpa using hp
      | cons b M =>
        simp only [List.cons_append,List.cons_prefix_cons] at hp ⊢
        obtain ⟨rfl,hpre⟩ := hp
        exact ⟨rfl,ih (L++[b]) M hpre (by simpa [List.append_assoc] using h)⟩

theorem terminal (F : Finset Cell) (T : Finset Cell → Cell → Sample → Prop) (ω : Sample)
    (n : ℕ) (L : List Cell) (hL : L.Nodup) (hF : ∀ z∈L, z∈F) (hn : F.card ≤ L.length+n) :
    let R := L++explore F T n L ω
    R.Nodup ∧ (∀ z∈R, z∈F) ∧ ∀ z∈F, T R.toFinset z ω → z∈R := by
  induction n generalizing L with
  | zero =>
    simp only [explore,List.append_nil,Nat.add_zero] at hn ⊢
    have hsub : L.toFinset ⊆ F := fun z hz => hF z (List.mem_toFinset.mp hz)
    have hcard : F.card ≤ L.toFinset.card := by simpa [List.toFinset_card_of_nodup hL] using hn
    have he := Finset.eq_of_subset_of_card_le hsub hcard
    exact ⟨hL,hF,fun z hz _ => List.mem_toFinset.mp (he ▸ hz)⟩
  | succ n ih =>
    cases H : next F T L ω with
    | none =>
      simp only [explore,H,List.append_nil]
      exact ⟨hL,hF,fun z hz ht => by
        by_contra h
        exact first_none H z (Finset.mem_toList.mpr hz) ⟨h,ht⟩⟩
    | some z =>
      obtain ⟨hzF,hz,hT⟩ := first_some H
      have hzn : (L++[z]).Nodup := List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨hz,hL⟩)
      have hzF' : z∈F := Finset.mem_toList.mp hzF
      have hmem : ∀ a∈L++[z], a∈F := by
        intro a ha
        rcases List.mem_append.mp ha with h|h
        · exact hF a h
        · exact (List.mem_singleton.mp h) ▸ hzF'
      simpa [explore,H,List.append_assoc] using ih (L++[z]) hzn hmem (by simp; omega)

noncomputable def read (F : Finset Cell) (T : Finset Cell → Cell → Sample → Prop) :
    Sample → List Cell := explore F T F.card []

theorem read_terminal (F : Finset Cell) (T : Finset Cell → Cell → Sample → Prop) (ω : Sample) :
    (read F T ω).Nodup ∧ (∀ z∈read F T ω, z∈F) ∧
      ∀ z∈F, T (read F T ω).toFinset z ω → z∈read F T ω := by
  simpa [read] using terminal F T ω F.card [] (by simp) (by simp) (by simp)

theorem read_was_eligible (F : Finset Cell) (T : Finset Cell → Cell → Sample → Prop)
    (ω : Sample) (z : Cell) (hz : z∈read F T ω) : ∃ S, T S z ω := by
  have H (n : ℕ) (L : List Cell) (hx : z∈explore F T n L ω) : ∃ S, T S z ω := by
    induction n generalizing L with
    | zero => simp [explore] at hx
    | succ n ih =>
      cases hn : next F T L ω with
      | none => simp [explore,hn] at hx
      | some a =>
        simp only [explore,hn,List.mem_cons] at hx
        rcases hx with rfl|hh
        · exact ⟨_,(first_some hn).2.2⟩
        · exact ih _ hh
  exact H _ _ hz

theorem query_measurable (F : Finset Cell) {T : Finset Cell → Cell → Sample → Prop}
    (hT : ∀ S z, MeasurableSet {ω | T S z ω}) (L : List Cell) (z : Cell) :
    MeasurableSet (Sprinkling.queryPrefix (read F T) L z) := by
  have he : Sprinkling.queryPrefix (read F T) L z =
      ⋃ M : List Cell, {ω | read F T ω=M} ∩ {ω : Sample | (L++[z]).IsPrefix M} := by
    ext x
    refine ⟨fun h => Set.mem_iUnion.mpr ⟨_,rfl,h⟩,?_⟩
    intro h
    obtain ⟨M,hp,hq⟩ := Set.mem_iUnion.mp h
    change read F T x=M at hp
    change (L++[z]).IsPrefix (read F T x)
    rw [hp]
    exact hq
  rw [he]
  exact .iUnion fun M => (measurableSet_explore_eq F hT _ _ M).inter (MeasurableSet.const _)

theorem query_depends (F : Finset Cell) {T : Finset Cell → Cell → Sample → Prop}
    (hT : ∀ S z, DependsOn (T S z) (S : Set Cell)) (L : List Cell) (z : Cell) :
    DependsOn (fun ω => ω∈Sprinkling.queryPrefix (read F T) L z) (L.toFinset : Set Cell) := by
  intro x y h
  exact propext ⟨fun hx => prefix_transfer F hT _ [] L z x y hx
    (fun i hi => h i (List.mem_toFinset.mpr (by simpa using hi))),
    fun hy => prefix_transfer F hT _ [] L z y x hy
    (fun i hi => (h i (List.mem_toFinset.mpr (by simpa using hi))).symm)⟩

theorem leaf_measurable (F : Finset Cell) {T : Finset Cell → Cell → Sample → Prop}
    (hT : ∀ S z, MeasurableSet {ω | T S z ω}) {E : Set Sample} (hE : MeasurableSet E) (L : List Cell) :
    MeasurableSet (Sprinkling.successfulLeaf (read F T) E L) :=
  (measurableSet_explore_eq F hT F.card [] L).inter hE

theorem leaf_depends (F : Finset Cell) {T : Finset Cell → Cell → Sample → Prop}
    (hT : ∀ S z, DependsOn (T S z) (S : Set Cell)) (E : Set Sample) (G : Finset Cell → Sample → Prop)
    (hG : ∀ S, DependsOn (G S) (S : Set Cell)) (hdec : ∀ ω, ω∈E ↔ G (read F T ω).toFinset ω)
    (L : List Cell) : DependsOn (fun ω => ω∈Sprinkling.successfulLeaf (read F T) E L)
      (L.toFinset : Set Cell) := by
  intro x y h
  have transfer (a b : Sample) (hh : ∀ i∈L, a i=b i)
      (ha : a∈Sprinkling.successfulLeaf (read F T) E L) :
      b∈Sprinkling.successfulLeaf (read F T) E L := by
    obtain ⟨hL,ha⟩ := ha
    have hL' : explore F T F.card [] a = L := hL
    have He : read F T a = read F T b := explore_congr F hT _ [] a b (by simpa only [List.nil_append,hL'] using hh)
    have hbL := He.symm.trans hL
    refine ⟨hbL,(hdec b).mpr ?_⟩
    have hg : G L.toFinset a := hL ▸ (hdec a).mp ha
    rw [hbL,← hG L.toFinset (fun i hi => hh i (List.mem_toFinset.mp hi))]
    exact hg
  exact propext ⟨transfer x y (fun i hi => h i (List.mem_toFinset.mpr hi)),
    transfer y x (fun i hi => (h i (List.mem_toFinset.mpr hi)).symm)⟩

end OMA.S_mo_128912.CellSearch
end

/- Module ShellSearch -/
section
namespace OMA.S_mo_128912.Sprinkling

open MeasureTheory ProbabilityTheory Set Metric

open scoped ENNReal NNReal

def clip (S : Finset Cell) (ω : Sample) : Sample := fun z => if z∈S then ω z else (0,fun _ => 0)

def known (S : Finset Cell) (ω : Sample) : Set Plane := sites (clip S ω)

theorem measurable_clip (S : Finset Cell) : Measurable (clip S) := by
  apply measurable_pi_lambda
  intro z
  by_cases hz : z∈S
  · simp only [clip,if_pos hz]
    exact measurable_pi_apply _
  · simp only [clip,if_neg hz]
    exact measurable_const

theorem known_iff (S : Finset Cell) (ω : Sample) (x : Plane) :
    x∈known S ω ↔ ∃ z∈S, ∃ j<(ω z).1, x=position z ((ω z).2 j) := by
  constructor
  · rintro ⟨z,j,hj,hx⟩
    by_cases hz : z∈S
    · exact ⟨z,hz,j,by simpa [clip,hz] using hj,by simpa [clip,hz] using hx⟩
    · simp [clip,hz] at hj
  · rintro ⟨z,hz,j,hj,hx⟩
    exact ⟨z,j,by simpa [clip,hz] using hj,by simpa [clip,hz] using hx⟩

theorem known_subset_sites (S : Finset Cell) (ω : Sample) : known S ω ⊆ sites ω := by
  intro x hx
  obtain ⟨z,_,j,hj,hx⟩ := (known_iff _ _ _).mp hx
  exact ⟨z,j,hj,hx⟩

def eligible (k : ℝ) (S : Finset Cell) (z : Cell) (ω : Sample) : Prop :=
  |dist 0 (cellCenter z)-k| ≤ 2 ∨
    ∃ a∈S, z∈PoissonPaths.steps a ∧ shellContact a k 1 (known S ω)

theorem measurableSet_eligible (k : ℝ) (S : Finset Cell) (z : Cell) :
    MeasurableSet {ω | eligible k S z ω} := by
  unfold eligible
  simp only [Set.ofPred_or,Set.ofPred_exists,Set.ofPred_and]
  refine (MeasurableSet.const _).union (.iUnion fun a => ?_)
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    ((measurableSet_shellContact a k 1).preimage (measurable_clip S)))

theorem eligible_depends (k : ℝ) (S : Finset Cell) (z : Cell) :
    DependsOn (eligible k S z) (S : Set Cell) := by
  intro x y h
  have he : clip S x = clip S y := by
    funext i
    by_cases hi : i∈S
    · simp [clip,hi,h i hi]
    · simp [clip,hi]
  unfold eligible known
  rw [he]

private theorem shell_vertex_read (k : ℝ) (F S : Finset Cell) (ω : Sample)
    (hstable : ∀ z∈F, eligible k S z ω → z∈S) {x : known F ω} (hs : |dist 0 x.val-k| ≤ 1) :
    x.val ∈ known S ω := by
  obtain ⟨z,hz,j,hj,hx⟩ := (known_iff _ _ _).mp x.property
  have hcell : x.val∈Mecke.cellSquare z := hx ▸ PoissonPaths.position_inCell z _
  have hdist := dist_center_lt_one hcell
  have ht : |dist 0 (cellCenter z)-dist 0 x.val| ≤ dist x.val (cellCenter z) := by
    simpa [dist_comm] using abs_dist_sub_le (cellCenter z) x.val 0
  have hnear := abs_sub_le (dist 0 (cellCenter z)) (dist 0 x.val) k
  exact (known_iff _ _ _).mpr ⟨z,hstable _ hz (Or.inl (by linarith)),j,hj,hx⟩

private theorem close_step (k : ℝ) (F S : Finset Cell) (ω : Sample)
    (hstable : ∀ z∈F, eligible k S z ω → z∈S) (c : known S ω) (hc : |dist 0 c.val-k|≤1)
    {u v : known F ω} (hadj : (pointGraph (known F ω)).Adj u v)
    (hu : ∃ a : known S ω, a.val=u.val ∧ (pointGraph (known S ω)).Reachable c a) :
    ∃ a : known S ω, a.val=v.val ∧ (pointGraph (known S ω)).Reachable c a := by
  obtain ⟨a,ha,hca⟩ := hu
  obtain ⟨i,hi,j,hj,hpi⟩ := (known_iff _ _ _).mp a.property
  obtain ⟨b,hb,t,ht,hpb⟩ := (known_iff _ _ _).mp v.property
  have hci : a.val ∈ Mecke.cellSquare i := hpi ▸ PoissonPaths.position_inCell i _
  have hcb : v.val ∈ Mecke.cellSquare b := hpb ▸ PoissonPaths.position_inCell b _
  have hd : dist a.val v.val < 1 := ha ▸ hadj.2
  have he : eligible k S b ω := Or.inr ⟨i,hi,PoissonPaths.cell_step_of_dist hci hcb hd,a,c,hci,hc,hca.symm⟩
  let v' : known S ω := ⟨v.val,(known_iff _ _ _).mpr ⟨b,hstable b hb he,t,ht,hpb⟩⟩
  have he' : (pointGraph (known S ω)).Adj a v' := by
    exact ⟨fun H => hadj.1 (Subtype.ext (ha.symm.trans (congrArg (fun q : known S ω => q.val) H))),hd⟩
  exact ⟨v',rfl,hca.trans he'.reachable⟩

private theorem close_walk (k : ℝ) (F S : Finset Cell) (ω : Sample)
    (hstable : ∀ z∈F, eligible k S z ω → z∈S) (c : known S ω) (hc : |dist 0 c.val-k|≤1)
    {u v : known F ω} (w : (pointGraph (known F ω)).Walk u v)
    (hu : ∃ a : known S ω, a.val=u.val ∧ (pointGraph (known S ω)).Reachable c a) :
    ∃ a : known S ω, a.val=v.val ∧ (pointGraph (known S ω)).Reachable c a := by
  induction w with
  | nil => exact hu
  | cons h w ih => exact ih (close_step k F S ω hstable c hc h hu)

private theorem walk_meets_shell {s : Set Plane} {x y : s} (w : (pointGraph s).Walk x y) (k : ℝ)
    (hx : dist 0 x.val ≤ k) (hy : k ≤ dist 0 y.val) : ∃ c∈w.support, |dist 0 c.val-k| ≤ 1 := by
  induction w with
  | @nil a => exact ⟨a,by simp,by rw [hx.antisymm hy]; norm_num⟩
  | @cons a b d hab w ih =>
    by_cases h : |dist 0 a.val-k|≤1
    · exact ⟨a,by simp,h⟩
    have hb : dist 0 b.val ≤ k := by
      rw [abs_of_nonpos (sub_nonpos.mpr hx)] at h
      have hd : dist a.val b.val < 1 := hab.2
      linarith [dist_triangle (0:Plane) a.val b.val]
    obtain ⟨c,hc,hk⟩ := ih hb hy
    exact ⟨c,List.mem_cons_of_mem _ hc,hk⟩

theorem oneArm_of_stable {N : ℕ} {k : ℝ} (hk : 1 ≤ k) (hkN : k ≤ (N:ℝ))
    (ω : Sample) (S : Finset Cell)
    (hstable : ∀ z∈Mecke.cellBox (N+1), eligible k S z ω → z∈S) :
    oneArm (N:ℝ) (sites ω) ↔ oneArm (N:ℝ) (known S ω) := by
  let F := Mecke.cellBox (N+1)
  constructor
  · intro h
    have hclip : oneArm (N:ℝ) (known F ω) := by
      have he : oneArm (N:ℝ) (sites ω) = oneArm (N:ℝ) (sites (clip F ω)) :=
        oneArm_dependsOn N (fun i (hi : i∈F) => by simp [clip,hi])
      exact he ▸ h
    obtain ⟨b,hb,x,y,hy,hx,⟨p⟩⟩ := rawAttached_of_oneArm (by linarith : 0<(N:ℝ)) hclip
    have hky : k ≤ dist 0 y.val := hkN.trans (hy ▸ hb)
    obtain ⟨c,hc,hk'⟩ := walk_meets_shell p k (hx.le.trans hk) hky
    let c' : known S ω := ⟨c.val,shell_vertex_read k F S ω hstable hk'⟩
    have hstart : ∃ v : known S ω, v.val=c.val ∧ (pointGraph (known S ω)).Reachable c' v :=
      ⟨c',rfl,SimpleGraph.Reachable.rfl⟩
    obtain ⟨a,ha,hca⟩ := close_walk k F S ω hstable c' hk' (p.takeUntil c hc).reverse hstart
    obtain ⟨d,hd,hcd⟩ := close_walk k F S ω hstable c' hk' (p.dropUntil c hc) hstart
    have had : (pointGraph (known S ω)).Reachable a d := hca.symm.trans hcd
    have has : dist a.val (0:Plane)<1 := by simpa [ha,dist_comm] using hx
    have hds : (N:ℝ) ≤ dist 0 d.val := by simpa [hd,hy] using hb
    simpa using oneArm_of_attachment 0 has hds had
  · exact oneArm_mono _ (known_subset_sites S ω)

end OMA.S_mo_128912.Sprinkling
end

/- Module ShellReveal -/
section
namespace OMA.S_mo_128912.Sprinkling

open MeasureTheory ProbabilityTheory Set Metric

open scoped ENNReal NNReal

noncomputable def shellRead (N : ℕ) (k : ℝ) : Sample → List Cell :=
  CellSearch.read (Mecke.cellBox (N+1)) (eligible k)

theorem shell_osss (l : ℝ≥0) (N : ℕ) (k : ℝ) (hk : 1≤k) (hkN : k≤N) :
    processLaw l {ω | oneArm (N:ℝ) (sites ω)} * processLaw l {ω | ¬oneArm (N:ℝ) (sites ω)} ≤
    (2*influenceConstant l) * ∑ z ∈ Mecke.cellBox (N+1),
      processLaw l {ω | z∈shellRead N k ω} * processLaw l (pivotal (oneArm (N:ℝ)) z) := by
  classical
  let F := Mecke.cellBox (N+1)
  have hG (S : Finset Cell) : DependsOn (fun ω => oneArm (N:ℝ) (known S ω)) (S : Set Cell) := by
    intro x y h
    have he : clip S x = clip S y := by
      funext i
      by_cases hi : i∈S
      · simp [clip,hi,h i hi]
      · simp [clip,hi]
    exact congrArg (fun u => oneArm (N:ℝ) (sites u)) he
  have hdec (ω : Sample) : oneArm (N:ℝ) (sites ω) ↔ oneArm (N:ℝ) (known (shellRead N k ω).toFinset ω) :=
    oneArm_of_stable hk hkN ω _ (fun z hz he => List.mem_toFinset.mpr
      ((CellSearch.read_terminal F (eligible k) ω).2.2 z hz he))
  have h := osss_add_one l _ (measurableSet_oneArm _) (fun _ _ H => oneArm_mono _ H)
    (shellRead N k) (fun ω => (CellSearch.read_terminal F (eligible k) ω).1)
    (CellSearch.leaf_measurable F (measurableSet_eligible k) (measurableSet_oneArm _))
    (CellSearch.leaf_depends F (eligible_depends k) _ _ hG hdec)
    (CellSearch.query_measurable F (measurableSet_eligible k))
    (CellSearch.query_depends F (eligible_depends k))
  apply h.trans_eq
  congr 1
  apply tsum_eq_sum
  intro z hz
  have he : {ω : Sample | z∈shellRead N k ω} = ∅ := eq_empty_iff_forall_notMem.mpr
    (fun ω hω => hz ((CellSearch.read_terminal F (eligible k) ω).2.1 z hω))
  simp [he]

theorem step_reverse {a z : Cell} (h : z∈PoissonPaths.steps a) : a∈PoissonPaths.steps z := by
  simp only [PoissonPaths.steps,Finset.mem_product,Finset.mem_Icc] at *
  omega

theorem dist_center_step_le_two {a z : Cell} (h : a∈PoissonPaths.steps z) :
    dist (cellCenter z) (cellCenter a) ≤ 2 := by
  simp only [PoissonPaths.steps,Finset.mem_product,Finset.mem_Icc] at h
  obtain ⟨⟨hx,hx'⟩,hy,hy'⟩ := h
  have x0 : (z.1:ℝ)-1 ≤ a.1 := by exact_mod_cast hx
  have x1 : (a.1:ℝ) ≤ z.1+1 := by exact_mod_cast hx'
  have y0 : (z.2:ℝ)-1 ≤ a.2 := by exact_mod_cast hy
  have y1 : (a.2:ℝ) ≤ z.2+1 := by exact_mod_cast hy'
  have h0 : |((z.1:ℝ)+1/2)-((a.1:ℝ)+1/2)| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have h1 : |((z.2:ℝ)+1/2)-((a.2:ℝ)+1/2)| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have he : dist (cellCenter z) (cellCenter a)^2 =
      |((z.1:ℝ)+1/2)-((a.1:ℝ)+1/2)|^2+|((z.2:ℝ)+1/2)-((a.2:ℝ)+1/2)|^2 := by
    simp [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two,Real.dist_eq,cellCenter]
  nlinarith [pow_le_pow_left₀ (abs_nonneg _) h0 2, pow_le_pow_left₀ (abs_nonneg _) h1 2,
    dist_nonneg (x := cellCenter z) (y := cellCenter a)]

theorem oneArm_nonpositive {r : ℝ} (hr : r≤0) (s : Set Plane) : oneArm r s := by
  refine ⟨0,by simpa using hr,?_⟩
  have hz : (0:Plane)∈vertices s := Set.mem_insert _ _
  simp [hops,hz]

theorem armAntitone (l : ℝ≥0) {s t : ℝ} (h : s≤t) :
    processLaw l {ω | oneArm t (sites ω)} ≤ processLaw l {ω | oneArm s (sites ω)} :=
  measure_mono (fun _ ⟨x,hx,hc⟩ => ⟨x,h.trans hx,hc⟩)

theorem arm_nonpositive_prob (l : ℝ≥0) {r : ℝ} (h : r≤0) :
    processLaw l {ω | oneArm r (sites ω)} = 1 := by
  have e : {ω : Sample | oneArm r (sites ω)} = univ := eq_univ_of_forall (fun ω => oneArm_nonpositive h _)
  rw [e,measure_univ]

theorem shellRead_probability_le (l : ℝ≥0) (N : ℕ) (k : ℝ) (z : Cell) :
    processLaw l {ω | z∈shellRead N k ω} ≤
      9*processLaw l {ω | oneArm (|dist 0 (cellCenter z)-k|-3) (sites ω)} := by
  classical
  by_cases hn : |dist 0 (cellCenter z)-k| ≤ 2
  · rw [arm_nonpositive_prob l (by linarith)]
    simpa only [mul_one] using (prob_le_one (μ := processLaw l)).trans (show (1:ℝ≥0∞)≤9 by norm_num)
  let A (a : Cell) := {ω : Sample | shellContact a k 1 (sites ω)}
  have hsub : {ω : Sample | z∈shellRead N k ω} ⊆ ⋃ a∈PoissonPaths.steps z, A a := by
    intro ω hω
    obtain ⟨S,hh⟩ := CellSearch.read_was_eligible (Mecke.cellBox (N+1)) (eligible k) ω z hω
    obtain ⟨a,ha,hz,hc⟩ := hh.resolve_left hn
    exact mem_iUnion₂.mpr ⟨a,step_reverse hz,shellContact_mono (known_subset_sites S ω) a k 1 hc⟩
  calc
    _ ≤ processLaw l (⋃ a∈PoissonPaths.steps z, A a) := measure_mono hsub
    _ ≤ ∑ a ∈ PoissonPaths.steps z, processLaw l (A a) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _a ∈ PoissonPaths.steps z, processLaw l {ω | oneArm (|dist 0 (cellCenter z)-k|-3) (sites ω)} := by
      apply Finset.sum_le_sum
      intro a ha
      apply (measure_shellContact_le l a k 1).trans
      apply armAntitone
      have hx : |dist 0 (cellCenter z)-dist 0 (cellCenter a)|≤dist (cellCenter z) (cellCenter a) := by
        simpa only [dist_comm 0 (cellCenter z),dist_comm 0 (cellCenter a)] using
          abs_dist_sub_le (cellCenter z) (cellCenter a) 0
      linarith [abs_sub_le (dist 0 (cellCenter z)) (dist 0 (cellCenter a)) k,
        dist_center_step_le_two ha]
    _ = _ := by simp [nsmul_eq_mul]

end OMA.S_mo_128912.Sprinkling
end

/- Module AveragedArm -/
section
namespace OMA.S_mo_128912.Sprinkling

open MeasureTheory ProbabilityTheory Set

open scoped ENNReal NNReal

private def radiusIndex (m k : ℕ) := (m-k+(k-m))-4

private theorem index_mass (N m j : ℕ) :
    ((Finset.range N).filter (fun i => radiusIndex m (i+1)=j)).card ≤ 10 := by
  let left := (Finset.range 5).image (fun t : ℕ => (m-(j+t))-1)
  let right := (Finset.range 5).image (fun t : ℕ => (m+(j+t))-1)
  have h : (Finset.range N).filter (fun i => radiusIndex m (i+1)=j) ⊆ left ∪ right := by
    intro i hi
    have hj := (Finset.mem_filter.mp hi).2
    unfold radiusIndex at hj
    let t := (m-(i+1)+(i+1-m))-j
    have ht : t∈Finset.range 5 := Finset.mem_range.mpr (by dsimp [t]; omega)
    by_cases hh : i+1 ≤ m
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t,ht,by dsimp [t]; omega⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t,ht,by dsimp [t]; omega⟩)
  have hl : left.card ≤ 5 := (Finset.card_image_le).trans_eq (Finset.card_range _)
  have hr : right.card ≤ 5 := (Finset.card_image_le).trans_eq (Finset.card_range _)
  exact (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans (by omega))

private theorem index_lower (N k : ℕ) (hk : k≤N) (d : ℝ) (hd : 0≤d)
    (hp : 0<radiusIndex (min ⌊d⌋₊ N) k) :
    (radiusIndex (min ⌊d⌋₊ N) k : ℝ) ≤ |d-(k:ℝ)|-3 := by
  let m := min ⌊d⌋₊ N
  have hm : (m:ℝ)≤d := (by exact_mod_cast min_le_left ⌊d⌋₊ N : (m:ℝ)≤(⌊d⌋₊:ℝ)).trans (Nat.floor_le hd)
  have hb := Nat.lt_floor_add_one d
  change 0 < (m-k+(k-m))-4 at hp
  change (((m-k+(k-m))-4:ℕ):ℝ) ≤ _
  by_cases he : k≤ m
  · have h1 : (k:ℝ)≤ m := by exact_mod_cast he
    have h4 : 4≤ m-k := by omega
    rw [Nat.sub_eq_zero_of_le he,add_zero,Nat.cast_sub h4,Nat.cast_sub he,abs_of_nonneg (by linarith)]
    norm_num
    linarith
  · have he' : m≤k := by omega
    have h4 : 4≤k-m := by omega
    have hmn : m<N := by omega
    have hfloor : m=⌊d⌋₊ := by dsimp [m] at *; omega
    have hb' : d<(m:ℝ)+1 := by simpa only [hfloor] using hb
    rw [Nat.sub_eq_zero_of_le he',zero_add,Nat.cast_sub h4,Nat.cast_sub he']
    norm_num
    linarith [neg_abs_le (d-(k:ℝ))]

theorem sum_shell_probabilities (l : ℝ≥0) (N : ℕ) (d : ℝ) (hd : 0≤d) :
    (∑ i ∈ Finset.range N, processLaw l {ω | oneArm (|d-((i:ℝ)+1)|-3) (sites ω)}) ≤
      10*∑ j ∈ Finset.range (N+1), processLaw l {ω | oneArm (j:ℝ) (sites ω)} := by
  classical
  let m := min ⌊d⌋₊ N
  let g (i : ℕ) := radiusIndex m (i+1)
  let f (j : ℕ) := processLaw l {ω | oneArm (j:ℝ) (sites ω)}
  have hm : m≤N := min_le_right _ _
  have hg (i : ℕ) (hi : i∈Finset.range N) : g i ∈ Finset.range (N+1) := by
    have hi' := Finset.mem_range.mp hi
    apply Finset.mem_range.mpr
    dsimp [g,radiusIndex]
    omega
  calc
    _ ≤ ∑ i ∈ Finset.range N, f (g i) := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases he : g i=0
      · rw [he]
        simp only [f,Nat.cast_zero,arm_nonpositive_prob l (le_refl (0:ℝ))]
        exact prob_le_one
      · apply armAntitone
        have hh := index_lower N (i+1) (Finset.mem_range.mp hi) d hd (Nat.pos_of_ne_zero he)
        simpa [m,g] using hh
    _ = ∑ j ∈ Finset.range (N+1), ∑ _i ∈ (Finset.range N).filter (fun i => g i=j), f j :=
      (Finset.sum_fiberwise_of_maps_to' hg f).symm
    _ ≤ ∑ j ∈ Finset.range (N+1), 10*f j := by
      apply Finset.sum_le_sum
      intro j hj
      rw [Finset.sum_const,nsmul_eq_mul]
      gcongr
      exact_mod_cast index_mass N m j
    _ = _ := (Finset.mul_sum _ _ _).symm

theorem averaged_shell_revealment (l : ℝ≥0) (N : ℕ) (z : Cell) :
    (∑ i ∈ Finset.range N, processLaw l {ω | z∈shellRead N ((i:ℝ)+1) ω}) ≤
      90 * ∑ j ∈ Finset.range (N+1), processLaw l {ω | oneArm (j:ℝ) (sites ω)} := by
  calc
    _ ≤ ∑ i ∈ Finset.range N, 9*processLaw l {ω | oneArm (|dist 0 (cellCenter z)-((i:ℝ)+1)|-3) (sites ω)} :=
      Finset.sum_le_sum (fun i _ => shellRead_probability_le l N _ z)
    _ = _ := (Finset.mul_sum _ _ _).symm
    _ ≤ 9*(10*∑ j ∈ Finset.range (N+1), processLaw l {ω | oneArm (j:ℝ) (sites ω)}) :=
      by gcongr; exact sum_shell_probabilities l N _ dist_nonneg
    _ = _ := by rw [←mul_assoc]; norm_num

end OMA.S_mo_128912.Sprinkling
end

/- Module SharpnessDifferential -/
section
namespace OMA.S_mo_128912.Sprinkling

open MeasureTheory ProbabilityTheory Set

open scoped ENNReal NNReal

noncomputable def armProbability (l : ℝ≥0) (N : ℕ) : ℝ :=
  (processLaw l).real {ω | oneArm (N:ℝ) (sites ω)}

noncomputable def armPivotalSum (l : ℝ≥0) (N : ℕ) : ℝ :=
  ∑ z ∈ Mecke.cellBox (N+1), (processLaw l).real (pivotal (oneArm (N:ℝ)) z)

theorem averaged_osss (l : ℝ≥0) (N : ℕ) :
    (N:ℝ≥0∞) * (processLaw l {ω | oneArm (N:ℝ) (sites ω)} *
      processLaw l {ω | ¬oneArm (N:ℝ) (sites ω)}) ≤
    (180*influenceConstant l) * (∑ j ∈ Finset.range (N+1), processLaw l {ω | oneArm (j:ℝ) (sites ω)}) *
      ∑ z ∈ Mecke.cellBox (N+1), processLaw l (pivotal (oneArm (N:ℝ)) z) := by
  classical
  let F := Mecke.cellBox (N+1)
  let p (z : Cell) := processLaw l (pivotal (oneArm (N:ℝ)) z)
  let q (z : Cell) (i : ℕ) := processLaw l {ω | z∈shellRead N ((i:ℝ)+1) ω}
  let V := processLaw l {ω | oneArm (N:ℝ) (sites ω)} * processLaw l {ω | ¬oneArm (N:ℝ) (sites ω)}
  let A := ∑ j ∈ Finset.range (N+1), processLaw l {ω | oneArm (j:ℝ) (sites ω)}
  change (N:ℝ≥0∞)*V ≤ (180*influenceConstant l)*A*∑ z∈F,p z
  calc
    _ = ∑ _i ∈ Finset.range N, V := by simp [nsmul_eq_mul]
    _ ≤ ∑ i ∈ Finset.range N, (2*influenceConstant l)*∑ z ∈ F, q z i*p z := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i+1≤N := Finset.mem_range.mp hi
      exact shell_osss l N ((i:ℝ)+1) (by linarith [Nat.cast_nonneg (α:=ℝ) i]) (by exact_mod_cast hi')
    _ = (2*influenceConstant l)*∑ z ∈ F, (∑ i ∈ Finset.range N, q z i)*p z := by
      rw [←Finset.mul_sum,Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro z hz
      simp only [Finset.sum_mul,Finset.mul_sum]
    _ ≤ (2*influenceConstant l)*∑ z ∈ F, (90*A)*p z := by
      gcongr with z
      exact averaged_shell_revealment l N z
    _ = _ := by rw [←Finset.mul_sum]; ring

theorem oneArm_void (l : ℝ≥0) (N : ℕ) (hN : 0<N) :
    Real.exp (-16*(l:ℝ)) ≤ (processLaw l).real {ω | ¬oneArm (N:ℝ) (sites ω)} := by
  let F := Mecke.cellBox 1
  have h : {ω : Sample | ∀ z ∈ F, (ω z).1=0} ⊆ {ω | ¬oneArm (N:ℝ) (sites ω)} := by
    intro ω hω ha
    obtain ⟨b,hb,x,y,hy,hx,hc⟩ := rawAttached_of_oneArm (by exact_mod_cast hN : 0<(N:ℝ)) ha
    obtain ⟨z,j,hj,hpos⟩ := x.property
    have hp : dist (0:Plane) (position z ((ω z).2 j)) ≤ 1 := hpos ▸ hx.le
    have hz : z∈F := Mecke.cellBox_of_near 1 z ((ω z).2 j) (by simpa only [Nat.cast_one] using hp)
    rw [hω z hz] at hj
    omega
  have H := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (μ := processLaw l) h)
  rw [PoissonPaths.empty_cells_probability,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity)] at H
  change _ ≤ (processLaw l {ω | ¬oneArm (N:ℝ) (sites ω)}).toReal
  convert H using 1
  rw [←Real.exp_nat_mul]
  norm_num [F]

theorem armPivotalSum_nonneg (l : ℝ≥0) (N : ℕ) : 0 ≤ armPivotalSum l N :=
  Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)

theorem poisson_arm_sharpness_ineq (l b : ℝ≥0) (hlb : l≤b) (N : ℕ) (hN : 0<N) :
    (N:ℝ)*armProbability l N ≤ (180*(b:ℝ)*Real.exp (17*(b:ℝ))) *
      (∑ j ∈ Finset.range (N+1), armProbability l j) * armPivotalSum l N := by
  let A := ∑ j ∈ Finset.range (N+1), armProbability l j
  let D := armPivotalSum l N
  let V := (processLaw l).real {ω | ¬oneArm (N:ℝ) (sites ω)}
  have hA : 0≤A := Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)
  have hD : 0≤D := armPivotalSum_nonneg _ _
  have hP : 0≤armProbability l N := ENNReal.toReal_nonneg
  have h := averaged_osss l N
  have hfin : ∀ (t : ℕ), (∑ j ∈ Finset.range t, processLaw l {ω | oneArm (j:ℝ) (sites ω)})≠⊤ :=
    fun _ => ENNReal.sum_ne_top.mpr (fun _ _ => measure_ne_top _ _)
  have hfin' : (∑ z ∈ Mecke.cellBox (N+1), processLaw l (pivotal (oneArm (N:ℝ)) z))≠⊤ :=
    ENNReal.sum_ne_top.mpr (fun _ _ => measure_ne_top _ _)
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) (hfin _)) hfin') h
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofNat,
    ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _),influenceConstant,
    ENNReal.toReal_ofReal (by positivity : 0≤(l:ℝ)*Real.exp l)] at hr
  change (N:ℝ)*(armProbability l N*V) ≤ (180*((l:ℝ)*Real.exp l))*A*D at hr
  have hv : Real.exp (-16*(l:ℝ)) ≤ V := oneArm_void _ _ hN
  have e : Real.exp (16*(l:ℝ))*Real.exp (-16*(l:ℝ))=1 := by rw [←Real.exp_add]; ring_nf; simp
  have hbase : (N:ℝ)*armProbability l N ≤ Real.exp (16*(l:ℝ))*((180*((l:ℝ)*Real.exp l))*A*D) := by
    calc
      _ = Real.exp (16*(l:ℝ))*((N:ℝ)*(armProbability l N*Real.exp (-16*(l:ℝ)))) := by
        linear_combination -(N:ℝ)*armProbability l N * e
      _ ≤ Real.exp (16*(l:ℝ))*((N:ℝ)*(armProbability l N*V)) := by gcongr
      _ ≤ _ := by gcongr
  have hlb' : (l:ℝ)≤b := hlb
  have he : Real.exp (16*(l:ℝ))*Real.exp l = Real.exp (17*(l:ℝ)) := by
    rw [←Real.exp_add]; congr 1; ring
  calc
    _ ≤ _ := hbase
    _ = (180*(l:ℝ)*Real.exp (17*(l:ℝ)))*A*D := by rw [←he]; ring
    _ ≤ _ := by gcongr

end OMA.S_mo_128912.Sprinkling
end

/- Module IntensityContinuity -/
section
namespace OMA.S_mo_128912.Sprinkling

open MeasureTheory ProbabilityTheory Set Filter

open scoped ENNReal NNReal Topology

theorem finite_event_increment (l t : ℝ≥0) (S : Finset Cell) (E : Set Sample)
    (hm : MeasurableSet E) (hd : DependsOn (fun ω : Sample => ω∈E) (S : Set Cell)) :
    |(processLaw (l+t)).real E - (processLaw l).real E| ≤ (S.card:ℝ)*(t:ℝ) := by
  classical
  let U := ⋃ z∈S, {k : Counts | 1≤k z}
  let V := (univ : Set Sample) ×ˢ U
  let P := (processLaw l).prod (countLaw t)
  let A : Set (Sample × Counts) := Prod.fst ⁻¹' E
  let B := (fun p : Sample × Counts => raise p.1 p.2) ⁻¹' E
  have hU : countLaw t U ≤ (S.card:ℝ≥0∞)*(t:ℝ≥0∞) := by
    calc
      _ ≤ ∑ z ∈ S, countLaw t {k : Counts | 1≤k z} := measure_biUnion_finset_le _ _
      _ ≤ ∑ _z ∈ S, (t:ℝ≥0∞) := by
        apply Finset.sum_le_sum
        intro z hz
        have hp := measurePreserving_eval_infinitePi (fun _ : Cell => poissonMeasure t) z
        change countLaw t ((fun k : Counts => k z) ⁻¹' Ici 1) ≤ _
        rw [hp.measure_preimage measurableSet_Ici.nullMeasurableSet]
        simpa using PoissonPaths.poisson_tail_le t 1
      _ = _ := by simp [nsmul_eq_mul]
  have hV : P V ≤ (S.card:ℝ≥0∞)*(t:ℝ≥0∞) := by simpa [P,V,Measure.prod_prod] using hU
  have hcases (p : Sample×Counts) (hp : p ∉ V) : p∈A ↔ p∈B := by
    have hz (z : Cell) (h : z∈S) : p.2 z=0 := by
      by_contra he
      exact hp ⟨mem_univ _,mem_iUnion₂.mpr ⟨z,h,Nat.pos_of_ne_zero he⟩⟩
    exact Eq.to_iff (hd (x := p.1) (y := raise p.1 p.2) (fun i hi => by simp [raise,raiseCell,hz i hi]))
  have hA : P A = processLaw l E := (measurePreserving_fst (μ := processLaw l) (ν := countLaw t)).measure_preimage hm.nullMeasurableSet
  have hB : P B = processLaw (l+t) E := (raise_preserving l t).measure_preimage hm.nullMeasurableSet
  have bridge (X Y : Set (Sample×Counts)) (h : X ⊆ Y∪V) :
      (P X).toReal ≤ (P Y).toReal + (S.card:ℝ)*(t:ℝ) := by
    have hu := (measure_mono (μ := P) h).trans ((measure_union_le Y V).trans (add_le_add_right hV _))
    have hfin : (S.card:ℝ≥0∞)*(t:ℝ≥0∞)≠⊤ := ENNReal.mul_ne_top (by simp) ENNReal.coe_ne_top
    have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,hfin⟩) hu
    simpa only [ENNReal.toReal_add (measure_ne_top P Y) hfin,
      ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.coe_toReal] using ht
  have h1 := bridge A B (fun p hp => by by_cases H : p∈V; exact Or.inr H; exact Or.inl ((hcases p H).mp hp))
  have h2 := bridge B A (fun p hp => by by_cases H : p∈V; exact Or.inr H; exact Or.inl ((hcases p H).mpr hp))
  rw [hA,hB] at h1 h2
  change |(processLaw (l+t) E).toReal-(processLaw l E).toReal| ≤ _
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem finite_event_lipschitz (S : Finset Cell) (E : Set Sample) (hm : MeasurableSet E)
    (hd : DependsOn (fun ω : Sample => ω∈E) (S : Set Cell)) :
    LipschitzWith (S.card:ℝ≥0) (fun l : ℝ≥0 => (processLaw l).real E) := by
  apply LipschitzWith.of_dist_le_mul
  have bound (a b : ℝ≥0) (h : a≤b) :
      dist ((processLaw b).real E) ((processLaw a).real E) ≤ (S.card:ℝ)*dist b a := by
    have ht := finite_event_increment a (b-a) S E hm hd
    rw [add_tsub_cancel_of_le h,NNReal.coe_sub h] at ht
    simpa only [Real.dist_eq,NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr (show (a:ℝ)≤b from h))] using ht
  intro a b
  rcases le_total b a with h|h
  · exact bound _ _ h
  · rw [dist_comm ((processLaw a).real E),dist_comm a b]
    exact bound _ _ h

theorem pivotal_depends {E : Set Plane → Prop} {S : Finset Cell}
    (hd : DependsOn (fun ω : Sample => E (sites ω)) (S : Set Cell)) (z : Cell) :
    DependsOn (fun ω : Sample => ω∈pivotal E z) (S : Set Cell) := by
  intro x y h
  have hr : E (sites (raiseOne z x)) = E (sites (raiseOne z y)) := by
    apply hd
    intro i hi
    by_cases hz : i=z
    · subst i
      simp [raiseOne,h z hi]
    · simp [raiseOne,Function.update_of_ne hz,h i hi]
  have hn : E (sites x) = E (sites y) := hd h
  change (E (sites (raiseOne z x)) ∧ ¬E (sites x)) = (E (sites (raiseOne z y)) ∧ ¬E (sites y))
  rw [hr,hn]

theorem continuous_armPivotalSum (N : ℕ) : Continuous (fun l : ℝ≥0 => armPivotalSum l N) := by
  apply continuous_finsetSum
  intro z hz
  exact (finite_event_lipschitz _ _ (measurableSet_pivotal (measurableSet_oneArm _) z)
    (pivotal_depends (oneArm_dependsOn N) z)).continuous

end OMA.S_mo_128912.Sprinkling
end

/- Module VacantBarrier -/
section
namespace OMA.S_mo_128912.Geometry

open Set Metric MeasureTheory ProbabilityTheory Filter

open scoped NNReal ENNReal Topology

theorem not_percolation_of_vacant_square {ω : Sample} {r : ℝ} (hr : 1 ≤ r)
    (h : squareCircuit (closedOccupied (sites ω))ᶜ r) : ω ∉ percolationEvent := by
  obtain ⟨a,γ,hvac,hband,_,hbound⟩ := h
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_ball (0:Plane)).mp hbound
  have hav : openOccupied (vertices (sites ω)) ⊆ (range γ)ᶜ := by
    intro z hz hγ
    obtain ⟨w,hw⟩ := mem_iUnion.mp hz
    rcases w.property with he|hs
    · change dist z (w:Plane) < 1/2 at hw
      rw [he,dist_zero_right] at hw
      have hb : boxRadius z ≤ ‖z‖ :=
        max_le (PiLp.norm_apply_le z 0) (PiLp.norm_apply_le z 1)
      exact (by linarith [(hband z hγ).1] : False)
    · exact hvac hγ (mem_iUnion.mpr ⟨⟨w,hs⟩,ball_subset_closedBall hw⟩)
  change ¬ {x : Plane | hops (sites ω) x ≠ ⊤}.Infinite
  apply Set.Finite.not_infinite
  apply ((finite_sites_inter_closedBall_zero ω R).insert 0).subset
  intro x hx
  change hops (sites ω) x ≠ ⊤ at hx
  have hv : x ∈ vertices (sites ω) := by
    by_contra hn
    exact hx (by simp [hops,hn])
  let u : vertices (sites ω) := ⟨0,mem_insert _ _⟩
  let v : vertices (sites ω) := ⟨x,hv⟩
  have he : (unrootedGilbert (vertices (sites ω))).Reachable u v := by
    have hgraph : unrootedGilbert (vertices (sites ω)) = gilbert (sites ω) := by ext; rfl
    rw [hgraph]
    apply SimpleGraph.edist_ne_top_iff_reachable.mp
    simpa only [hops,dif_pos hv,u,v] using hx
  obtain ⟨δ,hδ⟩ := (joinedIn_openOccupied_of_reachable he).mono hav
  have hpath : range δ ⊆ (range γ)ᶜ := by rintro _ ⟨t,rfl⟩; exact hδ t
  have hcomp := (isPreconnected_range δ.continuous).subset_connectedComponentIn δ.source_mem_range hpath δ.target_mem_range
  rcases hv with h0|hx'
  · exact Or.inl h0
  · exact Or.inr ⟨hx',ball_subset_closedBall (hR hcomp)⟩

theorem not_percolation_of_four_vacant {ω : Sample} {r : ℝ} (hr : 1 ≤ r)
    (h : fourStripCrossings (closedOccupied (sites ω))ᶜ r) : ω ∉ percolationEvent :=
  not_percolation_of_vacant_square hr (four_strip_crossings_square_circuit (by linarith) h)

theorem percolation_zero_of_vacant_seed {lam : ℝ≥0} {r : ℝ} (hr : 32 ≤ r)
    (hb : hardBound lam (fun ω => (closedOccupied (sites ω))ᶜ) r (1/100)) :
    processLaw lam percolationEvent = 0 := by
  let c := (4:ℝ)*(7/50)
  have bound (m : ℕ) : processLaw lam percolationEvent ≤ ENNReal.ofReal (c*(1/2:ℝ)^m) := by
    let s : ℝ := 2*(r+8)*((m:ℝ)+1)
    have hd : 0 < 2*(r+8) := by linarith
    have hm : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
    have hs : r ≤ s := by dsimp [s]; nlinarith [mul_nonneg hd.le hm]
    have he : (m:ℝ) ≤ (s+8)/(2*(r+8)) := (le_div_iff₀ hd).mpr (by dsimp [s]; nlinarith)
    let F (j : Fin 2 × Bool) := {ω : Sample | ¬ rectCross (closedOccupied (sites ω))ᶜ
      (stripLo s j.1 j.2) (stripHi s j.1 j.2) j.1}
    have hF (j : Fin 2 × Bool) : processLaw lam (F j) ≤ ENNReal.ofReal ((7/50)*(1/2:ℝ)^m) := by
      have hh := four_strip_failure_from_seed measurable_rectCross_vacant depends_vacant_crossing hr hb hs
        j.1 (-2*s) (sideLo s j.2)
      rw [show -2*s+4*s=2*s by ring,show sideLo s j.2+s=sideHi s j.2 by cases j.2 <;> dsimp [sideLo,sideHi] <;> ring] at hh
      apply hh.trans
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simpa only [Real.rpow_natCast] using
        Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ)<1/2) (by norm_num) he
    calc
      _ ≤ processLaw lam (⋃ j, F j) := by
        apply measure_mono
        intro ω hω
        by_contra hn
        apply not_percolation_of_four_vacant (r := s) (by linarith) _ hω
        intro i b
        by_contra hf
        exact hn (mem_iUnion.mpr ⟨(i,b),hf⟩)
      _ ≤ ∑ j, processLaw lam (F j) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _ : Fin 2 × Bool, ENNReal.ofReal ((7/50)*(1/2:ℝ)^m) := Finset.sum_le_sum (fun j _ => hF j)
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul]
        norm_num only [Nat.reduceMul,Nat.cast_ofNat]
        rw [← show ENNReal.ofReal 4=(4:ℝ≥0∞) by norm_num,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
        congr 1
        ring
  have hpow : Tendsto (fun m : ℕ => (1/2:ℝ)^m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  apply le_antisymm _ bot_le
  have hlim : Tendsto (fun m : ℕ => ENNReal.ofReal (c*(1/2:ℝ)^m)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto (c*0)).comp (hpow.const_mul c)
  exact ge_of_tendsto' hlim bound

theorem hardBound_vacant_of_origin (lam : ℝ≥0) (r p : ℝ)
    (h : processLaw lam {ω | ¬axisCross (closedOccupied (sites ω))ᶜ 0 0 (3*r) 0 r} ≤ ENNReal.ofReal p) :
    hardBound lam (fun ω => (closedOccupied (sites ω))ᶜ) r p := by
  intro i x y
  have hp := measure_axisCross_shift lam (fun S => (closedOccupied S)ᶜ) measurable_rectCross_vacant
    rigid_vacant i x y (3*r) r
  have h1 : MeasurableSet {ω : Sample | axisCross (closedOccupied (sites ω))ᶜ i x (x+3*r) y (y+r)} :=
    measurable_rectCross_vacant _ _ _
  have h0 : MeasurableSet {ω : Sample | axisCross (closedOccupied (sites ω))ᶜ 0 0 (3*r) 0 r} :=
    measurable_rectCross_vacant _ _ _
  change processLaw lam {ω | axisCross (closedOccupied (sites ω))ᶜ i x (x+3*r) y (y+r)}ᶜ ≤ _
  change processLaw lam {ω | axisCross (closedOccupied (sites ω))ᶜ 0 0 (3*r) 0 r}ᶜ ≤ _ at h
  rw [measure_compl h1 (measure_ne_top _ _),hp]
  rwa [measure_compl h0 (measure_ne_top _ _)] at h

theorem vacant_hard_le_at_threshold {lam : ℝ≥0} (hphase : criticalIntensity ≤ (lam:ℝ≥0∞))
    {r : ℝ} (hr : 32 ≤ r) :
    (processLaw lam).real {ω | axisCross (closedOccupied (sites ω))ᶜ 0 0 (3*r) 0 r} ≤ 99/100 := by
  let E := {ω : Sample | axisCross (closedOccupied (sites ω))ᶜ 0 0 (3*r) 0 r}
  have hm : MeasurableSet E := measurable_rectCross_vacant _ _ _
  have hcont := (Sprinkling.finite_event_lipschitz _ E hm (depends_vacant_crossing _ _ _)).continuous
  by_contra! hbad
  have hev : ∀ᶠ b in 𝓝 lam, (99/100:ℝ) < (processLaw b).real E :=
    continuous_const.continuousAt.eventually_lt hcont.continuousAt hbad
  have right : ∀ᶠ b in 𝓝[>] lam, lam < b := self_mem_nhdsWithin
  obtain ⟨b,hl,hb⟩ := (right.and (hev.filter_mono nhdsWithin_le_nhds)).exists
  have hmiss : processLaw b Eᶜ ≤ ENNReal.ofReal (1/100) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (processLaw b) Eᶜ)]
    apply ENNReal.ofReal_le_ofReal
    rw [← measureReal_def,measureReal_compl hm,probReal_univ]
    linarith
  have hp := Sprinkling.percolation_pos_of_critical_lt (hphase.trans_lt (ENNReal.coe_lt_coe.mpr hl))
  exact hp.ne' (percolation_zero_of_vacant_seed hr (hardBound_vacant_of_origin b r (1/100) hmiss))

end OMA.S_mo_128912.Geometry
end

/- Module SharpDifferential -/
section
namespace OMA.S_mo_128912.SharpCalculus

open Set Filter MeasureTheory

open scoped Topology

def total (u : ℕ → ℝ) (n : ℕ) : ℝ := 1 + ∑ j ∈ Finset.range n, u (j+1)

noncomputable def weighted (u : ℕ → ℝ) (n : ℕ) : ℝ := ∑ j ∈ Finset.range n, u (j+1)/(j+1:ℝ)

private theorem total_succ (u : ℕ → ℝ) (n : ℕ) : total u (n+1) = total u n + u (n+1) := by
  rw [total, Finset.sum_range_succ]; unfold total; ring

private theorem one_le_total {u : ℕ → ℝ} (hu : ∀ j, 0 ≤ u j) (n : ℕ) : 1 ≤ total u n := by
  unfold total
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => hu _))

theorem log_total_le {u : ℕ → ℝ} (hu : ∀ j, u j ∈ Icc (0:ℝ) 1) (n : ℕ) :
    Real.log (total u n) ≤ 2*∑ j ∈ Finset.range n, u (j+1)/total u (j+1) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have hs := one_le_total (fun j => (hu j).1) n
    have hsp : 0 < total u n := by linarith
    have hnp : 0 < total u (n+1) := lt_of_lt_of_le zero_lt_one (one_le_total (fun j => (hu j).1) _)
    have hratio := Real.log_le_sub_one_of_pos (div_pos hnp hsp)
    rw [Real.log_div hnp.ne' hsp.ne'] at hratio
    have he : total u (n+1)/total u n-1 = u (n+1)/total u n := by
      rw [total_succ]; field_simp; ring
    rw [he] at hratio
    have hterm : u (n+1)/total u n ≤ 2*(u (n+1)/total u (n+1)) := by
      rw [← mul_div_assoc,div_le_div_iff₀ hsp hnp,total_succ]
      have hb := (hu (n+1)).2.trans hs
      nlinarith [mul_le_mul_of_nonneg_left hb (hu (n+1)).1]
    rw [Finset.sum_range_succ]
    linarith

structure Bounds (f df : ℕ → ℝ → ℝ) (a b C : ℝ) : Prop where
  c_pos : 0 < C
  unit_range : ∀ n t, t ∈ Icc a b → f n t ∈ Icc (0:ℝ) 1
  mono : ∀ n, MonotoneOn (f n) (Icc a b)
  continuous : ∀ n, ContinuousOn (f n) (Icc a b)
  right_deriv : ∀ n t, t ∈ Ico a b → HasDerivWithinAt (f n) (df n t) (Ici t) t
  differential : ∀ n : ℕ, 0 < n → ∀ t ∈ Ico a b,
    (n:ℝ)*f n t ≤ C * total (fun j => f j t) n * df n t

private theorem harmonic_lower_deriv {f df : ℕ → ℝ → ℝ} {a b C : ℝ} (h : Bounds f df a b C)
    (n : ℕ) {t : ℝ} (ht : t ∈ Ico a b) :
    Real.log (total (fun j => f j t) n) ≤ 2*C*weighted (fun j => df j t) n := by
  have ht' : t ∈ Icc a b := ⟨ht.1,ht.2.le⟩
  have hsum := log_total_le (fun j => h.unit_range j t ht') n
  unfold weighted
  rw [mul_assoc, Finset.mul_sum]
  apply hsum.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro j _
  have hpos := lt_of_lt_of_le zero_lt_one (one_le_total (fun k => (h.unit_range k t ht').1) (j+1))
  rw [← mul_div_assoc,div_le_div_iff₀ hpos (by positivity)]
  have hd := h.differential (j+1) (by omega) t ht
  push_cast at hd
  linarith [hd]

private theorem weighted_deriv {f df : ℕ → ℝ → ℝ} {a b C : ℝ} (h : Bounds f df a b C)
    (n : ℕ) {t : ℝ} (ht : t ∈ Ico a b) :
    HasDerivWithinAt (fun x => weighted (fun j => f j x) n)
      (weighted (fun j => df j t) n) (Ici t) t := by
  unfold weighted
  exact HasDerivWithinAt.fun_sum (fun j _ => (h.right_deriv (j+1) t ht).div_const _)

theorem log_total_integrated {f df : ℕ → ℝ → ℝ} {a b C : ℝ} (h : Bounds f df a b C)
    (n : ℕ) {s : ℝ} (hs : s ∈ Icc a b) :
    (b-s) * Real.log (total (fun j => f j s) n) ≤ 2*C*weighted (fun j => f j b) n := by
  let L := Real.log (total (fun j => f j s) n)
  let W := fun x => weighted (fun j => f j x) n
  let dw := fun x => weighted (fun j => df j x) n
  have hW : ContinuousOn W (Icc s b) := by
    apply continuousOn_finsetSum
    intro j _
    exact ((h.continuous (j+1)).mono (Set.Icc_subset_Icc hs.1 le_rfl)).div_const _
  have hds (x : ℝ) (hx : x ∈ Ico s b) : HasDerivWithinAt W (dw x) (Ici x) x :=
    weighted_deriv h n ⟨hs.1.trans hx.1,hx.2⟩
  have initial : (s-s)*L ≤ 2*C*W s := by
    have hw : 0 ≤ W s := Finset.sum_nonneg (fun j _ => div_nonneg (h.unit_range (j+1) s hs).1 (by positivity))
    rw [sub_self,zero_mul]; exact mul_nonneg (by linarith [h.c_pos]) hw
  have hbnd (x : ℝ) (hx : x ∈ Ico s b) : L ≤ 2*C*dw x := by
    have hx' : x ∈ Icc a b := ⟨hs.1.trans hx.1,hx.2.le⟩
    have hlo : 0 < total (fun j => f j s) n := lt_of_lt_of_le zero_lt_one (one_le_total (fun j => (h.unit_range j s hs).1) n)
    have hle : total (fun j => f j s) n ≤ total (fun j => f j x) n := by
      unfold total
      gcongr with j
      exact h.mono (j+1) hs hx' hx.1
    exact (Real.log_le_log hlo hle).trans (harmonic_lower_deriv h n ⟨hx'.1,hx.2⟩)
  apply image_le_of_deriv_right_le_deriv_boundary (f := fun x : ℝ => (x-s)*L)
    (f' := fun _ => L) (B := fun x => 2*C*W x) (B' := fun x => 2*C*dw x)
    (by fun_prop) (fun x _ => ?_) initial ((continuousOn_const).mul hW)
    (fun x hx => (hds x hx).const_mul _) hbnd (right_mem_Icc.mpr hs.2)
  simpa using (((hasDerivAt_id x).sub_const s).mul_const L).hasDerivWithinAt

end OMA.S_mo_128912.SharpCalculus
end

/- Module SharpDecay -/
section
namespace OMA.S_mo_128912.SharpCalculus

open Set Filter

open scoped Topology

private theorem total_pos {u : ℕ → ℝ} (hu : ∀ j, 0 ≤ u j) (n : ℕ) : 0 < total u n := by
  unfold total
  positivity [Finset.sum_nonneg (fun i (_ : i ∈ Finset.range n) => hu (i+1))]

private theorem weighted_one (n : ℕ) : weighted (fun _ => 1) n = (harmonic n : ℝ) := by
  simp [weighted,harmonic,one_div]

theorem weighted_vanishing {u : ℕ → ℝ} (hu : ∀ n, u n ∈ Icc (0:ℝ) 1)
    (hlim : Tendsto u atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, weighted u n ≤ K + η*(1+Real.log n) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hlim.eventually_lt_const hη)
  refine ⟨N,Nat.cast_nonneg _,fun n => ?_⟩
  have step : ∀ n : ℕ, weighted u n ≤ (min n N : ℕ) + η*weighted (fun _ => 1) n := by
    intro m
    induction m with
    | zero => simp [weighted]
    | succ m ih =>
      have he (v : ℕ → ℝ) : weighted v (m+1) = weighted v m + v (m+1)/(m+1:ℝ) := by
        simp [weighted,Finset.sum_range_succ]
      rw [he,he]
      by_cases hm : m < N
      · rw [min_eq_left (by omega : m+1 ≤ N),Nat.cast_succ]
        rw [min_eq_left hm.le] at ih
        have hp : u (m+1)/(m+1:ℝ) ≤ 1 := by
          apply (div_le_iff₀ (by positivity : 0 < (m+1:ℝ))).mpr
          have hb := (hu (m+1)).2
          linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
        have hx : 0 ≤ η*(1/(m+1:ℝ)) := by positivity
        linarith
      · rw [min_eq_right (by omega : N ≤ m+1)]
        rw [min_eq_right (by omega : N ≤ m)] at ih
        have hx := div_le_div_of_nonneg_right (hN (m+1) (by omega)).le (by positivity : 0 ≤ (m+1:ℝ))
        have eq : η/(m+1:ℝ) = η*(1/(m+1:ℝ)) := by ring
        linarith
  apply (step n).trans
  rw [weighted_one]
  exact add_le_add (by exact_mod_cast min_le_right n N)
    (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n) hη.le)

theorem sqrt_total_of_vanishing {f df : ℕ → ℝ → ℝ} {a b C s : ℝ}
    (h : Bounds f df a b C) (hs : s ∈ Ico a b)
    (hlim : Tendsto (fun n => f n b) atTop (𝓝 0)) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 0 < n →
      total (fun j => f j s) n ≤ A*Real.sqrt n := by
  have hspan : 0 < b-s := sub_pos.mpr hs.2
  let η := (b-s)/(4*C)
  have hη : 0 < η := div_pos hspan (by linarith [h.c_pos])
  have hb : b ∈ Icc a b := ⟨hs.1.trans hs.2.le,le_rfl⟩
  obtain ⟨K,hK,hbound⟩ := weighted_vanishing (fun j => h.unit_range j b hb) hlim hη
  let M := 4*C*K/(b-s) + 1
  refine ⟨Real.exp (M/2),Real.exp_pos _,fun n hn => ?_⟩
  let S := total (fun j => f j s) n
  have hS : 0 < S := total_pos (fun j => (h.unit_range j s ⟨hs.1,hs.2.le⟩).1) n
  have hl := log_total_integrated h n ⟨hs.1,hs.2.le⟩
  have hraw := hl.trans (mul_le_mul_of_nonneg_left (hbound n) (by linarith [h.c_pos]))
  have he : 4*C*η = b-s := by dsimp [η]; field_simp [h.c_pos.ne']
  have hK' : (b-s)*(M-1) = 4*C*K := by dsimp [M]; field_simp [hspan.ne']; ring
  have hau : (b-s)*(2*Real.log S) ≤ (b-s)*(M+Real.log n) := by
    dsimp [S]
    nlinarith only [hraw,he,hK',congrArg (fun x : ℝ => x * Real.log n) he]
  have hlog : Real.log S ≤ M/2 + Real.log n/2 := by
    linarith [le_of_mul_le_mul_left hau hspan]
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hex := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log hS,Real.exp_add] at hex
  have hroot : Real.exp (Real.log n/2) = Real.sqrt n := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hnR]
    congr 1
    ring
  simpa [hroot] using hex

theorem parameter_comparison {f df : ℕ → ℝ → ℝ} {a b C s t : ℝ}
    (h : Bounds f df a b C) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    (n : ℕ) (hn : 0 < n) :
    f n s ≤ Real.exp (-((n:ℝ)*(t-s)/(C*total (fun j => f j t) n))) := by
  let S := total (fun j => f j t) n
  let d := (n:ℝ)/(C*S)
  let g := fun x : ℝ => Real.exp ((s-x)*d)
  have ht : t ∈ Icc a b := ⟨has.trans hst,htb⟩
  have hs : s ∈ Icc a b := ⟨has,hst.trans htb⟩
  have hS : 0 < C*S := mul_pos h.c_pos (total_pos (fun j => (h.unit_range j t ht).1) n)
  have hg (x : ℝ) : HasDerivAt g ((-d)*g x) x := by
    have hd := (((hasDerivAt_id x).const_sub s).mul_const d).exp
    simpa [g,mul_comm] using hd
  have lower (x : ℝ) (hx : x ∈ Ico s t) : d*f n x ≤ df n x := by
    have hx' : x ∈ Ico a b := ⟨has.trans hx.1,hx.2.trans_le htb⟩
    have hx'' : x ∈ Icc a b := ⟨hx'.1,hx'.2.le⟩
    have hd := h.differential n hn x hx'
    have hdf : 0 ≤ df n x := by
      by_contra! hf
      have hneg := mul_neg_of_pos_of_neg (mul_pos h.c_pos
        (total_pos (fun j => (h.unit_range j x hx'').1) n)) hf
      linarith [mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) (h.unit_range n x hx'').1]
    have hle : total (fun j => f j x) n ≤ S := by
      dsimp [S,total]
      gcongr with j
      exact h.mono (j+1) hx'' ht hx.2.le
    have hcmp := hd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle h.c_pos.le) hdf)
    calc d*f n x = (n*f n x)/(C*S) := by dsimp [d]; ring
         _ ≤ df n x := (div_le_iff₀ hS).2 (by linarith)
  have hcomp : f n s ≤ g t * f n t := by
    have hgcont : ContinuousOn g (Icc s t) := fun x _ => (hg x).continuousAt.continuousWithinAt
    apply image_le_of_deriv_right_le_deriv_boundary (f := fun _ : ℝ => f n s)
      (f' := fun _ => 0) (B := fun x => g x*f n x)
      (B' := fun x => ((-d)*g x)*f n x+g x*df n x)
      continuousOn_const (fun x _ => (hasDerivAt_const x _).hasDerivWithinAt) (by simp [g])
      (hgcont.mul
        ((h.continuous n).mono (Icc_subset_Icc has htb)))
      (fun x hx => (hg x).hasDerivWithinAt.mul
        (h.right_deriv n x ⟨has.trans hx.1,hx.2.trans_le htb⟩))
      (fun x hx => ?_) (right_mem_Icc.mpr hst)
    have hnneg := mul_nonneg (Real.exp_pos ((s-x)*d)).le (sub_nonneg.mpr (lower x hx))
    dsimp only [g] at *
    linarith only [hnneg]
  have hu := (mul_le_mul_of_nonneg_left (h.unit_range n t ht).2 (Real.exp_pos ((s-t)*d)).le)
  change g t * f n t ≤ g t * 1 at hu
  have hh := hcomp.trans (by simpa only [mul_one] using hu)
  simpa only [g] using (hh.trans_eq (congrArg Real.exp (show (s-t)*d = -((n:ℝ)*(t-s)/(C*S)) by dsimp [d]; ring)))

end OMA.S_mo_128912.SharpCalculus
end

/- Module SharpGeometric -/
section
namespace OMA.S_mo_128912.SharpCalculus

open Set Filter

open scoped Topology

private theorem exp_sqrt_le_square {D : ℝ} (hD : 0 < D) (n : ℕ) (hn : 0 < n) :
    Real.exp (-(D*Real.sqrt n)) ≤ (24/D^4) * (1/(n:ℝ)^2) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs := Real.sq_sqrt hn'.le
  have hx : 0 < D*Real.sqrt n := mul_pos hD (Real.sqrt_pos.2 hn')
  have he := Real.pow_div_factorial_le_exp _ hx.le 4
  norm_num [Nat.factorial] at he
  rw [Real.exp_neg,← one_div]
  calc
    _ ≤ 1 / ((D*Real.sqrt n)^4 / 24) :=
      one_div_le_one_div_of_le (by positivity) he
    _ = (24/D^4) * (1/(n:ℝ)^2) := by
      have hf : (Real.sqrt n)^4 = (n:ℝ)^2 := by rw [show (4:ℕ) = 2*2 by decide,pow_mul,hs]
      rw [mul_pow,hf]
      ring

private theorem total_bound_of_squares {u : ℕ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hu : ∀ n : ℕ, 0 < n → u n ≤ L*(1/(n:ℝ)^2)) :
    ∃ B : ℝ, 0 < B ∧ ∀ n, total u n ≤ B := by
  let v := fun k : ℕ => 1/((k+1:ℕ):ℝ)^2
  have hv : Summable v := (summable_nat_add_iff (f := fun j : ℕ => 1/(j:ℝ)^2) 1).2
    (Real.summable_one_div_nat_pow.mpr (by norm_num))
  have hv0 (k : ℕ) : 0 ≤ v k := by dsimp [v]; positivity
  refine ⟨1+L*∑' k,v k,?_,fun n => ?_⟩
  · have hsum : 0 ≤ ∑' k, v k := tsum_nonneg hv0
    linarith [mul_nonneg hL hsum]
  · unfold total
    apply add_le_add_right
    calc
      _ ≤ ∑ j ∈ Finset.range n, L*v j := Finset.sum_le_sum (fun j _ => hu (j+1) (by omega))
      _ = L*∑ j ∈ Finset.range n, v j := (Finset.mul_sum _ _ _).symm
      _ ≤ L*∑' j,v j := mul_le_mul_of_nonneg_left (hv.sum_le_tsum _ (fun j _ => hv0 j)) hL

theorem geometric_of_vanishing {f df : ℕ → ℝ → ℝ} {a b C : ℝ} (hab : a < b)
    (h : Bounds f df a b C) (hlim : Tendsto (fun n => f n b) atTop (𝓝 0)) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ n : ℕ, f n a ≤ q^n := by
  let t := (a+b)/2
  let s := (a+t)/2
  have ht : t ∈ Ioo a b := by dsimp [t]; constructor <;> linarith
  have hs : s ∈ Ioo a t := by dsimp [s]; constructor <;> linarith [ht.1]
  obtain ⟨A,hA,hA'⟩ := sqrt_total_of_vanishing h ⟨ht.1.le,ht.2⟩ hlim
  let D := (t-s)/(C*A)
  have hD : 0 < D := div_pos (sub_pos.mpr hs.2) (mul_pos h.c_pos hA)
  have heD : D*(C*A) = t-s := div_mul_cancel₀ _ (mul_pos h.c_pos hA).ne'
  have hpoly (n : ℕ) (hn : 0 < n) : f n s ≤ (24/D^4)*(1/(n:ℝ)^2) := by
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    let S := total (fun j => f j t) n
    have hS : 0 < S := by
      dsimp [S,total]
      have hsum := Finset.sum_nonneg (s := Finset.range n) (fun j _ => (h.unit_range (j+1) t ⟨ht.1.le,ht.2.le⟩).1)
      linarith only [hsum]
    have hrate : D*Real.sqrt n ≤ (n:ℝ)*(t-s)/(C*S) := by
      apply (le_div_iff₀ (mul_pos h.c_pos hS)).2
      calc
        _ ≤ (D*Real.sqrt n)*(C*(A*Real.sqrt n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hA' n hn) h.c_pos.le) (by positivity)
        _ = (D*(C*A))*(Real.sqrt n)^2 := by ring
        _ = (n:ℝ)*(t-s) := by rw [heD,Real.sq_sqrt hn'.le,mul_comm]
    exact (parameter_comparison h hs.1.le hs.2.le ht.2.le n hn).trans
      ((Real.exp_le_exp.mpr (neg_le_neg hrate)).trans (exp_sqrt_le_square hD n hn))
  obtain ⟨B,hB,hB'⟩ := total_bound_of_squares (by positivity : 0 ≤ 24/D^4) hpoly
  let d := (s-a)/(C*B)
  have hd : 0 < d := div_pos (sub_pos.mpr hs.1) (mul_pos h.c_pos hB)
  refine ⟨Real.exp (-d),Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd),fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simpa using (h.unit_range 0 a ⟨le_rfl,hab.le⟩).2
  have hs' : s ∈ Icc a b := ⟨hs.1.le,hs.2.le.trans ht.2.le⟩
  have hS : 0 < total (fun j => f j s) n := by
    unfold total
    have hsum := Finset.sum_nonneg (s := Finset.range n) (fun j _ => (h.unit_range (j+1) s hs').1)
    linarith only [hsum]
  have hh := parameter_comparison h (s := a) (t := s) le_rfl hs.1.le hs'.2 n hn
  rw [← Real.exp_nat_mul]
  apply hh.trans (Real.exp_le_exp.mpr ?_)
  have hrate : (n:ℝ)*d ≤ (n:ℝ)*(s-a)/(C*total (fun j => f j s) n) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (sub_nonneg.mpr hs.1.le) (mul_pos h.c_pos hS)
        (mul_le_mul_of_nonneg_left (hB' n) h.c_pos.le)) (Nat.cast_nonneg n)
  linarith only [hrate]

end OMA.S_mo_128912.SharpCalculus
end

/- Module ArmDerivative -/
section
namespace OMA.S_mo_128912.Sprinkling

open MeasureTheory ProbabilityTheory Set Filter

open scoped ENNReal NNReal Topology

private theorem arm_secant_bounds (N : ℕ) {u v : ℝ} (hu : 0≤u) (huv : u<v) :
    Real.exp (-(v-u))^(Mecke.cellBox (N+1)).card * armPivotalSum u.toNNReal N ≤
      (armProbability v.toNNReal N - armProbability u.toNNReal N)/(v-u) ∧
    (armProbability v.toNNReal N - armProbability u.toNNReal N)/(v-u) ≤
      Real.exp (-(v-u))^(Mecke.cellBox (N+1)).card * armPivotalSum u.toNNReal N +
      ((Mecke.cellBox (N+1)).card:ℝ)^2*(v-u) := by
  have he : u.toNNReal+(v-u).toNNReal=v.toNNReal := by
    rw [←Real.toNNReal_add hu (sub_nonneg.mpr huv.le),add_sub_cancel]
  have hl := secant_pivotal_lower u.toNNReal (v-u) (sub_pos.mpr huv) (Mecke.cellBox (N+1))
    _ (measurableSet_oneArm (N:ℝ)) (fun _ _ h => oneArm_mono _ h)
  have hr := secant_pivotal_upper u.toNNReal (v-u) (sub_pos.mpr huv) (Mecke.cellBox (N+1))
    _ (measurableSet_oneArm (N:ℝ)) (oneArm_dependsOn N)
  rw [he] at hl hr
  exact ⟨hl,hr⟩

theorem hasDerivAt_armProbability (N : ℕ) {x : ℝ} (hx : 0<x) :
    HasDerivAt (fun l : ℝ => armProbability l.toNNReal N) (armPivotalSum x.toNNReal N) x := by
  rw [hasDerivAt_iff_tendsto_slope,slope_fun_def_field]
  let lo (y : ℝ) := Real.exp (-|y-x|)^(Mecke.cellBox (N+1)).card *
    armPivotalSum (min x y).toNNReal N
  let hi (y : ℝ) := lo y + ((Mecke.cellBox (N+1)).card:ℝ)^2*|y-x|
  have h0 : Continuous (fun y : ℝ => (min x y).toNNReal) := by fun_prop
  have hD : Continuous (fun y : ℝ => armPivotalSum (min x y).toNNReal N) :=
    (continuous_armPivotalSum N).comp h0
  have hlo : Continuous lo := by dsimp only [lo]; fun_prop
  have hhi : Continuous hi := by dsimp only [hi]; fun_prop
  have hvl : lo x=armPivotalSum x.toNNReal N := by simp [lo]
  have hvh : hi x=armPivotalSum x.toNNReal N := by simp [hi,hvl]
  have hh : ∀ᶠ y : ℝ in 𝓝[≠] x,
      lo y ≤ (armProbability y.toNNReal N-armProbability x.toNNReal N)/(y-x) ∧
      (armProbability y.toNNReal N-armProbability x.toNNReal N)/(y-x) ≤ hi y := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx)] with y hne hy
    have hn : y≠x := hne
    have hy' : 0<y := hy
    rcases lt_or_gt_of_ne hn with h|h
    · have hz : (armProbability y.toNNReal N-armProbability x.toNNReal N)/(y-x) =
          (armProbability x.toNNReal N-armProbability y.toNNReal N)/(x-y) := by
        rw [←neg_div_neg_eq]; congr 1 <;> ring
      rw [hz]
      simpa [hi,lo,min_eq_right h.le,abs_of_nonpos (sub_nonpos.mpr h.le),neg_sub] using
        arm_secant_bounds N hy'.le h
    · simpa [hi,lo,min_eq_left h.le,abs_of_nonneg (sub_nonneg.mpr h.le)] using
        arm_secant_bounds N hx.le h
  have Tl := (hlo.tendsto x).mono_left (nhdsWithin_le_nhds (s := {x}ᶜ))
  have Tu := (hhi.tendsto x).mono_left (nhdsWithin_le_nhds (s := {x}ᶜ))
  rw [hvl] at Tl
  rw [hvh] at Tu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' Tl Tu (hh.mono fun _ h => h.1) (hh.mono fun _ h => h.2)

end OMA.S_mo_128912.Sprinkling
end

/- Module SubcriticalSharp -/
section
namespace OMA.S_mo_128912.Sprinkling

open MeasureTheory ProbabilityTheory Set Filter

open scoped ENNReal NNReal Topology

theorem arm_mono_intensity (n : ℕ) : Monotone (fun l : ℝ≥0 => armProbability l n) := by
  intro l b hl
  obtain ⟨u,rfl⟩ := exists_add_of_le hl
  exact ENNReal.toReal_mono (measure_ne_top _ _) (probability_increasing l u _ (measurableSet_oneArm n)
    (fun _ _ h => oneArm_mono _ h))

theorem arm_zero_radius (l : ℝ≥0) : armProbability l 0 = 1 := by
  have hA : {ω : Sample | oneArm ((0:ℕ):ℝ) (sites ω)} = univ := by
    apply eq_univ_of_forall
    intro ω
    refine ⟨0,by simp,?_⟩
    simp only [hops,show (0:Plane) ∈ vertices (sites ω) from mem_insert _ _,dif_pos]
    exact SimpleGraph.edist_ne_top_iff_reachable.mpr SimpleGraph.Reachable.rfl
  change (processLaw l).real {ω : Sample | oneArm ((0:ℕ):ℝ) (sites ω)} = 1
  rw [hA,probReal_univ]

theorem arm_probability_limit_zero {b : ℝ≥0} (hb : (b:ℝ≥0∞) < criticalIntensity) :
    Tendsto (armProbability b) atTop (𝓝 0) := by
  have ht := tendsto_oneArm_percolation b
  rw [percolation_null_of_lt_critical hb] at ht
  change Tendsto (fun n : ℕ => (processLaw b {ω | oneArm (n:ℝ) (sites ω)}).toReal) atTop (𝓝 0)
  simpa only [ENNReal.toReal_zero,Function.comp_def] using
    (ENNReal.tendsto_toReal (a := 0) ENNReal.zero_ne_top).comp ht

theorem subcritical_geometric
    (l : ℝ≥0) (hl : 0 < l) (hsub : (l:ℝ≥0∞) < criticalIntensity) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ n : ℕ,
      processLaw l {ω | oneArm (n:ℝ) (sites ω)} ≤ ENNReal.ofReal (q^n) := by
  obtain ⟨b,hlb,hbc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hsub
  have hlb' : (l:ℝ) < (b:ℝ) := by exact_mod_cast (ENNReal.coe_lt_coe.mp hlb)
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  let C := 180*(b:ℝ)*Real.exp (17*(b:ℝ))
  let f := fun (n : ℕ) (t : ℝ) => armProbability t.toNNReal n
  let df := fun (n : ℕ) (t : ℝ) => armPivotalSum t.toNNReal n
  have hh : SharpCalculus.Bounds f df (l:ℝ) (b:ℝ) C := by
    constructor
    · dsimp [C]; exact mul_pos (mul_pos (by norm_num) (hl'.trans hlb')) (Real.exp_pos _)
    · intro n t _
      exact ⟨measureReal_nonneg,measureReal_le_one⟩
    · intro n x _ y _ hxy
      exact arm_mono_intensity n (Real.toNNReal_mono hxy)
    · intro n t ht
      exact (hasDerivAt_armProbability n (hl'.trans_le ht.1)).continuousAt.continuousWithinAt
    · intro n t ht
      exact (hasDerivAt_armProbability n (hl'.trans_le ht.1)).hasDerivWithinAt
    · intro n hn t ht
      have h := poisson_arm_sharpness_ineq t.toNNReal b (by simpa using Real.toNNReal_mono ht.2.le) n hn
      rw [Finset.sum_range_succ',arm_zero_radius,add_comm] at h
      exact h
  have hb' : Tendsto (fun n => f n (b:ℝ)) atTop (𝓝 0) := by
    simpa [f] using arm_probability_limit_zero hbc
  obtain ⟨q,hq,hq',ht⟩ := SharpCalculus.geometric_of_vanishing hlb' hh hb'
  refine ⟨q,hq,hq',fun n => ?_⟩
  rw [← ENNReal.ofReal_toReal (measure_ne_top (processLaw l) _)]
  apply ENNReal.ofReal_le_ofReal
  simpa [f,armProbability,Measure.real] using ht n

end OMA.S_mo_128912.Sprinkling
end

/- Module SubcriticalCrossing -/
section
namespace OMA.S_mo_128912.Geometry

open Set Metric MeasureTheory ProbabilityTheory Filter Sprinkling

open scoped NNReal ENNReal Topology

private noncomputable def faceAnchor (j : ℕ) : Plane := axisCorner 0 0 ((j:ℝ)/2)

private lemma near_face_anchor {a : Plane} {n : ℕ} (h0 : a 0 = 0) (h1 : 0 ≤ a 1) (h2 : a 1 ≤ n) :
    ∃ j ∈ Finset.range (2*n+1), dist a (faceAnchor j) < 1/2 := by
  let j := ⌊2*a 1⌋₊
  have hj : j ≤ 2*n := Nat.floor_le_of_le (by push_cast; linarith)
  have low : (j:ℝ) ≤ 2*a 1 := Nat.floor_le (by linarith)
  have high : 2*a 1 < (j:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨j,Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj),?_⟩
  rw [dist_eq_norm,EuclideanSpace.norm_eq,Fin.sum_univ_two]
  change Real.sqrt (‖a 0-(faceAnchor j) 0‖^2 + ‖a 1-(faceAnchor j) 1‖^2) < 1/2
  simp [faceAnchor,h0,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ a 1-(j:ℝ)/2 by linarith)]
  rw [Real.sqrt_sq (by linarith)]
  linarith

private lemma shifted_arm_of_centers {S T : Set Plane} (hT : T ⊆ S) (o : Plane)
    (u v : T) (hconn : (unrootedGilbert T).Reachable u v) (hd : dist (u:Plane) o < 1)
    {d : ℝ} (hfar : d ≤ dist (v:Plane) o) :
    oneArm d ((fun w : Plane => w + (-o)) '' S) := by
  let A := (fun w : Plane => w+(-o)) '' S
  let f (w : T) : vertices A := ⟨(w:Plane)-o,Or.inr ⟨w,hT w.property,by simp [sub_eq_add_neg]⟩⟩
  let F : unrootedGilbert T →g gilbert A := {
    toFun := f
    map_rel' := by
      intro x y h
      refine ⟨fun he => h.1 (Subtype.ext (sub_left_injective (b := o) (congrArg Subtype.val he))),?_⟩
      exact (translate_dist x y o).trans_lt h.2 }
  let z : vertices A := ⟨0,mem_insert _ _⟩
  have hpair (w : T) : dist (z:Plane) (f w:Plane) = dist (w:Plane) o := by
    change dist 0 ((w:Plane)-o) = dist (w:Plane) o
    rw [dist_comm,dist_zero_right,← dist_eq_norm]
  have hz : (gilbert A).Reachable z (f u) := by
    by_cases he : z = f u
    · exact he ▸ SimpleGraph.Reachable.rfl
    · exact (show (gilbert A).Adj z (f u) from ⟨he,(hpair u).trans_lt hd⟩).reachable
  have hv : (gilbert A).Reachable z (f v) := hz.trans (hconn.map F)
  refine ⟨(f v:Plane),hfar.trans_eq (hpair v).symm,?_⟩
  change hops A (f v:Plane) ≠ ⊤
  simpa only [hops,dif_pos (f v).property] using SimpleGraph.edist_ne_top_iff_reachable.mpr hv

private theorem translated_arm_of_crossing {ω : Sample} {n : ℕ} (hn : 1 ≤ n)
    (hgeneric : ∀ x ∈ sites ω, ∀ y ∈ sites ω, dist x y ≠ 1)
    (h : axisCross (closedOccupied (sites ω)) 0 0 (4*(n:ℝ)) 0 n) :
    ∃ j ∈ Finset.range (2*n+1), oneArm n ((fun w : Plane => w+(-faceAnchor j)) '' sites ω) := by
  obtain ⟨a,b,ha,hb,γ,hγ⟩ := h
  let K := range γ
  obtain ⟨R,hR⟩ := (isCompact_range γ.continuous).isBounded.subset_closedBall (0:Plane)
  let T := sites ω ∩ closedBall (0:Plane) (R+1)
  have hwitness {w z : Plane} (hw : w ∈ sites ω) (hz : z ∈ K) (hd : dist z w ≤ 1/2) : w ∈ T := by
    refine ⟨hw,?_⟩
    change dist w 0 ≤ R+1
    have hbase : dist z 0 ≤ R := hR hz
    linarith [dist_triangle w z 0,dist_comm z w]
  have cover : K ⊆ closedOccupied T := by
    intro z hz
    obtain ⟨w,hw⟩ := mem_iUnion.mp (hγ hz).1
    exact mem_iUnion.mpr ⟨⟨w,hwitness w.property hz hw⟩,hw⟩
  obtain ⟨u,hu⟩ := mem_iUnion.mp (cover γ.source_mem_range)
  obtain ⟨v,hv⟩ := mem_iUnion.mp (cover γ.target_mem_range)
  have chain : (unrootedGilbert T).Reachable u v := reachable_of_closed_occupied_arm
    (finite_sites_inter_closedBall_zero ω _) (fun x y => hgeneric x x.property.1 y y.property.1)
    (isPreconnected_range γ.continuous) cover ⟨a,γ.source_mem_range,hu⟩ ⟨b,γ.target_mem_range,hv⟩
  have hbox := (hγ γ.source_mem_range).2 1
  change 0 ≤ a 1 ∧ a 1 ≤ n at hbox
  obtain ⟨j,hj,hd⟩ := near_face_anchor ha hbox.1 hbox.2
  refine ⟨j,hj,shifted_arm_of_centers inter_subset_left (faceAnchor j) u v chain ?_ ?_⟩
  · change dist a (u:Plane) ≤ 1/2 at hu
    linarith [dist_triangle (u:Plane) a (faceAnchor j),dist_comm a (u:Plane)]
  · have h1 := PiLp.dist_apply_le b (v:Plane) 0
    have h2 := PiLp.dist_apply_le (v:Plane) (faceAnchor j) 0
    change b 0 = 4*(n:ℝ) at hb
    change dist b (v:Plane) ≤ 1/2 at hv
    rw [Real.dist_eq,hb] at h1
    rw [Real.dist_eq,show (faceAnchor j) 0=0 by rfl,sub_zero] at h2
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith [le_abs_self (4*(n:ℝ)-(v:Plane) 0),le_abs_self ((v:Plane) 0)]

theorem subcritical_four_crossing_tendsto {lam : ℝ≥0} (hl : 0 < lam) (hsub : (lam:ℝ≥0∞) < criticalIntensity) :
    Tendsto (fun n : ℕ => (processLaw lam).real {ω | axisCross (closedOccupied (sites ω)) 0 0 (4*(n:ℝ)) 0 n}) atTop (𝓝 0) := by
  obtain ⟨q,hq,hq',ht⟩ := subcritical_geometric lam hl hsub
  let E (j n : ℕ) := {ω : Sample | oneArm n ((fun w : Plane => w+(-faceAnchor j)) '' sites ω)}
  have hE (j n : ℕ) : processLaw lam (E j n) ≤ ENNReal.ofReal (q^n) :=
    (ConfigLaw.measure_translated_sites lam (-faceAnchor j) (measurableSet_oneArm n)).le.trans (ht n)
  have hupper (n : ℕ) (hn : 1 ≤ n) : (processLaw lam).real {ω | axisCross (closedOccupied (sites ω)) 0 0 (4*(n:ℝ)) 0 n} ≤
      (2*(n:ℝ)+1)*q^n := by
    have hmeasure : processLaw lam {ω | axisCross (closedOccupied (sites ω)) 0 0 (4*(n:ℝ)) 0 n} ≤
        ∑ j ∈ Finset.range (2*n+1), ENNReal.ofReal (q^n) := by
      calc
        _ ≤ processLaw lam (⋃ j ∈ Finset.range (2*n+1), E j n) := by
          apply measure_mono_ae
          filter_upwards [ae_no_tangent_sites lam] with ω hgen hcross
          obtain ⟨j,hj,harm⟩ := translated_arm_of_crossing hn hgen hcross
          exact mem_iUnion₂.mpr ⟨j,hj,harm⟩
        _ ≤ ∑ j ∈ Finset.range (2*n+1), processLaw lam (E j n) := measure_biUnion_finset_le _ _
        _ ≤ _ := Finset.sum_le_sum (fun j _ => hE j n)
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hmeasure
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top (by finiteness) ENNReal.ofReal_ne_top) hmeasure
    have hc : (((2:ℝ≥0∞)*n+1).toReal) = 2*(n:ℝ)+1 := by
      rw [ENNReal.toReal_add (by finiteness) (by norm_num),ENNReal.toReal_mul]
      simp
    simpa [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hq.le n),hc] using hh
  apply squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ((eventually_ge_atTop 1).mono (fun n hn => hupper n hn))
  have h0 := (tendsto_self_mul_const_pow_of_lt_one hq.le hq').const_mul 2
  have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq'
  convert h0.add h1 using 1
  · ext n; ring
  · ring

theorem occupied_hard_le_at_threshold {lam : ℝ≥0} (hl : 0 < lam) (hphase : (lam:ℝ≥0∞) ≤ criticalIntensity)
    {r : ℝ} (hr : 32 ≤ r) : (processLaw lam).real
      {ω | axisCross (closedOccupied (sites ω)) 0 0 (3*r) 0 r} ≤ 99/100 := by
  let E := {ω : Sample | axisCross (closedOccupied (sites ω)) 0 0 (3*r) 0 r}
  have hm : MeasurableSet E := measurable_rectCross_closedOccupied _ _ _
  have hcont := (Sprinkling.finite_event_lipschitz _ E hm (depends_closed_crossing _ _ _)).continuous
  by_contra! hbad
  have hev : ∀ᶠ b in 𝓝 lam, (99/100:ℝ) < (processLaw b).real E :=
    continuous_const.continuousAt.eventually_lt hcont.continuousAt hbad
  letI : NeBot (𝓝[<] lam) := nhdsLT_neBot_of_exists_lt ⟨0,hl⟩
  have hleft : ∀ᶠ b in 𝓝[<] lam, b < lam := self_mem_nhdsWithin
  have hpos : ∀ᶠ b in 𝓝[<] lam, 0 < b := (eventually_gt_nhds hl).filter_mono nhdsWithin_le_nhds
  obtain ⟨b,hbl,hbpos,hb⟩ := (hleft.and (hpos.and (hev.filter_mono nhdsWithin_le_nhds))).exists
  have hmiss : processLaw b Eᶜ ≤ ENNReal.ofReal (1/100) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (processLaw b) Eᶜ)]
    apply ENNReal.ofReal_le_ofReal
    rw [← measureReal_def,measureReal_compl hm,probReal_univ]
    linarith
  have hseed := hardBound_closed_of_origin b r (1/100) hmiss
  have ht := subcritical_four_crossing_tendsto hbpos ((ENNReal.coe_lt_coe.mpr hbl).trans_le hphase)
  have small := (tendsto_order.mp ht).2 (1/2:ℝ) (by norm_num)
  obtain ⟨N,hN⟩ := exists_nat_ge r
  obtain ⟨n,hn,hs⟩ := ((eventually_ge_atTop N).and small).exists
  have hnr : r ≤ (n:ℝ) := hN.trans (Nat.cast_le.mpr hn)
  have hh := four_strip_failure_from_seed measurable_rectCross_closedOccupied depends_closed_crossing hr hseed hnr 0 0 0
  simp only [zero_add] at hh
  let F := {ω : Sample | axisCross (closedOccupied (sites ω)) 0 0 (4*(n:ℝ)) 0 n}
  have hF : MeasurableSet F := measurable_rectCross_closedOccupied _ _ _
  have H : processLaw b Fᶜ ≤ ENNReal.ofReal (7/50) := hh.trans (ENNReal.ofReal_le_ofReal (by
    have he : 0 ≤ ((n:ℝ)+8)/(2*(r+8)) := div_nonneg (by positivity) (by linarith)
    have hp := Real.rpow_le_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)≤1) he
    linarith))
  have H' := ENNReal.toReal_mono ENNReal.ofReal_ne_top H
  rw [ENNReal.toReal_ofReal (by norm_num),← measureReal_def,measureReal_compl hF,probReal_univ] at H'
  change (processLaw b).real F < 1/2 at hs
  linarith

theorem critical_hard_crossing_upper_bounds {lam : ℝ≥0} (hl : criticalIntensity = (lam:ℝ≥0∞))
    {r : ℝ} (hr : 32 ≤ r) :
    (processLaw lam).real {ω | axisCross (closedOccupied (sites ω)) 0 0 (3*r) 0 r} ≤ 99/100 ∧
    (processLaw lam).real {ω | axisCross (closedOccupied (sites ω))ᶜ 0 0 (3*r) 0 r} ≤ 99/100 := by
  have hp : (0:ℝ≥0∞) < criticalIntensity :=
    lt_of_lt_of_le (by norm_num : (0:ℝ≥0∞)<1/9) PoissonPaths.one_ninth_le_criticalIntensity
  exact ⟨occupied_hard_le_at_threshold (ENNReal.coe_pos.mp (hl ▸ hp)) hl.symm.le hr,
    vacant_hard_le_at_threshold hl.le hr⟩

end OMA.S_mo_128912.Geometry
end

/- Module PlanarBrouwer -/
section
section

open Classical

structure SpernerCube where
  n : ℕ
  p : ℕ
  RL : (Fin n → Fin (p+1)) → ℕ
  rl_proper : ∀ (I: Fin n → Fin (p+1) ), RL I ≤ n ∧
      ∀ (k : Fin n), (I k = 0 → RL I ≠ k.1) ∧ (I k = p → RL I ≤ k.1)

namespace SpernerCube

def G (SC : SpernerCube) := Fin SC.n → Fin (SC.p+1)

instance Gfin (SC : SpernerCube): Fintype SC.G := by {
  exact Pi.instFintype
}

end SpernerCube

variable (SC : SpernerCube)

variable {n1 : ℕ}

variable {hn1 : n1 + 1 = SC.n}

def simplex (m:ℕ ) (I : Fin (m+1)→ SC.G) := Function.Injective I
    ∧ ∀ i < m, ∀ j : Fin SC.n, (I (Fin.ofNat _ i) j).1 ≤ (I (Fin.ofNat _ (i+1)) j).1
    ∧ (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1

def complete_simplex (m:ℕ ) (I : Fin (m+1) → SC.G ) := simplex SC m I
    ∧ Set.range (fun (i:Fin (m+1))↦ SC.RL (I i)) = {j : ℕ | j ≤ m}

def is_face I J :=
    simplex SC n1 I ∧ simplex SC SC.n J ∧ Set.range I ⊆ Set.range J

def is_boundary_face I := ∃! J, @is_face SC n1 I J

def complete_boundary_face I := is_boundary_face SC I ∧ complete_simplex SC n1 I

def case_A (I : Fin (n1 +1) → SC.G) := ∃ j, ∀ k, I k j = 0

def case_B (I : Fin (n1 +1) → SC.G) := ∃ j, ∀ k, I k j = Fin.last SC.p

def case_C (I : Fin (n1 +1) → SC.G) :=
    ∃ j, ∃ (q : Fin (SC.p + 1)), (q ≠ 0 ∧ q ≠ Fin.last SC.p ) ∧ ∀ k, I k j = q

def case_D (I : Fin (n1 +1) → SC.G) := ∀ j, ∀ q, ∃ k,I k j ≠ q

lemma one_of_ABCD (I : Fin (n1 +1) → SC.G) :
    case_A SC I ∨ case_B SC I ∨ case_C SC I ∨ case_D SC I := by {
  by_cases h1 : case_D SC I
  exact Or.inr (Or.inr (Or.inr h1))
  unfold case_D at h1
  push Not at h1
  obtain ⟨j , ⟨ q, h2 ⟩⟩ := h1
  by_cases q0 : q = 0
  {
    apply Or.inl
    use j
    rwa [← q0]
  }
  by_cases qp : q = Fin.last SC.p
  {
    apply Or.inr (Or.inl _)
    use j
    intro k
    rwa [h2 k]
  }
  suffices h3 : case_C SC I by {
    simp only [h3, true_or, or_true]
  }
  use j, q
}

section simplex_properties

lemma monotone_1_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1))
    (h1 : i1 ≤ i2) : ∀ j, I i1 j ≤ I i2 j := by {
  intro j
  let f := fun i ↦ I i j
  have h2 := @Fin.monotone_iff_le_succ m _ _ f
  suffices h3 : Monotone f by exact (h3 h1)
  rw [h2]
  clear i1 i2 h1
  intro i1
  have h3 := (hs.2 i1.1 i1.2 j).1
  simp only [Fin.val_fin_le] at h3
  convert h3 <;> ext <;> simp [Fin.ofNat_eq_cast, Nat.mod_eq_of_lt]
}

lemma monotone_2_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1)) :
    i1 ≤ i2 ↔ ∀ j, I i1 j ≤ I i2 j := by {
  apply Iff.intro
  {
    intro h1 j
    apply monotone_1_of_simplex _ I hs i1 i2 h1
  }
  {
    intro h1
    by_contra h2
    have h3 : i1 ≠ i2 := ne_of_not_le h2
    apply h3
    apply hs.1
    apply funext
    intro j
    apply le_antisymm (h1 j)
    apply monotone_1_of_simplex _ _ hs i2 i1 (le_of_not_ge h2)
  }
}

lemma last_of_simplex {m: ℕ} I (hs : simplex SC m I) j :
    (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1 := by {
  cases m
  simp only [Fin.last_zero, Fin.isValue, le_add_iff_nonneg_right, zero_le]
  rename_i m
  have h3 : 0 < m + 1 := by omega
  exact (hs.2 0 h3 j).2
}

lemma le_add_one_of_simplex {m: ℕ} I (hs : simplex SC m I) (i1 i2 : Fin (m+1)) j :
    (I i1 j).1 ≤ (I i2 j).1 + 1 := by {
  have h1 := last_of_simplex SC I hs j
  apply le_trans _ (le_trans h1 _)
  apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  apply Nat.add_le_add_right
  apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2)
}

end simplex_properties

lemma p_ne_zero_of_cube {hn1 : n1 + 1 = SC.n}: Fin.last SC.p ≠ 0 := by {
  simp only [ne_eq, Fin.last_eq_zero_iff]
  intro h1
  let v : Fin SC.n → Fin (SC.p + 1) := fun _ ↦ 0
  have h3 : NeZero SC.n := by {
    rw [←hn1]
    exact instNeZeroNatHAdd_1
  }
  have h4 : v 0 = 0 := by {rfl}
  have h2 := (SC.rl_proper v).2 0
  simp only [Fin.val_zero, ne_eq, h1, Fin.val_eq_zero_iff, nonpos_iff_eq_zero] at h2
  exact h2.1 h4 (h2.2 h4)
}

section simplex_child

def insert_index (j : Fin (SC.n+1)) (a: Fin (n1 +1 )) : Fin (SC.n+1) :=
{ val := if a.val < j.val then a.val else a.val+1,
  isLt := by {
    by_cases hlt : a.val < j.val
    {
      simp only [hlt, ↓reduceIte]
      exact Nat.lt_trans hlt j.2
    }
    {
      simp only [hlt, ↓reduceIte, add_lt_add_iff_right]
      rw [← hn1]
      exact a.2
    }
} }

def delete_vertex (j: Fin (SC.n+1)) (I : Fin (SC.n+1)→ SC.G) : Fin (n1 + 1) → SC.G :=
  fun a ↦ I (@insert_index SC n1 hn1 j a)

lemma insert_index_ne j a : @insert_index SC n1 hn1 j a ≠ j := by {
  apply Fin.ne_of_val_ne
  unfold insert_index
  by_cases hlt : a.val < j.val
  {
    simp only [hlt, ↓reduceIte]
    omega
  }
  {
    simp only [hlt, ↓reduceIte, ne_eq]
    omega
  }
}

lemma almost_surjective_of_insert_index (j : Fin (SC.n+1)) (a : Fin (SC.n+1)) (h : a ≠ j)
    : ∃ k : Fin (n1 + 1) , a = @insert_index SC n1 hn1 j k := by {
  unfold insert_index
  by_cases hlt : a.1 < j.1
  {
    use (Fin.ofNat _ a.1)
    have h2 : a.1 = (Fin.ofNat (n1 + 1) a.1) := by {
      rw [Fin.ofNat_eq_cast, Fin.val_cast_of_lt]
      rw [hn1]
      apply lt_of_lt_of_le hlt
      exact Fin.is_le j
    }
    simp only [← h2, hlt]
    rfl
  }
  {
    have h2 : j.1 < a.1 := by {
      have := Fin.val_ne_of_ne (id (Ne.symm h))
      omega
    }
    let a1 := a.1 - 1
    have h3 : a1 + 1 = a.1 := by {
      show a.1 - 1 + 1 = a.1
      omega
    }
    let a1f := Fin.ofNat (n1 + 1) a1
    use a1f
    ext
    have h4 : a1 < n1 +1 := by {
      have h5 := a.2
      show a.1 - 1 < n1 + 1
      omega
    }
    have h6 : a1f.1 = a1 := by {
      unfold a1f
      simp only [Fin.ofNat_eq_cast, Fin.val_natCast, Nat.mod_succ_eq_iff_lt, Nat.succ_eq_add_one]
      exact h4
    }
    have h5 : ¬ (a1f < j.1) := by {
      simp only [not_lt, h6]
      show j.1 ≤ a.1 - 1
      omega
    }
    simp only [h5, ↓reduceIte]
    rw [← h3, h6]
  }
}

lemma insert_index_strict_mono j : StrictMono (@insert_index SC n1 hn1 j) := by {
  intro a b h1
  have h2 : a.1 < b.1 := by {exact h1}
  have h21 : a.1 < b.1 + 1 := by omega
  unfold insert_index
  by_cases h3 : a.1 < j.1
  {
    by_cases h4 : b.1 < j.1
    repeat {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, Fin.val_fin_lt, gt_iff_lt]
      assumption
    }
  }
  {
    by_cases h4 : b.1 < j.1
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
      omega
    }
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
      omega
    }
  }
}

lemma insert_index_inj j : Function.Injective (@insert_index SC n1 hn1 j) := by {
  apply StrictMono.injective
  apply insert_index_strict_mono
}

lemma delete_vertex_inj J {hs : simplex SC SC.n J} i1 i2
    (h1 : @delete_vertex SC n1 hn1 i1 J = @delete_vertex SC n1 hn1 i2 J ) : i1 = i2 := by {
  by_contra h2
  obtain ⟨k, h3 ⟩ := @almost_surjective_of_insert_index SC n1 hn1 i2 i1 h2
  apply @insert_index_ne SC n1 hn1 i1 k
  apply hs.1
  nth_rewrite 2 [h3]
  exact (congrFun h1) k
}

lemma delete_vertex_simplex J {hs : simplex SC SC.n J} i :
    simplex SC n1 (@delete_vertex SC n1 hn1 i J) := by {
  apply And.intro
  {
    intro k1 k2 h2
    apply insert_index_inj SC i
    apply hs.1 h2
  }
  {
    intro i2 hi2 j
    unfold delete_vertex
    apply And.intro
    {
      apply monotone_1_of_simplex SC J hs
      rw [StrictMono.le_iff_le]
      {
        simp only [Fin.ofNat_eq_cast]
        apply Fin.natCast_mono hi2
        exact Nat.le_add_right i2 1
      }
      apply insert_index_strict_mono
    }
    apply le_add_one_of_simplex SC J hs
  }
}

lemma delete_vertex_is_face J {hs : simplex SC SC.n J} i :
    is_face SC (@delete_vertex SC n1 hn1 i J) J := by {
  apply And.intro
  {
    apply delete_vertex_simplex
    exact hs
  }
  {
    apply And.intro hs
    intro c hc
    obtain ⟨ i2, hi2 ⟩ := hc
    use @insert_index SC n1 hn1 i i2
    exact hi2
  }
}

lemma is_id_of_strict_mono (m: ℕ ) (f : Fin m → Fin m) (hsm : StrictMono f)
    : ∀ k, f k = k := by {
  suffices h1 : ∀ (a : ℕ), ∀ k, k.1 < a → f k = k by {
    intro k
    exact h1 m k k.2
  }
  intro a
  induction' a with a ha
  {
    intro k h1
    omega
  }
  {
    have h1 : Function.Injective f := by {exact StrictMono.injective hsm}
    have h2 : Function.Surjective f := Finite.surjective_of_injective h1
    intro k hk
    have h3 j : j < k → f j = j := by {
      intro hj
      apply ha
      omega
    }
    by_cases h4 : f k < k
    apply h1 (h3 (f k) h4)
    simp only [not_lt] at h4
    apply le_antisymm _ h4
    obtain ⟨l, h9⟩ := h2 k
    suffices h8 : k ≤ l by {rwa [← hsm.le_iff_le, h9] at h8}
    by_contra! h6
    have h7 := h3 l h6
    rw [h9] at h7
    rw [h7] at h6
    exact (lt_self_iff_false l).mp h6
  }
}

lemma is_insert_index_of_strict_mono f (hsm : StrictMono f)
    : ∃ j, f = @insert_index SC n1 hn1 j := by {
  have h31 : Function.Injective f := by {exact hsm.injective}
  have hns : ∃ j, ∀ i, f i ≠ j := by {
    by_contra! h1
    have h2 : Function.Surjective f := by {exact h1 }
    have h5 : Function.Bijective f :=  And.intro h31 h2
    have h4 := Nat.card_eq_of_bijective f h5
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.add_right_cancel_iff] at h4
    rw [h4] at hn1
    simp only [Nat.add_eq_left, one_ne_zero] at hn1
  }
  obtain ⟨ j, hj⟩ := hns
  use j
  have h1 : ∀ k1, ∃ k2, f k1 = @insert_index SC n1 hn1 j k2 := by {
    intro k1
    apply almost_surjective_of_insert_index
    exact hj k1
  }
  obtain ⟨g, hg⟩ := axiomOfChoice h1
  have h2 : StrictMono g := by {
    intro k1 k2
    contrapose!
    intro h4
    rw [←hsm.le_iff_le, hg k1, hg k2]
    have h5 := @insert_index_strict_mono SC n1 hn1 j
    rw [h5.le_iff_le]
    exact h4
  }
  have h3 := is_id_of_strict_mono _ g h2
  ext1 k
  rw [hg k, h3 k]
}

lemma child_simplex_char (I : Fin (n1 +1) → SC.G) J {hs : simplex SC SC.n J}
    : is_face SC I J ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J := by {
  apply Iff.intro
  {
    intro h1
    have h2 : ∃ (f : Fin (n1+1) → Fin (SC.n+1)), ∀ k, I k = J (f k) := by {
      have h2 := h1.2.2
      have h3 : ∀ k, ∃ j, I k = J j := by {
        intro k
        have h4 : I k ∈ Set.range I := by {
          exact Set.mem_range_self k
        }
        have h3 := h2 h4
        obtain ⟨j, hj⟩ := h2 h4
        use j
        exact hj.symm
      }
      apply axiom_of_choice h3
    }
    obtain ⟨f, hf ⟩ := h2
    have h31 : Function.Injective f := by {
      intro k1 k2 h2
      apply h1.1.1
      rw [hf k1, hf k2, h2]
    }
    have h3 : StrictMono f := by {
      apply Monotone.strictMono_of_injective _ h31
      intro k1 k2 h2
      rw [monotone_2_of_simplex SC J hs]
      rw [← hf k1, ← hf k2]
      rwa [←monotone_2_of_simplex SC I h1.1]
    }
    obtain ⟨j, hj⟩ := is_insert_index_of_strict_mono SC f h3
    use j
    ext k
    unfold delete_vertex
    rw [hf k, hj]
  }
  {
    intro h1
    obtain ⟨ i, hi⟩ := h1
    rw [hi]
    apply @delete_vertex_is_face SC _ _ J hs
  }
}

end simplex_child

section cases_ABCD

lemma insert_vertex I (v : SC.G) j :
    ∃ J, I = @delete_vertex SC n1 hn1 j J ∧ J j = v := by {
  have h1 : ∀ j2, ∃ w, (j2 = j → w = v)
      ∧ ∀ i, @insert_index SC n1 hn1 j i = j2 → I i = w := by {
    intro j2
    by_cases h1 : j2 = j
    {
      use v
      simp only [implies_true, true_and]
      intro i
      have h3 : @insert_index SC n1 hn1 j i ≠ j := by {apply insert_index_ne}
      simp only [h1, h3, IsEmpty.forall_iff]
    }
    {
      have h3 : ∃ i, j2 = @insert_index SC n1 hn1 j i := by {
        apply almost_surjective_of_insert_index
        exact h1
      }
      obtain ⟨ i, hi⟩ := h3
      use (I i)
      simp only [h1, IsEmpty.forall_iff, true_and]
      intro i2 h2
      congr!
      apply insert_index_inj SC j
      rw [h2, hi]
    }
  }
  obtain ⟨J, h2⟩ := axiomOfChoice h1
  use J
  apply And.intro
  {
    ext i
    exact (h2 (@insert_index SC n1 hn1 j i)).2 i rfl
  }
  exact (h2 j).1 rfl
}

lemma surround_index (j : Fin (SC.n + 1)) (i : Fin (n1 + 1)) (hij : i.1 + 1 = j.1 )
    (hj1 : j ≠ Fin.last SC.n): ((@insert_index SC n1 hn1 j i).1 + 1 = j.1
    ∧ j.1 + 1 = @insert_index SC n1 hn1 j (i+1)) := by {
  unfold insert_index
  have h2 : i.1 < j.1 := by omega
  have h3 : (i+1).1 = i.1 + 1 := by {
    refine Fin.val_add_one_of_lt ?_
    simp only [Nat.succ_eq_add_one]
    show i.1 < n1
    have h6 := Fin.val_lt_last hj1
    omega
  }
  apply And.intro
  {
    simp only [h2, ↓reduceIte]
    exact hij
  }
  simp only [h3, hij, lt_self_iff_false, ↓reduceIte]
}

lemma parent_injective I (hs : simplex SC n1 I) J j
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    : Function.Injective J := by {
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3
    := by {apply almost_surjective_of_insert_index}
  intro j1 j2 h4
  have h7 j3 : J j3 = J j → j3 = j := by {
      intro h7
      by_contra h51
      apply h2
      obtain ⟨i3, hi3⟩ := h5 j3 h51
      use i3
      rw [←h7,h1,hi3]
      rfl
  }
  by_cases h8 : j1 = j
  {
    rw [h8, h7 j2]
    rw [←h8,h4]
  }
  by_cases h9 : j2 = j
  {
    rw [h9, h7 j1]
    rw [←h9,h4]
  }
  obtain ⟨i1, hi1⟩ := h5 j1 h8
  obtain ⟨i2, hi2⟩ := h5 j2 h9
  suffices h11 : i1 = i2 by {rw [hi1,hi2,h11] }
  apply hs.1
  rw [h1]
  unfold delete_vertex
  rw [← hi1,← hi2, h4]
}

lemma parent_simplex_case_BC I (hs : simplex SC n1 I) J
    (h1 : I = @delete_vertex SC n1 hn1 0 J) (h2 : J 0 ≠ I 0)
    (h3 : ∀ k, J 0 k ≤ I 0 k ∧ (I (Fin.last n1) k).1 ≤ (J 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use 0
    exact h4
  }
  have h4 : J 0 ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i1)
  }
  apply And.intro ( parent_injective SC I hs J 0 h1 h4)
  have h5 j2 : j2 < n1 + 1 →  J (Fin.ofNat _ (j2+1)) = I (Fin.ofNat _ j2) := by {
    rw [h1]
    unfold delete_vertex insert_index
    congr! with h7
    simp only [Fin.ofNat_eq_cast, Fin.val_zero, not_lt_zero, ↓reduceIte]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt h7]
    omega
  }
  intro j1 hj1 k1
  apply And.intro
  {
    rw [←hn1] at hj1
    rw [h5 j1 hj1]
    cases j1
    {
      simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
      exact (h3 k1).1
    }
    rename_i j2
    rw [h5 j2]
    apply monotone_1_of_simplex SC I hs
    simp only [Fin.ofNat_eq_cast]
    apply Fin.natCast_mono
    exact Nat.le_of_lt_succ hj1
    exact Nat.le_add_right j2 1
    exact Nat.lt_of_succ_lt hj1
  }
  {
    have h6 := h5 n1 (lt_add_one n1)
    have e1 : (Fin.ofNat (SC.n + 1) (n1 + 1) : Fin (SC.n + 1)) = Fin.last SC.n := by
      rw [← hn1]; simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    have e2 : (Fin.ofNat (n1 + 1) n1 : Fin (n1 + 1)) = Fin.last n1 := by
      simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    rw [e1, e2] at h6
    rw [congrFun h6 k1]
    exact (h3 k1).2
  }
}

lemma parent_simplex_case_AC I (hs : simplex SC n1 I) J j (hj : j = Fin.last SC.n)
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ≠ I (Fin.last n1))
    (h3 : ∀ k, I (Fin.last n1) k ≤ J j k ∧ (J j k).1 ≤ (I 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h4 : J j ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm _ (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  }
  have h5 j2 : j2 < SC.n → J (Fin.ofNat _ j2) = I (Fin.ofNat _ j2) := by {
    intro h6
    rw [h1,hj]
    unfold delete_vertex insert_index
    congr!
    have h7 : (Fin.ofNat (n1+1) j2).1 < (Fin.last SC.n).1 := by {
      simp only [Fin.ofNat_eq_cast, Fin.val_last]
      rw [Fin.val_cast_of_lt]
      exact h6
      rwa [←hn1] at h6
    }
    simp only [h7,↓reduceIte]
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt]
    rwa [←hn1] at h6
    exact Nat.lt_add_right 1 h6
  }
  apply And.intro ( parent_injective SC I hs J j h1 h4)
  intro j1 hj1 k1
  apply And.intro
  {
    rw [h5 _ hj1]
    by_cases h12 : j1 + 1 < SC.n
    {
      rw [h5 _ h12]
      apply monotone_1_of_simplex SC I hs
      simp only [Fin.ofNat_eq_cast]
      apply Fin.natCast_mono
      apply Nat.le_of_lt_add_one
      rwa [hn1]
      exact Nat.le_add_right j1 1
    }
    have h16 : j1+1 = SC.n := by omega
    have h13 : Fin.ofNat _ j1 = Fin.last n1 := by {
      suffices h15 : j1 = n1 by {
        simp only [h15, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
      }
      omega
    }
    have h14 : Fin.ofNat _ (j1+1) = j := by {
      rw [hj]
      simp only [h16, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    }
    rw [h13,h14]
    exact (h3 k1).1
  }
  {
    have h7 : J 0 = I 0 := by {
      have h6 := h5 0 (Nat.zero_lt_of_lt hj1)
      simp only [Fin.ofNat_eq_cast] at h6
      exact h6
    }
    rw [h7,←hj]
    exact (h3 k1).2
  }
}

lemma parent_simplex_case_D I (hs : simplex SC n1 I) J j i
    (hij : i.1 + 1 = j.1 ) (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    (h3 : ∀ k, I i k ≤ J j k ∧ J j k ≤ I (i+1) k) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3 := by {
    apply almost_surjective_of_insert_index
  }
  have h6 j3 : j3 ≠ j → ∃ i3, I i3 = J j3 := by {
    intro h7
    obtain ⟨i3, hi3⟩ := h5 j3 h7
    use i3
    rw [h1, hi3]
    rfl
  }
  apply And.intro (parent_injective SC I hs J j h1 h2)
  intro i2 h4 k2
  have h5 := h3 k2
  apply And.intro
  {
    simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
    rw [h1] at h5
    unfold delete_vertex at h5
    have h6 : (@insert_index SC n1 hn1 j i).1 + 1 = j := by {
      unfold insert_index
      have h7 : i.1 < j.1 := by omega
      simp only [h7, ↓reduceIte]
      exact hij
    }
    by_cases h8 : i2 = j.1
    {
      convert h5.2
      simp only [h8, Fin.cast_val_eq_self]
      have h11 : j ≠ Fin.last SC.n := by {
        suffices h12 : j.1 ≠ SC.n by exact Ne.symm (Fin.ne_of_val_ne (Ne.symm h12))
        rw [←h8]
        exact Nat.ne_of_lt h4
      }
      have h9 := @surround_index SC n1 hn1 j i hij h11
      rw [h8, h9.2]
      exact Fin.cast_val_eq_self (insert_index SC j (i + 1))
    }
    by_cases h9 : i2 + 1 = j.1
    {
      rw [←h9] at h6
      simp only [Nat.add_right_cancel_iff] at h6
      convert h5.1
      rw [←h6]
      simp only [Fin.cast_val_eq_self]
      rw [h9]
      simp only [Fin.cast_val_eq_self]
    }
    have h11 : ∃ i3, (Fin.ofNat _ i2) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h8
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      apply lt_trans h4 (lt_add_one SC.n)
    }
    have h12 : ∃ i3, (Fin.ofNat _ (i2+1)) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h9
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      omega
    }
    simp only [Fin.ofNat_eq_cast] at h11 h12
    obtain ⟨i3, hi3⟩ := h11
    obtain ⟨i4, hi4⟩ := h12
    rw [hi3, hi4]
    suffices h21 : I i3 k2 ≤ I i4 k2 by {rwa [h1] at h21}
    apply monotone_1_of_simplex SC I hs
    have h21 : StrictMono (@insert_index SC n1 hn1 j) := by {
      apply insert_index_strict_mono
    }
    rw [←h21.le_iff_le]
    rw [←hi3, ← hi4]
    refine (Fin.natCast_le_natCast ?_ h4).mpr ?_
    exact Nat.le_of_succ_le h4
    exact Nat.le_succ i2
  }
  {
    have h11 : (J (Fin.last SC.n) k2).1 ≤ (I (Fin.last n1) k2).1 := by {
      simp only [Fin.val_fin_le]
      by_cases h12 : Fin.last SC.n = j
      {
        rw [h12]
        apply le_trans h5.2
        apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
      }
      obtain ⟨ i3, hi3⟩ := h6 _ h12
      rw [←hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
    }
    have h13 := last_of_simplex SC I hs k2
    apply le_trans h11 (le_trans h13 _)
    simp only [add_le_add_iff_right, Fin.val_fin_le]
    by_cases h14 : 0 = j
    {
      rw [h14]
      apply le_trans _ h5.1
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
    {
      obtain ⟨i3, hi3⟩ := h6 _ h14
      rw [← hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
  }
}

noncomputable def coord_change_count (v1 v2 : SC.G) := Finset.card {i | v1 i ≠ v2 i}

lemma ccc_add {m} I (hs : simplex SC m I) (i1 i2 i3) (h1 : i1 ≤ i2 ∧ i2 ≤ i3) :
    coord_change_count SC (I i1) (I i3) =
    coord_change_count SC (I i1) (I i2) + coord_change_count SC (I i2) (I i3) := by {
  unfold coord_change_count
  rw [←Finset.card_union_of_disjoint]
  congr
  apply Finset.ext_iff.mpr
  intro k2
  simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  rw [←Decidable.not_and_iff_not_or_not]
  apply Iff.intro
  {
    intro h3 h4
    apply h3
    rw [h4.1, h4.2]
  }
  {
    intro h2 h3
    apply h2
    have h4 := monotone_1_of_simplex SC I hs i1 i2 h1.1 k2
    have h5 := monotone_1_of_simplex SC I hs i2 i3 h1.2 k2
    rw [h3] at h4 ⊢
    suffices h1 : I i3 k2 = I i2 k2 by exact ⟨h1, Eq.symm h1⟩
    exact Fin.le_antisymm h4 h5
  }
  {
    apply Finset.disjoint_filter.mpr
    intro k1 hk1 h2 h3
    apply h3
    have h4 : ∀ k, I i1 k ≤ I i2 k :=  monotone_1_of_simplex SC I hs i1 i2 h1.1
    have h5 : I i1 k1 < I i2 k1 := lt_of_le_of_ne (h4 k1) h2
    have h6 : (I i3 k1).1 ≤ (I i1 k1).1 + 1 := by {
      apply le_add_one_of_simplex _ _ hs
    }
    apply le_antisymm ( monotone_1_of_simplex SC I hs i2 i3 h1.2 k1)
    apply le_trans h6 h5
  }
}

lemma ccc_pos {m} I (hs : simplex SC m I) i1 i2 (h1 : i1 ≠ i2)
    : 0 < coord_change_count SC (I i1) (I i2) := by {
  unfold coord_change_count
  by_contra! h2
  apply h1
  apply hs.1
  simp only [ne_eq, nonpos_iff_eq_zero, Finset.card_eq_zero] at h2
  apply funext
  intro k
  rw [Finset.filter_eq_empty_iff] at h2
  simp only [Finset.mem_univ, Decidable.not_not, forall_const] at h2
  apply h2
}

noncomputable def ccc_fun {m} (I : Fin (m+1)→ SC.G) (i : Fin (m+1)) : Fin (SC.n + 1 )
    := ⟨ coord_change_count SC (I 0) (I i), by {
      refine Nat.lt_succ_of_le ?_
      exact card_finset_fin_le {i_1 | I 0 i_1 ≠ I i i_1}
    } ⟩

lemma ccc_fun_strict_mono {m} I (hs : simplex SC m I) :
    StrictMono (ccc_fun SC I) := by {
  intro i1 i2 h1
  unfold ccc_fun
  simp only [Fin.mk_lt_mk]
  have h3 : 0 ≤ i1 ∧ i1 ≤ i2 := ⟨ (Fin.zero_le i1), (Fin.le_of_lt h1) ⟩
  rw [ccc_add SC I hs 0 i1 i2 h3]
  simp only [lt_add_iff_pos_right, gt_iff_lt]
  apply ccc_pos SC I hs _ _ $ Fin.ne_of_lt h1
}

lemma ccc_fun_is_insert_index I (hs : simplex SC n1 I) :
    ∃ j, ccc_fun SC I = @insert_index SC n1 hn1 j := by {
  apply is_insert_index_of_strict_mono
  apply ccc_fun_strict_mono SC I hs
}

lemma ccc_fun_case_D_iff {m} I (hs : simplex SC m I) :
    case_D SC I ↔ ccc_fun SC I (Fin.last m) = Fin.last SC.n := by {
  have h1 : (ccc_fun SC I (Fin.last m) = Fin.last SC.n) ↔ ∀ k, I 0 k ≠ I (Fin.last m) k  := by {
    unfold ccc_fun coord_change_count
    rw [Fin.ext_iff]
    have h3 : SC.n = Fintype.card (Fin SC.n) := by {exact Eq.symm (Fintype.card_fin SC.n)}
    simp only [ne_eq, Fin.val_last]
    nth_rewrite 7 [h3]
    rw [Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  }
  apply Iff.trans _ h1.symm
  unfold case_D
  apply Iff.intro
  {
    intro h2 k1
    obtain ⟨i2, hi2⟩ := h2 k1 (I 0 k1)
    intro h3
    apply hi2
    apply le_antisymm
    {
      rw [h3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i2)
    }
    exact monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2) k1
  }
  {
    contrapose!
    intro h2
    obtain ⟨k2, ⟨q, hq⟩ ⟩ := h2
    use k2
    rw [hq, hq]
  }
}

lemma last_eq_first_add_one J (hs : simplex SC SC.n J)
    : ∀ k, (J (Fin.last SC.n) k).1 = (J 0 k).1 + 1 := by {
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  have h2 := (ccc_fun_case_D_iff SC J hs).mpr (h3 _)
  unfold case_D at h2
  intro k
  apply le_antisymm  (last_of_simplex SC J hs k)
  apply Nat.add_one_le_of_lt
  obtain ⟨j1, hj1⟩ := h2 k (J 0 k)
  have h4 := monotone_1_of_simplex SC J hs _ _ (Fin.le_last j1) k
  apply lt_of_lt_of_le _ h4
  apply lt_of_le_of_ne (monotone_1_of_simplex SC J hs _ _ (Fin.zero_le j1) k) hj1.symm
}

lemma delete_vertex_ccc_fun_match J (hs : simplex SC SC.n J) j1 j2
    ( h1 : ccc_fun SC (@delete_vertex SC n1 hn1 j1 J) = @insert_index SC n1 hn1 j2)
    : (j1 = 0 → j2 = Fin.last SC.n) ∧ (j1 ≠ 0 → j1 = j2) := by {
  let I := @delete_vertex SC n1 hn1 j1 J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by { exact h2.1}
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j1
  }
  have scnpos : 0 < SC.n := by omega
  by_cases h4 : j1 = 0
  {
    simp only [h4, forall_const, ne_eq, not_true_eq_false, IsEmpty.forall_iff, and_true]
    have h5 : I 0 = J 1 := by {
      unfold I delete_vertex insert_index
      congr!
      rw [h4]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add]
      simp only [Fin.val_one']
      refine Eq.symm (Nat.mod_eq_of_lt ?_)
      exact Nat.lt_add_of_pos_left scnpos
    }
    symm
    by_contra h6
    obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h6
    have h8 : (ccc_fun SC I i1).1 = SC.n := by {
      unfold I
      rw [h1, ← hi1]
      simp only [Fin.val_last]
    }
    unfold ccc_fun at h8
    simp only [h5] at h8
    unfold I delete_vertex at h8
    let c2 := coord_change_count SC (J 0) (J 1)
    have c2pos : 0 < c2 := by {
      apply ccc_pos _ _ hs
      simp only [ne_eq, Fin.zero_eq_one_iff, Nat.add_eq_right]
      omega
    }
    let j3 := @insert_index SC n1 hn1 j1 i1
    have h9 : (ccc_fun SC J j3).1 = c2 + SC.n:= by {
      simp only [← h8]
      apply ccc_add SC J hs
      simp only [Fin.zero_le, true_and]
      suffices h9 : j3 ≠ j1 by {
        rw [h4] at h9
        exact Fin.one_le_of_ne_zero h9
      }
      apply insert_index_ne
    }
    have h10 : c2 + SC.n ≤ SC.n := by {
      rw [←h9]
      exact Fin.is_le (ccc_fun SC J j3)
    }
    simp only [add_le_iff_nonpos_left, nonpos_iff_eq_zero] at h10
    omega
  }
  simp only [h4, IsEmpty.forall_iff, ne_eq, not_false_eq_true, forall_const, true_and]
  have h2 : I 0 = J 0 := by {
    unfold I delete_vertex
    congr!
    unfold insert_index
    simpa only [Fin.val_zero, Fin.val_pos_iff, zero_add, Fin.mk_eq_zero,
        ite_eq_left_iff, not_lt,Fin.le_zero_iff, one_ne_zero, imp_false]
  }
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  symm
  by_contra h5
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h5
  have h6 : ccc_fun SC I i1 = ccc_fun SC J j2 := by {
    unfold ccc_fun
    simp [h2]
    congr
    rw [hi1]
    rfl
  }
  rw [h1, h3 j2] at h6
  contrapose h6
  apply insert_index_ne
}

lemma case_D_iff_not_end_1 I (hs : simplex SC n1 I) j
    (h1 : ccc_fun SC I = @insert_index SC n1 hn1 j) :
    case_D SC I ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  rw [ccc_fun_case_D_iff SC I hs, h1]
  have h2 : j ≠ 0 := by {
    intro h3
    apply @insert_index_ne SC n1 hn1 j 0
    rw [←h1, h3]
    unfold ccc_fun coord_change_count
    simp only [ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty, Fin.zero_eta]
  }
  simp only [ne_eq, h2, not_false_eq_true, true_and]
  apply Iff.intro
  {
    intro h3 h4
    apply @insert_index_ne SC n1 hn1 j (Fin.last n1)
    rw [h3,h4]
  }
  {
    intro h3
    have h32 : Fin.last SC.n ≠ j := fun a ↦ h3 (Eq.symm a)
    obtain ⟨i2, hi2⟩  := @almost_surjective_of_insert_index SC n1 hn1 j (Fin.last SC.n) h32
    apply le_antisymm
    exact Fin.le_last (insert_index SC j (Fin.last n1))
    rw [hi2]
    have h4 := @insert_index_strict_mono SC n1 hn1 j
    rw [h4.le_iff_le]
    exact Fin.le_last i2
  }
}

lemma case_D_iff_not_end_2 J (hs : simplex SC SC.n J) j :
    case_D SC (@delete_vertex SC n1 hn1 j J) ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  let I := @delete_vertex SC n1 hn1 j J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by exact h2.1
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j
  }
  obtain ⟨j2, hj2⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hsI
  have h1 := @delete_vertex_ccc_fun_match SC n1 hn1 J hs j j2 hj2
  by_cases h2 : j = 0
  {
    rw [ccc_fun_case_D_iff SC I hsI]
    simp only [h2, ne_eq, not_true_eq_false, Fin.zero_eq_last_iff, false_and, iff_false]
    rw [←h1.1 h2, hj2]
    apply insert_index_ne
  }
  rw [@case_D_iff_not_end_1 SC n1 hn1 I hsI]
  rw [hj2, ← h1.2 h2]
}

lemma same_delete_index_eq_iff J1 J2 j
    (h1 : @delete_vertex SC n1 hn1 j J1 = @delete_vertex SC n1 hn1 j J2)
    : J1 = J2 ↔ J1 j = J2 j := by {
  apply Iff.intro (fun a ↦ congrFun a j)
  intro h2
  ext j2
  by_cases h3 : j2 = j
  rw [h3,h2]
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 j j2 h3
  rw [hi1]
  exact congrFun h1 i1
}

lemma case_D_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_D SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨ j1, hj1 ⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
  have h2 : j1 ≠ 0 ∧ j1 ≠ Fin.last SC.n := by {
    rw [←case_D_iff_not_end_1 SC I hs j1 hj1]
    exact h1
  }
  have h3 : ∃ (i1: Fin (n1 + 1)), i1.1 + 1 = j1.1 := by {
    obtain ⟨a, ha⟩ := Fin.exists_succ_eq_of_ne_zero h2.1
    rw [← ha]
    simp only [Fin.val_succ, Nat.add_right_cancel_iff]
    use ⟨ a.1, by {rw [hn1]; exact a.2}⟩
  }
  obtain ⟨ i1, hi1⟩ := h3
  have h32 : i1 ≤ i1 + 1 := by {
    refine Fin.le_of_lt ?_
    refine Fin.lt_add_one_iff.mpr ?_
    show i1.1 < n1
    have h3 := Fin.val_lt_last h2.2
    omega
  }
  have h11 := @surround_index SC n1 hn1 j1 i1 hi1 h2.2
  have h12 : @insert_index SC n1 hn1 j1 i1 ≤ j1 ∧ j1 ≤ @insert_index SC n1 hn1 j1 (i1+1) := by {
    rw [Fin.le_def, Fin.le_def, ←h11.2]
    apply And.intro
    rw [←h11.1]
    apply Nat.le_add_right
    apply Nat.le_add_right
  }
  have h3 : coord_change_count SC (I i1) (I (i1+1)) = 2 := by {
    have h3 : (@insert_index SC n1 hn1 j1 i1).1 + 2
        = (@insert_index SC n1 hn1 j1 (i1 +1)).1 := by {
      rw [← h11.2, ←h11.1]
    }
    have h4 : (ccc_fun SC I (i1+1)).1 = (ccc_fun SC I i1).1
        + coord_change_count SC (I i1) (I (i1 + 1)) := by {
      apply ccc_add SC I hs
      simp only [Fin.zero_le, true_and, h32]
    }
    rw [← hj1, h4 ] at h3
    simp only [Nat.add_left_cancel_iff] at h3
    exact h3.symm
  }
  have h4 : ∃ k1, ∃ k2, k1 ≠ k2 ∧ {k | I i1 k ≠ I (i1 +1) k} = {k1, k2} := by {
    unfold coord_change_count at h3
    rw [Finset.card_eq_two] at h3
    convert h3
    simp only [ne_eq]
    rw [←Finset.coe_eq_pair]
    simp only [Finset.coe_filter, Finset.mem_univ, true_and]
  }
  obtain ⟨k1, ⟨k2, h4⟩ ⟩ := h4
  have hk1 : I i1 k1 ≠ I (i1+1) k1 := by {
    have h5 := Set.mem_insert k1 {k2}
    rwa [←h4.2] at h5
  }
  have hk2 : I i1 k2 ≠ I (i1+1) k2 := by {
    have h5 : k2 ∈ ({k1, k2} : Set _) := Set.mem_insert_of_mem k1 rfl
    rwa [←h4.2] at h5
  }
  have h5 k3 : I i1 k3 ≠ I (i1+1) k3 → ∃ J3,
      I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3 := by {
    intro h21
    let ins : SC.G := fun k ↦ if k = k3 then I (i1 + 1) k else I i1 k
    obtain ⟨J3, hJ3⟩ := @insert_vertex SC n1 hn1 I ins j1
    have h6 : ∀ k, I i1 k ≤ ins k ∧ ins k ≤ I (i1+1) k := by {
      intro k
      unfold ins
      have h13 : I i1 k3 ≤ I (i1+1) k3 := monotone_1_of_simplex SC I hs _ _ h32 k3
      by_cases h12 : k = k3
      simp only [h12, ↓reduceIte, le_refl, and_true, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k3
      simp only [h12, ↓reduceIte, le_refl, true_and, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k
    }
    have h22 : J3 j1 k3 ≠ I i1 k3 := by {
      rw [hJ3.2]
      unfold ins
      simp only [↓reduceIte, ne_eq]
      exact h21.symm
    }
    have h23 : ∃ k4, k3 ≠ k4 ∧ I i1 k4 ≠ I (i1+1) k4 := by {
      by_cases h24 : k3 = k1
      use k2
      rw [h24]
      apply And.intro h4.1 hk2
      use k1
    }
    have h7 : ins ∉ Set.range I := by {
      intro h9
      obtain ⟨i2,hi2⟩ := h9
      rw [forall_and, ← hi2] at h6
      rw [← monotone_2_of_simplex _ _ hs,← monotone_2_of_simplex _ _ hs] at h6
      have h13 : i2 = i1 ∨ i2 = i1 + 1 := by {
        refine (WCovBy.le_and_le_iff ?_).mp h6
        apply And.intro h32
        intro i3 h33
        simp only [not_lt]
        exact Fin.add_one_le_of_lt h33
      }
      cases' h13 with h13 h13
      apply h22
      rw [hJ3.2, ←hi2, h13]
      obtain ⟨k4, hk4⟩ := h23
      apply hk4.2
      rw [←h13, hi2]
      unfold ins
      simp only [right_eq_ite_iff]
      intro h33
      exact False.elim $ hk4.1 h33.symm
    }
    use J3
    apply And.intro hJ3.1 (And.intro _ h22)
    apply @parent_simplex_case_D SC n1 hn1 I hs J3 _ _ hi1 hJ3.1
    rwa [hJ3.2]
    rwa [hJ3.2]
  }
  obtain ⟨J1, hJ1⟩ := h5 k1 hk1
  obtain ⟨J2, hJ2⟩ := h5 k2 hk2
  have h6 J3 : I = @delete_vertex SC n1 hn1 j1 J3 → is_face SC I J3
    → ∀ k, I i1 k ≤ J3 j1 k ∧ J3 j1 k ≤ I (i1+1) k := by {
    intro h14 h13 k3
    rw [h14]
    apply And.intro
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.1
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.2
  }
  have h7 J3 k3 : I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3
      → J3 j1 k3 = I (i1+1) k3 ∧ ∀ k4, k3 ≠ k4 → J3 j1 k4 = I i1 k4 := by {
    intro h9
    have h6 := h6 J3 h9.1 h9.2.1
    have h31 := h3
    rw [h9.1] at h31
    have h21 := ccc_add SC J3 h9.2.1.2.1 _ _ _ h12
    unfold delete_vertex at h31
    rw [h31] at h21
    have h22 c1 c2 : 2 = c1 + c2 → 0 < c2 → c1 ≤ 1 := by omega
    have h23 : coord_change_count SC (I i1) (J3 j1) ≤ 1 := by {
      rw [h9.1]
      apply h22 _ _ h21
      apply ccc_pos SC
      exact h9.2.1.2.1
      symm
      apply insert_index_ne
    }
    apply And.intro
    {
      apply le_antisymm (h6 k3).2
      rw [Fin.le_def]
      have h24 := le_add_one_of_simplex SC I hs (i1+1) i1 k3
      apply le_trans h24
      apply Fin.val_add_one_le_of_lt (lt_of_le_of_ne (h6 k3).1 h9.2.2.symm)
    }
    intro k4 hk4
    contrapose! h23
    refine Finset.one_lt_card_iff.mpr ?_
    use k3, k4
    simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    exact And.intro h9.2.2.symm ( And.intro h23.symm hk4)
  }
  refine Finset.card_eq_two.mpr ?_
  use J1, J2
  apply And.intro
  {
    have h71 := (h7 J1 k1 hJ1).2 k2 h4.1
    intro h9
    apply hJ2.2.2
    rw [←h9, h71]
  }
  apply subset_antisymm
  {
    intro J3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    intro hJ3
    have h14 := (@child_simplex_char SC n1 hn1 I J3 hJ3.2.1).mp hJ3
    obtain ⟨j2, hj2⟩ := h14
    rw [hj2] at hj1
    have h13 := @delete_vertex_ccc_fun_match SC n1 hn1 J3 hJ3.2.1 j2 j1 hj1
    have h15 := @case_D_iff_not_end_2 SC n1 hn1 J3 hJ3.2.1 j2
    rw [←hj2] at h15
    have h16 : j2 = j1 := h13.2 (h15.mp h1).1
    rw [h16] at hj2
    rw [same_delete_index_eq_iff SC J3 J1 j1, same_delete_index_eq_iff SC J3 J2 j1]
    have h71 := h7 J1 k1 hJ1
    have h72 := h7 J2 k2 hJ2
    have h18 : ∃ k5, J3 j1 k5 ≠ I i1 k5 := by {
      suffices h19 : J3 j1 ≠ I i1 by exact Function.ne_iff.mp h19
      intro h19
      apply @insert_index_ne SC n1 hn1 j1 i1
      apply hJ3.2.1.1
      rw [h19, hj2]
      rfl
    }
    obtain ⟨k5, hk5⟩ := h18
    have h73 := h7 J3 k5 ⟨hj2, ⟨ hJ3, hk5⟩ ⟩
    clear h15 h13
    have h19 : k5 = k1 ∨ k5 = k2 := by {
      have h21 : I i1 k5 ≠ I (i1+1) k5 := by {
        rw [←h73.1]
        exact hk5.symm
      }
      exact h4.2.subset h21
    }
    have h20 (J4 : _ → SC.G) : (J4 j1 k5 = I (i1+1) k5 ∧ ∀ k4, k5 ≠ k4 → J4 j1 k4 = I i1 k4)
        → J3 j1 = J4 j1:= by {
      intro h21
      apply funext
      intro k6
      by_cases h22 : k5 = k6
      rw [←h22,h21.1,h73.1]
      rw [h21.2 k6 h22, h73.2 k6 h22]
    }
    cases h19
    left
    rename_i h21
    apply h20
    rwa [h21]
    right
    rename_i h21
    apply h20
    rwa [h21]
    rw [←hJ2.1, ←hj2]
    any_goals exact hn1
    rw [←hJ1.1, ←hj2]
  }
  {
    refine Finset.insert_subset ?_ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ1.2.1
    simp only [Finset.singleton_subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ2.2.1
  }
}

lemma unique_const_ABC {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) k1 q1
    (h1 : ∀ i, I i k1 = q1): ∀ k2, k1 ≠ k2 → I 0 k2 ≠ I (Fin.last n1) k2 := by {
  intro k2 h3 h2
  let s : Finset (Fin SC.n) := {i | I 0 i ≠ I (Fin.last n1) i}
  have h4 : n1 ≤ s.card := by {
    obtain ⟨j, hj⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
    show n1 ≤ (ccc_fun SC I (Fin.last n1)).1
    rw [hj]
    unfold insert_index
    simp only [Fin.val_last]
    by_cases h11 : n1 < j.1
    simp only [h11, ↓reduceIte, le_refl]
    simp only [h11, ↓reduceIte, le_add_iff_nonneg_right, zero_le]
  }
  have h6 : 2 ≤ sᶜ.card := by {
    show 1 < sᶜ.card
    rw [Finset.one_lt_card]
    use k2
    unfold s
    simp only [ne_eq, Finset.compl_filter, Decidable.not_not, Finset.mem_filter,
        Finset.mem_univ,h2, and_self, true_and]
    use k1
    apply And.intro _ h3.symm
    rw [h1,h1]
  }
  have h7 := add_le_add h4 h6
  simp only [Finset.card_add_card_compl, Fintype.card_fin] at h7
  rw [←hn1,add_le_add_iff_left] at h7
  simp only [Nat.not_ofNat_le_one] at h7
}

lemma case_AC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hAC : q ≠ Fin.last SC.p)
    : ∃! J, I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J := by {
  have h1 k2 : I 0 k2 ≠ Fin.last SC.p := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hAC
      rw [←hABC 0,h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.le_last (I (Fin.last n1) k2)
  }
  let ins2 : SC.G := fun k ↦ (I 0 k) + 1
  have h2 k : (ins2 k).1 = (I 0 k).1 + 1 := by {
    apply Fin.val_add_one_of_lt
    rw [Fin.lt_last_iff_ne_last]
    exact h1 k
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 (Fin.last SC.n)
  have h3 : J1 (Fin.last SC.n) ≠ I (Fin.last n1) := by {
    intro h12
    have h11 : I 0 k1 = I 0 k1 + 1 := by {
      show I 0 k1 = ins2 k1
      rw [←hJ1.2, h12,hABC,hABC]
    }
    simp only [left_eq_add, Fin.one_eq_zero_iff, Nat.add_eq_right] at h11
    apply @p_ne_zero_of_cube SC n1 hn1
    simp only [Fin.last_eq_zero_iff, h11]
  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_AC SC I hs J1 (Fin.last SC.n) rfl hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    {
      rw [Fin.le_def, h2 k2]
      apply le_add_one_of_simplex SC I hs
    }
    rw [h2 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1)]
  rw [hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  rw [h5, h2 k1]
  suffices h6 : I 0 = J2 0 by {rw [h6]}
  rw [hJ2.1]
  unfold delete_vertex insert_index
  congr!
  simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
    not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
  rw [←hn1]
  omega
}

lemma case_B_not_last I (h1 : case_B SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I 0 = J 0 := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    congr!
    simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
        not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
    rw [←hn1]
    omega
  }
  have h5 := (J (Fin.last SC.n) k1).is_le
  rw [h3 k1,←h4,hk1 0] at h5
  contrapose! h5
  exact lt_add_one SC.p
}

lemma case_BC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hBC : q ≠ 0)
    : ∃! J, I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J := by {
  have h1 k2 : I (Fin.last n1) k2 ≠ 0 := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hBC
      rw [←hABC (Fin.last n1),h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.zero_le (I 0 k2)
  }
  let ins2 : SC.G := fun k ↦ (I (Fin.last n1) k) - 1
  have h22 k := Fin.val_sub_one_of_ne_zero (h1 k)
  have h21 k : (ins2 k).1 + 1 = (I (Fin.last n1) k).1  := by {
    rw [h22]
    apply Nat.sub_one_add_one ( Fin.val_ne_zero_iff.mpr (h1 k))
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 0
  have h3 : J1 0 ≠ I 0 := by {
    intro h12
    have h11 : (ins2 k1).1 + 1 = ins2 k1 := by {
      rw [h21 k1, hABC, ←hJ1.2,h12,hABC]
    }
    simp only [Nat.add_eq_left, one_ne_zero] at h11
  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_BC SC I hs J1 hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    rw [Fin.le_def, ←add_le_add_iff_right 1, h21 k2]
    exact le_add_one_of_simplex SC I hs (Fin.last n1) 0 k2
    rw [h21 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1), hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  have h6 : I (Fin.last n1) = J2 (Fin.last SC.n) := by {
    rw [hJ2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
    congr!
  }
  rw [←h6, ←h21 k1] at h5
  omega
}

lemma zero_ne_last {hn1 : n1 + 1 = SC.n} : 0 ≠ Fin.last SC.n := by {
  simp only [ne_eq, Fin.zero_eq_last_iff]
  rw [←hn1]
  omega
}

lemma case_A_not_zero I (h1 : case_A SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I (Fin.last n1) = J (Fin.last SC.n) := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
    congr!
  }
  apply Nat.zero_ne_add_one (J 0 k1).1
  rw [←h3 k1,← h4,hk1]
  rfl
}

lemma case_ABC_count_disj {hn1 : n1 + 1 = SC.n} I k1 q
    (hABC : ∀ i, I i k1 = q) : Finset.card { J | is_face SC I J}
    = Finset.card {J | I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J}
    + Finset.card {J | I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J} := by {
  have hnd : ¬ case_D SC I := by {
    contrapose! hABC
    exact hABC k1 q
  }
  rw [←Finset.card_union_of_disjoint]
  congr
  ext J
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  apply Iff.intro
  {
    intro h1
    simp only [h1, and_true]
    rw [child_simplex_char] at h1
    obtain ⟨j1, hj1⟩ := h1
    have h2 := @case_D_iff_not_end_2 SC n1 hn1 J h1.2.1 j1
    rw [hj1,h2] at hnd
    have h3 := Decidable.or_iff_not_not_and_not.mpr hnd
    cases' h3 with h3 h3
    rw [hj1,h3]
    exact Or.inl rfl
    rw [hj1,h3]
    exact Or.inr rfl
    · exact hn1
    · exact h1.2.1
  }
  {
    intro h1
    rw [←or_and_right] at h1
    exact h1.2
  }
  apply Finset.disjoint_filter.mpr
  intro J h1 h2 h3
  apply @zero_ne_last SC n1 hn1
  apply @delete_vertex_inj SC n1 hn1 J h2.2.2.1
  rw [←h2.1,←h3.1]
}

lemma case_C_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_C SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨k1,q, h1⟩  := h1
  have h2 := @case_AC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.2
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.1
  rw [Fintype.existsUnique_iff_card_one] at h2 h3
  rw [case_ABC_count_disj SC I k1 q h1.2,h2,h3]
  exact hn1
}

lemma case_B_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_B SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 _ h1 h4
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 (Fin.last SC.p) h1, h3]
  simp only [Nat.add_eq_left]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_B_not_last SC I h2
  exact hn1
}

lemma case_A_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_A SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_AC_ex_unique SC n1 hn1 I hs k1 _ h1 h4.symm
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 0 h1, h3]
  simp only [Nat.add_eq_right]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_A_not_zero SC I h2
  exact hn1
}

end cases_ABCD

lemma boundary_is_A_or_B {hn1 : n1 + 1 = SC.n} I (hbf : @is_boundary_face SC n1 I)
    : case_A SC I ∨ case_B SC I := by {
  have hs : simplex SC n1 I := by {
    obtain ⟨J,hJ⟩ := hbf
    exact hJ.1.1
  }
  unfold is_boundary_face at hbf
  rw [Fintype.existsUnique_iff_card_one] at hbf
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  cases' h1 with h1 h1
  assumption
  cases' h1 with h1 h1
  rw [@case_C_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
  rw [@case_D_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
}

lemma case_B_boundary {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I)
    (h1 : case_B SC I) : is_boundary_face SC I :=
  (Fintype.existsUnique_iff_card_one _).mpr (@case_B_parent_count SC n1 hn1 I hs h1)

lemma parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) :
    Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} ∈ {c | c = 1 ∨ c = 2} := by {
  simp only [Set.mem_ofPred_eq]
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  cases' h1 with h1 h1
  left
  cases' h1 with h2 h2
  exact @case_A_parent_count SC n1 hn1 I hs h2
  exact @case_B_parent_count SC n1 hn1 I hs h2
  right
  cases' h1 with h2 h2
  exact @case_C_parent_count SC n1 hn1 I hs h2
  exact @case_D_parent_count SC n1 hn1 I hs h2
}

end

section

open Classical

section completeness

lemma complete_simplex_iff {SC} m I(hs : simplex SC m I) :
    complete_simplex SC m I ↔ ∀ c, c ≤ m → ∃ i, SC.RL (I i) = c := by {
  apply Iff.intro
  {
    intro h1 c hc
    rwa [← Set.mem_range, h1.2, Set.mem_ofPred_eq]
  }
  {
    intro c1
    apply And.intro hs
    refine Set.toFinset_inj.mp ?_
    refine (Finset.eq_iff_card_ge_of_superset ?_).mp ?_
    {
      simp only [Set.toFinset_range, Set.toFinset_subset, Finset.coe_image, Finset.coe_univ,
        Set.image_univ]
      intro c hc
      simp only [Set.mem_range, c1 c hc]
    }
    let f1 := fun (j : ℕ ) ↦ SC.RL (I (Fin.ofNat _ j))
    apply Finset.card_le_card_of_surjOn f1
    intro j h1
    simp only [Set.toFinset_range, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range] at h1
    obtain ⟨ i, hi⟩ := h1
    use i
    simp only [Set.coe_toFinset, Set.mem_ofPred_eq]
    apply And.intro (Fin.is_le i)
    unfold f1
    rw [← hi]
    simp only [Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
  }
}

lemma rl_inj_of_complete {SC} m I (hcs : complete_simplex SC m I):
    ∀ i1 i2, SC.RL (I i1) = SC.RL (I i2) → i1 = i2 := by {
  let f1 : Fin (m+1) → Fin (m+1) := fun j ↦ Fin.ofNat _ (SC.RL (I j))
  suffices h1 : Function.Injective f1 by {
    intro i1 i2 h2
    apply h1
    unfold f1
    rw [h2]
  }
  have h2 := hcs.2
  apply Function.Surjective.injective_of_finite
  rfl
  rw [complete_simplex_iff _ _ hcs.1] at hcs
  intro c
  obtain ⟨a, ha⟩ := hcs c (Fin.is_le c)
  use a
  unfold f1
  rw [ha]
  exact Fin.cast_val_eq_self c
}

lemma char_complete_face {SC n1 hn1} I J (hs : simplex SC SC.n J) :
    complete_simplex SC n1 I ∧ is_face SC I J
    ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J
    ∧ ∀ (c:ℕ ), c ≤ n1 → ∃ i2, i2 ≠ i ∧ SC.RL (J i2) = c := by {
  apply Iff.intro
  {
    rw [child_simplex_char]
    intro h1
    obtain ⟨i, hi1 ⟩ := h1.2
    use i
    apply And.intro hi1
    intro c hc
    have h2 := (complete_simplex_iff n1 I h1.1.1).mp h1.1 c hc
    obtain ⟨j, hj⟩ := h2
    rw [← hj, hi1]
    unfold delete_vertex
    use @insert_index SC n1 hn1 i j
    apply And.intro _ rfl
    apply insert_index_ne
    exact hn1
    exact hs
  }
  {
    intro h1
    obtain ⟨i, hi1 ⟩ := h1
    have hface : is_face SC I J := by {
      rw [child_simplex_char]
      use i
      exact hi1.1
      exact hs
    }
    apply And.intro _ hface
    rw [complete_simplex_iff n1 I hface.1]
    intro c hc
    obtain ⟨i2, hi2⟩ := hi1.2 c hc
    have h3 := @almost_surjective_of_insert_index SC n1 hn1 i i2 hi2.1
    obtain ⟨j, hj⟩ := h3
    use j
    rw [hi1.1, ← hi2.2, hj]
    rfl
  }
}

lemma complete_child_uniq {SC n1} {hn1 : n1 + 1 = SC.n} J (hcs : complete_simplex SC SC.n J) :
    ∃! (I : Fin (n1+1) → SC.G), complete_simplex SC n1 I ∧ is_face SC I J := by {
  have h4 : ∃ i, SC.RL (J i) = SC.n := by {
    rw [← Set.mem_range, hcs.2]
    simp only [Set.mem_ofPred_eq, le_refl]
  }
  obtain ⟨ i, hi⟩ := h4
  let I := @delete_vertex SC n1 hn1 i J
  have hs2 : simplex SC n1 I := by {
    apply delete_vertex_simplex
    exact hcs.1
  }
  use I
  have h1 : complete_simplex SC n1 I ∧ is_face SC I J := by
  {
    rw [@char_complete_face SC n1 hn1 _ _ hcs.1]
    use i
    apply And.intro rfl
    rw [complete_simplex_iff] at hcs
    {
      intro c hc
      have h3 : c ≤ SC.n := by omega
      obtain ⟨i2, hi2 ⟩ := hcs c h3
      use i2
      apply And.intro _ hi2
      intro h4
      rw [h4, hi, ← hn1] at hi2
      rw [← hi2] at hc
      revert hc
      simp only [add_le_iff_nonpos_right, nonpos_iff_eq_zero, one_ne_zero, imp_self]
    }
    {
      exact hcs.1
    }
  }
  simp only
  apply And.intro h1
  intro I2 h2
  rw [@char_complete_face SC n1 hn1 _ _ hcs.1] at h2
  obtain ⟨ i2, hi2 ⟩ := h2
  have h2 : SC.RL (J i2) = SC.n := by {
    let c2 := SC.RL (J i2)
    suffices h3 : ¬ (c2 ≤ n1) by {
      apply le_antisymm (SC.rl_proper (J i2)).1
      omega
    }
    intro h2
    obtain ⟨i3, hi3⟩ := hi2.2 c2 h2
    apply hi3.1
    apply rl_inj_of_complete SC.n J hcs
    exact hi3.2
  }
  suffices h3 : i2 = i by {
    rw [hi2.1, h3]
  }
  apply rl_inj_of_complete SC.n J hcs
  rw [h2]
  exact (Eq.symm hi)
}

lemma incomplete_childs {SC n1} {hn1 : n1 + 1 = SC.n} J (hs : simplex SC SC.n J)
    (hnc : ¬ complete_simplex SC SC.n J):
    Even (Finset.card { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}) := by {
  let S : Finset _:= { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}
  let c := S.card
  suffices h1 : c > 0 → c = 2 by {
    suffices h2 : Even c by {exact h2}
    by_cases h3 : c > 0
    rw [h1 h3]
    exact even_two
    use 0
    omega
  }
  intro cpos
  have h1 : Finset.Nonempty S := by {
    apply Finset.card_ne_zero.mp
    omega
  }
  obtain ⟨I1, h1 ⟩ := h1
  have hI1S := h1
  unfold S at h1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
  obtain ⟨i1, hi1 ⟩ := (@char_complete_face SC n1 hn1 I1 J hs).mp h1
  apply Finset.card_eq_two.mpr
  have h2 : SC.RL (J i1) ≤ n1 := by {
    by_contra h3
    apply hnc
    rw [complete_simplex_iff _ _ hs]
    intro c hc
    by_cases h4 : c ≤ n1
    {
      obtain ⟨i2, hi2 ⟩ := hi1.2 c h4
      use i2
      exact hi2.2
    }
    {
      use i1
      have h6 : c = SC.n := le_antisymm hc (le_of_eq_of_le hn1.symm (not_le.mp h4))
      rw [h6]
      apply le_antisymm (SC.rl_proper (J i1)).1
      exact le_of_eq_of_le hn1.symm (not_le.mp h3)
    }
  }
  obtain ⟨i2, hi2⟩ := hi1.2 (SC.RL (J i1)) h2
  let I2 := @delete_vertex SC n1 hn1 i2 J
  have hI2S : I2 ∈ S := by {
    unfold S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [@char_complete_face SC n1 hn1 I2 J hs]
    use i2
    apply And.intro rfl
    intro c hc
    obtain ⟨i3, hi3⟩ := hi1.2 c hc
    by_cases h4 : i3 = i2
    {
      use i1
      rw [← hi3.2,h4, hi2.2]
      exact And.intro hi2.1.symm rfl
    }
    {
      use i3
      exact And.imp_left (fun a ↦ h4) hi3
    }
  }
  use I1, I2
  apply And.intro
  {
    intro h3
    apply hi2.1
    apply @delete_vertex_inj SC n1 hn1 J hs
    rw [← hi1.1, h3]
  }
  ext I3
  simp only [Finset.mem_insert, Finset.mem_singleton]
  apply Iff.intro
  {
    intro h3
    unfold S at h3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
    have h31 := h3
    rw [@char_complete_face SC n1 hn1 I3 J hs] at h3
    obtain ⟨ i3, hi3 ⟩ := h3
    by_contra h4
    simp only [not_or] at h4
    rw [hi1.1] at h4
    have h7 : ∀ i4, ¬ (I3 = @delete_vertex SC n1 hn1 i4 J) → i4 ≠ i3 := by {
      intro i4 h8 h9
      apply h8
      rw [hi3.1, h9]
    }
    have h5 := @almost_surjective_of_insert_index SC n1 hn1 i3
    obtain ⟨ k1, hk1 ⟩ := h5 i1 (h7 i1 h4.1)
    obtain ⟨ k2, hk2 ⟩ := h5 i2 (h7 i2 h4.2)
    apply hi2.1
    suffices h7 : k1 = k2 by {
      rw [hk1, hk2, h7]
    }
    apply rl_inj_of_complete n1 I3 h31.1
    rw [hi3.1]
    unfold delete_vertex
    rw [← hk1, ← hk2]
    exact hi2.2.symm
  }
  {
    intro h5
    cases h5
    rename_i h9
    rwa [h9]
    rename_i h9
    rwa [h9]
  }
}

lemma complete_boundary_face_last {SC n1} {hn1 : n1 + 1 = SC.n} (I : Fin (n1 + 1) → SC.G)
    (hcbf : complete_boundary_face SC I) :
    ∀ i, ∀ j, j.1 + 1 = SC.n →  (I i j).1 = SC.p := by {
  intro i j hj
  revert i
  have h3 := @boundary_is_A_or_B SC n1 hn1 I hcbf.1
  have h1 : j.1 = n1 := by omega
  have h4 : ∀ n2, n2 ≤ n1 → ∃ i, SC.RL (I i) = n2 := by {
    intro n2 hn2
    rw [← Set.mem_range, hcbf.2.2]
    simp only [Set.mem_ofPred_eq, hn2]
  }
  have h6 (j2 : Fin SC.n) : j2.1 ≤ n1 := by omega
  cases h3
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    exfalso
    obtain ⟨i, hi⟩ := h4 j2.1 (h6 j2)
    have h5 := ((SC.rl_proper (I i)).2 j2).1 (hj2 i)
    exact h5 hi
  }
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    have hj3 i : (I i j2).1 = SC.p := by {
      rw [hj2 i]
      exact Fin.val_last SC.p
    }
    suffices h3 : j = j2 by {
      intro i
      rw [h3, hj3 i]
    }
    have h3 := SC.rl_proper
    obtain ⟨i, hi⟩ := h4 n1 (Nat.le_refl n1)
    have h5 := ((SC.rl_proper (I i)).2 j2).2 (hj3 i)
    rw [hi] at h5
    ext
    rw [h1]
    exact Nat.le_antisymm h5 (h6 j2)
  }
}

end completeness

section handshake

variable {A B : Type*}

variable [Fintype A] [Fintype B]

lemma handshake_3 (r : A → B → Prop) (c : A → Prop)
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    : Odd (Finset.card {a | c a}) ↔ Odd (∑ a, Finset.card {b | r a b}) := by {
  rw [Finset.odd_sum_iff_odd_card_odd]
  rw [iff_eq_eq]
  congr
  ext a
  exact h1 a
}

lemma handshake_2 (r : A → B → Prop)
    (c : A → Prop) (d : B → Prop)
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    (h2 : ∀ b, d b ↔ Odd (Finset.card {a | r a b})) :
    Odd (Finset.card {a | c a}) → Odd (Finset.card {b | d b}) := by {
  intro h3
  have h5 : ∑ a, Finset.card {b | r a b} = ∑ b, Finset.card {a | r a b} := by {
    apply Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
  }
  let r2 b a := r a b
  rw [handshake_3 r2 d h2, ←h5]
  rwa [←handshake_3 r c h1]
}

lemma handshake_1 (r : A → B → Prop)
    (c1 c2 c3: A → Prop) (d1 d2: B → Prop)
    (h1 : ∀ b, d1 b → ∃! a, c2 a ∧ r a b)
    (h2 : ∀ b, d2 b → ¬ d1 b → Even (Finset.card { a | c2 a ∧ r a b}))
    (h3 : ∀ a, c3 a → Finset.card { b | r a b} ∈ {c | c = 1 ∨ c = 2})
    (h5 : ∀ a, c1 a ↔ (∃! b, r a b) ∧ c2 a)
    (h6 : ∀ a, c2 a → c3 a) (h7 : ∀ b, ∀ a, r a b → d2 b)
    : Odd (Finset.card {a : A | c1 a}) → Odd (Finset.card {b : B | d1 b}) := by {
  let r2 a b := c2 a ∧ r a b
  apply handshake_2 r2
  {
    intro a
    rw [h5]
    by_cases p1 : c2 a
    unfold r2
    simp only [p1, and_true, true_and]
    rw [Fintype.existsUnique_iff_card_one]
    apply Iff.intro
    {
      intro p2
      use 0
      rwa [mul_zero, zero_add]
    }
    {
      intro p2
      have p3 := h3 a (h6 a p1)
      simp only [Set.mem_ofPred_eq] at p3
      cases p3
      rename_i p4
      exact p4
      rename_i p4
      rw [p4] at p2
      exfalso
      revert p2
      simp only [imp_false, Nat.not_odd_iff_even, even_two]
    }
    {
      unfold r2
      simp only [p1, and_false, false_and, Finset.filter_false, Finset.card_empty, Nat.not_odd_zero]
    }
  }
  {
    intro b
    by_cases p1 : d1 b
    {
      simp only [p1, true_iff]
      use 0
      rw [mul_zero, zero_add]
      rw [← Fintype.existsUnique_iff_card_one]
      exact h1 b p1
    }
    {
      simp only [p1, false_iff]
      intro p2
      have p5 : Finset.Nonempty {a | r2 a b} := by {
        have p3 : Odd (Finset.card { a | r2 a b}) := by {
          convert p2
        }
        apply Finset.card_ne_zero.mp
        intro p4
        revert p3
        rw [p4]
        simp only [Nat.not_odd_zero, imp_self]
      }
      have p3 : d2 b := by {
        obtain ⟨a, p6⟩ := p5
        apply h7 b a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at p6
        exact p6.2
      }
      revert p2
      have p4 := h2 b p3 p1
      simp only [imp_false, Nat.not_odd_iff_even]
      convert p4
    }
  }
}

end handshake

lemma odd_of_boundary_faces SC {n1} {hn1 : n1 + 1 = SC.n}:
    Odd (Finset.card { I : Fin (n1 + 1) → SC.G | complete_boundary_face SC I})
    → Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  apply handshake_1 (is_face SC)
  apply @complete_child_uniq SC n1 hn1
  apply @incomplete_childs SC n1 hn1
  apply @parent_count SC n1 hn1
  {
    intro I
    rfl
  }
  exact fun _ h1 ↦ h1.1
  exact fun _ _ h1 ↦ h1.2.1
}

section induction_step

variable (SC : SpernerCube)

variable {n1 : ℕ}

def child_map (v : Fin n1 → Fin (SC.p+1) ) : SC.G := fun i ↦
  match n1 with
  | 0 => Fin.last SC.p
  | Nat.succ _ => if i.1 + 1 = SC.n then Fin.last SC.p else v (Fin.ofNat _ i.1)

lemma child_map_last (v : Fin n1 → Fin (SC.p +1 ))
    : ∀ j, j.1 + 1 = SC.n → child_map SC v j = SC.p := by {
  intro j hj
  unfold child_map
  cases n1
  rfl
  simp only [hj, ↓reduceIte, Fin.val_last]
}

lemma child_map_applied [NeZero SC.n] {hn1 : n1 + 1 = SC.n} (v : Fin n1 → Fin (SC.p + 1))
    : ∀ (i : Fin n1), child_map SC v (Fin.ofNat _ i.1) = v i := by {
  intro i
  dsimp only [child_map]
  cases n1
  exact Fin.elim0 i
  rename_i n2
  simp only [Nat.succ_eq_add_one]
  have h5 : i.1 + 1 < SC.n := by omega
  have h2 : i.1 < SC.n := by omega
  have h3 := Fin.val_cast_of_lt h2
  rw [Fin.ofNat_eq_cast, h3]
  have h6 : i.1 + 1 ≠ SC.n := by omega
  simp only [h6, ↓reduceIte, Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
}

lemma child_map_inj {hn1 : n1 + 1 = SC.n }: Function.Injective (@child_map SC n1) := by {
  intro v1 v2 h1
  ext i
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  rw [← child_map_applied SC v1]
  rw [← child_map_applied SC v2]
  rwa [h1]
  exact hn1
}

lemma child_map_surj_on {hn1 : n1 + 1 = SC.n} w
    (h1 : ∀ j, j.1 + 1 = SC.n → w j = SC.p)
    : ∃ v, @child_map SC n1 v = w := by {
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  let v2 : Fin n1 → Fin (SC.p +1) := fun i ↦ w (Fin.ofNat _ i.1)
  use v2
  apply funext
  intro i
  unfold child_map
  cases n1
  {
    simp only
    have h2 := h1 0
    simp only [Fin.val_zero, zero_add] at h2 hn1
    have h3 : i = 0 := by {
      have h4 := i.2
      simp only [← hn1] at h4
      ext
      simp only [Fin.val_zero]
      exact Nat.lt_one_iff.mp h4
    }
    rw [h3]
    exact Fin.eq_of_val_eq (id (Eq.symm (h2 hn1)))
  }
  {
    rename_i n2
    have h2 := h1 i
    by_cases h3 : i.1 +1 = SC.n
    {
      simp only [h3, ↓reduceIte]
      exact Eq.symm (Fin.eq_of_val_eq (h1 i h3))
    }
    simp only [h3, ↓reduceIte, Nat.succ_eq_add_one]
    unfold v2
    congr
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt]
    exact Fin.cast_val_eq_self i
    have h4 := i.2
    simp only [← hn1] at h3 h4
    omega
  }
}

def child_cube {hn1 : n1 + 1 = SC.n}: SpernerCube where
  n := n1
  p := SC.p
  RL := fun v ↦ SC.RL (child_map SC v)
  rl_proper := by {
    intro v
    have h0 : NeZero SC.n := by {
      rw [← hn1]
      exact instNeZeroNatHAdd_1
    }
    have h1 := child_map_last SC v
    have h2 := SC.rl_proper (child_map SC v)
    apply And.intro
    {
      have h3 := (h2.2 (Fin.ofNat _ n1)).2
      have h4 : n1 < SC.n := by omega
      simp only [Fin.ofNat_eq_cast] at h3
      rw [Fin.val_cast_of_lt h4] at h3
      apply h3
      apply child_map_last
      rw [Fin.val_cast_of_lt h4]
      exact hn1
    }
    intro i
    have h3 := h2.2 (Fin.ofNat _ i.1)
    rw [child_map_applied] at h3
    have h4 : (Fin.ofNat SC.n i.1).1 = i.1 := by {
      apply Fin.val_cast_of_lt
      omega
    }
    rwa [h4] at h3
    exact hn1
  }

end induction_step

lemma induction_start (SC : SpernerCube) (h0 : 0 = SC.n)
    : Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  use 0
  simp only [mul_zero, zero_add]
  rw [←Fintype.existsUnique_iff_card_one]
  let b : SC.G := fun _ ↦ 0
  let a : Fin (SC.n + 1) → SC.G := fun _ ↦ b
  use a
  simp only
  have h1 (x : Fin (SC.n+1)) : x = 0 := by {
    ext
    simp only [Fin.val_zero]
    rw [← Nat.lt_one_iff]
    apply Fin.val_lt_of_le x
    rw [←h0]
  }
  have hf (j : Fin SC.n) : False := by {
    apply Fin.elim0
    rwa [h0]
  }
  apply And.intro
  apply And.intro
  apply And.intro
  {
    intro x1 x2 _
    rw [h1 x1, h1 x2]
  }
  {
    intro i hi j
    exact False.elim ( hf j )
  }
  {
    ext i
    simp only [← h0]
    simp only [Set.mem_range, nonpos_iff_eq_zero, Set.ofPred_eq_eq_singleton, Set.mem_singleton_iff]
    have h3 : ∀ c, SC.RL (a c) = 0 := by {
      intro c
      have h2 := (SC.rl_proper (a c)).1
      simp only [← h0] at h2
      omega
    }
    apply Iff.intro
    {
      intro h2
      cases h2
      rename_i c hc
      rw [h3 c] at hc
      exact (Eq.symm hc)
    }
    {
      intro hi0
      use 0
      rw [hi0]
      exact h3 0
    }
  }
  {
    intro a2 h2
    ext i
    apply funext
    intro j
    exact False.elim ( hf j )
  }
}

theorem strong_cubical_sperner (k: ℕ ) : ∀ (SC : SpernerCube), k = SC.n →
    Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  induction' k with k hind
  {
    intro SC hk
    exact induction_start SC hk
  }
  {
    intro SC1 hk1
    apply @odd_of_boundary_faces SC1 k hk1
    let SC2 := @child_cube SC1 k hk1
    have hnz : NeZero SC1.n := by {
      rw [← hk1]
      exact instNeZeroNatHAdd_1
    }
    have h2 : Odd (Finset.card { I : Fin (k+1) → SC2.G | complete_simplex SC2 SC2.n I}) :=
      hind SC2 rfl
    apply Eq.mpr _ h2
    apply congrArg
    let f1 : SC2.G → SC1.G := child_map SC1
    let f2 : (Fin (k+1)→ SC2.G) → (Fin (k+1)→ SC1.G) := fun a ↦ fun b ↦ f1 (a b)
    have hf1inj : Function.Injective f1 := by {
      apply child_map_inj SC1
      rw [← hk1]
      rfl
    }
    symm
    have hcomp I : complete_boundary_face SC1 (f2 I) ↔ complete_simplex SC2 SC2.n I := by {
      unfold complete_boundary_face complete_simplex
      have h_last j k: j.1 + 1 = SC1.n → f2 I k j = SC1.p := by {
        apply child_map_last
      }
      have h_bf : simplex SC1 k (f2 I) ↔ is_boundary_face SC1 (f2 I) ∧ simplex SC1 k (f2 I):= by {
        simp only [iff_and_self]
        intro hs
        apply @case_B_boundary SC1 k hk1
        exact hs
        use (Fin.ofNat _ k)
        intro i
        ext
        apply h_last
        simp [← hk1]
      }
      rw [← and_assoc, ←h_bf]
      have h3 : SC2.n = k := rfl
      apply and_congr
      apply and_congr
      {
        apply Iff.intro
        {
          intro h4 i1 i2 h5
          exact h4 (congrArg f1 h5)
        }
        {
          intro h4 i1 i2 h5
          apply h4
          apply hf1inj h5
        }
      }
      {
        simp only [h3]
        apply forall₂_congr
        intro i hi1
        apply Iff.intro
        {
          intro h4 j
          have h6 k : (f2 I k (Fin.ofNat _ j.1)) = (I k j) := by {
            unfold f2
            apply child_map_applied
            rw [← hk1]
            rfl
          }
          have h7 := h4 (Fin.ofNat _ j.1)
          rw [h6, h6, h6, h6] at h7
          exact h7
        }
        {
          intro h4 j
          by_cases h5 : j.1 + 1 = SC1.n
          {
            rw [h_last, h_last, h_last, h_last]
            simp only [le_refl, le_add_iff_nonneg_right, zero_le,
              and_self]
            repeat' exact h5
          }
          {
            have h7 : j.1 < SC2.n := by {
              rw [h3]
              have h6 := j.2
              simp only [← hk1] at h5 h6
              omega
            }
            have hn02 : NeZero SC2.n := by {
              exact NeZero.of_gt hi1
            }
            let j2 : Fin SC2.n := (Fin.ofNat _ j.1)
            have h8 : j = (Fin.ofNat _ j2.1) := by {
              unfold j2
              simp only [Fin.ofNat_eq_cast,]
              rw [Fin.val_cast_of_lt]
              exact Eq.symm (Fin.cast_val_eq_self j)
              exact h7
            }
            have h6 k : (f2 I k j) = (I k j2) := by {
              unfold f2
              rw [h8]
              apply child_map_applied
              exact hk1
            }
            rw [h6, h6, h6, h6]
            exact h4 j2
          }
        }
      }
      exact Eq.congr_right rfl
    }
    apply Finset.card_nbij f2
    {
      intro I hI
      have hI' : complete_simplex SC2 SC2.n I :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hI)).2
      exact Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcomp I).mpr hI'⟩)
    }
    {
      intro I1 h41 I2 h42 h5
      ext i
      apply hf1inj
      exact congrFun h5 i
    }
    {
      simp only [Finset.coe_filter, Finset.mem_univ, true_and]
      intro J
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      intro h3
      have h4 : ∃ I, f2 I = J := by {
        suffices h6 : ∀ i, ∃ ii, f1 ii = J i by {
          obtain ⟨I, h5⟩  := axiomOfChoice h6
          use I
          ext i
          exact h5 i
        }
        intro i
        have h5 := @child_map_surj_on SC1 k hk1
        apply h5
        exact @complete_boundary_face_last SC1 k hk1 J h3 i
      }
      obtain ⟨I, h4⟩ := h4
      use I
      simp only [h4, and_true]
      exact Set.mem_ofPred.mpr ((hcomp I).mp (h4 ▸ h3))
    }
  }

}

theorem weaker_cubical_sperner SC : ∃ I, complete_simplex SC SC.n I := by {
  have h1 := strong_cubical_sperner SC.n SC rfl
  obtain ⟨k1, hk1⟩ := h1
  have h2 : 0 < 2 * k1 + 1 := by omega
  rw [←hk1, Finset.card_pos] at h2
  obtain ⟨I, hI1⟩ := h2
  use I
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI1
  exact hI1
}

end

section

open Classical

variable {n : ℕ}

def unit_cube := { v : Fin n → ℝ | 0 ≤ v ∧ v ≤ 1 }

noncomputable def rl_point {f : @unit_cube n → @unit_cube n} (x : @unit_cube n) : ℕ :=
  match (Finset.min { i | (f x).1 i < x.1 i ∨ x.1 i = 1}) with
    | some k => k.1
    | none => n

lemma reduced_label_props_1 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n)
    : @rl_point n f x ≤ n ∧ ∀ k,
    (@rl_point n f x = k.1 → (f x).1 k < x.1 k ∨ x.1 k = 1)
    ∧ ((f x).1 k < x.1 k ∨ x.1 k = 1 → @rl_point n f x ≤ k.1) := by {
  let s : Finset (Fin n) := {i | (f x).1 i < x.1 i ∨ x.1 i = 1}
  let minval := Finset.min s
  let rlp := match minval with
    | some k => k.1
    | none => n
  by_cases he : s = ∅
  {
    have h1 : @rl_point n f x = n := by {
      show rlp = n
      unfold rlp minval
      rw [he]
      simp only [Finset.min_empty]
    }
    rw [h1]
    simp only [le_refl, true_and]
    intro k
    have h2 : n ≠ k.1 := by omega
    simp only [h2, IsEmpty.forall_iff, true_and]
    intro h3
    have h4 : k ∈ s := by {
      unfold s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact h3
    }
    rw [he] at h4
    simp only [Finset.notMem_empty] at h4
  }
  have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty hne
  have h1 : @rl_point n f x = m.1 := by {
    show rlp = m.1
    unfold rlp minval
    rw [hm]
  }
  rw [h1]
  simp only [Fin.is_le', Fin.val_fin_le, true_and]
  intro k1
  apply And.intro
  {
    intro h2
    suffices h3 : k1 ∈ s by {
      unfold s at h3
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
      exact h3
    }
    apply Finset.mem_of_min
    rw [hm]
    simp only [WithTop.coe_eq_coe]
    ext
    exact h2
  }
  {
    intro h2
    have h3 : k1 ∈ s := by {
      unfold s
      simp only [Finset.mem_filter, Finset.mem_univ, h2, and_self]
    }
    exact Finset.min_le_of_eq h3 hm
  }
}

lemma reduced_label_props_2 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n)
    : @rl_point n f x ≤ n ∧
    ∀ k, (x.1 k = 0 → @rl_point n f x ≠ k.1) ∧ (x.1 k = 1 → @rl_point n f x ≤ k.1):= by {
  have h1 := reduced_label_props_1 f x
  apply And.intro h1.1
  intro k
  apply And.intro
  {
    intro h2 h3
    have h4 := (h1.2 k).1 h3
    rw [h2] at h4
    simp only [zero_ne_one, or_false] at h4
    contrapose! h4
    exact (f x).2.1 k
  }
  {
    intro h2
    apply (h1.2 k).2
    exact Or.inr h2
  }
}

lemma reduced_label_props_3 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n) (k : Fin n)
    : (@rl_point n f x = k → (f x).1 k ≤ x.1 k) ∧ (@rl_point n f x > k → (f x).1 k ≥ x.1 k) := by {
  have h1 := (reduced_label_props_1 f x).2 k
  apply And.intro
  {
    intro h2
    cases h1.1 h2
    (expose_names; exact le_of_lt h)
    rename_i h3
    rw [h3]
    exact (f x).2.2 k
  }
  {
    contrapose!
    intro h2
    apply h1.2
    exact Or.inl h2
  }
}

noncomputable def discrete_map (p : ℕ ) (v : Fin n → Fin (p+1)) : @unit_cube n :=
  ⟨ fun i ↦ ((v i).1 : ℝ ) / p , by {
    unfold unit_cube
    simp only [Set.mem_ofPred_eq]
    rw [Pi.le_def, Pi.le_def, ←forall_and]
    intro i
    simp only [Pi.zero_apply, Pi.one_apply]
    apply And.intro
    exact div_nonneg (Nat.cast_nonneg' ↑(v i)) (Nat.cast_nonneg' p)
    apply div_le_one_of_le₀ ?_ (Nat.cast_nonneg' p)
    simp only [Nat.cast_le]
    exact Fin.is_le (v i)
  }⟩

noncomputable def sperner_cube_of_function (f : @unit_cube n → @unit_cube n)
  (p : ℕ ) {ppos : 0 < p} : SpernerCube where
  n := n
  p := p
  RL := fun v ↦ @rl_point _ f (discrete_map p v)
  rl_proper := by {
    intro v
    let x := discrete_map p v
    have h1 := reduced_label_props_2 f x
    apply And.intro h1.1
    intro k
    apply And.intro
    {
      intro h2
      apply (h1.2 k).1
      unfold x discrete_map
      simp only [div_eq_zero_iff, Nat.cast_eq_zero, Fin.val_eq_zero_iff]
      exact Or.inl h2
    }
    {
      intro h2
      apply (h1.2 k).2
      unfold x discrete_map
      simp only [h2]
      refine (div_eq_one_iff_eq ?_).mpr rfl
      simp only [ne_eq, Nat.cast_eq_zero]
      omega
    }
  }

lemma dist_discrete_map p (ppos: 0 < p) (v1 v2 : Fin n → Fin (p+1))
    (h1 : ∀ k, (v1 k).1 ≤ (v2 k).1 + 1 ∧ (v2 k).1 ≤ (v1 k).1 + 1) :
    dist (discrete_map p v1) (discrete_map p v2) ≤ 1 / p := by {
  let x1 := (discrete_map p v1).1
  let x2 := (discrete_map p v2).1
  show dist x1 x2 ≤ 1 / p
  refine (dist_pi_le_iff ?_).mpr ?_
  simp only [one_div, inv_nonneg, Nat.cast_nonneg]
  intro k
  have hx1 : x1 k = (v1 k).1 / p := by {rfl}
  have hx2 : x2 k = (v2 k).1 / p := by {rfl}
  rw [hx1, hx2]
  rw [Real.dist_eq, abs_sub_le_iff]
  have h1k := (h1 k).1
  have h2k := (h1 k).2
  apply And.intro
  repeat {
    rw [sub_le_iff_le_add', ← add_div]
    have ppos2 : 0 < (p : ℝ) := Nat.cast_pos'.mpr ppos
    rwa [div_le_div_iff_of_pos_right ppos2, ←Nat.cast_add_one, Nat.cast_le]
  }
}

lemma nearby_points (f : @unit_cube n → @unit_cube n) (p0:ℕ):
    ∃ x0 : @unit_cube n, ∀ k, (f x0).1 k ≥ x0.1 k ∧
    ∃ xk : @unit_cube n, dist x0 xk ≤ 1 / ↑(p0 +1) ∧ (f xk).1 k ≤ xk.1 k := by {
  let p := p0 + 1
  have ppos : 0 < p := by omega
  let SC := @sperner_cube_of_function n f p ppos
  obtain ⟨I, h3⟩ := weaker_cubical_sperner SC
  have h4 j : j ≤ n → ∃ i, SC.RL (I i) = j := by {
    intro h4
    exact h3.2.symm.subset h4
  }
  obtain ⟨i0, hi0⟩ := h4 n (Nat.le_refl n)
  let x0 := discrete_map SC.p (I i0)
  use x0
  intro k
  apply And.intro
  {
    apply (reduced_label_props_3 f x0 k).2
    have h6 : @rl_point _ f x0 = n := by exact hi0
    rw [h6]
    simp only [gt_iff_lt, Fin.is_lt]
  }
  obtain ⟨ik, hik⟩ := h4 k.1 k.is_le'
  let xk := discrete_map SC.p (I ik)
  use xk
  apply And.intro _ $ (reduced_label_props_3 f xk k).1 hik
  unfold x0 xk
  apply dist_discrete_map p ppos
  have h5 := le_add_one_of_simplex SC I h3.1
  intro k
  exact ⟨h5 i0 ik k, h5 ik i0 k⟩
}

theorem fixed_point_unit_cube (f : C(@unit_cube n, @unit_cube n)) : ∃ x, f x = x := by {
  obtain ⟨x0s, hx0⟩ := axiomOfChoice (nearby_points f)
  have hc1 : ∃ xx : @unit_cube n, ∃ (φ:ℕ → ℕ ), StrictMono φ ∧
      Filter.Tendsto (x0s ∘ φ ) Filter.atTop (nhds xx) := by {
    have hc1 : IsCompact (@unit_cube n) := isCompact_Icc
    let x0 : ℕ → Fin n → ℝ := fun i ↦ (x0s i).1
    have h2 : ∀ i, x0 i ∈ unit_cube := fun i ↦ (x0s i).2
    obtain ⟨a, ⟨ha, ⟨φ,h3⟩ ⟩ ⟩ := hc1.isSeqCompact h2
    use ⟨a, ha⟩
    use φ
    exact And.intro h3.1 $ tendsto_subtype_rng.mpr h3.2
  }
  obtain ⟨xxx, ⟨φ, h2⟩ ⟩ := hc1
  let y0 := x0s ∘ φ
  let g : Fin n → @unit_cube n → ℝ := fun k x ↦ x.1 k
  have hc2 k : Continuous (g k) := by {
    exact (continuous_apply k).comp continuous_subtype_val
  }
  have h3 k : xxx.1 k ≤ (f xxx).1 k := by {
    show g k xxx ≤ g k (f xxx)
    have h6 :=  (hc2 k).seqContinuous h2.2
    have h7 := (hc2 k).seqContinuous $ f.2.seqContinuous h2.2
    apply le_of_tendsto_of_tendsto' h6 h7
    exact fun i ↦ (hx0 (φ i) k).1
  }
  have h4 k : (f xxx).1 k ≤ xxx.1 k := by {
    show g k (f xxx) ≤ g k xxx
    have h5 n:= (hx0 (φ n) k).2
    obtain ⟨yk, h6⟩ := axiomOfChoice h5
    have h4 : Filter.Tendsto yk Filter.atTop (nhds xxx) := by {
      apply tendsto_of_tendsto_of_dist h2.2
      have h7 := @tendsto_one_div_add_atTop_nhds_zero_nat ℝ _ _ _ _
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h7 _
      {
        intro i
        apply le_trans (h6 i).1
        simp only [Nat.cast_add, Nat.cast_one, one_div]
        apply inv_anti₀ (Nat.cast_add_one_pos i)
        simp only [add_le_add_iff_right, Nat.cast_le, h2.1.le_apply]
      }
      exact fun _ ↦ dist_nonneg
    }
    have h7 := (hc2 k).seqContinuous h4
    have h8 := (hc2 k).seqContinuous $ f.2.seqContinuous h4
    apply le_of_tendsto_of_tendsto' h8 h7
    exact fun i ↦ (h6 i).2
  }
  use xxx
  ext k
  apply le_antisymm (h4 k) (h3 k)
}

end

section

lemma homeo_unit_ball {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s: Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s)
    (hni : (interior s).Nonempty):
    Nonempty (s ≃ₜ Metric.closedBall (0: V) 1) := by {
  have h1 := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hcvx hni
  have h2 : Bornology.IsBounded s := IsCompact.isBounded hcmpct
  cases (h1 h2)
  rename_i e he
  have h4 := closure_eq_iff_isClosed.mpr (IsCompact.isClosed hcmpct)
  have e2 := Homeomorph.image e s
  rw [h4] at he
  rw [he.2.1] at e2
  exact Nonempty.intro e2
}

theorem homeo_of_finrank_eq {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (hreq : Module.finrank ℝ V = Module.finrank ℝ W) :
    Nonempty (Metric.closedBall (0: V) 1 ≃ₜ Metric.closedBall (0: W) 1) := by {
  have L := ContinuousLinearEquiv.ofFinrankEq hreq
  let pL := L ⁻¹' (Metric.closedBall (0:W) 1)
  have hpL : pL = L.toHomeomorph ⁻¹' (Metric.closedBall (0:W) 1) := rfl
  have h4 : Convex ℝ pL := Convex.linear_preimage (convex_closedBall 0 1) L.toLinearMap
  have h5 : IsCompact pL := by {
    rw [hpL,Homeomorph.isCompact_preimage]
    exact isCompact_closedBall 0 1
  }
  have h6 : (interior pL).Nonempty := by {
    rw [hpL, ← Homeomorph.preimage_interior]
    refine (Function.Surjective.nonempty_preimage ?_).mpr ?_
    exact Homeomorph.surjective L.toHomeomorph
    use 0
    rw [interior_closedBall]
    {simp only [Metric.mem_ball, dist_self, zero_lt_one]}
    {exact Ne.symm (zero_ne_one' ℝ)}
  }
  have e1 : pL ≃ₜ Metric.closedBall (0:W) 1 := by {
    rw [hpL]
    exact L.toHomeomorph.sets hpL
  }
  have h7 := homeo_unit_ball _ h4 h5 h6
  cases h7
  rename_i e2
  apply Nonempty.intro
  exact e2.symm.trans e1
}

lemma unit_cube_homeo_unit_ball {n}
    : Nonempty (Set.Icc (0 : Fin n → ℝ) 1 ≃ₜ Metric.closedBall (0 : Fin n → ℝ) 1 ) := by
  apply homeo_unit_ball _ (convex_Icc 0 1) isCompact_Icc
  have h1 : Set.Icc (0 : Fin n → ℝ) 1 = Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1) := by
    ext x; simp [Set.mem_Icc, Pi.le_def]
  rw [h1, interior_pi_set Set.finite_univ]
  exact Set.univ_pi_nonempty_iff.mpr fun _ => by
    rw [interior_Icc]; exact ⟨1/2, by norm_num, by norm_num⟩

lemma homeo_unit_cube_of_convex_compact {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s: Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s) (hne : s.Nonempty)
    : ∃ k, Nonempty (s ≃ₜ Set.Icc (0 : Fin k → ℝ) 1) := by {
  have := hne.coe_sort
  let W := affineSpan ℝ s
  obtain ⟨ps, hps⟩ := hne
  let pss : W := ⟨ps, mem_affineSpan ℝ hps⟩
  let g2 := AffineIsometryEquiv.constVSub ℝ pss
  let g1 : W → V := fun x ↦ x.1
  let s2 := g1 ⁻¹' s
  let s3 := g2.symm ⁻¹' s2
  have h32 : Convex ℝ s3 := by {
    exact hcvx.affine_preimage
      ((affineSpan ℝ s).subtype.comp
      (AffineIsometryEquiv.constVSub ℝ pss).symm.toAffineMap)
  }
  have h34 : (interior s3).Nonempty := by {
    refine (Convex.interior_nonempty_iff_affineSpan_eq_top h32).mpr ?_
    unfold s3
    rw [←AffineIsometryEquiv.coe_toAffineEquiv]
    rw [← AffineSubspace.comap_span]
    rw [affineSpan_coe_preimage_eq_top]
    rfl
  }
  let g3 := g1.comp g2.symm
  have h4 : Topology.IsEmbedding g3 := by {
    apply Topology.IsEmbedding.subtypeVal.comp g2.symm.toHomeomorph.isEmbedding
  }
  have h5 : Set.MapsTo g3 s3 s := by {
    intro w h1
    unfold s3 s2 at h1
    rwa [Set.mem_preimage, Set.mem_preimage] at h1
  }
  have h6 : Function.Surjective (Set.MapsTo.restrict g3 s3 s h5) := by {
    refine (Set.MapsTo.restrict_surjective_iff h5).mpr ?_
    refine Set.SurjOn.comp_right ?_ ?_
    exact AffineIsometryEquiv.surjective g2.symm
    intro v h1
    refine (Set.mem_image g1 (g1 ⁻¹' s) v).mpr ?_
    have h11 : v ∈ affineSpan ℝ s := mem_affineSpan ℝ h1
    use ⟨v, h11⟩
    simp only [Set.mem_preimage]
    apply And.intro h1 rfl
  }
  let e1 := (h4.restrict h5).toHomeomorphOfSurjective h6
  have h31 : IsCompact s3 := by {
    have h51 : _ → IsCompact Set.univ := (Homeomorph.isCompact_image e1).mp
    simp only [Set.image_univ, EquivLike.range_eq_univ] at h51
    apply isCompact_iff_isCompact_univ.mpr
    apply h51 $ isCompact_iff_isCompact_univ.mp hcmpct
  }
  obtain ⟨e2⟩ := homeo_unit_ball s3 h32 h31 h34
  let k := Module.finrank ℝ W.direction
  obtain ⟨e3⟩ := @unit_cube_homeo_unit_ball k
  have h2 : k = Module.finrank ℝ (Fin k → ℝ) := (Module.finrank_fin_fun ℝ).symm
  obtain ⟨e4⟩ := homeo_of_finrank_eq h2
  let e5 := (e1.symm.trans e2).trans (e4.trans e3.symm)
  use k
  exact Nonempty.intro e5
}

end

section

theorem brouwer_fixed_point {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    : ∀ (s : Set V), Convex ℝ s → IsCompact s → Set.Nonempty s →
    ∀ (f : C(s, s)), ∃ x, f x = x := by {
  intro s hcvx hcmpct hne f
  obtain ⟨k, ⟨e⟩ ⟩ := homeo_unit_cube_of_convex_compact s hcvx hcmpct hne
  let g := (toContinuousMap e).comp (f.comp (toContinuousMap e.symm))
  obtain ⟨y, hy⟩ := @fixed_point_unit_cube k g
  use (toContinuousMap e.symm) y
  have h1 : e.symm (e (f (e.symm y))) = e.symm y := congrArg e.symm hy
  rwa [e.symm_apply_apply] at h1
}

end
end

/- Module RectangleMiranda -/
section
namespace OMA.S_mo_128912.Geometry

open Set MeasureTheory Metric TopologicalSpace

theorem rectangular_miranda (lo hi : Plane) (hbox : ∀ i, lo i < hi i)
    (F : Fin 2 → crossingRectangle lo hi → ℝ) (hF : ∀ i, Continuous (F i))
    (hlo : ∀ i (x : crossingRectangle lo hi), (x:Plane) i = lo i → F i x ≤ 0)
    (hhi : ∀ i (x : crossingRectangle lo hi), (x:Plane) i = hi i → 0 ≤ F i x) :
    ∃ x : crossingRectangle lo hi, ∀ i, F i x = 0 := by
  let K := crossingRectangle lo hi
  let coord := fun (x : K) (i : Fin 2) => max (lo i) (min (hi i) ((x.1 i)-F i x))
  have hmem (x : K) : WithLp.toLp 2 (coord x) ∈ K := by
    intro i
    exact ⟨le_max_left _ _,max_le (hbox i).le (min_le_left _ _)⟩
  let g : C(K,K) := ⟨fun x => ⟨WithLp.toLp 2 (coord x),hmem x⟩,by
    apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro i
    exact continuous_const.max (continuous_const.min
      (((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val).sub (hF i)))⟩
  have hne : K.Nonempty := ⟨lo,fun i => ⟨le_rfl,(hbox i).le⟩⟩
  obtain ⟨x,hx⟩ := brouwer_fixed_point K (convex_crossingRectangle _ _)
    (isCompact_crossingRectangle _ _) hne g
  refine ⟨x,fun i => ?_⟩
  have hh := congrArg (fun z : K => z.1 i) hx
  change max (lo i) (min (hi i) (x.1 i-F i x)) = x.1 i at hh
  have hs := x.property i
  rcases lt_trichotomy (F i x) 0 with hneg|hzero|hpos
  · exfalso
    have hxhi : x.1 i < hi i := lt_of_le_of_ne hs.2 (fun he => (not_le_of_gt hneg) (hhi i x he))
    have hlt : x.1 i < min (hi i) (x.1 i-F i x) := lt_min hxhi (by linarith)
    linarith [hlt.trans_le (le_max_right (lo i) _)]
  · exact hzero
  · exfalso
    have hxlo : lo i < x.1 i := lt_of_le_of_ne hs.1 (fun he => (not_le_of_gt hpos) (hlo i x he.symm))
    have hlt : min (hi i) (x.1 i-F i x) < x.1 i := (min_le_right _ _).trans_lt (by linarith)
    linarith [max_lt hxlo hlt]

end OMA.S_mo_128912.Geometry
end

/- Module RectangleSeparation -/
section
namespace OMA.S_mo_128912.Geometry

open Set Metric TopologicalSpace Filter

private noncomputable def gate {X : Type*} [MetricSpace X] (U : Set X) (x : X) : ℝ := by
  classical
  exact if Uᶜ.Nonempty then infDist x Uᶜ else 1

private theorem gate_cont {X : Type*} [MetricSpace X] (U : Set X) : Continuous (gate U) := by
  classical
  change Continuous (fun x => gate U x)
  by_cases h : Uᶜ.Nonempty
  · simpa [gate,h] using continuous_infDist_pt Uᶜ
  · simpa [gate,h] using (continuous_const : Continuous (fun _ : X => (1:ℝ)))

private theorem gate_pos {X : Type*} [MetricSpace X] {U : Set X} (hu : IsOpen U)
    {x : X} (hx : x ∈ U) : 0 < gate U x := by
  classical
  by_cases h : Uᶜ.Nonempty
  · simpa [gate,h] using (hu.isClosed_compl.notMem_iff_infDist_pos h).1 (not_not_intro hx)
  · simp [gate,h]

private theorem gate_zero {X : Type*} [MetricSpace X] {U : Set X} {x : X} (hx : x ∉ U) :
    gate U x = 0 := by
  classical
  have h : Uᶜ.Nonempty := ⟨x,hx⟩
  simp [gate,h,infDist_zero_of_mem (show x ∈ Uᶜ from hx)]

private theorem gate_nonneg {X : Type*} [MetricSpace X] (U : Set X) (x : X) : 0 ≤ gate U x := by
  classical
  unfold gate
  split <;> first | exact infDist_nonneg | norm_num

theorem vertical_path_of_partition (lo hi : Plane) (hb : ∀ i, lo i < hi i)
    (A B V : Set (crossingRectangle lo hi))
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) (hV : IsOpen V)
    (cover : ∀ x, x ∈ A ∨ x ∈ B ∨ x ∈ V)
    (left : ∀ x : crossingRectangle lo hi, x.1 0 = lo 0 → x ∈ A)
    (right : ∀ x : crossingRectangle lo hi, x.1 0 = hi 0 → x ∈ B) :
    ∃ u v : crossingRectangle lo hi, u.1 1 = lo 1 ∧ v.1 1 = hi 1 ∧ JoinedIn V u v := by
  classical
  let K := crossingRectangle lo hi
  let : LocallyPathConnectedSpace K := (convex_crossingRectangle lo hi).locallyPathConnectedSpace
  let bot : Set K := {x | ∃ y : K, y.1 1 = lo 1 ∧ JoinedIn V y x}
  let rest : Set K := V \ bot
  have hbot : IsOpen bot := by
    apply isOpen_iff_mem_nhds.2
    rintro x ⟨y,hy,hxy⟩
    exact Filter.mem_of_superset ((hV.pathComponentIn x).mem_nhds (mem_pathComponentIn_self hxy.target_mem))
      (fun z (hz : JoinedIn V x z) => ⟨y,hy,hxy.trans hz⟩)
  have hrest : IsOpen rest := by
    apply isOpen_iff_mem_nhds.2
    rintro x ⟨hx,hnot⟩
    apply Filter.mem_of_superset ((hV.pathComponentIn x).mem_nhds (mem_pathComponentIn_self hx))
    intro z (hz : JoinedIn V x z)
    refine ⟨hz.target_mem,?_⟩
    rintro ⟨y,hy,hyz⟩
    exact hnot ⟨y,hy,hyz.trans hz.symm⟩
  by_contra hn
  let f := fun x : K => gate Aᶜ x - gate Bᶜ x
  let g := fun x : K => gate rest x - gate bot x
  let F : Fin 2 → K → ℝ := ![f,g]
  have hF : ∀ i, Continuous (F i) := by
    intro i
    fin_cases i
    · exact (gate_cont _).sub (gate_cont _)
    · exact (gate_cont _).sub (gate_cont _)
  have hlo : ∀ i (x : K), x.1 i = lo i → F i x ≤ 0 := by
    intro i x he
    fin_cases i
    · change gate Aᶜ x - gate Bᶜ x ≤ 0
      rw [gate_zero (not_not_intro (left x he))]
      linarith only [gate_nonneg Bᶜ x]
    · change gate rest x - gate bot x ≤ 0
      have hx : x ∉ rest := by
        intro hr
        exact hr.2 ⟨x,he,JoinedIn.refl hr.1⟩
      rw [gate_zero hx]
      linarith only [gate_nonneg bot x]
  have hhi : ∀ i (x : K), x.1 i = hi i → 0 ≤ F i x := by
    intro i x he
    fin_cases i
    · change 0 ≤ gate Aᶜ x - gate Bᶜ x
      rw [gate_zero (U := Bᶜ) (not_not_intro (right x he))]
      linarith only [gate_nonneg Aᶜ x]
    · change 0 ≤ gate rest x - gate bot x
      have hx : x ∉ bot := by
        rintro ⟨y,hy,hyx⟩
        exact hn ⟨y,x,hy,he,hyx⟩
      rw [gate_zero hx]
      linarith only [gate_nonneg rest x]
  obtain ⟨x,hx⟩ := rectangular_miranda lo hi hb F hF hlo hhi
  have hx0 : gate Aᶜ x - gate Bᶜ x = 0 := hx 0
  have hx1 : gate rest x - gate bot x = 0 := hx 1
  rcases cover x with ha | hb' | hv
  · rw [gate_zero (not_not_intro ha)] at hx0
    have h := gate_pos hB.isOpen_compl (show x ∈ Bᶜ from disjoint_left.1 hAB ha)
    linarith
  · rw [gate_zero (U := Bᶜ) (not_not_intro hb')] at hx0
    have h := gate_pos hA.isOpen_compl (show x ∈ Aᶜ from disjoint_left.1 hAB.symm hb')
    linarith
  · by_cases hm : x ∈ bot
    · rw [gate_zero (show x ∉ rest from fun hr => hr.2 hm)] at hx1
      linarith [gate_pos hbot hm]
    · rw [gate_zero hm] at hx1
      linarith [gate_pos hrest (show x ∈ rest from ⟨hv,hm⟩)]

end OMA.S_mo_128912.Geometry
end

/- Module BooleanCrossingDual -/
section
namespace OMA.S_mo_128912.Geometry

open Set Metric MeasureTheory TopologicalSpace

set_option maxHeartbeats 600000 in
theorem vacant_cross_of_no_closed_cross (ω : Sample) (lo hi : Plane)
    (hw : ∀ i, lo i < hi i) (hn : ¬rectCross (closedOccupied (sites ω)) lo hi 0) :
    rectCross (closedOccupied (sites ω))ᶜ lo hi 1 := by
  classical
  let K := crossingRectangle lo hi
  let O := closedOccupied (sites ω)
  obtain ⟨N,hN⟩ := (isCompact_crossingRectangle lo hi).isBounded.subset_closedBall 0
  let T := sites ω ∩ closedBall (0:Plane) (N+1)
  have hfin : T.Finite := finite_sites_inter_closedBall_zero ω (N+1)
  let := hfin.fintype
  let D := fun w : T => {x : K | x.1 ∈ closedBall (w:Plane) (1/2)}
  have hD (w : T) : IsClosed (D w) := isClosed_closedBall.preimage continuous_subtype_val
  have coverO (x : K) : x.1 ∈ O ↔ ∃ w : T, x ∈ D w := by
    constructor
    · intro hx
      obtain ⟨w,hxw⟩ := mem_iUnion.mp hx
      have hd : dist x.1 (w:Plane) ≤ 1/2 := hxw
      have hdist : dist x.1 0 ≤ N := hN x.property
      have wh : (w:Plane) ∈ T := ⟨w.property,by
        change dist (w:Plane) 0 ≤ N+1
        linarith [dist_triangle (w:Plane) x.1 0, dist_comm (w:Plane) x.1]⟩
      exact ⟨⟨w,wh⟩,hxw⟩
    · rintro ⟨w,hw'⟩
      exact mem_iUnion.mpr ⟨⟨w,w.property.1⟩,hw'⟩
  let V := {x : K | x.1 ∉ O}
  have hV : IsOpen V := by
    have he : V = (⋃ w : T,D w)ᶜ := by
      ext x
      change (¬x.1 ∈ O) ↔ ¬x ∈ ⋃ w : T, D w
      exact not_congr ((coverO x).trans mem_iUnion.symm)
    rw [he]
    exact (isClosed_iUnion_of_finite hD).isOpen_compl
  let reach := fun x : K => ∃ a : Plane, a 0 = lo 0 ∧ JoinedIn (O ∩ K) a x.1
  let mark := fun w : T => ∃ x : K, x ∈ D w ∧ reach x
  have spread (w : T) (h : mark w) (x : K) (hx : x ∈ D w) : reach x := by
    obtain ⟨y,hy,a,ha,hr⟩ := h
    refine ⟨a,ha,hr.trans ?_⟩
    have hconv := (convex_crossingRectangle lo hi).inter (convex_closedBall (w:Plane) (1/2))
    have hj := JoinedIn.of_segment_subset (hconv.segment_subset
      (show y.1 ∈ K ∩ closedBall (w:Plane) (1/2) from ⟨y.property,hy⟩)
      (show x.1 ∈ K ∩ closedBall (w:Plane) (1/2) from ⟨x.property,hx⟩))
    apply hj.mono
    exact fun z hz => ⟨mem_iUnion.mpr ⟨⟨w,w.property.1⟩,hz.2⟩,hz.1⟩
  let A0 := ⋃ w : {z : T // mark z}, D w.val
  let B0 := ⋃ w : {z : T // ¬mark z}, D w.val
  let L := {x : K | x.1 0 = lo 0}
  let R := {x : K | x.1 0 = hi 0}
  have hL : IsClosed L := isClosed_eq ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp
    continuous_subtype_val) continuous_const
  have hR : IsClosed R := isClosed_eq ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp
    continuous_subtype_val) continuous_const
  have hA : IsClosed (A0 ∪ L) := (isClosed_iUnion_of_finite (fun w : {z : T // mark z} => hD w.val)).union hL
  have hB : IsClosed (B0 ∪ R) := (isClosed_iUnion_of_finite (fun w : {z : T // ¬mark z} => hD w.val)).union hR
  have reachA {x : K} (hx : x ∈ A0) : reach x := by
    obtain ⟨w,hw'⟩ := mem_iUnion.mp hx
    exact spread w.val w.property x hw'
  have notB {x : K} (hx : reach x) : x ∉ B0 := by
    intro hh
    obtain ⟨w,hw'⟩ := mem_iUnion.mp hh
    exact w.property ⟨x,hw',hx⟩
  have notR {x : K} (hx : reach x) (hxR : x ∈ R) : False := by
    obtain ⟨a,ha,γ,hγ⟩ := hx
    exact hn ⟨a,x.1,ha,hxR,γ,fun _ ⟨t,ht⟩ => ht ▸ hγ t⟩
  have hab : Disjoint (A0 ∪ L) (B0 ∪ R) := by
    apply disjoint_left.2
    intro x hx hy
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · exact notB (reachA hx) hy
    · exact notR (reachA hx) hy
    · obtain ⟨w,hw'⟩ := mem_iUnion.mp hy
      have hxo := (coverO x).2 ⟨w.val,hw'⟩
      exact w.property ⟨x,hw',x.1,hx,JoinedIn.refl ⟨hxo,x.property⟩⟩
    · exact (hw 0).ne (hx.symm.trans hy)
  have hcov (x : K) : x ∈ A0 ∪ L ∨ x ∈ B0 ∪ R ∨ x ∈ V := by
    by_cases hx : x.1 ∈ O
    · obtain ⟨w,hw'⟩ := (coverO x).1 hx
      by_cases hm : mark w
      · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨w,hm⟩,hw'⟩))
      · exact Or.inr (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨w,hm⟩,hw'⟩)))
    · exact Or.inr (Or.inr hx)
  obtain ⟨u,v,hu,hv,γ,hγ⟩ := vertical_path_of_partition lo hi hw (A0 ∪ L) (B0 ∪ R) V
    hA hB hab hV hcov (fun _ h => Or.inr h) (fun _ h => Or.inr h)
  refine ⟨u.1,v.1,hu,hv,γ.map continuous_subtype_val,?_⟩
  rintro z ⟨t,rfl⟩
  exact ⟨hγ t,(γ t).property⟩

theorem closed_vacant_duality (ω : Sample) (lo hi : Plane) (hw : ∀ i, lo i < hi i) :
    ¬rectCross (closedOccupied (sites ω)) lo hi 0 ↔ rectCross (closedOccupied (sites ω))ᶜ lo hi 1 := by
  refine ⟨vacant_cross_of_no_closed_cross ω lo hi hw,?_⟩
  intro hv ho
  obtain ⟨x,hx,_⟩ := rectCross_intersect hw ho hv
  exact hx.2 hx.1

end OMA.S_mo_128912.Geometry
end

/- Module DualProbabilities -/
section
namespace OMA.S_mo_128912.Geometry

open Set MeasureTheory

open scoped NNReal ENNReal

theorem axis_probability_dual (lam : ℝ≥0) {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    (processLaw lam).real {ω | axisCross (closedOccupied (sites ω)) 0 0 a 0 b} +
    (processLaw lam).real {ω | axisCross (closedOccupied (sites ω))ᶜ 0 0 b 0 a} = 1 := by
  let A := {ω : Sample | axisCross (closedOccupied (sites ω)) 0 0 a 0 b}
  let V := fun (S : Set Plane) => (closedOccupied S)ᶜ
  have he : Aᶜ = {ω : Sample | axisCross (V (sites ω)) 1 0 b 0 a} := by
    ext ω
    change (¬rectCross (closedOccupied (sites ω)) (axisCorner 0 0 0) (axisCorner 0 a b) 0) ↔ _
    have hd := closed_vacant_duality ω (axisCorner 0 0 0) (axisCorner 0 a b) (by
      intro j; fin_cases j <;> simp [ha,hb])
    change _ ↔ rectCross (closedOccupied (sites ω))ᶜ (axisCorner 1 0 0) (axisCorner 1 b a) 1
    rw [axisCorner_swap (show (0:Fin 2) ≠ 1 by decide) b a,
      axisCorner_swap (show (0:Fin 2) ≠ 1 by decide) 0 0]
    exact hd
  have same := measure_axisCross_shift lam V measurable_rectCross_vacant rigid_vacant 1 0 0 b a
  simp only [zero_add] at same
  have H : (processLaw lam).real Aᶜ = (processLaw lam).real {ω | axisCross (V (sites ω)) 0 0 b 0 a} := by
    rw [he]; exact congrArg ENNReal.toReal same
  have hm : MeasurableSet A := measurable_rectCross_closedOccupied _ _ _
  change (processLaw lam).real A + (processLaw lam).real {ω | axisCross (V (sites ω)) 0 0 b 0 a} = 1
  rw [← H,measureReal_compl hm,probReal_univ]
  ring

end OMA.S_mo_128912.Geometry
end

/- Module OpenCrossingMargin -/
section
namespace OMA.S_mo_128912.Geometry

open Set Metric MeasureTheory

open scoped ENNReal NNReal

private theorem coord_near {x y : Plane} {r : ℝ} (h : dist x y ≤ r) (i : Fin 2) :
    -r ≤ x i-y i ∧ x i-y i ≤ r := by
  apply abs_le.mp
  simpa [Real.dist_eq] using (PiLp.dist_apply_le x y i).trans h

theorem open_axisCross_of_closed_margin (ω : Sample)
    (hgen : ∀ x ∈ sites ω, ∀ y ∈ sites ω, dist x y ≠ 1)
    {i : Fin 2} {l r b t : ℝ} (hw : l+1 < r-1)
    (h : axisCross (closedOccupied (sites ω)) i l r b t) :
    axisCross (openOccupied (sites ω)) i (l+1) (r-1) (b-1) (t+1) := by
  classical
  let K := crossingRectangle (axisCorner i l b) (axisCorner i r t)
  let T := {w : Plane | w ∈ sites ω ∧ ∃ z ∈ K, dist z w ≤ 1/2}
  obtain ⟨N,hN⟩ := (isCompact_crossingRectangle (axisCorner i l b) (axisCorner i r t)).isBounded.subset_closedBall 0
  have fin : T.Finite := by
    apply (finite_sites_inter_closedBall_zero ω (N+1)).subset
    intro w hw'
    obtain ⟨hs,z,hz,hd⟩ := hw'
    have hd' : dist z 0 ≤ N := hN hz
    exact ⟨hs,by
      change dist w 0 ≤ N+1
      linarith [dist_triangle w z 0,dist_comm w z]⟩
  have gen (a b : T) : dist (a:Plane) (b:Plane) ≠ 1 := hgen _ a.property.1 _ b.property.1
  obtain ⟨a,d,ha,hd,γ,hγ⟩ := h
  have cov : range γ ⊆ closedOccupied T := by
    intro z hz
    obtain ⟨w,hw'⟩ := mem_iUnion.mp (hγ hz).1
    have hwT : (w:Plane) ∈ T := ⟨w.property,z,(hγ hz).2,hw'⟩
    exact mem_iUnion.mpr ⟨⟨w,hwT⟩,hw'⟩
  obtain ⟨u,hu⟩ := mem_iUnion.mp (cov γ.source_mem_range)
  obtain ⟨v,hv⟩ := mem_iUnion.mp (cov γ.target_mem_range)
  have hr := reachable_of_closed_occupied_arm fin gen (isPreconnected_range γ.continuous)
    cov (u := u) (v := v) ⟨a,γ.source_mem_range,hu⟩ ⟨d,γ.target_mem_range,hv⟩
  obtain ⟨δ,hδ⟩ := joinedIn_openOccupied_of_reachable hr
  have sub : range δ ⊆ openOccupied (sites ω) := by
    rintro _ ⟨s,rfl⟩
    obtain ⟨w,hw'⟩ := mem_iUnion.mp (hδ s)
    exact mem_iUnion.mpr ⟨⟨w,w.property.1⟩,hw'⟩
  apply rectCross_mono sub
  apply rectCross_clip_path δ
  · have near := coord_near (show dist a (u:Plane) ≤ 1/2 from hu) i
    simp [axisCorner_apply] at ha ⊢
    linarith [near.1]
  · simpa using hw
  · have near := coord_near (show dist d (v:Plane) ≤ 1/2 from hv) i
    simp [axisCorner_apply] at hd ⊢
    linarith [near.2]
  · rintro _ ⟨s,rfl⟩ j hj
    obtain ⟨w,hw'⟩ := mem_iUnion.mp (hδ s)
    obtain ⟨z,hz,hzw⟩ := w.property.2
    have hzj := hz j
    have hwj := coord_near hzw j
    have hsj := coord_near (le_of_lt (show dist (δ s) (w:Plane) < 1/2 from hw')) j
    simp only [axisCorner_apply,if_neg hj] at hzj ⊢
    constructor <;> linarith [hzj.1,hzj.2,hwj.1,hwj.2,hsj.1,hsj.2]

theorem measure_closed_axisCross_le_open_margin (lam : ℝ≥0) (i : Fin 2) {l r b t : ℝ}
    (hw : l+1 < r-1) :
    processLaw lam {ω | axisCross (closedOccupied (sites ω)) i l r b t} ≤
      processLaw lam {ω | axisCross (openOccupied (sites ω)) i (l+1) (r-1) (b-1) (t+1)} := by
  apply measure_mono_ae
  filter_upwards [ae_no_tangent_sites lam] with ω h
  exact open_axisCross_of_closed_margin ω h hw

end OMA.S_mo_128912.Geometry
end

/- Module CriticalEasy -/
section
namespace OMA.S_mo_128912.Geometry

open Set MeasureTheory

open scoped NNReal ENNReal

theorem critical_easy_crossing_lower_bounds {lam : ℝ≥0}
    (hl : criticalIntensity = (lam:ℝ≥0∞)) {r : ℝ} (hr : 32 ≤ r) :
    1/100 ≤ (processLaw lam).real {ω | axisCross (closedOccupied (sites ω)) 0 0 r 0 (3*r)} ∧
    1/100 ≤ (processLaw lam).real {ω | axisCross (closedOccupied (sites ω))ᶜ 0 0 r 0 (3*r)} := by
  have pr : 0 < r := by linarith
  obtain ⟨occ,vac⟩ := critical_hard_crossing_upper_bounds hl hr
  have a := axis_probability_dual lam pr (show 0<3*r by positivity)
  have b := axis_probability_dual lam (show 0<3*r by positivity) pr
  exact ⟨by linarith,by linarith⟩

theorem critical_easy_open_crossings {lam : ℝ≥0} (hl : criticalIntensity = (lam:ℝ≥0∞))
    {r : ℝ} (hr : 32 ≤ r) :
    1/100 ≤ (processLaw lam).real {ω | axisCross (openOccupied (sites ω)) 0 0 r 0 (4*r)} ∧
    1/100 ≤ (processLaw lam).real {ω | axisCross (closedOccupied (sites ω))ᶜ 0 0 r 0 (4*r)} := by
  refine ⟨?_,?_⟩
  · have H := (critical_easy_crossing_lower_bounds hl (r := r+2) (by linarith)).1
    have hs := measure_axisCross_shift lam closedOccupied measurable_rectCross_closedOccupied
      rigid_closedOccupied 0 (-1) 1 (r+2) (3*(r+2))
    rw [show (-1:ℝ)+(r+2)=r+1 by ring] at hs
    have hm := measure_closed_axisCross_le_open_margin lam 0 (l := -1) (r := r+1)
      (b := 1) (t := 1+3*(r+2)) (by linarith)
    norm_num only [neg_add_cancel,add_sub_cancel_right,sub_self] at hm
    have hsub : {ω : Sample | axisCross (openOccupied (sites ω)) 0 0 r 0 (1+3*(r+2)+1)} ⊆
        {ω | axisCross (openOccupied (sites ω)) 0 0 r 0 (4*r)} :=
      fun _ h => axisCross_widen h le_rfl (by linarith)
    have hchain := (ENNReal.toReal_mono (measure_ne_top _ _) (hm.trans (measure_mono hsub)))
    rw [hs] at hchain
    exact H.trans hchain
  · exact (critical_easy_crossing_lower_bounds hl hr).2.trans
      (measureReal_mono (fun ω (h : axisCross (closedOccupied (sites ω))ᶜ 0 0 r 0 (3*r)) =>
        axisCross_widen h le_rfl (by linarith)))

end OMA.S_mo_128912.Geometry
end

/- Module EasyTransfer -/
section
namespace OMA.S_mo_128912.Geometry

open Set Metric MeasureTheory

open scoped NNReal ENNReal

theorem official_cross_iff_axis (O : Set Plane) (w h : ℝ) :
    (∃ a b : Plane, a 0 = 0 ∧ b 0 = w ∧ ∃ γ : Path a b,
      range γ ⊆ O ∩ {z | ∀ j : Fin 2, 0 ≤ z j ∧ z j ≤ (!₂[w,h] : Plane) j}) ↔
      axisCross O 0 0 w 0 h := by
  have h₀ : axisCorner 0 0 0 = 0 := by ext i; fin_cases i <;> simp
  have h₁ : axisCorner 0 w h = !₂[w,h] := by ext i; fin_cases i <;> simp
  unfold axisCross rectCross crossingRectangle
  rw [h₀,h₁]
  rfl

end OMA.S_mo_128912.Geometry
end

open OMA.S_mo_128912 OMA.S_mo_128912.Geometry MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal

theorem OMA.solution : OMA.R_mo_128912_R1_H4_R1_H2_R2_H1_R1.H1 := by
  dsimp only [OMA.R_mo_128912_R1_H4_R1_H2_R2_H1_R1.H1]
  intro l _ he r hr
  simpa only [official_cross_iff_axis,openOccupied,closedOccupied] using (critical_easy_open_crossings he.symm hr)

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "{}"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright {yyyy} {name of copyright owner}

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

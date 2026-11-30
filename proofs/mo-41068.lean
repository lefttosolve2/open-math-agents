import OMAStatements.S_mo_41068
import Mathlib

namespace OMA.B41068

open Filter Topology Metric

abbrev E := ZeroAtInftyContinuousMap ℕ ℝ

theorem coord_le (f g : E) (n : ℕ) : |f n - g n| ≤ dist f g := by
  rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
  have := BoundedContinuousFunction.dist_coe_le_dist (f := f.toBCF) (g := g.toBCF) n
  rw [Real.dist_eq] at this
  exact this

theorem dist_le_of (f g : E) (C : ℝ) (hC : 0 ≤ C) (h : ∀ n, |f n - g n| ≤ C) :
    dist f g ≤ C := by
  rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
  refine (BoundedContinuousFunction.dist_le hC).2 (fun n => ?_)
  rw [Real.dist_eq]
  exact h n

theorem tendsto_atTop (g : E) : Tendsto (fun n => g n) atTop (𝓝 0) := by
  have := g.zero_at_infty'
  rwa [cocompact_eq_atTop] at this

def mkE (f : ℕ → ℝ) (g : E) (N : ℕ) (hfg : ∀ j, N ≤ j → f j = g j) : E where
  toFun := f
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_atTop]
    exact (tendsto_atTop g).congr' (eventually_atTop.2 ⟨N, fun j hj => (hfg j hj).symm⟩)

abbrev X := ↥(closedBall (0 : E) 1)

theorem norm_coord (x : X) (n : ℕ) : |x.1 n| ≤ 1 := by
  have h1 := coord_le x.1 0 n
  have h2 : dist x.1 0 ≤ 1 := x.2
  simp only [ZeroAtInftyContinuousMap.zero_apply, sub_zero] at h1
  linarith

def fseq (g : E) (N : ℕ) (r : ℝ) (i : ℕ) : ℕ → ℝ := fun j =>
  if N ≤ j ∧ j ≤ N + i then (if j < N + i then r else -r) else g j

theorem exists_seq (x : X) (R r : ℝ) (hr : 0 < r) (hrR : r < R) (hr1 : r ≤ 1) :
    ∃ Y : ℕ → X, (∀ i, dist (Y i) x < R) ∧ (∀ i l, i < l → 2 * r ≤ dist (Y i) (Y l)) := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (tendsto_atTop x.1) ((R - r) / 2) (by linarith)
  have hN' : ∀ j, N ≤ j → |x.1 j| < (R - r) / 2 := fun j hj => by
    have := hN j hj
    rwa [Real.dist_eq, sub_zero] at this
  have hfg : ∀ i j, N + i + 1 ≤ j → fseq x.1 N r i j = x.1 j := fun i j hj => by
    simp only [fseq]
    rw [if_neg (by omega)]
  let y : ℕ → E := fun i => mkE (fseq x.1 N r i) x.1 (N + i + 1) (hfg i)
  have hy : ∀ i n, y i n = fseq x.1 N r i n := fun i n => rfl
  have hmem : ∀ i, y i ∈ closedBall (0 : E) 1 := fun i => by
    rw [mem_closedBall]
    refine dist_le_of _ _ 1 zero_le_one (fun n => ?_)
    rw [hy, ZeroAtInftyContinuousMap.zero_apply, sub_zero]
    simp only [fseq]
    split_ifs
    · rw [abs_of_pos hr]; exact hr1
    · rw [abs_neg, abs_of_pos hr]; exact hr1
    · exact norm_coord x n
  refine ⟨fun i => ⟨y i, hmem i⟩, fun i => ?_, fun i l hil => ?_⟩
  · show dist (y i) x.1 < R
    have : dist (y i) x.1 ≤ r + (R - r) / 2 := by
      refine dist_le_of _ _ _ (by linarith) (fun n => ?_)
      rw [hy]
      simp only [fseq]
      split_ifs with h1 h2
      · have := hN' n h1.1
        calc |r - x.1 n| ≤ |r| + |x.1 n| := abs_sub _ _
          _ ≤ _ := by rw [abs_of_pos hr]; linarith
      · have := hN' n h1.1
        calc |-r - x.1 n| ≤ |-r| + |x.1 n| := abs_sub _ _
          _ ≤ _ := by rw [abs_neg, abs_of_pos hr]; linarith
      · rw [sub_self, abs_zero]; linarith
    linarith
  · show 2 * r ≤ dist (y i) (y l)
    have := coord_le (y i) (y l) (N + i)
    rw [hy, hy] at this
    simp only [fseq] at this
    rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)] at this
    have e : |-r - r| = 2 * r := by
      rw [show -r - r = -(2 * r) by ring, abs_neg, abs_of_pos (by linarith)]
    linarith

theorem packing_eq (x : X) (R r : ℝ) (hR : 0 < R) (hr : 0 < r) :
    OMA.S_mo_41068.packing X x R r = if r < R ∧ r ≤ 1 then ⊤ else 1 := by
  unfold OMA.S_mo_41068.packing
  split_ifs with hc
  · obtain ⟨Y, hY1, hY2⟩ := exists_seq x R r hr hc.1 hc.2
    have hinj : Function.Injective Y := by
      intro i l hil
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have := hY2 i l h
        rw [hil, dist_self] at this
        linarith
      · have := hY2 l i h
        rw [hil, dist_self] at this
        linarith
    apply eq_top_iff.2
    refine le_iSup_of_le ⟨Set.range Y, ?_, ?_⟩ ?_
    · rintro _ ⟨i, rfl⟩
      exact mem_ball.2 (hY1 i)
    · rintro _ ⟨i, rfl⟩ _ ⟨l, rfl⟩ hne
      have hil : i ≠ l := fun h => hne (by rw [h])
      rcases lt_or_gt_of_ne hil with h | h
      · exact ball_disjoint_ball (by linarith [hY2 i l h])
      · exact ball_disjoint_ball (by rw [dist_comm]; linarith [hY2 l i h])
    · show ⊤ ≤ (Set.range Y).encard
      rw [top_le_iff, Set.encard_eq_top_iff]
      exact Set.infinite_range_of_injective hinj
  · apply le_antisymm
    · apply iSup_le
      rintro ⟨C, hCsub, hCdisj⟩
      show C.encard ≤ 1
      rw [Set.encard_le_one_iff]
      intro a b ha hb
      by_contra hab
      have hd := hCdisj ha hb hab
      have hab' : dist a b = dist a.1 b.1 := rfl
      have hlt : dist a.1 b.1 < 2 * r := by
        by_cases h1 : r < R
        · have h2 : 1 < r := by
            by_contra h3
            exact hc ⟨h1, not_lt.1 h3⟩
          have ha1 : dist a.1 0 ≤ 1 := a.2
          have hb1 : dist b.1 0 ≤ 1 := b.2
          have := dist_triangle_right a.1 b.1 0
          linarith
        · have ha1 := mem_ball.1 (hCsub ha)
          have hb1 := mem_ball.1 (hCsub hb)
          have := dist_triangle_right a b x
          linarith
      let m : E := midpoint ℝ a.1 b.1
      have hm : m ∈ closedBall (0 : E) 1 :=
        (convex_closedBall (0 : E) 1).midpoint_mem a.2 b.2
      have h1 : dist a.1 m = dist a.1 b.1 / 2 := by
        rw [dist_left_midpoint]; simp; ring
      have h2 : dist b.1 m = dist a.1 b.1 / 2 := by
        rw [dist_comm, dist_midpoint_right]; simp; ring
      have hma : (⟨m, hm⟩ : X) ∈ ball a r := by
        rw [mem_ball, dist_comm]
        show dist a.1 m < r
        linarith
      have hmb : (⟨m, hm⟩ : X) ∈ ball b r := by
        rw [mem_ball, dist_comm]
        show dist b.1 m < r
        linarith
      exact Set.disjoint_left.1 hd hma hmb
    · refine le_iSup_of_le ⟨{x}, ?_, Set.pairwiseDisjoint_singleton _ _⟩ ?_
      · rw [Set.singleton_subset_iff]
        exact mem_ball_self hR
      · show 1 ≤ ({x} : Set X).encard
        rw [Set.encard_singleton]

def e0f : E := mkE (fun j => if j = 0 then 1 else 0) 0 1 (fun j hj => by
  rw [if_neg (by omega), ZeroAtInftyContinuousMap.zero_apply])

theorem e0f_mem : e0f ∈ closedBall (0 : E) 1 := by
  rw [mem_closedBall]
  refine dist_le_of _ _ 1 zero_le_one (fun n => ?_)
  rw [ZeroAtInftyContinuousMap.zero_apply, sub_zero]
  show |(if n = 0 then (1 : ℝ) else 0)| ≤ 1
  split_ifs <;> simp

theorem neg_e0f_mem : -e0f ∈ closedBall (0 : E) 1 := by
  rw [mem_closedBall, dist_zero_right, norm_neg, ← dist_zero_right]
  exact e0f_mem

end OMA.B41068

open Metric OMA.B41068 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_41068.main) := by
  intro h
  haveI : CompleteSpace X := isClosed_closedBall.completeSpace_coe
  haveI : ConnectedSpace X := isConnected_iff_connectedSpace.1
    ((convex_closedBall (0 : E) 1).isConnected ⟨0, mem_closedBall_self zero_le_one⟩)
  obtain ⟨e, he⟩ := h X (fun x y R r hR hr => by rw [packing_eq x R r hR hr, packing_eq y R r hR hr])
    ⟨0, mem_closedBall_self zero_le_one⟩ ⟨e0f, e0f_mem⟩
  let z : X := e.symm ⟨-e0f, neg_e0f_mem⟩
  have h1 : 2 ≤ dist (⟨0, mem_closedBall_self zero_le_one⟩ : X) z := by
    rw [← e.dist_eq, he]
    show 2 ≤ dist e0f (e (e.symm ⟨-e0f, neg_e0f_mem⟩)).1
    rw [e.apply_symm_apply]
    have := coord_le e0f (-e0f) 0
    show 2 ≤ dist e0f (-e0f)
    have h0 : e0f 0 = 1 := rfl
    rw [ZeroAtInftyContinuousMap.neg_apply, h0] at this
    norm_num at this
    linarith
  have h2 : dist (⟨0, mem_closedBall_self zero_le_one⟩ : X) z ≤ 1 := by
    show dist (0 : E) z.1 ≤ 1
    rw [dist_comm]
    exact z.2
  linarith

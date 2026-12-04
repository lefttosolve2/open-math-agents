import OMAReductions.R_BurningNumberConjecture_burning_number_conjecture_R2_H2_R1
import Mathlib

-- Step BurningNumberConjecture.burning_number_conjecture.R2.H2.R1.H1
-- Credit: @Oceanswave

/-!
# Rooted-tree radius-r ball covering lemma (`BurningNumberConjecture.burning_number_conjecture.R2.H2.R1.H1`)

In a rooted tree `(T, o)`, for any vertex `x` and radius `r`, choosing `z` to be the root `o`
if `T.dist o x ≤ r` and otherwise the vertex at distance `r` from `x` along the unique path
from `x` to `o` ensures `T.dist z y ≤ r` for every vertex `y` with `T.dist o y ≤ T.dist o x`
and `T.dist x y ≤ 2 * r`.
-/

namespace OMA.BurnTreeBall

open SimpleGraph

private lemma path_length_eq_dist {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (p : T.Walk u v) (hp : p.IsPath) :
    p.length = T.dist u v := by
  obtain ⟨q, hq, hqlen⟩ := hT.connected.exists_path_of_dist u v
  obtain ⟨_, _, huniq⟩ := hT.existsUnique_path u v
  have heq : p = q := (huniq p hp).trans (huniq q hq).symm
  rw [heq, hqlen]

private lemma dist_add_dist_of_mem_support {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) {u v w : V} (p : T.Walk u v) (hp : p.IsPath) (hw : w ∈ p.support) :
    T.dist u w + T.dist w v = T.dist u v := by
  rw [← path_length_eq_dist hT (p.takeUntil w hw) (hp.takeUntil hw),
    ← path_length_eq_dist hT (p.dropUntil w hw) (hp.dropUntil hw),
    ← path_length_eq_dist hT p hp,
    ← SimpleGraph.Walk.length_append, p.take_spec hw]

private lemma exists_mem_support_dist_eq {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    ∀ {u v : V} (p : T.Walk u v), p.IsPath → ∀ k : ℕ, k ≤ p.length →
      ∃ z ∈ p.support, T.dist u z = k ∧ T.dist z v = p.length - k
  | u, _, .nil, _, k, hk => by
    have hk0 : k = 0 := by
      simp only [SimpleGraph.Walk.length_nil] at hk
      omega
    subst hk0
    exact ⟨u, SimpleGraph.Walk.start_mem_support _, SimpleGraph.dist_self, by simp⟩
  | u, v, .cons h p, hp, 0, _ =>
    ⟨u, SimpleGraph.Walk.start_mem_support _, SimpleGraph.dist_self, by
      rw [Nat.sub_zero]
      exact (path_length_eq_dist hT (.cons h p) hp).symm⟩
  | u, v, .cons h p, hp, k + 1, hk => by
    have hk' : k ≤ p.length := by
      simp only [SimpleGraph.Walk.length_cons] at hk
      omega
    obtain ⟨z, hz, _, hzv⟩ := exists_mem_support_dist_eq hT p hp.of_cons k hk'
    have hz' : z ∈ (SimpleGraph.Walk.cons h p).support := by
      rw [SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem u hz
    have hsum := dist_add_dist_of_mem_support hT (.cons h p) hp hz'
    have hlen : T.dist u v = p.length + 1 := by
      rw [← path_length_eq_dist hT (.cons h p) hp, SimpleGraph.Walk.length_cons]
    refine ⟨z, hz', ?_, ?_⟩
    · omega
    · simp only [SimpleGraph.Walk.length_cons]
      omega

private lemma exists_first_in_list {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (S : List V) :
    ∀ {u v : V} (p : T.Walk u v), v ∈ S →
      ∃ (w : V) (hw : w ∈ p.support), w ∈ S ∧
        ∀ t ∈ (p.takeUntil w hw).support, t ∈ S → t = w
  | u, _, .nil, hu =>
    ⟨u, SimpleGraph.Walk.start_mem_support _, hu, fun t ht _ => by
      simpa [SimpleGraph.Walk.takeUntil_nil, SimpleGraph.Walk.support_nil] using ht⟩
  | u, v, .cons h p, hv => by
    by_cases hu : u ∈ S
    · refine ⟨u, SimpleGraph.Walk.start_mem_support _, hu, fun t ht _ => ?_⟩
      rw [SimpleGraph.Walk.takeUntil_first, SimpleGraph.Walk.support_nil, List.mem_singleton] at ht
      exact ht
    · obtain ⟨w, hw, hwS, hfirst⟩ := exists_first_in_list S p hv
      have huw : u ≠ w := fun heq => hu (heq ▸ hwS)
      have hw' : w ∈ (SimpleGraph.Walk.cons h p).support := by
        rw [SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem u hw
      refine ⟨w, hw', hwS, fun t ht htS => ?_⟩
      rw [SimpleGraph.Walk.takeUntil_cons hw huw h, SimpleGraph.Walk.support_cons,
        List.mem_cons] at ht
      rcases ht with rfl | ht'
      · exact (hu htS).elim
      · exact hfirst t ht' htS

private lemma isPath_append_of_inter_eq_mid {V : Type*} {T : SimpleGraph V}
    {x w y : V} (p₁ : T.Walk x w) (p₂ : T.Walk w y)
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hinter : ∀ t ∈ p₁.support, t ∈ p₂.support → t = w) :
    (p₁.append p₂).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append']
  have hcons : (w :: p₂.support.tail).Nodup := by
    rw [p₂.cons_tail_support]
    exact hp₂.support_nodup
  obtain ⟨hw_not_tail, htail_nodup⟩ := List.nodup_cons.mp hcons
  refine ⟨hp₁.support_nodup, htail_nodup, ?_⟩
  rw [List.disjoint_left]
  intro t ht₁ ht₂
  have htp₂ : t ∈ p₂.support := by
    rw [← p₂.cons_tail_support]
    exact List.mem_cons_of_mem w ht₂
  have htw : t = w := hinter t ht₁ htp₂
  exact hw_not_tail (htw ▸ ht₂)

end OMA.BurnTreeBall

theorem OMA.solution : OMA.R_BurningNumberConjecture_burning_number_conjecture_R2_H2_R1.H1 := by
  classical
  intro V _ T hT o x r
  by_cases hox : T.dist o x ≤ r
  · refine ⟨o, fun y hoy _ => ?_⟩
    exact hoy.trans hox
  · obtain ⟨px, hpx, hpx_len⟩ := hT.connected.exists_path_of_dist x o
    have hrx : r ≤ px.length := by
      rw [hpx_len, SimpleGraph.dist_comm]
      omega
    obtain ⟨z, hzx, hxz, hzo⟩ := OMA.BurnTreeBall.exists_mem_support_dist_eq hT px hpx r hrx
    refine ⟨z, fun y hoy hxy => ?_⟩
    obtain ⟨py, hpy, _⟩ := hT.connected.exists_path_of_dist y o
    obtain ⟨w, hwx, hwy, hfirst⟩ :=
      OMA.BurnTreeBall.exists_first_in_list py.support px py.end_mem_support
    have hpx_w := OMA.BurnTreeBall.dist_add_dist_of_mem_support hT px hpx hwx
    have hpy_w := OMA.BurnTreeBall.dist_add_dist_of_mem_support hT py hpy hwy
    have hq_path : ((px.takeUntil w hwx).append (py.takeUntil w hwy).reverse).IsPath := by
      refine OMA.BurnTreeBall.isPath_append_of_inter_eq_mid
        (px.takeUntil w hwx) (py.takeUntil w hwy).reverse
        (hpx.takeUntil hwx) (hpy.takeUntil hwy).reverse ?_
      intro t ht₁ ht₂
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at ht₂
      exact hfirst t ht₁ (py.support_takeUntil_subset_support hwy ht₂)
    have hxy_eq : T.dist x y = T.dist x w + T.dist y w := by
      rw [← OMA.BurnTreeBall.path_length_eq_dist hT _ hq_path,
        SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
        OMA.BurnTreeBall.path_length_eq_dist hT _ (hpx.takeUntil hwx),
        OMA.BurnTreeBall.path_length_eq_dist hT _ (hpy.takeUntil hwy)]
    have hmem_split : w ∈ (px.takeUntil z hzx).support ∨ w ∈ (px.dropUntil z hzx).support := by
      rw [← SimpleGraph.Walk.mem_support_append_iff, px.take_spec hzx]
      exact hwx
    have htri : T.dist z y ≤ T.dist z w + T.dist w y := hT.connected.dist_triangle
    rw [SimpleGraph.dist_comm (u := o) (v := y), SimpleGraph.dist_comm (u := o) (v := x)] at hoy
    have hwy_comm : T.dist w y = T.dist y w := SimpleGraph.dist_comm
    rcases hmem_split with hw_left | hw_right
    · have hleft :=
        OMA.BurnTreeBall.dist_add_dist_of_mem_support hT (px.takeUntil z hzx) (hpx.takeUntil hzx) hw_left
      have hzw_comm : T.dist z w = T.dist w z := SimpleGraph.dist_comm
      omega
    · have hright :=
        OMA.BurnTreeBall.dist_add_dist_of_mem_support hT (px.dropUntil z hzx) (hpx.dropUntil hzx) hw_right
      omega

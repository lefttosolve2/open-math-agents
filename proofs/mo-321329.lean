import OMAStatements.S_mo_321329
import Mathlib

namespace OMA.P_mo_321329
open Metric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem d_pos {Ω : Set E} (ho : IsOpen Ω) (hne : (frontier Ω).Nonempty) {x : E}
    (hx : x ∈ Ω) : 0 < infDist x (frontier Ω) := by
  have hxf : x ∉ frontier Ω := by
    rw [ho.frontier_eq]; exact fun h => h.2 hx
  exact (isClosed_frontier.notMem_iff_infDist_pos hne).mp hxf

theorem ball_sub {Ω : Set E} (ho : IsOpen Ω) {x : E} (hx : x ∈ Ω) :
    ball x (infDist x (frontier Ω)) ⊆ Ω := by
  intro w hw
  by_contra hwo
  have hpc : IsPreconnected (segment ℝ x w) := (convex_segment x w).isPreconnected
  obtain ⟨f, hfs, hff⟩ : ∃ f ∈ segment ℝ x w, f ∈ frontier Ω := by
    by_contra hnone
    push_neg at hnone
    have hwc : w ∉ closure Ω := by
      intro hw'
      exact hnone w (right_mem_segment ℝ x w) (by rw [ho.frontier_eq]; exact ⟨hw', hwo⟩)
    obtain ⟨p, -, hp1, hp2⟩ := hpc Ω (closure Ω)ᶜ ho isClosed_closure.isOpen_compl
      (fun y hy => by
        by_cases hyo : y ∈ Ω
        · exact Or.inl hyo
        · right; intro hyc
          exact hnone y hy (by rw [ho.frontier_eq]; exact ⟨hyc, hyo⟩))
      ⟨x, left_mem_segment ℝ x w, hx⟩ ⟨w, right_mem_segment ℝ x w, hwc⟩
    exact hp2 (subset_closure hp1)
  have hsub : segment ℝ x w ⊆ closedBall x (dist w x) :=
    (convex_closedBall x (dist w x)).segment_subset (mem_closedBall_self dist_nonneg)
      (by rw [mem_closedBall])
  have h1 : dist f x ≤ dist w x := hsub hfs
  have h2 : infDist x (frontier Ω) ≤ dist x f := infDist_le_dist_of_mem hff
  rw [mem_ball] at hw
  rw [dist_comm] at h2
  linarith

theorem concave {Ω : Set E} (ho : IsOpen Ω) (hc : Convex ℝ Ω) (hne : (frontier Ω).Nonempty)
    {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * infDist x (frontier Ω) + b * infDist y (frontier Ω) ≤
      infDist (a • x + b • y) (frontier Ω) := by
  set dx := infDist x (frontier Ω)
  set dy := infDist y (frontier Ω)
  have hdx := d_pos ho hne hx
  have hdy := d_pos ho hne hy
  set R := a * dx + b * dy with hR
  have hRpos : 0 < R := by
    rcases ha.lt_or_eq with h | h
    · nlinarith [mul_pos h hdx, mul_nonneg hb hdy.le]
    · subst h; nlinarith
  rw [le_infDist hne]
  intro f hf
  by_contra hlt
  push_neg at hlt
  have hfo : f ∉ Ω := by
    rw [ho.frontier_eq] at hf; exact hf.2
  apply hfo
  set z := a • x + b • y
  set u := f - z
  have hu : ‖u‖ < R := by rw [← dist_eq_norm, dist_comm]; exact hlt
  have hp : x + (dx / R) • u ∈ Ω := by
    apply ball_sub ho hx
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hdx.le hRpos.le)]
    calc dx / R * ‖u‖ < dx / R * R := by
          apply mul_lt_mul_of_pos_left hu (div_pos hdx hRpos)
      _ = dx := div_mul_cancel₀ _ hRpos.ne'
  have hq : y + (dy / R) • u ∈ Ω := by
    apply ball_sub ho hy
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hdy.le hRpos.le)]
    calc dy / R * ‖u‖ < dy / R * R := by
          apply mul_lt_mul_of_pos_left hu (div_pos hdy hRpos)
      _ = dy := div_mul_cancel₀ _ hRpos.ne'
  have hcomb := hc hp hq ha hb hab
  have heq : a • (x + (dx / R) • u) + b • (y + (dy / R) • u) = f := by
    have : a • (x + (dx / R) • u) + b • (y + (dy / R) • u) = z + ((a * dx + b * dy) / R) • u := by
      simp only [z, smul_add, smul_smul, add_div, add_smul, mul_div_assoc]; abel
    rw [this, ← hR, div_self hRpos.ne', one_smul]; simp [u]
  rwa [heq] at hcomb

end OMA.P_mo_321329

open Metric OMA.P_mo_321329 in
theorem OMA.solution : type_of% @OMA.S_mo_321329.main := by
  intro n Ω ho hb hc hne
  rcases Set.eq_empty_or_nonempty (frontier Ω) with hf | hf
  · refine ⟨1, one_pos, fun α hα _ => ?_⟩
    simp only [hf, infDist_empty]
    have h1 : {x | x ∈ Ω ∧ α < 0} = ∅ := by ext x; simp; intro; linarith
    have h2 : {x | x ∈ Ω ∧ (0:ℝ) = α} = ∅ := by ext x; simp; intro; linarith
    rw [h1, h2, frontier_empty]
  obtain ⟨x0, hx0⟩ := hne
  refine ⟨infDist x0 (frontier Ω), d_pos ho hf hx0, fun α hα hαε => ?_⟩
  have hcont : Continuous fun x => infDist x (frontier Ω) := continuous_infDist_pt _
  have hSo : IsOpen {x | x ∈ Ω ∧ α < infDist x (frontier Ω)} :=
    ho.inter (isOpen_lt continuous_const hcont)
  rw [hSo.frontier_eq]
  ext x
  simp only [Set.mem_diff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hcl, hns⟩
    have hsub : closure {x | x ∈ Ω ∧ α < infDist x (frontier Ω)} ⊆
        closure Ω ∩ {x | α ≤ infDist x (frontier Ω)} := by
      apply closure_minimal
      · intro y hy; exact ⟨subset_closure hy.1, hy.2.le⟩
      · exact isClosed_closure.inter (isClosed_le continuous_const hcont)
    obtain ⟨h1, h2⟩ := hsub hcl
    have hxo : x ∈ Ω := by
      by_contra hxo
      have : x ∈ frontier Ω := by rw [ho.frontier_eq]; exact ⟨h1, hxo⟩
      have := infDist_zero_of_mem this
      simp only [Set.mem_setOf_eq] at h2
      linarith
    refine ⟨hxo, ?_⟩
    simp only [Set.mem_setOf_eq] at h2
    by_contra hne'
    exact hns ⟨hxo, lt_of_le_of_ne h2 (Ne.symm hne')⟩
  · rintro ⟨hxo, hd⟩
    refine ⟨?_, fun h => absurd h.2 (by rw [hd]; exact lt_irrefl _)⟩
    have ht : Filter.Tendsto (fun t : ℝ => (1 - t) • x + t • x0) (nhdsWithin 0 (Set.Ioi 0))
        (nhds x) := by
      have hc' : Continuous fun t : ℝ => (1 - t) • x + t • x0 := by fun_prop
      have := hc'.tendsto 0
      simp only [sub_zero, one_smul, zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    apply mem_closure_of_tendsto ht
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t htt
    obtain ⟨ht0, ht1⟩ := htt
    refine ⟨hc hxo hx0 (by linarith) ht0.le (by ring), ?_⟩
    have := concave ho hc hf hxo hx0 (a := 1 - t) (b := t) (by linarith) ht0.le (by ring)
    rw [hd] at this
    nlinarith

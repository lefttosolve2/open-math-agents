import OMAStatements.S_mo_42790

open Set

namespace OMA.P_mo_42790

open S_mo_42790

private theorem two_points_in_fiber {X Y : Type*} [MetricSpace X] (f : X → Y)
    (hf : Function.Surjective f) (y : Y) (hdiam : 0 < Metric.ediam (f ⁻¹' {y})) :
    ∃ x x' : X, f x = y ∧ f x' = y ∧ x ≠ x' := by
  obtain ⟨x, hx⟩ := hf y
  by_contra! h
  have hfiber : f ⁻¹' {y} = {x} := by
    ext z
    simp only [mem_preimage, mem_singleton_iff]
    exact ⟨fun hz => (h x z hx hz).symm, fun hz => hz.symm ▸ hx⟩
  simp [hfiber] at hdiam

private theorem find_disjoint_balls {X : Type*} [MetricSpace X]
    {c : ℕ → X} (hc : DenseRange c) {x x' : X} (hne : x ≠ x') :
    ∃ (i j : ℕ) (r : ℚ), x ∈ Metric.closedBall (c i) (r : ℝ) ∧
      x' ∈ Metric.closedBall (c j) (r : ℝ) ∧
      Disjoint (Metric.closedBall (c i) (r : ℝ)) (Metric.closedBall (c j) (r : ℝ)) := by
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (show 0 < dist x x' / 4 by
    exact div_pos (dist_pos.mpr hne) (by norm_num))
  obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp hc x (r : ℝ) hr
  obtain ⟨j, hj⟩ := Metric.denseRange_iff.mp hc x' (r : ℝ) hr
  refine ⟨i, j, r, Metric.mem_closedBall.mpr hi.le, Metric.mem_closedBall.mpr hj.le, ?_⟩
  refine Set.disjoint_left.mpr fun z hz hz' => ?_
  have hiz := Metric.mem_closedBall.mp hz
  have hjz := Metric.mem_closedBall.mp hz'
  have h₁ := dist_triangle x (c i) z
  have h₂ := dist_triangle z (c j) x'
  have h₃ := dist_triangle x z x'
  rw [dist_comm (c i) z] at h₁
  rw [dist_comm (c j) x'] at h₂
  linarith

theorem solution : type_of% @S_mo_42790.main := by
  intro n f hf hs hdiam
  obtain ⟨c, hc⟩ := TopologicalSpace.exists_dense_seq (Space n)
  let K (a : ℕ × ℕ × ℚ) := Metric.closedBall (c a.1) (a.2.2 : ℝ)
  let L (a : ℕ × ℕ × ℚ) := Metric.closedBall (c a.2.1) (a.2.2 : ℝ)
  let I := {a : ℕ × ℕ × ℚ // Disjoint (K a) (L a)}
  let F (a : I) := f '' K a.1 ∩ f '' L a.1
  have hclosed (a : I) : IsClosed (F a) :=
    ((isCompact_closedBall _ _).image hf).isClosed.inter
      ((isCompact_closedBall _ _).image hf).isClosed
  have hcover : ⋃ a, F a = univ := by
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨x, x', hx, hx', hne⟩ := two_points_in_fiber f hs y (hdiam y)
    obtain ⟨i, j, r, hi, hj, hd⟩ := find_disjoint_balls hc hne
    refine mem_iUnion.mpr ⟨⟨(i, j, r), hd⟩, ?_⟩
    exact ⟨⟨x, hi, hx⟩, ⟨x', hj, hx'⟩⟩
  obtain ⟨a, ha⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  let V := interior (F a)
  let U := f ⁻¹' V \ K a.1
  have hVopen : IsOpen V := isOpen_interior
  have hpreimage : IsOpen (f ⁻¹' V) := hVopen.preimage hf
  have hKclosed : IsClosed (K a.1) := Metric.isClosed_closedBall
  have hopen : IsOpen U := IsOpen.inter hpreimage hKclosed.isOpen_compl
  have himage : f '' U = V := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hU, rfl⟩
      exact hU.1
    · intro y hy
      obtain ⟨z, hz, hfz⟩ := (interior_subset hy : y ∈ F a).2
      refine ⟨z, ⟨?_, fun hzK => Set.disjoint_left.mp a.2 hzK hz⟩, hfz⟩
      change f z ∈ V
      rwa [hfz]
  have hnonempty : U.Nonempty := by
    obtain ⟨y, hy⟩ := ha
    have hy' : y ∈ f '' U := himage.symm ▸ hy
    obtain ⟨x, hx, _⟩ := hy'
    exact ⟨x, hx⟩
  refine ⟨U, hopen, hnonempty, himage.symm ▸ hVopen, ?_⟩
  intro y hy
  obtain ⟨x, hx⟩ := hs y
  have hyV : y ∈ V := by
    have hxU := hy (show x ∈ f ⁻¹' {y} from mem_singleton_iff.mpr hx)
    simpa [hx] using (show f x ∈ V from hxU.1)
  obtain ⟨z, hz, hfz⟩ := (interior_subset hyV : y ∈ F a).1
  have hzU := hy (show z ∈ f ⁻¹' {y} from mem_singleton_iff.mpr hfz)
  exact hzU.2 hz

end OMA.P_mo_42790

theorem OMA.solution : type_of% @OMA.S_mo_42790.main := OMA.P_mo_42790.solution

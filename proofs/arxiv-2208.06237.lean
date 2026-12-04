import OMAStatements.S_arxiv_2208_06237
import Mathlib

open OMA.S_arxiv_2208_06237

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_06237.main := by
  intro K _ k S f
  letI : TopologicalSpace S := tropicalTopology S
  have hφ : Continuous (fun v : S => fun h : Kˣ => eval v.val h) := continuous_induced_dom
  have hcont : ∀ g : Kˣ, Continuous fun v : S => eval v.val g :=
    fun g => (continuous_apply g).comp hφ
  have hval : ∀ (v : AddValuation K (Value k)) (g : Kˣ),
      v (g : K) = ((toLex (eval v g) : Lex (Fin k → ℝ)) : WithTop (Lex (Fin k → ℝ))) := by
    intro v g
    have h := (AddValuation.ne_top_iff v).mpr g.ne_zero
    obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.mp h
    unfold eval
    rw [← hx]
    rfl
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro v0 hv0
  simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hv0
  have ha : eval v0.val f ≠ 0 := by
    intro h
    rw [hval, h] at hv0
    exact lt_irrefl _ hv0
  have hapos : 0 < ‖eval v0.val f‖ := norm_pos_iff.mpr ha
  have h1f : (1 + (f : K)) ≠ 0 := by
    intro h
    have hf1 : (f : K) = -1 := by linear_combination h
    rw [hf1, AddValuation.map_neg, AddValuation.map_one] at hv0
    exact lt_irrefl _ hv0
  let u : Kˣ := Units.mk0 _ h1f
  have hu0 : v0.val (u : K) = 0 := by
    show v0.val (1 + (f : K)) = 0
    rw [AddValuation.map_add_eq_of_lt_left _ (by rwa [AddValuation.map_one]),
      AddValuation.map_one]
  have heval0 : ∀ v : AddValuation K (Value k), ∀ g : Kˣ, v (g : K) = 0 → eval v g = 0 := by
    intro v g h
    unfold eval
    rw [h]
    rfl
  refine ⟨{v | eval v.val f ∈ Metric.ball (eval v0.val f) (‖eval v0.val f‖ / 2)} ∩
    {v | eval v.val u ∈ Metric.ball 0 (‖eval v0.val f‖ / 2)}, ?_, ?_, ?_⟩
  · rintro v ⟨hv1, hv2⟩
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le]
    by_contra hle
    push_neg at hle
    simp only [Set.mem_setOf_eq, Metric.mem_ball] at hv1 hv2
    rcases lt_or_eq_of_le hle with hlt | heq0
    · have hu : v.val (u : K) = v.val f := by
        show v.val (1 + (f : K)) = _
        exact AddValuation.map_add_eq_of_lt_right _ (by rwa [AddValuation.map_one])
      have he : eval v.val u = eval v.val f := by
        unfold eval
        rw [hu]
      rw [he] at hv2
      have := dist_triangle (eval v0.val f) (eval v.val f) 0
      rw [dist_zero_right, dist_comm] at this
      linarith
    · have he := heval0 v.val f heq0
      rw [he, dist_comm, dist_zero_right] at hv1
      linarith
  · exact (Metric.isOpen_ball.preimage (hcont f)).inter (Metric.isOpen_ball.preimage (hcont u))
  · refine ⟨?_, ?_⟩
    · show eval v0.val f ∈ Metric.ball (eval v0.val f) (‖eval v0.val f‖ / 2)
      exact Metric.mem_ball_self (by linarith)
    · show eval v0.val u ∈ Metric.ball 0 (‖eval v0.val f‖ / 2)
      rw [heval0 v0.val u hu0]
      exact Metric.mem_ball_self (by linarith)

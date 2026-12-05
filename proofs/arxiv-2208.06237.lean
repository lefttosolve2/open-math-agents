import OMAStatements.S_arxiv_2208_06237
import Mathlib

namespace OMAHelper_2208_06237

open OMA.S_arxiv_2208_06237

variable {K : Type*} [Field K] {k : ℕ}

/-- The value of a unit is the coercion of its evaluation vector. -/
lemma val_eq_coe (v : AddValuation K (Value k)) (u : Kˣ) :
    v (u : K) = ((toLex (eval v u) : Lex (Fin k → ℝ)) : WithTop (Lex (Fin k → ℝ))) := by
  have h : v (u : K) ≠ ⊤ := (AddValuation.ne_top_iff v).2 u.ne_zero
  obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.1 h
  simp [eval, ← hw]

/-- If `v f < 0` then `1 + f` has the same evaluation as `f`. -/
lemma eval_one_add_of_neg (v : AddValuation K (Value k)) (f : Kˣ) (h1 : (1 : K) + f ≠ 0)
    (h : v (f : K) < 0) : eval v (Units.mk0 (1 + (f : K)) h1) = eval v f := by
  have h2 : v (f : K) < v (1 : K) := by rw [AddValuation.map_one]; exact h
  have h3 : v ((1 : K) + f) = v (f : K) := AddValuation.map_add_eq_of_lt_right v h2
  simp [eval, h3]

/-- If `v f = 0` then the evaluation of `f` is zero. -/
lemma eval_of_zero (v : AddValuation K (Value k)) (f : Kˣ) (h : v (f : K) = 0) :
    eval v f = 0 := by
  simp [eval, h]

/-- If `0 < v f` then `1 + f` has evaluation zero. -/
lemma eval_one_add_of_pos (v : AddValuation K (Value k)) (f : Kˣ) (h1 : (1 : K) + f ≠ 0)
    (h : 0 < v (f : K)) : eval v (Units.mk0 (1 + (f : K)) h1) = 0 := by
  have h2 : v (1 : K) < v (f : K) := by rw [AddValuation.map_one]; exact h
  have h3 : v ((1 : K) + f) = v (1 : K) := AddValuation.map_add_eq_of_lt_left v h2
  rw [AddValuation.map_one] at h3
  simp [eval, h3]

/-- If `0 < v f` then the evaluation of `f` is nonzero. -/
lemma eval_ne_zero_of_pos (v : AddValuation K (Value k)) (f : Kˣ)
    (h : 0 < v (f : K)) : eval v f ≠ 0 := by
  intro h0
  have h1 := val_eq_coe v f
  rw [h0] at h1
  rw [h1] at h
  simp at h

end OMAHelper_2208_06237

open OMA.S_arxiv_2208_06237 OMAHelper_2208_06237

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_06237.main := by
  intro K _ k S f
  by_cases hf : (f : K) = -1
  · have hA : {v : S | v.val (f : K) ≤ 0} = Set.univ := by
      ext v
      simp [hf]
    rw [hA]
    exact @isClosed_univ _ (tropicalTopology S)
  · have h1 : (1 : K) + f ≠ 0 := by
      intro h
      apply hf
      linear_combination h
    unfold tropicalTopology
    refine isClosed_induced_iff.2
      ⟨closure ((fun v : S => fun u : Kˣ => eval v.val u) '' {v : S | v.val (f : K) ≤ 0}),
        isClosed_closure, ?_⟩
    apply Set.Subset.antisymm
    · intro v₀ hv₀
      by_contra hv'
      have hv : 0 < v₀.val (f : K) := not_le.1 hv'
      have hw₀ : eval v₀.val f ≠ 0 := eval_ne_zero_of_pos v₀.val f hv
      have hg₀ : eval v₀.val (Units.mk0 (1 + (f : K)) h1) = 0 :=
        eval_one_add_of_pos v₀.val f h1 hv
      have hδ : 0 < dist (eval v₀.val f) 0 / 2 := by
        have := dist_pos.2 hw₀
        linarith
      rw [Set.mem_preimage, mem_closure_iff] at hv₀
      obtain ⟨ψ, ⟨hψf, hψg⟩, ⟨v, hvA, rfl⟩⟩ := hv₀
        ((fun ψ : Kˣ → Fin k → ℝ => ψ f) ⁻¹'
            Metric.ball (eval v₀.val f) (dist (eval v₀.val f) 0 / 2) ∩
          (fun ψ : Kˣ → Fin k → ℝ => ψ (Units.mk0 (1 + (f : K)) h1)) ⁻¹'
            Metric.ball 0 (dist (eval v₀.val f) 0 / 2))
        (IsOpen.inter (Metric.isOpen_ball.preimage (continuous_apply f))
          (Metric.isOpen_ball.preimage (continuous_apply (Units.mk0 (1 + (f : K)) h1))))
        ⟨by simpa using hδ, by simpa [hg₀] using hδ⟩
      simp only [Set.mem_preimage, Metric.mem_ball] at hψf hψg
      have hvA' : v.val (f : K) ≤ 0 := hvA
      rcases lt_or_eq_of_le hvA' with h | h
      · rw [eval_one_add_of_neg v.val f h1 h] at hψg
        have htri := dist_triangle (eval v₀.val f) (eval v.val f) 0
        rw [dist_comm (eval v₀.val f) (eval v.val f)] at htri
        linarith
      · rw [eval_of_zero v.val f h, dist_comm] at hψf
        linarith
    · intro v hv
      exact subset_closure ⟨v, hv, rfl⟩

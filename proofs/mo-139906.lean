import OMAStatements.S_mo_139906
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_139906.main := by
  let G : SimpleGraph (Fin 3) := SimpleGraph.fromRel (fun i j => i = 1 ∨ j = 1)
  have hadj : ∀ i j, G.Adj i j ↔ i ≠ j ∧ (i = 1 ∨ j = 1) := by
    intro i j; simp only [G, SimpleGraph.fromRel_adj]; tauto
  have leaf : ∀ (i : Fin 3), i ≠ 1 → ∀ (z : Fin 3 → ℂ) (s : Finset (Fin 3)),
      (∀ j, j ∈ s ↔ G.Adj i j) → ∑ j ∈ s, z j = z 1 := by
    intro i hi z s hs
    rw [Finset.sum_eq_single 1]
    · intro b hb hb1
      exfalso
      have := (hadj _ _).1 ((hs b).1 hb)
      omega
    · intro h1; exfalso; apply h1
      rw [hs, hadj]
      refine ⟨fun h => hi h, ?_⟩
      simp
  have key : ∀ (c : ℂ) (x : ℝ), ‖c‖ = 1 → x ≠ 0 → ‖(1:ℂ)‖ = 1 → True := fun _ _ _ _ _ => trivial
  have step : ∀ (u v : ℂ) (x : ℝ), ‖u‖ = 1 → ‖v‖ = 1 → u + v = (x : ℂ) * u → u = v ∨ u = -v := by
    intro u v x hu hv h
    have hv' : v = ((x - 1 : ℝ) : ℂ) * u := by push_cast; linear_combination h
    have : |x - 1| = 1 := by
      have := congrArg norm hv'
      rw [hv, norm_mul, hu, Complex.norm_real, Real.norm_eq_abs] at this
      linarith
    rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.1 this with h1 | h1
    · left; rw [hv', h1]; simp
    · right; rw [hv', h1]; simp
  refine ⟨3, G, ?_, ?_, ?_⟩
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨1, fun j => ?_⟩
    by_cases hj : j = 1
    · subst hj; exact SimpleGraph.Reachable.refl _
    · exact (SimpleGraph.Adj.reachable ((hadj _ _).2 ⟨fun h => hj h.symm, by simp⟩))
  · intro h
    have := congrArg (fun H => H.Adj 0 2) h
    simp [hadj] at this
  · intro z a hz ha h
    refine ⟨z 1, fun i => ?_⟩
    have h0 := h 0
    have h2 := h 2
    rw [leaf 0 (by decide) z _ (fun j => by simp [SimpleGraph.mem_neighborFinset])] at h0
    rw [leaf 2 (by decide) z _ (fun j => by simp [SimpleGraph.mem_neighborFinset])] at h2
    have s0 := step _ _ _ (hz 0) (hz 1) h0
    have s2 := step _ _ _ (hz 2) (hz 1) h2
    fin_cases i
    · simpa using s0
    · simp
    · simpa using s2

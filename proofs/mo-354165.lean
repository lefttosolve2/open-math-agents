import OMAStatements.S_mo_354165
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_354165.main := by
  intro G h
  let S : ℕ → Set (ℕ → Fin 4) := fun n =>
    {c | ∀ u v, u < n → v < n → G.Adj u v → c u ≠ c v}
  have hcl : ∀ n, IsClosed (S n) := by
    intro n
    have : S n = ⋂ u, ⋂ v, ⋂ (_ : u < n ∧ v < n ∧ G.Adj u v), {c : ℕ → Fin 4 | c u ≠ c v} := by
      ext c
      simp only [S, Set.mem_setOf_eq, Set.mem_iInter]
      constructor
      · intro H u v ⟨a, b, c'⟩; exact H u v a b c'
      · intro H u v a b c'; exact H u v ⟨a, b, c'⟩
    rw [this]
    refine isClosed_iInter fun u => isClosed_iInter fun v => isClosed_iInter fun _ => ?_
    have : {c : ℕ → Fin 4 | c u ≠ c v} =
        (fun c : ℕ → Fin 4 => (c u, c v)) ⁻¹' {p : Fin 4 × Fin 4 | p.1 ≠ p.2} := rfl
    rw [this]
    exact (isClosed_discrete _).preimage ((continuous_apply u).prodMk (continuous_apply v))
  have hne : ∀ n, (S n).Nonempty := by
    intro n
    obtain ⟨f⟩ := h n
    refine ⟨fun u => if hu : u < n then f ⟨u, hu⟩ else 0, ?_⟩
    intro u v hu hv hadj
    simp only [hu, hv, dite_true]
    exact f.valid (by simpa [SimpleGraph.induce] using hadj)
  have hmono : ∀ n, S (n + 1) ⊆ S n := by
    intro n c hc u v hu hv hadj
    exact hc u v (by omega) (by omega) hadj
  obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S hmono hne
    (hcl 0).isCompact hcl
  refine ⟨SimpleGraph.Coloring.mk c ?_⟩
  intro u v hadj
  have := Set.mem_iInter.1 hc (max u v + 1)
  exact this u v (by omega) (by omega) hadj
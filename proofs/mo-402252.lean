import OMAStatements.S_mo_402252

namespace MO402252Proof

open OMA.S_mo_402252 Filter Topology

lemma rho_nonneg {X : Type} [MetricSpace X] {K : ℕ} (α β : Fin K → X) : 0 ≤ rho α β :=
  le_ciInf fun τ => Finset.sum_nonneg fun i _ => dist_nonneg

lemma rho_le {X : Type} [MetricSpace X] {K : ℕ} (α β : Fin K → X) :
    rho α β ≤ ∑ i, dist (α i) (β i) := by
  have hb : BddBelow (Set.range fun τ : Equiv.Perm (Fin K) => ∑ i, dist (α i) (β (τ i))) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact Finset.sum_nonneg fun _ _ => dist_nonneg⟩
  have h := ciInf_le hb (1 : Equiv.Perm (Fin K))
  simp only [Equiv.Perm.coe_one, id_eq] at h
  exact h

theorem seq_compact (X : Type) [MetricSpace X] [CompactSpace X] (K : ℕ) (a : ℕ → Fin K → X) :
    ∃ (x : Fin K → X) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => rho (a (φ n)) x) atTop (𝓝 0) := by
  obtain ⟨x, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (x := a) (fun n => Set.mem_univ _)
  refine ⟨x, φ, hφ, ?_⟩
  have hcoord : ∀ i, Tendsto (fun n => dist (a (φ n) i) (x i)) atTop (𝓝 0) := by
    intro i
    have := (continuous_apply i).continuousAt.tendsto.comp hlim
    exact (tendsto_iff_dist_tendsto_zero.mp this)
  have hsum : Tendsto (fun n => ∑ i, dist (a (φ n) i) (x i)) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin K)) (fun i _ => hcoord i)
    simpa using this
  exact squeeze_zero (fun n => rho_nonneg _ _) (fun n => rho_le _ _) hsum

end MO402252Proof

theorem OMA.solution : type_of% @OMA.S_mo_402252.main := by
  intro X _ _ K a
  exact MO402252Proof.seq_compact X K a

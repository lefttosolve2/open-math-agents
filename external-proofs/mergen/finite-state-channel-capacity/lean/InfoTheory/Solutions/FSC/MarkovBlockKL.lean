import InfoTheory.Solutions.FSC.BlockKL
import InfoTheory.Solutions.FSC.Gap
import InfoTheory.Solutions.FSC.Markov
import InfoTheory.Solutions.FSC.Deficit

/-!
# Linear KL loss for the control projection of a catalogue Markov input

Conditioning on past control symbols produces an arbitrary distribution over
the input windows of the generator. A single block length and positive loss
apply to every such distribution and to every physical initial posterior.
-/

namespace InfoTheory.Solutions.FSC

open InfoTheory.Problems.FiniteStateChannelCapacity

theorem markov_control_kl_linear {M : ℕ} (Q : MarkovInput 4 M) (proj : Fin 4 → Bool) :
    ∃ L : ℕ, 0 < L ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (j : ℕ),
        (j : ℝ) * δ ≤ klDivergence (markovControlDist Q proj (M + j * L) (by omega))
          (optimalLaw (M + j * L) x hx) := by
  obtain ⟨L, hL, δ, hδ, hgap⟩ := Gap.markovBlockGap Q proj
  refine ⟨L, hL, δ, hδ, ?_⟩
  intro x hx
  let J (n : ℕ) (a : Fin n → Bool) : ProbDist (Fin L → Bool) :=
    optimalLaw L (wordEnd Renewal.next x (List.ofFn a)) (posteriorEnd_mem (List.ofFn a) hx)
  refine klDivergence_mixture_blocks_ge M L δ (markovControlDist Q proj)
    (fun n => optimalLaw n x hx) (fun w => controlDist Q proj w L) J ?_ ?_ ?_ ?_
  · exact fun n => optimalLaw_pos n x hx
  · intro n hn a
    obtain ⟨ρ, hρ⟩ := exists_window_posterior Q proj hn a
    exact ⟨ρ, hρ L⟩
  · exact fun _ a b => optimalLaw_append_pmf x hx a b
  · intro n a ρ D hD
    exact hgap _ (posteriorEnd_mem (List.ofFn a) hx) ρ D hD

end InfoTheory.Solutions.FSC

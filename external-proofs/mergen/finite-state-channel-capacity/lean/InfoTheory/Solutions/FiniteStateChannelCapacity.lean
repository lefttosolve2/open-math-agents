import InfoTheory.Solutions.FSC.BlockInformation
import InfoTheory.Solutions.FSC.MarkovBlockKL
import InfoTheory.Solutions.FSC.Rates

/-!
# Leonard MacEachern's two-state reset/erasure counterexample

The receiver sees the control and the revealed payload bits. Independent fair
payloads attain the resulting entropy bound at every blocklength. A bounded
potential identifies the optimal control law. The probabilities of its return
words violate every finite linear recurrence, whereas a fixed Markov kernel on
input windows obeys such a recurrence under every initialization. Applying a
finite-block divergence bound repeatedly gives strict loss in the catalogue's
asymptotic rate.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.FSC

open InfoTheory.Problems.FiniteStateChannelCapacity

/-- The optimizer with initial state zero and fair payloads supplies a common
lower bound for both physical initial states. -/
theorem channel_capacity : fscCapacity channel = capacityBits := by
  have hx : (0 : ℝ) ∈ Set.Icc 0 1 := by simp
  apply capacity_eq_of_block_bounds channel 0 capacityBits boundaryBits
  · intro n
    let A := optimalLaw n 0 hx
    refine ⟨fairPayloadInput A, fun s => ?_⟩
    rw [fscBlockMI_fairPayloadInput]
    apply (blockDeficit_optimal_lower n 0 hx).trans
    apply add_le_add le_rfl
    refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (A.nonneg a)
    apply rewardSum_mono
    split <;> norm_num
  · intro n P
    have hb := fscBlockMI_le_entropy_reward n 0 P
    have hd := blockDeficit_upper n 0 hx (inputControlLaw P)
    have hk := Bridge.klDivergence_nonneg (inputControlLaw P) (optimalLaw n 0 hx)
      (absCont_optimalLaw (inputControlLaw P) 0 hx)
    simp only [show (0 : Fin 2) ≠ 1 by decide, ite_false] at hb
    exact hb.trans (hd.trans (sub_le_self _ hk))

/-- Every catalogue input kernel, with any distribution on its initial window,
has a strict asymptotic rate loss on the concrete rational channel. -/
theorem channel_markovRate_lt {M : ℕ} (Q : MarkovInput 4 M) :
    fscMarkovRate channel Q < capacityBits := by
  have hx : (0 : ℝ) ∈ Set.Icc 0 1 := by simp
  obtain ⟨L, hL, δ, hδ, hgap⟩ := markov_control_kl_linear Q control
  apply markovRate_lt_of_block_loss channel Q (markovDist Q) (fun _ _ => rfl) 0 capacityBits_pos hδ hL (B := boundaryBits)
  intro j
  let n := M + j * L
  let P := markovDist Q n (Nat.le_add_right _ _)
  have hb := fscBlockMI_le_entropy_reward n 0 P
  have hd := blockDeficit_upper n 0 hx (inputControlLaw P)
  have hk : (j : ℝ) * δ ≤ klDivergence (inputControlLaw P) (optimalLaw n 0 hx) := hgap 0 hx j
  simp only [show (0 : Fin 2) ≠ 1 by decide, ite_false] at hb
  exact hb.trans (hd.trans (sub_le_sub_left hk _))

end InfoTheory.Solutions.FSC

namespace InfoTheory.Solutions.FiniteStateChannelCapacity

open InfoTheory.Problems.FiniteStateChannelCapacity

/-- Disproof of finite-order Markov attainment for the frozen catalogue statement. -/
theorem disproof : ¬ InfoTheory.Problems.FiniteStateChannelCapacity.Statement := by
  intro allChannels
  obtain ⟨M, Q, hQ⟩ := allChannels 4 6 2 (by decide) (by decide) (by decide)
    FSC.channel FSC.channel_indecomposable
  exact (FSC.channel_markovRate_lt Q).ne (hQ.trans FSC.channel_capacity)

end InfoTheory.Solutions.FiniteStateChannelCapacity

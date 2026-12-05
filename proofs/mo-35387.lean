import OMAStatements.S_mo_35387
import Mathlib

/-!
Both sides are rewritten as the double sum over j, t of
(χ(-(j k)) s_j a) (χ(t k) conj (s_t b)), with χ = stdAddChar. On the left one swaps the sums and
substitutes j = t + lag, using χ(-((t + lag) k)) χ(t k) = χ(-(lag k)); on the right one expands
the product of the two sums and uses conj χ(-x) = χ(x).
-/

theorem OMA.solution : type_of% @OMA.S_mo_35387.main := by
  intro N _ ι signal a b k
  have hstar : ∀ x : ZMod N, star (ZMod.stdAddChar (-x)) = ZMod.stdAddChar x := by
    intro x
    rw [AddChar.map_neg_eq_conj, starRingEnd_apply, star_star]
  have hshift : ∀ t lag : ZMod N,
      ZMod.stdAddChar (-((t + lag) * k)) * ZMod.stdAddChar (t * k) =
        ZMod.stdAddChar (-(lag * k)) := by
    intro t lag
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  have hL : ZMod.dft (fun lag : ZMod N => ∑ t : ZMod N, signal (t + lag) a * star (signal t b)) k
      = ∑ j : ZMod N, ∑ t : ZMod N, (ZMod.stdAddChar (-(j * k)) * signal j a) *
          (ZMod.stdAddChar (t * k) * star (signal t b)) := by
    rw [ZMod.dft_apply]
    simp_rw [smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_comm.trans ?_
    refine Eq.trans ?_ Finset.sum_comm
    refine Finset.sum_congr rfl fun t _ => ?_
    refine Fintype.sum_equiv (Equiv.addLeft t) _ _ fun lag => ?_
    simp only [Equiv.coe_addLeft]
    rw [← hshift t lag]
    ring
  have hR : ZMod.dft signal k a * star (ZMod.dft signal k b)
      = ∑ j : ZMod N, ∑ t : ZMod N, (ZMod.stdAddChar (-(j * k)) * signal j a) *
          (ZMod.stdAddChar (t * k) * star (signal t b)) := by
    rw [ZMod.dft_apply, Finset.sum_apply, Finset.sum_apply, star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, star_mul', hstar]
  rw [hL, hR]

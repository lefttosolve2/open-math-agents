import OMAReductions.R_oeis_a097977_R1
import Mathlib.Tactic

-- Step oeis-a097977.R1.H1: hypothesis H1 of reduction oeis-a097977.R1
-- Credit: @ehsanmok

namespace OMA.A097977H1Proof

theorem step (q m : ℕ) (hq : q.Prime) (hm : Squarefree m) (hc : Nat.Coprime q m) :
    Squarefree (q * m) ∧ (q * m).primeFactors.card = m.primeFactors.card + 1 := by
  refine ⟨(Nat.squarefree_mul_iff.mpr ⟨hc, hq.squarefree, hm⟩), ?_⟩
  rw [Nat.Coprime.primeFactors_mul hc, Finset.card_union_of_disjoint hc.disjoint_primeFactors,
    hq.primeFactors, Finset.card_singleton, add_comm]

theorem base (q : ℕ) (hq : q.Prime) : Squarefree q ∧ q.primeFactors.card = 1 :=
  ⟨hq.squarefree, by rw [hq.primeFactors, Finset.card_singleton]⟩

theorem sol : OMA.R_oeis_a097977_R1.H1 := by
  intro n h1 h6
  interval_cases n
  · exact ⟨2, by norm_num, base 3 (by norm_num)⟩
  · have h := step 3 5 (by norm_num) (base 5 (by norm_num)).1 (by norm_num)
    rw [(base 5 (by norm_num)).2] at h
    exact ⟨13, by norm_num, h⟩
  · have h0 := base 7 (by norm_num)
    have h1 := step 5 7 (by norm_num) h0.1 (by norm_num)
    have h2 := step 2 35 (by norm_num) h1.1 (by norm_num)
    rw [h1.2, h0.2] at h2
    exact ⟨67, by norm_num, h2⟩
  · have h0 := base 11 (by norm_num)
    have h1 := step 7 11 (by norm_num) h0.1 (by norm_num)
    have h2 := step 5 77 (by norm_num) h1.1 (by norm_num)
    have h3 := step 3 385 (by norm_num) h2.1 (by norm_num)
    rw [h2.2, h1.2, h0.2] at h3
    exact ⟨1151, by norm_num, h3⟩
  · have h0 := base 17 (by norm_num)
    have h1 := step 13 17 (by norm_num) h0.1 (by norm_num)
    have h2 := step 7 221 (by norm_num) h1.1 (by norm_num)
    have h3 := step 3 1547 (by norm_num) h2.1 (by norm_num)
    have h4 := step 2 4641 (by norm_num) h3.1 (by norm_num)
    rw [h3.2, h2.2, h1.2, h0.2] at h4
    exact ⟨9277, by norm_num, h4⟩
  · have h0 := base 19 (by norm_num)
    have h1 := step 17 19 (by norm_num) h0.1 (by norm_num)
    have h2 := step 13 323 (by norm_num) h1.1 (by norm_num)
    have h3 := step 11 4199 (by norm_num) h2.1 (by norm_num)
    have h4 := step 7 46189 (by norm_num) h3.1 (by norm_num)
    have h5 := step 5 323323 (by norm_num) h4.1 (by norm_num)
    rw [h4.2, h3.2, h2.2, h1.2, h0.2] at h5
    exact ⟨1616609, by norm_num, h5⟩

end OMA.A097977H1Proof

theorem OMA.solution : OMA.R_oeis_a097977_R1.H1 := OMA.A097977H1Proof.sol

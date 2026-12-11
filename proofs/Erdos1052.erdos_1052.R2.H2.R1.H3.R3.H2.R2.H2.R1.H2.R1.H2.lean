import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2_H2_R1_H2_R1
import Mathlib.Algebra.BigOperators.Associated
-- Erdős 1052. Reduction by @parker-spec. Proof by LocalSymmetry.
-- A maximal prime cannot divide a successor here: the sole possible
-- multiple is the maximal prime itself, whereas the successor is even.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2_H2_R1_H2_R1.H2 := by
  intro c _ _ _ _ σ _ _
  refine ⟨0, ?_⟩
  intro a S b u _ _ _ hS hp heq ⟨p, hpS, hmax, hpu⟩
  exfalso
  have P := (hp p hpS).1
  have hdiv : p ∣ u * (∏ q ∈ S, (1+q)) := by
    rw [heq]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun x => x) hpS) _
  obtain ⟨q, hq, hd⟩ := (P.prime.dvd_finsetProd_iff _).mp ((P.dvd_mul.mp hdiv).resolve_left hpu)
  have hp3 := (Finset.mem_Icc.mp (hS hpS)).1
  have hq3 := (Finset.mem_Icc.mp (hS hq)).1
  have hqp := hmax q hq
  have hpo := P.eq_two_or_odd
  have hqo := (hp q hq).1.eq_two_or_odd
  have hl := Nat.le_of_dvd (by omega : 0 < 1+q) hd
  have hne : p ≠ 1+q := by omega
  have := Nat.le_of_dvd (by omega : 0 < 1+q-p) (Nat.dvd_sub hd (dvd_refl p))
  omega

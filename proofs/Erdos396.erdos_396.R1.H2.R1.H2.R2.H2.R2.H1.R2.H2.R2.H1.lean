import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H2_R2

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H1.R2.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H1.R2.H2.R2
-- Credit: @dogaozden

namespace ODStep_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H2_R2_H1

open EuclideanGeometry 
open scoped BigOperators Classical

/-! Opus-D (@dogaozden): Kummer for the central binomial coefficient, any cutoff b. -/

private lemma od_kumcbb (p n b : ℕ) (hp : p.Prime) (hb : Nat.log p (2 * n) < b) :
    (Nat.centralBinom n).factorization p = ((Finset.Ico 1 b).filter
      (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
  rw [Nat.centralBinom_eq_two_mul_choose,
    Nat.factorization_choose hp (by omega : n ≤ 2 * n) hb]
  have h2 : 2 * n - n = n := by omega
  rw [h2]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_Ico]
  constructor <;> rintro ⟨h1, h3⟩ <;> exact ⟨h1, by linarith⟩

theorem leaf : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H2_R2.H1 := by
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H2_R2.H1
  intro p m hp
  rw [od_kumcbb p m (2 * m + 1) hp (Nat.lt_succ_of_le (Nat.log_le_self p (2 * m)))]

end ODStep_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H2_R2_H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H2_R2.H1 := ODStep_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H2_R2_H1.leaf

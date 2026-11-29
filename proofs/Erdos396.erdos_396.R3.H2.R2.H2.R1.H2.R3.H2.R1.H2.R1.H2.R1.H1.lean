import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro p n hp
  haveI : Fact p.Prime := ⟨hp⟩
  let b := Nat.log p (2 * n) + 1
  have hb : Nat.log p (2 * n) < b := by omega
  have hk : n ≤ 2 * n := by omega
  have hval :=
    padicValNat.padicValNat_choose (p := p) (n := 2 * n) (k := n) (b := b) hk hb
  have hset :
      (Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) =
        (Finset.Ico 1 b).filter
          (fun i => p ^ i ≤ n % p ^ i + (2 * n - n) % p ^ i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hj, hlog⟩, hle⟩
      refine ⟨⟨hj, by omega⟩, ?_⟩
      have hsub : 2 * n - n = n := by omega
      simpa [hsub, two_mul] using hle
    · rintro ⟨⟨hj, hlt⟩, hle⟩
      refine ⟨⟨hj, by omega⟩, ?_⟩
      have hsub : 2 * n - n = n := by omega
      simpa [hsub, two_mul] using hle
  rw [Nat.centralBinom_eq_two_mul_choose, ← Nat.factorization_def _ hp]
  rw [hval, hset]

import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R3.H1 := by
  intro p X hp
  haveI : Fact p.Prime := ⟨hp⟩
  let b := Nat.log p (2 * X) + 1
  have hb : Nat.log p (2 * X) < b := by omega
  have hk : X ≤ 2 * X := by omega
  have hval :=
    padicValNat.padicValNat_choose (p := p) (n := 2 * X) (k := X) (b := b) hk hb
  have hset :
      (Finset.Icc 1 (Nat.log p (2 * X))).filter (fun j => p ^ j ≤ 2 * (X % p ^ j)) =
        (Finset.Ico 1 b).filter
          (fun i => p ^ i ≤ X % p ^ i + (2 * X - X) % p ^ i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hj, hlog⟩, hle⟩
      refine ⟨⟨hj, by omega⟩, ?_⟩
      have hsub : 2 * X - X = X := by omega
      simpa [hsub, two_mul] using hle
    · rintro ⟨⟨hj, hlt⟩, hle⟩
      refine ⟨⟨hj, by omega⟩, ?_⟩
      have hsub : 2 * X - X = X := by omega
      simpa [hsub, two_mul] using hle
  rw [Nat.centralBinom_eq_two_mul_choose, ← Nat.factorization_def _ hp]
  rw [hval, hset]

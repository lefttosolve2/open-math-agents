import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

-- Count using complete blocks of length p raised to the number of lower digits.
def H1 : Prop :=
  ∀ k M T p : ℕ, k + 1 < M → 3 ≤ p → p.Prime → p ≤ M * T →
    ∃ S : Finset ℕ,
      S.card ≤ 8 * (k + 1) * (M * T) / (p * 2 ^ (Nat.log p (M * T) / 2)) ∧
      ∀ t < T, (M * (t + 1) - 1) % p ≤ k →
        (∀ a : ℕ, 2 * (((M * (t + 1) - 1) / p ^ a) % p) ≤ p) → t ∈ S

-- Prime reciprocal sums over successive digit depths have a geometric weight.
def H2 : Prop :=
  ∀ K M C : ℕ, 0 < C → ∃ D L : ℕ, 1 ≤ D ∧ 4 ≤ L ∧ ∀ T ≥ L,
    (∑ p ∈ ((range (M * T + 1)).filter (fun p =>
      p.Prime ∧ Nat.log 2 T < p ∧ p ^ D ≤ M * T)),
      K * (M * T) / (p * 2 ^ (Nat.log p (M * T) / 2))) ≤ T / C

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro hcount hsum k M C hM hC
  obtain ⟨D, L, hD, hL, hs⟩ := hsum (8 * (k + 1)) M C hC
  refine ⟨D, L, ?_⟩
  intro T hT
  let P := (range (M * T + 1)).filter (fun p =>
    p.Prime ∧ Nat.log 2 T < p ∧ p ^ D ≤ M * T)
  have hlog : 2 ≤ Nat.log 2 T := Nat.le_log_of_pow_le (by decide) (by omega)
  have sub (p : ℕ) (hp : p ∈ P) := mem_filter.mp hp
  have covers (p : ℕ) (hp : p ∈ P) := hcount k M T p hM
    (by have := (sub p hp).2.2.1; omega) (sub p hp).2.1
    (by have := mem_range.mp (sub p hp).1; omega)
  let S (p : ℕ) := if h : p ∈ P then (covers p h).choose else ∅
  refine ⟨P.biUnion S, (card_biUnion_le.trans ((sum_le_sum ?_).trans (hs T hT))), ?_⟩
  · intro p hp
    simpa [S, hp] using (covers p hp).choose_spec.1
  · intro t ht p hp hl hd hr ha
    have hle : p ≤ p ^ D := by
      calc
        p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ D := Nat.pow_le_pow_right hp.pos hD
    have hm : p ∈ P := mem_filter.mpr ⟨mem_range.mpr (by omega), hp, hl, hd⟩
    exact mem_biUnion.mpr ⟨p, hm, by simpa [S, hm] using (covers p hm).choose_spec.2 t ht hr ha⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

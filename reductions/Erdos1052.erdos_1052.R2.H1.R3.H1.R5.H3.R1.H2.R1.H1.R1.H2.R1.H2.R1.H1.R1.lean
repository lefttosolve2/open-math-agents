import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

open Finset Polynomial

def H1 : Prop :=
  ∀ n p q : ℕ, Erdos1052.IsUnitaryPerfect n → p ∈ n.primeFactors → p ≠ 2 →
    2 < q → (n.factorization p).factorization q ≤
      (n.primeFactors.filter (fun s => s % q = 1)).card

def H2 : Prop :=
  ∃ M C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ q : ℕ, M + 2 < q → (n.primeFactors.filter (fun s => s % q = 1)).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  classical
  intro lower upper J
  obtain ⟨M, C, bound⟩ := upper
  refine ⟨M, C + 1, ?_⟩
  intro n hn four E size r hr prime A hA q
  let S := A.filter (fun a => a.primeFactors.sup id = q)
  have sub : (S.image (fun a : ℕ => q ^ a.factorization q)) ⊆
      (range (C + 1)).image (fun k : ℕ => q ^ k) := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨haA, heq⟩ := mem_filter.mp ha
    obtain ⟨_, ⟨t, ht, large⟩, p, hp, oddp, hpa, _⟩ := mem_filter.mp (hA haA)
    have hle : t ≤ a.primeFactors.sup id := le_sup (f := id) ht
    have big : M + 2 < q := by omega
    have k := lower n p q hn hp oddp (by omega)
    rw [hpa] at k
    exact mem_image.mpr ⟨_, mem_range.mpr (Nat.lt_succ_of_le
      (k.trans (bound n hn four q big))), rfl⟩
  exact (card_le_card sub).trans (card_image_le.trans (by simp))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

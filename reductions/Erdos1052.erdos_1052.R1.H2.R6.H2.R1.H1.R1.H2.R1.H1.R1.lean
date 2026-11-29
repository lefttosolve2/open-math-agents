import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H1_R1_H2_R1

/-! Split each exponent-one divisor contribution into its valuation and odd part. -/

open scoped Finset
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    Nat.Coprime (padicValNat 2 n) (2 ^ padicValNat 2 n + 1) →
    ∀ r q p : ℕ, r.Prime → r ≠ 2 → q.Prime → q ≠ 2 → p.Prime →
    2 * q ∣ p - 1 → r ^ q ∣ n → q ^ 2 * p ∣ n →
    ((n.primeFactors.filter (fun t => n.factorization t = 1)).image (fun t => ((t + 1).factorization 2))).card ≤ K

def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    Nat.Coprime (padicValNat 2 n) (2 ^ padicValNat 2 n + 1) →
    ∀ r q p : ℕ, r.Prime → r ≠ 2 → q.Prime → q ≠ 2 → p.Prime →
    2 * q ∣ p - 1 → r ^ q ∣ n → q ^ 2 * p ∣ n →
    ((n.primeFactors.filter (fun t => n.factorization t = 1)).image (fun t => ((t + 1) / 2 ^ (t + 1).factorization 2))).card ≤ K


theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H1_R1_H2_R1.H1 := by
  rintro ⟨K, hK⟩ ⟨L, hL⟩
  refine ⟨K * L, ?_⟩
  intro n hn hc r q p hr hr2 hq hq2 hp hm hd he
  let S := n.primeFactors.filter (fun t => n.factorization t = 1)
  let e := fun t : ℕ => (t + 1).factorization 2
  let d := fun t : ℕ => (t + 1) / 2 ^ e t
  have hrec (t : ℕ) : 2 ^ e t * d t = t + 1 :=
    Nat.ordProj_mul_ordCompl_eq_self (t + 1) 2
  have hcard : S.card ≤ (S.image e ×ˢ S.image d).card := by
    apply Finset.card_le_card_of_injOn (fun t => (e t, d t))
    · intro t ht
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem e ht, Finset.mem_image_of_mem d ht⟩
    · intro t _ u _ h
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      exact Nat.add_right_cancel ((hrec t).symm.trans (by rw [h₁, h₂, hrec]))
  rw [Finset.card_product] at hcard
  exact hcard.trans (Nat.mul_le_mul (hK n hn hc r q p hr hr2 hq hq2 hp hm hd he)
    (hL n hn hc r q p hr hr2 hq hq2 hp hm hd he))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H1_R1_H2_R1_H1_R1

import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1_H2_R2

/-! Split the packing estimate by the common orders of two and three. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1

open scoped Classical

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ t : ℕ, ∀ S : Finset ℕ,
      let a := 4*t+2
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      let T := S.filter (fun p =>
        (p ∣ 2 ^ (2*t+1) + 1 - 2 ^ (t+1) ∧ 1 + p = 2 * ordCompl[2] (1 + p)) ∧
        let q := ordCompl[2] (1 + p)
        q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1)
      ∀ d : ℕ, ∀ L ⊆ T.filter (fun p => orderOf (2 : ZMod p) = d),
        (∀ x ∈ L, ∀ y ∈ L, x < y → x ^ 2 < y) →
        (L.image (fun p : ℕ => d / Nat.gcd d (((1 + ordCompl[2] (1 + p)).factorization 2) + 1))).card ≤ K

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ t : ℕ, ∀ S : Finset ℕ,
      let a := 4*t+2
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      let T := S.filter (fun p =>
        (p ∣ 2 ^ (2*t+1) + 1 - 2 ^ (t+1) ∧ 1 + p = 2 * ordCompl[2] (1 + p)) ∧
        let q := ordCompl[2] (1 + p)
        q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1)
      ∀ d : ℕ, ∀ L ⊆ T.filter (fun p => orderOf (2 : ZMod p) = d),
        (∀ x ∈ L, ∀ y ∈ L, x < y → x ^ 2 < y) →
        ∀ e : ℕ, (∀ p ∈ L, orderOf (3 : ZMod p) = e) → L.card ≤ K

lemma secondary_order (p q : ℕ) (hp : 1 + p = 2 * q) (hq : ordCompl[2] (1 + q) = 1) :
    orderOf (3 : ZMod p) = orderOf (2 : ZMod p) /
      Nat.gcd (orderOf (2 : ZMod p)) (((1 + q).factorization 2) + 1) := by
  let k := (1 + q).factorization 2
  have hk : 2 ^ k = 1 + q := by
    simpa [hq, k] using Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  have hn : 2 ^ (k + 1) = p + 3 := by rw [pow_succ, hk]; omega
  have hm : (2 : ZMod p) ^ (k + 1) = 3 := by
    have h := congrArg (fun n : ℕ => (n : ZMod p)) hn
    simpa using h
  rw [← hm, orderOf_pow' (2 : ZMod p) (Nat.succ_ne_zero k)]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1_H2_R2.H1 := by
  classical
  intro spread multiplicity c hc hp
  obtain ⟨A, hA⟩ := spread c hc hp
  obtain ⟨B, hB⟩ := multiplicity c hc hp
  refine ⟨A * B, ?_⟩
  intro t S a b u ha hs hsub hpr heq T d L hL hsep
  let f := fun p : ℕ => orderOf (3 : ZMod p)
  have hImage : (L.image f).card ≤ A  := by
    have h := hA t S ha hs hsub hpr heq d L hL hsep
    convert h using 1
    apply congrArg Finset.card
    apply Finset.image_congr
    intro p hmem
    obtain ⟨ht, hd⟩ := Finset.mem_filter.mp (hL hmem)
    have ht' := (Finset.mem_filter.mp ht).2
    simpa [f, hd] using secondary_order p _ ht'.1.2 ht'.2.2.2.2.2
  have hFiber (e : ℕ) : (L.filter (fun p => f p = e)).card ≤ B := by
    apply hB t S ha hs hsub hpr heq d _ (Finset.Subset.trans (Finset.filter_subset _ _) hL)
    · intro x hx y hy
      exact hsep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
    · exact fun p h => (Finset.mem_filter.mp h).2
  calc
    L.card = ∑ e ∈ L.image f, (L.filter (fun p => f p = e)).card := by
      exact Finset.card_eq_sum_card_image f L
    _ ≤ ∑ _e ∈ L.image f, B := Finset.sum_le_sum (fun e _ => hFiber e)
    _ ≤ A * B := by simpa using Nat.mul_le_mul_right B hImage

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1

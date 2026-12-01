import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1

/-- Beyond the exceptional first layer, the plus factor has a prime
with the full multiplicative order. -/
def H1 : Prop :=
  ∀ x p j : ℕ, 1 < x → p.Prime → p ≠ 2 → 2 ≤ j →
    ∃ r : ℕ, r.Prime ∧ orderOf (x : ZMod r) = 2 * p ^ j ∧ r ∣ x ^ (p ^ j) + 1

/-- A full-order divisor in a layer survives at the top of the tower
and lies in the required residue class. -/
def H2 : Prop :=
  ∀ x p j k r : ℕ, p.Prime → p ≠ 2 → 0 < j → j ≤ k → r.Prime →
    orderOf (x : ZMod r) = 2 * p ^ j → r ∣ x ^ (p ^ j) + 1 →
    r ∈ (x ^ (p ^ k) + 1).primeFactors.filter (fun t => p ∣ t - 1)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro primitive lift p q e hp hp2 hq he _
  let k := e.factorization p
  obtain ⟨m, hm⟩ := Nat.ordProj_dvd e p
  have hexp : e = m * p ^ k := by
    exact hm.trans (Nat.mul_comm _ _)
  have hmpos : m ≠ 0 := by
    intro hz
    simp [hz] at hexp
    omega
  let x := q ^ m
  have hx : 1 < x := one_lt_pow₀ hq.one_lt hmpos
  let S := (x ^ (p ^ k) + 1).primeFactors.filter (fun t => p ∣ t - 1)
  have layer (i : Fin (k - 1)) : ∃ r ∈ S,
      orderOf (x : ZMod r) = 2 * p ^ (i.val + 2) := by
    obtain ⟨r, hr, ho, hd⟩ := primitive x p (i.val + 2) hx hp hp2 (by omega)
    exact ⟨r, lift x p _ k r hp hp2 (by omega) (by have := i.isLt; omega) hr ho hd, ho⟩
  choose f hf hord using layer
  have hinj : Function.Injective f := by
    intro a b hab
    have h := hord a
    rw [hab, hord b] at h
    have hpow : p ^ (b.val + 2) = p ^ (a.val + 2) := by omega
    have := (pow_right_injective₀ hp.pos hp.ne_one) hpow
    apply Fin.ext
    omega
  have bound := Fintype.card_le_of_injective (fun i => (⟨f i, hf i⟩ : S))
    (fun a b h => hinj (congrArg Subtype.val h))
  simp only [Fintype.card_fin, Fintype.card_coe] at bound
  change k ≤ _ + 1
  have ht : q ^ e = x ^ (p ^ k) := by rw [← pow_mul, ← hexp]
  rw [ht]
  change k ≤ S.card + 1
  omega

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1

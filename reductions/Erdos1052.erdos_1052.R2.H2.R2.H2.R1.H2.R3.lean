import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1

/-! Follow the two children of a nonseed fork one level down.
If neither successor hits the simple support, their joint odd part divides
the fixed powerful core, so only their powers of two need bounding. In
the other case at least one child has a further prime descendant. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3

/-- A terminal pair has a joint odd residual paid for by the fixed core. -/
def H1 : Prop := ∀ (c a u : ℕ) (S : Finset ℕ),
  (∀ t ∈ S, t.Prime) →
  u * (∏ z ∈ S, (1+z)) = (2*(2^a*c))*(∏ z ∈ S,z) →
  ∀ p ∈ S, ∀ r ∈ S, p ≠ r →
  (¬ ∃ w ∈ S, w ∣ 1+p ∨ w ∣ 1+r) →
  ordCompl[2] (1+p) * ordCompl[2] (1+r) ∣ c

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ z ∈ c.primeFactors, 2 ≤ c.factorization z) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ z ∈ b.primeFactors, (1 + z ^ b.factorization z)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ z ∈ S, z.Prime ∧ ¬z ∣ b) →
      u * (∏ z ∈ S, (1+z)) = (2*b)*(∏ z ∈ S,z) →
      ∀ q ∈ S, ¬q ∣ 2^a+1 → ∀ p r : ℕ, p.Prime → r.Prime →
        p ∈ S → r ∈ S → p ≠ r → p*r ∣ 1+q → 
          ordCompl[2] (1+p) * ordCompl[2] (1+r) ∣ c →
          min (ordProj[2] (1+p)) (ordProj[2] (1+r)) ≤ B

def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ z ∈ c.primeFactors, 2 ≤ c.factorization z) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ z ∈ b.primeFactors, (1 + z ^ b.factorization z)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ z ∈ S, z.Prime ∧ ¬z ∣ b) →
      u * (∏ z ∈ S, (1+z)) = (2*b)*(∏ z ∈ S,z) →
      ∀ q ∈ S, ¬q ∣ 2^a+1 → ∀ p r : ℕ, p.Prime → r.Prime →
        p ∈ S → r ∈ S → p ≠ r → p*r ∣ 1+q → 
          (∃ w ∈ S, w ∣ 1+p ∨ w ∣ 1+r) → min p r ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1.H2 := by
  classical
  intro extract ends branch c hc hpow
  obtain ⟨K,hK⟩ := ends c hc hpow
  obtain ⟨B,hB⟩ := branch c hc hpow
  refine ⟨max (K*c) B, ?_⟩
  intro a S b u ha hcard hsub hs bal q hq hseed p r hp hr hps hrs hne hd
  by_cases extra : ∃ w ∈ S, w ∣ 1+p ∨ w ∣ 1+r
  · exact (hB a S ha hcard hsub hs bal q hq hseed p r hp hr hps hrs hne hd extra).trans (le_max_right ..)
  let m := ordCompl[2] (1+p) * ordCompl[2] (1+r)
  have pp := Nat.ordProj_mul_ordCompl_eq_self (1+p) 2
  have rr := Nat.ordProj_mul_ordCompl_eq_self (1+r) 2
  have mc : m ∣ c := extract c a u S (fun z hz => (hs z hz).1) bal p hps r hrs hne extra
  have cap := Nat.le_of_dvd hc.pos mc
  have ppos : 0 < ordCompl[2] (1+p) := by
    apply Nat.pos_of_ne_zero
    intro hz
    have hn : ordProj[2] (1+p) * ordCompl[2] (1+p) ≠ 0 := pp.trans_ne (by omega)
    exact hn (by rw [hz, Nat.mul_zero])
  have rpos : 0 < ordCompl[2] (1+r) := by
    apply Nat.pos_of_ne_zero
    intro hz
    have hn : ordProj[2] (1+r) * ordCompl[2] (1+r) ≠ 0 := rr.trans_ne (by omega)
    exact hn (by rw [hz, Nat.mul_zero])
  have pc : ordCompl[2] (1+p) ≤ c := (Nat.le_mul_of_pos_right _ rpos).trans cap
  have rc : ordCompl[2] (1+r) ≤ c := (Nat.le_mul_of_pos_left _ ppos).trans cap
  have small := hK a S ha hcard hsub hs bal q hq hseed p r hp hr hps hrs hne hd mc
  apply le_trans _ (le_max_left ..)
  rcases le_total (ordProj[2] (1+p)) (ordProj[2] (1+r)) with h | h
  · rw [min_eq_left h] at small
    have hh := Nat.mul_le_mul small pc
    rw [pp] at hh
    omega
  · rw [min_eq_right h] at small
    have hh := Nat.mul_le_mul small rc
    rw [rr] at hh
    omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3

import OMAReductions.R_Erdos396_erdos_396_R4_H2_R4_H2_R2_H2_R1_H2_R1

/-! Transfer a carry count on an aligned power family to the maximal exponent budget. -/

namespace OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R2_H2_R1_H2_R1_H2_R1

open Finset

/-- Select a parameter on a monomial progression by counting the positions
where doubling crosses a prime-power boundary. -/
def H1 : Prop :=
  ∀ L : ℕ, ∃ u : ℕ, 2 ≤ u ∧ ∀ A R : ℕ, 0 < A → 0 < R →
    ∃ t : ℕ, 0 < t ∧ ∀ d : ℕ, 0 < d → d ≤ L →
      let X := A*t^R
      let n := X-1
      ∀ p ∈ (X-d).primeFactors, L < p →
        Nat.log p (X-d) / u ≤
          ((Ico 1 (Nat.log p (n+n)+1)).filter
            (fun j => p^j ≤ n % p^j + n % p^j)).card

/-- An admissible power exponent gives a lower bound on the totient
budget of the maximal admissible exponent. -/
def H2 : Prop :=
  ∀ X y r u : ℕ, 0 < X → 2 ≤ y → 0 < r → r ∣ X →
    2*(u+1)*r.totient ≤ r →
    let m := y^r
    let g := X.gcd (m.primeFactors.gcd (fun p => m.factorization p))
    u ≤ g / (2*g.totient) - 1

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R2_H2_R1_H2_R1.H2 := by
  intro select budget k
  obtain ⟨u,hu,chooseParam⟩ := select (k+1)
  obtain ⟨A,R,hA,hR,family⟩ :=
    OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R2.aligned_power_family k u
  obtain ⟨t,ht,carry⟩ := chooseParam A R hA hR
  let X := A*t^R
  obtain ⟨hX,hM,window⟩ := family t ht
  refine ⟨X,hX,hM,?_⟩
  intro d hd hk
  obtain ⟨r,y,hr,hy,divides,ratio,shape⟩ := window d hd hk
  change X = d*y^r at shape
  have quot : X / d = y^r := by rw [shape, Nat.mul_div_cancel_left _ hd]
  have hb := budget X y r u (lt_trans (Nat.zero_lt_succ k) hX) hy hr divides ratio
  dsimp only at hb
  rw [← quot] at hb
  refine ⟨⟨_,shape⟩,quot ▸ Nat.one_lt_pow hr.ne' hy,hu.trans hb,?_⟩
  intro p hp high
  have c := carry d hd hk p hp high
  let n := X-1
  have count := Nat.factorization_choose' (n := n) (k := n)
    (Nat.mem_primeFactors.mp hp).1 (Nat.lt_succ_self (Nat.log p (n+n)))
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul (X-1), count]
  exact (Nat.div_le_div_left hb (by omega)).trans c

end OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R2_H2_R1_H2_R1_H2_R1

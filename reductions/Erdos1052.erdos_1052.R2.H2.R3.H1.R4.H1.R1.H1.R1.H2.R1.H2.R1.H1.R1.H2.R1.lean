import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-! Cancel the Mersenne partners and collect their shifts into one power of two. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

open scoped Classical

/-- Remove disjoint pairs from a balanced support and cancel their common factors. -/
def H1 : Prop :=
  ∀ (S L : Finset ℕ) (f : ℕ → ℕ) (u v : ℕ),
    L ⊆ S → L.image f ⊆ S → Disjoint L (L.image f) → Set.InjOn f L →
    (∀ p ∈ L, 0 < f p ∧ 1 + p = 2 * f p) →
    u * (∏ p ∈ S, (1+p)) = v * ∏ p ∈ S, p →
    let R := S \ (L ∪ L.image f)
    u * (∏ p ∈ R, (1+p)) * (∏ p ∈ L, (2*(1+f p))) =
      v * (∏ p ∈ R, p) * ∏ p ∈ L, p

/-- Bound lacunary prime factors of the reduced balance with binary numerator shifts. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ (t : ℕ) (R L : Finset ℕ) (d e : ℕ),
      let a := 4*t+2
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      let f := fun p : ℕ => ordCompl[2] (1+p)
      let U := R ∪ (L ∪ L.image f)
      5 ≤ a → 4 ≤ U.card → U ⊆ Finset.Icc 3 u →
      (∀ p ∈ U, p.Prime ∧ ¬ p ∣ b) →
      Disjoint R (L ∪ L.image f) →
      (∀ p ∈ L, p ∣ 2^(2*t+1)+1-2^(t+1) ∧ 1+p = 2*f p ∧
        3 < f p ∧ f p % 8 = 7 ∧ f p % 3 = 1 ∧ ordCompl[2] (1+f p) = 1 ∧
        orderOf (2 : ZMod p) = d ∧ orderOf (3 : ZMod p) = e) →
      (∀ x ∈ L, ∀ y ∈ L, x < y → x^2 < y) →
      u * (∏ p ∈ R, (1+p)) * 2^(∑ p ∈ L, ((1+f p).factorization 2 + 1)) =
        (2*b) * (∏ p ∈ R, p) * ∏ p ∈ L, p → L.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  classical
  intro cancel pack c hc hpow
  obtain ⟨K,hK⟩ := pack c hc hpow
  refine ⟨K, ?_⟩
  intro t S a b u ha hs hsub hpr hbal T d L hL hsep e he
  let f := fun p : ℕ => ordCompl[2] (1+p)
  have spec (p : ℕ) (hp : p ∈ L) := Finset.mem_filter.mp (hL hp)
  have info (p : ℕ) (hp : p ∈ L) := Finset.mem_filter.mp (spec p hp).1
  have eqn (p : ℕ) (hp : p ∈ L) : 1+p = 2*f p := (info p hp).2.1.2
  have mod8 (p : ℕ) (hp : p ∈ L) : f p % 8 = 7 := (info p hp).2.2.2.2.1
  have subL : L ⊆ S := fun p hp => (info p hp).1
  have subF : L.image f ⊆ S := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    exact (info p hp).2.2.1
  have dis : Disjoint L (L.image f) := by
    apply Finset.disjoint_left.mpr
    intro p hp him
    obtain ⟨r,hr,h⟩ := Finset.mem_image.mp him
    have := mod8 r hr
    have := mod8 p hp
    have := eqn p hp
    omega
  have inj : Set.InjOn f L := by
    intro x hx y hy h
    have := eqn x hx
    have := eqn y hy
    omega
  let R := S \ (L ∪ L.image f)
  have hu : R ∪ (L ∪ L.image f) = S :=
    Finset.sdiff_union_of_subset (Finset.union_subset subL subF)
  apply hK t R L d e ha (hu ▸ hs) (hu ▸ hsub) (hu ▸ hpr)
  · exact Finset.sdiff_disjoint
  · intro p hp
    have h := (info p hp).2
    exact ⟨h.1.1,h.1.2,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2,(spec p hp).2,he p hp⟩
  · exact hsep
  · have binary (p : ℕ) (hp : p ∈ L) :
        2 ^ ((1+f p).factorization 2 + 1) = 2*(1+f p) := by
      have hodd : ordCompl[2] (1+f p) = 1 := (info p hp).2.2.2.2.2.2
      have hpow : 2 ^ ((1+f p).factorization 2) = 1+f p := by
        simpa [hodd] using Nat.ordProj_mul_ordCompl_eq_self (1+f p) 2
      rw [pow_succ, hpow, Nat.mul_comm]
    rw [← Finset.prod_pow_eq_pow_sum]
    change u * (∏ p ∈ R, (1+p)) * (∏ p ∈ L, 2^((1+f p).factorization 2+1)) = _
    rw [Finset.prod_congr rfl binary]
    apply cancel S L f u (2*b) subL subF dis inj _ hbal
    intro p hp
    have h : 3 < f p := (info p hp).2.2.2.1
    exact ⟨by omega,eqn p hp⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1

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
      ∀ P : Finset ℕ, P ⊆ S.filter (fun p =>
        (p ∣ 2 ^ (2*t+1) + 1 + 2 ^ (t+1) ∧ 1 + p = 2 * ordCompl[2] (1 + p)) ∧
        let q := ordCompl[2] (1 + p)
        q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1) →
        (∀ x ∈ P, ∀ y ∈ P, x < y →
          (orderOf (2 : ZMod x)).factorization 3 ≠ (orderOf (2 : ZMod y)).factorization 3 ∧
          orderOf (2 : ZMod y) ∣ orderOf (2 : ZMod x)) → P.card ≤ K

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ t : ℕ, ∀ S : Finset ℕ,
      let a := 4*t+2
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      ∀ e : ℕ, ∀ P : Finset ℕ, P ⊆ S.filter (fun p =>
        (p ∣ 2 ^ (2*t+1) + 1 + 2 ^ (t+1) ∧ 1 + p = 2 * ordCompl[2] (1 + p)) ∧
        let q := ordCompl[2] (1 + p)
        q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1) →
        (∀ p ∈ P, (orderOf (2 : ZMod p)).factorization 3 = e) →
        (∀ x ∈ P, ∀ y ∈ P, x < y →
          orderOf (2 : ZMod x) ≠ orderOf (2 : ZMod y) ∧
          orderOf (2 : ZMod y) ∣ orderOf (2 : ZMod x)) → P.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  classical
  intro levels fibers c hc hp
  obtain ⟨L, hL⟩ := levels c hc hp
  obtain ⟨F, hF⟩ := fibers c hc hp
  refine ⟨F * L, ?_⟩
  intro t S a b u ha hs hsub hprime he P hP chain
  specialize hL t S ha hs hsub hprime he
  specialize hF t S ha hs hsub hprime he
  let v (p : ℕ) := (orderOf (2 : ZMod p)).factorization 3
  let E := P.image v
  have witness (e : ℕ) (he : e ∈ E) : ∃ p ∈ P, v p = e := Finset.mem_image.mp he
  let f (e : ℕ) := if he : e ∈ E then (witness e he).choose else 0
  have spec (e : ℕ) (he : e ∈ E) : f e ∈ P ∧ v (f e) = e := by
    simpa only [f, dif_pos he] using (witness e he).choose_spec
  have sub : E.image f ⊆ P := by
    intro p h
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
    exact (spec e he).1
  have bound := hL (E.image f) (sub.trans hP) (by
    intro x hx y hy hxy
    refine ⟨?_, (chain x (sub hx) y (sub hy) hxy).2⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    change v (f i) ≠ v (f j)
    rw [(spec i hi).2, (spec j hj).2]
    exact fun h => hxy.ne (congrArg f h))
  have size : (E.image f).card = E.card := Finset.card_image_of_injOn (by
    intro i hi j hj h
    simpa only [(spec i hi).2, (spec j hj).2] using congrArg v h)
  rw [size] at bound
  calc
    P.card ≤ F * E.card := Finset.card_le_mul_card_image (f := v) P F (by
      intro e he
      exact hF e _ ((Finset.filter_subset _ _).trans hP)
        (fun p hp => (Finset.mem_filter.mp hp).2)
        (fun x hx y hy => chain x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1))
    _ ≤ F * L := Nat.mul_le_mul_left F bound

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1

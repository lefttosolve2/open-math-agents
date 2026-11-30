import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1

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
          orderOf (2 : ZMod x) ∣ orderOf (2 : ZMod y)) →
        (P.image (fun p => ordProj[3] (orderOf (2 : ZMod p)))).card ≤ K

def H2 : Prop :=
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
          orderOf (2 : ZMod x) ∣ orderOf (2 : ZMod y)) →
        (P.image (fun p => ordCompl[3] (orderOf (2 : ZMod p)))).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  classical
  intro left right c hc hfac
  obtain ⟨L, hl⟩ := left c hc hfac
  obtain ⟨R, hr⟩ := right c hc hfac
  refine ⟨L*R, ?_⟩
  intro t S a b u ha hs hsub hp he P hP chain
  let d (p : ℕ) := orderOf (2 : ZMod p)
  let f (p : ℕ) := ordProj[3] (d p)
  let g (p : ℕ) := ordCompl[3] (d p)
  have mono (x) (hx : x ∈ P) (y) (hy : y ∈ P) (lt : x < y) :=
    (chain x hx y hy lt).2
  have hl' : (P.image f).card ≤ L := hl t S ha hs hsub hp he P hP mono
  have hr' : (P.image g).card ≤ R := hr t S ha hs hsub hp he P hP mono
  let F (p : ℕ) := (f p, g p)
  have inj : Set.InjOn F P := by
    intro x hx y hy hxy
    have hd : d x = d y := by
      simpa only [F, f, g, Nat.ordProj_mul_ordCompl_eq_self] using
        congrArg (fun z : ℕ × ℕ => z.1*z.2) hxy
    rcases lt_trichotomy x y with lt | eq | gt
    · exact ((chain x hx y hy lt).1 hd).elim
    · exact eq
    · exact ((chain y hy x hx gt).1 hd.symm).elim
  have sub : P.image F ⊆ (P.image f) ×ˢ (P.image g) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem f hx, Finset.mem_image_of_mem g hx⟩
  have cnt := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inj, Finset.card_product] at cnt
  exact cnt.trans (Nat.mul_le_mul hl' hr')

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1

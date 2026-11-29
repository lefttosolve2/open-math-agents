import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

/- A first exponent giving minus one is half the order of two.
Its quotient in any other such exponent is odd. -/
def H1 : Prop :=
  ∀ p b d : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 2 ^ b →
    p ∣ 1 + 2 ^ d → (∀ e < d, ¬ p ∣ 1 + 2 ^ e) →
    let u := ordCompl[2] d
    d = 2 ^ b.factorization 2 * u ∧ u ∣ ordCompl[2] b ∧
      orderOf (2 : ZMod p) = 2 * d

def H2 : Prop :=
  ∃ C : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 →
    q.Prime → q ≠ 2 →
    let a := n.factorization 2
    let m := 1 + 2 ^ (ordCompl[q] a)
    (1 + 2 ^ a).factorization q + 2 ≤ n.factorization q →
    (2 * q - 1) ^ 2 ≤ m →
    let b := ordCompl[q] a
    ∀ U : Finset ℕ, (∀ u ∈ U, u ∣ ordCompl[2] b ∧
      ∃ p ∈ m.primeFactors, p ^ 2 ≤ m ∧ n.factorization p = 1 ∧
        q ∣ 1 + p ∧ orderOf (2 : ZMod p) = 2 * (2 ^ b.factorization 2 * u)) →
      (∀ u ∈ U, ∀ v ∈ U, u ≠ v → Nat.Coprime u v) → U.card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  rintro hOrder ⟨C,hC⟩
  refine ⟨C, ?_⟩
  intro n q hn ha hq hne
  dsimp only
  intro hv hs T ht _ hc
  classical
  let b := ordCompl[q] (n.factorization 2)
  let f := fun d : ℕ => ordCompl[2] d
  have info (d : ℕ) (hd : d ∈ T) :
      d = 2 ^ b.factorization 2 * f d ∧ f d ∣ ordCompl[2] b ∧
      ∃ p ∈ (1 + 2 ^ b).primeFactors, p ^ 2 ≤ 1 + 2 ^ b ∧
        n.factorization p = 1 ∧ q ∣ 1 + p ∧ orderOf (2 : ZMod p) = 2 * d := by
    obtain ⟨p,hp,hsize,hval,hqdiv,hdvd,hmin⟩ := (Finset.mem_filter.mp (ht hd)).2
    have pp := Nat.prime_of_mem_primeFactors hp
    have pd := Nat.dvd_of_mem_primeFactors hp
    have pn : p ≠ 2 := by
      rintro rfl
      have hthree : q ∣ 3 := hqdiv
      have he := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hthree
      rcases he with he | he
      · exact hq.ne_one he
      · have nz : b ≠ 0 := by
          intro hz
          change (2*q-1)^2 ≤ 1 + 2^b at hs
          simp [he,hz] at hs
        change 2 ∣ 1 + 2 ^ b at pd
        have powdiv : 2 ∣ 2 ^ b := dvd_pow_self 2 nz
        omega
    obtain ⟨he,hu,ho⟩ := hOrder p b d pp pn pd hdvd hmin
    exact ⟨he,hu,p,hp,hsize,hval,hqdiv,ho⟩
  have hi : Set.InjOn f (↑T) := by
    intro x hx y hy h
    exact (info x hx).1.trans ((congrArg (fun u => 2 ^ b.factorization 2 * u) h).trans (info y hy).1.symm)
  rw [← Finset.card_image_of_injOn hi]
  apply hC n q hn ha hq hne hv hs
  · intro u hu
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨he,hdiv,p,hp,hsize,hval,hqd,ho⟩ := info d hd
    exact ⟨hdiv,p,hp,hsize,hval,hqd,ho.trans (congrArg (2 * ·) he)⟩
  · intro u hu v hvv ne
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hvv
    exact hc x hx y hy (fun e => ne (congrArg f e))

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

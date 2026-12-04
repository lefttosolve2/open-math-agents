import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

-- Bound growth by higher powers of primes already present.
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p % 8 = 1 → B < n.factorization p →
    ∀ (a : ZMod p) (T : Finset ℕ),
    (∀ e ∈ T, ∃ q ∈ n.primeFactors, q ≠ p ∧ (q : ZMod p) = a ∧
      n.factorization q = e ∧ orderOf a ∣ e + e ∧ ¬ orderOf a ∣ e) →
    (∀ x ∈ T, ∀ y ∈ T, x < y → x ∣ y) →
    ∀ S : Finset ℕ, (∀ e ∈ T, e.primeFactors = S) → T.card ≤ B

-- Bound growth by acquisition of new prime divisors.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p % 8 = 1 → B < n.factorization p →
    ∀ (a : ZMod p) (T : Finset ℕ),
    (∀ e ∈ T, ∃ q ∈ n.primeFactors, q ≠ p ∧ (q : ZMod p) = a ∧
      n.factorization q = e ∧ orderOf a ∣ e + e ∧ ¬ orderOf a ∣ e) →
    (∀ x ∈ T, ∀ y ∈ T, x < y → x ∣ y) →
    (∀ x ∈ T, ∀ y ∈ T, x < y → ∃ r ∈ y.primeFactors, r ∉ x.primeFactors) → T.card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A + B + A * B, ?_⟩
  intro n hn hc p hp ho hm he a T hw hd
  let supports := T.image Nat.primeFactors
  have lift (S : supports) : ∃ e ∈ T, Nat.primeFactors e = S.val :=
    Finset.mem_image.mp S.property
  choose rep hmem hrep using lift
  let U := supports.attach.image rep
  have sub : U ⊆ T := by
    intro x hx
    obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hx
    exact hmem S
  have unique : Set.InjOn Nat.primeFactors (U : Set ℕ) := by
    intro x hx y hy eq
    obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨R, _, rfl⟩ := Finset.mem_image.mp hy
    exact congrArg rep (Subtype.ext ((hrep S).symm.trans (eq.trans (hrep R))))
  have hU : U.card ≤ B := by
    apply hB n hn hc p hp ho hm (by omega) a U
      (fun e h => hw e (sub h)) (fun x hx y hy => hd x (sub hx) y (sub hy))
    intro x hx y hy hlt
    by_contra! h
    have inc : x.primeFactors ⊆ y.primeFactors :=
      Nat.primeFactors_mono (hd x (sub hx) y (sub hy) hlt) (by omega)
    exact hlt.ne (unique hx hy (Finset.Subset.antisymm inc h))
  have sc : supports.card ≤ B := by
    have inj : Function.Injective rep := by
      intro S R eq
      exact Subtype.ext ((hrep S).symm.trans ((congrArg Nat.primeFactors eq).trans (hrep R)))
    simpa [U, Finset.card_image_of_injective _ inj] using hU
  have fibers (S) (_ : S ∈ supports) : (T.filter (fun e => Nat.primeFactors e = S)).card ≤ A := by
    apply hA n hn hc p hp ho hm (by omega) a _
      (fun e h => hw e (Finset.mem_filter.mp h).1)
      (fun x hx y hy => hd x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1) S
    exact fun e h => (Finset.mem_filter.mp h).2
  exact (Finset.card_le_mul_card_image T A fibers).trans
    ((Nat.mul_le_mul_left A sc).trans (by omega))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

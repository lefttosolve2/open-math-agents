import OMAReductions.R_oeis_a271510_R1

/-!
Two representations survive a nonzero common scaling. Move the finite
checks at scale factors 2, 3, 5 and 7 into an exact obstruction and leave
only the scales and kernels that survive it.
-/

namespace OMA.R_oeis_a271510_R1_H2_R1

open OMA.S_oeis_a271510

def H1 : Prop :=
  ∀ scale kernel : ℕ, 0 < scale →
    ((2 ∣ scale ∧ kernel ∈ ({7,23,71,77,105,191,215,311,335,2903} : Finset ℕ)) ∨
      ((3 ∣ scale ∨ 5 ∣ scale ∨ 7 ∣ scale) ∧
        (kernel ∈ ({7,23,71,77,105,191,215,311,335,2903} : Finset ℕ) ∨
          kernel ∈ ({6,15,47,138} : Finset ℕ)))) →
    1 < a (scale^2*kernel)

def H2 : Prop :=
  ∀ scale kernel : ℕ, 1 < scale →
    (kernel ∈ ({7,23,71,77,105,191,215,311,335,2903} : Finset ℕ) ∨
      kernel ∈ ({6,15,47,138} : Finset ℕ)) →
    ¬ 3 ∣ scale → ¬ 5 ∣ scale → ¬ 7 ∣ scale →
    (2 ∣ scale → kernel ∈ ({6,15,47,138} : Finset ℕ)) →
    a (scale^2*kernel) = 1 →
    scale^2*kernel ∈ ({0,7,23,71,77,105,191,215,311,335,2903} : Finset ℕ) ∨
      ∃ k m : ℕ, m ∈ ({6,15,47,138} : Finset ℕ) ∧ scale^2*kernel=4^k*m

theorem main : H1 → H2 → OMA.R_oeis_a271510_R1.H2 := by
  intro forbidden residual scale kernel hs hsf hk ha
  by_cases hk0 : kernel=0
  · exact Or.inl (by simp [hk0])
  by_cases hs1 : scale=1
  · simpa [hs1] using hk
  have kind : kernel ∈ ({7,23,71,77,105,191,215,311,335,2903} : Finset ℕ) ∨
      kernel ∈ ({6,15,47,138} : Finset ℕ) := by
    rcases hk with h | ⟨k,m,hm,he⟩
    · exact Or.inl (by simpa [hk0] using h)
    · have hkz : k=0 := by
        by_contra hne
        have h4 : 4 ∣ 4^k := dvd_pow_self _ hne
        have hdiv : 4 ∣ kernel := he ▸ h4.trans (dvd_mul_right _ _)
        exact (Nat.squarefree_iff_prime_squarefree.mp hsf) 2 Nat.prime_two hdiv
      exact Or.inr (by simpa [he,hkz] using hm)
  have noSmall : ¬ (3 ∣ scale ∨ 5 ∣ scale ∨ 7 ∣ scale) := by
    intro d
    have h := forbidden scale kernel hs (Or.inr ⟨d,kind⟩)
    omega
  have evenClass (h : 2 ∣ scale) : kernel ∈ ({6,15,47,138} : Finset ℕ) := by
    rcases kind with primary | tail
    · have impossible := forbidden scale kernel hs (Or.inl ⟨h,primary⟩)
      omega
    · exact tail
  exact residual scale kernel (by omega) kind
    (fun h => noSmall (Or.inl h))
    (fun h => noSmall (Or.inr (Or.inl h)))
    (fun h => noSmall (Or.inr (Or.inr h))) evenClass ha

end OMA.R_oeis_a271510_R1_H2_R1

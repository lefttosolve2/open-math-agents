import OMAReductions.R_oeis_a389860_R1_H1_R2

/-!
Use a prime switch at a common factor whose prime support contains that of
the predecessor of the switching prime.
-/

namespace OMA.R_oeis_a389860_R1_H1_R2_H1_R1

private def canSwitch (a : ℕ) : Prop :=
  ∃ p m : ℕ, p.Prime ∧ 2 < p ∧ 0 < m ∧ ¬ p ∣ m ∧
    (∀ q : ℕ, q.Prime → q ∣ p - 1 → q ∣ m) ∧
    (a = p*m ∨ a = (p-1)*m)

/-- In the prime switch, the predecessor only needs to have its prime
factors present in the common factor. Their powers may differ. -/
def H1 : Prop :=
  ∀ p m : ℕ, p.Prime → ¬ p ∣ m →
    (∀ q : ℕ, q.Prime → q ∣ p-1 → q ∣ m) →
    ((p-1)*m).totient = (p*m).totient

/-- Remaining inputs have no such prime switch and are multiples of 36. -/
def H2 : Prop :=
  ∀ a : ℕ, 0 < a → 4 ∣ a → 9 ∣ a → 2^39 ∣ a.totient →
    10^203 < a.totient → ¬ canSwitch a →
    ∃ b : ℕ, 0 < b ∧ b.totient = a.totient ∧ b ≠ a

private theorem switch_three {a : ℕ} (ha : 0 < a) (h4 : 4 ∣ a) (h9 : ¬ 9 ∣ a) :
    canSwitch a := by
  have support {m : ℕ} (hm : 2 ∣ m) :
      ∀ q : ℕ, q.Prime → q ∣ 3-1 → q ∣ m := by
    intro q hq hqd
    have : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hqd
    simpa [this] using hm
  by_cases h3 : 3 ∣ a
  · obtain ⟨m, hm⟩ := h3
    have hm2 : 2 ∣ m := by
      have h := (by decide : 2 ∣ 4).trans h4
      rw [hm] at h
      exact (Nat.prime_two.dvd_mul.mp h).resolve_left (by decide)
    have hm3 : ¬ 3 ∣ m := by
      intro h
      apply h9
      rw [hm]
      exact Nat.mul_dvd_mul_left 3 h
    exact ⟨3, m, by decide, by decide, by omega, hm3, support hm2, Or.inl hm⟩
  · obtain ⟨m, hm⟩ := h4
    have hm3 : ¬ 3 ∣ 2*m := by
      intro h
      apply h3
      rw [hm, show 4*m = 2*(2*m) by omega]
      exact dvd_mul_of_dvd_right h 2
    exact ⟨3, 2*m, by decide, by decide, by omega, hm3,
      support (dvd_mul_right 2 m), Or.inr (by omega)⟩

theorem main : H1 → H2 → OMA.R_oeis_a389860_R1_H1_R2.H1 := by
  intro swap residual a ha h4 hval hlarge
  by_cases hs : canSwitch a
  · obtain ⟨p, m, hp, hp2, hm, hpm, support, hshape⟩ := hs
    have he := swap p m hp hpm support
    have hlt : (p-1)*m < p*m := Nat.mul_lt_mul_of_pos_right (by omega) hm
    rcases hshape with rfl | rfl
    · exact ⟨(p-1)*m, Nat.mul_pos (by omega) hm, he, hlt.ne⟩
    · exact ⟨p*m, Nat.mul_pos hp.pos hm, he.symm, hlt.ne.symm⟩
  · have h9 : 9 ∣ a := by
      by_contra h
      exact hs (switch_three ha h4 h)
    exact residual a ha h4 h9 hval hlarge hs

end OMA.R_oeis_a389860_R1_H1_R2_H1_R1

import OMAStatements.S_oeis_a390795

open OMA.S_oeis_a390795

namespace OMA.R_oeis_a390795_R1

theorem basic_divisor {y : ℕ} (hy : InPracticalHalves y) :
    y = 1 ∨ 2 ∣ y ∨ 3 ∣ y := by
  by_contra! H
  rcases hy with rfl | ⟨_, practical⟩
  · omega
  obtain ⟨s, hs, total⟩ := practical 4 (by omega)
  have small : s ⊆ ({1, 2} : Finset ℕ) := by
    intro d hd
    have dvd := (Nat.mem_divisors.mp (hs hd)).1
    have lower := (Nat.pos_of_mem_divisors (hs hd))
    have upper : d ≤ 4 := by
      rw [← total]
      exact Finset.single_le_sum (fun i _ => Nat.zero_le i) hd
    simp only [Finset.mem_insert, Finset.mem_singleton]
    interval_cases d <;> omega
  have bound := Finset.sum_le_sum_of_subset_of_nonneg small (f := fun i : ℕ => i)
    (fun i _ _ => Nat.zero_le i)
  simp at bound
  omega

private theorem parity_table : ∀ u x z : ZMod 8,
    (2*u+1)^4 + x^2 + 3*z^2 ≠ 7 := by decide +kernel

private theorem three_table : ∀ h x z : ZMod 9,
    h^4 + x^2 + 3*z^2 ≠ 6 := by decide +kernel

/-- On this progression every odd fourth-power parameter forces y to be one. -/
theorem odd_shift {k u x y z : ℕ} (hy : InPracticalHalves y)
    (eq : (2*u+1)^4 + x^2 + 2*y^2 + 3*z^2 = 72*k+15) : y = 1 := by
  rcases basic_divisor hy with h | ⟨v, rfl⟩ | ⟨v, rfl⟩
  · exact h
  · have mod8 := congrArg (fun t : ℕ => (t : ZMod 8)) eq
    push_cast at mod8
    exfalso
    apply parity_table u x z
    calc
      _ = (2*(u : ZMod 8)+1)^4 + x^2 + 2*(2*v)^2 + 3*z^2 := by ring_nf; simp only [show (8 : ZMod 8) = 0 by decide, mul_zero, add_zero]
      _ = _ := by simpa only [show (72 : ZMod 8) = 0 by decide, show (15 : ZMod 8) = 7 by decide, zero_mul, zero_add] using mod8
  · have mod9 := congrArg (fun t : ℕ => (t : ZMod 9)) eq
    push_cast at mod9
    exfalso
    apply three_table (2*u+1) x z
    calc
      _ = (2*(u : ZMod 9)+1)^4 + x^2 + 2*(3*v)^2 + 3*z^2 := by ring_nf; simp only [show (18 : ZMod 9) = 0 by decide, mul_zero, add_zero]
      _ = _ := by simpa only [show (72 : ZMod 9) = 0 by decide, show (15 : ZMod 9) = 6 by decide, zero_mul, zero_add] using mod9

private theorem missing_ten : ∀ x y z : ZMod 16, x^2 + 2*y^2 + 3*z^2 ≠ 10 := by
  have squares : ∀ a : ZMod 16, a^2 = 0 ∨ a^2 = 1 ∨ a^2 = 4 ∨ a^2 = 9 := by decide +kernel
  intro x y z
  rcases squares x with hx | hx | hx | hx <;>
    rcases squares y with hy | hy | hy | hy <;>
    rcases squares z with hz | hz | hz | hz <;> rw [hx, hy, hz] <;> decide

theorem odd_on_ten {k h x y z : ℕ} (eq : h^4 + x^2 + 2*y^2 + 3*z^2 = 16*k+10) :
    h % 2 = 1 := by
  by_contra bad
  have he : h = 2 * (h / 2) := by omega
  rw [he] at eq
  have m := congrArg (fun t : ℕ => (t : ZMod 16)) eq
  push_cast at m
  rw [mul_pow, show (2 : ZMod 16)^4 = 0 by decide, zero_mul, zero_add,
    show (16 : ZMod 16) = 0 by decide, zero_mul, zero_add] at m
  exact missing_ten x y z m

/-- On 10 modulo 16 only the odd shifts need to be considered. -/
def H1 : Prop := ∀ k : ℕ, ∃ p x y z, ((p-1)/2) % 2 = 1 ∧ ((p = 1 ∨ (p.Prime ∧ Odd p)) ∧ InPracticalHalves x ∧ InPracticalHalves y ∧
    InPracticalHalves z ∧ 16*k+10 = ((p-1)/2)^4 + x^2 + 2*y^2 + 3*z^2)

/-- On 15 modulo 72 the odd-shift search is a binary quadratic problem. -/
def H2 : Prop := ∀ k : ℕ,
  (∃ p x y z, ((p-1)/2) % 2 = 0 ∧ ((p = 1 ∨ (p.Prime ∧ Odd p)) ∧ InPracticalHalves x ∧ InPracticalHalves y ∧
    InPracticalHalves z ∧ 72*k+15 = ((p-1)/2)^4 + x^2 + 2*y^2 + 3*z^2)) ∨
  (∃ p x z, ((p-1)/2) % 2 = 1 ∧ ((p = 1 ∨ (p.Prime ∧ Odd p)) ∧ InPracticalHalves x ∧ InPracticalHalves 1 ∧
    InPracticalHalves z ∧ 72*k+15 = ((p-1)/2)^4 + x^2 + 2*1^2 + 3*z^2))

/-- The unrestricted search on the complement of the two progressions. -/
def H3 : Prop := ∀ n : ℕ, n % 16 ≠ 10 → n % 72 ≠ 15 → ∃ p x y z : ℕ,
  ((p = 1 ∨ (p.Prime ∧ Odd p)) ∧ InPracticalHalves x ∧ InPracticalHalves y ∧
    InPracticalHalves z ∧ n = ((p-1)/2)^4 + x^2 + 2*y^2 + 3*z^2)

theorem main_iff : (type_of% @OMA.S_oeis_a390795.main) ↔ H1 ∧ H2 ∧ H3 := by
  constructor
  · intro all
    refine ⟨?_, ?_, fun n _ _ => all n⟩
    · intro k
      obtain ⟨p,x,y,z,w⟩ := all (16*k+10)
      exact ⟨p,x,y,z,odd_on_ten w.2.2.2.2.symm,w⟩
    · intro k
      obtain ⟨p,x,y,z,w⟩ := all (72*k+15)
      by_cases he : ((p-1)/2) % 2 = 0
      · exact Or.inl ⟨p,x,y,z,he,w⟩
      · have e : ((p-1)/2) = 2*(((p-1)/2) / 2)+1 := by omega
        have eq := w.2.2.2.2.symm
        rw [e] at eq
        have dy := odd_shift w.2.2.1 eq
        subst y
        exact Or.inr ⟨p,x,z,by omega,w⟩
  · rintro ⟨a,b,c⟩ n
    by_cases ha : n % 16 = 10
    · obtain ⟨p,x,y,z,_,w⟩ := a (n/16)
      exact ⟨p,x,y,z,by simpa only [show 16*(n/16)+10 = n by omega] using w⟩
    by_cases hb : n % 72 = 15
    · rcases b (n/72) with ⟨p,x,y,z,_,w⟩ | ⟨p,x,z,_,w⟩
      · exact ⟨p,x,y,z,by simpa only [show 72*(n/72)+15 = n by omega] using w⟩
      · exact ⟨p,x,1,z,by simpa only [show 72*(n/72)+15 = n by omega] using w⟩
    exact c n ha hb

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a390795.main := by
  intro a b c
  exact main_iff.mpr ⟨a,b,c⟩

end OMA.R_oeis_a390795_R1

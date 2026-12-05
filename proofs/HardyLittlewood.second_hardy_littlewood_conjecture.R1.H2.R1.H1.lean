import OMAReductions.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R1

-- Step HardyLittlewood.second_hardy_littlewood_conjecture.R1.H2.R1.H1: hypothesis H1 of reduction HardyLittlewood.second_hardy_littlewood_conjecture.R1.H2.R1
-- Credit: @eraZnus

/-! `π n` counts the primes in `(0, n]`, so `π (y + x) = π y + #(primes in (y, y + x])`.
For `x ≤ y` the hypothesis bounds the last count by `π x`; for `y ≤ x` swap the roles. -/

namespace OMA.HL2H1

/-- `π n` is the number of primes in `(0, n]`. -/
lemma pi_eq_card (n : ℕ) : Nat.primeCounting n = ((Finset.Ioc 0 n).filter Nat.Prime).card := by
  have hset : (Finset.Icc 0 n).filter Nat.Prime = (Finset.Ioc 0 n).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    exact ⟨fun ⟨⟨_, h2⟩, hp⟩ => ⟨⟨hp.pos, h2⟩, hp⟩, fun ⟨⟨_, h2⟩, hp⟩ => ⟨⟨Nat.zero_le _, h2⟩, hp⟩⟩
  have h1 := Nat.primesLE_card_eq_primeCounting n
  rw [Nat.primesLE_eq_filter_Icc_zero, hset] at h1
  exact h1.symm

/-- Splitting `(0, y + x]` at `y`. -/
lemma pi_add (y x : ℕ) :
    Nat.primeCounting (y + x) =
      Nat.primeCounting y + ((Finset.Ioc y (y + x)).filter Nat.Prime).card := by
  rw [pi_eq_card, pi_eq_card, ← Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le y) (Nat.le_add_right y x),
    Finset.filter_union, Finset.card_union_of_disjoint]
  refine Finset.disjoint_filter_filter (Finset.disjoint_left.2 fun p hp1 hp2 => ?_)
  simp only [Finset.mem_Ioc] at hp1 hp2
  omega

end OMA.HL2H1

open OMA.HL2H1 in
theorem OMA.solution :
    OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R1.H1 := by
  intro h x y hx hy
  unfold HardyLittlewood.SecondHardyLittlewoodConjectureFor
  rcases le_total x y with hxy | hyx
  · have hb := h x y hx hxy
    rw [add_comm x y, pi_add y x, pi_eq_card x]
    omega
  · have hb := h y x hy hyx
    rw [pi_add x y, pi_eq_card y]
    omega

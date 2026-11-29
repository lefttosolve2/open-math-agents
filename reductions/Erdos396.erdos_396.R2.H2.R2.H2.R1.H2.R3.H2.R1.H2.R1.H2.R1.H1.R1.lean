import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1

/-! Count smooth prefixes by adjoining one shift at a time. -/
namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1

open Finset
open scoped Classical

/-- A positive proportion of the progression is smooth, uniformly in the
modulus once the scale is sufficiently large for that modulus. -/
def H1 : Prop :=
  ∀ u : ℕ, 0 < u → ∃ D : ℕ, ∀ M : ℕ, 1 < M → ∃ L : ℕ, ∀ T ≥ L,
    T ≤ D * ((range T).filter fun t =>
        ∀ i ∈ range (1), ∀ p : ℕ, p.Prime →
          p ∣ M * (t + 1) - 1 - i → p ^ u ≤ T).card

/-- Among smooth prefixes, a positive fraction also has a smooth next shift.
The reciprocal fraction can depend on the prefix length and smoothness exponent. -/
def H2 : Prop :=
  ∀ j u : ℕ, 0 < u → ∃ D : ℕ, ∀ M : ℕ, j + 2 < M → ∃ L : ℕ, ∀ T ≥ L,
    ((range T).filter fun t =>
        ∀ i ∈ range (j + 1), ∀ p : ℕ, p.Prime →
          p ∣ M * (t + 1) - 1 - i → p ^ u ≤ T).card ≤
      D * ((range T).filter fun t =>
        ∀ i ∈ range (j + 2), ∀ p : ℕ, p.Prime →
          p ∣ M * (t + 1) - 1 - i → p ^ u ≤ T).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro base extend k u hu
  have density (j : ℕ) : ∃ D : ℕ, ∀ M : ℕ, j + 1 < M → ∃ L : ℕ, ∀ T ≥ L,
      T ≤ D * ((range T).filter fun t =>
        ∀ i ∈ range (j + 1), ∀ p : ℕ, p.Prime →
          p ∣ M * (t + 1) - 1 - i → p ^ u ≤ T).card := by
    induction j with
    | zero => exact base u hu
    | succ j ih =>
      obtain ⟨d, hd⟩ := ih
      obtain ⟨e, he⟩ := extend j u hu
      refine ⟨d * e, ?_⟩
      intro M hM
      obtain ⟨l, hl⟩ := hd M (by omega)
      obtain ⟨r, hr⟩ := he M hM
      refine ⟨max l r, ?_⟩
      intro T hT
      rw [Nat.mul_assoc]
      exact (hl T ((le_max_left _ _).trans hT)).trans
        (Nat.mul_le_mul_left d (hr T ((le_max_right _ _).trans hT)))
  obtain ⟨d, hd⟩ := density k
  let B := 8 * (d + 1) * (k + 2)
  have hb : 2 ≤ B := by dsimp [B]; nlinarith
  refine ⟨B, hb, by dsimp [B]; nlinarith, ?_⟩
  intro M hM _
  obtain ⟨L, hL⟩ := hd M hM
  intro N
  let x := N + L + M + B + 1
  let T := B * x * x
  have hx : 0 < x := by dsimp [x]; omega
  have hxM : M ≤ x := by dsimp [x]; omega
  have hxB : B ≤ x := by dsimp [x]; omega
  have hlarge : x ≤ T := by dsimp [T]; nlinarith [Nat.le_mul_of_pos_left x (by omega : 0 < B)]
  have hN : N ≤ x := by dsimp [x]; omega
  have hLx : L ≤ x := by dsimp [x]; omega
  refine ⟨T, hN.trans hlarge, ?_⟩
  have mass := hL T (hLx.trans hlarge)
  have hdiv : T / B = x * x := by
    dsimp [T]
    rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
  have hs : Nat.sqrt (M * T) ≤ x * x := by
    apply le_trans (Nat.sqrt_le_sqrt (n := (x * x) * (x * x)) ?_) (Nat.sqrt_eq _).le
    dsimp [T]
    calc
      M * (B * x * x) ≤ x * (x * x * x) := by gcongr
      _ = _ := by ring
  dsimp only
  rw [hdiv]
  by_contra! h
  have upper := mass.trans (Nat.mul_le_mul_left d h)
  have hxx : 1 ≤ x * x := Nat.mul_pos hx hx
  have hbudget : x * x + (k + 1) * (x * x + Nat.sqrt (M * T) + 1) ≤
      x * x + (k + 1) * (x * x + x * x + x * x) := by gcongr
  have bound := upper.trans (Nat.mul_le_mul_left d (Nat.mul_le_mul_left 2 hbudget))
  dsimp [T, B] at bound
  nlinarith

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1

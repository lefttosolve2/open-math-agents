import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2
-- Credit: @theopavlove
-- Continuation, low-order finiteness, and a high-order layer obstruction.

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1

private theorem tower_pow_smul {A : Type*} [AddCommGroup A] {x : ℕ → A}
    (hx : ∀ n, 2 • x (n + 1) = x n) (n : ℕ) : 2 ^ n • x n = x 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_smul, hx n, ih]

theorem pow_dvd_card_of_tower {A : Type*} [AddCommGroup A] {x : ℕ → A}
    (hx0 : x 0 ≠ 0) (hx2 : 2 • x 0 = 0) (hx : ∀ n, 2 • x (n + 1) = x n)
    (n : ℕ) : 2 ^ n ∣ Nat.card {a : A // 2 ^ n • a = 0} := by
  cases n with
  | zero => simp
  | succ n =>
    have hz : (2 ^ (n + 1) : ℕ) • x n = 0 := by
      rw [pow_succ', mul_smul, tower_pow_smul hx n, hx2]
    have horder : addOrderOf (x n) = 2 ^ (n + 1) := by
      refine addOrderOf_eq_of_nsmul_and_div_prime_nsmul (by positivity) hz ?_
      intro p hp hd
      have hp2 : p = 2 :=
        (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)
      rw [hp2, pow_succ, Nat.mul_div_cancel _ (by decide), tower_pow_smul hx n]
      exact hx0
    let K := (nsmulAddMonoidHom (α := A) (2 ^ (n + 1))).ker
    let y : K := ⟨x n, hz⟩
    have hsub : addOrderOf y = 2 ^ (n + 1) :=
      (addOrderOf_injective K.subtype Subtype.val_injective y).symm.trans horder
    change (2 ^ (n + 1) : ℕ) ∣ Nat.card K
    simpa only [hsub] using addOrderOf_dvd_natCard y

private theorem no_tower_of_finite {A : Type*} [AddCommGroup A] [Finite A] :
    ¬ ∃ x : ℕ → A, x 0 ≠ 0 ∧ 2 • x 0 = 0 ∧ ∀ n, 2 • x (n + 1) = x n := by
  rintro ⟨x, hx0, hx2, hx⟩
  let n := Nat.card A
  let S := {a : A // 2 ^ n • a = 0}
  haveI : Nonempty S := ⟨⟨0, smul_zero _⟩⟩
  have hc : 0 < Nat.card S := Nat.card_pos
  have hle : Nat.card S ≤ n := Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hlt : n < 2 ^ n := Nat.lt_two_pow_self
  exact hlt.not_ge ((Nat.le_of_dvd hc (pow_dvd_card_of_tower hx0 hx2 hx n)).trans hle)

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧
      (meromorphicOrderAt L 1 = 0 ∨ meromorphicOrderAt L 1 = 1)) →
      Finite E.tateShafarevich

def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∀ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L →
      ¬ (meromorphicOrderAt L 1 = 0 ∨ meromorphicOrderAt L 1 = 1) →
        ∃ n : ℕ, ¬ 2 ^ n ∣ Nat.card {a : E.tateShafarevich // 2 ^ n • a = 0}

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1.H2 := by
  intro h1 h2 h3 E _hE
  obtain ⟨L, hL⟩ := h1 E
  by_cases hord : meromorphicOrderAt L 1 = 0 ∨ meromorphicOrderAt L 1 = 1
  · letI := h2 E ⟨L, hL, hord⟩
    exact no_tower_of_finite
  · obtain ⟨n, hn⟩ := h3 E L hL hord
    rintro ⟨x, hx0, hx2, hx⟩
    exact hn (pow_dvd_card_of_tower hx0 hx2 hx n)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1

import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R3_H1_R1
import Mathlib

/-! Dirichlet-type pigeonhole: boxing the residues of `x * γ` (γ ∈ Λ) into `(4M)^|Λ| < p` cells gives
`x ≠ y` in one cell; `q = x - y` then has `q * γ` within `p / (4M)` of `0`, so `j * q * γ` stays in the
right half of the circle for `j ≤ M`. -/

namespace OMAProofBohrAP

theorem dirichlet_bohr (p : ℕ) [hp : Fact p.Prime] (Λ : Finset (ZMod p)) (M : ℕ)
    (hM : 1 ≤ M) (hlt : ((4 * M : ℕ) : ℝ) ^ Λ.card < (p : ℝ)) :
    ∃ q : ZMod p, q ≠ 0 ∧
      ∀ j : ℕ, j ≤ M → ∀ γ ∈ Λ,
        0 ≤ Real.cos (2 * Real.pi * ((((j : ZMod p) * q * γ).val : ℕ) : ℝ) / (p : ℝ)) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hpos : 0 < p := hp.out.pos
  have hcard : (4 * M) ^ Λ.card < p := by exact_mod_cast hlt
  let F : ZMod p → (Λ → Fin (4 * M)) := fun x γ =>
    ⟨4 * M * (x * γ.1).val / p, by
      rw [Nat.div_lt_iff_lt_mul hpos]
      exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (by omega)⟩
  have hc : Fintype.card (Λ → Fin (4 * M)) < Fintype.card (ZMod p) := by
    simpa [Fintype.card_fun, ZMod.card] using hcard
  obtain ⟨x, y, hxy, hF⟩ := Fintype.exists_ne_map_eq_of_card_lt F hc
  refine ⟨x - y, sub_ne_zero.mpr hxy, ?_⟩
  intro j hj γ hγ
  have hq : 4 * M * (x * γ).val / p = 4 * M * (y * γ).val / p := by
    have := congrArg Fin.val (congrFun hF ⟨γ, hγ⟩)
    simpa [F] using this
  -- the two residues lie in the same box of width p / (4M)
  have hbox : ((4 * M * (x * γ).val : ℕ) : ℤ) - (4 * M * (y * γ).val : ℕ) < p ∧
      ((4 * M * (y * γ).val : ℕ) : ℤ) - (4 * M * (x * γ).val : ℕ) < p := by
    have e1 := Nat.div_add_mod (4 * M * (x * γ).val) p
    have e2 := Nat.div_add_mod (4 * M * (y * γ).val) p
    have m1 := Nat.mod_lt (4 * M * (x * γ).val) hpos
    have m2 := Nat.mod_lt (4 * M * (y * γ).val) hpos
    rw [hq] at e1
    generalize 4 * M * (x * γ).val = A at *
    generalize 4 * M * (y * γ).val = B at *
    generalize p * (B / p) = w at *
    omega
  set s : ℤ := ((x * γ).val : ℤ) - ((y * γ).val : ℤ) with hs
  have hs4 : 4 * (M : ℤ) * s < p ∧ -(p : ℤ) < 4 * (M : ℤ) * s := by
    push_cast at hbox
    constructor <;> nlinarith [hbox.1, hbox.2]
  have hcast : ((s : ℤ) : ZMod p) = (x - y) * γ := by
    simp [hs, sub_mul]
  set z : ZMod p := (j : ZMod p) * (x - y) * γ with hz
  have hdvd : (p : ℤ) ∣ (z.val : ℤ) - (j : ℤ) * s := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hcast, ZMod.natCast_zmod_val, hz]
    ring
  obtain ⟨k, hk⟩ := hdvd
  have hzv : ((z.val : ℕ) : ℝ) = (j : ℝ) * (s : ℝ) + (k : ℝ) * p := by
    have : ((z.val : ℕ) : ℤ) = (j : ℤ) * s + k * p := by linarith
    exact_mod_cast this
  have hj' : (j : ℤ) ≤ M := by exact_mod_cast hj
  have hb : 4 * (j : ℤ) * s ≤ p ∧ -(p : ℤ) ≤ 4 * (j : ℤ) * s := by
    rcases le_total 0 s with h0 | h0
    · constructor <;> nlinarith [hs4.1, hs4.2]
    · constructor <;> nlinarith [hs4.1, hs4.2]
  have hbR : 4 * (j : ℝ) * s ≤ p ∧ -(p : ℝ) ≤ 4 * (j : ℝ) * s := by
    constructor <;> [exact_mod_cast hb.1; exact_mod_cast hb.2]
  have hpR : (0 : ℝ) < p := by exact_mod_cast hpos
  have harg : 2 * Real.pi * ((z.val : ℕ) : ℝ) / (p : ℝ)
      = 2 * Real.pi * ((j : ℝ) * s) / p + (k : ℝ) * (2 * Real.pi) := by
    rw [hzv]; field_simp
  rw [harg, Real.cos_add_int_mul_two_pi]
  apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
  · rw [le_div_iff₀ hpR]; nlinarith [Real.pi_pos, hbR.2]
  · rw [div_le_iff₀ hpR]; nlinarith [Real.pi_pos, hbR.1]

end OMAProofBohrAP

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R3_H1_R1.H3 := by
  intro p hp Λ M hM hlt
  exact OMAProofBohrAP.dirichlet_bohr p Λ M hM hlt

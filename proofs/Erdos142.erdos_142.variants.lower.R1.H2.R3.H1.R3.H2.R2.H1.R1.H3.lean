import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R2_H1_R1
import Mathlib

namespace E142P51284H3

variable {p : ℕ} [NeZero p]

lemma e_eq (a : ZMod p) :
    Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ)) =
      (ZMod.stdAddChar a : ℂ) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]

lemma stdAddChar_eq_exp (a : ZMod p) :
    (ZMod.stdAddChar a : ℂ) =
      Complex.exp ((((2 * Real.pi * ((a.val : ℕ) : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I) := by
  rw [← e_eq]
  congr 1
  push_cast
  ring

lemma re_stdAddChar (a : ZMod p) :
    (ZMod.stdAddChar a : ℂ).re = Real.cos (2 * Real.pi * ((a.val : ℕ) : ℝ) / (p : ℝ)) := by
  rw [stdAddChar_eq_exp, Complex.exp_ofReal_mul_I_re]

lemma stdAddChar_sub (u v : ZMod p) :
    (ZMod.stdAddChar (u - v) : ℂ) =
      Complex.exp ((((2 * Real.pi * (((u.val : ℕ) : ℝ) - ((v.val : ℕ) : ℝ)) / (p : ℝ)) : ℝ) : ℂ) *
        Complex.I) := by
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj,
    stdAddChar_eq_exp u, stdAddChar_eq_exp v, ← Complex.exp_conj]
  have hc : (starRingEnd ℂ)
      ((((2 * Real.pi * ((v.val : ℕ) : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I) =
      -((((2 * Real.pi * ((v.val : ℕ) : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  rw [hc, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma stdAddChar_nsmul_sub (j : ℕ) (u v : ZMod p) :
    (ZMod.stdAddChar (j • (u - v)) : ℂ) =
      Complex.exp ((((j : ℝ) * (2 * Real.pi * (((u.val : ℕ) : ℝ) - ((v.val : ℕ) : ℝ)) / (p : ℝ)) : ℝ) : ℂ) *
        Complex.I) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [succ_nsmul, AddChar.map_add_eq_mul, ih, stdAddChar_sub, ← Complex.exp_add]
    congr 1
    push_cast
    ring

end E142P51284H3

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R2_H1_R1.H3 := by
  classical
  intro p _ Λ M hM1 hlt_real
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hlt_nat : (4 * M) ^ Λ.card < p := by exact_mod_cast hlt_real
  let φ : ZMod p → (Λ → Fin (4 * M)) := fun x γ =>
    ⟨((x * γ.1).val * (4 * M)) / p, by
      rw [Nat.div_lt_iff_lt_mul hp_pos, Nat.mul_comm (4 * M) p]
      exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt _) (by omega)⟩
  have hcard : Fintype.card (Λ → Fin (4 * M)) < Fintype.card (ZMod p) := by
    simpa [Fintype.card_coe, ZMod.card] using hlt_nat
  obtain ⟨x, y, hxy, hφ⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard
  refine ⟨x - y, sub_ne_zero.mpr hxy, ?_⟩
  intro j hjM γ hγ
  have hdiv_eq : ((x * γ).val * (4 * M)) / p = ((y * γ).val * (4 * M)) / p := by
    have := congr_arg (fun g => (g ⟨γ, hγ⟩).val) hφ
    simpa [φ] using this
  let k := ((x * γ).val * (4 * M)) / p
  have hx_div : p * k + ((x * γ).val * (4 * M)) % p = (x * γ).val * (4 * M) :=
    Nat.div_add_mod ((x * γ).val * (4 * M)) p
  have hx_mod : ((x * γ).val * (4 * M)) % p < p := Nat.mod_lt _ hp_pos
  have hy_div : p * k + ((y * γ).val * (4 * M)) % p = (y * γ).val * (4 * M) := by
    dsimp only [k]
    rw [hdiv_eq]
    exact Nat.div_add_mod ((y * γ).val * (4 * M)) p
  have hy_mod : ((y * γ).val * (4 * M)) % p < p := Nat.mod_lt _ hp_pos
  have hpk1 : p * (k + 1) = p * k + p := by ring
  have hx1 : p * k ≤ (x * γ).val * (4 * M) := Nat.le.intro hx_div
  have hx2 : (x * γ).val * (4 * M) < p * (k + 1) := by linarith
  have hy1 : p * k ≤ (y * γ).val * (4 * M) := Nat.le.intro hy_div
  have hy2 : (y * γ).val * (4 * M) < p * (k + 1) := by linarith
  have hx1R : (p : ℝ) * (k : ℝ) ≤ (((x * γ).val : ℕ) : ℝ) * (4 * (M : ℝ)) := by exact_mod_cast hx1
  have hx2R : (((x * γ).val : ℕ) : ℝ) * (4 * (M : ℝ)) < (p : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast hx2
  have hy1R : (p : ℝ) * (k : ℝ) ≤ (((y * γ).val : ℕ) : ℝ) * (4 * (M : ℝ)) := by exact_mod_cast hy1
  have hy2R : (((y * γ).val : ℕ) : ℝ) * (4 * (M : ℝ)) < (p : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast hy2
  have hdiff_hi : ((((x * γ).val : ℕ) : ℝ) - (((y * γ).val : ℕ) : ℝ)) * (4 * (M : ℝ)) < (p : ℝ) := by
    linarith
  have hdiff_lo : -(p : ℝ) < ((((x * γ).val : ℕ) : ℝ) - (((y * γ).val : ℕ) : ℝ)) * (4 * (M : ℝ)) := by
    linarith
  have harg_eq : (j : ZMod p) * (x - y) * γ = j • (x * γ - y * γ) := by
    simp [nsmul_eq_mul]
    ring
  rw [← E142P51284H3.re_stdAddChar, harg_eq, E142P51284H3.stdAddChar_nsmul_sub,
    Complex.exp_ofReal_mul_I_re]
  apply Real.cos_nonneg_of_mem_Icc
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pos
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hjR : (j : ℝ) ≤ M := by exact_mod_cast hjM
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hpi : 0 < Real.pi := Real.pi_pos
  let d := (((x * γ).val : ℕ) : ℝ) - (((y * γ).val : ℕ) : ℝ)
  let α := (j : ℝ) * (2 * Real.pi * d / (p : ℝ))
  have hden_pos : 0 < 2 * (p : ℝ) * (M : ℝ) := by positivity
  have hpij_nn : 0 ≤ Real.pi * (j : ℝ) := by positivity
  have hpij_le : Real.pi * (j : ℝ) ≤ Real.pi * (M : ℝ) :=
    mul_le_mul_of_nonneg_left hjR hpi.le
  have hα_mul : α * (2 * (p : ℝ) * (M : ℝ)) = (Real.pi * (j : ℝ)) * (d * (4 * (M : ℝ))) := by
    dsimp [α]
    field_simp
    ring
  constructor
  · have hmul : -(Real.pi / 2) * (2 * (p : ℝ) * (M : ℝ)) ≤ α * (2 * (p : ℝ) * (M : ℝ)) := by
      rw [hα_mul]
      have h1 : (Real.pi * (j : ℝ)) * (-(p : ℝ)) ≤ (Real.pi * (j : ℝ)) * (d * (4 * (M : ℝ))) :=
        mul_le_mul_of_nonneg_left hdiff_lo.le hpij_nn
      have h2 : -(Real.pi / 2) * (2 * (p : ℝ) * (M : ℝ)) ≤ (Real.pi * (j : ℝ)) * (-(p : ℝ)) := by
        have h3 := mul_le_mul_of_nonneg_right hpij_le hpR.le
        linarith
      exact h2.trans h1
    exact le_of_mul_le_mul_right hmul hden_pos
  · have hmul : α * (2 * (p : ℝ) * (M : ℝ)) ≤ (Real.pi / 2) * (2 * (p : ℝ) * (M : ℝ)) := by
      rw [hα_mul]
      have h1 : (Real.pi * (j : ℝ)) * (d * (4 * (M : ℝ))) ≤ (Real.pi * (j : ℝ)) * (p : ℝ) :=
        mul_le_mul_of_nonneg_left hdiff_hi.le hpij_nn
      have h2 : (Real.pi * (j : ℝ)) * (p : ℝ) ≤ (Real.pi / 2) * (2 * (p : ℝ) * (M : ℝ)) := by
        have h3 := mul_le_mul_of_nonneg_right hpij_le hpR.le
        linarith
      exact h1.trans h2
    exact le_of_mul_le_mul_right hmul hden_pos

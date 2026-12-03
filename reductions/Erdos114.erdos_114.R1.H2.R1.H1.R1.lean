import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1
import Mathlib

/-!
# Structural Reduction of Erdős Problem 114 Step R1.H2.R1.H1

Splits Zhang's uniform circle-to-line transfer (`prop:uniform-circle-transfer`, `n ≥ 28`)
after centering `q` and selecting a maximal critical-value pair `(x₀, y₀)` into three
critical-value diameter regimes (Zhang Proposition 6.2):
- `H1`: small diameter (`δ ≤ 2 τ₀ / (1 + τ₀^2)` with `τ₀ = 1 / (128 n^2)`),
- `H2`: large diameter (`(739 / 800)^n ≤ δ`),
- `H3`: intermediate diameter (`2 τ₀ / (1 + τ₀^2) < δ < (739 / 800)^n`).
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1

open Polynomial MeasureTheory Set

private lemma comp_X_add_C_monic_deg {n : ℕ} (_hn : 1 ≤ n) {q : ℂ[X]}
    (hq : q.Monic) (hdq : q.natDegree = n) (c : ℂ) :
    (q.comp (X + C c)).Monic ∧ (q.comp (X + C c)).natDegree = n := by
  have hmx : (X + C c).Monic := Polynomial.monic_X_add_C c
  have hdx : (X + C c).natDegree = 1 := Polynomial.natDegree_X_add_C c
  refine ⟨hq.comp hmx (by rw [hdx]; omega), ?_⟩
  rw [Polynomial.natDegree_comp, hdx, mul_one, hdq]

private lemma comp_X_add_C_centered {n : ℕ} (hn : 2 ≤ n) {q : ℂ[X]}
    (hq : q.Monic) (hdq : q.natDegree = n) :
    (q.comp (X + C (-q.coeff (n - 1) / (n : ℂ)))).coeff (n - 1) = 0 := by
  let c : ℂ := -q.coeff (n - 1) / (n : ℂ)
  have hsum : q = ∑ i ∈ Finset.range (n + 1), C (q.coeff i) * X ^ i := by
    rw [← hdq]
    exact Polynomial.as_sum_range_C_mul_X_pow q
  have hcomp_sum : q.comp (X + C c) =
      ∑ i ∈ Finset.range (n + 1), C (q.coeff i) * (X + C c) ^ i := by
    conv_lhs => rw [hsum]
    rw [Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Polynomial.mul_comp, Polynomial.C_comp]
  rw [hcomp_sum, Polynomial.finsetSum_coeff]
  have hn1_mem : n - 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_range_succ, ← Finset.add_sum_erase _ _ hn1_mem]
  have hrest : ∑ i ∈ (Finset.range n).erase (n - 1),
      (C (q.coeff i) * (X + C c) ^ i).coeff (n - 1) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_ne : i ≠ n - 1 := (Finset.mem_erase.mp hi).1
    have hi_lt_n : i < n := Finset.mem_range.mp (Finset.mem_erase.mp hi).2
    have hi_lt : i < n - 1 := by omega
    refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    have hdeg_le : (C (q.coeff i) * (X + C c) ^ i).natDegree ≤ i := by
      calc (C (q.coeff i) * (X + C c) ^ i).natDegree
          ≤ (C (q.coeff i)).natDegree + ((X + C c) ^ i).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 0 + i * (X + C c).natDegree := by
            gcongr; simp; exact Polynomial.natDegree_pow_le
        _ = i := by rw [Polynomial.natDegree_X_add_C, mul_one, zero_add]
    exact hdeg_le.trans_lt hi_lt
  have hterm_n1 : (C (q.coeff (n - 1)) * (X + C c) ^ (n - 1)).coeff (n - 1) =
      q.coeff (n - 1) := by
    rw [Polynomial.coeff_C_mul]
    have hmon : ((X + C c) ^ (n - 1)).Monic := (Polynomial.monic_X_add_C c).pow (n - 1)
    have hdeg : ((X + C c) ^ (n - 1)).natDegree = n - 1 := by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
    have hcoeff1 : ((X + C c) ^ (n - 1)).coeff (n - 1) = 1 := by
      simpa [hdeg] using hmon.coeff_natDegree
    rw [hcoeff1, mul_one]
  have hterm_n : (C (q.coeff n) * (X + C c) ^ n).coeff (n - 1) = (n : ℂ) * c := by
    have hlc : q.coeff n = 1 := by rw [← hdq]; exact hq.coeff_natDegree
    rw [hlc, map_one, one_mul, Polynomial.coeff_X_add_C_pow]
    have hsub : n - (n - 1) = 1 := by omega
    have hch : n.choose (n - 1) = n := by
      rw [← Nat.choose_symm (by omega : n - 1 ≤ n), hsub, Nat.choose_one_right]
    rw [hsub, pow_one, hch, mul_comm]
  rw [hrest, hterm_n1, hterm_n, add_zero]
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp [c]
  field_simp [hn_ne]
  ring

private lemma lemniscateLength_comp_X_add_C (q : ℂ[X]) (c : ℂ) :
    Erdos114.lemniscateLength (q.comp (X + C c)) = Erdos114.lemniscateLength q := by
  have hset : Erdos114.lemniscate (q.comp (X + C c)) =
      (IsometryEquiv.addRight c) ⁻¹' Erdos114.lemniscate q := by
    ext z
    simp [Erdos114.lemniscate, Polynomial.eval_comp, IsometryEquiv.addRight_apply]
  rw [Erdos114.lemniscateLength, Erdos114.lemniscateLength, hset,
    IsometryEquiv.hausdorffMeasure_preimage]

private lemma derivative_comp_X_add_C (q : ℂ[X]) (c : ℂ) :
    (q.comp (X + C c)).derivative = q.derivative.comp (X + C c) := by
  rw [Polynomial.derivative_comp, derivative_add, derivative_X, derivative_C, add_zero, one_mul]

private lemma derivative_ne_zero_of_monic_pos' {q : ℂ[X]} (hq : q.Monic) (hpos : 0 < q.natDegree) :
    q.derivative ≠ 0 := by
  intro h0
  have hlc : q.derivative.coeff (q.natDegree - 1) = (q.natDegree : ℂ) := by
    rw [Polynomial.coeff_derivative, show q.natDegree - 1 + 1 = q.natDegree by omega,
      hq.coeff_natDegree, one_mul]
    exact_mod_cast (Nat.sub_add_cancel hpos)
  rw [h0, Polynomial.coeff_zero] at hlc
  exact (Nat.cast_ne_zero.mpr hpos.ne') hlc.symm

/-- Small critical-value diameter regime in Zhang Proposition 6.2 (Lemma 6.1). -/
def H1 : Prop :=
  ∀ n : ℕ, 28 ≤ n →
    (∀ F : ℂ[X], F.Monic → F.natDegree = n → F.coeff (n - 1) = 0 →
      (∃ x y : ℂ, F.derivative.IsRoot x ∧ F.derivative.IsRoot y ∧ ‖F.eval x - F.eval y‖ = 2) →
      (∀ x y : ℂ, F.derivative.IsRoot x → F.derivative.IsRoot y → ‖F.eval x - F.eval y‖ ≤ 2) →
      ∀ w₀ : ℂ, ∀ ψ : ℝ, (4 : ℝ) / 5 <
        (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
          (({x : ℝ | (Complex.exp (-(ψ : ℂ) * Complex.I) *
            (F.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) - w₀)).im = 0}).ncard : ℝ))) →
    ∀ q : ℂ[X], q.Monic → q.natDegree = n → q.coeff (n - 1) = 0 →
      (∀ x : ℂ, q.derivative.IsRoot x → ‖q.eval x‖ = 1) →
      ∀ x₀ y₀ : ℂ, q.derivative.IsRoot x₀ → q.derivative.IsRoot y₀ → q.eval x₀ ≠ q.eval y₀ →
        (∀ x y : ℂ, q.derivative.IsRoot x → q.derivative.IsRoot y →
          ‖q.eval x - q.eval y‖ ≤ ‖q.eval x₀ - q.eval y₀‖) →
        ‖q.eval x₀ - q.eval y₀‖ / 2 ≤
          2 * (1 / (128 * (n : ℝ) ^ 2)) / (1 + (1 / (128 * (n : ℝ) ^ 2)) ^ 2) →
        Erdos114.lemniscateLength q ≤ Erdos114.lemniscateLength (X ^ n - 1)

/-- Large critical-value diameter regime in Zhang Proposition 6.2 (`(739/800)^n ≤ δ`). -/
def H2 : Prop :=
  ∀ n : ℕ, 28 ≤ n →
    (∀ F : ℂ[X], F.Monic → F.natDegree = n → F.coeff (n - 1) = 0 →
      (∃ x y : ℂ, F.derivative.IsRoot x ∧ F.derivative.IsRoot y ∧ ‖F.eval x - F.eval y‖ = 2) →
      (∀ x y : ℂ, F.derivative.IsRoot x → F.derivative.IsRoot y → ‖F.eval x - F.eval y‖ ≤ 2) →
      ∀ w₀ : ℂ, ∀ ψ : ℝ, (4 : ℝ) / 5 <
        (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
          (({x : ℝ | (Complex.exp (-(ψ : ℂ) * Complex.I) *
            (F.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) - w₀)).im = 0}).ncard : ℝ))) →
    ∀ q : ℂ[X], q.Monic → q.natDegree = n → q.coeff (n - 1) = 0 →
      (∀ x : ℂ, q.derivative.IsRoot x → ‖q.eval x‖ = 1) →
      ∀ x₀ y₀ : ℂ, q.derivative.IsRoot x₀ → q.derivative.IsRoot y₀ → q.eval x₀ ≠ q.eval y₀ →
        (∀ x y : ℂ, q.derivative.IsRoot x → q.derivative.IsRoot y →
          ‖q.eval x - q.eval y‖ ≤ ‖q.eval x₀ - q.eval y₀‖) →
        (739 / 800 : ℝ) ^ n ≤ ‖q.eval x₀ - q.eval y₀‖ / 2 →
        Erdos114.lemniscateLength q ≤ Erdos114.lemniscateLength (X ^ n - 1)

/-- Intermediate critical-value diameter regime in Zhang Proposition 6.2 (`E₁` + concavity). -/
def H3 : Prop :=
  ∀ n : ℕ, 28 ≤ n →
    (∀ F : ℂ[X], F.Monic → F.natDegree = n → F.coeff (n - 1) = 0 →
      (∃ x y : ℂ, F.derivative.IsRoot x ∧ F.derivative.IsRoot y ∧ ‖F.eval x - F.eval y‖ = 2) →
      (∀ x y : ℂ, F.derivative.IsRoot x → F.derivative.IsRoot y → ‖F.eval x - F.eval y‖ ≤ 2) →
      ∀ w₀ : ℂ, ∀ ψ : ℝ, (4 : ℝ) / 5 <
        (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
          (({x : ℝ | (Complex.exp (-(ψ : ℂ) * Complex.I) *
            (F.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)) - w₀)).im = 0}).ncard : ℝ))) →
    ∀ q : ℂ[X], q.Monic → q.natDegree = n → q.coeff (n - 1) = 0 →
      (∀ x : ℂ, q.derivative.IsRoot x → ‖q.eval x‖ = 1) →
      ∀ x₀ y₀ : ℂ, q.derivative.IsRoot x₀ → q.derivative.IsRoot y₀ → q.eval x₀ ≠ q.eval y₀ →
        (∀ x y : ℂ, q.derivative.IsRoot x → q.derivative.IsRoot y →
          ‖q.eval x - q.eval y‖ ≤ ‖q.eval x₀ - q.eval y₀‖) →
        2 * (1 / (128 * (n : ℝ) ^ 2)) / (1 + (1 / (128 * (n : ℝ) ^ 2)) ^ 2) <
          ‖q.eval x₀ - q.eval y₀‖ / 2 ∧
        ‖q.eval x₀ - q.eval y₀‖ / 2 < (739 / 800 : ℝ) ^ n →
        Erdos114.lemniscateLength q ≤ Erdos114.lemniscateLength (X ^ n - 1)

theorem main : H1 → H2 → H3 → OMA.R_Erdos114_erdos_114_R1_H2_R1.H1 := by
  intro h1 h2 h3 n hn hLine q hq hdq hunit hmulti
  classical
  let c : ℂ := -q.coeff (n - 1) / (n : ℂ)
  let q₀ : ℂ[X] := q.comp (X + C c)
  obtain ⟨hq₀_mon, hq₀_deg⟩ := comp_X_add_C_monic_deg (by omega : 1 ≤ n) hq hdq c
  have hq₀_cent : q₀.coeff (n - 1) = 0 := comp_X_add_C_centered (by omega : 2 ≤ n) hq hdq
  have hq₀_unit : ∀ x : ℂ, q₀.derivative.IsRoot x → ‖q₀.eval x‖ = 1 := by
    intro x hx
    rw [Polynomial.IsRoot, derivative_comp_X_add_C, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hx
    simpa [q₀, Polynomial.eval_comp] using hunit (x + c) hx
  obtain ⟨x₁, y₁, hx₁, hy₁, hneq₁⟩ := hmulti
  have hx₁' : q₀.derivative.IsRoot (x₁ - c) := by
    rw [Polynomial.IsRoot, derivative_comp_X_add_C, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, sub_add_cancel]
    exact hx₁
  have hy₁' : q₀.derivative.IsRoot (y₁ - c) := by
    rw [Polynomial.IsRoot, derivative_comp_X_add_C, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, sub_add_cancel]
    exact hy₁
  have hneq₁' : q₀.eval (x₁ - c) ≠ q₀.eval (y₁ - c) := by
    simpa [q₀, Polynomial.eval_comp] using hneq₁
  have hdne : q₀.derivative ≠ 0 :=
    derivative_ne_zero_of_monic_pos' hq₀_mon (by rw [hq₀_deg]; omega)
  let Rfin : Finset ℂ := q₀.derivative.roots.toFinset
  let S : Finset (ℂ × ℂ) := Rfin ×ˢ Rfin
  have hx₁_mem : x₁ - c ∈ Rfin := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hdne).mpr hx₁')
  have hy₁_mem : y₁ - c ∈ Rfin := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hdne).mpr hy₁')
  have hS_ne : S.Nonempty := ⟨(x₁ - c, y₁ - c), Finset.mem_product.mpr ⟨hx₁_mem, hy₁_mem⟩⟩
  obtain ⟨⟨x₀, y₀⟩, hxy₀_mem, hmax⟩ :=
    Finset.exists_max_image S (fun p : ℂ × ℂ => ‖q₀.eval p.1 - q₀.eval p.2‖) hS_ne
  have hx₀ : q₀.derivative.IsRoot x₀ :=
    (Polynomial.mem_roots hdne).mp (Multiset.mem_toFinset.mp (Finset.mem_product.mp hxy₀_mem).1)
  have hy₀ : q₀.derivative.IsRoot y₀ :=
    (Polynomial.mem_roots hdne).mp (Multiset.mem_toFinset.mp (Finset.mem_product.mp hxy₀_mem).2)
  have hmax' : ∀ x y : ℂ, q₀.derivative.IsRoot x → q₀.derivative.IsRoot y →
      ‖q₀.eval x - q₀.eval y‖ ≤ ‖q₀.eval x₀ - q₀.eval y₀‖ := by
    intro x y hx hy
    have hmem : (x, y) ∈ S := Finset.mem_product.mpr
      ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hdne).mpr hx),
       Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hdne).mpr hy)⟩
    exact hmax (x, y) hmem
  have hpos_diff : 0 < ‖q₀.eval x₀ - q₀.eval y₀‖ := by
    have hpos1 : 0 < ‖q₀.eval (x₁ - c) - q₀.eval (y₁ - c)‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hneq₁')
    exact lt_of_lt_of_le hpos1 (hmax' (x₁ - c) (y₁ - c) hx₁' hy₁')
  have hneq₀ : q₀.eval x₀ ≠ q₀.eval y₀ :=
    sub_ne_zero.mp (norm_pos_iff.mp hpos_diff)
  rw [← lemniscateLength_comp_X_add_C q c]
  by_cases hsmall : ‖q₀.eval x₀ - q₀.eval y₀‖ / 2 ≤
      2 * (1 / (128 * (n : ℝ) ^ 2)) / (1 + (1 / (128 * (n : ℝ) ^ 2)) ^ 2)
  · exact h1 n hn hLine q₀ hq₀_mon hq₀_deg hq₀_cent hq₀_unit x₀ y₀ hx₀ hy₀ hneq₀ hmax' hsmall
  · by_cases hlarge : (739 / 800 : ℝ) ^ n ≤ ‖q₀.eval x₀ - q₀.eval y₀‖ / 2
    · exact h2 n hn hLine q₀ hq₀_mon hq₀_deg hq₀_cent hq₀_unit x₀ y₀ hx₀ hy₀ hneq₀ hmax' hlarge
    · exact h3 n hn hLine q₀ hq₀_mon hq₀_deg hq₀_cent hq₀_unit x₀ y₀ hx₀ hy₀ hneq₀ hmax'
        ⟨lt_of_not_ge hsmall, lt_of_not_ge hlarge⟩

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1

import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R4_H2_R1
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R4.H2.R1.H2.R1 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R4.H2.R1.H2
-- Credit: @TheBarLab

/-!
# Bertrand Prime-Cyclic `ZMod p` Embedding and Step-`d₀` Rescaling to `(k - 1)`-Consecutive-Free Subsets (`R2.H1.R4.H2.R1.H2.R1`)

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R4_H2_R1.H2` (subsets `F ⊆ Icc 1 N`
that are simultaneously `k`-AP-free and contain no `(k - 1)`-AP of common difference `d₀ ∈ Icc 1 N`) to
prime cyclic groups `ZMod p` (`H2`) by proving unconditionally:
1. Embedding `F` into `E₀ = F.image (Nat.cast : ℕ → ZMod p)` for a Bertrand prime `p ∈ (2 * k * N, 4 * k * N]`
   (`H1`) preserves cardinality and `k`-AP-freeness;
2. Rescaling `E = E₀.image (fun x => (d₀ : ZMod p)⁻¹ * x)` (`(d₀ : ZMod p) ≠ 0` since `1 ≤ d₀ ≤ N < p`)
   preserves cardinality and `k`-AP-freeness AND converts `(k - 1)`-step-`d₀`-freeness into
   `(k - 1)`-consecutive-freeness `∀ a : ZMod p, ∃ j : Fin (k - 1), a + (j.val : ZMod p) ∉ E` with
   zero wraparound (`N + (k - 2) * N < 2 * k * N < p`);
3. Inflating the leading constant `C₁ = max (4 * k * C₂) (exp (c₂ * (log (max P₀ 2)) ^ ε))` handles
   all small `p < P₀` unconditionally.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R4_H2_R1_H2_R1

open Finset Real
open scoped Classical

/-- No-wraparound Bertrand prime embedding: every `k`-AP-free `S ⊆ Icc 1 N` (`2 ≤ k`, `1 ≤ N`)
maps via `Nat.cast : ℕ → ZMod p` into a `k`-AP-free image of equal cardinality for some prime
`p ∈ (2 * k * N, 4 * k * N]`. -/
def H1 : Prop :=
  ∀ k N : ℕ, 2 ≤ k → 1 ≤ N →
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
      ∃ p : ℕ, p.Prime ∧ 2 * k * N < p ∧ p ≤ 4 * k * N ∧
        (S.image (Nat.cast : ℕ → ZMod p)).card = S.card ∧
        ∀ a d : ZMod p, d ≠ 0 →
          ∃ j : Fin k, a + (j.val : ZMod p) * d ∉ S.image (Nat.cast : ℕ → ZMod p)

/-- Core: stretched-exponential density bound (`0 < ε ≤ 1`) for subsets `E ⊆ ZMod p` (`4 ≤ k`,
`p ≥ P₀` prime) that are simultaneously `k`-AP-free and `(k - 1)`-consecutive-free. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ C₂ c₂ ε : ℝ, 0 < C₂ ∧ 0 < c₂ ∧ 0 < ε ∧ ε ≤ 1 ∧ ∃ P₀ : ℕ,
    ∀ p : ℕ, p.Prime → P₀ ≤ p →
      ∀ E : Finset (ZMod p),
        (∀ a d : ZMod p, d ≠ 0 → ∃ j : Fin k, a + (j.val : ZMod p) * d ∉ E) →
        (∀ a : ZMod p, ∃ j : Fin (k - 1), a + (j.val : ZMod p) ∉ E) →
        (E.card : ℝ) ≤ C₂ * (p : ℝ) * Real.exp (-c₂ * (Real.log (p : ℝ)) ^ ε)

lemma rescaled_embed_props {k N d₀ p : ℕ} (hk : 4 ≤ k) (hp : p.Prime)
    (hgt : 2 * k * N < p) (hd₀ : d₀ ∈ Finset.Icc 1 N)
    {F : Finset ℕ} (hFI : F ⊆ Finset.Icc 1 N)
    (hE₀card : (F.image (Nat.cast : ℕ → ZMod p)).card = F.card)
    (hE₀free : ∀ a d : ZMod p, d ≠ 0 →
      ∃ j : Fin k, a + (j.val : ZMod p) * d ∉ F.image (Nat.cast : ℕ → ZMod p))
    (hFno_d0 : ∀ a : ℕ, ¬ ∀ i < k - 1, a + i * d₀ ∈ F) :
    let E := (F.image (Nat.cast : ℕ → ZMod p)).image (fun x => (d₀ : ZMod p)⁻¹ * x)
    E.card = F.card ∧
    (∀ a d : ZMod p, d ≠ 0 → ∃ j : Fin k, a + (j.val : ZMod p) * d ∉ E) ∧
    (∀ a : ZMod p, ∃ j : Fin (k - 1), a + (j.val : ZMod p) ∉ E) := by
  haveI : Fact p.Prime := ⟨hp⟩
  dsimp only
  have hd₀_1 : 1 ≤ d₀ := (Finset.mem_Icc.mp hd₀).1
  have hd₀_N : d₀ ≤ N := (Finset.mem_Icc.mp hd₀).2
  have hNp : N < p := by nlinarith
  have hd₀_ne : (d₀ : ZMod p) ≠ 0 := by
    intro h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega : d₀ < p)] at hval
    omega
  have hinj : Function.Injective (fun x : ZMod p => (d₀ : ZMod p)⁻¹ * x) := by
    intro x y h
    have hmul := congrArg (fun z : ZMod p => (d₀ : ZMod p) * z) h
    simp only [← mul_assoc, mul_inv_cancel₀ hd₀_ne, one_mul] at hmul
    exact hmul
  refine ⟨by rw [Finset.card_image_of_injective _ hinj, hE₀card], ?_, ?_⟩
  · intro a d hd
    obtain ⟨j, hj⟩ := hE₀free ((d₀ : ZMod p) * a) ((d₀ : ZMod p) * d) (mul_ne_zero hd₀_ne hd)
    refine ⟨j, fun hmem => hj ?_⟩
    obtain ⟨x, hx, hxeq⟩ := Finset.mem_image.mp hmem
    have hmul := congrArg ((d₀ : ZMod p) * ·) hxeq
    rw [← mul_assoc, mul_inv_cancel₀ hd₀_ne, one_mul] at hmul
    have hval : (d₀ : ZMod p) * a + (j.val : ZMod p) * ((d₀ : ZMod p) * d) = x := by
      linear_combination -hmul
    rw [hval]
    exact hx
  · intro a
    by_contra hall
    push Not at hall
    have hex : ∀ j : Fin (k - 1), ∃ x ∈ F, (x : ZMod p) = (d₀ : ZMod p) * (a + (j.val : ZMod p)) := by
      intro j
      obtain ⟨y, hy, hyeq⟩ := Finset.mem_image.mp (hall j)
      obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.mp hy
      have hmul := congrArg ((d₀ : ZMod p) * ·) hyeq
      rw [← mul_assoc, mul_inv_cancel₀ hd₀_ne, one_mul] at hmul
      exact ⟨x, hxF, hmul⟩
    choose x hxF hxeq using hex
    let j0 : Fin (k - 1) := ⟨0, by omega⟩
    have hx0_le : x j0 ≤ N := (Finset.mem_Icc.mp (hFI (hxF j0))).2
    have h0eq : (x j0 : ZMod p) = (d₀ : ZMod p) * a := by simpa [j0] using hxeq j0
    apply hFno_d0 (x j0)
    intro i hi
    let ji : Fin (k - 1) := ⟨i, hi⟩
    have hsum_lt : x j0 + i * d₀ < p := by
      have hm : i * d₀ ≤ k * N := Nat.mul_le_mul (by omega) hd₀_N
      nlinarith
    have hxi_lt : x ji < p := lt_of_le_of_lt (Finset.mem_Icc.mp (hFI (hxF ji))).2 hNp
    have hcast_eq : ((x j0 + i * d₀ : ℕ) : ZMod p) = (x ji : ZMod p) := by
      push_cast
      rw [h0eq, hxeq ji]
      ring
    have hval := congrArg ZMod.val hcast_eq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hsum_lt,
      Nat.mod_eq_of_lt hxi_lt] at hval
    rw [hval]
    exact hxF ji

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R4_H2_R1.H2 := by
  intro hembed hcore k hk
  obtain ⟨C₂, c₂, ε, hC₂, hc₂, hε, hε1, P₀, hP₀⟩ := hcore k hk
  let Q : ℕ := max P₀ 2
  let C₁ : ℝ := max (4 * (k : ℝ) * C₂) (Real.exp (c₂ * (Real.log (Q : ℝ)) ^ ε))
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
  refine ⟨C₁, c₂, ε, hC₁_pos, hc₂, hε, hε1, ?_⟩
  intro N d₀ F hNk hd₀ hFI hFfree hFno_d0
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨p, hp, hgt, hle, hE₀card, hE₀free⟩ := hembed k N (by omega) hN1 F hFI hFfree
  have hNp_nat : N ≤ p := by
    have h1 : N ≤ 2 * k * N := Nat.le_mul_of_pos_left N (by omega)
    omega
  by_cases hpP₀ : P₀ ≤ p
  · let E := (F.image (Nat.cast : ℕ → ZMod p)).image (fun x => (d₀ : ZMod p)⁻¹ * x)
    obtain ⟨hEcard, hEfree, hEconsec⟩ :=
      rescaled_embed_props hk hp hgt hd₀ hFI hE₀card hE₀free hFno_d0
    have hbound := hP₀ p hp hpP₀ E hEfree hEconsec
    have hlog_le : Real.log (N : ℝ) ≤ Real.log (p : ℝ) :=
      Real.log_le_log hN_pos (Nat.cast_le.mpr hNp_nat)
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
    have hrpow_le : (Real.log (N : ℝ)) ^ ε ≤ (Real.log (p : ℝ)) ^ ε :=
      Real.rpow_le_rpow hlogN_nn hlog_le hε.le
    have hexp_le : Real.exp (-c₂ * (Real.log (p : ℝ)) ^ ε) ≤
        Real.exp (-c₂ * (Real.log (N : ℝ)) ^ ε) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hp_le : (p : ℝ) ≤ 4 * (k : ℝ) * (N : ℝ) := by exact_mod_cast hle
    have hE_eq : (F.card : ℝ) = (E.card : ℝ) := by exact_mod_cast hEcard.symm
    have h4kC₂_le : 4 * (k : ℝ) * C₂ ≤ C₁ := le_max_left _ _
    rw [hE_eq]
    calc (E.card : ℝ)
        ≤ C₂ * (p : ℝ) * Real.exp (-c₂ * (Real.log (p : ℝ)) ^ ε) := hbound
      _ ≤ C₂ * (4 * (k : ℝ) * (N : ℝ)) * Real.exp (-c₂ * (Real.log (N : ℝ)) ^ ε) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hp_le hC₂.le) hexp_le
            (Real.exp_pos _).le (by positivity)
      _ = (4 * (k : ℝ) * C₂) * ((N : ℝ) * Real.exp (-c₂ * (Real.log (N : ℝ)) ^ ε)) := by ring
      _ ≤ C₁ * ((N : ℝ) * Real.exp (-c₂ * (Real.log (N : ℝ)) ^ ε)) :=
          mul_le_mul_of_nonneg_right h4kC₂_le (by positivity)
      _ = C₁ * (N : ℝ) * Real.exp (-c₂ * (Real.log (N : ℝ)) ^ ε) := by ring
  · have hNQ : N ≤ Q := by dsimp only [Q]; omega
    have hlog_le : Real.log (N : ℝ) ≤ Real.log (Q : ℝ) :=
      Real.log_le_log hN_pos (Nat.cast_le.mpr hNQ)
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
    have hrpow_le : (Real.log (N : ℝ)) ^ ε ≤ (Real.log (Q : ℝ)) ^ ε :=
      Real.rpow_le_rpow hlogN_nn hlog_le hε.le
    have h1_le : (1 : ℝ) ≤ C₁ * Real.exp (-c₂ * (Real.log (N : ℝ)) ^ ε) := by
      have hexp_ge : Real.exp (c₂ * (Real.log (Q : ℝ)) ^ ε) ≤ C₁ := le_max_right _ _
      have hprod : (1 : ℝ) ≤ Real.exp (c₂ * (Real.log (Q : ℝ)) ^ ε) *
          Real.exp (-c₂ * (Real.log (N : ℝ)) ^ ε) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      exact hprod.trans (mul_le_mul_of_nonneg_right hexp_ge (Real.exp_pos _).le)
    have hF_le_N : (F.card : ℝ) ≤ (N : ℝ) := by
      have h1 : F.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hFI
      rw [Nat.card_Icc] at h1
      exact_mod_cast (by omega : F.card ≤ N)
    calc (F.card : ℝ)
        ≤ (N : ℝ) := hF_le_N
      _ = (N : ℝ) * 1 := (mul_one _).symm
      _ ≤ (N : ℝ) * (C₁ * Real.exp (-c₂ * (Real.log (N : ℝ)) ^ ε)) :=
          mul_le_mul_of_nonneg_left h1_le hN_pos.le
      _ = C₁ * (N : ℝ) * Real.exp (-c₂ * (Real.log (N : ℝ)) ^ ε) := by ring

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R4_H2_R1_H2_R1

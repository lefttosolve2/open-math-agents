import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H1_R3_H4_R31
import Mathlib

/-!
# Step H1 of the reduction Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R3.H1.R3.H4.R31

Graph Fourier bias from additive energy. For `ξ : ZMod p → ZMod p` let
`S(r, s) = ∑_h e(r h + s ξ h)` be the Fourier transform of the graph of `ξ` in `(ZMod p)^2`, and
`E(ξ)` the number of additive quadruples of the graph. Double orthogonality of characters gives

* `∑_{r,s} |S(r,s)|^4 = p^2 E(ξ)`,
* `∑_{r,s} |S(r,s)|^2 = p^3`,
* `S(r, 0) = p [r = 0]`, so the slice `s = 0` of the fourth moment is `p^4`.

Hence `p^2 E - p^4 ≤ M p^3` where `M` is the largest `|S(r,s)|^2` with `s ≠ 0`, that is
`E - p^2 ≤ p M`. The character lemmas `e_add`, `orth`, `conj_e`, `e_eq` are copied from our
proof of `Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H1.R2.H1`.
-/

namespace GFBias

open Finset

variable {p : ℕ} [Fact p.Prime]

/-- The standard additive character of `ZMod p`. -/
noncomputable def e : AddChar (ZMod p) ℂ := ZMod.stdAddChar

lemma e_add (a b : ZMod p) : e (a + b) = e a * e b := AddChar.map_add_eq_mul _ a b

lemma orth (b : ZMod p) : ∑ ξ : ZMod p, e (ξ * b) = if b = 0 then (p : ℂ) else 0 := by
  have h := AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar p)
  simpa [ZMod.card, e] using h

lemma conj_e (a : ZMod p) : (starRingEnd ℂ) (e a) = e (-a) := by
  have h1 : e (-a) = (e a)⁻¹ := AddChar.map_neg_eq_inv _ a
  have h2 : ‖e a‖ = 1 := Circle.norm_coe (ZMod.toCircle a)
  rw [h1, Complex.inv_eq_conj h2]

lemma e_eq (j : ZMod p) :
    (e j : ℂ) = Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℕ) : ℂ) / (p : ℂ)) :=
  ZMod.toCircle_apply j

/-- Double orthogonality on `(ZMod p)^2`. -/
lemma dorth {T : Type*} [Fintype T] (a b : T → ZMod p) :
    ∑ r : ZMod p, ∑ s : ZMod p, ∑ t : T, e (r * a t + s * b t) =
      ∑ t : T, if a t = 0 ∧ b t = 0 then (p : ℂ) ^ 2 else 0 := by
  calc ∑ r : ZMod p, ∑ s : ZMod p, ∑ t : T, e (r * a t + s * b t)
      = ∑ r : ZMod p, ∑ t : T, ∑ s : ZMod p, e (r * a t) * e (s * b t) := by
        refine sum_congr rfl fun r _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun t _ => sum_congr rfl fun s _ => e_add _ _
    _ = ∑ t : T, (∑ r : ZMod p, e (r * a t)) * (∑ s : ZMod p, e (s * b t)) := by
        rw [sum_comm]
        refine sum_congr rfl fun t _ => ?_
        rw [sum_mul_sum]
    _ = ∑ t : T, if a t = 0 ∧ b t = 0 then (p : ℂ) ^ 2 else 0 := by
        refine sum_congr rfl fun t _ => ?_
        rw [orth, orth]
        by_cases ha : a t = 0 <;> by_cases hb : b t = 0 <;> simp [ha, hb, sq]

omit [Fact p.Prime] in
lemma sum_ite_card {T : Type*} [Fintype T] (P : T → Prop) [DecidablePred P] :
    (∑ t : T, if P t then (p : ℂ) ^ 2 else 0) =
      (p : ℂ) ^ 2 * (((univ.filter P).card : ℕ) : ℂ) := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/-- The Fourier transform of the graph of `ξ`. -/
noncomputable def S (ξ : ZMod p → ZMod p) (r s : ZMod p) : ℂ := ∑ h : ZMod p, e (r * h + s * ξ h)

lemma conj_S (ξ : ZMod p → ZMod p) (r s : ZMod p) :
    (starRingEnd ℂ) (S ξ r s) = ∑ h : ZMod p, e (-(r * h + s * ξ h)) := by
  simp only [S, map_sum, conj_e]

lemma normSq_S (ξ : ZMod p → ZMod p) (r s : ZMod p) :
    ((‖S ξ r s‖ ^ 2 : ℝ) : ℂ) = S ξ r s * (starRingEnd ℂ) (S ξ r s) := by
  rw [Complex.mul_conj']
  push_cast
  rfl

lemma sq_expand (ξ : ZMod p → ZMod p) (r s : ZMod p) :
    ((‖S ξ r s‖ ^ 2 : ℝ) : ℂ) =
      ∑ t : ZMod p × ZMod p, e (r * (t.1 - t.2) + s * (ξ t.1 - ξ t.2)) := by
  rw [normSq_S, conj_S, S, sum_mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun h₁ _ => sum_congr rfl fun h₂ _ => ?_
  rw [← e_add]
  congr 1
  ring

lemma four_expand (ξ : ZMod p → ZMod p) (r s : ZMod p) :
    ((‖S ξ r s‖ ^ 4 : ℝ) : ℂ) =
      ∑ t : ZMod p × ZMod p × ZMod p × ZMod p,
        e (r * (t.1 + t.2.1 - t.2.2.1 - t.2.2.2) +
          s * (ξ t.1 + ξ t.2.1 - ξ t.2.2.1 - ξ t.2.2.2)) := by
  have h4 : ((‖S ξ r s‖ ^ 4 : ℝ) : ℂ) =
      (S ξ r s * S ξ r s) * ((starRingEnd ℂ) (S ξ r s) * (starRingEnd ℂ) (S ξ r s)) := by
    have : ((‖S ξ r s‖ ^ 4 : ℝ) : ℂ) = ((‖S ξ r s‖ ^ 2 : ℝ) : ℂ) * ((‖S ξ r s‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, normSq_S]
    ring
  rw [h4, conj_S, S, sum_mul_sum, sum_mul_sum]
  simp only [Fintype.sum_prod_type]
  rw [sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [← e_add, ← e_add, ← e_add]
  congr 1
  ring

lemma fourth_moment (ξ : ZMod p → ZMod p) :
    ∑ r : ZMod p, ∑ s : ZMod p, ‖S ξ r s‖ ^ 4 =
      (p : ℝ) ^ 2 * ((((univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
        (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
          ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ) := by
  have hc : ((∑ r : ZMod p, ∑ s : ZMod p, ‖S ξ r s‖ ^ 4 : ℝ) : ℂ) =
      ∑ r : ZMod p, ∑ s : ZMod p, ∑ t : ZMod p × ZMod p × ZMod p × ZMod p,
        e (r * (t.1 + t.2.1 - t.2.2.1 - t.2.2.2) +
          s * (ξ t.1 + ξ t.2.1 - ξ t.2.2.1 - ξ t.2.2.2)) := by
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [Complex.ofReal_sum]
    exact sum_congr rfl fun s _ => four_expand ξ r s
  rw [dorth, sum_ite_card] at hc
  have hf : (univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
      (fun t => t.1 + t.2.1 - t.2.2.1 - t.2.2.2 = 0 ∧
        ξ t.1 + ξ t.2.1 - ξ t.2.2.1 - ξ t.2.2.2 = 0) =
      (univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
      (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
        ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2) := by
    refine filter_congr fun t _ => ?_
    rw [sub_sub, sub_sub, sub_eq_zero, sub_eq_zero]
  rw [hf] at hc
  apply Complex.ofReal_injective
  rw [hc]
  push_cast
  rfl

lemma second_moment (ξ : ZMod p → ZMod p) :
    ∑ r : ZMod p, ∑ s : ZMod p, ‖S ξ r s‖ ^ 2 = (p : ℝ) ^ 3 := by
  have hc : ((∑ r : ZMod p, ∑ s : ZMod p, ‖S ξ r s‖ ^ 2 : ℝ) : ℂ) =
      ∑ r : ZMod p, ∑ s : ZMod p, ∑ t : ZMod p × ZMod p,
        e (r * (t.1 - t.2) + s * (ξ t.1 - ξ t.2)) := by
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [Complex.ofReal_sum]
    exact sum_congr rfl fun s _ => sq_expand ξ r s
  rw [dorth, Fintype.sum_prod_type] at hc
  have hinner : ∀ a : ZMod p,
      (∑ b : ZMod p, if (a, b).1 - (a, b).2 = 0 ∧ ξ (a, b).1 - ξ (a, b).2 = 0
        then (p : ℂ) ^ 2 else 0) = (p : ℂ) ^ 2 := by
    intro a
    have hiff : ∀ b : ZMod p,
        ((a, b).1 - (a, b).2 = 0 ∧ ξ (a, b).1 - ξ (a, b).2 = 0) ↔ a = b := by
      intro b
      constructor
      · rintro ⟨h, -⟩
        exact sub_eq_zero.mp h
      · rintro rfl
        simp
    rw [sum_congr rfl fun b _ => if_congr (hiff b) rfl rfl]
    simp
  rw [sum_congr rfl fun a _ => hinner a] at hc
  apply Complex.ofReal_injective
  rw [hc]
  simp [ZMod.card]
  ring

lemma S_zero (ξ : ZMod p → ZMod p) (r : ZMod p) :
    S ξ r 0 = if r = 0 then (p : ℂ) else 0 := by
  rw [S]
  simp_rw [zero_mul, add_zero, mul_comm r]
  exact orth r

lemma slice_zero (ξ : ZMod p → ZMod p) :
    ∑ r : ZMod p, ‖S ξ r 0‖ ^ 4 = (p : ℝ) ^ 4 := by
  have h : ∀ r : ZMod p, ‖S ξ r 0‖ ^ 4 = if r = 0 then (p : ℝ) ^ 4 else 0 := by
    intro r
    rw [S_zero]
    by_cases hr : r = 0 <;> simp [hr]
  rw [sum_congr rfl fun r _ => h r]
  simp

theorem graph_bias (ξ : ZMod p → ZMod p) :
    ∃ r₀ s₀ : ZMod p, s₀ ≠ 0 ∧
      ((((univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
        (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
          ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ) - (p : ℝ) ^ 2 ≤
        (p : ℝ) * ‖S ξ r₀ s₀‖ ^ 2 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set En : ℝ := ((((univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
    (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
      ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ) with hEn
  have hne : ((univ : Finset (ZMod p)) ×ˢ (univ.erase (0 : ZMod p))).Nonempty :=
    ⟨((0 : ZMod p), (1 : ZMod p)), by simp⟩
  obtain ⟨x₀, hx₀, hmax⟩ := exists_max_image ((univ : Finset (ZMod p)) ×ˢ (univ.erase (0 : ZMod p)))
    (fun x => ‖S ξ x.1 x.2‖ ^ 2) hne
  have hs₀ : x₀.2 ≠ 0 := (mem_erase.mp (mem_product.mp hx₀).2).1
  refine ⟨x₀.1, x₀.2, hs₀, ?_⟩
  set M : ℝ := ‖S ξ x₀.1 x₀.2‖ ^ 2 with hM
  have hsplit : ∑ r : ZMod p, ∑ s : ZMod p, ‖S ξ r s‖ ^ 4 =
      ∑ r : ZMod p, ‖S ξ r 0‖ ^ 4 + ∑ r : ZMod p, ∑ s ∈ univ.erase (0 : ZMod p), ‖S ξ r s‖ ^ 4 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    exact (add_sum_erase univ (fun s => ‖S ξ r s‖ ^ 4) (mem_univ 0)).symm
  have hbound : ∑ r : ZMod p, ∑ s ∈ univ.erase (0 : ZMod p), ‖S ξ r s‖ ^ 4 ≤
      M * ∑ r : ZMod p, ∑ s : ZMod p, ‖S ξ r s‖ ^ 2 := by
    calc ∑ r : ZMod p, ∑ s ∈ univ.erase (0 : ZMod p), ‖S ξ r s‖ ^ 4
        ≤ ∑ r : ZMod p, ∑ s ∈ univ.erase (0 : ZMod p), M * ‖S ξ r s‖ ^ 2 := by
          refine sum_le_sum fun r _ => sum_le_sum fun s hs => ?_
          have hmem : (r, s) ∈ (univ : Finset (ZMod p)) ×ˢ (univ.erase (0 : ZMod p)) :=
            mem_product.mpr ⟨mem_univ _, hs⟩
          have hle : ‖S ξ r s‖ ^ 2 ≤ M := hmax (r, s) hmem
          calc ‖S ξ r s‖ ^ 4 = ‖S ξ r s‖ ^ 2 * ‖S ξ r s‖ ^ 2 := by ring
            _ ≤ M * ‖S ξ r s‖ ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      _ = M * ∑ r : ZMod p, ∑ s ∈ univ.erase (0 : ZMod p), ‖S ξ r s‖ ^ 2 := by
          rw [mul_sum]
          exact sum_congr rfl fun r _ => by rw [mul_sum]
      _ ≤ M * ∑ r : ZMod p, ∑ s : ZMod p, ‖S ξ r s‖ ^ 2 := by
          have hM0 : 0 ≤ M := sq_nonneg _
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => ?_) hM0
          exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun s _ _ => sq_nonneg _
  rw [fourth_moment, slice_zero] at hsplit
  rw [second_moment] at hbound
  have hkey : (p : ℝ) ^ 2 * (En - (p : ℝ) ^ 2) ≤ (p : ℝ) ^ 2 * ((p : ℝ) * M) := by
    have h1 : (p : ℝ) ^ 2 * (En - (p : ℝ) ^ 2) = (p : ℝ) ^ 2 * En - (p : ℝ) ^ 4 := by ring
    have h2 : (p : ℝ) ^ 2 * ((p : ℝ) * M) = M * (p : ℝ) ^ 3 := by ring
    rw [h1, h2]
    linarith
  exact le_of_mul_le_mul_left hkey (by positivity)

end GFBias

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H1_R3_H4_R31.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R3_H1_R3_H4_R31.H1
  intro p _ ξ
  obtain ⟨r₀, s₀, hs₀, hb⟩ := GFBias.graph_bias ξ
  refine ⟨r₀, s₀, hs₀, ?_⟩
  have hSe : GFBias.S ξ r₀ s₀ = ∑ h : ZMod p,
      Complex.exp (2 * Real.pi * Complex.I * (((r₀ * h + s₀ * ξ h).val : ℕ) : ℂ) / (p : ℂ)) :=
    Finset.sum_congr rfl fun h _ => GFBias.e_eq _
  rw [← hSe]
  exact hb

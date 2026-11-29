import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R2_H2_R1_H4_R31
import Mathlib
/-!
Erdős 142, step lower.R3.H2.R2.H1.R2.H2.R1.H4.R31.H1: popular differences of a map with large
additive energy.

Let `Q(ξ) = #{(a, b, c, d) : a + b = c + d, ξ a + ξ b = ξ c + ξ d}` and
`r_s(η) = #{h : ξ (h + s) - ξ h = η}`. The substitution `s = c - a`, `h = a`, `h' = d`
(`count_eq`, copied from the merged proof of `R3.H2.R2.H1.R2.H2.R1.H3`) gives
`Q(ξ) = ∑_s S(s)` with `S(s) = ∑_h ∑_h' [ξ h - ξ (h + s) = ξ h' - ξ (h' + s)]`, and the inner
sum over `h'` equals `r_s(ξ (h + s) - ξ h)`. Hence `S(s) ≤ p ^ 2` for every `s`, and
`S(s) ≤ p · θ p / 2` when `s` has no popular difference. Summing,
`θ p ^ 3 ≤ Q(ξ) ≤ |G| p ^ 2 + θ p ^ 3 / 2`, so `|G| ≥ θ p / 2`. For `θ ≤ 0` the claim is trivial.
-/

namespace OMA.PopDiff31
open Finset

lemma shiftR {p : ℕ} [Fact p.Prime] (y : ZMod p) (G : ZMod p → ℝ) :
    ∑ y', G y' = ∑ h, G (y + h) :=
  (Equiv.sum_comp (Equiv.addLeft y) G).symm

lemma rotR {Y : Type} [Fintype Y] (g : Y → Y → Y → ℝ) :
    ∑ c, ∑ a, ∑ b, g c a b = ∑ a, ∑ b, ∑ c, g c a b :=
  Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)

lemma count_eq {p : ℕ} [Fact p.Prime] (ξ : ZMod p → ZMod p) :
    ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
            (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
              ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card : ℕ) : ℝ)
      = ∑ s : ZMod p, ∑ h : ZMod p, ∑ h' : ZMod p,
        (if ξ h - ξ (h + s) = ξ h' - ξ (h' + s) then (1 : ℝ) else 0) := by
  rw [Finset.card_filter]
  push_cast
  simp only [Fintype.sum_prod_type]
  have hb : ∀ a c d : ZMod p, (∑ b : ZMod p,
      (if a + b = c + d ∧ ξ a + ξ b = ξ c + ξ d then (1 : ℝ) else 0))
      = if ξ a + ξ (c + d - a) = ξ c + ξ d then 1 else 0 := by
    intro a c d
    rw [Finset.sum_eq_single (c + d - a)]
    · have e1 : a + (c + d - a) = c + d := by ring
      simp [e1]
    · intro b _ hb
      have hne : ¬ (a + b = c + d) := fun h => hb (by rw [← h]; ring)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h1 : ∀ a : ZMod p, (∑ b : ZMod p, ∑ c : ZMod p, ∑ d : ZMod p,
        (if a + b = c + d ∧ ξ a + ξ b = ξ c + ξ d then (1 : ℝ) else 0))
      = ∑ c : ZMod p, ∑ s : ZMod p,
          (if ξ a - ξ (a + s) = ξ c - ξ (c + s) then (1 : ℝ) else 0) := by
    intro a
    rw [rotR]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp_rw [hb]
    rw [shiftR a]
    refine Finset.sum_congr rfl fun s _ => ?_
    have e2 : c + (a + s) - a = c + s := by ring
    rw [e2]
    exact if_congr ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩ rfl rfl
  simp_rw [h1]
  exact (rotR (fun s a c => if ξ a - ξ (a + s) = ξ c - ξ (c + s) then (1 : ℝ) else 0)).symm

/-- The inner sum over `h'` is the number of `h'` with the same `s`-difference as `h`. -/
lemma inner_eq {p : ℕ} [Fact p.Prime] (ξ : ZMod p → ZMod p) (s h : ZMod p) :
    (∑ h' : ZMod p, (if ξ h - ξ (h + s) = ξ h' - ξ (h' + s) then (1 : ℝ) else 0)) =
      ((((Finset.univ : Finset (ZMod p)).filter
            (fun h' => ξ (h' + s) - ξ h' = ξ (h + s) - ξ h)).card : ℕ) : ℝ) := by
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun h' _ => ?_
  exact if_congr ⟨fun e => by linear_combination e, fun e => by linear_combination e⟩ rfl rfl

lemma inner_le {p : ℕ} [Fact p.Prime] (ξ : ZMod p → ZMod p) (s h : ZMod p) :
    (∑ h' : ZMod p, (if ξ h - ξ (h + s) = ξ h' - ξ (h' + s) then (1 : ℝ) else 0)) ≤ (p : ℝ) := by
  rw [inner_eq]
  have := Finset.card_le_univ ((Finset.univ : Finset (ZMod p)).filter
    (fun h' => ξ (h' + s) - ξ h' = ξ (h + s) - ξ h))
  rw [ZMod.card] at this
  exact_mod_cast this

theorem popular {p : ℕ} [Fact p.Prime] (ξ : ZMod p → ZMod p) (θ : ℝ)
    (hθ : θ * (p : ℝ) ^ 3 ≤
      ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
        (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
          ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ)) :
    θ * (p : ℝ) / 2 ≤
      ((((Finset.univ : Finset (ZMod p)).filter (fun s =>
        ∃ η : ZMod p, θ * (p : ℝ) / 2 ≤
          ((((Finset.univ : Finset (ZMod p)).filter
            (fun h => ξ (h + s) - ξ h = η)).card : ℕ) : ℝ))).card : ℕ) : ℝ) := by
  obtain ⟨G, hG⟩ : ∃ G : Finset (ZMod p), G = (Finset.univ : Finset (ZMod p)).filter (fun s =>
        ∃ η : ZMod p, θ * (p : ℝ) / 2 ≤
          ((((Finset.univ : Finset (ZMod p)).filter
            (fun h => ξ (h + s) - ξ h = η)).card : ℕ) : ℝ)) := ⟨_, rfl⟩
  rw [← hG]
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  by_cases hθ0 : θ ≤ 0
  · have h0 : θ * (p : ℝ) / 2 ≤ 0 := by
      have : θ * (p : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hθ0 hp.le
      linarith
    exact h0.trans (Nat.cast_nonneg _)
  push Not at hθ0
  rw [count_eq] at hθ
  have hslice : ∀ s : ZMod p,
      (∑ h : ZMod p, ∑ h' : ZMod p,
        (if ξ h - ξ (h + s) = ξ h' - ξ (h' + s) then (1 : ℝ) else 0)) ≤
      (if s ∈ G then (p : ℝ) ^ 2 else 0) + (p : ℝ) * (θ * (p : ℝ) / 2) := by
    intro s
    by_cases hs : s ∈ G
    · rw [if_pos hs]
      have hle : (∑ h : ZMod p, ∑ h' : ZMod p,
          (if ξ h - ξ (h + s) = ξ h' - ξ (h' + s) then (1 : ℝ) else 0)) ≤
          ∑ _h : ZMod p, (p : ℝ) := Finset.sum_le_sum fun h _ => inner_le ξ s h
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hle
      have hpos : 0 ≤ (p : ℝ) * (θ * (p : ℝ) / 2) := by positivity
      nlinarith
    · rw [if_neg hs, zero_add]
      have hs' : ∀ η : ZMod p, ((((Finset.univ : Finset (ZMod p)).filter
          (fun h => ξ (h + s) - ξ h = η)).card : ℕ) : ℝ) < θ * (p : ℝ) / 2 := by
        intro η
        by_contra hc
        push Not at hc
        exact hs (hG ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, η, hc⟩)
      have hle : (∑ h : ZMod p, ∑ h' : ZMod p,
          (if ξ h - ξ (h + s) = ξ h' - ξ (h' + s) then (1 : ℝ) else 0)) ≤
          ∑ _h : ZMod p, θ * (p : ℝ) / 2 := by
        refine Finset.sum_le_sum fun h _ => ?_
        rw [inner_eq]
        exact (hs' _).le
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hle
      exact hle
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ (Finset.univ : Finset (ZMod p))) => hslice s
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, nsmul_eq_mul] at hsum
  have htot := hθ.trans hsum
  have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
  have key : θ * (p : ℝ) / 2 * (p : ℝ) ^ 2 ≤ (G.card : ℝ) * (p : ℝ) ^ 2 := by nlinarith
  exact le_of_mul_le_mul_right key hp2

end OMA.PopDiff31

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R2_H2_R1_H4_R31.H1 :=
  fun _ _ ξ θ hθ => OMA.PopDiff31.popular ξ θ hθ

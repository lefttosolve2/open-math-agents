import OMAStatements.S_mo_226616
import Mathlib

namespace OMA.S_mo_226616

open Finset
open scoped RealInnerProductSpace

lemma sum_eq_card_smul_center (B : Finset Point) :
    ∑ x ∈ B, x = (B.card : ℝ) • center B := by
  unfold center
  by_cases h : B.card = 0
  · rw [Finset.card_eq_zero] at h
    subst h
    simp
  · have h' : (B.card : ℝ) ≠ 0 := by exact_mod_cast h
    rw [smul_smul, mul_inv_cancel₀ h', one_smul]

lemma coeff_of_along {c y : Point} (hc : c ≠ 0) (r : ℝ) (hy : y = r • c) :
    y = (⟪c, y⟫ / ⟪c, c⟫) • c := by
  have hcc : ⟪c, c⟫ ≠ 0 := (inner_self_ne_zero (𝕜 := ℝ)).mpr hc
  subst hy
  rw [real_inner_smul_right, mul_div_assoc, div_self hcc, mul_one]

lemma part1 (X : Finset Point) : (∃ a, axis X a) ↔ finiteTest X := by
  constructor
  · rintro ⟨a, ha, P, hP, hfit⟩
    refine ⟨P, ?_, hP, ?_⟩
    · rw [Finset.mem_powerset]
      intro B hB
      rw [Finset.mem_powerset]
      intro x hx
      rw [← hP.1]
      exact Finset.mem_biUnion.mpr ⟨B, hB, hx⟩
    · by_cases h : ∃ B ∈ P, center B ≠ 0
      · left
        obtain ⟨B0, hB0, hc0⟩ := h
        refine ⟨B0, hB0, hc0, ?_⟩
        obtain ⟨t, ht⟩ := (hfit B0 hB0).1
        have ht0 : t ≠ 0 := by
          rintro rfl
          apply hc0
          simpa using ht
        have ha' : a = t⁻¹ • center B0 := by
          rw [ht, smul_smul, inv_mul_cancel₀ ht0, one_smul]
        intro B hB
        obtain ⟨⟨s, hs⟩, horth⟩ := hfit B hB
        constructor
        · apply coeff_of_along hc0 (s * t⁻¹)
          rw [← smul_smul, ← ha']
          exact hs
        · intro x hx
          rw [ht, real_inner_smul_left, horth x hx, mul_zero]
      · right
        have h : ∀ B ∈ P, center B = 0 := by
          intro B hB
          by_contra hc
          exact h ⟨B, hB, hc⟩
        refine ⟨h, ?_⟩
        intro htop
        apply ha
        have hle : Submodule.span ℝ (X : Set Point) ≤ (Submodule.span ℝ {a})ᗮ := by
          rw [Submodule.span_le]
          intro x hx
          rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
          have hxX : x ∈ X := hx
          rw [← hP.1] at hxX
          obtain ⟨B, hB, hxB⟩ := Finset.mem_biUnion.mp hxX
          have := (hfit B hB).2 x hxB
          rw [h B hB, sub_zero] at this
          exact this
        have hmem : a ∈ (Submodule.span ℝ {a})ᗮ := by
          apply hle
          rw [htop]
          exact Submodule.mem_top
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hmem
        exact inner_self_eq_zero.mp hmem
  · rintro ⟨P, -, hP, h⟩
    rcases h with ⟨B0, hB0, hc0, hchk⟩ | ⟨hzero, hspan⟩
    · refine ⟨center B0, hc0, P, hP, ?_⟩
      intro B hB
      exact ⟨⟨_, (hchk B hB).1⟩, (hchk B hB).2⟩
    · have hbot : (Submodule.span ℝ (X : Set Point))ᗮ ≠ ⊥ := by
        intro hb
        exact hspan (Submodule.orthogonal_eq_bot_iff.mp hb)
      obtain ⟨a, haK, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      rw [Submodule.mem_orthogonal'] at haK
      refine ⟨a, ha0, P, hP, ?_⟩
      intro B hB
      refine ⟨⟨0, by rw [hzero B hB, zero_smul]⟩, ?_⟩
      intro x hx
      rw [hzero B hB, sub_zero]
      apply haK
      apply Submodule.subset_span
      have : x ∈ P.biUnion id := Finset.mem_biUnion.mpr ⟨B, hB, hx⟩
      rw [hP.1] at this
      exact this

lemma part2 (X : Finset Point) (a : Point) (h : axis X a) : along a (∑ x ∈ X, x) := by
  obtain ⟨-, P, ⟨hU, hdisj, -⟩, hfit⟩ := h
  have hsum : ∑ x ∈ X, x = ∑ B ∈ P, ∑ x ∈ B, x := by
    rw [← hU, Finset.sum_biUnion hdisj]
    rfl
  have h1 : ∀ B ∈ P, ∃ t : ℝ, center B = t • a := fun B hB => (hfit B hB).1
  choose! t ht using h1
  refine ⟨∑ B ∈ P, (B.card : ℝ) * t B, ?_⟩
  rw [hsum, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro B hB
  rw [sum_eq_card_smul_center, ht B hB, smul_smul]

lemma part3 (X : Finset Point) (a b : Point) (ha : axis X a) (hb : axis X b)
    (hne : (∑ x ∈ X, x) ≠ 0) : along a b := by
  obtain ⟨s, hs⟩ := part2 X a ha
  obtain ⟨t, ht⟩ := part2 X b hb
  have ht0 : t ≠ 0 := by
    rintro rfl
    apply hne
    simpa using ht
  refine ⟨t⁻¹ * s, ?_⟩
  rw [← smul_smul, ← hs, ht, smul_smul, inv_mul_cancel₀ ht0, one_smul]

lemma part4 (n : ℕ) (hn : n ≠ 0) (p q : Fin n → Point) (ε : ℝ)
    (h : ∀ i, ‖p i - q i‖ ≤ ε) :
    ‖mean p - mean q‖ ≤ ε ∧
      ∀ (u : Point), ‖u‖ = 1 → ⟪u, mean p⟫ = 0 → |⟪u, mean q⟫| ≤ ε := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have key : ‖mean p - mean q‖ ≤ ε := by
    have e : mean p - mean q = (n : ℝ)⁻¹ • ∑ i, (p i - q i) := by
      unfold mean
      rw [Finset.sum_sub_distrib, smul_sub]
    have h2 : ‖∑ i, (p i - q i)‖ ≤ n * ε := by
      calc ‖∑ i, (p i - q i)‖ ≤ ∑ i, ‖p i - q i‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin n, ε := Finset.sum_le_sum (fun i _ => h i)
        _ = n * ε := by simp
    rw [e, norm_smul, norm_inv, Real.norm_natCast]
    calc (n : ℝ)⁻¹ * ‖∑ i, (p i - q i)‖ ≤ (n : ℝ)⁻¹ * (n * ε) :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hn'.le)
      _ = ε := by field_simp
  refine ⟨key, ?_⟩
  intro u hu hup
  have e : ⟪u, mean q⟫ = - ⟪u, mean p - mean q⟫ := by
    rw [inner_sub_right, hup]
    ring
  rw [e, abs_neg]
  calc |⟪u, mean p - mean q⟫| ≤ ‖u‖ * ‖mean p - mean q‖ := abs_real_inner_le_norm _ _
    _ ≤ ε := by rw [hu, one_mul]; exact key

lemma rdot_proj (n p q : Point) (hn : rdot n n = 1) :
    rdot (proj n p) (proj n q) = rdot p q - rdot p n * rdot q n := by
  unfold proj rdot at *
  have hc : inner ℝ n q = inner ℝ q n := real_inner_comm q n
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hn, hc]
  ring

lemma proj_sub (n p q : Point) : proj n p - proj n q = proj n (p - q) := by
  unfold proj rdot
  rw [inner_sub_left, sub_smul]
  abel

lemma sqdist_proj (n p q : Point) (hn : rdot n n = 1) :
    sqdist (proj n p) (proj n q) = sqdist p q - (rdot p n - rdot q n) ^ 2 := by
  have e : rdot (p - q) n = rdot p n - rdot q n := by
    unfold rdot
    rw [inner_sub_left]
  unfold sqdist
  rw [proj_sub, rdot_proj n (p - q) (p - q) hn, e]
  ring

lemma real_aux5 (a b c : ℝ) (h1 : (a - b) ^ 2 = (b - c) ^ 2) (h2 : (b - c) ^ 2 = (c - a) ^ 2) :
    a = b ∧ b = c := by
  have h3 : (a - b - (b - c)) * (a - b + (b - c)) = 0 := by linear_combination h1
  rcases mul_eq_zero.mp h3 with h | h
  · have hca : c - a = -2 * (b - c) := by linarith
    rw [hca] at h2
    have h4 : (b - c) ^ 2 = 0 := by nlinarith
    have hbc : b - c = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp h4
    constructor <;> linarith
  · have hca : c - a = 0 := by linarith
    rw [hca] at h2
    have h4 : (b - c) ^ 2 = 0 := by nlinarith
    have hbc : b - c = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp h4
    constructor <;> linarith

lemma part5 (n p q r : Point) (hn : rdot n n = 1) (heq : equilateral p q r) :
    equilateral (proj n p) (proj n q) (proj n r) ↔
      rdot p n = rdot q n ∧ rdot q n = rdot r n := by
  obtain ⟨h1, h2⟩ := heq
  unfold equilateral
  rw [sqdist_proj n p q hn, sqdist_proj n q r hn, sqdist_proj n r p hn]
  constructor
  · rintro ⟨e1, e2⟩
    apply real_aux5
    · linarith
    · linarith
  · rintro ⟨e1, e2⟩
    rw [e1, e2, h1, h2]
    simp

lemma part6 (n u v : Point) (hn : rdot n n = 1) (huv : rdot u u = rdot v v)
    (h0 : rdot u v = 0) :
    (rdot (proj n u) (proj n u) = rdot (proj n v) (proj n v) ∧
        rdot (proj n u) (proj n v) = 0) ↔
      rdot u n = 0 ∧ rdot v n = 0 := by
  rw [rdot_proj n u u hn, rdot_proj n v v hn, rdot_proj n u v hn, huv, h0]
  constructor
  · rintro ⟨e1, e2⟩
    have hprod : rdot u n * rdot v n = 0 := by linarith
    have hsq : rdot u n * rdot u n = rdot v n * rdot v n := by linarith
    rcases mul_eq_zero.mp hprod with h | h
    · refine ⟨h, ?_⟩
      rw [h] at hsq
      have : rdot v n * rdot v n = 0 := by linarith
      exact mul_self_eq_zero.mp this
    · refine ⟨?_, h⟩
      rw [h] at hsq
      have : rdot u n * rdot u n = 0 := by linarith
      exact mul_self_eq_zero.mp this
  · rintro ⟨e1, e2⟩
    rw [e1, e2]
    simp

end OMA.S_mo_226616

theorem OMA.solution : type_of% @OMA.S_mo_226616.main := by
  exact ⟨OMA.S_mo_226616.part1, OMA.S_mo_226616.part2, OMA.S_mo_226616.part3,
    OMA.S_mo_226616.part4, OMA.S_mo_226616.part5, OMA.S_mo_226616.part6⟩

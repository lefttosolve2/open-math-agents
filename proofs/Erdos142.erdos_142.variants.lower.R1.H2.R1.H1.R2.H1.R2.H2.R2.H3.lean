import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R2_H2_R2
import Mathlib.Combinatorics.Additive.AP.Three.Behrend

/-!
# Proof of Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R1.H1.R1.H1

Given any 4-AP-free `X ⊆ [1, L]` and an extremal 4-AP-free `Y ⊆ [1, L]` (`Y.card = r 4 L`),
setting `Z := X ∪ Y.image (· + 3 * L) ⊆ [1, 4 * L]` preserves `X ⊆ Z` and 4-AP-freeness
(any mixed 4-AP has step `d ≥ 2 * L + 1`, forcing `a + 3 * d > 4 * L`), achieves
`Z.card = r 4 L + X.card`, and satisfies `4 * L < Z.card ^ 2` for all large `L` via
`r 4 L ≥ r 3 L ≥ rothNumberNat L ≥ L * exp (-4 * √(log L))`.
-/

namespace Erdos142Proof41519H1

open Erdos142 Filter Real

lemma rothNumberNat_le_r4 (N : ℕ) : rothNumberNat N ≤ Erdos142.r 4 N := by
  obtain ⟨t, ht_sub, ht_card, ht_free⟩ := rothNumberNat_spec N
  let S : Finset ℕ := t.image (· + 1)
  have hScard : S.card = rothNumberNat N := by
    rw [Finset.card_image_of_injective _ Nat.succ_injective, ht_card]
  have hSsub : S ⊆ Finset.Icc 1 N := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hlt : x < N := Finset.mem_range.mp (ht_sub hx)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hSfree : (S : Set ℕ).IsAPOfLengthFree 4 := by
    intro u hu hAP
    exfalso
    obtain ⟨a, d, hcard, heq⟩ := hAP
    have hd_pos : 0 < d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      subst hd0
      have hu1 : u = {a} := by
        rw [heq]; ext z
        simp only [smul_zero, add_zero, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨_, _, rfl⟩; rfl
        · rintro rfl; exact ⟨0, by decide, rfl⟩
      rw [hu1] at hcard
      simp at hcard
    have hmem : ∀ i < 3, a + i * d ∈ S := by
      intro i hi
      have hmu : a + i * d ∈ u := by
        rw [heq]; exact ⟨i, by exact_mod_cast (show i < 4 by omega), by simp [smul_eq_mul]⟩
      exact Finset.mem_coe.mp (hu hmu)
    obtain ⟨x₀, hx₀, h0⟩ := Finset.mem_image.mp (hmem 0 (by decide))
    obtain ⟨x₁, hx₁, h1⟩ := Finset.mem_image.mp (hmem 1 (by decide))
    obtain ⟨x₂, hx₂, h2⟩ := Finset.mem_image.mp (hmem 2 (by decide))
    have hsum : x₀ + x₂ = x₁ + x₁ := by omega
    have hEq := ht_free hx₀ hx₁ hx₂ hsum
    omega
  rw [← hScard]
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨T, hT, -, rfl⟩
    exact (Finset.card_le_card hT).trans_eq (by simp [Nat.card_Icc])
  · exact ⟨S, hSsub, hSfree, rfl⟩

lemma exists_extremal_4ap (L : ℕ) :
    ∃ Y : Finset ℕ, Y ⊆ Finset.Icc 1 L ∧ (Y : Set ℕ).IsAPOfLengthFree 4 ∧ Y.card = r 4 L := by
  let M : Set ℕ :=
    {Finset.card S | (S : Finset ℕ) (_ : S ⊆ Finset.Icc 1 L) (_ : (S : Set ℕ).IsAPOfLengthFree 4)}
  have hne : M.Nonempty := by
    refine ⟨0, ∅, Finset.empty_subset _, ?_, Finset.card_empty⟩
    intro t ht hAP
    have hte : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    subst hte
    exact (Set.not_isAPOfLength_empty (by decide : (0 : ℕ∞) < 4) hAP).elim
  have hbdd : BddAbove M := by
    refine ⟨L, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    exact (Finset.card_le_card hS).trans_eq (by simp [Nat.card_Icc])
  obtain ⟨Y, hsub, hfree, hcard⟩ := Nat.sSup_mem hne hbdd
  exact ⟨Y, hsub, hfree, hcard⟩

lemma no_ap4_of_free {S : Finset ℕ} (hfree : (S : Set ℕ).IsAPOfLengthFree 4) :
    ∀ a d : ℕ, 0 < d → ¬ (a ∈ S ∧ a + d ∈ S ∧ a + 2 * d ∈ S ∧ a + 3 * d ∈ S) := by
  intro a d hd ⟨h0, h1, h2, h3⟩
  let T : Finset ℕ := (Finset.range 4).image (fun i => a + i * d)
  have hsub : (T : Set ℕ) ⊆ (S : Set ℕ) := by
    intro y hy
    simp only [T, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hy
    obtain ⟨i, hi, rfl⟩ := hy
    interval_cases i <;> simpa using ‹_›
  have hinj : Function.Injective (fun i : ℕ => a + i * d) := fun i j hij =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
  have hcard : ENat.card (T : Set ℕ) = 4 := by
    have hTc : T.card = 4 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard, hTc]
    rfl
  have heq : (T : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (4 : ℕ∞))} := by
    ext y
    simp only [T, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio,
      Set.mem_ofPred_eq, smul_eq_mul]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, by exact_mod_cast hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, by exact_mod_cast hi, rfl⟩
  have hle : (4 : ℕ∞) ≤ 1 := hfree (T : Set ℕ) hsub ⟨a, d, hcard, heq⟩
  exact absurd hle (by decide)

theorem embed_obstruction :
    ∀ᶠ L : ℕ in atTop, ∀ X : Finset ℕ, X ⊆ Finset.Icc 1 L →
      (X : Set ℕ).IsAPOfLengthFree 4 →
      ∃ Z : Finset ℕ, X ⊆ Z ∧ Z ⊆ Finset.Icc 1 (4 * L) ∧
        (Z : Set ℕ).IsAPOfLengthFree 4 ∧ r 4 L + X.card ≤ Z.card ∧ 4 * L < Z.card ^ 2 := by
  have hlog : Tendsto (fun L : ℕ => Real.log (L : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hlog.eventually_ge_atTop 400] with L hL2 hlogL
  intro X hXsub hXfree
  obtain ⟨Y, hYsub, hYfree, hYcard⟩ := exists_extremal_4ap L
  let Y' : Finset ℕ := Y.image (· + 3 * L)
  let Z : Finset ℕ := X ∪ Y'
  have hdisj : Disjoint X Y' := by
    refine Finset.disjoint_left.mpr fun x hxX hxY' => ?_
    have hxL := (Finset.mem_Icc.mp (hXsub hxX)).2
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxY'
    have hy1 := (Finset.mem_Icc.mp (hYsub hy)).1
    omega
  have hY'card : Y'.card = r 4 L := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), hYcard]
  have hZcard : Z.card = r 4 L + X.card := by
    rw [Finset.card_union_of_disjoint hdisj, hY'card, add_comm]
  have hZsub : Z ⊆ Finset.Icc 1 (4 * L) := by
    intro z hz
    rcases Finset.mem_union.mp hz with hzX | hzY'
    · have hbd := Finset.mem_Icc.mp (hXsub hzX)
      exact Finset.mem_Icc.mpr ⟨hbd.1, by omega⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hzY'
      have hbd := Finset.mem_Icc.mp (hYsub hy)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hZfree : (Z : Set ℕ).IsAPOfLengthFree 4 := by
    intro u hu hAP
    exfalso
    obtain ⟨a, d, hcard, heq⟩ := hAP
    have hd_pos : 0 < d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      subst hd0
      have hu1 : u = {a} := by
        rw [heq]; ext z
        simp only [smul_zero, add_zero, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨_, _, rfl⟩; rfl
        · rintro rfl; exact ⟨0, by decide, rfl⟩
      rw [hu1] at hcard
      simp at hcard
    have hmem : ∀ i < 4, a + i * d ∈ Z := by
      intro i hi
      have hmu : a + i * d ∈ u := by
        rw [heq]; exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩
      exact Finset.mem_coe.mp (hu hmu)
    have h0 := hmem 0 (by decide); have h1 := hmem 1 (by decide)
    have h2 := hmem 2 (by decide); have h3 := hmem 3 (by decide)
    simp only [zero_mul, add_zero, one_mul] at h0 h1
    have hbdX : ∀ z ∈ X, 1 ≤ z ∧ z ≤ L := fun z hz => Finset.mem_Icc.mp (hXsub hz)
    have hbdY' : ∀ z ∈ Y', 3 * L + 1 ≤ z ∧ z ≤ 4 * L := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      have hyb := Finset.mem_Icc.mp (hYsub hy)
      omega
    rcases Finset.mem_union.mp h0 with h0X | h0Y
    · rcases Finset.mem_union.mp h1 with h1X | h1Y
      · rcases Finset.mem_union.mp h2 with h2X | h2Y
        · rcases Finset.mem_union.mp h3 with h3X | h3Y
          · exact no_ap4_of_free hXfree a d hd_pos ⟨h0X, h1X, h2X, h3X⟩
          · have := hbdX _ h0X; have := hbdX _ h2X; have := hbdY' _ h3Y; omega
        · have := hbdX _ h1X; have := hbdY' _ h2Y
          have := Finset.mem_Icc.mp (hZsub h3); omega
      · have := hbdX _ h0X; have := hbdY' _ h1Y
        have := Finset.mem_Icc.mp (hZsub h3); omega
    · have h0b := hbdY' _ h0Y
      have h1Y : a + d ∈ Y' := (Finset.mem_union.mp h1).resolve_left fun h => by
        have := hbdX _ h; omega
      have h2Y : a + 2 * d ∈ Y' := (Finset.mem_union.mp h2).resolve_left fun h => by
        have := hbdX _ h; omega
      have h3Y : a + 3 * d ∈ Y' := (Finset.mem_union.mp h3).resolve_left fun h => by
        have := hbdX _ h; omega
      obtain ⟨y0, hy0, he0⟩ := Finset.mem_image.mp h0Y
      obtain ⟨y1, hy1, he1⟩ := Finset.mem_image.mp h1Y
      obtain ⟨y2, hy2, he2⟩ := Finset.mem_image.mp h2Y
      obtain ⟨y3, hy3, he3⟩ := Finset.mem_image.mp h3Y
      refine no_ap4_of_free hYfree y0 d hd_pos ⟨hy0, ?_, ?_, ?_⟩
      · convert hy1 using 1; omega
      · convert hy2 using 1; omega
      · convert hy3 using 1; omega
  have hsq_gt : 4 * L < Z.card ^ 2 := by
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    have hr_ge : (L : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (L : ℝ))) ≤ (Z.card : ℝ) := by
      have h1 : (L : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (L : ℝ))) ≤ (rothNumberNat L : ℝ) :=
        Behrend.roth_lower_bound
      have h2 : (rothNumberNat L : ℝ) ≤ (r 4 L : ℝ) := by exact_mod_cast rothNumberNat_le_r4 L
      have h3 : (r 4 L : ℝ) ≤ (Z.card : ℝ) := by exact_mod_cast (show r 4 L ≤ Z.card by omega)
      linarith
    have hsqrt_le : 20 ≤ Real.sqrt (Real.log (L : ℝ)) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 20)]
      exact Real.sqrt_le_sqrt (by norm_num; linarith)
    have h8sqrt : 8 * Real.sqrt (Real.log (L : ℝ)) + Real.log 4 < Real.log (L : ℝ) := by
      have hsq : Real.sqrt (Real.log (L : ℝ)) * Real.sqrt (Real.log (L : ℝ)) = Real.log (L : ℝ) :=
        Real.mul_self_sqrt (by linarith)
      have hlog4 : Real.log 4 ≤ 2 := by
        have h4e2 : (4 : ℝ) ≤ Real.exp 2 := by
          have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have : (4 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith
          rwa [← Real.exp_add, show (1 : ℝ) + 1 = 2 by norm_num] at this
        have := Real.log_le_log (by norm_num) h4e2
        rwa [Real.log_exp] at this
      nlinarith
    have h4L_lt : 4 * (L : ℝ) < ((L : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (L : ℝ)))) ^ 2 := by
      have hexp_lt : 4 * Real.exp (8 * Real.sqrt (Real.log (L : ℝ))) < (L : ℝ) := by
        have h1 : Real.log (4 * Real.exp (8 * Real.sqrt (Real.log (L : ℝ)))) < Real.log (L : ℝ) := by
          rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
          linarith
        exact (Real.log_lt_log_iff (by positivity) hLpos).mp h1
      have hmul := mul_lt_mul_of_pos_right hexp_lt
        (show 0 < (L : ℝ) * Real.exp (-8 * Real.sqrt (Real.log (L : ℝ))) by positivity)
      have hlhs : 4 * Real.exp (8 * Real.sqrt (Real.log (L : ℝ))) *
          ((L : ℝ) * Real.exp (-8 * Real.sqrt (Real.log (L : ℝ)))) = 4 * (L : ℝ) := by
        calc
          4 * Real.exp (8 * Real.sqrt (Real.log (L : ℝ))) *
              ((L : ℝ) * Real.exp (-8 * Real.sqrt (Real.log (L : ℝ))))
              = 4 * (L : ℝ) * (Real.exp (8 * Real.sqrt (Real.log (L : ℝ))) *
                  Real.exp (-8 * Real.sqrt (Real.log (L : ℝ)))) := by ring
          _ = 4 * (L : ℝ) * Real.exp (8 * Real.sqrt (Real.log (L : ℝ)) +
                -8 * Real.sqrt (Real.log (L : ℝ))) := by rw [← Real.exp_add]
          _ = 4 * (L : ℝ) := by
            rw [show 8 * Real.sqrt (Real.log (L : ℝ)) + -8 * Real.sqrt (Real.log (L : ℝ)) = 0 by ring,
              Real.exp_zero, mul_one]
      have hrhs : (L : ℝ) * ((L : ℝ) * Real.exp (-8 * Real.sqrt (Real.log (L : ℝ)))) =
          ((L : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (L : ℝ)))) ^ 2 := by
        rw [mul_pow, ← Real.exp_nat_mul]
        ring_nf
      linarith
    have hZ2 : ((L : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (L : ℝ)))) ^ 2 ≤ (Z.card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hr_ge 2
    have hreal : (4 * (L : ℝ)) < (Z.card : ℝ) ^ 2 := lt_of_lt_of_le h4L_lt hZ2
    exact_mod_cast hreal
  exact ⟨Z, Finset.subset_union_left, hZsub, hZfree, hZcard.ge, hsq_gt⟩

end Erdos142Proof41519H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R2_H2_R2.H3 := Erdos142Proof41519H1.embed_obstruction

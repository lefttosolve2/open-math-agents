import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2.H2.R1.H1.R1 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2.H2.R1.H1
-- Credit: @jktcv2kz4f-cyber

/-!
# Gowers U^3 prime-cyclic reduction for stretched-exponential 4-AP bound (1/D exponent)
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H1_R1

open Erdos142 Filter Real
open scoped Topology

/-- Gowers `U^3` generalized von Neumann inequality on `ZMod p`. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    ∀ (c₀ c₁ c₂ c₃ : ZMod p),
      c₀ ≠ c₁ → c₀ ≠ c₂ → c₀ ≠ c₃ → c₁ ≠ c₂ → c₁ ≠ c₃ → c₂ ≠ c₃ →
    ∀ (f₀ f₁ f₂ f₃ : ZMod p → ℝ),
      (∀ x, |f₀ x| ≤ 1) → (∀ x, |f₁ x| ≤ 1) → (∀ x, |f₂ x| ≤ 1) →
      (∑ x : ZMod p, ∑ d : ZMod p,
        f₀ (x + c₀ * d) * f₁ (x + c₁ * d) * f₂ (x + c₂ * d) * f₃ (x + c₃ * d)) ^ 8 ≤
      (p : ℝ) ^ 12 * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f₃ x * f₃ (x + h₁) * f₃ (x + h₂) * f₃ (x + h₁ + h₂) *
        f₃ (x + h₃) * f₃ (x + h₁ + h₃) * f₃ (x + h₂ + h₃) * f₃ (x + h₁ + h₂ + h₃)

/-- Gowers `U^3` inverse 4-AP extraction on `ZMod p` at stretched-exponential density. -/
def H2 : Prop :=
  ∃ (C c : ℝ) (D : ℕ), 0 < C ∧ 0 < c ∧ 2 ≤ D ∧ ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
    ∀ E : Finset (ZMod p),
      let α : ℝ := (E.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ (1 / (D : ℝ))) < (E.card : ℝ) →
      (p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8 ≤
        ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
          f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) →
      ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E

lemma no_positive_step {A : Set ℕ} {k : ℕ} (hk : 1 < k) (hfree : A.IsAPOfLengthFree k) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  rintro ⟨a, d, hd, hmem⟩
  let T := (Finset.range k).image fun i => a + i * d
  have hcard : T.card = k := by
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro x y h
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
    simp [T, Finset.card_image_of_injective _ hinj]
  have hsub : (T : Set ℕ) ⊆ A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hmem i (Finset.mem_range.mp hi)
  have hap' : (T : Set ℕ).IsAPOfLength k := by
    refine ⟨a, d, by simp [hcard], ?_⟩
    ext x
    simp [T]
  have hle := hfree (T : Set ℕ) hsub hap'
  exact (not_le_of_gt hk) (by exact_mod_cast hle)

lemma extremizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      S.card = r k N := by
  let c : Set ℕ := {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N)
    (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have hnon : c.Nonempty := by
    refine ⟨0, ∅, by simp, ?_, by simp⟩
    intro t ht hprogression
    have ht' : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    have hpos : 0 < (k : ℕ∞) := by exact_mod_cast (show 0 < k by omega)
    exact (Set.not_isAPOfLength_empty hpos (ht' ▸ hprogression)).elim
  have hbound : BddAbove c := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hs, _, rfl⟩
    exact (Finset.card_mono hs).trans_eq (Nat.card_Icc 1 N)
  obtain ⟨S, hS, hfree, hcard⟩ := Nat.sSup_mem hnon hbound
  exact ⟨S, hS, hfree, hcard⟩

lemma eliminate_descent {X : Type} (p : X → ℝ) (P : X → Prop)
    (hp : ∀ x, 0 ≤ p x)
    (decrease : ∀ x, P x → ∃ y, P y ∧ p y + 1 ≤ p x) :
    ∀ x, ¬ P x := by
  suffices H : ∀ n : ℕ, ∀ x, P x → ⌊p x⌋₊ = n → False from
    fun x hx ↦ H _ x hx rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hx he
    obtain ⟨y, hy, hdrop⟩ := decrease x hx
    have hlt : ⌊p y⌋₊ < ⌊p x⌋₊ := (Nat.floor_lt (hp y)).mpr (by
      linarith [Nat.lt_floor_add_one (p x)])
    exact ih _ (by simpa only [he] using hlt) y hy rfl

lemma progression_preimage_free {k a q M : ℕ} {S : Finset ℕ}
    (hk : 4 ≤ k) (hq : 0 < q)
    (hfree : ¬ ∃ b d : ℕ, 0 < d ∧ ∀ i < k, b + i * d ∈ S) :
    ¬ ∃ b d : ℕ, 0 < d ∧ ∀ i < k,
      b + i * d ∈ (Finset.Icc 1 M).filter (fun i ↦ a + (i - 1) * q ∈ S) := by
  rintro ⟨b, d, hd, hmem⟩
  apply hfree
  have hb1 : 1 ≤ b := by simpa using (Finset.mem_Icc.mp (Finset.mem_filter.mp (hmem 0 (by omega))).1).1
  refine ⟨a + (b - 1) * q, d * q, Nat.mul_pos hd hq, fun i hi ↦ ?_⟩
  have hmi := (Finset.mem_filter.mp (hmem i hi)).2
  have heq : a + (b + i * d - 1) * q = a + (b - 1) * q + i * (d * q) := by
    have : b + i * d - 1 = (b - 1) + i * d := by omega
    rw [this]; ring
  simpa only [heq] using hmi

lemma one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  have h : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) h

lemma nat_lt_of_loglog_lt {M N : ℕ} (hM : 3 ≤ M) (hN : 2 ≤ N)
    (h : Real.log (Real.log (M : ℝ)) < Real.log (Real.log (N : ℝ))) : M < N := by
  have hM3 : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogM : 1 < Real.log (M : ℝ) :=
    lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num) hM3)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hloglt : Real.log (M : ℝ) < Real.log (N : ℝ) :=
    (Real.log_lt_log_iff (by linarith) hlogN).mp h
  have hlt : (M : ℝ) < (N : ℝ) :=
    (Real.log_lt_log_iff (by linarith) (by linarith)).mp hloglt
  exact_mod_cast hlt

lemma lift_zmod_ap {k N p : ℕ} (hk : 2 ≤ k) (hp : 2 * N < p) {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 N)
    (hmod : ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i < k, a + (i : ZMod p) * d ∈ S.image (Nat.cast : ℕ → ZMod p)) :
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
  classical
  obtain ⟨a, d, hd, hAP⟩ := hmod
  have hmem : ∀ i : ℕ, i < k → ∃ x ∈ S, (x : ZMod p) = a + (i : ZMod p) * d := by
    intro i hi
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (hAP i hi)
    exact ⟨x, hx, he⟩
  choose! x hxS hxmod using hmem
  have hxbd : ∀ i < k, 1 ≤ x i ∧ x i ≤ N := fun i hi => Finset.mem_Icc.mp (hS (hxS i hi))
  have hx01 : x 0 ≠ x 1 := by
    intro heq
    have h0 := hxmod 0 (by omega)
    have h1 := hxmod 1 (by omega)
    rw [heq] at h0
    have : a + (0 : ℕ) * d = a + (1 : ℕ) * d := h0.symm.trans h1
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at this
    exact hd (by linear_combination -this)
  have hmid : ∀ i, i + 2 < k → 2 * x (i + 1) = x i + x (i + 2) := by
    intro i hi
    have h0 := hxmod i (by omega)
    have h1 := hxmod (i + 1) (by omega)
    have h2 := hxmod (i + 2) hi
    have hcong : ((2 * x (i + 1) : ℕ) : ZMod p) = ((x i + x (i + 2) : ℕ) : ZMod p) := by
      push_cast
      rw [h0, h1, h2]
      push_cast
      ring
    have hmod' := (ZMod.natCast_eq_natCast_iff' _ _ p).mp hcong
    have b0 := hxbd i (by omega)
    have b1 := hxbd (i + 1) (by omega)
    have b2 := hxbd (i + 2) hi
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod'
    exact hmod'
  rcases lt_or_gt_of_ne hx01 with hlt | hgt
  · refine ⟨x 0, x 1 - x 0, by omega, fun i hi => ?_⟩
    suffices hform : ∀ j, j < k → x j = x 0 + j * (x 1 - x 0) by
      rw [← hform i hi]; exact hxS i hi
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      match j with
      | 0 => simp
      | 1 => omega
      | m + 2 =>
        have hm0 := ih m (by omega) (by omega)
        have hm1 := ih (m + 1) (by omega) (by omega)
        have hm := hmid m hj
        have : (m + 2) * (x 1 - x 0) = m * (x 1 - x 0) + 2 * (x 1 - x 0) := by ring
        have : (m + 1) * (x 1 - x 0) = m * (x 1 - x 0) + (x 1 - x 0) := by ring
        omega
  · refine ⟨x (k - 1), x 0 - x 1, by omega, fun i hi => ?_⟩
    suffices hform : ∀ j, j < k → x j + j * (x 0 - x 1) = x 0 by
      have h1 := hform (k - 1 - i) (by omega)
      have h2 := hform (k - 1) (by omega)
      have heq : x (k - 1) + i * (x 0 - x 1) = x (k - 1 - i) := by
        have hmul : (k - 1 - i) * (x 0 - x 1) + i * (x 0 - x 1) = (k - 1) * (x 0 - x 1) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        omega
      rw [heq]; exact hxS (k - 1 - i) (by omega)
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      match j with
      | 0 => simp
      | 1 => omega
      | m + 2 =>
        have hm0 := ih m (by omega) (by omega)
        have hm1 := ih (m + 1) (by omega) (by omega)
        have hm := hmid m hj
        have : (m + 2) * (x 0 - x 1) = m * (x 0 - x 1) + 2 * (x 0 - x 1) := by ring
        have : (m + 1) * (x 0 - x 1) = m * (x 0 - x 1) + (x 0 - x 1) := by ring
        omega

lemma embed_card_eq {N p : ℕ} (hp : 2 * N < p) {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N) :
    (S.image (Nat.cast : ℕ → ZMod p)).card = S.card := by
  refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
  have hxN : x < p := lt_of_le_of_lt (Finset.mem_Icc.mp (hS hx)).2 (by omega)
  have hyN : y < p := lt_of_le_of_lt (Finset.mem_Icc.mp (hS hy)).2 (by omega)
  have hmod := (ZMod.natCast_eq_natCast_iff' x y p).mp hxy
  rw [Nat.mod_eq_of_lt hxN, Nat.mod_eq_of_lt hyN] at hmod
  exact hmod

lemma pow_eight_eq_abs_pow_eight (x : ℝ) : x ^ 8 = |x| ^ 8 := by
  have h : (8 : ℕ) = 2 * 4 := by norm_num
  rw [h, pow_mul, pow_mul, sq_abs]

lemma sum_four_pow_eight_le {a b c d M : ℝ}
    (ha : a ^ 8 ≤ M) (hb : b ^ 8 ≤ M) (hc : c ^ 8 ≤ M) (hd : d ^ 8 ≤ M) :
    (a + b + c + d) ^ 8 ≤ 4 ^ 8 * M := by
  set m : ℝ := max (max |a| |b|) (max |c| |d|) with hm_def
  have habs : |a + b + c + d| ≤ 4 * m := by
    have h1 := abs_add_le (a + b + c) d
    have h2 := abs_add_le (a + b) c
    have h3 := abs_add_le a b
    have ha' : |a| ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
    have hb' : |b| ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
    have hc' : |c| ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
    have hd' : |d| ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  have hm8 : m ^ 8 ≤ M := by
    rcases max_choice (max |a| |b|) (max |c| |d|) with hL | hR
    · rcases max_choice |a| |b| with ha' | hb'
      · rw [hm_def, hL, ha', ← pow_eight_eq_abs_pow_eight]; exact ha
      · rw [hm_def, hL, hb', ← pow_eight_eq_abs_pow_eight]; exact hb
    · rcases max_choice |c| |d| with hc' | hd'
      · rw [hm_def, hR, hc', ← pow_eight_eq_abs_pow_eight]; exact hc
      · rw [hm_def, hR, hd', ← pow_eight_eq_abs_pow_eight]; exact hd
  calc (a + b + c + d) ^ 8
      = |a + b + c + d| ^ 8 := pow_eight_eq_abs_pow_eight _
    _ ≤ (4 * m) ^ 8 := pow_le_pow_left₀ (abs_nonneg _) habs 8
    _ = 4 ^ 8 * m ^ 8 := by ring
    _ ≤ 4 ^ 8 * M := mul_le_mul_of_nonneg_left hm8 (by positivity)

lemma zmod_natCast_ne (p a b : ℕ) (ha : a < p) (hb : b < p) (hne : a ≠ b) :
    (a : ZMod p) ≠ (b : ZMod p) := by
  intro h
  have hmod := (ZMod.natCast_eq_natCast_iff' a b p).mp h
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
  exact hne hmod

lemma gowers_u3_lower_bound
    (hvn : ∀ (p : ℕ) [Fact p.Prime],
      ∀ (c₀ c₁ c₂ c₃ : ZMod p),
        c₀ ≠ c₁ → c₀ ≠ c₂ → c₀ ≠ c₃ → c₁ ≠ c₂ → c₁ ≠ c₃ → c₂ ≠ c₃ →
      ∀ (f₀ f₁ f₂ f₃ : ZMod p → ℝ),
        (∀ x, |f₀ x| ≤ 1) → (∀ x, |f₁ x| ≤ 1) → (∀ x, |f₂ x| ≤ 1) →
        (∑ x : ZMod p, ∑ d : ZMod p,
          f₀ (x + c₀ * d) * f₁ (x + c₁ * d) * f₂ (x + c₂ * d) * f₃ (x + c₃ * d)) ^ 8 ≤
        (p : ℝ) ^ 12 * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          f₃ x * f₃ (x + h₁) * f₃ (x + h₂) * f₃ (x + h₁ + h₂) *
          f₃ (x + h₃) * f₃ (x + h₁ + h₃) * f₃ (x + h₂ + h₃) * f₃ (x + h₁ + h₂ + h₃))
    {p : ℕ} [Fact p.Prime] (hp4 : 4 < p)
    (S : Finset (ZMod p))
    (hno : ¬ ∃ x d : ZMod p, d ≠ 0 ∧ x ∈ S ∧ x + d ∈ S ∧ x + 2 * d ∈ S ∧ x + 3 * d ∈ S)
    (hα2 : 2 ≤ (p : ℝ) * ((S.card : ℝ) / (p : ℝ)) ^ 3) :
    let α : ℝ := (S.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ S then (1 : ℝ) else 0) - α
    (p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8 ≤
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := by
  classical
  intro α f
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hS_le_p : (S.card : ℝ) ≤ (p : ℝ) := by
    have hcard : S.card ≤ p := (Finset.card_le_univ S).trans_eq (ZMod.card p)
    exact_mod_cast hcard
  have hα_nonneg : 0 ≤ α := by positivity
  have hα_le_one : α ≤ 1 := (div_le_one hp_pos).mpr hS_le_p
  let g : ZMod p → ℝ := fun x => if x ∈ S then (1 : ℝ) else 0
  have hg_bdd : ∀ x : ZMod p, |g x| ≤ 1 := by
    intro x; by_cases hx : x ∈ S <;> simp [g, hx]
  have hα_bdd : ∀ _ : ZMod p, |α| ≤ 1 := by
    intro _; rw [abs_of_nonneg hα_nonneg]; exact hα_le_one
  have hsum_g :
      ∑ x : ZMod p, ∑ d : ZMod p, g x * g (x + d) * g (x + 2 * d) * g (x + 3 * d) =
        (p : ℝ) * α := by
    have hinner : ∀ x : ZMod p,
        ∑ d : ZMod p, g x * g (x + d) * g (x + 2 * d) * g (x + 3 * d) = g x := by
      intro x
      rw [Finset.sum_eq_single (0 : ZMod p)]
      · by_cases hx : x ∈ S <;> simp [g, hx]
      · intro d _ hd
        by_cases h0 : x ∈ S
        · by_cases h1 : x + d ∈ S
          · by_cases h2' : x + 2 * d ∈ S
            · by_cases h3 : x + 3 * d ∈ S
              · exact (hno ⟨x, d, hd, h0, h1, h2', h3⟩).elim
              · simp [g, h3]
            · simp [g, h2']
          · simp [g, h1]
        · simp [g, h0]
      · intro h0; exact (h0 (Finset.mem_univ 0)).elim
    simp_rw [hinner]
    have hsg : ∑ x : ZMod p, g x = (S.card : ℝ) := by simp [g]
    rw [hsg]; dsimp only [α]; field_simp
  have hsum_α : ∑ _x : ZMod p, ∑ _d : ZMod p, (α * α * α * α) = (p : ℝ) ^ 2 * α ^ 4 := by
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring
  let T₀ : ℝ := ∑ x : ZMod p, ∑ d : ZMod p,
    g (x + 1 * d) * g (x + 2 * d) * g (x + 3 * d) * f (x + 0 * d)
  let T₁ : ℝ := ∑ x : ZMod p, ∑ d : ZMod p,
    α * g (x + 2 * d) * g (x + 3 * d) * f (x + 1 * d)
  let T₂ : ℝ := ∑ x : ZMod p, ∑ d : ZMod p,
    α * α * g (x + 3 * d) * f (x + 2 * d)
  let T₃ : ℝ := ∑ x : ZMod p, ∑ d : ZMod p,
    α * α * α * f (x + 3 * d)
  have htele : (p : ℝ) * α - (p : ℝ) ^ 2 * α ^ 4 = T₀ + T₁ + T₂ + T₃ := by
    rw [← hsum_g, ← hsum_α]
    simp only [T₀, T₁, T₂, T₃, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
    simp only [f, g, zero_mul, add_zero, one_mul]; ring
  have h01 : (0 : ZMod p) ≠ 1 := by
    simpa using zmod_natCast_ne p 0 1 (by omega) (by omega) (by decide)
  have h02 : (0 : ZMod p) ≠ 2 := by
    simpa using zmod_natCast_ne p 0 2 (by omega) (by omega) (by decide)
  have h03 : (0 : ZMod p) ≠ 3 := by
    simpa using zmod_natCast_ne p 0 3 (by omega) (by omega) (by decide)
  have h12 : (1 : ZMod p) ≠ 2 := by
    simpa using zmod_natCast_ne p 1 2 (by omega) (by omega) (by decide)
  have h13 : (1 : ZMod p) ≠ 3 := by
    simpa using zmod_natCast_ne p 1 3 (by omega) (by omega) (by decide)
  have h23 : (2 : ZMod p) ≠ 3 := by
    simpa using zmod_natCast_ne p 2 3 (by omega) (by omega) (by decide)
  set U : ℝ :=
    ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
      f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
      f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)
  have hT₀ : T₀ ^ 8 ≤ (p : ℝ) ^ 12 * U :=
    hvn p 1 2 3 0 h12 h13 h01.symm h23 h02.symm h03.symm g g g f hg_bdd hg_bdd hg_bdd
  have hT₁ : T₁ ^ 8 ≤ (p : ℝ) ^ 12 * U :=
    hvn p 0 2 3 1 h02 h03 h01 h23 h12.symm h13.symm (fun _ => α) g g f hα_bdd hg_bdd hg_bdd
  have hT₂ : T₂ ^ 8 ≤ (p : ℝ) ^ 12 * U :=
    hvn p 0 1 3 2 h01 h03 h02 h13 h12 h23.symm (fun _ => α) (fun _ => α) g f hα_bdd hα_bdd hg_bdd
  have hT₃ : T₃ ^ 8 ≤ (p : ℝ) ^ 12 * U :=
    hvn p 0 1 2 3 h01 h02 h03 h12 h13 h23 (fun _ => α) (fun _ => α) (fun _ => α) f
      hα_bdd hα_bdd hα_bdd
  have hsum8 : ((p : ℝ) * α - (p : ℝ) ^ 2 * α ^ 4) ^ 8 ≤ 4 ^ 8 * ((p : ℝ) ^ 12 * U) := by
    rw [htele]; exact sum_four_pow_eight_le hT₀ hT₁ hT₂ hT₃
  have hgap : (p : ℝ) ^ 2 * α ^ 4 / 2 ≤ (p : ℝ) ^ 2 * α ^ 4 - (p : ℝ) * α := by
    have hmul : 2 * ((p : ℝ) * α) ≤ (p : ℝ) ^ 2 * α ^ 4 := by
      have := mul_le_mul_of_nonneg_left hα2 (mul_nonneg hp_pos.le hα_nonneg)
      nlinarith
    linarith
  have hpow8 : ((p : ℝ) ^ 2 * α ^ 4 / 2) ^ 8 ≤ ((p : ℝ) * α - (p : ℝ) ^ 2 * α ^ 4) ^ 8 := by
    have hneg : ((p : ℝ) * α - (p : ℝ) ^ 2 * α ^ 4) ^ 8 =
        ((p : ℝ) ^ 2 * α ^ 4 - (p : ℝ) * α) ^ 8 := by ring
    rw [hneg]
    exact pow_le_pow_left₀ (by positivity) hgap 8
  have hcomb : ((p : ℝ) ^ 2 * α ^ 4 / 2) ^ 8 ≤ 4 ^ 8 * ((p : ℝ) ^ 12 * U) :=
    hpow8.trans hsum8
  have hp12 : (0 : ℝ) < (p : ℝ) ^ 12 := by positivity
  have h48 : (0 : ℝ) < (4 : ℝ) ^ 8 := by positivity
  have hfinal : (4 : ℝ) ^ 8 * (p : ℝ) ^ 12 * ((p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8) ≤
      (4 : ℝ) ^ 8 * (p : ℝ) ^ 12 * U := by
    calc (4 : ℝ) ^ 8 * (p : ℝ) ^ 12 * ((p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8)
        = ((p : ℝ) ^ 2 * α ^ 4 / 2) ^ 8 := by ring
      _ ≤ 4 ^ 8 * ((p : ℝ) ^ 12 * U) := hcomb
      _ = (4 : ℝ) ^ 8 * (p : ℝ) ^ 12 * U := by ring
  exact le_of_mul_le_mul_left hfinal (mul_pos h48 hp12)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1.H1 := by
  intro hvn hinv
  obtain ⟨C, c, D, hC, hc, hD2, hP⟩ := hinv
  let ε : ℝ := 1 / (D : ℝ)
  have hε0 : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε < 1 := by
    dsimp [ε]
    rw [div_lt_one (by exact_mod_cast (by omega : 0 < D))]
    exact_mod_cast (by omega : 1 < D)
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp hP
  have hlog : Tendsto (fun N : ℕ => Real.log ((2 * N : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => by change n ≤ 2 * n; omega) tendsto_id))
  have hpow : Tendsto (fun N : ℕ => Real.log ((2 * N : ℕ) : ℝ) ^ (1 - ε)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 1 - ε)).comp hlog
  have hev : ∀ᶠ N : ℕ in atTop,
      (r 4 N : ℝ) ≤ (4 * C) * (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ ε) := by
    filter_upwards [eventually_ge_atTop (max 4 P₀),
      hlog.eventually_ge_atTop (max 2 (2 * Real.log (2 / C ^ 3) + 2)),
      hpow.eventually_ge_atTop (6 * c)] with N hN hlog_big hpow_big
    by_contra hgt
    push Not at hgt
    obtain ⟨S₀, hS₀sub, hS₀free, hS₀card⟩ := extremizer (by decide : 1 < 4) N
    have hno4 : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a + i * d ∈ S₀ :=
      no_positive_step (by decide : 1 < 4) hS₀free
    obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
    haveI : Fact p.Prime := ⟨hp⟩
    let E : Finset (ZMod p) := S₀.image (Nat.cast : ℕ → ZMod p)
    have hEcard : E.card = r 4 N := by rw [embed_card_eq hlo hS₀sub, hS₀card]
    have hno_mod : ¬ ∃ x d : ZMod p, d ≠ 0 ∧ x ∈ E ∧ x + d ∈ E ∧ x + 2 * d ∈ E ∧ x + 3 * d ∈ E := by
      rintro ⟨x, d, hd, h0, h1, h2, h3⟩
      apply hno4
      refine lift_zmod_ap (by decide : 2 ≤ 4) hlo hS₀sub ⟨x, d, hd, fun i hi => ?_⟩
      interval_cases i
      · simpa only [Nat.cast_zero, zero_mul, add_zero] using h0
      · simpa only [Nat.cast_one, one_mul] using h1
      · simpa only [Nat.cast_ofNat] using h2
      · simpa only [Nat.cast_ofNat] using h3
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlogN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    have hlogN_le_p : Real.log (N : ℝ) ≤ Real.log (p : ℝ) :=
      Real.log_le_log hN_pos (by exact_mod_cast (by omega : N ≤ p))
    have hrpow_mono : Real.log (N : ℝ) ^ ε ≤ Real.log (p : ℝ) ^ ε :=
      Real.rpow_le_rpow hlogN0 hlogN_le_p hε0.le
    have hE_dense : C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) < (E.card : ℝ) := by
      rw [hEcard]
      have hp4 : (p : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast (by omega : p ≤ 4 * N)
      have hexp_le : Real.exp (-c * Real.log (p : ℝ) ^ ε) ≤ Real.exp (-c * Real.log (N : ℝ) ^ ε) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have h1 : C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) ≤
          (4 * C) * (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ ε) := by
        calc C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε)
            ≤ C * (4 * (N : ℝ)) * Real.exp (-c * Real.log (N : ℝ) ^ ε) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hp4 hC.le) hexp_le (Real.exp_pos _).le (by positivity)
          _ = (4 * C) * (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ ε) := by ring
      exact lt_of_le_of_lt h1 hgt
    have h2Np : Real.log ((2 * N : ℕ) : ℝ) ≤ Real.log (p : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * N)) (by exact_mod_cast hlo.le)
    have hlogp_big : max 2 (2 * Real.log (2 / C ^ 3) + 2) ≤ Real.log (p : ℝ) := hlog_big.trans h2Np
    have hlogp2 : 2 ≤ Real.log (p : ℝ) := (le_max_left _ _).trans hlogp_big
    have hlogp_pos : 0 < Real.log (p : ℝ) := by linarith
    have hpowp_big : 6 * c ≤ Real.log (p : ℝ) ^ (1 - ε) :=
      hpow_big.trans (Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * N))) h2Np (by linarith))
    have hsplit : Real.log (p : ℝ) = Real.log (p : ℝ) ^ ε * Real.log (p : ℝ) ^ (1 - ε) := by
      rw [← Real.rpow_add hlogp_pos, add_sub_cancel, Real.rpow_one]
    have hce : 3 * c * Real.log (p : ℝ) ^ ε ≤ Real.log (p : ℝ) / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hpowp_big (Real.rpow_nonneg hlogp_pos.le ε)
      rw [← hsplit] at h1
      have hcomm : Real.log (p : ℝ) ^ ε * (6 * c) = 2 * (3 * c * Real.log (p : ℝ) ^ ε) := by ring
      rw [hcomm] at h1; linarith
    have hlog_tail : Real.log (2 / C ^ 3) ≤ Real.log (p : ℝ) / 2 := by
      have := (le_max_right (2 : ℝ) _).trans hlogp_big; linarith
    have hα_lb : C * Real.exp (-c * Real.log (p : ℝ) ^ ε) ≤ (E.card : ℝ) / (p : ℝ) := by
      rw [le_div_iff₀ hp_pos]
      calc C * Real.exp (-c * Real.log (p : ℝ) ^ ε) * (p : ℝ)
          = C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) := by ring
        _ ≤ (E.card : ℝ) := hE_dense.le
    have hα2 : 2 ≤ (p : ℝ) * ((E.card : ℝ) / (p : ℝ)) ^ 3 := by
      have hcube := pow_le_pow_left₀ (by positivity) hα_lb 3
      have hmul := mul_le_mul_of_nonneg_left hcube hp_pos.le
      refine le_trans ?_ hmul
      rw [mul_pow, ← Real.exp_nat_mul]
      have hexp_ge : 2 / C ^ 3 ≤ (p : ℝ) * Real.exp (-3 * c * Real.log (p : ℝ) ^ ε) := by
        have hlog_ineq : Real.log (2 / C ^ 3) ≤ Real.log (p : ℝ) + (-3 * c * Real.log (p : ℝ) ^ ε) := by linarith
        have he := Real.exp_le_exp.mpr hlog_ineq
        rw [Real.exp_log (by positivity), Real.exp_add, Real.exp_log hp_pos] at he
        exact he
      have hrew : ((3 : ℕ) : ℝ) * (-c * Real.log (p : ℝ) ^ ε) = -3 * c * Real.log (p : ℝ) ^ ε := by push_cast; ring
      rw [hrew]
      have h1 := mul_le_mul_of_nonneg_right hexp_ge (pow_pos hC 3).le
      rw [div_mul_cancel₀ _ (pow_pos hC 3).ne'] at h1
      linarith
    have hu3 := gowers_u3_lower_bound hvn (by omega : 4 < p) E hno_mod hα2
    have hp_ge_P₀ : P₀ ≤ p := le_trans (le_max_right 4 P₀) (by omega)
    obtain ⟨a, d, hd, hAP⟩ := hP₀ p hp_ge_P₀ E hE_dense hu3
    exact hno_mod ⟨a, d, hd, by simpa using hAP 0 (by decide), by simpa using hAP 1 (by decide),
      by simpa using hAP 2 (by decide), by simpa using hAP 3 (by decide)⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  let N₁ : ℕ := max N₀ 2
  let C' : ℝ := max (4 * C) (Real.exp (c * Real.log (N₁ : ℝ) ^ ε))
  have hC' : 0 < C' := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C', c, D, hC', hc, by omega, fun N hN => ?_⟩
  by_cases hbig : N₀ ≤ N
  · exact (hN₀ N hbig).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg N)) (Real.exp_pos _).le)
  · have hNle : N ≤ N₁ := by omega
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlog_mono : Real.log (N : ℝ) ≤ Real.log (N₁ : ℝ) :=
      Real.log_le_log hNpos (by exact_mod_cast hNle)
    have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    have hrpow_mono : Real.log (N : ℝ) ^ ε ≤ Real.log (N₁ : ℝ) ^ ε :=
      Real.rpow_le_rpow hlog0 hlog_mono hε0.le
    have hr_le : (r 4 N : ℝ) ≤ (N : ℝ) := by
      obtain ⟨S, hS, _, hcard⟩ := extremizer (by decide : 1 < 4) N
      rw [← hcard]; exact_mod_cast (Finset.card_mono hS).trans_eq (Nat.card_Icc 1 N)
    have hexp_ge : 1 ≤ C' * Real.exp (-c * Real.log (N : ℝ) ^ ε) := by
      have h1 : Real.exp (c * Real.log (N : ℝ) ^ ε) ≤ C' :=
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrpow_mono hc.le)).trans (le_max_right _ _)
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-c * Real.log (N : ℝ) ^ ε)).le
      have h3 : Real.exp (c * Real.log (N : ℝ) ^ ε) * Real.exp (-c * Real.log (N : ℝ) ^ ε) = 1 := by
        rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
      linarith
    calc (r 4 N : ℝ) ≤ (N : ℝ) := hr_le
      _ = (N : ℝ) * 1 := (mul_one _).symm
      _ ≤ (N : ℝ) * (C' * Real.exp (-c * Real.log (N : ℝ) ^ ε)) :=
          mul_le_mul_of_nonneg_left hexp_ge (Nat.cast_nonneg N)
      _ = C' * (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ ε) := by ring

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H1_R1

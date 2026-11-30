import OMAReductions.R_Erdos156_erdos_156_R1
import Mathlib

-- Step Erdos156.erdos_156.R1.H1: hypothesis H1 of reduction Erdos156.erdos_156.R1
-- Credit: @shenxicao
-- The set A given by the hypothesis is a maximal Sidon set in [1, N]: it is Sidon, and each x not in A
-- is blocked by x + a = b + c or 2 x = a + b, either of which breaks the Sidon property of A u {x}.
-- So minMaximalSidonSet N <= |A| <= C N^(1/3) (cube roots of |A|^3 <= C^3 N), which is the O-bound.

open Filter Asymptotics

lemma OMA.sidon_of_weak156 (B : Finset ℕ)
    (h : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a + b = c + d → a = c ∨ a = d) :
    IsSidon (B : Set ℕ) := by
  intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ e
  rcases h i₁ hi₁ i₂ hi₂ j₁ hj₁ j₂ hj₂ e with h1 | h1
  · left; exact ⟨h1, by omega⟩
  · right; exact ⟨h1, by omega⟩

theorem OMA.solution : OMA.R_Erdos156_erdos_156_R1.H1 := by
  rintro ⟨C, N₀, hC, hN⟩
  apply IsBigO.of_bound (C : ℝ)
  rw [eventually_atTop]
  refine ⟨N₀, fun N hN0 => ?_⟩
  obtain ⟨A, hsub, hcard, hweak, hblock⟩ := hN N hN0
  have hmax : Set.IsMaximalSidonSetIn (A : Set ℕ) N := by
    refine ⟨fun x hx => ?_, OMA.sidon_of_weak156 A hweak, fun x hx hxA => ?_⟩
    · have := hsub (Finset.mem_coe.mp hx)
      rw [Finset.mem_Icc] at this; exact Set.mem_Icc.mpr this
    · intro hs
      have hx' : x ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr (Set.mem_Icc.mp hx)
      rcases hblock x hx' hxA with ⟨a, ha, b, hb, c, hc, e⟩ | ⟨a, ha, b, hb, e⟩
      · rcases hs x (Or.inr rfl) b (Or.inl hb) a (Or.inl ha) c (Or.inl hc) e with h | h
        · exact hxA (h.1 ▸ hb)
        · exact hxA (h.1 ▸ hc)
      · rcases hs x (Or.inr rfl) a (Or.inl ha) x (Or.inr rfl) b (Or.inl hb) (by omega) with h | h
        · exact hxA (h.1 ▸ ha)
        · exact hxA (h.1 ▸ hb)
  have hle : Erdos156.minMaximalSidonSet N ≤ A.card := by
    classical
    unfold Erdos156.minMaximalSidonSet
    apply Nat.sInf_le
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨A, ⟨hsub, hmax⟩, rfl⟩
  have hA : (A.card : ℝ) ≤ C * (N : ℝ) ^ (1 / 3 : ℝ) := by
    have h3 : ((A.card : ℝ)) ^ (3 : ℕ) ≤ (C : ℝ) ^ (3 : ℕ) * N := by exact_mod_cast hcard
    have hcube : (C * (N : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = (C : ℝ) ^ (3 : ℕ) * N := by
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 3 : ℝ)), ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    rw [← hcube] at h3
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h3
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  calc (Erdos156.minMaximalSidonSet N : ℝ) ≤ A.card := by exact_mod_cast hle
    _ ≤ C * (N : ℝ) ^ (1 / 3 : ℝ) := hA

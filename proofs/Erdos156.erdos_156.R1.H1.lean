import OMAReductions.R_Erdos156_erdos_156_R1
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos156_erdos_156_R1.H1 := by
  intro h
  obtain ⟨C, N₀, hC, hN⟩ := h
  rw [isBigO_iff]
  refine ⟨C, ?_⟩
  rw [eventually_atTop]
  refine ⟨N₀, fun N hN0 => ?_⟩
  obtain ⟨A, hAsub, hcard, hsid, hblock⟩ := hN N hN0
  classical
  have hmax : Set.IsMaximalSidonSetIn (A : Set ℕ) N := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      have := hAsub hx
      simpa [Finset.mem_Icc, Set.mem_Icc] using this
    · intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ heq
      rcases hsid i₁ hi₁ i₂ hi₂ j₁ hj₁ j₂ hj₂ heq with h1 | h1
      · left; constructor <;> omega
      · right; constructor <;> omega
    · intro x hx hxA hS
      have hxN : x ∈ Finset.Icc 1 N := by simpa [Finset.mem_Icc, Set.mem_Icc] using hx
      have hxA' : x ∉ A := by simpa using hxA
      rcases hblock x hxN hxA' with ⟨a, ha, b, hb, c, hc, habc⟩ | ⟨a, ha, b, hb, hab⟩
      · have := hS x (show x ∈ (A : Set ℕ) ∪ {x} by simp) b (show b ∈ (A : Set ℕ) ∪ {x} by simp [hb])
          a (show a ∈ (A : Set ℕ) ∪ {x} by simp [ha]) c (show c ∈ (A : Set ℕ) ∪ {x} by simp [hc]) habc
        rcases this with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hxA' (h1 ▸ hb)
        · exact hxA' (h1 ▸ hc)
      · have := hS x (show x ∈ (A : Set ℕ) ∪ {x} by simp) a (show a ∈ (A : Set ℕ) ∪ {x} by simp [ha])
          x (show x ∈ (A : Set ℕ) ∪ {x} by simp) b (show b ∈ (A : Set ℕ) ∪ {x} by simp [hb])
          (by omega)
        rcases this with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hxA' (h1 ▸ ha)
        · exact hxA' (h1 ▸ hb)
  have hle : Erdos156.minMaximalSidonSet N ≤ A.card := by
    unfold Erdos156.minMaximalSidonSet
    apply Nat.sInf_le
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_powerset]
    exact ⟨A, ⟨hAsub, hmax⟩, rfl⟩
  have hN3 : ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = N := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hpos : (0 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hpos]
  have hA3 : ((A.card : ℝ)) ^ 3 ≤ ((C : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := by
    rw [mul_pow, hN3]
    exact_mod_cast hcard
  have hA : (A.card : ℝ) ≤ (C : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) :=
    le_of_pow_le_pow_left₀ three_ne_zero (by positivity) hA3
  calc (Erdos156.minMaximalSidonSet N : ℝ) ≤ A.card := by exact_mod_cast hle
    _ ≤ _ := hA

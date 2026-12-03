import OMAReductions.R_Erdos1210_erdos_1210_R1

-- Credit: @Oceanswave
/-! Reflection `b = n - a`, `b = 1` splitting, and `ℚ ↪ ℝ` transport bridge
(`Erdos1210.erdos_1210.R1.H1`). -/

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos1210_erdos_1210_R1.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨(C : ℝ) + 1, fun n A hA_rng hA_cop => ?_⟩
  let B_all : Finset ℕ := A.image (fun a => n - a)
  let B : Finset ℕ := B_all.erase 1
  have hB_rng : ∀ b ∈ B, 2 ≤ b ∧ b < n := by
    intro b hb
    obtain ⟨hb1, hb_all⟩ := Finset.mem_erase.mp hb
    obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hb_all
    have ha := hA_rng a haA
    omega
  have hB_cop : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → (n - x).Coprime (n - y) := by
    intro x hx y hy hxy
    obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hx)
    obtain ⟨b, hbA, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hy)
    have ha := hA_rng a haA
    have hb := hA_rng b hbA
    rw [show n - (n - a) = a by omega, show n - (n - b) = b by omega]
    exact hA_cop a haA b hbA fun hab => hxy (congrArg (fun t => n - t) hab)
  have hq : ∑ b ∈ B, (1 : ℚ) / (b : ℚ) ≤
      (∑ p ∈ (range n).filter Nat.Prime, (1 : ℚ) / (p : ℚ)) + (C : ℚ) :=
    hC n B hB_rng hB_cop
  have hq_all : ∑ b ∈ B_all, (1 : ℚ) / (b : ℚ) ≤
      (∑ p ∈ (range n).filter Nat.Prime, (1 : ℚ) / (p : ℚ)) + (C : ℚ) + 1 := by
    by_cases h1 : (1 : ℕ) ∈ B_all
    · have hsplit : ∑ b ∈ B_all, (1 : ℚ) / (b : ℚ) =
          (1 : ℚ) / ((1 : ℕ) : ℚ) + ∑ b ∈ B, (1 : ℚ) / (b : ℚ) :=
        (Finset.add_sum_erase B_all (fun b => (1 : ℚ) / (b : ℚ)) h1).symm
      rw [hsplit]
      norm_num at *
      linarith
    · have hBeq : B = B_all := Finset.erase_eq_of_notMem h1
      rw [← hBeq]
      linarith
  have hsum_eq : ∑ a ∈ A, (1 : ℝ) / ((n : ℝ) - (a : ℝ)) =
      ((∑ b ∈ B_all, (1 : ℚ) / (b : ℚ) : ℚ) : ℝ) := by
    have hinj : Set.InjOn (fun a => n - a) (A : Set ℕ) := by
      intro a ha b hb hab
      dsimp only at hab
      have ha' := hA_rng a (Finset.mem_coe.mp ha)
      have hb' := hA_rng b (Finset.mem_coe.mp hb)
      omega
    rw [Rat.cast_sum, Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' := hA_rng a ha
    rw [Rat.cast_div, Rat.cast_one, Rat.cast_natCast, Nat.cast_sub ha'.2.le]
  have hfilt_prime : (range n).filter Prime = (range n).filter Nat.Prime := by
    ext p
    simp [Nat.prime_iff]
  have hrhs_eq : (∑ p ∈ (range n).filter Prime, (1 : ℝ) / (p : ℝ)) + ((C : ℝ) + 1) =
      (((∑ p ∈ (range n).filter Nat.Prime, (1 : ℚ) / (p : ℚ)) + (C : ℚ) + 1 : ℚ) : ℝ) := by
    rw [hfilt_prime]
    simp [Rat.cast_add, Rat.cast_sum, Rat.cast_natCast, add_assoc]
  rw [hsum_eq, hrhs_eq]
  exact_mod_cast hq_all

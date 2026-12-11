import OMAStatements.S_mo_445772
import Mathlib

namespace OMA.P_mo_445772

open OMA.S_mo_445772

noncomputable section

/-! ### Section 1: Finite-band matrices `gl̄_∞`, matrix multiplication, and Lie structure -/

lemma isFiniteBand_zero : IsFiniteBand (0 : ℤ → ℤ → ℂ) :=
  ⟨0, fun _ _ _ => rfl⟩

lemma isFiniteBand_add {M N : ℤ → ℤ → ℂ} (hM : IsFiniteBand M) (hN : IsFiniteBand N) :
    IsFiniteBand (M + N) := by
  obtain ⟨B₁, hB₁⟩ := hM
  obtain ⟨B₂, hB₂⟩ := hN
  refine ⟨max B₁ B₂, fun i j hij => ?_⟩
  have h1 : (B₁ : ℤ) < |i - j| := lt_of_le_of_lt (by exact_mod_cast le_max_left B₁ B₂) hij
  have h2 : (B₂ : ℤ) < |i - j| := lt_of_le_of_lt (by exact_mod_cast le_max_right B₁ B₂) hij
  simp [Pi.add_apply, hB₁ i j h1, hB₂ i j h2]

lemma isFiniteBand_smul (a : ℂ) {M : ℤ → ℤ → ℂ} (hM : IsFiniteBand M) :
    IsFiniteBand (a • M) := by
  obtain ⟨B, hB⟩ := hM
  exact ⟨B, fun i j hij => by simp [Pi.smul_apply, hB i j hij]⟩

lemma isFiniteBand_diagMat (d : ℤ → ℂ) : IsFiniteBand (diagMat d) := by
  refine ⟨0, fun i j hij => ?_⟩
  have hne : i ≠ j := by
    intro h; subst h; simp at hij
  simp [diagMat, hne]

lemma isFiniteBand_matUnit (a b : ℤ) : IsFiniteBand (matUnit a b) := by
  refine ⟨(a - b).natAbs, fun i j hij => ?_⟩
  have hne : ¬ (i = a ∧ j = b) := by
    rintro ⟨rfl, rfl⟩
    have : ((i - j).natAbs : ℤ) = |i - j| := Int.natCast_natAbs (i - j)
    omega
  simp [matUnit, hne]

lemma isFiniteBand_mono {M : ℤ → ℤ → ℂ} {B₁ B₂ : ℕ} (h : B₁ ≤ B₂)
    (hM : ∀ i j : ℤ, (B₁ : ℤ) < |i - j| → M i j = 0) :
    ∀ i j : ℤ, (B₂ : ℤ) < |i - j| → M i j = 0 :=
  fun i j hij => hM i j (lt_of_le_of_lt (by exact_mod_cast h) hij)

lemma matMul_eq_sum_of_left_band {M N : ℤ → ℤ → ℂ} {B : ℕ}
    (hM : ∀ i j : ℤ, (B : ℤ) < |i - j| → M i j = 0) (i j : ℤ) :
    matMul M N i j = ∑ k ∈ Finset.Icc (i - B) (i + B), M i k * N k j := by
  unfold matMul
  refine tsum_eq_sum fun k hk => ?_
  simp only [Finset.mem_Icc, not_and_or, not_le] at hk
  have hgt : (B : ℤ) < |i - k| := by
    rcases hk with h | h
    · rw [abs_of_pos (by omega)]; omega
    · rw [abs_of_neg (by omega)]; omega
  rw [hM i k hgt, zero_mul]

lemma matMul_eq_sum_of_right_band {M N : ℤ → ℤ → ℂ} {B : ℕ}
    (hN : ∀ i j : ℤ, (B : ℤ) < |i - j| → N i j = 0) (i j : ℤ) :
    matMul M N i j = ∑ k ∈ Finset.Icc (j - B) (j + B), M i k * N k j := by
  unfold matMul
  refine tsum_eq_sum fun k hk => ?_
  simp only [Finset.mem_Icc, not_and_or, not_le] at hk
  have hgt : (B : ℤ) < |k - j| := by
    rcases hk with h | h
    · rw [abs_of_neg (by omega)]; omega
    · rw [abs_of_pos (by omega)]; omega
  rw [hN k j hgt, mul_zero]

lemma isFiniteBand_matMul_bound {M N : ℤ → ℤ → ℂ} {B₁ B₂ : ℕ}
    (hM : ∀ i j : ℤ, (B₁ : ℤ) < |i - j| → M i j = 0)
    (hN : ∀ i j : ℤ, (B₂ : ℤ) < |i - j| → N i j = 0) :
    ∀ i j : ℤ, ((B₁ + B₂ : ℕ) : ℤ) < |i - j| → matMul M N i j = 0 := by
  intro i j hij
  rw [matMul_eq_sum_of_left_band hM i j]
  refine Finset.sum_eq_zero fun k hk => ?_
  simp only [Finset.mem_Icc] at hk
  have h1 : |i - k| ≤ (B₁ : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
  have htri : |i - j| ≤ |i - k| + |k - j| := by
    have := abs_add_le (i - k) (k - j)
    simpa [sub_add_sub_cancel] using this
  have h2 : (B₂ : ℤ) < |k - j| := by push_cast at hij; omega
  rw [hN k j h2, mul_zero]

lemma isFiniteBand_matMul {M N : ℤ → ℤ → ℂ} (hM : IsFiniteBand M) (hN : IsFiniteBand N) :
    IsFiniteBand (matMul M N) := by
  obtain ⟨B₁, hB₁⟩ := hM
  obtain ⟨B₂, hB₂⟩ := hN
  exact ⟨B₁ + B₂, isFiniteBand_matMul_bound hB₁ hB₂⟩

lemma isFiniteBand_glBarBracket {M N : ℤ → ℤ → ℂ} (hM : IsFiniteBand M) (hN : IsFiniteBand N) :
    IsFiniteBand (glBarBracket M N) := by
  have h1 := isFiniteBand_matMul hM hN
  have h2 := isFiniteBand_smul (-1 : ℂ) (isFiniteBand_matMul hN hM)
  have heq : glBarBracket M N = matMul M N + (-1 : ℂ) • matMul N M := by
    funext i j; simp [glBarBracket, sub_eq_add_neg]
  rw [heq]
  exact isFiniteBand_add h1 h2

lemma matMul_add_left {M₁ M₂ N : ℤ → ℤ → ℂ} (h₁ : IsFiniteBand M₁) (h₂ : IsFiniteBand M₂) :
    matMul (M₁ + M₂) N = matMul M₁ N + matMul M₂ N := by
  obtain ⟨B₁, hB₁⟩ := h₁
  obtain ⟨B₂, hB₂⟩ := h₂
  set B := max B₁ B₂
  have h1 := isFiniteBand_mono (le_max_left B₁ B₂) hB₁
  have h2 := isFiniteBand_mono (le_max_right B₁ B₂) hB₂
  have h12 : ∀ i j : ℤ, (B : ℤ) < |i - j| → (M₁ + M₂) i j = 0 :=
    fun i j hij => by simp [Pi.add_apply, h1 i j hij, h2 i j hij]
  funext i j
  simp only [Pi.add_apply, matMul_eq_sum_of_left_band h12, matMul_eq_sum_of_left_band h1,
    matMul_eq_sum_of_left_band h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma matMul_add_right {M N₁ N₂ : ℤ → ℤ → ℂ} (hM : IsFiniteBand M) :
    matMul M (N₁ + N₂) = matMul M N₁ + matMul M N₂ := by
  obtain ⟨B, hB⟩ := hM
  funext i j
  simp only [Pi.add_apply, matMul_eq_sum_of_left_band hB, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma matMul_smul_left (a : ℂ) {M N : ℤ → ℤ → ℂ} (hM : IsFiniteBand M) :
    matMul (a • M) N = a • matMul M N := by
  obtain ⟨B, hB⟩ := hM
  have ha : ∀ i j : ℤ, (B : ℤ) < |i - j| → (a • M) i j = 0 :=
    fun i j hij => by simp [Pi.smul_apply, hB i j hij]
  funext i j
  simp only [Pi.smul_apply, smul_eq_mul, matMul_eq_sum_of_left_band ha,
    matMul_eq_sum_of_left_band hB, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma matMul_smul_right (a : ℂ) {M N : ℤ → ℤ → ℂ} (hM : IsFiniteBand M) :
    matMul M (a • N) = a • matMul M N := by
  obtain ⟨B, hB⟩ := hM
  funext i j
  simp only [Pi.smul_apply, smul_eq_mul, matMul_eq_sum_of_left_band hB, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma matMul_assoc {M N P : ℤ → ℤ → ℂ}
    (hM : IsFiniteBand M) (hN : IsFiniteBand N) (hP : IsFiniteBand P) :
    matMul (matMul M N) P = matMul M (matMul N P) := by
  obtain ⟨B₁, hB₁⟩ := hM
  obtain ⟨B₂, hB₂⟩ := hN
  obtain ⟨B₃, hB₃⟩ := hP
  set B := max (max B₁ B₂) B₃
  have h1 := isFiniteBand_mono (le_trans (le_max_left B₁ B₂) (le_max_left _ B₃)) hB₁
  have h2 := isFiniteBand_mono (le_trans (le_max_right B₁ B₂) (le_max_left _ B₃)) hB₂
  have h12 := isFiniteBand_matMul_bound h1 h2
  funext i j
  rw [matMul_eq_sum_of_left_band h12 i j, matMul_eq_sum_of_left_band h1 i j]
  have hLHS : ∑ l ∈ Finset.Icc (i - (B + B : ℕ)) (i + (B + B : ℕ)), matMul M N i l * P l j =
      ∑ l ∈ Finset.Icc (i - (B + B : ℕ)) (i + (B + B : ℕ)),
        ∑ k ∈ Finset.Icc (i - B) (i + B), M i k * N k l * P l j := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [matMul_eq_sum_of_left_band h1 i l, Finset.sum_mul]
  have hRHS : ∑ k ∈ Finset.Icc (i - B) (i + B), M i k * matMul N P k j =
      ∑ k ∈ Finset.Icc (i - B) (i + B),
        ∑ l ∈ Finset.Icc (i - (B + B : ℕ)) (i + (B + B : ℕ)), M i k * N k l * P l j := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [matMul_eq_sum_of_left_band h2 k j, Finset.mul_sum]
    have hsub : Finset.Icc (k - B) (k + B) ⊆ Finset.Icc (i - (B + B : ℕ)) (i + (B + B : ℕ)) := by
      intro l hl
      simp only [Finset.mem_Icc] at hk hl ⊢
      push_cast; omega
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun l _ => by ring
    · intro l _ hl
      simp only [Finset.mem_Icc, not_and_or, not_le] at hl
      have hgt : (B : ℤ) < |k - l| := by
        rcases hl with h | h
        · rw [abs_of_pos (by omega)]; omega
        · rw [abs_of_neg (by omega)]; omega
      rw [h2 k l hgt, mul_zero, zero_mul]
  rw [hLHS, hRHS, Finset.sum_comm]

lemma isLieAlgOn_glBar : IsLieAlgOn GlBarSet glBarBracket := by
  refine ⟨isFiniteBand_zero, fun _ h₁ _ h₂ => isFiniteBand_add h₁ h₂,
    fun a _ h => isFiniteBand_smul a h, fun _ h₁ _ h₂ => isFiniteBand_glBarBracket h₁ h₂,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y₁ hy₁ y₂ hy₂
    funext i j
    have h1 := congrFun (congrFun (matMul_add_right hx (N₁ := y₁) (N₂ := y₂)) i) j
    have h2 := congrFun (congrFun (matMul_add_left hy₁ hy₂ (N := x)) i) j
    simp only [glBarBracket, Pi.add_apply] at h1 h2 ⊢
    rw [h1, h2]; ring
  · intro x₁ hx₁ x₂ hx₂ y hy
    funext i j
    have h1 := congrFun (congrFun (matMul_add_left hx₁ hx₂ (N := y)) i) j
    have h2 := congrFun (congrFun (matMul_add_right hy (N₁ := x₁) (N₂ := x₂)) i) j
    simp only [glBarBracket, Pi.add_apply] at h1 h2 ⊢
    rw [h1, h2]; ring
  · intro a x hx y hy
    funext i j
    have h1 := congrFun (congrFun (matMul_smul_left a hx (N := y)) i) j
    have h2 := congrFun (congrFun (matMul_smul_right a hy (N := x)) i) j
    simp only [glBarBracket, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
    rw [h1, h2]; ring
  · intro a x hx y hy
    funext i j
    have h1 := congrFun (congrFun (matMul_smul_right a hx (N := y)) i) j
    have h2 := congrFun (congrFun (matMul_smul_left a hy (N := x)) i) j
    simp only [glBarBracket, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
    rw [h1, h2]; ring
  · intro x _
    funext i j
    simp [glBarBracket]
  · intro x hx y hy z hz
    have hsub : ∀ (A B : ℤ → ℤ → ℂ), glBarBracket A B = matMul A B + (-1 : ℂ) • matMul B A :=
      fun A B => by funext i j; simp [glBarBracket, sub_eq_add_neg]
    have hexp : ∀ {A B C : ℤ → ℤ → ℂ}, IsFiniteBand A → IsFiniteBand B → IsFiniteBand C →
        ∀ i j, glBarBracket A (glBarBracket B C) i j =
          matMul (matMul A B) C i j - matMul (matMul A C) B i j -
          matMul (matMul B C) A i j + matMul (matMul C B) A i j := by
      intro A B C hA hB hC i j
      have hBC := isFiniteBand_matMul hB hC
      have hCB := isFiniteBand_matMul hC hB
      have hL : matMul A (glBarBracket B C) =
          matMul (matMul A B) C + (-1 : ℂ) • matMul (matMul A C) B := by
        rw [hsub B C, matMul_add_right hA, matMul_smul_right (-1) hA,
          matMul_assoc hA hB hC, matMul_assoc hA hC hB]
      have hR : matMul (glBarBracket B C) A =
          matMul (matMul B C) A + (-1 : ℂ) • matMul (matMul C B) A := by
        rw [hsub B C, matMul_add_left hBC (isFiniteBand_smul (-1) hCB),
          matMul_smul_left (-1) hCB]
      simp only [glBarBracket]
      rw [congrFun (congrFun hL i) j, congrFun (congrFun hR i) j]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    funext i j
    simp only [Pi.add_apply, Pi.zero_apply, hexp hx hy hz, hexp hy hz hx, hexp hz hx hy]
    ring

/-! ### Section 2: Kac's 2-cocycle `ψ` and Lie structure on `a_∞ = gl̄_∞ ⊕ ℂ c` -/

lemma kacSign_diff_eq_zero_of_large {i j : ℤ} {B : ℕ}
    (hij : |i - j| ≤ (B : ℤ)) (h : i ∉ Finset.Icc (-(B : ℤ)) B ∨ j ∉ Finset.Icc (-(B : ℤ)) B) :
    kacSign i - kacSign j = 0 := by
  simp only [kacSign]
  have habs := abs_le.mp hij
  simp only [Finset.mem_Icc, not_and_or, not_le] at h
  by_cases hi : i ≤ 0 <;> by_cases hj : j ≤ 0 <;> simp [hi, hj] <;> omega

lemma kacCocycle_eq_sum {M N : ℤ → ℤ → ℂ} {B : ℕ}
    (hM : ∀ i j : ℤ, (B : ℤ) < |i - j| → M i j = 0) :
    kacCocycle M N =
      ∑ i ∈ Finset.Icc (-(B : ℤ)) B, ∑ j ∈ Finset.Icc (-(B : ℤ)) B,
        (kacSign i - kacSign j) * M i j * N j i := by
  unfold kacCocycle
  rw [← Finset.sum_product']
  refine tsum_eq_sum fun p hp => ?_
  by_cases hgt : (B : ℤ) < |p.1 - p.2|
  · rw [hM p.1 p.2 hgt, mul_zero, zero_mul]
  · simp only [Finset.mem_product, not_and_or] at hp
    rw [kacSign_diff_eq_zero_of_large (not_lt.mp hgt) hp, zero_mul, zero_mul]

lemma kacCocycle_add_left {M₁ M₂ N : ℤ → ℤ → ℂ}
    (h₁ : IsFiniteBand M₁) (h₂ : IsFiniteBand M₂) :
    kacCocycle (M₁ + M₂) N = kacCocycle M₁ N + kacCocycle M₂ N := by
  obtain ⟨B₁, hB₁⟩ := h₁
  obtain ⟨B₂, hB₂⟩ := h₂
  set B := max B₁ B₂
  have h1 := isFiniteBand_mono (le_max_left B₁ B₂) hB₁
  have h2 := isFiniteBand_mono (le_max_right B₁ B₂) hB₂
  have h12 : ∀ i j : ℤ, (B : ℤ) < |i - j| → (M₁ + M₂) i j = 0 :=
    fun i j hij => by simp [Pi.add_apply, h1 i j hij, h2 i j hij]
  rw [kacCocycle_eq_sum h12, kacCocycle_eq_sum h1, kacCocycle_eq_sum h2,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by simp [Pi.add_apply]; ring

lemma kacCocycle_add_right {M N₁ N₂ : ℤ → ℤ → ℂ} (hM : IsFiniteBand M) :
    kacCocycle M (N₁ + N₂) = kacCocycle M N₁ + kacCocycle M N₂ := by
  obtain ⟨B, hB⟩ := hM
  rw [kacCocycle_eq_sum hB, kacCocycle_eq_sum hB, kacCocycle_eq_sum hB,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by simp [Pi.add_apply]; ring

lemma kacCocycle_smul_left (a : ℂ) {M N : ℤ → ℤ → ℂ} (hM : IsFiniteBand M) :
    kacCocycle (a • M) N = a * kacCocycle M N := by
  obtain ⟨B, hB⟩ := hM
  have ha : ∀ i j : ℤ, (B : ℤ) < |i - j| → (a • M) i j = 0 :=
    fun i j hij => by simp [Pi.smul_apply, hB i j hij]
  rw [kacCocycle_eq_sum ha, kacCocycle_eq_sum hB, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by simp [Pi.smul_apply]; ring

lemma kacCocycle_smul_right (a : ℂ) {M N : ℤ → ℤ → ℂ} (hM : IsFiniteBand M) :
    kacCocycle M (a • N) = a * kacCocycle M N := by
  obtain ⟨B, hB⟩ := hM
  rw [kacCocycle_eq_sum hB, kacCocycle_eq_sum hB, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by simp [Pi.smul_apply]; ring

lemma kacCocycle_self {M : ℤ → ℤ → ℂ} (hM : IsFiniteBand M) :
    kacCocycle M M = 0 := by
  obtain ⟨B, hB⟩ := hM
  set S := Finset.Icc (-(B : ℤ)) B
  have h1 : kacCocycle M M =
      ∑ i ∈ S, ∑ j ∈ S, (kacSign i - kacSign j) * M i j * M j i := kacCocycle_eq_sum hB
  have hneg : kacCocycle M M = -kacCocycle M M := by
    conv_lhs => rw [h1, Finset.sum_comm]
    conv_rhs => rw [h1, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have h2 : (2 : ℂ) * kacCocycle M M = 0 := by linear_combination hneg
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

lemma cyclic_triple_sum_zero (S : Finset ℤ) (M N P : ℤ → ℤ → ℂ) :
    (∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, (kacSign a - kacSign b) * M a c * N c b * P b a) +
    (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, (kacSign i - kacSign j) * N i k * P k j * M j i) +
    (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, (kacSign i - kacSign j) * P i k * M k j * N j i) = 0 := by
  have h2 : ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, (kacSign i - kacSign j) * N i k * P k j * M j i =
      ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, (kacSign c - kacSign a) * M a c * N c b * P b a := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
  have h3 : ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, (kacSign i - kacSign j) * P i k * M k j * N j i =
      ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, (kacSign b - kacSign c) * M a c * N c b * P b a := by
    have hswap : ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, (kacSign i - kacSign j) * P i k * M k j * N j i =
        ∑ i ∈ S, ∑ k ∈ S, ∑ j ∈ S, (kacSign i - kacSign j) * P i k * M k j * N j i :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => by ring
  rw [h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun c _ => by ring

lemma kacCocycle_matMul_eq_triple {M N P : ℤ → ℤ → ℂ} {B : ℕ}
    (hM : ∀ i j : ℤ, (B : ℤ) < |i - j| → M i j = 0)
    (hN : ∀ i j : ℤ, (B : ℤ) < |i - j| → N i j = 0) :
    kacCocycle (matMul M N) P =
      ∑ i ∈ Finset.Icc (-((3 * B : ℕ) : ℤ)) (3 * B : ℕ),
        ∑ j ∈ Finset.Icc (-((3 * B : ℕ) : ℤ)) (3 * B : ℕ),
          ∑ k ∈ Finset.Icc (-((3 * B : ℕ) : ℤ)) (3 * B : ℕ),
            (kacSign i - kacSign j) * M i k * N k j * P j i := by
  set S2 := Finset.Icc (-((B + B : ℕ) : ℤ)) (B + B : ℕ)
  set S3 := Finset.Icc (-((3 * B : ℕ) : ℤ)) (3 * B : ℕ)
  have hMN := isFiniteBand_matMul_bound hM hN
  rw [kacCocycle_eq_sum hMN]
  have hsub23 : S2 ⊆ S3 := by
    intro x hx; simp only [S2, S3, Finset.mem_Icc] at hx ⊢; push_cast at hx ⊢; omega
  have hS3 : ∀ i ∈ S3, ∑ j ∈ S2, (kacSign i - kacSign j) * matMul M N i j * P j i =
      ∑ j ∈ S3, (kacSign i - kacSign j) * matMul M N i j * P j i := by
    intro i _
    refine Finset.sum_subset hsub23 fun j _ hj => ?_
    by_cases hgt : ((B + B : ℕ) : ℤ) < |i - j|
    · rw [hMN i j hgt, mul_zero, zero_mul]
    · rw [kacSign_diff_eq_zero_of_large (not_lt.mp hgt) (Or.inr hj), zero_mul, zero_mul]
  have houter : ∑ i ∈ S2, ∑ j ∈ S2, (kacSign i - kacSign j) * matMul M N i j * P j i =
      ∑ i ∈ S3, ∑ j ∈ S3, (kacSign i - kacSign j) * matMul M N i j * P j i := by
    rw [Finset.sum_subset hsub23]
    · exact Finset.sum_congr rfl hS3
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hgt : ((B + B : ℕ) : ℤ) < |i - j|
      · rw [hMN i j hgt, mul_zero, zero_mul]
      · rw [kacSign_diff_eq_zero_of_large (not_lt.mp hgt) (Or.inl hi), zero_mul, zero_mul]
  rw [houter]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hi2 : i ∈ S2
  · rw [matMul_eq_sum_of_left_band hM i j, Finset.mul_sum, Finset.sum_mul]
    have hsubk : Finset.Icc (i - B) (i + B) ⊆ S3 := by
      intro k hk; simp only [S2, S3, Finset.mem_Icc] at hi2 hk ⊢; push_cast at hi2 ⊢; omega
    rw [← Finset.sum_subset hsubk]
    · refine Finset.sum_congr rfl fun k _ => by ring
    · intro k _ hk
      simp only [Finset.mem_Icc, not_and_or, not_le] at hk
      have hgt : (B : ℤ) < |i - k| := by
        rcases hk with h | h
        · rw [abs_of_pos (by omega)]; omega
        · rw [abs_of_neg (by omega)]; omega
      rw [hM i k hgt, mul_zero, zero_mul, zero_mul]
  · have hzeroL : (kacSign i - kacSign j) * matMul M N i j * P j i = 0 := by
      by_cases hgt : ((B + B : ℕ) : ℤ) < |i - j|
      · rw [hMN i j hgt, mul_zero, zero_mul]
      · rw [kacSign_diff_eq_zero_of_large (not_lt.mp hgt) (Or.inl hi2), zero_mul, zero_mul]
    rw [hzeroL]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hgt : ((B + B : ℕ) : ℤ) < |i - j|
    · by_cases h1 : (B : ℤ) < |i - k|
      · rw [hM i k h1, mul_zero, zero_mul, zero_mul]
      · have htri : |i - j| ≤ |i - k| + |k - j| := by
          have := abs_add_le (i - k) (k - j); simpa [sub_add_sub_cancel] using this
        have h2 : (B : ℤ) < |k - j| := by push_cast at hgt; omega
        rw [hN k j h2, mul_zero, zero_mul]
    · rw [kacSign_diff_eq_zero_of_large (not_lt.mp hgt) (Or.inl hi2), zero_mul, zero_mul, zero_mul]

lemma kacCocycle_jacobi {M N P : ℤ → ℤ → ℂ}
    (hM : IsFiniteBand M) (hN : IsFiniteBand N) (hP : IsFiniteBand P) :
    kacCocycle M (glBarBracket N P) + kacCocycle N (glBarBracket P M) +
      kacCocycle P (glBarBracket M N) = 0 := by
  obtain ⟨B₁, hB₁⟩ := hM
  obtain ⟨B₂, hB₂⟩ := hN
  obtain ⟨B₃, hB₃⟩ := hP
  set B := max (max B₁ B₂) B₃
  have h1 := isFiniteBand_mono (le_trans (le_max_left B₁ B₂) (le_max_left _ B₃)) hB₁
  have h2 := isFiniteBand_mono (le_trans (le_max_right B₁ B₂) (le_max_left _ B₃)) hB₂
  have h3 := isFiniteBand_mono (le_max_right (max B₁ B₂) B₃) hB₃
  have hantisym : ∀ {A C : ℤ → ℤ → ℂ}, IsFiniteBand A → IsFiniteBand C →
      kacCocycle A C = -kacCocycle C A := by
    intro A C hA hC
    have h0 := kacCocycle_self (isFiniteBand_add hA hC)
    rw [kacCocycle_add_left hA hC, kacCocycle_add_right hA, kacCocycle_add_right hC,
      kacCocycle_self hA, kacCocycle_self hC, zero_add, add_zero] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have h1' : IsFiniteBand M := ⟨B, h1⟩
  have h2' : IsFiniteBand N := ⟨B, h2⟩
  have h3' : IsFiniteBand P := ⟨B, h3⟩
  rw [hantisym h1' (isFiniteBand_glBarBracket h2' h3'),
    hantisym h2' (isFiniteBand_glBarBracket h3' h1'),
    hantisym h3' (isFiniteBand_glBarBracket h1' h2')]
  have hsub : ∀ {A C D : ℤ → ℤ → ℂ}, IsFiniteBand A → IsFiniteBand C →
      kacCocycle (glBarBracket A C) D = kacCocycle (matMul A C) D - kacCocycle (matMul C A) D := by
    intro A C D hA hC
    have heq : glBarBracket A C = matMul A C + (-1 : ℂ) • matMul C A := by
      funext i j; simp [glBarBracket, sub_eq_add_neg]
    rw [heq, kacCocycle_add_left (isFiniteBand_matMul hA hC)
      (isFiniteBand_smul (-1) (isFiniteBand_matMul hC hA)),
      kacCocycle_smul_left (-1) (isFiniteBand_matMul hC hA)]
    ring
  rw [hsub h2' h3', hsub h3' h1', hsub h1' h2']
  set S := Finset.Icc (-((3 * B : ℕ) : ℤ)) (3 * B : ℕ)
  rw [kacCocycle_matMul_eq_triple h2 h3, kacCocycle_matMul_eq_triple h3 h2,
    kacCocycle_matMul_eq_triple h3 h1, kacCocycle_matMul_eq_triple h1 h3,
    kacCocycle_matMul_eq_triple h1 h2, kacCocycle_matMul_eq_triple h2 h1]
  have hc1 := cyclic_triple_sum_zero S M N P
  have hc2 := cyclic_triple_sum_zero S N M P
  linear_combination -hc1 + hc2

lemma isLieAlgOn_aInf : IsLieAlgOn AInfSet aInfBracket := by
  have hgl := isLieAlgOn_glBar
  refine ⟨isFiniteBand_zero, fun _ h₁ _ h₂ => isFiniteBand_add h₁ h₂,
    fun a _ h => isFiniteBand_smul a h, fun _ h₁ _ h₂ => isFiniteBand_glBarBracket h₁ h₂,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y₁ hy₁ y₂ hy₂
    exact Prod.ext (hgl.2.2.2.2.1 x.1 hx y₁.1 hy₁ y₂.1 hy₂) (kacCocycle_add_right hx)
  · intro x₁ hx₁ x₂ hx₂ y hy
    exact Prod.ext (hgl.2.2.2.2.2.1 x₁.1 hx₁ x₂.1 hx₂ y.1 hy) (kacCocycle_add_left hx₁ hx₂)
  · intro a x hx y hy
    exact Prod.ext (hgl.2.2.2.2.2.2.1 a x.1 hx y.1 hy) (kacCocycle_smul_left a hx)
  · intro a x hx y hy
    exact Prod.ext (hgl.2.2.2.2.2.2.2.1 a x.1 hx y.1 hy) (kacCocycle_smul_right a hx)
  · intro x hx
    exact Prod.ext (hgl.2.2.2.2.2.2.2.2.1 x.1 hx) (kacCocycle_self hx)
  · intro x hx y hy z hz
    exact Prod.ext (hgl.2.2.2.2.2.2.2.2.2 x.1 hx y.1 hy z.1 hz) (kacCocycle_jacobi hx hy hz)

/-! ### Section 3: Explicit Lie isomorphism `Θ : ḡ(A_∞) ≅ a_∞` -/

/-- Matrix component of `Θ : ḡ(A_∞) → a_∞`. -/
def thetaMat (u : GBarAInf) (i j : ℤ) : ℂ :=
  if h : j - i = 0 then u.1 i - u.1 (i - 1) else u.2 ⟨j - i, h⟩ i

/-- Explicit map `Θ : ḡ(A_∞) → a_∞`. -/
def theta (u : GBarAInf) : (ℤ → ℤ → ℂ) × ℂ :=
  (thetaMat u, u.1 0)

/-- Band bound of an off-diagonal `Finsupp`. -/
def offDiagBand (x : OffDiagAInf) : ℕ :=
  x.support.sup fun k => k.1.natAbs

lemma offDiag_eq_zero_of_band_lt (x : OffDiagAInf) (k : { k : ℤ // k ≠ 0 })
    (hk : (offDiagBand x : ℤ) < |k.1|) : x k = 0 := by
  by_contra hne
  have hmem : k ∈ x.support := Finsupp.mem_support_iff.mpr hne
  have hle : k.1.natAbs ≤ offDiagBand x :=
    Finset.le_sup (f := fun k : { k : ℤ // k ≠ 0 } => k.1.natAbs) hmem
  have habs : (k.1.natAbs : ℤ) = |k.1| := Int.natCast_natAbs k.1
  omega

lemma thetaMat_band (u : GBarAInf) :
    ∀ i j : ℤ, (offDiagBand u.2 : ℤ) < |i - j| → thetaMat u i j = 0 := by
  intro i j hij
  have hne : j - i ≠ 0 := by
    intro h
    have h0 : |i - j| = 0 := by rw [abs_sub_comm, h, abs_zero]
    have hnn : (0 : ℤ) ≤ offDiagBand u.2 := Nat.cast_nonneg _
    omega
  simp only [thetaMat, hne, dite_false]
  have habs : (offDiagBand u.2 : ℤ) < |j - i| := by rwa [abs_sub_comm]
  rw [offDiag_eq_zero_of_band_lt u.2 ⟨j - i, hne⟩ habs]; rfl

lemma theta_mem (u : GBarAInf) : theta u ∈ AInfSet :=
  ⟨offDiagBand u.2, thetaMat_band u⟩

/-- Discrete antiderivative `c` on `ℤ` satisfying `c 0 = c0` and `c r - c (r - 1) = d r`. -/
def antideriv (d : ℤ → ℂ) (c0 : ℂ) (r : ℤ) : ℂ :=
  if 0 ≤ r then c0 + ∑ j ∈ Finset.Ioc 0 r, d j
  else c0 - ∑ j ∈ Finset.Ioc r 0, d j

lemma antideriv_zero (d : ℤ → ℂ) (c0 : ℂ) : antideriv d c0 0 = c0 := by
  simp [antideriv]

lemma antideriv_sub_prev (d : ℤ → ℂ) (c0 : ℂ) (r : ℤ) :
    antideriv d c0 r - antideriv d c0 (r - 1) = d r := by
  by_cases h1 : 1 ≤ r
  · have hr0 : 0 ≤ r := by omega
    have hr1 : 0 ≤ r - 1 := by omega
    simp only [antideriv, hr0, hr1, ite_true]
    have hIoc : Finset.Ioc 0 r = insert r (Finset.Ioc 0 (r - 1)) := by
      ext j; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [hIoc, Finset.sum_insert (by simp [Finset.mem_Ioc])]
    ring
  · by_cases h0 : r = 0
    · subst h0
      have hIoc : Finset.Ioc (-1 : ℤ) 0 = {0} := by
        ext j; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
      simp [antideriv, hIoc]
    · have hr0 : ¬ 0 ≤ r := by omega
      have hr1 : ¬ 0 ≤ r - 1 := by omega
      simp only [antideriv, hr0, hr1, ite_false]
      have hIoc : Finset.Ioc (r - 1) 0 = insert r (Finset.Ioc r 0) := by
        ext j; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hIoc, Finset.sum_insert (by simp [Finset.mem_Ioc])]
      ring

lemma eq_zero_of_zero_of_diff_eq_zero {g : ℤ → ℂ} (h0 : g 0 = 0)
    (hd : ∀ r : ℤ, g r - g (r - 1) = 0) : ∀ r : ℤ, g r = 0 := by
  have hstep : ∀ r : ℤ, g r = g (r - 1) := fun r => sub_eq_zero.mp (hd r)
  have hpos : ∀ n : ℕ, g (n : ℤ) = 0 := by
    intro n
    induction n with
    | zero => exact h0
    | succ k ih =>
      have := hstep ((k : ℤ) + 1)
      simp only [add_sub_cancel_right] at this
      simpa [Nat.cast_add, Nat.cast_one] using this.trans ih
  have hneg : ∀ n : ℕ, g (-(n : ℤ)) = 0 := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ k ih =>
      have := hstep (-(k : ℤ))
      have heq : (-(k : ℤ)) - 1 = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [heq] at this
      exact this.symm.trans ih
  intro r
  cases r with
  | ofNat n => exact hpos n
  | negSucc n =>
    have := hneg (n + 1)
    simpa [Int.negSucc_eq] using this

lemma antideriv_diff (h : ℤ → ℂ) (r : ℤ) :
    antideriv (fun j => h j - h (j - 1)) (h 0) r = h r := by
  have hdiff := eq_zero_of_zero_of_diff_eq_zero
    (g := fun j => antideriv (fun i => h i - h (i - 1)) (h 0) j - h j)
    (by simp [antideriv_zero])
    (fun j => by
      have := antideriv_sub_prev (fun i => h i - h (i - 1)) (h 0) j
      linear_combination this)
    r
  exact sub_eq_zero.mp hdiff

/-- Off-diagonal `Finsupp` associated to a finite-band matrix `M`. -/
def offDiagOfMat (M : ℤ → ℤ → ℂ) (hM : IsFiniteBand M) : OffDiagAInf :=
  let B := hM.choose
  let s : Finset { k : ℤ // k ≠ 0 } :=
    (Finset.Icc (-(B : ℤ)) B).attach.filterMap
      (fun p => if h : p.1 = 0 then none else some ⟨p.1, h⟩)
      (by
        intro a b c ha hb
        simp only [Option.mem_def] at ha hb
        by_cases h1 : a.1 = 0 <;> by_cases h2 : b.1 = 0 <;> simp [h1, h2] at ha hb
        subst ha
        exact Subtype.ext (congrArg Subtype.val hb).symm)
  Finsupp.onFinset s (fun k i => M i (i + k.1)) (by
    intro k hk
    have hnotgt : ¬ (B : ℤ) < |k.1| := by
      intro hgt
      apply hk
      funext i
      have habs : (B : ℤ) < |i - (i + k.1)| := by simpa [sub_add_cancel_left, abs_neg] using hgt
      exact hM.choose_spec i (i + k.1) habs
    have hle : |k.1| ≤ (B : ℤ) := not_lt.mp hnotgt
    have hmem : k.1 ∈ Finset.Icc (-(B : ℤ)) B := Finset.mem_Icc.mpr (abs_le.mp hle)
    simp only [s, Finset.mem_filterMap, Finset.mem_attach, true_and, Subtype.exists]
    refine ⟨k.1, hmem, ?_⟩
    simp [k.2])

lemma offDiagOfMat_apply (M : ℤ → ℤ → ℂ) (hM : IsFiniteBand M)
    (k : { k : ℤ // k ≠ 0 }) (i : ℤ) :
    offDiagOfMat M hM k i = M i (i + k.1) := by
  simp [offDiagOfMat]

-- Explicit inverse `Θ⁻¹ : a_∞ → ḡ(A_∞)`.
open Classical in
def thetaInv (w : (ℤ → ℤ → ℂ) × ℂ) : GBarAInf :=
  if h : IsFiniteBand w.1 then
    (antideriv (fun i => w.1 i i) w.2, offDiagOfMat w.1 h)
  else 0

lemma thetaInv_theta (u : GBarAInf) : thetaInv (theta u) = u := by
  have hmem : IsFiniteBand (theta u).1 := theta_mem u
  simp only [thetaInv, hmem, dite_true]
  refine Prod.ext ?_ ?_
  · funext r
    have hdiag : (fun i => thetaMat u i i) = fun i => u.1 i - u.1 (i - 1) := by
      funext i; simp [thetaMat]
    change antideriv (fun i => thetaMat u i i) (u.1 0) r = u.1 r
    rw [hdiag, antideriv_diff]
  · ext k i
    rw [offDiagOfMat_apply]
    change thetaMat u i (i + k.1) = u.2 k i
    have hne : (i + k.1) - i ≠ 0 := by simpa using k.2
    simp only [thetaMat, hne, dite_false]
    have hsub : (⟨(i + k.1) - i, hne⟩ : { m : ℤ // m ≠ 0 }) = k := Subtype.ext (by dsimp; omega)
    rw [hsub]

lemma theta_thetaInv {w : (ℤ → ℤ → ℂ) × ℂ} (hw : w ∈ AInfSet) : theta (thetaInv w) = w := by
  have hM : IsFiniteBand w.1 := hw
  simp only [thetaInv, hM, dite_true]
  refine Prod.ext ?_ ?_
  · funext i j
    change thetaMat (antideriv (fun r => w.1 r r) w.2, offDiagOfMat w.1 hM) i j = w.1 i j
    by_cases h : j - i = 0
    · have hij : j = i := by omega
      subst hij
      simp only [thetaMat, sub_self, dite_true]
      exact antideriv_sub_prev (fun r => w.1 r r) w.2 _
    · simp only [thetaMat, h, dite_false, offDiagOfMat_apply]
      have : i + (j - i) = j := by omega
      rw [this]
  · change antideriv (fun r => w.1 r r) w.2 0 = w.2
    exact antideriv_zero _ _

lemma theta_add (u v : GBarAInf) : theta (u + v) = theta u + theta v := by
  refine Prod.ext ?_ rfl
  funext i j
  change thetaMat (u + v) i j = thetaMat u i j + thetaMat v i j
  by_cases h : j - i = 0
  · simp only [thetaMat, h, dite_true, Prod.fst_add, Pi.add_apply]; ring
  · simp only [thetaMat, h, dite_false, Prod.snd_add, Finsupp.add_apply, Pi.add_apply]

lemma theta_smul (a : ℂ) (u : GBarAInf) : theta (a • u) = a • theta u := by
  refine Prod.ext ?_ rfl
  funext i j
  change thetaMat (a • u) i j = a * thetaMat u i j
  by_cases h : j - i = 0
  · simp only [thetaMat, h, dite_true, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]; ring
  · simp only [thetaMat, h, dite_false, Prod.smul_snd, Finsupp.smul_apply, Pi.smul_apply,
      smul_eq_mul]

lemma theta_h_zero (h : HBarAInf) : theta (h, 0) = (cartanToDiag h, h 0) := by
  refine Prod.ext ?_ rfl
  funext i j
  by_cases hij : i = j
  · subst hij; simp [theta, thetaMat, cartanToDiag, diagMat]
  · have hne : j - i ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
    simp [theta, thetaMat, cartanToDiag, diagMat, hij, hne]

lemma theta_sumAllCoroots : theta (sumAllCoroots, 0) = (0, 1) := by
  rw [theta_h_zero]
  refine Prod.ext ?_ rfl
  funext i j
  simp [cartanToDiag, diagMat, sumAllCoroots]

lemma theta_rootVec (i : ℤ) (k : { k : ℤ // k ≠ 0 }) :
    theta (rootVec i k) = (matUnit i (i + k.1), 0) := by
  refine Prod.ext ?_ rfl
  funext a b
  change thetaMat (rootVec i k) a b = matUnit i (i + k.1) a b
  by_cases h : b - a = 0
  · have hab : a = b := by omega
    subst hab
    have hne : ¬ (a = i ∧ a = i + k.1) := by
      rintro ⟨rfl, h2⟩; exact k.2 (by omega)
    simp [thetaMat, rootVec, matUnit, hne]
  · simp only [thetaMat, h, dite_false, rootVec, Finsupp.single_apply, matUnit]
    by_cases hk : k = ⟨b - a, h⟩
    · subst hk
      simp only [ite_true, Pi.single_apply]
      by_cases ha : a = i
      · subst ha; simp
      · simp [ha]
    · have hne : ¬ (a = i ∧ b = i + k.1) := by
        rintro ⟨rfl, rfl⟩
        apply hk; exact Subtype.ext (by dsimp; omega)
      simp [hk, hne]

/-! #### Bracket preservation `Θ([u, v]_{ḡ(A_∞)}) = [Θ(u), Θ(v)]_{a_∞}` -/

lemma cartanAct_apply (h : HBarAInf) (y : OffDiagAInf) (m : { k : ℤ // k ≠ 0 }) (i : ℤ) :
    cartanAct h y m i =
      ((h i - h (i - 1)) - (h (i + m.1) - h (i + m.1 - 1))) * y m i := by
  unfold cartanAct
  rw [Finsupp.sum_apply, Finsupp.sum, Finset.sum_apply]
  by_cases hm : m ∈ y.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hkm; simp [hkm]
    · intro hnot; exact absurd hm hnot
  · have hy0 : y m = 0 := Finsupp.notMem_support_iff.mp hm
    rw [Finset.sum_eq_zero]
    · simp [hy0]
    · intro k hk
      have hkm : k ≠ m := fun h => hm (h ▸ hk)
      simp [hkm]

lemma offDiagBracket_apply (x y : OffDiagAInf) (m : { k : ℤ // k ≠ 0 }) (i : ℤ) :
    offDiagBracket x y m i =
      (∑ k ∈ x.support,
        if h : m.1 - k.1 = 0 then 0 else x k i * y ⟨m.1 - k.1, h⟩ (i + k.1)) -
      (∑ l ∈ y.support,
        if h : m.1 - l.1 = 0 then 0 else y l i * x ⟨m.1 - l.1, h⟩ (i + l.1)) := by
  unfold offDiagBracket
  rw [Finsupp.sum_apply, Finsupp.sum, Finset.sum_apply]
  have h1 : ∀ k ∈ x.support,
      (y.sum fun l b =>
        if h : k.1 + l.1 = 0 then (0 : OffDiagAInf)
        else Finsupp.single ⟨k.1 + l.1, h⟩ fun j => x k j * b (j + k.1) - b j * x k (j + l.1)) m i =
      ∑ l ∈ y.support,
        if k.1 + l.1 = m.1 then x k i * y l (i + k.1) - y l i * x k (i + l.1) else 0 := by
    intro k _
    rw [Finsupp.sum_apply, Finsupp.sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h0 : k.1 + l.1 = 0
    · simp [h0, Ne.symm m.2]
    · simp only [h0, dite_false, Finsupp.single_apply]
      by_cases heq : (⟨k.1 + l.1, h0⟩ : { r : ℤ // r ≠ 0 }) = m
      · have hval : k.1 + l.1 = m.1 := congrArg Subtype.val heq
        simp [hval]
      · have hval : k.1 + l.1 ≠ m.1 := fun h => heq (Subtype.ext h)
        simp [heq, hval]
  rw [Finset.sum_congr rfl h1]
  have hsplit : ∀ k ∈ x.support,
      (∑ l ∈ y.support,
        if k.1 + l.1 = m.1 then x k i * y l (i + k.1) - y l i * x k (i + l.1) else 0) =
      (∑ l ∈ y.support, if k.1 + l.1 = m.1 then x k i * y l (i + k.1) else 0) -
      (∑ l ∈ y.support, if k.1 + l.1 = m.1 then y l i * x k (i + l.1) else 0) := by
    intro k _
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => by split_ifs <;> ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hmk : m.1 - k.1 = 0
    · simp only [hmk, dite_true]
      refine Finset.sum_eq_zero fun l _ => ?_
      have : k.1 + l.1 ≠ m.1 := fun h => l.2 (by omega)
      simp [this]
    · simp only [hmk, dite_false]
      set l₀ : { r : ℤ // r ≠ 0 } := ⟨m.1 - k.1, hmk⟩
      by_cases hl : l₀ ∈ y.support
      · rw [Finset.sum_eq_single l₀]
        · have : k.1 + l₀.1 = m.1 := by simp [l₀]
          simp [this]
        · intro l _ hne
          have : k.1 + l.1 ≠ m.1 := fun h => hne (Subtype.ext (by simp [l₀]; omega))
          simp [this]
        · intro hnot; exact absurd hl hnot
      · have hy0 : y l₀ = 0 := Finsupp.notMem_support_iff.mp hl
        rw [Finset.sum_eq_zero]
        · simp [hy0]
        · intro l hl'
          have : k.1 + l.1 ≠ m.1 := fun h => hl (by
            have heq : l = l₀ := Subtype.ext (by simp [l₀]; omega)
            rwa [← heq])
          simp [this]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hml : m.1 - l.1 = 0
    · simp only [hml, dite_true]
      refine Finset.sum_eq_zero fun k _ => ?_
      have : k.1 + l.1 ≠ m.1 := fun h => k.2 (by omega)
      simp [this]
    · simp only [hml, dite_false]
      set k₀ : { r : ℤ // r ≠ 0 } := ⟨m.1 - l.1, hml⟩
      by_cases hk : k₀ ∈ x.support
      · rw [Finset.sum_eq_single k₀]
        · have : k₀.1 + l.1 = m.1 := by simp [k₀]
          simp [this]
        · intro k _ hne
          have : k.1 + l.1 ≠ m.1 := fun h => hne (Subtype.ext (by simp [k₀]; omega))
          simp [this]
        · intro hnot; exact absurd hk hnot
      · have hx0 : x k₀ = 0 := Finsupp.notMem_support_iff.mp hk
        rw [Finset.sum_eq_zero]
        · simp [hx0]
        · intro k hk'
          have : k.1 + l.1 ≠ m.1 := fun h => hk (by
            have heq : k = k₀ := Subtype.ext (by simp [k₀]; omega)
            rwa [← heq])
          simp [this]

lemma diagToCartan_sub_prev (k : ℤ) (hk : k ≠ 0) (a b : ℤ → ℂ) (i : ℤ) :
    diagToCartan k a b i - diagToCartan k a b (i - 1) =
      a i * b (i + k) - a (i - k) * b i := by
  by_cases hpos : 0 < k
  · simp only [diagToCartan, hpos, ite_true]
    have h1 : Finset.Ioc (i - k) i = insert i (Finset.Ioc (i - k) (i - 1)) := by
      ext r; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have h2 : Finset.Ioc (i - 1 - k) (i - 1) = insert (i - k) (Finset.Ioc (i - k) (i - 1)) := by
      ext r; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp [Finset.mem_Ioc]),
      h2, Finset.sum_insert (by simp [Finset.mem_Ioc])]
    have : i - k + k = i := by omega
    rw [this]; ring
  · have hneg : k < 0 := lt_of_le_of_ne (not_lt.mp hpos) hk
    simp only [diagToCartan, hpos, ite_false]
    have h1 : Finset.Ioc i (i - k) = insert (i - k) (Finset.Ioc i (i - 1 - k)) := by
      ext r; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have h2 : Finset.Ioc (i - 1) (i - 1 - k) = insert i (Finset.Ioc i (i - 1 - k)) := by
      ext r; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp [Finset.mem_Ioc]),
      h2, Finset.sum_insert (by simp [Finset.mem_Ioc])]
    have : i - k + k = i := by omega
    rw [this]; ring

lemma thetaMat_gBarBracket_ne (u v : GBarAInf) {i j : ℤ} (hij : i ≠ j) :
    thetaMat (gBarBracket u v) i j = glBarBracket (thetaMat u) (thetaMat v) i j := by
  have hm0 : j - i ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
  set m : { k : ℤ // k ≠ 0 } := ⟨j - i, hm0⟩
  have hLHS : thetaMat (gBarBracket u v) i j =
      cartanAct u.1 v.2 m i - cartanAct v.1 u.2 m i + offDiagBracket u.2 v.2 m i := by
    simp [thetaMat, gBarBracket, hm0, m]
  rw [hLHS, cartanAct_apply, cartanAct_apply, offDiagBracket_apply]
  have hMii : thetaMat u i i = u.1 i - u.1 (i - 1) := by simp [thetaMat]
  have hMjj : thetaMat u j j = u.1 j - u.1 (j - 1) := by simp [thetaMat]
  have hNii : thetaMat v i i = v.1 i - v.1 (i - 1) := by simp [thetaMat]
  have hNjj : thetaMat v j j = v.1 j - v.1 (j - 1) := by simp [thetaMat]
  have hMij : thetaMat u i j = u.2 m i := by simp [thetaMat, hm0, m]
  have hNij : thetaMat v i j = v.2 m i := by simp [thetaMat, hm0, m]
  have hsumL : ∀ (x y : GBarAInf),
      matMul (thetaMat x) (thetaMat y) i j =
        thetaMat x i i * thetaMat y i j + thetaMat x i j * thetaMat y j j +
        ∑ k ∈ x.2.support,
          if h : m.1 - k.1 = 0 then 0 else x.2 k i * y.2 ⟨m.1 - k.1, h⟩ (i + k.1) := by
    intro x y
    set B := max (offDiagBand x.2) (j - i).natAbs
    have hBx : ∀ a b : ℤ, (B : ℤ) < |a - b| → thetaMat x a b = 0 :=
      isFiniteBand_mono (le_max_left _ _) (thetaMat_band x)
    rw [matMul_eq_sum_of_left_band hBx i j]
    have hi_mem : i ∈ Finset.Icc (i - B) (i + B) := by simp [Finset.mem_Icc]
    have hj_mem : j ∈ (Finset.Icc (i - B) (i + B)).erase i := by
      rw [Finset.mem_erase, Finset.mem_Icc]
      have habs : ((j - i).natAbs : ℤ) = |j - i| := Int.natCast_natAbs (j - i)
      have hle : |j - i| ≤ (B : ℤ) := by
        rw [← habs]; exact_mod_cast le_max_right (offDiagBand x.2) (j - i).natAbs
      have := abs_le.mp hle
      exact ⟨Ne.symm hij, by omega, by omega⟩
    rw [← Finset.add_sum_erase _ _ hi_mem, ← Finset.add_sum_erase _ _ hj_mem]
    rw [← add_assoc]
    congr 1
    set T := ((Finset.Icc (i - B) (i + B)).erase i).erase j
    set S := x.2.support.erase m
    have hS_eq : (∑ k ∈ x.2.support,
        if h : m.1 - k.1 = 0 then 0 else x.2 k i * y.2 ⟨m.1 - k.1, h⟩ (i + k.1)) =
        ∑ k ∈ S, thetaMat x i (i + k.1) * thetaMat y (i + k.1) j := by
      have herase : (∑ k ∈ x.2.support,
          if h : m.1 - k.1 = 0 then 0 else x.2 k i * y.2 ⟨m.1 - k.1, h⟩ (i + k.1)) =
          ∑ k ∈ S, if h : m.1 - k.1 = 0 then 0 else x.2 k i * y.2 ⟨m.1 - k.1, h⟩ (i + k.1) := by
        by_cases hm : m ∈ x.2.support
        · rw [← Finset.add_sum_erase _ _ hm]; simp [S]
        · simp [S, Finset.erase_eq_of_notMem hm]
      rw [herase]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkm : k ≠ m := (Finset.mem_erase.mp hk).1
      have hsub_ne : m.1 - k.1 ≠ 0 := fun h => hkm (Subtype.ext (by omega))
      have hk_ne : (i + k.1) - i ≠ 0 := by simpa using k.2
      have hj_ne : j - (i + k.1) ≠ 0 := by
        have : j - (i + k.1) = m.1 - k.1 := by simp [m]; omega
        rw [this]; exact hsub_ne
      simp only [hsub_ne, dite_false, thetaMat, hk_ne, hj_ne]
      have hk_sub : (⟨(i + k.1) - i, hk_ne⟩ : { r : ℤ // r ≠ 0 }) = k :=
        Subtype.ext (by dsimp; omega)
      have hj_sub : (⟨j - (i + k.1), hj_ne⟩ : { r : ℤ // r ≠ 0 }) = ⟨m.1 - k.1, hsub_ne⟩ :=
        Subtype.ext (by simp [m]; omega)
      rw [hk_sub, hj_sub]
    rw [hS_eq]
    have hinj : Set.InjOn (fun k : { r : ℤ // r ≠ 0 } => i + k.1) (S : Set { r : ℤ // r ≠ 0 }) :=
      fun k₁ _ k₂ _ h => Subtype.ext (by dsimp at h; omega)
    rw [← Finset.sum_image (f := fun p => thetaMat x i p * thetaMat y p j) hinj]
    symm
    refine Finset.sum_subset ?_ ?_
    · intro p hp
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp
      have hkm : k ≠ m := (Finset.mem_erase.mp hk).1
      have hks : k ∈ x.2.support := (Finset.mem_erase.mp hk).2
      have hle : k.1.natAbs ≤ B :=
        le_trans (Finset.le_sup (f := fun r : { r : ℤ // r ≠ 0 } => r.1.natAbs) hks)
          (le_max_left _ _)
      have habs : |k.1| ≤ (B : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hle
      have habs' := abs_le.mp habs
      simp only [T, Finset.mem_erase, Finset.mem_Icc]
      refine ⟨fun heq => hkm (Subtype.ext (by simp [m]; omega)),
        fun heq => k.2 (by omega), by omega, by omega⟩
    · intro p hp hnot
      simp only [T, Finset.mem_erase] at hp
      have hpj : p ≠ j := hp.1
      have hpi : p ≠ i := hp.2.1
      have hne : p - i ≠ 0 := sub_ne_zero.mpr hpi
      set k : { r : ℤ // r ≠ 0 } := ⟨p - i, hne⟩
      have hnotS : k ∉ S := fun hk => hnot (Finset.mem_image.mpr ⟨k, hk, by simp [k]⟩)
      have hkm : k ≠ m := fun heq => hpj (by
        have := congrArg Subtype.val heq; simp [k, m] at this; omega)
      have hnotSup : k ∉ x.2.support := fun hs => hnotS (Finset.mem_erase.mpr ⟨hkm, hs⟩)
      have hx0 : x.2 k = 0 := Finsupp.notMem_support_iff.mp hnotSup
      simp [thetaMat, hne, k, hx0]
  have h1 := hsumL u v
  have h2 := hsumL v u
  have him : i + m.1 = j := by simp [m]
  rw [him]
  simp only [glBarBracket]
  rw [h1, h2, hMii, hMjj, hNii, hNjj, hMij, hNij]
  ring

lemma thetaMat_gBarBracket_eq (u v : GBarAInf) (i : ℤ) :
    thetaMat (gBarBracket u v) i i = glBarBracket (thetaMat u) (thetaMat v) i i := by
  simp only [thetaMat, sub_self, dite_true, gBarBracket]
  change (u.2.sum fun k a => diagToCartan k.1 a (v.2 ⟨-k.1, neg_ne_zero.mpr k.2⟩)) i -
      (u.2.sum fun k a => diagToCartan k.1 a (v.2 ⟨-k.1, neg_ne_zero.mpr k.2⟩)) (i - 1) =
    glBarBracket (thetaMat u) (thetaMat v) i i
  rw [Finsupp.sum, Finset.sum_apply, Finset.sum_apply, ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ u.2.support,
      diagToCartan k.1 (u.2 k) (v.2 ⟨-k.1, neg_ne_zero.mpr k.2⟩) i -
      diagToCartan k.1 (u.2 k) (v.2 ⟨-k.1, neg_ne_zero.mpr k.2⟩) (i - 1) =
      thetaMat u i (i + k.1) * thetaMat v (i + k.1) i -
      thetaMat v i (i - k.1) * thetaMat u (i - k.1) i := by
    intro k _
    rw [diagToCartan_sub_prev k.1 k.2]
    have h1 : (i + k.1) - i ≠ 0 := by simpa using k.2
    have h2 : i - (i + k.1) ≠ 0 := by
      have : i - (i + k.1) = -k.1 := by omega
      rw [this]; exact neg_ne_zero.mpr k.2
    have h3 : (i - k.1) - i ≠ 0 := by
      have : (i - k.1) - i = -k.1 := by omega
      rw [this]; exact neg_ne_zero.mpr k.2
    have h4 : i - (i - k.1) ≠ 0 := by
      have : i - (i - k.1) = k.1 := by omega
      rw [this]; exact k.2
    simp only [thetaMat, h1, h2, h3, h4, dite_false]
    have hs1 : (⟨(i + k.1) - i, h1⟩ : { r : ℤ // r ≠ 0 }) = k := Subtype.ext (by dsimp; omega)
    have hs2 : (⟨i - (i + k.1), h2⟩ : { r : ℤ // r ≠ 0 }) = ⟨-k.1, neg_ne_zero.mpr k.2⟩ :=
      Subtype.ext (by dsimp; omega)
    have hs3 : (⟨(i - k.1) - i, h3⟩ : { r : ℤ // r ≠ 0 }) = ⟨-k.1, neg_ne_zero.mpr k.2⟩ :=
      Subtype.ext (by dsimp; omega)
    have hs4 : (⟨i - (i - k.1), h4⟩ : { r : ℤ // r ≠ 0 }) = k := Subtype.ext (by dsimp; omega)
    rw [hs1, hs2, hs3, hs4]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  set B := offDiagBand u.2
  have hBu := thetaMat_band u
  have hi_mem : i ∈ Finset.Icc (i - B) (i + B) := by simp [Finset.mem_Icc]
  have hL : ∑ k ∈ u.2.support, thetaMat u i (i + k.1) * thetaMat v (i + k.1) i =
      ∑ p ∈ (Finset.Icc (i - B) (i + B)).erase i, thetaMat u i p * thetaMat v p i := by
    have hinj : Set.InjOn (fun k : { r : ℤ // r ≠ 0 } => i + k.1) (u.2.support : Set _) :=
      fun k₁ _ k₂ _ h => Subtype.ext (by dsimp at h; omega)
    rw [← Finset.sum_image (f := fun p => thetaMat u i p * thetaMat v p i) hinj]
    refine Finset.sum_subset ?_ ?_
    · intro p hp
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp
      have hle : k.1.natAbs ≤ B :=
        Finset.le_sup (f := fun r : { r : ℤ // r ≠ 0 } => r.1.natAbs) hk
      have habs : |k.1| ≤ (B : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hle
      have := abs_le.mp habs
      simp only [Finset.mem_erase, Finset.mem_Icc]
      exact ⟨fun h => k.2 (by omega), by omega, by omega⟩
    · intro p hp hnot
      have hpi : p ≠ i := (Finset.mem_erase.mp hp).1
      have hne : p - i ≠ 0 := sub_ne_zero.mpr hpi
      set k : { r : ℤ // r ≠ 0 } := ⟨p - i, hne⟩
      have hnotSup : k ∉ u.2.support := fun hk => hnot (Finset.mem_image.mpr ⟨k, hk, by simp [k]⟩)
      have hu0 : u.2 k = 0 := Finsupp.notMem_support_iff.mp hnotSup
      simp [thetaMat, hne, k, hu0]
  have hR : ∑ k ∈ u.2.support, thetaMat v i (i - k.1) * thetaMat u (i - k.1) i =
      ∑ p ∈ (Finset.Icc (i - B) (i + B)).erase i, thetaMat v i p * thetaMat u p i := by
    have hinj : Set.InjOn (fun k : { r : ℤ // r ≠ 0 } => i - k.1) (u.2.support : Set _) :=
      fun k₁ _ k₂ _ h => Subtype.ext (by dsimp at h; omega)
    rw [← Finset.sum_image (f := fun p => thetaMat v i p * thetaMat u p i) hinj]
    refine Finset.sum_subset ?_ ?_
    · intro p hp
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp
      have hle : k.1.natAbs ≤ B :=
        Finset.le_sup (f := fun r : { r : ℤ // r ≠ 0 } => r.1.natAbs) hk
      have habs : |k.1| ≤ (B : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hle
      have := abs_le.mp habs
      simp only [Finset.mem_erase, Finset.mem_Icc]
      exact ⟨fun h => k.2 (by omega), by omega, by omega⟩
    · intro p hp hnot
      have hpi : p ≠ i := (Finset.mem_erase.mp hp).1
      have hne : i - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hpi)
      set k : { r : ℤ // r ≠ 0 } := ⟨i - p, hne⟩
      have hnotSup : k ∉ u.2.support := fun hk => hnot (Finset.mem_image.mpr ⟨k, hk, by simp [k]⟩)
      have hu0 : u.2 k = 0 := Finsupp.notMem_support_iff.mp hnotSup
      simp [thetaMat, hne, k, hu0]
  rw [hL, hR]
  simp only [glBarBracket, matMul_eq_sum_of_left_band hBu i i, matMul_eq_sum_of_right_band hBu i i]
  rw [← Finset.add_sum_erase _ _ hi_mem, ← Finset.add_sum_erase _ _ hi_mem]
  ring

lemma diagToCartan_zero_eq_sum (k : ℤ) (hk : k ≠ 0) (B : ℕ) (hB : |k| ≤ (B : ℤ))
    (a b : ℤ → ℂ) :
    diagToCartan k a b 0 =
      ∑ i ∈ Finset.Icc (-(B : ℤ)) B, (kacSign i - kacSign (i + k)) * a i * b (i + k) := by
  have habs := abs_le.mp hB
  by_cases hpos : 0 < k
  · simp only [diagToCartan, hpos, ite_true, zero_sub]
    have hsub : Finset.Ioc (-k) 0 ⊆ Finset.Icc (-(B : ℤ)) B := by
      intro i hi; simp only [Finset.mem_Ioc, Finset.mem_Icc] at hi ⊢; omega
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_Ioc] at hi
      have h1 : i ≤ 0 := hi.2
      have h2 : ¬ i + k ≤ 0 := by omega
      simp [kacSign, h1, h2]
    · intro i _ hnot
      simp only [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hnot
      rcases hnot with h | h
      · have h1 : i ≤ 0 := by omega
        have h2 : i + k ≤ 0 := by omega
        simp [kacSign, h1, h2]
      · have h1 : ¬ i ≤ 0 := by omega
        have h2 : ¬ i + k ≤ 0 := by omega
        simp [kacSign, h1, h2]
  · have hneg : k < 0 := lt_of_le_of_ne (not_lt.mp hpos) hk
    simp only [diagToCartan, hpos, ite_false, zero_sub]
    have hsub : Finset.Ioc 0 (-k) ⊆ Finset.Icc (-(B : ℤ)) B := by
      intro i hi; simp only [Finset.mem_Ioc, Finset.mem_Icc] at hi ⊢; omega
    rw [← Finset.sum_neg_distrib, ← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_Ioc] at hi
      have h1 : ¬ i ≤ 0 := by omega
      have h2 : i + k ≤ 0 := by omega
      simp [kacSign, h1, h2]
    · intro i _ hnot
      simp only [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hnot
      rcases hnot with h | h
      · have h1 : i ≤ 0 := by omega
        have h2 : i + k ≤ 0 := by omega
        simp [kacSign, h1, h2]
      · have h1 : ¬ i ≤ 0 := by omega
        have h2 : ¬ i + k ≤ 0 := by omega
        simp [kacSign, h1, h2]

lemma gBarBracket_zero_eq_kacCocycle (u v : GBarAInf) :
    (gBarBracket u v).1 0 = kacCocycle (thetaMat u) (thetaMat v) := by
  set B := offDiagBand u.2
  have hBu := thetaMat_band u
  change (u.2.sum fun k a => diagToCartan k.1 a (v.2 ⟨-k.1, neg_ne_zero.mpr k.2⟩)) 0 =
    kacCocycle (thetaMat u) (thetaMat v)
  rw [Finsupp.sum, Finset.sum_apply, kacCocycle_eq_sum hBu]
  have hterm : ∀ k ∈ u.2.support,
      diagToCartan k.1 (u.2 k) (v.2 ⟨-k.1, neg_ne_zero.mpr k.2⟩) 0 =
      ∑ i ∈ Finset.Icc (-(B : ℤ)) B,
        (kacSign i - kacSign (i + k.1)) * thetaMat u i (i + k.1) * thetaMat v (i + k.1) i := by
    intro k hk
    have hle : k.1.natAbs ≤ B :=
      Finset.le_sup (f := fun r : { r : ℤ // r ≠ 0 } => r.1.natAbs) hk
    have habs : |k.1| ≤ (B : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hle
    rw [diagToCartan_zero_eq_sum k.1 k.2 B habs]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (i + k.1) - i ≠ 0 := by simpa using k.2
    have h2 : i - (i + k.1) ≠ 0 := by
      have : i - (i + k.1) = -k.1 := by omega
      rw [this]; exact neg_ne_zero.mpr k.2
    simp only [thetaMat, h1, h2, dite_false]
    have hs1 : (⟨(i + k.1) - i, h1⟩ : { r : ℤ // r ≠ 0 }) = k := Subtype.ext (by dsimp; omega)
    have hs2 : (⟨i - (i + k.1), h2⟩ : { r : ℤ // r ≠ 0 }) = ⟨-k.1, neg_ne_zero.mpr k.2⟩ :=
      Subtype.ext (by dsimp; omega)
    rw [hs1, hs2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hinj : Set.InjOn (fun k : { r : ℤ // r ≠ 0 } => i + k.1) (u.2.support : Set _) :=
    fun k₁ _ k₂ _ h => Subtype.ext (by dsimp at h; omega)
  rw [← Finset.sum_image
    (f := fun j => (kacSign i - kacSign j) * thetaMat u i j * thetaMat v j i) hinj]
  set Simg := u.2.support.image fun k : { r : ℤ // r ≠ 0 } => i + k.1
  set Box := Finset.Icc (-(B : ℤ)) B
  have h1 : ∑ j ∈ Simg, (kacSign i - kacSign j) * thetaMat u i j * thetaMat v j i =
      ∑ j ∈ Simg ∩ Box, (kacSign i - kacSign j) * thetaMat u i j * thetaMat v j i := by
    symm
    refine Finset.sum_subset Finset.inter_subset_left fun j hj hnot => ?_
    have hjB : j ∉ Box := fun hb => hnot (Finset.mem_inter.mpr ⟨hj, hb⟩)
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    have hle : k.1.natAbs ≤ B :=
      Finset.le_sup (f := fun r : { r : ℤ // r ≠ 0 } => r.1.natAbs) hk
    have habs : |i - (i + k.1)| ≤ (B : ℤ) := by
      have : |i - (i + k.1)| = |k.1| := by rw [sub_add_cancel_left, abs_neg]
      rw [this, ← Int.natCast_natAbs]; exact_mod_cast hle
    rw [kacSign_diff_eq_zero_of_large habs (Or.inr hjB), zero_mul, zero_mul]
  rw [h1]
  refine Finset.sum_subset Finset.inter_subset_right fun j hj hnot => ?_
  by_cases hij : i = j
  · subst hij; simp
  · have hne : j - i ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
    set k : { r : ℤ // r ≠ 0 } := ⟨j - i, hne⟩
    have hnotSup : k ∉ u.2.support := fun hk =>
      hnot (Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨k, hk, by simp [k]⟩, hj⟩)
    have hu0 : u.2 k = 0 := Finsupp.notMem_support_iff.mp hnotSup
    simp [thetaMat, hne, k, hu0]

lemma theta_bracket (u v : GBarAInf) :
    theta (gBarBracket u v) = aInfBracket (theta u) (theta v) := by
  refine Prod.ext ?_ (gBarBracket_zero_eq_kacCocycle u v)
  funext i j
  by_cases hij : i = j
  · subst hij; exact thetaMat_gBarBracket_eq u v i
  · exact thetaMat_gBarBracket_ne u v hij

lemma theta_injective : Function.Injective theta := by
  intro u v h
  have := congrArg thetaInv h
  rwa [thetaInv_theta, thetaInv_theta] at this

lemma isLieAlgOn_gBar : IsLieAlgOn Set.univ gBarBracket := by
  have ha := isLieAlgOn_aInf
  refine ⟨trivial, fun _ _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ => trivial,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _ y₁ _ y₂ _
    apply theta_injective
    rw [theta_bracket, theta_add, theta_add, theta_bracket, theta_bracket]
    exact ha.2.2.2.2.1 (theta x) (theta_mem x) (theta y₁) (theta_mem y₁) (theta y₂) (theta_mem y₂)
  · intro x₁ _ x₂ _ y _
    apply theta_injective
    rw [theta_bracket, theta_add, theta_add, theta_bracket, theta_bracket]
    exact ha.2.2.2.2.2.1 (theta x₁) (theta_mem x₁) (theta x₂) (theta_mem x₂) (theta y) (theta_mem y)
  · intro a x _ y _
    apply theta_injective
    rw [theta_bracket, theta_smul, theta_smul, theta_bracket]
    exact ha.2.2.2.2.2.2.1 a (theta x) (theta_mem x) (theta y) (theta_mem y)
  · intro a x _ y _
    apply theta_injective
    rw [theta_bracket, theta_smul, theta_smul, theta_bracket]
    exact ha.2.2.2.2.2.2.2.1 a (theta x) (theta_mem x) (theta y) (theta_mem y)
  · intro x _
    apply theta_injective
    rw [theta_bracket, ha.2.2.2.2.2.2.2.2.1 (theta x) (theta_mem x)]
    have h0 : theta 0 = 0 := by
      have := theta_smul 0 (0 : GBarAInf); simpa using this
    rw [h0]
  · intro x _ y _ z _
    apply theta_injective
    rw [theta_add, theta_add, theta_bracket, theta_bracket, theta_bracket,
      theta_bracket, theta_bracket, theta_bracket]
    have h0 : theta 0 = 0 := by
      have := theta_smul 0 (0 : GBarAInf); simpa using this
    rw [h0]
    exact ha.2.2.2.2.2.2.2.2.2 (theta x) (theta_mem x) (theta y) (theta_mem y)
      (theta z) (theta_mem z)

/-! ### Section 4: Chevalley-Serre relations, Cartan mismatch, centers, and non-isomorphism -/

lemma matMul_matUnit (a b c d : ℤ) :
    matMul (matUnit a b) (matUnit c d) = if b = c then matUnit a d else 0 := by
  funext i j
  unfold matMul
  rw [tsum_eq_single b]
  · by_cases hbc : b = c
    · subst hbc
      by_cases hi : i = a <;> by_cases hj : j = d <;> simp [matUnit, hi, hj]
    · simp [matUnit, hbc]
  · intro k hk; simp [matUnit, hk]

lemma glBarBracket_matUnit (a b c d : ℤ) :
    glBarBracket (matUnit a b) (matUnit c d) =
      (if b = c then matUnit a d else 0) - (if d = a then matUnit c b else 0) := by
  funext i j
  simp only [glBarBracket, matMul_matUnit, Pi.sub_apply]

lemma kacCocycle_matUnit (a b c d : ℤ) :
    kacCocycle (matUnit a b) (matUnit c d) =
      if a = d ∧ b = c then kacSign a - kacSign b else 0 := by
  unfold kacCocycle
  rw [tsum_eq_single (a, b)]
  · by_cases h : a = d ∧ b = c
    · rcases h with ⟨rfl, rfl⟩; simp [matUnit]
    · simp [matUnit, show ¬ (b = c ∧ a = d) by tauto, h]
  · intro p hp
    have : ¬ (p.1 = a ∧ p.2 = b) := fun ⟨h1, h2⟩ => hp (Prod.ext h1 h2)
    simp [matUnit, this]

lemma matMul_diagMat_left (d : ℤ → ℂ) (M : ℤ → ℤ → ℂ) (i j : ℤ) :
    matMul (diagMat d) M i j = d i * M i j := by
  unfold matMul
  rw [tsum_eq_single i]
  · simp [diagMat]
  · intro k hk; simp [diagMat, Ne.symm hk]

lemma matMul_diagMat_right (M : ℤ → ℤ → ℂ) (d : ℤ → ℂ) (i j : ℤ) :
    matMul M (diagMat d) i j = M i j * d j := by
  unfold matMul
  rw [tsum_eq_single j]
  · simp [diagMat]
  · intro k hk; simp [diagMat, hk]

lemma glBarBracket_diagMat_left (d : ℤ → ℂ) (M : ℤ → ℤ → ℂ) (i j : ℤ) :
    glBarBracket (diagMat d) M i j = (d i - d j) * M i j := by
  simp only [glBarBracket, matMul_diagMat_left, matMul_diagMat_right]; ring

lemma kacCocycle_diagMat_left (d : ℤ → ℂ) (M : ℤ → ℤ → ℂ) :
    kacCocycle (diagMat d) M = 0 := by
  unfold kacCocycle
  have h : (fun p : ℤ × ℤ => (kacSign p.1 - kacSign p.2) * diagMat d p.1 p.2 * M p.2 p.1) =
      fun _ => 0 := by
    funext p
    by_cases hp : p.1 = p.2
    · rw [hp]; simp
    · simp [diagMat, hp]
  rw [h, tsum_zero]

lemma theta_alphaCoroot (r : ℤ) :
    theta (alphaCoroot r) = (matUnit r r - matUnit (r + 1) (r + 1), if r = 0 then 1 else 0) := by
  rw [alphaCoroot, theta_h_zero]
  refine Prod.ext ?_ ?_
  · funext i j
    simp only [cartanToDiag, diagMat, matUnit, Pi.sub_apply, Pi.single_apply]
    by_cases hij : i = j
    · subst hij
      by_cases h1 : i = r
      · subst h1; have h2 : ¬ i - 1 = i := by omega
        have h3 : ¬ i = i + 1 := by omega
        simp [h2, h3]
      · by_cases h2 : i = r + 1
        · subst h2; have h3 : r + 1 - 1 = r := by omega
          simp [h1, h3]
        · have h3 : ¬ i - 1 = r := by omega
          simp [h1, h2, h3]
    · have h1 : ¬ (i = r ∧ j = r) := fun ⟨a, b⟩ => hij (a.trans b.symm)
      have h2 : ¬ (i = r + 1 ∧ j = r + 1) := fun ⟨a, b⟩ => hij (a.trans b.symm)
      simp [hij, h1, h2]
  · simp [Pi.single_apply, eq_comm]

lemma theta_chevE (i : ℤ) : theta (chevE i) = (matUnit i (i + 1), 0) :=
  theta_rootVec i ⟨1, one_ne_zero⟩

lemma theta_chevF (i : ℤ) : theta (chevF i) = (matUnit (i + 1) i, 0) := by
  have h := theta_rootVec (i + 1) ⟨-1, neg_ne_zero.mpr one_ne_zero⟩
  have heq : i + 1 + (-1 : ℤ) = i := by omega
  simpa [chevF, heq] using h

lemma theta_zero : theta 0 = 0 := by
  have := theta_smul 0 (0 : GBarAInf); simpa using this

lemma chevalleySerreAInf_proof : ChevalleySerreAInf := by
  have hcartan_diff : ∀ r i : ℤ,
      ((Pi.single (M := fun _ => ℂ) r (1 : ℂ) i - Pi.single (M := fun _ => ℂ) r (1 : ℂ) (i - 1)) -
        (Pi.single (M := fun _ => ℂ) r (1 : ℂ) (i + 1) -
          Pi.single (M := fun _ => ℂ) r (1 : ℂ) i)) = (cartanAInf r i : ℂ) := by
    intro r i
    simp only [Pi.single_apply, cartanAInf]
    by_cases h1 : i = r
    · subst h1
      simp [show ¬ i - 1 = i by omega, show ¬ i + 1 = i by omega]
      ring
    · by_cases h2 : i - 1 = r
      · subst h2
        have hne1 : i - 1 ≠ i := by omega
        have hne2 : i + 1 ≠ i - 1 := by omega
        have hne1' : i ≠ i - 1 := by omega
        have h3 : i - 1 = i + 1 ∨ i = i - 1 + 1 := Or.inr (by omega)
        simp only [hne1, hne1', hne2, h3, ite_true, ite_false, Int.cast_neg, Int.cast_one]
        ring
      · by_cases h3 : i + 1 = r
        · subst h3
          have hne1 : ¬ i + 1 = i := by omega
          have hne2 : ¬ i - 1 = i + 1 := by omega
          simp [hne1, hne2]
        · have hne1 : ¬ r = i := fun h => h1 h.symm
          have hne2 : ¬ r = i + 1 := fun h => h3 h.symm
          have hne3 : ¬ i = r + 1 := fun h => h2 (by omega)
          simp [h1, h2, h3, hne1, hne2, hne3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r s
    apply theta_injective
    rw [theta_bracket, alphaCoroot, alphaCoroot, theta_h_zero, theta_h_zero, theta_zero]
    refine Prod.ext ?_ (kacCocycle_diagMat_left _ _)
    funext i j
    change glBarBracket (cartanToDiag (Pi.single r 1)) (cartanToDiag (Pi.single s 1)) i j = 0
    rw [cartanToDiag, glBarBracket_diagMat_left]
    by_cases hij : i = j
    · subst hij; simp
    · simp [cartanToDiag, diagMat, hij]
  · intro r i
    apply theta_injective
    rw [theta_bracket, theta_smul, alphaCoroot, theta_h_zero, theta_chevE]
    refine Prod.ext ?_ ?_
    · funext a b
      change glBarBracket (cartanToDiag (Pi.single r 1)) (matUnit i (i + 1)) a b =
        (cartanAInf r i : ℂ) * matUnit i (i + 1) a b
      rw [cartanToDiag, glBarBracket_diagMat_left]
      by_cases hab : a = i ∧ b = i + 1
      · rcases hab with ⟨rfl, rfl⟩
        simp only [matUnit, and_self, ite_true, mul_one, add_sub_cancel_right]
        exact hcartan_diff r a
      · simp [matUnit, hab]
    · change kacCocycle (cartanToDiag (Pi.single r 1)) (matUnit i (i + 1)) =
        (cartanAInf r i : ℂ) * 0
      rw [cartanToDiag, kacCocycle_diagMat_left, mul_zero]
  · intro r i
    apply theta_injective
    rw [theta_bracket, theta_smul, alphaCoroot, theta_h_zero, theta_chevF]
    refine Prod.ext ?_ ?_
    · funext a b
      change glBarBracket (cartanToDiag (Pi.single r 1)) (matUnit (i + 1) i) a b =
        -(cartanAInf r i : ℂ) * matUnit (i + 1) i a b
      rw [cartanToDiag, glBarBracket_diagMat_left]
      by_cases hab : a = i + 1 ∧ b = i
      · rcases hab with ⟨rfl, rfl⟩
        simp only [matUnit, and_self, ite_true, mul_one, add_sub_cancel_right]
        have := hcartan_diff r b
        linear_combination -this
      · simp [matUnit, hab]
    · change kacCocycle (cartanToDiag (Pi.single r 1)) (matUnit (i + 1) i) =
        -(cartanAInf r i : ℂ) * 0
      rw [cartanToDiag, kacCocycle_diagMat_left, mul_zero]
  · intro i j
    apply theta_injective
    rw [theta_bracket, theta_chevE, theta_chevF]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, theta_alphaCoroot]
      refine Prod.ext ?_ ?_
      · change glBarBracket (matUnit i (i + 1)) (matUnit (i + 1) i) =
            matUnit i i - matUnit (i + 1) (i + 1)
        simp [glBarBracket_matUnit]
      · change kacCocycle (matUnit i (i + 1)) (matUnit (i + 1) i) = if i = 0 then 1 else 0
        rw [kacCocycle_matUnit]
        simp only [and_self, ite_true, kacSign]
        by_cases h0 : i = 0
        · subst h0; simp
        · by_cases hle : i ≤ 0
          · have : i + 1 ≤ 0 := by omega
            simp [h0, hle, this]
          · have : ¬ i + 1 ≤ 0 := by omega
            simp [h0, hle, this]
    · rw [if_neg hij, theta_zero]
      refine Prod.ext ?_ ?_
      · change glBarBracket (matUnit i (i + 1)) (matUnit (j + 1) j) = 0
        have h1 : i + 1 ≠ j + 1 := by omega
        have h2 : j ≠ i := Ne.symm hij
        simp [glBarBracket_matUnit, h1, h2]
      · change kacCocycle (matUnit i (i + 1)) (matUnit (j + 1) j) = 0
        simp [kacCocycle_matUnit, hij]
  · intro i j hij
    have habs : i - j > 1 ∨ j - i > 1 := by
      rcases lt_or_ge (i - j) 0 with h | h
      · right; rw [abs_of_neg h] at hij; omega
      · left; rw [abs_of_nonneg h] at hij; omega
    constructor
    · apply theta_injective
      rw [theta_bracket, theta_chevE, theta_chevE, theta_zero]
      refine Prod.ext ?_ ?_
      · change glBarBracket (matUnit i (i + 1)) (matUnit j (j + 1)) = 0
        rw [glBarBracket_matUnit]
        have h1 : i + 1 ≠ j := by omega
        have h2 : j + 1 ≠ i := by omega
        simp [h1, h2]
      · change kacCocycle (matUnit i (i + 1)) (matUnit j (j + 1)) = 0
        rw [kacCocycle_matUnit]
        have : ¬ (i = j + 1 ∧ i + 1 = j) := by omega
        simp [this]
    · apply theta_injective
      rw [theta_bracket, theta_chevF, theta_chevF, theta_zero]
      refine Prod.ext ?_ ?_
      · change glBarBracket (matUnit (i + 1) i) (matUnit (j + 1) j) = 0
        rw [glBarBracket_matUnit]
        have h1 : i ≠ j + 1 := by omega
        have h2 : j ≠ i + 1 := by omega
        simp [h1, h2]
      · change kacCocycle (matUnit (i + 1) i) (matUnit (j + 1) j) = 0
        rw [kacCocycle_matUnit]
        have : ¬ (i + 1 = j ∧ i = j + 1) := by omega
        simp [this]
  · intro i j hij
    have hcase : j = i + 1 ∨ i = j + 1 := by
      rcases lt_or_ge (i - j) 0 with h | h
      · left; rw [abs_of_neg h] at hij; omega
      · right; rw [abs_of_nonneg h] at hij; omega
    constructor
    · apply theta_injective
      rw [theta_bracket, theta_bracket, theta_chevE, theta_chevE, theta_zero]
      rcases hcase with rfl | rfl
      · have hinner : aInfBracket (matUnit i (i + 1), 0) (matUnit (i + 1) (i + 1 + 1), 0) =
            (matUnit i (i + 2), 0) := by
          refine Prod.ext ?_ ?_
          · change glBarBracket (matUnit i (i + 1)) (matUnit (i + 1) (i + 1 + 1)) =
                matUnit i (i + 2)
            rw [glBarBracket_matUnit]
            have h2 : i + 1 + 1 = i + 2 := by omega
            simp [h2]
          · change kacCocycle (matUnit i (i + 1)) (matUnit (i + 1) (i + 1 + 1)) = 0
            rw [kacCocycle_matUnit]
            rw [if_neg (by omega)]
        rw [hinner]
        refine Prod.ext ?_ ?_
        · change glBarBracket (matUnit i (i + 1)) (matUnit i (i + 2)) = 0
          rw [glBarBracket_matUnit]
          simp [show i + 1 ≠ i by omega, show i + 2 ≠ i by omega]
        · change kacCocycle (matUnit i (i + 1)) (matUnit i (i + 2)) = 0
          rw [kacCocycle_matUnit]
          rw [if_neg (by omega)]
      · have hinner : aInfBracket (matUnit (j + 1) (j + 1 + 1), 0) (matUnit j (j + 1), 0) =
            (-matUnit j (j + 2), 0) := by
          refine Prod.ext ?_ ?_
          · change glBarBracket (matUnit (j + 1) (j + 1 + 1)) (matUnit j (j + 1)) =
                -matUnit j (j + 2)
            rw [glBarBracket_matUnit]
            have h2 : j + 1 + 1 = j + 2 := by omega
            simp [h2]
          · change kacCocycle (matUnit (j + 1) (j + 1 + 1)) (matUnit j (j + 1)) = 0
            rw [kacCocycle_matUnit]
            rw [if_neg (by omega)]
        rw [hinner]
        refine Prod.ext ?_ ?_
        · change glBarBracket (matUnit (j + 1) (j + 1 + 1)) (-matUnit j (j + 2)) = 0
          have hneg : -matUnit j (j + 2) = (-1 : ℂ) • matUnit j (j + 2) := by
            funext a b; simp
          rw [hneg, isLieAlgOn_glBar.2.2.2.2.2.2.2.1 (-1) _ (isFiniteBand_matUnit _ _)
            _ (isFiniteBand_matUnit _ _), glBarBracket_matUnit]
          simp [show j + 1 + 1 ≠ j by omega, show j + 2 ≠ j + 1 by omega]
        · change kacCocycle (matUnit (j + 1) (j + 1 + 1)) (-matUnit j (j + 2)) = 0
          have hneg : -matUnit j (j + 2) = (-1 : ℂ) • matUnit j (j + 2) := by
            funext a b; simp
          rw [hneg, kacCocycle_smul_right (-1) (isFiniteBand_matUnit _ _), kacCocycle_matUnit,
            if_neg (by omega), mul_zero]
    · apply theta_injective
      rw [theta_bracket, theta_bracket, theta_chevF, theta_chevF, theta_zero]
      rcases hcase with rfl | rfl
      · have hinner : aInfBracket (matUnit (i + 1) i, 0) (matUnit (i + 1 + 1) (i + 1), 0) =
            (-matUnit (i + 2) i, 0) := by
          refine Prod.ext ?_ ?_
          · change glBarBracket (matUnit (i + 1) i) (matUnit (i + 1 + 1) (i + 1)) =
                -matUnit (i + 2) i
            rw [glBarBracket_matUnit]
            have h2 : i + 1 + 1 = i + 2 := by omega
            simp [h2]
          · change kacCocycle (matUnit (i + 1) i) (matUnit (i + 1 + 1) (i + 1)) = 0
            rw [kacCocycle_matUnit]
            rw [if_neg (by omega)]
        rw [hinner]
        refine Prod.ext ?_ ?_
        · change glBarBracket (matUnit (i + 1) i) (-matUnit (i + 2) i) = 0
          have hneg : -matUnit (i + 2) i = (-1 : ℂ) • matUnit (i + 2) i := by
            funext a b; simp
          rw [hneg, isLieAlgOn_glBar.2.2.2.2.2.2.2.1 (-1) _ (isFiniteBand_matUnit _ _)
            _ (isFiniteBand_matUnit _ _), glBarBracket_matUnit]
          simp [show i ≠ i + 2 by omega, show i ≠ i + 1 by omega]
        · change kacCocycle (matUnit (i + 1) i) (-matUnit (i + 2) i) = 0
          have hneg : -matUnit (i + 2) i = (-1 : ℂ) • matUnit (i + 2) i := by
            funext a b; simp
          rw [hneg, kacCocycle_smul_right (-1) (isFiniteBand_matUnit _ _), kacCocycle_matUnit,
            if_neg (by omega), mul_zero]
      · have hinner : aInfBracket (matUnit (j + 1 + 1) (j + 1), 0) (matUnit (j + 1) j, 0) =
            (matUnit (j + 2) j, 0) := by
          refine Prod.ext ?_ ?_
          · change glBarBracket (matUnit (j + 1 + 1) (j + 1)) (matUnit (j + 1) j) =
                matUnit (j + 2) j
            rw [glBarBracket_matUnit]
            have h2 : j + 1 + 1 = j + 2 := by omega
            simp [h2]
          · change kacCocycle (matUnit (j + 1 + 1) (j + 1)) (matUnit (j + 1) j) = 0
            rw [kacCocycle_matUnit]
            rw [if_neg (by omega)]
        rw [hinner]
        refine Prod.ext ?_ ?_
        · change glBarBracket (matUnit (j + 1 + 1) (j + 1)) (matUnit (j + 2) j) = 0
          rw [glBarBracket_matUnit]
          simp [show j + 1 ≠ j + 2 by omega, show j ≠ j + 1 + 1 by omega]
        · change kacCocycle (matUnit (j + 1 + 1) (j + 1)) (matUnit (j + 2) j) = 0
          rw [kacCocycle_matUnit]
          rw [if_neg (by omega)]

/-! #### Part 2: Cartan map `cartanToDiag` -/

lemma cartanToDiag_props :
    (∀ c₁ c₂ : HBarAInf, cartanToDiag (c₁ + c₂) = cartanToDiag c₁ + cartanToDiag c₂) ∧
    (∀ (a : ℂ) (c : HBarAInf), cartanToDiag (a • c) = a • cartanToDiag c) ∧
    (∀ c : HBarAInf, cartanToDiag c ∈ GlBarSet ∧ ∀ i j, i ≠ j → cartanToDiag c i j = 0) ∧
    (∀ M ∈ GlBarSet, (∀ i j, i ≠ j → M i j = 0) → ∃ c : HBarAInf, cartanToDiag c = M) ∧
    (∀ c : HBarAInf, cartanToDiag c = 0 ↔ ∃ a : ℂ, c = a • sumAllCoroots) ∧
    sumAllCoroots ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c₁ c₂; funext i j
    simp only [cartanToDiag, diagMat, Pi.add_apply]; split_ifs <;> ring
  · intro a c; funext i j
    simp only [cartanToDiag, diagMat, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
  · intro c
    refine ⟨isFiniteBand_diagMat _, fun i j hij => by simp [cartanToDiag, diagMat, hij]⟩
  · intro M _ hdiag
    refine ⟨antideriv (fun i => M i i) 0, ?_⟩
    funext i j
    by_cases hij : i = j
    · subst hij
      simp only [cartanToDiag, diagMat, ite_true]
      exact antideriv_sub_prev (fun k => M k k) 0 i
    · simp [cartanToDiag, diagMat, hij, hdiag i j hij]
  · intro c
    constructor
    · intro h0
      refine ⟨c 0, ?_⟩
      funext r
      have hd : ∀ k : ℤ, (c k - c 0) - (c (k - 1) - c 0) = 0 := by
        intro k
        have hk := congrFun (congrFun h0 k) k
        simp only [cartanToDiag, diagMat, ite_true, Pi.zero_apply] at hk
        linear_combination hk
      have hzero := eq_zero_of_zero_of_diff_eq_zero (g := fun k => c k - c 0) (sub_self _) hd r
      simp [sumAllCoroots, sub_eq_zero.mp hzero]
    · rintro ⟨a, rfl⟩
      funext i j
      simp [cartanToDiag, diagMat, sumAllCoroots]
  · intro h
    have := congrFun h 0
    simp [sumAllCoroots] at this

/-! #### Part 4: Centers, non-isomorphism `ḡ(A_∞) ≇ gl̄_∞`, and non-splitness of `a_∞` -/

lemma lieCenter_glBar :
    lieCenterOn GlBarSet glBarBracket = { M | ∃ a : ℂ, M = a • diagMat (fun _ => 1) } := by
  ext M
  simp only [lieCenterOn, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, hcomm⟩
    refine ⟨M 0 0, ?_⟩
    have hdiag : ∀ i j : ℤ, i ≠ j → M i j = 0 := by
      intro i j hij
      have h0 := congrFun (congrFun (hcomm (matUnit j j) (isFiniteBand_matUnit j j)) i) j
      have hL : matMul M (matUnit j j) i j = M i j := by
        unfold matMul
        rw [tsum_eq_single j]
        · simp [matUnit]
        · intro k hk; simp [matUnit, hk]
      have hR : matMul (matUnit j j) M i j = 0 := by
        unfold matMul
        rw [tsum_eq_single j]
        · simp [matUnit, hij]
        · intro k hk; simp [matUnit, hk]
      simp only [glBarBracket, Pi.zero_apply] at h0
      rw [hL, hR, sub_zero] at h0
      exact h0
    have hconst : ∀ i : ℤ, M i i = M 0 0 := by
      intro i
      have h0 := congrFun (congrFun (hcomm (matUnit i 0) (isFiniteBand_matUnit i 0)) i) 0
      have hL : matMul M (matUnit i 0) i 0 = M i i := by
        unfold matMul
        rw [tsum_eq_single i]
        · simp [matUnit]
        · intro k hk; simp [matUnit, hk]
      have hR : matMul (matUnit i 0) M i 0 = M 0 0 := by
        unfold matMul
        rw [tsum_eq_single 0]
        · simp [matUnit]
        · intro k hk; simp [matUnit, hk]
      simp only [glBarBracket, Pi.zero_apply] at h0
      rw [hL, hR] at h0
      exact sub_eq_zero.mp h0
    funext i j
    by_cases hij : i = j
    · subst hij; simp [diagMat, hconst i]
    · simp [diagMat, hij, hdiag i j hij]
  · rintro ⟨a, rfl⟩
    refine ⟨isFiniteBand_smul a (isFiniteBand_diagMat _), fun N _ => ?_⟩
    have heq : a • diagMat (fun _ => 1) = diagMat (fun _ => a) := by
      funext i j; simp [diagMat]
    rw [heq]
    funext i j
    simp [glBarBracket_diagMat_left]

lemma lieCenter_gBar :
    lieCenterOn Set.univ gBarBracket =
      { u | ∃ a b : ℂ, u = (a • sumAllCoroots + b • linearCorootSum, 0) } := by
  ext u
  simp only [lieCenterOn, Set.mem_ofPred_eq, Set.mem_univ, true_and]
  constructor
  · intro hu
    have hM_cent : (theta u).1 ∈ lieCenterOn GlBarSet glBarBracket := by
      refine ⟨theta_mem u, fun N hN => ?_⟩
      have h0 := hu (thetaInv (N, 0)) trivial
      have ht := congrArg theta h0
      rw [theta_bracket, theta_thetaInv hN, theta_zero] at ht
      exact congrArg Prod.fst ht
    rw [lieCenter_glBar] at hM_cent
    obtain ⟨b, hb⟩ := hM_cent
    refine ⟨u.1 0, b, ?_⟩
    apply theta_injective
    have hRHS : theta (u.1 0 • sumAllCoroots + b • linearCorootSum, 0) =
        (b • diagMat (fun _ => 1), u.1 0) := by
      rw [theta_h_zero]
      refine Prod.ext ?_ ?_
      · funext i j
        simp only [cartanToDiag, diagMat, sumAllCoroots, linearCorootSum,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_one]
        split_ifs <;> ring
      · simp [sumAllCoroots, linearCorootSum]
    rw [hRHS]
    exact Prod.ext hb rfl
  · rintro ⟨a, b, rfl⟩ v _
    apply theta_injective
    rw [theta_bracket, theta_zero]
    have hLHS : theta (a • sumAllCoroots + b • linearCorootSum, 0) =
        (diagMat (fun _ => b), a) := by
      rw [theta_h_zero]
      refine Prod.ext ?_ ?_
      · funext i j
        simp only [cartanToDiag, diagMat, sumAllCoroots, linearCorootSum,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_one]
        split_ifs <;> ring
      · simp [sumAllCoroots, linearCorootSum]
    rw [hLHS]
    refine Prod.ext ?_ (kacCocycle_diagMat_left _ _)
    funext i j
    change glBarBracket (diagMat (fun _ => b)) (theta v).1 i j = 0
    rw [glBarBracket_diagMat_left]
    simp

lemma coroot_center_linIndep (a b : ℂ)
    (h : a • sumAllCoroots + b • linearCorootSum = 0) : a = 0 ∧ b = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [sumAllCoroots, linearCorootSum, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
    smul_eq_mul, Int.cast_zero, Int.cast_one, mul_zero, mul_one, add_zero] at h0 h1
  exact ⟨h0, by linear_combination h1 - h0⟩

lemma not_lieIso_gBar_glBar : ¬ AreLieIsoOn Set.univ gBarBracket GlBarSet glBarBracket := by
  rintro ⟨f, g, hfS, hgS, hgf, hfg, hf_add, hf_smul, hf_br⟩
  have hf_zero : f 0 = 0 := by
    have := hf_smul 0 0 trivial; simpa using this
  have hf_cent : ∀ z ∈ lieCenterOn Set.univ gBarBracket,
      f z ∈ lieCenterOn GlBarSet glBarBracket := by
    intro z hz
    refine ⟨hfS z trivial, fun y hy => ?_⟩
    rw [← hfg y hy, ← hf_br z trivial (g y) trivial, hz.2 (g y) trivial, hf_zero]
  set z₁ : GBarAInf := (sumAllCoroots, 0)
  set z₂ : GBarAInf := (linearCorootSum, 0)
  have hz₁ : z₁ ∈ lieCenterOn Set.univ gBarBracket := by
    rw [lieCenter_gBar]; exact ⟨1, 0, by simp [z₁]⟩
  have hz₂ : z₂ ∈ lieCenterOn Set.univ gBarBracket := by
    rw [lieCenter_gBar]; exact ⟨0, 1, by simp [z₂]⟩
  have hf₁ := hf_cent z₁ hz₁
  have hf₂ := hf_cent z₂ hz₂
  rw [lieCenter_glBar] at hf₁ hf₂
  obtain ⟨a₁, ha₁⟩ := hf₁
  obtain ⟨a₂, ha₂⟩ := hf₂
  by_cases h1 : a₁ = 0
  · have hfz : f z₁ = f 0 := by rw [ha₁, h1, zero_smul, hf_zero]
    have hz0 : z₁ = 0 := by
      have := congrArg g hfz
      rwa [hgf z₁ trivial, hgf 0 trivial] at this
    have hsum0 : sumAllCoroots = 0 := congrArg Prod.fst hz0
    exact one_ne_zero (coroot_center_linIndep 1 0 (by simpa using hsum0)).1
  · have hcomb : f (a₂ • z₁ + (-a₁) • z₂) = f 0 := by
      rw [hf_add _ trivial _ trivial, hf_smul a₂ z₁ trivial, hf_smul (-a₁) z₂ trivial,
        ha₁, ha₂, hf_zero, smul_smul, smul_smul, ← add_smul]
      have : a₂ * a₁ + -a₁ * a₂ = 0 := by ring
      rw [this, zero_smul]
    have hz0 : a₂ • z₁ + (-a₁) • z₂ = 0 := by
      have := congrArg g hcomb
      rwa [hgf _ trivial, hgf 0 trivial] at this
    have hfst : a₂ • sumAllCoroots + (-a₁) • linearCorootSum = 0 := congrArg Prod.fst hz0
    have hneg : -a₁ = 0 := (coroot_center_linIndep a₂ (-a₁) hfst).2
    exact h1 (neg_eq_zero.mp hneg)

lemma kacCocycleNotCoboundary_proof : KacCocycleNotCoboundary := by
  rintro ⟨lam, _, hsmul, hbr⟩
  let X : ℤ → ℤ → ℂ := fun i j => if j = i + 1 then 1 else 0
  let Y : ℤ → ℤ → ℂ := fun i j => if j = i - 1 then 1 else 0
  have hX : X ∈ GlBarSet := by
    refine ⟨1, fun i j hij => ?_⟩
    have hne : j ≠ i + 1 := by
      intro h; subst h
      have : |i - (i + 1)| = 1 := by rw [sub_add_cancel_left, abs_neg, abs_one]
      omega
    simp [X, hne]
  have hY : Y ∈ GlBarSet := by
    refine ⟨1, fun i j hij => ?_⟩
    have hne : j ≠ i - 1 := by
      intro h; subst h
      have : |i - (i - 1)| = 1 := by simp
      omega
    simp [Y, hne]
  have hXY0 : glBarBracket X Y = 0 := by
    funext i j
    have h1 : matMul X Y i j = if i = j then 1 else 0 := by
      unfold matMul
      rw [tsum_eq_single (i + 1)]
      · by_cases hij : i = j
        · subst hij; simp [X, Y]
        · have hne : j ≠ i := Ne.symm hij
          simp [X, Y, hij, hne]
      · intro k hk; simp [X, hk]
    have h2 : matMul Y X i j = if i = j then 1 else 0 := by
      unfold matMul
      rw [tsum_eq_single (i - 1)]
      · by_cases hij : i = j
        · subst hij; simp [X, Y]
        · have hne : j ≠ i := Ne.symm hij
          simp [X, Y, hij, hne]
      · intro k hk; simp [Y, hk]
    simp [glBarBracket, h1, h2]
  have hcoc : kacCocycle X Y = 1 := by
    unfold kacCocycle
    rw [tsum_eq_single (0, 1)]
    · simp [kacSign, X, Y]
    · intro p hp
      by_cases h1 : p.2 = p.1 + 1
      · by_cases h0 : p.1 = 0
        · exfalso; apply hp; exact Prod.ext h0 (by omega)
        · by_cases hle : p.1 ≤ 0
          · have h2 : p.2 ≤ 0 := by omega
            simp [kacSign, hle, h2]
          · have h2 : ¬ p.2 ≤ 0 := by omega
            simp [kacSign, hle, h2]
      · simp [X, h1]
  have hlam0 : lam 0 = 0 := by
    have := hsmul 0 0 isFiniteBand_zero
    simpa using this
  have hcontr := hbr X hX Y hY
  rw [hcoc, hXY0, hlam0] at hcontr
  exact one_ne_zero hcontr

end

end OMA.P_mo_445772

open OMA.S_mo_445772 OMA.P_mo_445772 in
theorem OMA.solution : type_of% @OMA.S_mo_445772.main :=
  ⟨⟨isLieAlgOn_gBar, isLieAlgOn_glBar, isLieAlgOn_aInf, chevalleySerreAInf_proof⟩,
   cartanToDiag_props,
   ⟨theta, thetaInv, theta_mem, fun _ hw => theta_thetaInv hw, thetaInv_theta,
    theta_add, theta_smul, theta_bracket, theta_h_zero, theta_sumAllCoroots, theta_rootVec⟩,
   ⟨⟨theta, thetaInv, fun u _ => theta_mem u, fun _ _ => trivial,
     fun u _ => thetaInv_theta u, fun _ hw => theta_thetaInv hw,
     fun u _ v _ => theta_add u v, fun a u _ => theta_smul a u,
     fun u _ v _ => theta_bracket u v⟩,
    not_lieIso_gBar_glBar,
    lieCenter_glBar,
    lieCenter_gBar,
    coroot_center_linIndep,
    kacCocycleNotCoboundary_proof⟩⟩

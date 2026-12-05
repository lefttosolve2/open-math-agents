import OMAReductions.R_Erdos30_erdos_30_R5
import Mathlib

/-!
# Proof of Erdos30.erdos_30.R5.H1

Proves all three components of `Erdos30.erdos_30.R5.H1`:
1. **Monotonicity of `Erdos30.h`**: Every Sidon subset of `Icc 1 M` is a Sidon subset of
   `Icc 1 N` whenever `M ≤ N`, so `Finset.maxSidonSubsetCard (Icc 1 M) ≤ maxSidonSubsetCard (Icc 1 N)`.
2. **Classical difference-counting bound (`h(N) * (h(N) - 1) ≤ 2 * N`)**:
   Any Sidon subset `A ⊆ Finset.Icc 1 N` has distinct positive differences `b - a ∈ Icc 1 N`
   for `a < b` in `A`. Every unordered pair `{a, b}` (`a ≠ b`) contributes one positive
   difference, so `A.offDiag.card / 2 ≤ N`, i.e. `A.card * (A.card - 1) ≤ 2 * N`.
3. **Perfect-square interpolation**: For `N ≥ 1`, let `m = Nat.sqrt N` so `m² ≤ N < (m + 1)²`
   and `m ≤ √N ≤ m + 1`. By monotonicity, `h(m²) ≤ h(N) ≤ h((m + 1)²)`, so
   `|h(N) - √N| ≤ max (|h(m²) - m| + 1) (|h((m + 1)²) - (m + 1)| + 1)`.
   Since `(m + 1)^(2ε) ≤ (2m)^(2ε) = 2^(2ε) * (m²)^ε ≤ 2^(2ε) * N^ε`,
   `h(m²) - m = O(m^(2ε))` transfers directly to `h(N) - √N = O(N^ε)`.
-/

open Filter Asymptotics Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R5.H1 := by
  classical
  unfold OMA.R_Erdos30_erdos_30_R5.H1
  -- Part 1: Monotonicity of `Erdos30.h`.
  have hmono : Monotone Erdos30.h := by
    intro M N hMN
    unfold Erdos30.h Finset.maxSidonSubsetCard
    apply Finset.sup_mono
    intro A hA
    obtain ⟨hAsub, hAsid⟩ := Finset.mem_filter.mp hA
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hAsid⟩
    exact (Finset.mem_powerset.mp hAsub).trans (Finset.Icc_subset_Icc_right hMN)
  refine ⟨hmono, ?_, ?_⟩
  · -- Part 2: Classical difference-counting bound `h(N) * (h(N) - 1) ≤ 2 * N`.
    intro N
    unfold Erdos30.h Finset.maxSidonSubsetCard
    let F := (Finset.Icc 1 N).powerset.filter (fun A : Finset ℕ => IsSidon (A : Set ℕ))
    have hEmpty : ∅ ∈ F := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩
      intro _ h; simp at h
    obtain ⟨A, hAF, hAmax⟩ := Finset.exists_max_image F Finset.card ⟨∅, hEmpty⟩
    have hsup_eq : F.sup Finset.card = A.card := by
      apply le_antisymm
      · exact Finset.sup_le fun B hB => hAmax B hB
      · exact Finset.le_sup (f := Finset.card) hAF
    rw [hsup_eq]
    obtain ⟨hApow, hAsid⟩ := Finset.mem_filter.mp hAF
    have hAsub : A ⊆ Finset.Icc 1 N := Finset.mem_powerset.mp hApow
    let P : Finset (ℕ × ℕ) := A.offDiag.filter (fun p => p.1 < p.2)
    have hP_double : 2 * P.card = A.offDiag.card := by
      let Q : Finset (ℕ × ℕ) := A.offDiag.filter (fun p => p.2 < p.1)
      have hu : P ∪ Q = A.offDiag := by
        ext ⟨a, b⟩
        simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          rcases lt_or_gt_of_ne h.2.2 with hlt | hgt
          · exact Or.inl ⟨h, hlt⟩
          · exact Or.inr ⟨h, hgt⟩
      have hdisj : Disjoint P Q := by
        rw [Finset.disjoint_left]
        intro ⟨a, b⟩ h1 h2
        have := (Finset.mem_filter.mp h1).2
        have := (Finset.mem_filter.mp h2).2
        omega
      have hPQ : P.card = Q.card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro ⟨a, b⟩ hp
          obtain ⟨hoff, hlt⟩ := Finset.mem_filter.mp hp
          obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp hoff
          exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hb, ha, hne.symm⟩, hlt⟩
        · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
          rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          rfl
        · intro ⟨a, b⟩ hq
          obtain ⟨hoff, hlt⟩ := Finset.mem_filter.mp hq
          obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp hoff
          exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hb, ha, hne.symm⟩, hlt⟩, rfl⟩
      rw [← hu, Finset.card_union_of_disjoint hdisj, ← hPQ]
      omega
    have hP_le : P.card ≤ N := by
      have hmaps : ∀ p ∈ P, p.2 - p.1 ∈ Finset.Icc 1 N := by
        intro ⟨a, b⟩ hp
        obtain ⟨hoff, hlt⟩ := Finset.mem_filter.mp hp
        obtain ⟨ha, hb, _⟩ := Finset.mem_offDiag.mp hoff
        have ha' := Finset.mem_Icc.mp (hAsub ha)
        have hb' := Finset.mem_Icc.mp (hAsub hb)
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hinj : Set.InjOn (fun p : ℕ × ℕ => p.2 - p.1) (P : Set (ℕ × ℕ)) := by
        intro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ hdeq
        obtain ⟨hoff1, hlt1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)
        obtain ⟨hoff2, hlt2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)
        obtain ⟨ha₁, hb₁, _⟩ := Finset.mem_offDiag.mp hoff1
        obtain ⟨ha₂, hb₂, _⟩ := Finset.mem_offDiag.mp hoff2
        dsimp only at hdeq
        have hsum : b₁ + a₂ = b₂ + a₁ := by omega
        rcases hAsid b₁ (Finset.mem_coe.mpr hb₁) b₂ (Finset.mem_coe.mpr hb₂)
            a₂ (Finset.mem_coe.mpr ha₂) a₁ (Finset.mem_coe.mpr ha₁) hsum with
            ⟨rfl, rfl⟩ | ⟨hba, _⟩
        · rfl
        · omega
      have hle := Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => p.2 - p.1) hmaps hinj
      simpa [Nat.card_Icc] using hle
    have hsq : A.card * (A.card - 1) = A.offDiag.card := by
      rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
    omega
  · -- Part 3: Perfect-square interpolation.
    intro ε hε hsqBigO
    rw [Asymptotics.isBigO_iff] at hsqBigO ⊢
    obtain ⟨C₀, hC₀⟩ := hsqBigO
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hC₀
    let C : ℝ := max C₀ 0 * (2 : ℝ) ^ (2 * ε) + 1
    refine ⟨C, ?_⟩
    filter_upwards [eventually_ge_atTop (max (M₀ ^ 2) 1)] with N hN
    have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
    have hNM0 : M₀ ^ 2 ≤ N := (le_max_left _ _).trans hN
    let m : ℕ := Nat.sqrt N
    have hm_ge_M0 : M₀ ≤ m := by
      rw [Nat.le_sqrt]
      simpa [sq] using hNM0
    have hm_ge1 : 1 ≤ m := by
      rw [Nat.le_sqrt]
      simpa using hN1
    have hm2_le : m ^ 2 ≤ N := by simpa [sq] using Nat.sqrt_le N
    have hN_le_m1 : N ≤ (m + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt N
      nlinarith
    have hm_le_sqrt : (m : ℝ) ≤ Real.sqrt N := by
      have h1 : (m : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hm2_le
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (Nat.cast_nonneg m)] at h2
    have hsqrt_le_m1 : Real.sqrt N ≤ (m : ℝ) + 1 := by
      have h1 : (N : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by exact_mod_cast hN_le_m1
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by positivity)] at h2
    have hh_low : (Erdos30.h (m ^ 2) : ℝ) ≤ (Erdos30.h N : ℝ) := by
      exact_mod_cast hmono hm2_le
    have hh_high : (Erdos30.h N : ℝ) ≤ (Erdos30.h ((m + 1) ^ 2) : ℝ) := by
      exact_mod_cast hmono hN_le_m1
    have hb_m : |(Erdos30.h (m ^ 2) : ℝ) - (m : ℝ)| ≤ C₀ * (m : ℝ) ^ (2 * ε) := by
      have := hM₀ m hm_ge_M0
      rwa [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at this
    have hb_m1 : |(Erdos30.h ((m + 1) ^ 2) : ℝ) - ((m + 1 : ℕ) : ℝ)| ≤
        C₀ * ((m + 1 : ℕ) : ℝ) ^ (2 * ε) := by
      have := hM₀ (m + 1) (hm_ge_M0.trans (Nat.le_succ m))
      rwa [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at this
    have hm_pow : (m : ℝ) ^ (2 * ε) ≤ (N : ℝ) ^ ε := by
      have hm_eq : (m : ℝ) ^ (2 * ε) = ((m : ℝ) ^ (2 : ℕ)) ^ ε := by
        rw [← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg m)]
        norm_num
      rw [hm_eq]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm2_le) hε.le
    have hm1_pow : ((m + 1 : ℕ) : ℝ) ^ (2 * ε) ≤ (2 : ℝ) ^ (2 * ε) * (N : ℝ) ^ ε := by
      have hle2m : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
        have : m + 1 ≤ 2 * m := by omega
        exact_mod_cast this
      calc ((m + 1 : ℕ) : ℝ) ^ (2 * ε)
          ≤ (2 * (m : ℝ)) ^ (2 * ε) := Real.rpow_le_rpow (Nat.cast_nonneg _) hle2m (by linarith)
        _ = (2 : ℝ) ^ (2 * ε) * (m : ℝ) ^ (2 * ε) :=
            Real.mul_rpow (by norm_num) (Nat.cast_nonneg m)
        _ ≤ (2 : ℝ) ^ (2 * ε) * (N : ℝ) ^ ε :=
            mul_le_mul_of_nonneg_left hm_pow (by positivity)
    have h2e_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * ε) :=
      Real.one_le_rpow (by norm_num) (by linarith)
    have hNe_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ε :=
      Real.one_le_rpow (by exact_mod_cast hN1) hε.le
    have hC0_le : C₀ ≤ max C₀ 0 := le_max_left _ _
    have hC0_nn : 0 ≤ max C₀ 0 := le_max_right _ _
    have habs_le : |(Erdos30.h N : ℝ) - Real.sqrt N| ≤ C * (N : ℝ) ^ ε := by
      rw [abs_le]
      have h1_up : (Erdos30.h ((m + 1) ^ 2) : ℝ) - ((m : ℝ) + 1) ≤
          max C₀ 0 * ((2 : ℝ) ^ (2 * ε) * (N : ℝ) ^ ε) := by
        have hlt : (Erdos30.h ((m + 1) ^ 2) : ℝ) - ((m + 1 : ℕ) : ℝ) ≤
            C₀ * ((m + 1 : ℕ) : ℝ) ^ (2 * ε) := (abs_le.mp hb_m1).2
        push_cast at hlt
        calc (Erdos30.h ((m + 1) ^ 2) : ℝ) - ((m : ℝ) + 1)
            ≤ C₀ * ((m + 1 : ℕ) : ℝ) ^ (2 * ε) := by exact_mod_cast hlt
          _ ≤ max C₀ 0 * ((m + 1 : ℕ) : ℝ) ^ (2 * ε) :=
              mul_le_mul_of_nonneg_right hC0_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          _ ≤ max C₀ 0 * ((2 : ℝ) ^ (2 * ε) * (N : ℝ) ^ ε) :=
              mul_le_mul_of_nonneg_left hm1_pow hC0_nn
      have h1_lo : -(max C₀ 0 * ((2 : ℝ) ^ (2 * ε) * (N : ℝ) ^ ε)) ≤
          (Erdos30.h (m ^ 2) : ℝ) - (m : ℝ) := by
        have hgt : -(C₀ * (m : ℝ) ^ (2 * ε)) ≤ (Erdos30.h (m ^ 2) : ℝ) - (m : ℝ) :=
          (abs_le.mp hb_m).1
        have hle_big : C₀ * (m : ℝ) ^ (2 * ε) ≤ max C₀ 0 * ((2 : ℝ) ^ (2 * ε) * (N : ℝ) ^ ε) := by
          calc C₀ * (m : ℝ) ^ (2 * ε)
              ≤ max C₀ 0 * (m : ℝ) ^ (2 * ε) :=
                mul_le_mul_of_nonneg_right hC0_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            _ ≤ max C₀ 0 * (N : ℝ) ^ ε := mul_le_mul_of_nonneg_left hm_pow hC0_nn
            _ = max C₀ 0 * (1 * (N : ℝ) ^ ε) := by ring
            _ ≤ max C₀ 0 * ((2 : ℝ) ^ (2 * ε) * (N : ℝ) ^ ε) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2e_ge1 (by positivity)) hC0_nn
        linarith
      dsimp only [C]
      constructor <;> nlinarith
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact habs_le

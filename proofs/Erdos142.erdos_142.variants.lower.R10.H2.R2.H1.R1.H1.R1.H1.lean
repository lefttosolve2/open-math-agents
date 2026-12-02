import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H2_R2_H1_R1_H1_R1

/-!
Proof of `Erdos142.erdos_142.variants.lower.R10.H2.R2.H1.R1.H1.R1.H1`:
averaging over the `(m + 1) * N` possible coordinate sums produces a fiber of
size at least `A.card / ((m + 1) * N)`, on which `Fin.tail` is injective.
-/

open Finset Real
open scoped BigOperators

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R2_H1_R1_H1_R1.H1 := by
  classical
  intro m N A hN hbox hA
  let f : (Fin (m + 1) → ℕ) → ℕ := fun x => ∑ i : Fin (m + 1), x i
  let R : Finset ℕ := Finset.range ((m + 1) * N)
  have hfR : ∀ x ∈ A, f x ∈ R := by
    intro x hx
    rw [Finset.mem_range]
    have hle : ∑ i : Fin (m + 1), x i ≤ ∑ _i : Fin (m + 1), (N - 1) :=
      Finset.sum_le_sum fun i _ => Nat.le_sub_one_of_lt (hbox x hx i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    have hlt : (m + 1) * (N - 1) < (m + 1) * N :=
      Nat.mul_lt_mul_of_pos_left (by omega) (Nat.succ_pos m)
    exact lt_of_le_of_lt hle hlt
  have hsum_card : ∑ s ∈ R, (A.filter fun x => f x = s).card = A.card := by
    have hdisj : Set.PairwiseDisjoint (R : Set ℕ) (fun s => A.filter fun x => f x = s) := by
      intro s₁ _ s₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
    have hunion : R.biUnion (fun s => A.filter fun x => f x = s) = A := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hx, _⟩ => hx, fun hx => ⟨f x, hfR x hx, hx, rfl⟩⟩
    rw [← Finset.card_biUnion hdisj, hunion]
  have hRne : R.Nonempty := Finset.nonempty_range_iff.mpr (by positivity)
  obtain ⟨s, hsR, hmax⟩ := Finset.exists_max_image R (fun s => (A.filter fun x => f x = s).card) hRne
  let As : Finset (Fin (m + 1) → ℕ) := A.filter fun x => f x = s
  have hpigeon : A.card ≤ (m + 1) * N * As.card := by
    calc
      A.card = ∑ t ∈ R, (A.filter fun x => f x = t).card := hsum_card.symm
      _ ≤ ∑ _t ∈ R, As.card := Finset.sum_le_sum fun t ht => hmax t ht
      _ = (m + 1) * N * As.card := by
        simp [R, Finset.sum_const, smul_eq_mul]
  have hAs_pos : 0 < As.card := by
    by_contra h0
    have hzero : As.card = 0 := by omega
    rw [hzero, Nat.mul_zero] at hpigeon
    omega
  let B : Finset (Fin m → ℕ) := As.image Fin.tail
  have hinj : Set.InjOn Fin.tail (As : Set (Fin (m + 1) → ℕ)) := by
    intro x hx y hy htail
    have hxs : f x = s := (Finset.mem_filter.mp hx).2
    have hys : f y = s := (Finset.mem_filter.mp hy).2
    have hfx : x 0 + ∑ j : Fin m, Fin.tail x j = s := by
      simpa [f, Fin.sum_univ_succ, Fin.tail] using hxs
    have hfy : y 0 + ∑ j : Fin m, Fin.tail y j = s := by
      simpa [f, Fin.sum_univ_succ, Fin.tail] using hys
    rw [htail] at hfx
    have h0 : x 0 = y 0 := by omega
    rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, h0, htail]
  have hBcard : B.card = As.card := Finset.card_image_of_injOn hinj
  refine ⟨s, B, hBcard.symm ▸ hAs_pos, ?_, ?_, ?_⟩
  · intro y hy j
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact hbox x (Finset.mem_filter.mp hx).1 j.succ
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hxA, hxs⟩ := Finset.mem_filter.mp hx
    refine ⟨x 0, ?_, ?_⟩
    · simpa only [Fin.cons_self_tail] using hxA
    · simpa [f, Fin.sum_univ_succ, Fin.tail] using hxs
  · have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hApos : (0 : ℝ) < A.card := by exact_mod_cast hA
    have hBpos : (0 : ℝ) < B.card := by exact_mod_cast (hBcard.symm ▸ hAs_pos)
    have hm1pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    have hratio : (N : ℝ) ^ m / B.card ≤ ((N : ℝ) ^ (m + 1) / A.card) * (m + 1 : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hBpos hApos]
      have hpigeonR : (A.card : ℝ) ≤ ((m + 1 : ℝ) * (N : ℝ)) * (B.card : ℝ) := by
        rw [hBcard]
        exact_mod_cast hpigeon
      have hpow_nonneg : (0 : ℝ) ≤ (N : ℝ) ^ m := by positivity
      calc
        (N : ℝ) ^ m * (A.card : ℝ)
            ≤ (N : ℝ) ^ m * (((m + 1 : ℝ) * (N : ℝ)) * (B.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hpigeonR hpow_nonneg
        _ = (N : ℝ) ^ (m + 1) * (m + 1 : ℝ) * (B.card : ℝ) := by
          rw [pow_succ]; ring
    rw [← Real.log_mul (by positivity) hm1pos.ne']
    exact Real.log_le_log (by positivity) hratio

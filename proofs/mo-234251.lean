import OMAStatements.S_mo_234251
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace OMA.P_mo_234251

open OMA.S_mo_234251

theorem solution :
    ∀ V : ℝ, ∃ (m : ℕ) (A : Fin m → Set ℝ), IsPartition A ∧
      V < ∑ i, (sSup (A i) - sInf (A i)) := by
  intro V
  obtain ⟨K, hK⟩ := exists_nat_gt (max V 0 * 3 + 3)
  -- Take m = K + 1 ≥ 1 blocks:
  -- For i < K: A i = {(i + 1) / (3 * (K + 1)), 1 - (i + 1) / (3 * (K + 1))} (2-element set with diam ≥ 1/3)!
  -- For i = K: A K = [0, 1] \ ⋃_{j < K} A j (contains 0 and 1, so diam = 1)!
  let m : ℕ := K + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos K)
  let pt : Fin K → ℝ := fun j => ((j.val + 1 : ℕ) : ℝ) / (3 * (m : ℝ))
  have hpt_pos : ∀ j : Fin K, 0 < pt j := fun j => by dsimp only [pt]; positivity
  have hpt_le : ∀ j : Fin K, pt j ≤ 1 / 3 := fun j => by
    dsimp only [pt]
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
    have hle : (j.val + 1 : ℕ) ≤ m := by omega
    have hleR : ((j.val + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hle
    linarith
  have hpt_lt_half : ∀ j : Fin K, pt j < 1 / 2 := fun j => lt_of_le_of_lt (hpt_le j) (by norm_num)
  have hpt_inj : Function.Injective pt := by
    intro j₁ j₂ heq
    dsimp only [pt] at heq
    have h2 : j₁.val = j₂.val := by
      have h1 : ((j₁.val + 1 : ℕ) : ℝ) = ((j₂.val + 1 : ℕ) : ℝ) := by
        have hne : (3 * (m : ℝ)) ≠ 0 := by positivity
        field_simp [hne] at heq
        linarith
      have h3 : j₁.val + 1 = j₂.val + 1 := Nat.cast_injective h1
      omega
    exact Fin.ext h2
  let B : Fin K → Set ℝ := fun j => {pt j, 1 - pt j}
  let A : Fin m → Set ℝ := fun i =>
    if h : i.val < K then B ⟨i.val, h⟩ else Set.Icc (0 : ℝ) 1 \ ⋃ j : Fin K, B j
  have hB_sub : ∀ j : Fin K, B j ⊆ Set.Icc (0 : ℝ) 1 := by
    intro j x hx
    rcases hx with rfl | rfl
    · exact ⟨le_of_lt (hpt_pos j), le_trans (hpt_le j) (by norm_num)⟩
    · exact ⟨by linarith [hpt_le j], by linarith [hpt_pos j]⟩
  have hB_disj : Pairwise fun j₁ j₂ : Fin K => Disjoint (B j₁) (B j₂) := by
    intro j₁ j₂ hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
    · exact hne (hpt_inj h)
    · linarith [hpt_lt_half j₁, hpt_lt_half j₂]
    · linarith [hpt_lt_half j₁, hpt_lt_half j₂]
    · exact hne (hpt_inj (by linarith))
  have h0_notB : ∀ j : Fin K, (0 : ℝ) ∉ B j := by
    intro j hx
    simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with h | h
    · linarith [hpt_pos j]
    · linarith [hpt_le j]
  have h1_notB : ∀ j : Fin K, (1 : ℝ) ∉ B j := by
    intro j hx
    simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with h | h
    · linarith [hpt_le j]
    · linarith [hpt_pos j]
  refine ⟨m, A, ⟨?_, ?_, ?_⟩, ?_⟩
  · -- Nonempty
    intro i
    dsimp only [A]
    split_ifs with hi
    · exact ⟨pt ⟨i.val, hi⟩, Set.mem_insert _ _⟩
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      simp only [Set.mem_iUnion, not_exists]
      exact h0_notB
  · -- Pairwise disjoint
    intro i₁ i₂ hne
    dsimp only [A]
    by_cases h1 : i₁.val < K <;> by_cases h2 : i₂.val < K <;> simp only [h1, h2, ↓reduceDIte]
    · exact hB_disj (fun (h : (⟨i₁.val, h1⟩ : Fin K) = ⟨i₂.val, h2⟩) => hne (Fin.ext (congrArg (Fin.val (n := K)) h)))
    · rw [Set.disjoint_left]
      intro x hx1 hx2
      exact hx2.2 (Set.mem_iUnion.mpr ⟨⟨i₁.val, h1⟩, hx1⟩)
    · rw [Set.disjoint_left]
      intro x hx1 hx2
      exact hx1.2 (Set.mem_iUnion.mpr ⟨⟨i₂.val, h2⟩, hx2⟩)
    · exfalso; apply hne; apply Fin.ext; omega
  · -- Union = Icc 0 1
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      dsimp only [A] at hi
      split_ifs at hi with h
      · exact hB_sub ⟨i.val, h⟩ hi
      · exact hi.1
    · intro hx
      by_cases hex : ∃ j : Fin K, x ∈ B j
      · rcases hex with ⟨j, hj⟩
        refine ⟨⟨j.val, by omega⟩, ?_⟩
        simp [A, j.isLt, hj]
      · refine ⟨⟨K, by omega⟩, ?_⟩
        simp only [A, lt_irrefl, ↓reduceDIte, Set.mem_diff, Set.mem_iUnion]
        exact ⟨hx, hex⟩
  · -- Variation > V!
    have hdiam : ∀ i : Fin m, (1 : ℝ) / 3 ≤ sSup (A i) - sInf (A i) := by
      intro i
      dsimp only [A]
      split_ifs with hi
      · let j : Fin K := ⟨i.val, hi⟩
        have hlt : pt j ≤ 1 - pt j := by linarith [hpt_lt_half j]
        have hsup : sSup (B j) = 1 - pt j := by
          dsimp only [B]
          rw [csSup_pair, max_eq_right hlt]
        have hinf : sInf (B j) = pt j := by
          dsimp only [B]
          rw [csInf_pair, min_eq_left hlt]
        rw [hsup, hinf]
        linarith [hpt_le j]
      · have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 \ ⋃ j : Fin K, B j :=
          ⟨⟨le_rfl, zero_le_one⟩, by simp only [Set.mem_iUnion, not_exists]; exact h0_notB⟩
        have h1mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 \ ⋃ j : Fin K, B j :=
          ⟨⟨zero_le_one, le_rfl⟩, by simp only [Set.mem_iUnion, not_exists]; exact h1_notB⟩
        have hbddA : BddAbove (Set.Icc (0 : ℝ) 1 \ ⋃ j : Fin K, B j) :=
          ⟨1, fun x hx => hx.1.2⟩
        have hbddB : BddBelow (Set.Icc (0 : ℝ) 1 \ ⋃ j : Fin K, B j) :=
          ⟨0, fun x hx => hx.1.1⟩
        have hsup : 1 ≤ sSup (Set.Icc (0 : ℝ) 1 \ ⋃ j : Fin K, B j) := le_csSup hbddA h1mem
        have hinf : sInf (Set.Icc (0 : ℝ) 1 \ ⋃ j : Fin K, B j) ≤ 0 := csInf_le hbddB h0mem
        linarith
    have hsum_ge : (m : ℝ) * (1 / 3 : ℝ) ≤ ∑ i : Fin m, (sSup (A i) - sInf (A i)) := by
      calc (m : ℝ) * (1 / 3 : ℝ) = ∑ _i : Fin m, (1 / 3 : ℝ) := by simp
        _ ≤ ∑ i : Fin m, (sSup (A i) - sInf (A i)) := Finset.sum_le_sum fun i _ => hdiam i
    have hm_eq : (m : ℝ) = (K : ℝ) + 1 := by dsimp only [m]; push_cast; rfl
    have hVle : V ≤ max V 0 := le_max_left V 0
    linarith

end OMA.P_mo_234251

theorem OMA.solution : type_of% @OMA.S_mo_234251.main :=
  OMA.P_mo_234251.solution

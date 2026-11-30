import OMAStatements.S_mo_481641
import Mathlib

open OMA.S_mo_481641

theorem OMA.mo481641_sq {k : ℕ} (F G : Finset (Fin (k + 1))) (hF : F.Nonempty) (hFG : F ⊆ G) :
    ∑ i, (bary F i - bary G i) ^ 2 = 1 / (F.card : ℝ) - 1 / (G.card : ℝ) := by
  have hpt : ∀ i, (bary F i - bary G i) ^ 2 =
      (if i ∈ F then (1 / (F.card : ℝ) - 1 / (G.card : ℝ)) ^ 2 else 0) +
        (if i ∈ G \ F then (1 / (G.card : ℝ)) ^ 2 else 0) := by
    intro i
    unfold bary
    by_cases h1 : i ∈ F
    · have h2 : i ∈ G := hFG h1
      simp [h1, h2]
    · by_cases h2 : i ∈ G
      · simp [h1, h2]
      · simp [h1, h2]
  rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_add_distrib, Finset.sum_ite_mem,
    Finset.sum_ite_mem, Finset.univ_inter, Finset.univ_inter, Finset.sum_const, Finset.sum_const,
    Finset.card_sdiff_of_subset hFG]
  have ha : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
  have hle : F.card ≤ G.card := Finset.card_le_card hFG
  have hb : (0 : ℝ) < G.card := by exact_mod_cast lt_of_lt_of_le hF.card_pos hle
  simp only [nsmul_eq_mul]
  rw [Nat.cast_sub hle]
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_481641.main := by
  intro k hk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hcard : ∀ G : Finset (Fin (k + 1)), G.card ≤ k + 1 := fun G => by
    simpa using Finset.card_le_univ G
  have key : ∀ F G : Finset (Fin (k + 1)), F.Nonempty → F ⊂ G →
      edgeLen F G = Real.sqrt (1 / (F.card : ℝ) - 1 / (G.card : ℝ)) := by
    intro F G hF hFG
    unfold edgeLen
    rw [OMA.mo481641_sq F G hF hFG.subset]
  refine ⟨?_, ?_, ?_⟩
  · intro F G hF hFG
    rw [key F G hF hFG]
    have hlt : F.card < G.card := Finset.card_lt_card hFG
    have ha1 : 1 ≤ F.card := hF.card_pos
    have hbk : G.card ≤ k + 1 := hcard G
    have hak : F.card ≤ k := by omega
    have ha : (1 : ℝ) ≤ F.card := by exact_mod_cast ha1
    have hab : (F.card : ℝ) + 1 ≤ G.card := by exact_mod_cast hlt
    have hak' : (F.card : ℝ) ≤ k := by exact_mod_cast hak
    have hbk' : (G.card : ℝ) ≤ k + 1 := by exact_mod_cast hbk
    have hb : (0 : ℝ) < G.card := by linarith
    have ha0 : (0 : ℝ) < F.card := by linarith
    constructor
    · rw [show (1 : ℝ) / Real.sqrt ((k : ℝ) * (k + 1)) = Real.sqrt (1 / ((k : ℝ) * (k + 1))) by
        rw [Real.sqrt_div' 1 (by positivity), Real.sqrt_one]]
      apply Real.sqrt_le_sqrt
      rw [div_sub_div _ _ (ne_of_gt ha0) (ne_of_gt hb), div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (F.card : ℝ) * G.card ≤ k * (k + 1) := mul_le_mul hak' hbk' (le_of_lt hb) (by linarith)
      have hkk : (0 : ℝ) ≤ k * (k + 1) := by positivity
      have h2 : (k : ℝ) * (k + 1) ≤ ((G.card : ℝ) - F.card) * (k * (k + 1)) := by nlinarith
      nlinarith
    · apply Real.sqrt_le_sqrt
      rw [div_sub_div _ _ (ne_of_gt ha0) (ne_of_gt hb), div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : ((G.card : ℝ) - F.card) * (k + 1) ≤ ((G.card : ℝ) - 1) * (k + 1) := by nlinarith
      have h2 : ((G.card : ℝ) - 1) * (k + 1) ≤ (G.card : ℝ) * k := by nlinarith
      have h3 : (G.card : ℝ) * k ≤ k * ((F.card : ℝ) * G.card) := by nlinarith [mul_nonneg hb.le (by linarith : (0:ℝ) ≤ k)]
      nlinarith
  · refine ⟨{0}, Finset.univ, by simp, ?_, ?_⟩
    · rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_univ _, ?_⟩
      intro h
      have := congrArg Finset.card h
      simp at this
      omega
    · rw [key _ _ (by simp)]
      · congr 1
        simp
        field_simp
        ring
      · rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_univ _, ?_⟩
        intro h
        have := congrArg Finset.card h
        simp at this
        omega
  · have hne : (Finset.univ.erase (0 : Fin (k + 1))).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp
      omega
    have hss : Finset.univ.erase (0 : Fin (k + 1)) ⊂ Finset.univ := Finset.erase_ssubset (Finset.mem_univ _)
    refine ⟨Finset.univ.erase 0, Finset.univ, hne, hss, ?_⟩
    rw [key _ _ hne hss, Finset.card_erase_of_mem (Finset.mem_univ _)]
    rw [show (1 : ℝ) / Real.sqrt ((k : ℝ) * (k + 1)) = Real.sqrt (1 / ((k : ℝ) * (k + 1))) by
        rw [Real.sqrt_div' 1 (by positivity), Real.sqrt_one]]
    congr 1
    simp
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    field_simp
    ring

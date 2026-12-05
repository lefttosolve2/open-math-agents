import OMAStatements.S_mo_428037
import Mathlib.Analysis.Subadditive

open Filter Topology

lemma OMA.f_mul_le (σ : ℕ → Bool) (m n : ℕ) :
    OMA.S_mo_428037.f σ (m + n) ≤ OMA.S_mo_428037.f σ m * OMA.S_mo_428037.f σ n := by
  unfold OMA.S_mo_428037.f
  rw [← Set.ncard_prod]
  apply Set.ncard_le_ncard_of_injOn
    (fun w : Fin (m + n) → Bool => ((fun i : Fin m => w (Fin.castAdd n i)),
      (fun j : Fin n => w (Fin.natAdd m j))))
  · rintro w ⟨k, hk⟩
    refine ⟨⟨k, fun i => ?_⟩, ⟨k + m, fun j => ?_⟩⟩
    · simp [hk]
    · simp [hk, Nat.add_assoc]
  · intro w₁ _ w₂ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    funext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · exact congrFun h1 a
    · exact congrFun h2 b

lemma OMA.f_pos (σ : ℕ → Bool) (k : ℕ) : 0 < OMA.S_mo_428037.f σ k := by
  unfold OMA.S_mo_428037.f
  apply Set.ncard_pos (Set.toFinite _) |>.mpr
  exact ⟨fun i => σ (0 + i), 0, fun i => rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_428037.main := by
  intro σ
  have hsub : Subadditive (fun k : ℕ => Real.logb 2 (OMA.S_mo_428037.f σ k)) := by
    intro m n
    have h1 : (0 : ℝ) < OMA.S_mo_428037.f σ m := by exact_mod_cast OMA.f_pos σ m
    have h2 : (0 : ℝ) < OMA.S_mo_428037.f σ n := by exact_mod_cast OMA.f_pos σ n
    have h3 : (0 : ℝ) < OMA.S_mo_428037.f σ (m + n) := by exact_mod_cast OMA.f_pos σ (m + n)
    rw [← Real.logb_mul h1.ne' h2.ne']
    apply Real.logb_le_logb_of_le (by norm_num) h3
    exact_mod_cast OMA.f_mul_le σ m n
  refine ⟨hsub.lim, hsub.tendsto_lim ⟨0, ?_⟩⟩
  rintro _ ⟨k, rfl⟩
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Real.logb_nonneg (by norm_num)
  exact_mod_cast OMA.f_pos σ k

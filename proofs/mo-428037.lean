import OMAStatements.S_mo_428037
import Mathlib

namespace OMA.S_mo_428037

lemma f_pos (σ : ℕ → Bool) (k : ℕ) : 1 ≤ f σ k := by
  unfold f
  have hne : {w : Fin k → Bool | ∃ n : ℕ, ∀ i : Fin k, w i = σ (n + i)}.Nonempty :=
    ⟨fun i => σ (0 + i), 0, fun i => rfl⟩
  exact (Set.ncard_pos (Set.toFinite _)).mpr hne

lemma f_mul (σ : ℕ → Bool) (m n : ℕ) : f σ (m + n) ≤ f σ m * f σ n := by
  unfold f
  rw [← Set.ncard_prod]
  apply Set.ncard_le_ncard_of_injOn
    (fun w : Fin (m + n) → Bool => (fun i => w (Fin.castAdd n i), fun i => w (Fin.natAdd m i)))
  · rintro w ⟨a, ha⟩
    refine ⟨⟨a, fun i => ?_⟩, ⟨a + m, fun i => ?_⟩⟩
    · simpa using ha (Fin.castAdd n i)
    · have := ha (Fin.natAdd m i)
      simpa [add_assoc] using this
  · intro w _ w' _ h
    simp only [Prod.mk.injEq] at h
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact congrFun h.1 j
    · exact congrFun h.2 j

end OMA.S_mo_428037

open OMA.S_mo_428037 in
theorem OMA.solution : type_of% @OMA.S_mo_428037.main := by
  intro σ
  have hsub : Subadditive (fun k : ℕ => Real.logb 2 (f σ k)) := by
    intro m n
    have h1 := f_pos σ m
    have h2 := f_pos σ n
    have h3 := f_pos σ (m + n)
    have hm : (0 : ℝ) < f σ m := by exact_mod_cast h1
    have hn : (0 : ℝ) < f σ n := by exact_mod_cast h2
    show Real.logb 2 (f σ (m + n)) ≤ Real.logb 2 (f σ m) + Real.logb 2 (f σ n)
    rw [← Real.logb_mul hm.ne' hn.ne']
    exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast h3)
      (by exact_mod_cast f_mul σ m n)
  have hbdd : BddBelow (Set.range fun n : ℕ => Real.logb 2 (f σ n) / n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    refine div_nonneg ?_ (Nat.cast_nonneg n)
    exact Real.logb_nonneg (by norm_num) (by exact_mod_cast f_pos σ n)
  exact ⟨hsub.lim, hsub.tendsto_lim hbdd⟩

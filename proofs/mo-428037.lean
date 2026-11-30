import OMAStatements.S_mo_428037
import Mathlib.Analysis.Subadditive

-- f(m + n) ≤ f(m) f(n): a word of length m + n is determined by its prefix of length m and
-- its suffix of length n, both occurring words. With f ≥ 1, log f is subadditive and ≥ 0, and
-- Fekete's lemma gives the limit.

namespace OMA.P428037

open OMA.S_mo_428037 Filter Topology

def W (σ : ℕ → Bool) (k : ℕ) : Set (Fin k → Bool) :=
  {w : Fin k → Bool | ∃ n : ℕ, ∀ i : Fin k, w i = σ (n + i)}

theorem f_eq (σ : ℕ → Bool) (k : ℕ) : f σ k = (W σ k).ncard := rfl

theorem f_pos (σ : ℕ → Bool) (k : ℕ) : 1 ≤ f σ k := by
  rw [f_eq, Nat.one_le_iff_ne_zero, Ne, Set.ncard_eq_zero (Set.toFinite _)]
  exact Set.nonempty_iff_ne_empty.1 ⟨fun i => σ (0 + i), 0, fun i => rfl⟩

theorem f_mul (σ : ℕ → Bool) (m n : ℕ) : f σ (m + n) ≤ f σ m * f σ n := by
  rw [f_eq, f_eq, f_eq, ← Set.ncard_prod]
  refine Set.ncard_le_ncard_of_injOn
    (fun w : Fin (m + n) → Bool => ((fun i : Fin m => w (Fin.castAdd n i)),
      (fun j : Fin n => w (Fin.natAdd m j)))) ?_ ?_
  · rintro w ⟨a, ha⟩
    refine ⟨⟨a, fun i => ?_⟩, ⟨a + m, fun j => ?_⟩⟩
    · dsimp only; rw [ha]; rfl
    · dsimp only; rw [ha]; simp only [Fin.val_natAdd]; congr 1; omega
  · intro w _ w' _ h
    simp only [Prod.mk.injEq] at h
    funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · exact congrFun h.1 i
    · exact congrFun h.2 j

end OMA.P428037

open OMA.S_mo_428037 OMA.P428037 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_428037.main := by
  intro σ
  set u : ℕ → ℝ := fun k => Real.log (f σ k) with hu
  have hpos : ∀ k, (1 : ℝ) ≤ f σ k := fun k => by exact_mod_cast f_pos σ k
  have hsub : Subadditive u := by
    intro m n
    simp only [hu]
    rw [← Real.log_mul (by linarith [hpos m]) (by linarith [hpos n])]
    apply Real.log_le_log (by linarith [hpos (m + n)])
    exact_mod_cast f_mul σ m n
  have hbdd : BddBelow (Set.range fun n => u n / n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (Real.log_nonneg (hpos n)) (Nat.cast_nonneg n)
  refine ⟨hsub.lim / Real.log 2, ?_⟩
  have := (hsub.tendsto_lim hbdd).div_const (Real.log 2)
  refine this.congr fun k => ?_
  simp only [hu, Real.logb]
  ring

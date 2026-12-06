import OMAStatements.S_mo_428037
import Mathlib

namespace OMA.S_mo_428037.Proof

open OMA.S_mo_428037

def S (σ : ℕ → Bool) (k : ℕ) : Set (Fin k → Bool) :=
  {w : Fin k → Bool | ∃ n : ℕ, ∀ i : Fin k, w i = σ (n + i)}

theorem f_eq (σ : ℕ → Bool) (k : ℕ) : f σ k = (S σ k).ncard := rfl

theorem one_le (σ : ℕ → Bool) (k : ℕ) : 1 ≤ f σ k := by
  rw [f_eq, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Set.ncard_pos (Set.toFinite _)]
  exact ⟨fun i => σ (0 + i), 0, fun i => rfl⟩

theorem mul_le (σ : ℕ → Bool) (m n : ℕ) : f σ (m + n) ≤ f σ m * f σ n := by
  rw [f_eq, f_eq, f_eq, ← Set.ncard_prod]
  refine Set.ncard_le_ncard_of_injOn
    (fun w => ((fun i => w (Fin.castAdd n i)), (fun j => w (Fin.natAdd m j)))) ?_ ?_
    (Set.toFinite _)
  · rintro w ⟨N, hN⟩
    refine ⟨⟨N, fun i => ?_⟩, ⟨N + m, fun j => ?_⟩⟩
    · simp only [hN, Fin.coe_castAdd]
    · simp only [hN, Fin.coe_natAdd, add_assoc]
  · intro w _ w' _ h
    simp only [Prod.mk.injEq] at h
    funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · exact congrFun h.1 i
    · exact congrFun h.2 j

end OMA.S_mo_428037.Proof

open OMA.S_mo_428037 OMA.S_mo_428037.Proof Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_428037.main := by
  intro σ
  let u : ℕ → ℝ := fun k => Real.logb 2 (f σ k)
  have hpos : ∀ k, (0 : ℝ) < f σ k := fun k => by exact_mod_cast one_le σ k
  have hsub : Subadditive u := by
    intro m n
    simp only [u]
    rw [← Real.logb_mul (hpos m).ne' (hpos n).ne']
    apply Real.logb_le_logb_of_le (by norm_num) (hpos _)
    exact_mod_cast mul_le σ m n
  have hbdd : BddBelow (Set.range fun n => u n / n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    apply div_nonneg _ (Nat.cast_nonneg n)
    exact Real.logb_nonneg (by norm_num) (by exact_mod_cast one_le σ n)
  exact ⟨_, hsub.tendsto_lim hbdd⟩

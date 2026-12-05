import OMAStatements.S_mo_428037
import Mathlib
open OMA.S_mo_428037
open Filter Topology
namespace OMAAux_S_mo_428037
open Filter Topology
theorem main_aux :
    ∀ σ : ℕ → Bool, ∃ L : ℝ,
      Tendsto (fun k : ℕ => Real.logb 2 (f σ k) / k) atTop (𝓝 L)  := by
  intro σ
  have hfin : ∀ k, {w : Fin k → Bool | ∃ n : ℕ, ∀ i : Fin k, w i = σ (n + i)}.Finite :=
    fun k => Set.toFinite _
  have hpos : ∀ k, 0 < f σ k := by
    intro k
    exact (Set.ncard_pos (hfin k)).mpr ⟨fun i => σ (0 + i), 0, fun _ => rfl⟩
  have hsub : ∀ m n, f σ (m + n) ≤ f σ m * f σ n := by
    intro m n
    unfold f
    rw [← Set.ncard_prod]
    refine Set.ncard_le_ncard_of_injOn
      (fun w => (fun i => w (Fin.castAdd n i), fun j => w (Fin.natAdd m j))) ?_ ?_
      ((hfin m).prod (hfin n))
    · rintro w ⟨a, ha⟩
      refine ⟨⟨a, fun i => by simpa using ha (Fin.castAdd n i)⟩, ⟨a + m, fun j => ?_⟩⟩
      have := ha (Fin.natAdd m j)
      simpa [add_assoc] using this
    · intro w1 _ w2 _ h
      funext i
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      induction i using Fin.addCases with
      | left i => exact congrFun h1 i
      | right j => exact congrFun h2 j
  let u : ℕ → ℝ := fun k => Real.logb 2 (f σ k)
  have hu : Subadditive u := by
    intro m n
    have h1 : (0:ℝ) < f σ m := by exact_mod_cast hpos m
    have h2 : (0:ℝ) < f σ n := by exact_mod_cast hpos n
    have h3 : (0:ℝ) < f σ (m + n) := by exact_mod_cast hpos (m + n)
    simp only [u]
    rw [← Real.logb_mul h1.ne' h2.ne']
    exact Real.logb_le_logb_of_le one_lt_two h3 (by exact_mod_cast hsub m n)
  have hbdd : BddBelow (Set.range fun n => u n / n) := by
    refine ⟨0, ?_⟩
    rintro x ⟨n, rfl⟩
    refine div_nonneg (Real.logb_nonneg one_lt_two ?_) (Nat.cast_nonneg n)
    exact_mod_cast hpos n
  exact ⟨_, hu.tendsto_lim hbdd⟩
end OMAAux_S_mo_428037

theorem OMA.solution : type_of% @OMA.S_mo_428037.main := by exact @OMAAux_S_mo_428037.main_aux

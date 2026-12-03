import OMAStatements.S_mo_428037
import Mathlib.Analysis.Subadditive
import Mathlib.Tactic.Positivity

open OMA.S_mo_428037

theorem OMA.solution : type_of% @OMA.S_mo_428037.main := by
  intro σ
  let S (k : ℕ) : Set (Fin k → Bool) := {w | ∃ n : ℕ, ∀ i : Fin k, w i = σ (n+i)}
  have hpos (k : ℕ) : 0 < f σ k := by
    change 0 < (S k).ncard
    exact (Set.ncard_pos (s := S k)).mpr ⟨fun i => σ (0+i), 0, fun _ => rfl⟩
  have hmul (a b : ℕ) : f σ (a+b) ≤ f σ a * f σ b := by
    let split : S (a+b) → S a × S b := fun ⟨w, hw⟩ =>
      ⟨⟨fun i => w (Fin.castAdd b i), by
          obtain ⟨n, hn⟩ := hw
          exact ⟨n, fun i => hn (Fin.castAdd b i)⟩⟩,
        ⟨fun i => w (Fin.natAdd a i), by
          obtain ⟨n, hn⟩ := hw
          refine ⟨n+a, fun i => ?_⟩
          simpa only [Fin.val_natAdd, Nat.add_assoc] using hn (Fin.natAdd a i)⟩⟩
    have hinj : Function.Injective split := by
      intro u v he
      apply Subtype.ext
      funext i
      refine Fin.addCases ?_ ?_ i
      · intro j
        exact congrArg (fun w : S a × S b => w.1.val j) he
      · intro j
        exact congrArg (fun w : S a × S b => w.2.val j) he
    change (S (a+b)).ncard ≤ (S a).ncard * (S b).ncard
    simpa only [Nat.card_prod, Nat.card_coe_set_eq] using Nat.card_le_card_of_injective split hinj
  have hsub : Subadditive (fun n => Real.logb 2 (f σ n : ℝ)) := by
    intro a b
    have hpa : 0 < (f σ a : ℝ) := by exact_mod_cast hpos a
    have hpb : 0 < (f σ b : ℝ) := by exact_mod_cast hpos b
    rw [← Real.logb_mul hpa.ne' hpb.ne']
    apply Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hpos (a+b))
    exact_mod_cast hmul a b
  refine ⟨hsub.lim, hsub.tendsto_lim ?_⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact div_nonneg (Real.logb_nonneg (by norm_num) (by exact_mod_cast hpos k)) (by positivity)

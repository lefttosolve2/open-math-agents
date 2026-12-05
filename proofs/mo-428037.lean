import OMAStatements.S_mo_428037
import Mathlib.Analysis.Subadditive

namespace OMA.P_mo_428037

open OMA.S_mo_428037 Filter Topology

private def words (σ : ℕ → Bool) (k : ℕ) : Set (Fin k → Bool) :=
  {w | ∃ n : ℕ, ∀ i : Fin k, w i = σ (n + i)}

private lemma f_pos (σ : ℕ → Bool) (k : ℕ) : 0 < f σ k := by
  unfold f
  have hne : (words σ k).Nonempty := ⟨fun i => σ i, 0, fun i => by simp⟩
  exact Set.ncard_pos (Set.toFinite _) |>.mpr hne

private lemma f_submul (σ : ℕ → Bool) (k m : ℕ) : f σ (k + m) ≤ f σ k * f σ m := by
  unfold f
  let split : (Fin (k + m) → Bool) → (Fin k → Bool) × (Fin m → Bool) :=
    fun w => (fun i => w (Fin.castAdd m i), fun j => w (Fin.natAdd k j))
  have hinj : Function.Injective split := by
    intro w₁ w₂ h
    funext idx
    refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
    · exact congrFun (congrArg Prod.fst h) i
    · exact congrFun (congrArg Prod.snd h) j
  have hmaps : Set.MapsTo split (words σ (k + m)) (words σ k ×ˢ words σ m) := by
    rintro w ⟨n, hn⟩
    refine ⟨⟨n, fun i => by simpa [split] using hn (Fin.castAdd m i)⟩,
      ⟨n + k, fun j => by
        have := hn (Fin.natAdd k j)
        simpa [split, Nat.add_assoc] using this⟩⟩
  have hle : (words σ (k + m)).ncard ≤ (words σ k ×ˢ words σ m).ncard := by
    have h1 : (split '' words σ (k + m)).ncard = (words σ (k + m)).ncard :=
      Set.ncard_image_of_injective _ hinj
    rw [← h1]
    exact Set.ncard_le_ncard (Set.image_subset_iff.mpr hmaps) (Set.toFinite _)
  have hprod : (words σ k ×ˢ words σ m).ncard = (words σ k).ncard * (words σ m).ncard :=
    Set.ncard_prod
  exact hle.trans_eq hprod

theorem solution : type_of% @OMA.S_mo_428037.main := by
  intro σ
  let a : ℕ → ℝ := fun k => Real.logb 2 (f σ k)
  have ha_nn : ∀ k, 0 ≤ a k := fun k => by
    apply Real.logb_nonneg one_lt_two
    exact_mod_cast f_pos σ k
  have hsub : Subadditive a := by
    intro k m
    have hk : (0 : ℝ) < f σ k := Nat.cast_pos.mpr (f_pos σ k)
    have hm : (0 : ℝ) < f σ m := Nat.cast_pos.mpr (f_pos σ m)
    have hkm : (0 : ℝ) < f σ (k + m) := Nat.cast_pos.mpr (f_pos σ (k + m))
    have hle : (f σ (k + m) : ℝ) ≤ (f σ k : ℝ) * (f σ m : ℝ) := by
      exact_mod_cast f_submul σ k m
    calc a (k + m) = Real.logb 2 (f σ (k + m)) := rfl
      _ ≤ Real.logb 2 ((f σ k : ℝ) * (f σ m : ℝ)) :=
          Real.logb_le_logb_of_le one_lt_two hkm hle
      _ = Real.logb 2 (f σ k) + Real.logb 2 (f σ m) :=
          Real.logb_mul hk.ne' hm.ne'
  have hbdd : BddBelow (Set.range fun n : ℕ => a n / n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (ha_nn n) (Nat.cast_nonneg n)
  exact ⟨hsub.lim, hsub.tendsto_lim hbdd⟩

end OMA.P_mo_428037

theorem OMA.solution : type_of% @OMA.S_mo_428037.main :=
  OMA.P_mo_428037.solution

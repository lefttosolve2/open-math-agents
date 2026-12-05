import OMAReductions.R_Bloch_blochConstant_exact_value_R1_H2_R1

/-!
Bridge step: if every normalized holomorphic map (`f 0 = 0`, `deriv f 0 = 1`) on the unit disk
covers a schlicht disk of every radius `B` in `(0, C)`, where `C` is the Ahlfors–Grunsky constant,
then `C ≤ Bloch.blochConstant`. Translating `f` to `f - f 0` shows every such `B` lies in the set
defining the Bloch constant; that set is bounded above by `1` (test `f = id`) and contains `0`, so
its supremum is at least `C`.
-/

namespace BlochBridgeR1H2R1H1

open Metric Set

/-- The set whose supremum is the Bloch constant. -/
def blochSet : Set ℝ :=
  {B : ℝ | ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → deriv f 0 = 1 →
    ∃ S, IsOpen S ∧ S ⊆ ball 0 1 ∧ ∃ x, f '' S = ball x B ∧ InjOn f S}

lemma zero_mem : (0 : ℝ) ∈ blochSet :=
  fun _ _ _ => ⟨∅, isOpen_empty, empty_subset _, 0, by simp, injOn_empty _⟩

lemma bdd : BddAbove blochSet := by
  refine ⟨1, fun B hB => ?_⟩
  obtain ⟨S, -, hS, x, hball, -⟩ := hB id differentiableOn_id (by simp)
  simp only [image_id] at hball
  by_cases hpos : (0 : ℝ) < B
  · exact Bloch.radius_le_of_ball_subset_ball (𝕜 := ℂ) hpos (hball ▸ hS)
  · linarith

lemma mem_of_normalized {B : ℝ}
    (h : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → f 0 = 0 → deriv f 0 = 1 →
      ∃ S, IsOpen S ∧ S ⊆ ball 0 1 ∧ ∃ x, f '' S = ball x B ∧ InjOn f S) :
    B ∈ blochSet := by
  intro f hf hd
  obtain ⟨S, hSo, hS, x, hball, hinj⟩ :=
    h (fun z => f z - f 0) (hf.sub_const _) (by simp) (by rw [deriv_sub_const]; exact hd)
  refine ⟨S, hSo, hS, x + f 0, ?_, fun a ha b hb hab => hinj ha hb (by simp [hab])⟩
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have : f z - f 0 ∈ ball x B := hball ▸ mem_image_of_mem _ hz
    rw [mem_ball, dist_eq_norm] at this ⊢
    rwa [show f z - (x + f 0) = f z - f 0 - x by ring]
  · intro hw
    have : w - f 0 ∈ ball x B := by
      rw [mem_ball, dist_eq_norm] at hw ⊢
      rwa [show w - f 0 - x = w - (x + f 0) by ring]
    rw [← hball] at this
    obtain ⟨z, hz, hzw⟩ := this
    exact ⟨z, hz, by simpa using hzw⟩

end BlochBridgeR1H2R1H1

open BlochBridgeR1H2R1H1 in
theorem OMA.solution : OMA.R_Bloch_blochConstant_exact_value_R1_H2_R1.H1 := by
  intro h
  show _ ≤ sSup blochSet
  set C := Real.Gamma (1 / 3) * Real.Gamma (11 / 12) /
      (Real.Gamma (1 / 4) * Real.sqrt (1 + Real.sqrt 3)) with hC
  by_contra hlt
  rw [not_le] at hlt
  have h0 : 0 ≤ sSup blochSet := le_csSup bdd zero_mem
  have hB : (sSup blochSet + C) / 2 ∈ blochSet :=
    mem_of_normalized (h _ (by linarith) (by linarith))
  have := le_csSup bdd hB
  linarith

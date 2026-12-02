import OMAStatements.S_arxiv_2407_15222
import Mathlib

open Classical in
noncomputable def OMA.W262.aa : OMA.S_arxiv_2407_15222.SpMatrix (OMA.S_arxiv_2407_15222.Genus 1 1) ℚ →
    OMA.S_arxiv_2407_15222.Square (OMA.S_arxiv_2407_15222.Genus 1 1) ℚ → ℂ :=
  fun _ T => if T = 0 then 1 else 0

open Matrix in
open scoped Matrix.Norms.Elementwise in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2407_15222.main) := by
  classical
  intro h
  have key := h 1 1 1 0 Nat.one_pos Nat.one_pos Nat.one_pos ⊤ (fun _ _ => Subgroup.mem_top _)
    (fun _ _ => 0) (fun _ => 1) OMA.W262.aa
  have hfac : ∀ (g : OMA.S_arxiv_2407_15222.SpMatrix (OMA.S_arxiv_2407_15222.Genus 1 1) ℚ) Z,
      OMA.S_arxiv_2407_15222.factor 0 (fun _ _ => 0) g Z = 1 := by
    intro g Z
    simp [OMA.S_arxiv_2407_15222.factor]
  have hmod : OMA.S_arxiv_2407_15222.IsModularForm 1 0 ⊤ (fun _ _ => 0) (fun _ => 1)
      OMA.W262.aa := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h0
      simp at h0
    · intro z _
      exact analyticAt_const
    · intro g Z _
      simp only
      rw [hfac]
      simp
    · intro g _
      refine ⟨1, Nat.one_pos, fun _ => rfl, ?_, ?_⟩
      · intro T hT
        have hT0 : T = 0 := by
          by_contra hc
          simp [OMA.W262.aa, hc] at hT
        subst hT0
        refine ⟨?_, ?_, ?_⟩
        · simpa using (Matrix.PosSemidef.zero)
        · intro a
          exact ⟨0, by simp⟩
        · intro a b
          exact ⟨0, by simp⟩
      · intro Z _
        rw [hfac]
        have : (fun T : OMA.S_arxiv_2407_15222.Square (OMA.S_arxiv_2407_15222.Genus 1 1) ℚ =>
            OMA.W262.aa g T * OMA.S_arxiv_2407_15222.exponential T Z)
            = fun T => if T = 0 then (1 : ℂ) else 0 := by
          funext T
          by_cases hT : T = 0
          · subst hT
            simp [OMA.W262.aa, OMA.S_arxiv_2407_15222.exponential]
          · simp [OMA.W262.aa, hT]
        rw [this]
        simpa using (hasSum_ite_eq (0 : OMA.S_arxiv_2407_15222.Square
          (OMA.S_arxiv_2407_15222.Genus 1 1) ℚ) (1 : ℂ))
  have hE : ∃ E : Finset (OMA.S_arxiv_2407_15222.Square (Fin 1) ℚ), ∀ M,
      OMA.S_arxiv_2407_15222.HalfIntegral M →
      (∀ B ∈ E, ¬ OMA.S_arxiv_2407_15222.SameIndexClass B M) →
      OMA.S_arxiv_2407_15222.JacobiCuspidal (s := 1) (r := 1) 1
        OMA.W262.aa M := by
    refine ⟨{0}, ?_⟩
    intro M _ hB g _ T hTM hT
    have hT0 : T = 0 := by
      by_contra hc
      simp [OMA.W262.aa, hc] at hT
    subst hT0
    exfalso
    apply hB 0 (Finset.mem_singleton_self _)
    refine ⟨1, by simp, ?_⟩
    rw [← hTM]
    ext i j
    simp [Matrix.toBlocks₂₂]
  have hc := key hmod hE 1 (symplecticGroup _ ℚ).one_mem 0 (by simp [OMA.W262.aa])
  have := hc.2 (x := Finsupp.single (Sum.inl 0) (1 : ℚ)) (by simp)
  simp at this

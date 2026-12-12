import OMAStatements.S_mo_236521
import Mathlib

-- Problem: mo-236521
-- Upstream: https://mathoverflow.net/questions/236521
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_236521

variable {T Ω Θ : Type} {m : ℕ} {S : Submodule ℝ (T → Ω → ℝ)}
  {B : T → Ω → Fin m → ℝ}

lemma extractMem {v : T → Fin m → ℝ} {f : T → ℝ} {l : T → Ω → ℝ}
    (h : ∀ t w, l t w = Real.exp (v t ⬝ᵥ B t w + f t))
    (hl : (fun t w => Real.log (l t w)) ∈ S)
    (hf : (fun t (_ : Ω) => f t) ∈ S) :
    (fun t w => v t ⬝ᵥ B t w) ∈ S := by
  simpa only [Pi.sub_def, h, Real.log_exp, add_sub_cancel_right] using S.sub_mem hl hf

lemma spanMem {g : Θ → Fin m → ℝ}
    (h : ∀ a, (fun t w => g a ⬝ᵥ B t w) ∈ S)
    {x : Fin m → ℝ} (hx : x ∈ Submodule.span ℝ (Set.range g)) :
    (fun t w => x ⬝ᵥ B t w) ∈ S := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    exact h a
  | zero =>
    simp only [zero_dotProduct]
    exact S.zero_mem
  | add y z _ _ hy hz =>
    simp only [add_dotProduct]
    exact S.add_mem hy hz
  | smul a y _ hy =>
    simp only [smul_dotProduct]
    exact S.smul_mem a hy

end OMA.Aux_mo_236521

open OMA.Aux_mo_236521

theorem OMA.solution : type_of% @OMA.S_mo_236521.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro T Ω Θ m S g B f L h hl hf
    let V := Submodule.span ℝ (Set.range g)
    have hg : ∀ a, g a ∈ V := fun a => Submodule.subset_span (Set.mem_range_self a)
    let u : Θ → V := fun a => ⟨g a, hg a⟩
    let b := Module.finBasis ℝ V
    have hu : Submodule.span ℝ (Set.range u) = ⊤ :=
      (Submodule.span_range_subtype_eq_top_iff V hg).2 rfl
    refine ⟨Module.finrank ℝ V, by simpa using V.finrank_le,
      b.equivFun ∘ u, fun t w i => (b i).val ⬝ᵥ B t w, ?_, ?_, ?_⟩
    · intro t a w
      rw [h]
      have he := congrArg V.subtype (b.sum_equivFun (u a))
      rw [map_sum] at he
      have hd := congrArg (fun x => x ⬝ᵥ B t w) he
      simp only [map_smul, sum_dotProduct, smul_dotProduct, smul_eq_mul] at hd
      exact congrArg (fun x => Real.exp (x + f t a)) hd.symm
    · intro i
      apply spanMem (g := g) _ (b i).property
      intro a
      exact extractMem (v := fun _ => g a) (f := fun t => f t a)
        (l := fun t => L t a) (fun t => h t a) (hl a) (hf a)
    · have he := Submodule.map_span b.equivFun.toLinearMap (Set.range u)
      rw [hu, Submodule.map_top, LinearMap.range_eq_top.mpr b.equivFun.surjective,
        ← Set.range_comp] at he
      exact he.symm
  · intro T Ω Θ m S g B f L h hl hf hg j
    have hj : Pi.single j (1 : ℝ) ∈ Submodule.span ℝ (Set.range g) := by
      rw [hg]
      exact Submodule.mem_top
    have hm : ∀ a, (fun t w => g a ⬝ᵥ B t w) ∈ S := fun a =>
      extractMem (v := fun _ => g a) (f := fun t => f t a)
        (l := fun t => L t a) (fun t => h t a) (hl a) (hf a)
    simpa only [single_dotProduct, one_mul] using spanMem hm hj
  · intro T Ω Θ m k S g B f L a h hl hf hg
    choose c hc using fun t x => (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hg t x)
    refine ⟨c, fun t w i => g t (a i) ⬝ᵥ B t w, ?_, ?_⟩
    · intro t x w
      rw [h]
      have hd := congrArg (fun y => y ⬝ᵥ B t w) (hc t x)
      simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul] at hd
      exact congrArg (fun y => Real.exp (y + f t x)) hd.symm
    · intro i
      exact extractMem (v := fun t => g t (a i)) (f := fun t => f t (a i))
        (l := fun t => L t (a i)) (fun t => h t (a i)) (hl (a i)) (hf (a i))

import OMAStatements.S_mo_504605
import Mathlib
open OMA.S_mo_504605
theorem OMA.solution : type_of% @OMA.S_mo_504605.main := by
  have R (a b : Square) : Reaches a b ↔ a ≤ b := ⟨fun ⟨γ, ⟨_, hm⟩, h0, h1⟩ => h0 ▸ h1 ▸ hm (show (0:ℝ) ≤ 1 by norm_num), fun h => ⟨fun t => (a.1 ⊔ (b.1 ⊓ t), a.2 ⊔ (b.2 ⊓ t)), ⟨by fun_prop, fun s t h => ⟨sup_le_sup_left (inf_le_inf_left _ h) _, sup_le_sup_left (inf_le_inf_left _ h) _⟩⟩, by ext <;> simp [endpoint0, a.1.2.1, a.2.2.1, b.1.2.1, b.2.2.1], by ext <;> simp [endpoint1, a.1.2.2, a.2.2.2, b.1.2.2, b.2.2.2, h.1, h.2]⟩⟩
  have M (g : Square → Square) (hg : ∀ γ, Directed γ → Directed (g ∘ γ)) : Monotone g := fun a b h =>
    let ⟨γ, hd, h0, h1⟩ := (R a b).2 h; (R _ _).1 ⟨g ∘ γ, hg γ hd, congrArg g h0, congrArg g h1⟩
  let p : Square := (⟨1 / 4, by norm_num⟩, S_mo_504605.midpoint)
  have U (g : Square → Square) (hm : Monotone g) (h1 : g (p.1, endpoint0) = (p.1, endpoint0)) (h2 : g (endpoint0, p.2) = (endpoint0, p.2)) : p ≤ g p :=
    ⟨(h1 ▸ hm (show (p.1, endpoint0) ≤ p from ⟨le_rfl, p.2.2.1⟩)).1, (h2 ▸ hm (show (endpoint0, p.2) ≤ p from ⟨p.1.2.1, le_rfl⟩)).2⟩
  refine ⟨R, p, by norm_num [S_mo_504605.interior, S_mo_504605.midpoint, p], fun h => by norm_num [p, center, S_mo_504605.midpoint, Prod.ext_iff] at h, fun ⟨f, hf, hg, hfix, hfp⟩ => ?_⟩
  have := le_antisymm (by simpa using M f hf (U f.symm (M _ hg) (by rw [f.symm_apply_eq, hfix _ (by simp [boundary, endpoint0])]) (by rw [f.symm_apply_eq, hfix _ (by simp [boundary, endpoint0])]))) (U f (M f hf) (hfix _ (by simp [boundary, endpoint0])) (hfix _ (by simp [boundary, endpoint0])))
  rw [hfp] at this
  norm_num [p, center, S_mo_504605.midpoint, Prod.ext_iff] at this

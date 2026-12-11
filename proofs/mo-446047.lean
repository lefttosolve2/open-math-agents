import OMAStatements.S_mo_446047

theorem OMA.solution : type_of% @OMA.S_mo_446047.main := by
  intro K V Y _ _ _ _ _ _ _ _ O₁ O₂ W hO _ _ P B hB hPO₁ hPO₂ hBO₂ U x t
  have hker : U ≤ LinearMap.ker (W.mkQ.comp ((B x).comp O₁.subtype)) := by
    intro a ha
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hBO₂ x a.1 ha
  let L : (O₁ ⧸ U) →ₗ[K] (Y ⧸ W) := U.liftQ (W.mkQ.comp ((B x).comp O₁.subtype)) hker
  let M : V → O₂ →ₗ[K] W := fun z => ((B z).comp O₂.subtype).codRestrict W (fun b => hBO₂ z b.1 b.2)
  have hL_eq : ∀ a : O₁, L (U.mkQ a) = W.mkQ (B x a) := fun a => rfl
  have hM_eq : ∀ (z : V) (b : O₂), ((M z b : W) : Y) = B z b := fun _ _ => rfl
  have hP_xa : ∀ a : O₁, W.mkQ (P (x + a)) = W.mkQ (P x) + L (U.mkQ a) := by
    intro a
    have h1 : P (x + a) = P x + P a + B x a := by
      have := hB x a
      abel_nf at this ⊢
      rw [this]
      abel
    rw [h1, map_add, map_add, hL_eq]
    have hPa : W.mkQ (P a) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr (hPO₁ a a.2)
    rw [hPa, add_zero]
  have hP_xab : ∀ (a : O₁) (b : O₂), P (x + a + b) = P (x + a) + (M (x + a) b : Y) := by
    intro a b
    rw [hM_eq]
    have h1 := hB (x + a) b
    have h2 := hPO₂ b b.2
    rw [h2, sub_zero] at h1
    rw [h1]
    abel
  refine ⟨L, M, hL_eq, hM_eq, hP_xa, hP_xab, ?_⟩
  constructor
  · rintro ⟨s, hs, hPs⟩
    refine ⟨⟨s - x, hs⟩, ?_, 0, ?_, ⟨0, map_zero _⟩⟩
    · have hxs : x + (s - x) = s := add_sub_cancel x s
      have h3 := hP_xa ⟨s - x, hs⟩
      change W.mkQ (P (x + (s - x))) = W.mkQ (P x) + L (U.mkQ ⟨s - x, hs⟩) at h3
      rw [hxs, hPs] at h3
      rw [map_sub, h3]
      abel
    · have hxs : x + (s - x) = s := add_sub_cancel x s
      change (0 : Y) = t - P (x + (s - x))
      rw [hxs, hPs, sub_self]
  · rintro ⟨a, _, w, hw, ⟨b, hb⟩⟩
    refine ⟨x + a + b, ?_, ?_⟩
    · have hsub : x + (a : V) + (b : V) - x = (a : V) + (b : V) := by abel
      rw [hsub]
      exact O₁.add_mem a.2 (hO b.2)
    · rw [hP_xab a b, hb, hw]
      abel

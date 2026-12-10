import OMAStatements.S_mo_414384
import Mathlib

open OMA.S_mo_414384 in
theorem OMA.solution : type_of% @OMA.S_mo_414384.main := by
  let ev : F → Prop := fun f => F.rec (motive := fun _ => Prop) (fun _ => True) False True
    (fun _ p => ¬ p) (fun _ _ p q => p ∧ q) (fun _ _ p q => p ∨ q) f
  have sound : ∀ Γ Δ, PK Γ Δ → (∀ a ∈ Γ, ev a) → ∃ b ∈ Δ, ev b := by
    intro Γ Δ h
    induction h with
    | bot => intro hΓ; exact absurd (hΓ _ (List.mem_singleton_self _)) id
    | top => intro _; exact ⟨_, List.mem_singleton_self _, trivial⟩
    | id n => intro hΓ; exact ⟨_, List.mem_singleton_self _, hΓ _ (List.mem_singleton_self _)⟩
    | exL hp _ ih => intro hΓ; exact ih (fun a ha => hΓ a (hp.mem_iff.1 ha))
    | exR hp _ ih => intro hΓ; obtain ⟨b, hb, hbv⟩ := ih hΓ; exact ⟨b, hp.mem_iff.1 hb, hbv⟩
    | wkL _ ih => intro hΓ; exact ih (fun a ha => hΓ a (List.mem_cons_of_mem _ ha))
    | wkR _ ih => intro hΓ; obtain ⟨b, hb, hbv⟩ := ih hΓ; exact ⟨b, List.mem_cons_of_mem _ hb, hbv⟩
    | ctrL _ ih =>
      intro hΓ; apply ih
      intro a ha
      simp only [List.mem_cons] at ha
      rcases ha with rfl | rfl | ha
      · exact hΓ _ List.mem_cons_self
      · exact hΓ _ List.mem_cons_self
      · exact hΓ a (List.mem_cons_of_mem _ ha)
    | ctrR _ ih =>
      intro hΓ; obtain ⟨b, hb, hbv⟩ := ih hΓ
      simp only [List.mem_cons] at hb
      rcases hb with rfl | rfl | hb
      · exact ⟨_, List.mem_cons_self, hbv⟩
      · exact ⟨_, List.mem_cons_self, hbv⟩
      · exact ⟨b, List.mem_cons_of_mem _ hb, hbv⟩
    | @negL Γ Δ a _ ih =>
      intro hΓ
      obtain ⟨b, hb, hbv⟩ := ih (fun x hx => hΓ x (List.mem_cons_of_mem _ hx))
      rcases List.mem_cons.1 hb with rfl | hb
      · exact absurd hbv (hΓ _ List.mem_cons_self)
      · exact ⟨b, hb, hbv⟩
    | @negR Γ Δ a _ ih =>
      intro hΓ
      by_cases ha : ev a
      · obtain ⟨b, hb, hbv⟩ := ih (fun x hx => by
          rcases List.mem_cons.1 hx with rfl | hx
          · exact ha
          · exact hΓ x hx)
        exact ⟨b, List.mem_cons_of_mem _ hb, hbv⟩
      · exact ⟨_, List.mem_cons_self, ha⟩
    | @andL₁ Γ Δ a b _ ih =>
      intro hΓ; apply ih
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact (hΓ _ List.mem_cons_self).1
      · exact hΓ x (List.mem_cons_of_mem _ hx)
    | @andL₂ Γ Δ a b _ ih =>
      intro hΓ; apply ih
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact (hΓ _ List.mem_cons_self).2
      · exact hΓ x (List.mem_cons_of_mem _ hx)
    | @andR Γ Δ a b _ _ iha ihb =>
      intro hΓ
      obtain ⟨x, hx, hxv⟩ := iha hΓ
      obtain ⟨y, hy, hyv⟩ := ihb hΓ
      rcases List.mem_cons.1 hx with rfl | hx
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨_, List.mem_cons_self, hxv, hyv⟩
        · exact ⟨y, List.mem_cons_of_mem _ hy, hyv⟩
      · exact ⟨x, List.mem_cons_of_mem _ hx, hxv⟩
    | @orL Γ Δ a b _ _ iha ihb =>
      intro hΓ
      have hab := hΓ _ List.mem_cons_self
      have hrest : ∀ x ∈ Γ, ev x := fun x hx => hΓ x (List.mem_cons_of_mem _ hx)
      rcases hab with h | h
      · exact iha (fun x hx => by rcases List.mem_cons.1 hx with rfl | hx; exact h; exact hrest x hx)
      · exact ihb (fun x hx => by rcases List.mem_cons.1 hx with rfl | hx; exact h; exact hrest x hx)
    | @orR₁ Γ Δ a b _ ih =>
      intro hΓ; obtain ⟨x, hx, hxv⟩ := ih hΓ
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨_, List.mem_cons_self, Or.inl hxv⟩
      · exact ⟨x, List.mem_cons_of_mem _ hx, hxv⟩
    | @orR₂ Γ Δ a b _ ih =>
      intro hΓ; obtain ⟨x, hx, hxv⟩ := ih hΓ
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨_, List.mem_cons_self, Or.inr hxv⟩
      · exact ⟨x, List.mem_cons_of_mem _ hx, hxv⟩
    | @cut Γ Δ Ξ Λ a _ _ ih1 ih2 =>
      intro hΓ
      obtain ⟨x, hx, hxv⟩ := ih1 (fun y hy => hΓ y (List.mem_append_left _ hy))
      rcases List.mem_cons.1 hx with rfl | hx
      · obtain ⟨z, hz, hzv⟩ := ih2 (fun y hy => by
          rcases List.mem_cons.1 hy with rfl | hy
          · exact hxv
          · exact hΓ y (List.mem_append_right _ hy))
        exact ⟨z, List.mem_append_right _ hz, hzv⟩
      · exact ⟨x, List.mem_append_left _ hx, hxv⟩
  intro h
  obtain ⟨b, hb, -⟩ := sound [] [] h (fun a ha => absurd ha (List.not_mem_nil))
  exact absurd hb (List.not_mem_nil)

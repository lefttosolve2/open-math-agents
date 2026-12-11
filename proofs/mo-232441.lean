-- Upstream: statements/mo-232441.lean (declaration OMA.S_mo_232441.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_232441
import Mathlib

open OMA.S_mo_232441 (TopSpace IsSurjective HasConnectedFibers preimage image listSet IsT1 SteinData Part1 Part2 Part3 Part4)

namespace SB232441

lemma lift {X Y : TopSpace} (f : X.Carrier → Y.Carrier) (hc : OMA.S_mo_232441.IsClosedMap f)
    (hs : IsSurjective f) (hfib : HasConnectedFibers f) (S : Y.Carrier → Prop)
    (hS : OMA.S_mo_232441.IsConnected Y S) : OMA.S_mo_232441.IsConnected X (preimage f S) := by
  rintro C₁ C₂ h1 h2 hcov hdis ⟨a, ha, ha1⟩ ⟨b, hb, hb2⟩
  apply hS (fun y => ∃ x, C₁ x ∧ f x = y) (fun y => ∃ x, C₂ x ∧ f x = y) (hc _ h1) (hc _ h2)
  · intro y hy
    obtain ⟨x, rfl⟩ := hs y
    rcases hcov x hy with h | h
    · exact Or.inl ⟨x, h, rfl⟩
    · exact Or.inr ⟨x, h, rfl⟩
  · rintro y hy ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hx₂e⟩⟩
    exact hfib (f x₁) C₁ C₂ h1 h2
      (fun x hx => hcov x (by show S (f x); rw [hx]; exact hy))
      (fun x hx => hdis x (by show S (f x); rw [hx]; exact hy)) ⟨x₁, rfl, hx₁⟩ ⟨x₂, hx₂e, hx₂⟩
  · exact ⟨f a, ha, a, ha1, rfl⟩
  · exact ⟨f b, hb, b, hb2, rfl⟩

lemma lc (Y : TopSpace) (hT : IsT1 Y) :
    ∀ (l : List Y.Carrier) (y : Y.Carrier), Y.IsClosed (fun z => z ∈ l ∧ z ≠ y)
  | [], y => by
    have e : (fun z : Y.Carrier => z ∈ ([] : List Y.Carrier) ∧ z ≠ y) = fun _ => False :=
      funext fun z => propext ⟨fun h => by simp at h, fun h => h.elim⟩
    rw [e]; exact Y.closed_empty
  | a :: l, y => by
    by_cases ha : a = y
    · have e : (fun z => z ∈ a :: l ∧ z ≠ y) = (fun z => z ∈ l ∧ z ≠ y) :=
        funext fun z => propext ⟨fun ⟨h1, h2⟩ => ⟨by
          rcases List.mem_cons.1 h1 with h | h
          · exact absurd (h.trans ha) h2
          · exact h, h2⟩, fun ⟨h1, h2⟩ => ⟨List.mem_cons_of_mem _ h1, h2⟩⟩
      rw [e]; exact lc Y hT l y
    · have e : (fun z => z ∈ a :: l ∧ z ≠ y) = (fun z => z = a ∨ (z ∈ l ∧ z ≠ y)) :=
        funext fun z => propext ⟨fun ⟨h1, h2⟩ => (List.mem_cons.1 h1).imp_right fun h => ⟨h, h2⟩,
          fun h => h.elim (fun h => ⟨by simp [h], by subst h; exact ha⟩)
            fun ⟨h1, h2⟩ => ⟨List.mem_cons_of_mem _ h1, h2⟩⟩
      rw [e]; exact Y.closed_union _ _ (hT a) (lc Y hT l y)

end SB232441

open SB232441 in
theorem OMA.solution : type_of% @OMA.S_mo_232441.main := by
  show Part1 ∧ Part2 ∧ Part3 ∧ Part4
  have p3a : ∀ (X Y : TopSpace) (f : X.Carrier → Y.Carrier), OMA.S_mo_232441.IsContinuous f →
      IsSurjective f → ∀ S : Y.Carrier → Prop, ¬ OMA.S_mo_232441.IsConnected Y S →
      ¬ OMA.S_mo_232441.IsConnected X (preimage f S) := by
    intro X Y f hf hs S hS hX
    apply hS
    rintro C₁ C₂ h1 h2 hcov hdis ⟨y1, hy1, hc1⟩ ⟨y2, hy2, hc2⟩
    obtain ⟨x1, rfl⟩ := hs y1
    obtain ⟨x2, rfl⟩ := hs y2
    exact hX (fun x => C₁ (f x)) (fun x => C₂ (f x)) (hf _ h1) (hf _ h2) (fun x hx => hcov _ hx)
      (fun x hx => hdis _ hx) ⟨x1, hy1, hc1⟩ ⟨x2, hy2, hc2⟩
  have p3b : ∀ (Y : TopSpace), IsT1 Y → ∀ (l : List Y.Carrier) (y₁ y₂ : Y.Carrier),
      y₁ ∈ l → y₂ ∈ l → y₁ ≠ y₂ → ¬ OMA.S_mo_232441.IsConnected Y (listSet l) := by
    intro Y hT l y₁ y₂ h1 h2 hne hc
    exact hc (fun z => z = y₁) (fun z => z ∈ l ∧ z ≠ y₁) (hT y₁) (lc Y hT l y₁)
      (fun z hz => by
        by_cases e : z = y₁
        · exact Or.inl e
        · exact Or.inr ⟨hz, e⟩)
      (fun z _ ⟨e, _, e'⟩ => e' e) ⟨y₁, h1, rfl⟩ ⟨y₂, h2, h2, fun e => hne e.symm⟩
  unfold Part1 Part2 Part3 Part4
  refine ⟨⟨fun X Y f hc hs hfib S hS => lift f hc hs hfib S hS, ?_, ?_⟩, ?_,
    ⟨p3a, p3b, fun X Y f hf hs hT l y₁ y₂ h1 h2 hne =>
      p3a X Y f hf hs _ (p3b Y hT l y₁ y₂ h1 h2 hne)⟩, ?_, ?_⟩
  · refine ⟨⟨Fin 3, fun A => A 2 → ∀ x, A x, fun h => h.elim, fun _ _ => trivial,
      fun A B hA hB h x => h.elim (fun h => Or.inl (hA h x)) (fun h => Or.inr (hB h x)),
      fun F hF h x A hA => hF A hA (h A hA) x⟩,
      ⟨Unit, fun _ => True, trivial, trivial, fun _ _ _ _ => trivial, fun _ _ => trivial⟩,
      fun _ => (), fun x => x ≠ 2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro C _ h _; exact h
    · intro _ _; trivial
    · intro y; exact ⟨0, by cases y; rfl⟩
    · intro y C₁ C₂ h1 h2 hcov hdis ⟨a, _, ha⟩ ⟨b, _, hb⟩
      rcases hcov 2 (by cases y; rfl) with h | h
      · exact hdis b (by cases y; rfl) ⟨h1 h b, hb⟩
      · exact hdis a (by cases y; rfl) ⟨ha, h2 h a⟩
    · rintro C₁ C₂ - - - hdis ⟨y, ⟨x, hx, -⟩, h1⟩ ⟨y', -, h2⟩
      exact hdis () ⟨x, hx, rfl⟩ ⟨by cases y; exact h1, by cases y'; exact h2⟩
    · intro h
      exact h (fun x => x = 0) (fun x => x = 1) (fun e => absurd e (by decide))
        (fun e => absurd e (by decide)) (fun x hx => by revert hx; fin_cases x <;> decide)
        (fun x _ ⟨e1, e2⟩ => by rw [e1] at e2; exact absurd e2 (by decide))
        ⟨0, by decide, rfl⟩ ⟨1, by decide, rfl⟩
  · intro α β γ f' g H
    refine ⟨rfl, fun hs y => ⟨fun ⟨x, hx, e⟩ => by subst e; exact hx, fun h => ?_⟩⟩
    obtain ⟨x, e⟩ := hs y
    exact ⟨x, by show H (g (f' x)); rw [e]; exact h, e⟩
  · intro D hd H hH
    exact lift D.f' D.f'_closed D.f'_surj D.f'_conn_fibers _
      (D.ample_connected (by rw [D.dim_eq]; exact hd) _ (D.pullback_ample H hH))
  · intro X Y f hf S hS
    rintro C₁ C₂ h1 h2 hcov hdis ⟨y1, ⟨x1, hx1, rfl⟩, hc1⟩ ⟨y2, ⟨x2, hx2, rfl⟩, hc2⟩
    exact hS (fun x => C₁ (f x)) (fun x => C₂ (f x)) (hf _ h1) (hf _ h2)
      (fun x hx => hcov _ ⟨x, hx, rfl⟩) (fun x hx => hdis _ ⟨x, hx, rfl⟩) ⟨x1, hx1, hc1⟩
      ⟨x2, hx2, hc2⟩
  · intro X Y Z f g hf hfc hfs hff hg hgc hgs hgf
    refine ⟨fun C hC => hf _ (hg C hC), fun C hC => ?_, fun z => ?_, fun z => ?_⟩
    · show Z.IsClosed (fun z => ∃ x, C x ∧ g (f x) = z)
      have e : (fun z => ∃ x, C x ∧ g (f x) = z) =
          (fun z => ∃ y, (∃ x, C x ∧ f x = y) ∧ g y = z) :=
        funext fun z => propext ⟨fun ⟨x, hx, h⟩ => ⟨f x, ⟨x, hx, rfl⟩, h⟩,
          fun ⟨y, ⟨x, hx, hy⟩, h⟩ => ⟨x, hx, by rw [hy]; exact h⟩⟩
      rw [e]; exact hgc _ (hfc C hC)
    · obtain ⟨y, rfl⟩ := hgs z
      obtain ⟨x, rfl⟩ := hfs y
      exact ⟨x, rfl⟩
    · exact lift f hfc hfs hff _ (hgf z)

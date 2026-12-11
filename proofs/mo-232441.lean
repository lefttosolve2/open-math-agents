import OMAStatements.S_mo_232441

/-!
# Proof of Bertini Connectedness and Linear Systems Not Composite with a Pencil (mo-232441)

Zero extra imports beyond `OMAStatements.S_mo_232441`.
-/

namespace OMA.S_mo_232441

/-! ## Part 1: Connectedness Lifting and Necessity of Saturation -/

private theorem connected_preimage_of_closed_surj_conn_fibers
    (X Y : TopSpace) (f : X.Carrier → Y.Carrier)
    (hclosed : IsClosedMap f) (hsurj : IsSurjective f) (hfib : HasConnectedFibers f)
    (S : Y.Carrier → Prop) (hS : IsConnected Y S) :
    IsConnected X (preimage f S) := by
  intro C₁ C₂ hC₁ hC₂ hcov hdisj ⟨x₁, hx₁S, hx₁C₁⟩ ⟨x₂, hx₂S, hx₂C₂⟩
  let D₁ : Y.Carrier → Prop := fun y => ∃ x, C₁ x ∧ f x = y
  let D₂ : Y.Carrier → Prop := fun y => ∃ x, C₂ x ∧ f x = y
  have hD₁ : Y.IsClosed D₁ := hclosed C₁ hC₁
  have hD₂ : Y.IsClosed D₂ := hclosed C₂ hC₂
  have hDcov : ∀ y, S y → D₁ y ∨ D₂ y := by
    intro y hy
    rcases hsurj y with ⟨x, hfx⟩
    have hxZ : preimage f S x := by
      unfold preimage
      rw [hfx]
      exact hy
    rcases hcov x hxZ with h1 | h2
    · exact Or.inl ⟨x, h1, hfx⟩
    · exact Or.inr ⟨x, h2, hfx⟩
  have hDdisj : ∀ y, S y → ¬ (D₁ y ∧ D₂ y) := by
    intro y hy ⟨⟨a, haC₁, hfa⟩, ⟨b, hbC₂, hfb⟩⟩
    apply hfib y C₁ C₂ hC₁ hC₂
    · intro x hfx
      apply hcov x
      unfold preimage
      rw [hfx]
      exact hy
    · intro x hfx
      apply hdisj x
      unfold preimage
      rw [hfx]
      exact hy
    · exact ⟨a, hfa, haC₁⟩
    · exact ⟨b, hfb, hbC₂⟩
  exact hS D₁ D₂ hD₁ hD₂ hDcov hDdisj
    ⟨f x₁, hx₁S, ⟨x₁, hx₁C₁, rfl⟩⟩
    ⟨f x₂, hx₂S, ⟨x₂, hx₂C₂, rfl⟩⟩

private def threePtSpace : TopSpace where
  Carrier := Fin 3
  IsClosed := fun C => C ⟨1, by omega⟩ → C ⟨0, by omega⟩ ∧ C ⟨2, by omega⟩
  closed_empty := fun h => False.elim h
  closed_univ := fun _ => ⟨trivial, trivial⟩
  closed_union := fun _ _ hA hB h => by
    rcases h with h1 | h2
    · exact ⟨Or.inl (hA h1).1, Or.inl (hA h1).2⟩
    · exact ⟨Or.inr (hB h2).1, Or.inr (hB h2).2⟩
  closed_sInter := fun _ hF h =>
    ⟨fun A hA => (hF A hA (h A hA)).1, fun A hA => (hF A hA (h A hA)).2⟩

private def onePtSpace : TopSpace where
  Carrier := Unit
  IsClosed := fun _ => True
  closed_empty := trivial
  closed_univ := trivial
  closed_union := fun _ _ _ _ => trivial
  closed_sInter := fun _ _ => trivial

private theorem saturation_counterexample :
    ∃ (X Y : TopSpace) (f : X.Carrier → Y.Carrier) (Z : X.Carrier → Prop),
      IsContinuous f ∧ IsClosedMap f ∧ IsSurjective f ∧ HasConnectedFibers f ∧
      IsConnected Y (image f Z) ∧ ¬ IsConnected X Z := by
  let f : threePtSpace.Carrier → onePtSpace.Carrier := fun _ => ()
  let Z : threePtSpace.Carrier → Prop := fun x => x = ⟨0, by omega⟩ ∨ x = ⟨2, by omega⟩
  refine ⟨threePtSpace, onePtSpace, f, Z, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C _ h1
    exact ⟨h1, h1⟩
  · intro _ _
    exact trivial
  · intro y
    cases y
    exact ⟨⟨0, by omega⟩, rfl⟩
  · intro y C₁ C₂ hC₁ hC₂ hcov hdisj ⟨x₁, _, hx₁⟩ ⟨x₂, _, hx₂⟩
    have hmid : C₁ ⟨1, by omega⟩ ∨ C₂ ⟨1, by omega⟩ := hcov ⟨1, by omega⟩ (by cases y; rfl)
    rcases hmid with h1 | h2
    · have ⟨h0, h2'⟩ := hC₁ h1
      have hall : ∀ x : Fin 3, C₁ x := by
        intro x
        have hx : x = ⟨0, by omega⟩ ∨ x = ⟨1, by omega⟩ ∨ x = ⟨2, by omega⟩ := by
          cases x; simp only [Fin.mk.injEq]; omega
        rcases hx with rfl | rfl | rfl
        · exact h0
        · exact h1
        · exact h2'
      exact hdisj x₂ (by cases y; rfl) ⟨hall x₂, hx₂⟩
    · have ⟨h0, h2'⟩ := hC₂ h2
      have hall : ∀ x : Fin 3, C₂ x := by
        intro x
        have hx : x = ⟨0, by omega⟩ ∨ x = ⟨1, by omega⟩ ∨ x = ⟨2, by omega⟩ := by
          cases x; simp only [Fin.mk.injEq]; omega
        rcases hx with rfl | rfl | rfl
        · exact h0
        · exact h2
        · exact h2'
      exact hdisj x₁ (by cases y; rfl) ⟨hx₁, hall x₁⟩
  · intro D₁ D₂ _ _ _ hdisj ⟨y₁, hy₁, h1⟩ ⟨y₂, _, h2⟩
    cases y₁
    cases y₂
    exact hdisj () hy₁ ⟨h1, h2⟩
  · intro hZ
    let C₁ : Fin 3 → Prop := fun x => x = ⟨0, by omega⟩
    let C₂ : Fin 3 → Prop := fun x => x = ⟨2, by omega⟩
    have hC₁ : threePtSpace.IsClosed C₁ := by
      intro h
      have : (1 : Nat) = 0 := congrArg Fin.val h
      omega
    have hC₂ : threePtSpace.IsClosed C₂ := by
      intro h
      have : (1 : Nat) = 2 := congrArg Fin.val h
      omega
    apply hZ C₁ C₂ hC₁ hC₂
    · intro x hx; exact hx
    · intro x _ ⟨h1, h2⟩
      have : (0 : Nat) = 2 := by
        have e : (⟨0, by omega⟩ : Fin 3) = ⟨2, by omega⟩ := h1.symm.trans h2
        exact congrArg Fin.val e
      omega
    · exact ⟨⟨0, by omega⟩, Or.inl rfl, rfl⟩
    · exact ⟨⟨2, by omega⟩, Or.inr rfl, rfl⟩

private theorem part1_proof : Part1 := by
  refine ⟨connected_preimage_of_closed_surj_conn_fibers, saturation_counterexample, ?_⟩
  intro α β γ f' g H
  refine ⟨rfl, ?_⟩
  intro hsurj y
  constructor
  · rintro ⟨x, hxH, hfx⟩
    unfold preimage at hxH ⊢
    rw [← hfx]
    exact hxH
  · intro hy
    rcases hsurj y with ⟨x, hfx⟩
    refine ⟨x, ?_, hfx⟩
    unfold preimage at hy ⊢
    dsimp only
    rw [hfx]
    exact hy

/-! ## Part 2: Stein Factorization Connectedness for `dim f(X) ≥ 2` -/

private theorem part2_proof : Part2 := by
  intro D hdim H hH
  have hdim' : 2 ≤ D.dimX' := by
    rw [D.dim_eq]
    exact hdim
  have hAmple : D.IsAmpleSupport (preimage D.g H) := D.pullback_ample H hH
  have hConnY' : IsConnected D.X' (preimage D.g H) := D.ample_connected hdim' _ hAmple
  exact connected_preimage_of_closed_surj_conn_fibers D.X D.X' D.f'
    D.f'_closed D.f'_surj D.f'_conn_fibers (preimage D.g H) hConnY'

/-! ## Part 3: Sharpness When Composite with a Pencil (`dim f(X) = 1`) -/

private theorem disconnected_preimage_of_cont_surj
    (X Y : TopSpace) (f : X.Carrier → Y.Carrier)
    (hcont : IsContinuous f) (hsurj : IsSurjective f)
    (S : Y.Carrier → Prop) (hnot : ¬ IsConnected Y S) :
    ¬ IsConnected X (preimage f S) := by
  intro hconn
  apply hnot
  intro D₁ D₂ hD₁ hD₂ hcov hdisj ⟨y₁, hy₁S, hy₁D₁⟩ ⟨y₂, hy₂S, hy₂D₂⟩
  rcases hsurj y₁ with ⟨x₁, hfx₁⟩
  rcases hsurj y₂ with ⟨x₂, hfx₂⟩
  apply hconn (preimage f D₁) (preimage f D₂) (hcont D₁ hD₁) (hcont D₂ hD₂)
  · intro x hx
    exact hcov (f x) hx
  · intro x hx
    exact hdisj (f x) hx
  · refine ⟨x₁, ?_, ?_⟩
    · unfold preimage; rw [hfx₁]; exact hy₁S
    · unfold preimage; rw [hfx₁]; exact hy₁D₁
  · refine ⟨x₂, ?_, ?_⟩
    · unfold preimage; rw [hfx₂]; exact hy₂S
    · unfold preimage; rw [hfx₂]; exact hy₂D₂

private theorem t1_closed_list_diff (Y : TopSpace) (hT1 : IsT1 Y) (y₁ : Y.Carrier) :
    ∀ (l : List Y.Carrier), Y.IsClosed (fun z => z ∈ l ∧ z ≠ y₁)
  | [] => by
      have heq : (fun z : Y.Carrier => z ∈ ([] : List Y.Carrier) ∧ z ≠ y₁) = (fun _ => False) := by
        funext z
        exact propext ⟨fun h => List.not_mem_nil h.1, fun h => False.elim h⟩
      rw [heq]
      exact Y.closed_empty
  | a :: as => by
      by_cases ha : a = y₁
      · have heq : (fun z : Y.Carrier => z ∈ a :: as ∧ z ≠ y₁) = (fun z => z ∈ as ∧ z ≠ y₁) := by
          funext z
          apply propext
          simp only [List.mem_cons]
          constructor
          · rintro ⟨rfl | hmem, hne⟩
            · exact False.elim (hne ha)
            · exact ⟨hmem, hne⟩
          · rintro ⟨hmem, hne⟩
            exact ⟨Or.inr hmem, hne⟩
        rw [heq]
        exact t1_closed_list_diff Y hT1 y₁ as
      · have heq : (fun z : Y.Carrier => z ∈ a :: as ∧ z ≠ y₁) =
            (fun z => z = a ∨ (z ∈ as ∧ z ≠ y₁)) := by
          funext z
          apply propext
          simp only [List.mem_cons]
          constructor
          · rintro ⟨rfl | hmem, hne⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hmem, hne⟩
          · rintro (rfl | ⟨hmem, hne⟩)
            · exact ⟨Or.inl rfl, ha⟩
            · exact ⟨Or.inr hmem, hne⟩
        rw [heq]
        exact Y.closed_union _ _ (hT1 a) (t1_closed_list_diff Y hT1 y₁ as)

private theorem t1_finite_two_pts_disconnected (Y : TopSpace) (hT1 : IsT1 Y)
    (l : List Y.Carrier) (y₁ y₂ : Y.Carrier) (h1 : y₁ ∈ l) (h2 : y₂ ∈ l) (hne : y₁ ≠ y₂) :
    ¬ IsConnected Y (listSet l) := by
  intro hconn
  let C₁ : Y.Carrier → Prop := fun z => z = y₁
  let C₂ : Y.Carrier → Prop := fun z => z ∈ l ∧ z ≠ y₁
  apply hconn C₁ C₂ (hT1 y₁) (t1_closed_list_diff Y hT1 y₁ l)
  · intro z hz
    by_cases h : z = y₁
    · exact Or.inl h
    · exact Or.inr ⟨hz, h⟩
  · intro z _ ⟨heq, _, hne'⟩
    exact hne' heq
  · exact ⟨y₁, h1, rfl⟩
  · exact ⟨y₂, h2, h2, fun h => hne h.symm⟩

private theorem part3_proof : Part3 := by
  refine ⟨disconnected_preimage_of_cont_surj, t1_finite_two_pts_disconnected, ?_⟩
  intro X Y f hcont hsurj hT1 l y₁ y₂ h1 h2 hne
  exact disconnected_preimage_of_cont_surj X Y f hcont hsurj (listSet l)
    (t1_finite_two_pts_disconnected Y hT1 l y₁ y₂ h1 h2 hne)

/-! ## Part 4: Stability Under Continuous Images and Composition -/

private theorem connected_image_of_cont (X Y : TopSpace) (f : X.Carrier → Y.Carrier)
    (hcont : IsContinuous f) (S : X.Carrier → Prop) (hS : IsConnected X S) :
    IsConnected Y (image f S) := by
  intro D₁ D₂ hD₁ hD₂ hcov hdisj ⟨y₁, ⟨x₁, hx₁S, hfx₁⟩, hy₁D₁⟩ ⟨y₂, ⟨x₂, hx₂S, hfx₂⟩, hy₂D₂⟩
  apply hS (preimage f D₁) (preimage f D₂) (hcont D₁ hD₁) (hcont D₂ hD₂)
  · intro x hx
    exact hcov (f x) ⟨x, hx, rfl⟩
  · intro x hx
    exact hdisj (f x) ⟨x, hx, rfl⟩
  · refine ⟨x₁, hx₁S, ?_⟩
    unfold preimage; rw [hfx₁]; exact hy₁D₁
  · refine ⟨x₂, hx₂S, ?_⟩
    unfold preimage; rw [hfx₂]; exact hy₂D₂

private theorem part4_proof : Part4 := by
  refine ⟨connected_image_of_cont, ?_⟩
  intro X Y Z f g hf_cont hf_closed hf_surj hf_fib hg_cont hg_closed hg_surj hg_fib
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C hC
    exact hf_cont (preimage g C) (hg_cont C hC)
  · intro C hC
    have heq : (fun z => ∃ x, C x ∧ g (f x) = z) =
        (fun z => ∃ y, (∃ x, C x ∧ f x = y) ∧ g y = z) := by
      funext z
      apply propext
      constructor
      · rintro ⟨x, hxC, hgfx⟩
        exact ⟨f x, ⟨x, hxC, rfl⟩, hgfx⟩
      · rintro ⟨y, ⟨x, hxC, hfx⟩, hgy⟩
        exact ⟨x, hxC, by rw [hfx]; exact hgy⟩
    rw [heq]
    exact hg_closed _ (hf_closed C hC)
  · intro z
    rcases hg_surj z with ⟨y, hgy⟩
    rcases hf_surj y with ⟨x, hfx⟩
    exact ⟨x, by dsimp only; rw [hfx, hgy]⟩
  · intro z
    exact connected_preimage_of_closed_surj_conn_fibers X Y f
      hf_closed hf_surj hf_fib (fun y => g y = z) (hg_fib z)

end OMA.S_mo_232441

theorem OMA.solution : type_of% @OMA.S_mo_232441.main :=
  ⟨OMA.S_mo_232441.part1_proof, OMA.S_mo_232441.part2_proof,
   OMA.S_mo_232441.part3_proof, OMA.S_mo_232441.part4_proof⟩

import OMAStatements.S_mo_423749

namespace OMA.R_mo_423749_R2

open OMA.S_mo_423749
open Set TopologicalSpace Filter

/-- Below `q₀`, a subfamily of the Cantor cube is a countable union of
relatively closed sets. Relative closedness is expressed by finite signed
coordinate tests separating each exterior point from the closed set. -/
def H1 : Prop :=
  ∀ (A : Set (Set ℕ)), Cardinal.mk A < q0Card → ∀ S : Set A,
    ∃ F : ℕ → Set A, S = ⋃ n, F n ∧
      ∀ n (b : A), b ∉ F n → ∃ k : ℕ, ∀ a ∈ F n,
        ∃ i < k, ¬ (i ∈ a.val ↔ i ∈ b.val)

/-- In a small antichain, the complement of each relatively closed set in the
Cantor topology is a countable intersection of unions of finite positive
coordinate tests. -/
def H2 : Prop :=
  ∀ (A : Set (Set ℕ)), Cardinal.mk A < q0Card →
    (∀ a b : A, a.val ⊆ b.val → a = b) → ∀ F : Set A,
    (∀ b : A, b ∉ F → ∃ k : ℕ, ∀ a ∈ F,
      ∃ i < k, ¬ (i ∈ a.val ↔ i ∈ b.val)) →
    ∃ U : ℕ → Set (Finset ℕ), ∀ b : A, b ∉ F ↔
      ∀ n, ∃ E ∈ U n, (↑E : Set ℕ) ⊆ b.val

theorem real_not_qspace : ¬ IsQSpace ℝ := by
  intro h
  let R := range ((↑) : ℚ → ℝ)
  have hR : R ∈ residual ℝ := residual_of_dense_Gδ (h R) Rat.denseRange_cast
  have hRc : Rᶜ ∈ residual ℝ := eventually_residual_irrational
  have hd : Dense (R ∩ Rᶜ) := dense_of_mem_residual (inter_mem hR hRc)
  have hempty := hd.nonempty
  simp at hempty

theorem qspace_of_small (h1 : H1) (h2 : H2) (X : Type) [TopologicalSpace X]
    [SecondCountableTopology X] [T1Space X] (hX : Cardinal.mk X < q0Card) : IsQSpace X := by
  classical
  intro s
  obtain ⟨B, hB⟩ := exists_seq_basis X
  let code : X → Set ℕ := fun x => {i | x ∈ B i}
  have hcode : ∀ x y, code x ⊆ code y → x = y := by
    intro x y hxy
    by_contra hne
    obtain ⟨_, ⟨i, rfl⟩, hx, hy⟩ := hB.exists_subset_of_mem_open
      (u := ({y} : Set X)ᶜ) (by simpa using hne) isClosed_singleton.isOpen_compl
    exact hy (hxy hx) (mem_singleton y)
  let A := range code
  have hA : Cardinal.mk A < q0Card := Cardinal.mk_range_le.trans_lt hX
  let a : X → A := fun x => ⟨code x, mem_range_self x⟩
  have ha : Function.Injective a := fun x y hxy => hcode x y
    (le_of_eq (congrArg Subtype.val hxy))
  have hanti : ∀ u v : A, u.val ⊆ v.val → u = v := by
    rintro ⟨_, ⟨x, rfl⟩⟩ ⟨_, ⟨y, rfl⟩⟩ hxy
    exact congrArg a (hcode x y hxy)
  obtain ⟨F, hF, hclosed⟩ := h1 A hA (a '' sᶜ)
  choose U hU using fun i => h2 A hA hanti (F i) (hclosed i)
  let V (C : Set (Finset ℕ)) : Set X := ⋃ E : C, ⋂ j ∈ (E : Finset ℕ), B j
  have hV_open (C : Set (Finset ℕ)) : IsOpen (V C) := by
    refine isOpen_iUnion fun E => isOpen_biInter_finset fun j _ => ?_
    exact hB.isOpen (mem_range_self j)
  have hV (C : Set (Finset ℕ)) (x : X) :
      x ∈ V C ↔ ∃ E ∈ C, (↑E : Set ℕ) ⊆ (a x).val := by
    simp [V, a, code, Subtype.exists, subset_def]
  have hs : s = ⋂ i, ⋂ j, V (U i j) := by
    ext x
    calc
      x ∈ s ↔ a x ∉ a '' sᶜ := by simp [mem_image, ha.eq_iff]
      _ ↔ ∀ i, a x ∉ F i := by simp [hF]
      _ ↔ x ∈ ⋂ i, ⋂ j, V (U i j) := by simp only [mem_iInter, hV, hU]
  rw [hs]
  exact IsGδ.iInter fun _ => IsGδ.iInter_of_isOpen fun _ => hV_open _

theorem main : H1 → H2 → type_of% @OMA.S_mo_423749.main := by
  intro h1 h2
  let C₀ : Set Cardinal := {c | ∃ (X : Type) (t : TopologicalSpace X),
    @MetrizableSpace X t ∧ @SeparableSpace X t ∧ ¬ @IsQSpace X t ∧ Cardinal.mk X = c}
  let C₁ : Set Cardinal := {c | ∃ (X : Type) (t : TopologicalSpace X),
    @SecondCountableTopology X t ∧ @T1Space X t ∧ ¬ @IsQSpace X t ∧ Cardinal.mk X = c}
  let C₂ : Set Cardinal := {c | ∃ (X : Type) (t : TopologicalSpace X),
    @SecondCountableTopology X t ∧ @T2Space X t ∧ ¬ @IsQSpace X t ∧ Cardinal.mk X = c}
  have h₀ : C₀.Nonempty :=
    ⟨Cardinal.mk ℝ, ℝ, inferInstance, inferInstance, inferInstance, real_not_qspace, rfl⟩
  have h₀₂ : C₀ ⊆ C₂ := by
    rintro c ⟨X, t, hm, hs, hnot, rfl⟩
    let _ : TopologicalSpace X := t
    haveI : MetrizableSpace X := hm
    haveI : SeparableSpace X := hs
    let _ := pseudoMetrizableSpaceUniformity X
    haveI := pseudoMetrizableSpaceUniformity_countably_generated X
    exact ⟨X, t, UniformSpace.secondCountable_of_separable X, inferInstance, hnot, rfl⟩
  have h₂₁ : C₂ ⊆ C₁ := by
    rintro c ⟨X, t, hc, ht, hnot, rfl⟩
    let _ : TopologicalSpace X := t
    haveI : T2Space X := ht
    exact ⟨X, t, hc, inferInstance, hnot, rfl⟩
  have h₂₀ : q2Card ≤ q0Card := csInf_le_csInf' h₀ h₀₂
  have h₁₂ : q1Card ≤ q2Card := csInf_le_csInf' (h₀.mono h₀₂) h₂₁
  have h₀₁ : q0Card ≤ q1Card := by
    change q0Card ≤ sInf C₁
    refine le_csInf ((h₀.mono h₀₂).mono h₂₁) ?_
    rintro c ⟨X, t, hc, ht, hnot, rfl⟩
    let _ : TopologicalSpace X := t
    haveI : SecondCountableTopology X := hc
    haveI : T1Space X := ht
    exact le_of_not_gt fun hlt => hnot (qspace_of_small h1 h2 X hlt)
  exact ⟨le_antisymm (h₁₂.trans h₂₀) h₀₁, le_antisymm h₂₀ (h₀₁.trans h₁₂)⟩

end OMA.R_mo_423749_R2

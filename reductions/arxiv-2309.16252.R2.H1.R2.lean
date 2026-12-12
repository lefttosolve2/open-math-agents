import OMAReductions.R_arxiv_2309_16252_R2

-- Reduction arxiv-2309.16252.R2.H1.R2 of step arxiv-2309.16252.R2.H1
-- Credit: @para1lel

namespace OMA.R_arxiv_2309_16252_R2_H1_R2

open Monoid

/-- The finite question. Boundedly many images of one two-generator perfect group
suffice. In that group each simple quotient occurs with only one kernel.
The intended route is a minimal supplement of a diagonal subgroup in the
semisimple quotient, followed by bounded conjugate generation as in
Nikolov–Segal, Theorem 1.1 (https://arxiv.org/abs/1102.3037). -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ b : ℕ, ∀ (H : Type) [Group H] [Finite H],
    commutator H = ⊤ → Subgroup.center H = ⊥ →
    (∃ s : Finset H, s.card ≤ d ∧ Subgroup.closure (s : Set H) = ⊤) →
    ∃ (L : Type) (_ : Group L) (_ : Finite L), commutator L = ⊤ ∧
      (∃ s : Finset L, s.card ≤ 2 ∧ Subgroup.closure (s : Set L) = ⊤) ∧
      (∀ (S : Type) [Group S] [IsSimpleGroup S] (f g : L →* S),
        Function.Surjective f → Function.Surjective g → f.ker = g.ker) ∧
      ∃ φ : Fin b → (L →* H), (⨆ i, (φ i).range) = ⊤

/-- One source for the two-generator case with no repeated simple quotients.
The source and its number of generators are independent of d. -/
def H2 : Prop :=
  ∃ (Γ : Type) (_ : Group Γ), Group.FG Γ ∧ commutator Γ = ⊤ ∧
    ∀ (L : Type) [Group L] [Finite L], commutator L = ⊤ →
      (∃ s : Finset L, s.card ≤ 2 ∧ Subgroup.closure (s : Set L) = ⊤) →
      (∀ (S : Type) [Group S] [IsSimpleGroup S] (f g : L →* S),
        Function.Surjective f → Function.Surjective g → f.ker = g.ker) →
      ∃ π : Γ →* L, Function.Surjective π

/-- The factors generate the free product. Their images are finitely generated
and are contained in its commutator subgroup. -/
lemma copies {Γ : Type} [Group Γ] (fg : Group.FG Γ) (hp : commutator Γ = ⊤) (b : ℕ) :
    Group.FG (CoprodI (fun _ : Fin b => Γ)) ∧
    commutator (CoprodI (fun _ : Fin b => Γ)) = ⊤ := by
  let G := fun _ : Fin b => Γ
  let j (i : Fin b) : Γ →* CoprodI G := CoprodI.of (M := G) (i := i)
  have span : (⨆ i, (j i).range) = ⊤ := by
    rw [← CoprodI.range_eq_iSup G j, MonoidHom.range_eq_top]
    change Function.Surjective (CoprodI.lift (M := G) (fun i => CoprodI.of (i := i)))
    rw [CoprodI.lift_of']
    exact Function.surjective_id
  constructor
  · refine ⟨?_⟩
    rw [← span]
    apply Subgroup.FG.iSup
    intro i
    exact (Group.fg_iff_subgroup_fg _).mp (Group.fg_range (j i))
  · apply top_unique
    rw [← span]
    refine iSup_le fun i => ?_
    have : Group.IsPerfect Γ := ⟨hp⟩
    have : Group.IsPerfect (j i).range := Group.IsPerfect.range (j i)
    exact (Subgroup.commutator_eq_self (H := (j i).range)).symm.le.trans
      (Subgroup.commutator_mono le_top le_top)

theorem main : H1 → H2 → OMA.R_arxiv_2309_16252_R2.H1 := by
  intro finiteStep rankTwo d hd
  obtain ⟨b, hb⟩ := finiteStep d hd
  obtain ⟨Γ, gΓ, fg, hp, universal⟩ := rankTwo
  obtain ⟨fg', hp'⟩ := copies fg hp b
  refine ⟨CoprodI (fun _ : Fin b => Γ), inferInstance, fg', hp', ?_⟩
  intro H _ _ hH hz hs
  obtain ⟨L, gL, finL, hL, gen, simple, φ, span⟩ := hb H hH hz hs
  obtain ⟨π, hπ⟩ := universal L hL gen simple
  let ψ (i : Fin b) := (φ i).comp π
  refine ⟨CoprodI.lift (M := fun _ : Fin b => Γ) ψ, ?_⟩
  rw [← MonoidHom.range_eq_top, CoprodI.range_eq_iSup]
  apply top_unique
  rw [← span]
  refine iSup_mono fun i => ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, rfl⟩ := hπ x
  exact ⟨y, rfl⟩

end OMA.R_arxiv_2309_16252_R2_H1_R2

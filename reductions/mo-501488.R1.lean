import OMAStatements.S_mo_501488

/-!
# Connected Hausdorff spectra through connectification

Credit: @para1lel

Separate the Hausdorff spectrum problem from embedding a Hausdorff space in a
connected Hausdorff space of the same cardinality, with an upper bound on its opens.
Pulling opens back along the embedding supplies the matching lower bound.
-/

namespace OMA.R_mo_501488_R1

open Cardinal Topology
open scoped Cardinal

private theorem mk_open_le_of_inducing {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsInducing f) :
    #{s : Set X | IsOpen s} ≤ #{s : Set Y | IsOpen s} := by
  let pull : {s : Set Y // IsOpen s} → {s : Set X // IsOpen s} :=
    fun s => ⟨f ⁻¹' s.1, s.2.preimage hf.continuous⟩
  apply Cardinal.mk_le_of_surjective (f := pull)
  intro s
  obtain ⟨t, ht, hpre⟩ := hf.isOpen_iff.mp s.2
  exact ⟨⟨t, ht⟩, Subtype.ext hpre⟩

/-- Realize the entire interval of open-set counts with Hausdorff spaces. -/
def H1 : Prop :=
  ∃ κ : Cardinal.{0}, ℵ₀ ≤ κ ∧ ∀ μ : Cardinal.{0}, κ ≤ μ → μ ≤ 2 ^ κ →
    ∃ (X : Type) (_ : TopologicalSpace X), #X = κ ∧ T2Space X ∧
      #{s : Set X | IsOpen s} = μ

/-- Find a connected Hausdorff extension within the original cardinal bounds. -/
def H2 : Prop :=
  ∀ (X : Type) (_ : TopologicalSpace X), T2Space X → ℵ₀ ≤ #X →
    ∃ (Y : Type) (_ : TopologicalSpace Y), #Y ≤ #X ∧ ConnectedSpace Y ∧ T2Space Y ∧
      (∃ f : X → Y, IsEmbedding f) ∧ #{s : Set Y | IsOpen s} ≤ #{s : Set X | IsOpen s}

theorem main : H1 → H2 → type_of% @OMA.S_mo_501488.main := by
  intro spectrum connectify
  obtain ⟨κ, hinf, hspec⟩ := spectrum
  refine ⟨κ, hinf, ?_⟩
  intro μ hlo hhi
  obtain ⟨X, τX, hX, hhausX, hopenX⟩ := hspec μ hlo hhi
  obtain ⟨Y, τY, hY, hconnY, hhausY, ⟨f, hf⟩, hopenY⟩ :=
    connectify X τX hhausX (hinf.trans_eq hX.symm)
  exact ⟨Y, τY, (hY.antisymm (Cardinal.mk_le_of_injective hf.injective)).trans hX,
    hconnY, hhausY, (hopenY.antisymm (mk_open_le_of_inducing hf.isInducing)).trans hopenX⟩

end OMA.R_mo_501488_R1

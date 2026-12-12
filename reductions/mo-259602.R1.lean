import OMAStatements.S_mo_259602
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives

-- Credit: @para1lel

namespace OMA.R_mo_259602_R1

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits OMA.S_mo_259602

private lemma positive_ext_prod {A N : Type} [Ring A] [Module.Injective A A]
    [AddCommGroup N] [Module A N] [HasExt.{0} (ModuleCat.{0} A)] (k : ℕ) (hk : 1 ≤ k) :
    Nontrivial (Ext.{0} (ModuleCat.of A (A × N)) (ModuleCat.of A (A × N)) k) ↔
      Nontrivial (Ext.{0} (ModuleCat.of A N) (ModuleCat.of A N) k) := by
  cases k with
  | zero => omega
  | succ n =>
    let P := ModuleCat.of A A
    let X := ModuleCat.of A N
    let U := ModuleCat.of A (A × N)
    let i : P ⊞ X ≅ U := ModuleCat.biprodIsoProd P X
    let : Injective P := Module.injective_object_of_injective_module A A
    letI : Unique (Ext.{0} P U (n + 1)) :=
      let h := Ext.subsingleton_of_projective P U n
      ⟨⟨0⟩, fun _ => h.elim _ _⟩
    letI : Unique (Ext.{0} X P (n + 1)) :=
      let h := Ext.subsingleton_of_injective X P n
      ⟨⟨0⟩, fun _ => h.elim _ _⟩
    let e₁ : Ext.{0} U U (n + 1) ≃ Ext.{0} (P ⊞ X) U (n + 1) :=
      ((forget AddCommGrpCat).mapIso (((extFunctor (n + 1)).mapIso i.op).app U)).toEquiv
    let e₂ : Ext.{0} X U (n + 1) ≃ Ext.{0} X (P ⊞ X) (n + 1) :=
      ((forget AddCommGrpCat).mapIso ((extFunctorObj X (n + 1)).mapIso i.symm)).toEquiv
    let e : Ext.{0} U U (n + 1) ≃ Ext.{0} X X (n + 1) :=
      e₁.trans (Ext.biprodAddEquiv.toEquiv.trans ((Equiv.uniqueProd _ _).trans
        (e₂.trans (Ext.addEquivBiprod.toEquiv.trans (Equiv.uniqueProd _ _)))))
    simpa only [not_subsingleton_iff_nontrivial] using not_congr e.subsingleton_congr

private def PositiveSelfExt (A : Type) [Ring A] (N : Type) [AddCommGroup N] [Module A N]
    (k : ℕ) : Prop :=
  letI : HasExt.{0} (ModuleCat.{0} A) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} A)
  1 ≤ k ∧ Nontrivial (Ext.{0} (ModuleCat.of A N) (ModuleCat.of A N) k)

private def FirstSelfExt (A : Type) [Ring A] (N : Type) [AddCommGroup N] [Module A N]
    (k : ℕ) : Prop :=
  PositiveSelfExt A N k ∧ ∀ j, PositiveSelfExt A N j → k ≤ j

private lemma dom_dim_of_first_ext {A N : Type} [Ring A] [Module.Injective A A]
    [AddCommGroup N] [Module A N] {k : ℕ} (hk : FirstSelfExt A N k) :
    domDimEnd A (A × N) = ((k + 1 : ℕ) : ℕ∞) := by
  let : HasExt.{0} (ModuleCat.{0} A) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} A)
  let U := ModuleCat.of A (A × N)
  let S : Set ℕ∞ := {i | ∃ j : ℕ, 1 ≤ j ∧ i = (j : ℕ∞) ∧ Nontrivial (Ext.{0} U U j)}
  obtain ⟨⟨hpos, hnon⟩, hmin⟩ := hk
  have hmem : (k : ℕ∞) ∈ S := ⟨k, hpos, rfl, (positive_ext_prod k hpos).2 hnon⟩
  have hle : ∀ i ∈ S, (k : ℕ∞) ≤ i := by
    rintro i ⟨j, hj, rfl, hjn⟩
    exact ENat.natCast_le_natCast.mpr (hmin j ⟨hj, (positive_ext_prod j hj).1 hjn⟩)
  have hInf : sInf S = (k : ℕ∞) := le_antisymm (sInf_le hmem) (le_sInf hle)
  change sInf S + 1 = ((k + 1 : ℕ) : ℕ∞)
  rw [hInf, Nat.cast_add, Nat.cast_one]

private def AddCoresolution {B : Type} [Ring B] (T : ModuleCat.{0} B) :
    ℕ → ModuleCat.{0} B → Prop
  | 0, X => IsZero X
  | d + 1, X => ∃ S : ShortComplex (ModuleCat.{0} B), S.X₁ = X ∧ S.ShortExact ∧
      (∃ m : ℕ, Nonempty (Retract S.X₂ (ModuleCat.of B (Fin m → T)))) ∧ AddCoresolution T d S.X₃

private def FiniteTilting (B : Type) [Ring B] (T : ModuleCat.{0} B) : Prop :=
  letI : HasExt.{0} (ModuleCat.{0} B) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} B)
  projDim B T < ⊤ ∧ (∀ n : ℕ, 1 ≤ n → Subsingleton (Ext.{0} T T n)) ∧
    ∃ d, AddCoresolution T d (ModuleCat.of B B)

private lemma proj_dim_le_of_ext {B : Type} [Ring B] {X : ModuleCat.{0} B} {d : ℕ}
    (h : letI : HasExt.{0} (ModuleCat.{0} B) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} B)
      ∀ (Y : ModuleCat.{0} B) (j : ℕ), d < j → Subsingleton (Ext.{0} X Y j)) :
    projDim B X ≤ (d : ℕ∞) := by
  unfold projDim
  refine iSup_le fun Y => iSup_le fun j => iSup_le fun hj => ?_
  exact ENat.natCast_le_natCast.mpr (le_of_not_gt fun hlt =>
    (not_subsingleton_iff_nontrivial.mpr hj) (h Y j hlt))

private lemma ext_le_finitistic {B X : Type} [Ring B] [AddCommGroup X] [Module B X]
    [Module.Finite B X] (hX : projDim B (ModuleCat.of B X) < ⊤)
    (Y : ModuleCat.{0} B) (d : ℕ)
    (h : letI : HasExt.{0} (ModuleCat.{0} B) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} B)
      Nontrivial (Ext.{0} (ModuleCat.of B X) Y d)) : (d : ℕ∞) ≤ finitisticDim B := by
  calc
    (d : ℕ∞) ≤ projDim B (ModuleCat.of B X) := by
      unfold projDim
      exact le_iSup_of_le Y (le_iSup_of_le d (le_iSup (fun _ => (d : ℕ∞)) h))
    _ ≤ finitisticDim B := by
      unfold finitisticDim
      apply le_iSup_of_le X
      apply le_iSup_of_le ‹AddCommGroup X›
      apply le_iSup_of_le ‹Module B X›
      apply le_iSup_of_le ‹Module.Finite B X›
      exact le_iSup (fun _ => projDim B (ModuleCat.of B X)) hX

/-- A nonprojective indecomposable has nonzero positive self-Ext over the selfinjective algebra. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A] [Module.Finite K A]
    [Module.Injective A A] (N : Type) [AddCommGroup N] [Module A N] [Module.Finite A N],
    IsIndecomposable A N → ¬ Module.Projective A N → ∃ k, PositiveSelfExt A N k

/-- Finite projective dimensions are bounded above by dimensions of finitely generated
finite-projective-dimension tilting modules over the endomorphism algebra. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A] [Module.Finite K A]
    [Module.Injective A A] (N : Type) [AddCommGroup N] [Module A N] [Module.Finite A N],
    IsIndecomposable A N → ¬ Module.Projective A N →
    let B := Module.End A (A × N)
    ∀ (X : Type) [AddCommGroup X] [Module B X] [Module.Finite B X],
      projDim B (ModuleCat.of B X) < ⊤ →
      ∃ (T : Type) (_ : AddCommGroup T) (_ : Module B T) (_ : Module.Finite B T),
        FiniteTilting B (ModuleCat.of B T) ∧ projDim B (ModuleCat.of B X) ≤ projDim B (ModuleCat.of B T)

/-- The first positive self-Ext degree controls higher Ext from tilting modules. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A] [Module.Finite K A]
    [Module.Injective A A] (N : Type) [AddCommGroup N] [Module A N] [Module.Finite A N],
    IsIndecomposable A N → ¬ Module.Projective A N → ∀ k, FirstSelfExt A N k →
    let B := Module.End A (A × N)
    letI : HasExt.{0} (ModuleCat.{0} B) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} B)
    ∀ (T : Type) [AddCommGroup T] [Module B T] [Module.Finite B T], FiniteTilting B (ModuleCat.of B T) →
      ∀ (Y : ModuleCat.{0} B) (j : ℕ), k + 1 < j → Subsingleton (Ext.{0} (ModuleCat.of B T) Y j)

/-- A finite-projective-dimension witness realizes the threshold in some Ext group. -/
def H4 : Prop :=
  ∀ (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A] [Module.Finite K A]
    [Module.Injective A A] (N : Type) [AddCommGroup N] [Module A N] [Module.Finite A N],
    IsIndecomposable A N → ¬ Module.Projective A N → ∀ k, FirstSelfExt A N k →
    let B := Module.End A (A × N)
    letI : HasExt.{0} (ModuleCat.{0} B) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} B)
    ∃ (X : Type) (_ : AddCommGroup X) (_ : Module B X) (_ : Module.Finite B X) (Y : ModuleCat.{0} B),
      projDim B (ModuleCat.of B X) < ⊤ ∧ Nontrivial (Ext.{0} (ModuleCat.of B X) Y (k + 1))

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_259602.main := by
  classical
  intro h₁ h₂ h₃ h₄ K _ A _ _ _ _ N _ _ _ hInd hNon
  let B := Module.End A (A × N)
  have hex := h₁ K A N hInd hNon
  let k := Nat.find hex
  have hk : FirstSelfExt A N k := ⟨Nat.find_spec hex, fun _ => Nat.find_min' hex⟩
  rw [dom_dim_of_first_ext hk]
  change ((k + 1 : ℕ) : ℕ∞) = finitisticDim B
  apply le_antisymm
  · obtain ⟨X, _, _, _, Y, hX, he⟩ := h₄ K A N hInd hNon k hk
    exact ext_le_finitistic hX Y (k + 1) he
  · unfold finitisticDim
    refine iSup_le fun X => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => iSup_le fun hX => ?_
    obtain ⟨T, _, _, _, hT, hXT⟩ := h₂ K A N hInd hNon X hX
    exact hXT.trans (proj_dim_le_of_ext (h₃ K A N hInd hNon k hk T hT))

end OMA.R_mo_259602_R1

import OMAReductions.R_mo_52552_R1
import Mathlib

theorem mo52552H1 : ∀ (G : Type) [Group G] [Finite G], Group.IsSolvable G →
    Subsingleton (groupHomology (Rep.trivial ℤ G ℤ) 1) → Subsingleton G := by
  intro G _ _ hsol hH
  have e := groupHomology.H1AddEquivOfIsTrivial (Rep.trivial ℤ G ℤ)
  have h1 : Subsingleton (TensorProduct ℤ (Additive (Abelianization G)) ℤ) :=
    e.symm.injective.subsingleton
  have h2 : Subsingleton (Additive (Abelianization G)) :=
    (TensorProduct.rid ℤ (Additive (Abelianization G))).symm.injective.subsingleton
  have h3 : Subsingleton (Abelianization G) := Additive.ofMul.injective.subsingleton
  have hcomm : commutator G = ⊤ := by
    rw [eq_top_iff]
    intro g _
    have : (Abelianization.of g : Abelianization G) = 1 := Subsingleton.elim _ _
    exact (QuotientGroup.eq_one_iff g).mp this
  have hall : ∀ n, derivedSeries G n = ⊤ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [derivedSeries_succ, ih, ← commutator_def, hcomm]
  obtain ⟨n, hn⟩ := hsol.solvable
  rw [hall n] at hn
  constructor
  intro a b
  have ha : a ∈ (⊥ : Subgroup G) := hn ▸ Subgroup.mem_top a
  have hb : b ∈ (⊥ : Subgroup G) := hn ▸ Subgroup.mem_top b
  rw [Subgroup.mem_bot] at ha hb
  rw [ha, hb]

theorem OMA.solution : OMA.R_mo_52552_R1.H1 := mo52552H1

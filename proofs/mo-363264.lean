import OMAStatements.S_mo_363264
import Mathlib

namespace OMA.Aux363264

open OMA.S_mo_363264

/-- the family of posets: reals, a point, the integers, then points. -/
noncomputable def Pf : ℕ → PartOrd.{0}
  | 0 => PartOrd.of ℝ
  | 2 => PartOrd.of ℤ
  | _ => PartOrd.of PUnit

/-- an element of the product with a prescribed integer coordinate. -/
noncomputable def mkPt (z : ℤ) : (n : ℕ) → Pf (n + 1)
  | 0 => PUnit.unit
  | 1 => z
  | (_ + 2) => PUnit.unit

/-- the integer coordinate of an element of the product. -/
noncomputable def coord (f : (n : ℕ) → Pf (n + 1)) : ℤ := f 1

theorem coord_mkPt (z : ℤ) : coord (mkPt z) = z := rfl

theorem coord_mono {a b : (n : ℕ) → Pf (n + 1)} (h : b ≤ a) : coord b ≤ coord a := h 1

theorem distrib_of_subsingleton (X : Type) [PartialOrder X] [Subsingleton X]
    (κ : Cardinal.{0}) : distributive X κ := by
  intro I _ D hD p
  refine ⟨p, le_refl p, ?_⟩
  simp only [Set.mem_iInter]
  intro i
  obtain ⟨q, _, hqD⟩ := (hD i).1 p
  have : q = p := Subsingleton.elim _ _
  rw [← this]
  exact hqD

theorem distrib_succ_one (X : Type) [PartialOrder X] :
    distributive X (Order.succ (1 : Cardinal.{0})) := by
  intro I hI D hD p
  have hI1 : Cardinal.mk I ≤ 1 := Order.lt_succ_iff.mp hI
  have hsub : Subsingleton I := Cardinal.le_one_iff_subsingleton.mp hI1
  by_cases hne : Nonempty I
  · obtain ⟨i0⟩ := hne
    obtain ⟨q, hq, hqD⟩ := (hD i0).1 p
    refine ⟨q, hq, ?_⟩
    simp only [Set.mem_iInter]
    intro i
    have : i = i0 := Subsingleton.elim _ _
    rw [this]
    exact hqD
  · refine ⟨p, le_refl p, ?_⟩
    simp only [Set.mem_iInter]
    intro i
    exact absurd ⟨i⟩ hne

theorem hyp : ∀ n, distributive (Pf (n + 1)) (Order.succ (Cardinal.mk (Pf n))) := by
  intro n
  match n with
  | 0 => exact @distrib_of_subsingleton (Pf 1) _ (inferInstanceAs (Subsingleton PUnit)) _
  | 1 =>
    have h1 : Cardinal.mk (Pf 1) = 1 := by
      show Cardinal.mk PUnit = 1
      simp
    rw [h1]
    exact distrib_succ_one _
  | (m + 2) =>
    exact @distrib_of_subsingleton (Pf (m + 2 + 1)) _ (inferInstanceAs (Subsingleton PUnit)) _

end OMA.Aux363264

theorem OMA.solution : type_of% @OMA.S_mo_363264.main := by
  intro h
  have key := h OMA.Aux363264.Pf OMA.Aux363264.hyp
  have hlt : Cardinal.mk ℕ < Cardinal.mk (OMA.Aux363264.Pf 0) := by
    show Cardinal.mk ℕ < Cardinal.mk ℝ
    rw [Cardinal.mk_nat, Cardinal.mk_real]
    exact Cardinal.aleph0_lt_continuum
  have h1 := key ℕ hlt (fun k => {f | OMA.Aux363264.coord f ≤ -(k : ℤ)}) (by
    intro k
    constructor
    · intro p
      refine ⟨OMA.Aux363264.mkPt (min (OMA.Aux363264.coord p) (-(k : ℤ))), ?_, ?_⟩
      · intro n
        match n with
        | 0 => exact trivial
        | 1 => exact @min_le_left ℤ _ (OMA.Aux363264.coord p) (-(k : ℤ))
        | (m + 2) => exact trivial
      · show OMA.Aux363264.coord (OMA.Aux363264.mkPt (min (OMA.Aux363264.coord p) (-(k : ℤ)))) ≤ -(k : ℤ)
        rw [OMA.Aux363264.coord_mkPt]
        exact min_le_right _ _
    · intro a b hba ha
      exact le_trans (OMA.Aux363264.coord_mono hba) ha)
  obtain ⟨q, _, hq⟩ := h1 (OMA.Aux363264.mkPt 0)
  have h2 : OMA.Aux363264.coord q ≤ -(((OMA.Aux363264.coord q).natAbs + 1 : ℕ) : ℤ) := Set.mem_iInter.mp hq _
  push_cast at h2
  have h3 := neg_abs_le (OMA.Aux363264.coord q)
  linarith

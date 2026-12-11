import OMAStatements.S_mo_483011
import Mathlib

namespace OMA.R_mo_483011_R1

open OMA.S_mo_483011

/-- Left translations on square-summable functions form a monoid representation
which acts by left multiplication on the delta vectors. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G], ∃ regular : G →* Operator G,
    ∀ g h : G, regular g (delta h) = delta (g * h)

/-- A finite group-ring certificate. The algebraic intertwiner and its
approximate inverse have two defects of reduced norm strictly below one. -/
def H2 : Prop :=
  ∃ (G : Type) (group : Group G),
    letI : Group G := group
    (∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1) ∧
    ∃ x y : G, (∀ h : G, h * x * h⁻¹ ≠ y) ∧
      ∃ a b : MonoidAlgebra ℂ G,
        a * MonoidAlgebra.of ℂ G x = MonoidAlgebra.of ℂ G y * a ∧
        ∀ regular : G →* Operator G,
          (∀ g h : G, regular g (delta h) = delta (g * h)) →
          let eval := MonoidAlgebra.lift ℂ (Operator G) G regular
          ‖1 - eval (a * b)‖ < 1 ∧ ‖1 - eval (b * a)‖ < 1

theorem main : H1 → H2 → type_of% @OMA.S_mo_483011.main := by
  classical
  intro h₁ h₂
  obtain ⟨G, group, htor, x, y, hnonconj, a, b, hinter, hnorm⟩ := h₂
  letI : Group G := group
  obtain ⟨regular, hdelta⟩ := h₁ G
  let A := (Algebra.adjoin ℂ (Set.range (regular : G → Operator G))).topologicalClosure
  letI : CompleteSpace A := (Subalgebra.isClosed_topologicalClosure _).completeSpace_coe
  let eval := MonoidAlgebra.lift ℂ (Operator G) G regular
  have eval_mem (c : MonoidAlgebra ℂ G) : eval c ∈ A := by
    change MonoidAlgebra.lift ℂ (Operator G) G regular c ∈ A
    rw [MonoidAlgebra.lift_apply, Finsupp.sum]
    exact A.sum_mem fun g _ => A.smul_mem
      (Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin ⟨g, rfl⟩)) _
  let u : A := ⟨eval a, eval_mem a⟩
  let w : A := ⟨eval b, eval_mem b⟩
  obtain ⟨hab, hba⟩ := hnorm regular hdelta
  rw [map_mul] at hab hba
  have hab' : ‖1 - u * w‖ < 1 := hab
  have hba' : ‖1 - w * u‖ < 1 := hba
  let r := Units.oneSub (1 - u * w) hab'
  let l := Units.oneSub (1 - w * u) hba'
  have hr : (r : A) = u * w := by change 1 - (1 - u * w) = u * w; abel
  have hl : (l : A) = w * u := by change 1 - (1 - w * u) = w * u; abel
  let vr : A := w * ↑r⁻¹
  let vl : A := ↑l⁻¹ * w
  have hright : u * vr = 1 := by
    change u * (w * ↑r⁻¹) = 1
    rw [← mul_assoc, ← hr, Units.mul_inv]
  have hleft : vl * u = 1 := by
    change (↑l⁻¹ * w) * u = 1
    rw [mul_assoc, ← hl, Units.inv_mul]
  have heq : vl = vr := by
    calc
      vl = vl * (u * vr) := by rw [hright, mul_one]
      _ = vr := by rw [← mul_assoc, hleft, one_mul]
  have hleft' : vr * u = 1 := heq ▸ hleft
  have hu : eval a * regular x = regular y * eval a := by
    have h := congrArg eval hinter
    simpa only [map_mul, eval, MonoidAlgebra.lift_of] using h
  exact ⟨G, group, htor, x, y, regular, hnonconj, hdelta,
    u, vr, u.property, vr.property,
    congrArg Subtype.val hright, congrArg Subtype.val hleft', hu⟩

end OMA.R_mo_483011_R1

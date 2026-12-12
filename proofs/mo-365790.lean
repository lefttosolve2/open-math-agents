import OMAStatements.S_mo_365790
import Mathlib

-- Problem: mo-365790
-- Upstream: https://mathoverflow.net/questions/365790
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_365790 MonoidAlgebra

namespace OMA.Aux_mo_365790

variable {R : Type} [Ring R]

def swapU (u : Rˣ) :=
  elemUpperUnit (u : R) * elemLowerUnit (-↑(u⁻¹) : R) * elemUpperUnit (u : R)

lemma swapVal (u : Rˣ) :
    (swapU u).val = Matrix.of ![![0, (u : R)], ![-↑(u⁻¹), 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swapU, elemUpperUnit, elemLowerUnit, Matrix.mul_apply, Fin.sum_univ_two]

lemma diagonal (u : Rˣ) : diagUnit2 u u⁻¹ ∈ elementarySubgroup2 R := by
  have hs (v : Rˣ) : swapU v ∈ elementarySubgroup2 R := by
    have hu (x : R) : elemUpperUnit x ∈ elementarySubgroup2 R :=
      Subgroup.subset_closure (Or.inl ⟨x, rfl⟩)
    have hl (x : R) : elemLowerUnit x ∈ elementarySubgroup2 R :=
      Subgroup.subset_closure (Or.inr ⟨x, rfl⟩)
    exact (elementarySubgroup2 R).mul_mem ((elementarySubgroup2 R).mul_mem
      (hu _) (hl _)) (hu _)
  have e : diagUnit2 u u⁻¹ = swapU u * (swapU (1 : Rˣ))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    apply Units.ext
    rw [Units.val_mul, swapVal, swapVal]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagUnit2, Matrix.mul_apply, Fin.sum_univ_two]
  rw [e]
  exact (elementarySubgroup2 R).mul_mem (hs _) ((elementarySubgroup2 R).inv_mem (hs _))

lemma dm (a b c d : Rˣ) :
    diagUnit2 a b * diagUnit2 c d = diagUnit2 (a*c) (b*d) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagUnit2, Matrix.mul_apply, Fin.sum_univ_two]

lemma lone (x : MonoidAlgebra ℤ Unit) : x = single 1 (x.coeff 1) := by
  ext
  simp

abbrev C := Multiplicative (ZMod 5)

noncomputable def t (i : ZMod 5) : MonoidAlgebra ℤ C := single (Multiplicative.ofAdd i) 1

lemma tm (i j : ZMod 5) : t i * t j = t (i+j) := by
  simp [t, single_mul_single]

lemma prod5 : (-1 + t 1 + t 4) * (-1 + t 2 + t 3) = 1 := by
  simp only [add_mul, mul_add, neg_mul, mul_neg, one_mul, mul_one, tm]
  rw [show (1+2 : ZMod 5) = 3 by decide, show (1+3 : ZMod 5) = 4 by decide,
      show (4+2 : ZMod 5) = 1 by decide, show (4+3 : ZMod 5) = 2 by decide]
  abel

end OMA.Aux_mo_365790

open OMA.Aux_mo_365790

theorem OMA.solution : type_of% @OMA.S_mo_365790.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro R _ u a b
    refine ⟨diagonal u, ?_⟩
    have h := (elementarySubgroup2 R).mul_mem
      ((elementarySubgroup2 R).mul_mem (diagonal a) (diagonal b)) (diagonal (b*a)⁻¹)
    rw [dm, dm, inv_inv, mul_inv_rev, ← mul_assoc, mul_assoc a⁻¹, inv_mul_cancel_left,
      inv_mul_cancel] at h
    exact h
  · have allOne (x : WhiteheadAb Unit) : x = 1 := by
      induction x using QuotientGroup.induction_on with
      | _ u =>
        apply (QuotientGroup.eq_one_iff u).mpr
        refine ⟨_, 1, Int.isUnit_iff.mp ?_, lone u.val⟩
        suffices hm : u.val.coeff 1 * u.inv.coeff 1 = 1 from
          ⟨⟨_, _, hm, (mul_comm _ _).trans hm⟩, rfl⟩
        have h := u.val_inv
        rw [lone u.val, lone u.inv, single_mul_single, MonoidAlgebra.one_def] at h
        have e := congrArg (fun x : MonoidAlgebra ℤ Unit => x.coeff 1) h
        simpa [Finsupp.single_apply] using e
    exact ⟨fun x y => (allOne x).trans (allOne y).symm⟩
  · intro G H _ _ φ
    let F := Units.map (mapDomainRingHom ℤ φ).toMonoidHom
    refine ⟨QuotientGroup.lift (trivialUnits G) ((QuotientGroup.mk' (trivialUnits H)).comp F)
      ?_, fun _ => rfl⟩
    rintro u ⟨s, g, hs, hu⟩
    apply (QuotientGroup.eq_one_iff (N := trivialUnits H) (F u)).mpr
    refine ⟨s, φ g, hs, ?_⟩
    change mapDomain φ u.val = _
    rw [hu, mapDomain_single]
  · let u : (MonoidAlgebra ℤ C)ˣ :=
      ⟨-1 + t 1 + t 4, -1 + t 2 + t 3, prod5, (mul_comm _ _).trans prod5⟩
    refine ⟨QuotientGroup.mk u, fun h => ?_⟩
    obtain ⟨s, g, _, hg⟩ := (QuotientGroup.eq_one_iff (N := trivialUnits C) u).mp h
    have e (i : ZMod 5) := congrArg
      (fun x : MonoidAlgebra ℤ C => x.coeff (Multiplicative.ofAdd i)) hg
    have h0 := e 0
    have h1 := e 1
    simp [u, t, MonoidAlgebra.one_def, Finsupp.single_apply, show (4 : ZMod 5) ≠ 0 by decide,
      show (4 : ZMod 5) ≠ 1 by decide] at h0 h1
    have hn : (1 : C) ≠ Multiplicative.ofAdd 1 := by decide
    by_cases q : g = 1
    · simp [q, hn] at h1
    · simp [q, show (1 : ZMod 5) ≠ 0 by decide] at h0
  · intro Obj W _ Hom idH comp home pushF τ hid hc ht hz hi X' X Y Y' hx f hy ax ay
    have e : τ (comp hy (comp f hx)) = pushF hy (τ f) := by
      rw [ht, ht, hz hx ax, hz hy ay, map_zero, add_zero, zero_add]
    refine ⟨e, ?_⟩
    rw [e]
    constructor
    · intro h
      obtain ⟨k, hk, _⟩ := hi hy ay
      have he := hc k hy
      rw [hk, hid] at he
      simpa [h] using DFunLike.congr_fun he (τ f)
    · intro h
      rw [h, map_zero]

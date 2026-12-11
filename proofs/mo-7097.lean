import OMAStatements.S_mo_7097
import Mathlib

/-!
The statement is false.  Take `G` the dihedral group of order 8 with the discrete
topology and `H = {1, r^2}`, its commutator subgroup, with the sign character of `H`
as a one-dimensional unitary representation.  Every unitary operator of a
one-dimensional space is a scalar, so one-dimensional representations of `G`
are trivial on the commutator `r^2 = [s, r]`; a unitary equivalence would then
conjugate the identity to `-1`, which is impossible.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_7097.main) := by
  intro h
  let _ : TopologicalSpace (DihedralGroup 4) := ⊥
  have hd : DiscreteTopology (DihedralGroup 4) := ⟨rfl⟩
  have hg : IsTopologicalGroup (DihedralGroup 4) :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  have hr : (DihedralGroup.r 2 : DihedralGroup 4) ≠ 1 := by decide
  have hrr : (DihedralGroup.r 2 * DihedralGroup.r 2 : DihedralGroup 4) = 1 := by decide
  let H : Subgroup (DihedralGroup 4) :=
    { carrier := {x | x = 1 ∨ x = DihedralGroup.r 2}
      mul_mem' := by
        rintro a b (rfl | rfl) (rfl | rfl) <;> (change _ = _ ∨ _ = _; decide)
      one_mem' := Or.inl rfl
      inv_mem' := by
        rintro a (rfl | rfl) <;> (change _ = _ ∨ _ = _; decide) }
  let ρ : H →* (EuclideanSpace ℂ (Fin 1) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 1)) :=
    { toFun := fun x => if x.1 = 1 then 1 else LinearIsometryEquiv.neg ℂ
      map_one' := if_pos rfl
      map_mul' := by
        rintro ⟨a, ha⟩ ⟨b, hb⟩
        change (if a * b = 1 then
            (1 : EuclideanSpace ℂ (Fin 1) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 1))
          else LinearIsometryEquiv.neg ℂ) =
          (if a = 1 then 1 else LinearIsometryEquiv.neg ℂ) *
            (if b = 1 then 1 else LinearIsometryEquiv.neg ℂ)
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · rw [one_mul, if_pos rfl, one_mul]
        · rw [one_mul, if_neg hr, if_pos rfl, one_mul]
        · rw [mul_one, if_neg hr, if_pos rfl, mul_one]
        · rw [hrr, if_pos rfl, if_neg hr]
          exact LinearIsometryEquiv.ext fun v => (neg_neg v).symm }
  have hmem : DihedralGroup.r 2 ∈ H := Or.inr rfl
  obtain ⟨π, -, U, hU⟩ := h (DihedralGroup 4) H 1 ρ
  have hscal : ∀ (f : EuclideanSpace ℂ (Fin 1) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 1))
      (v : EuclideanSpace ℂ (Fin 1)),
      f v = (f (EuclideanSpace.single 0 1) 0) • v := by
    intro f v
    have hv : v = (v 0) • (EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 1)) := by
      ext i
      fin_cases i
      simp
    have hfe : f (EuclideanSpace.single 0 1) =
        (f (EuclideanSpace.single 0 1) 0) • (EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 1)) := by
      ext i
      fin_cases i
      simp
    calc f v = f ((v 0) • (EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 1))) := by rw [← hv]
      _ = (v 0) • f (EuclideanSpace.single 0 1) := LinearIsometryEquiv.map_smul _ _
      _ = (v 0) • ((f (EuclideanSpace.single 0 1) 0) •
            (EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 1))) := by rw [← hfe]
      _ = (f (EuclideanSpace.single 0 1) 0) •
            ((v 0) • (EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 1))) := smul_comm _ _ _
      _ = (f (EuclideanSpace.single 0 1) 0) • v := by rw [← hv]
  have hcomm : ∀ f g : EuclideanSpace ℂ (Fin 1) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 1),
      f * g = g * f := by
    intro f g
    refine LinearIsometryEquiv.ext fun v => ?_
    change f (g v) = g (f v)
    rw [hscal g v, LinearIsometryEquiv.map_smul, hscal f v, LinearIsometryEquiv.map_smul,
      hscal g v, smul_comm]
  have hr2 : (DihedralGroup.r 2 : DihedralGroup 4) =
      DihedralGroup.sr 0 * DihedralGroup.r 1 * (DihedralGroup.sr 0)⁻¹ * (DihedralGroup.r 1)⁻¹ := by
    decide
  have hπ : π (DihedralGroup.r 2) = 1 := by
    rw [hr2, map_mul, map_mul, map_mul, map_inv, map_inv,
      hcomm (π (DihedralGroup.sr 0)) (π (DihedralGroup.r 1)), mul_inv_cancel_right,
      mul_inv_cancel]
  have h3 : ρ ⟨DihedralGroup.r 2, hmem⟩ = LinearIsometryEquiv.neg ℂ :=
    if_neg (t := (1 : EuclideanSpace ℂ (Fin 1) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 1))) hr
  have h1 : U (π (DihedralGroup.r 2) (EuclideanSpace.single 0 1)) =
      ρ ⟨DihedralGroup.r 2, hmem⟩ (U (EuclideanSpace.single 0 1)) :=
    hU ⟨DihedralGroup.r 2, hmem⟩ (EuclideanSpace.single 0 1)
  rw [hπ, h3] at h1
  have h4 : U (EuclideanSpace.single 0 1) = -(U (EuclideanSpace.single 0 1)) := h1
  have h5 : (2 : ℂ) • U (EuclideanSpace.single 0 1) = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h4]
    exact add_neg_cancel _
  have h6 : U (EuclideanSpace.single 0 1) = 0 := (smul_eq_zero.1 h5).resolve_left two_ne_zero
  have h7 : (EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 1)) = 0 :=
    (map_eq_zero_iff U U.injective).1 h6
  have h8 := congrArg (fun w : EuclideanSpace ℂ (Fin 1) => w 0) h7
  simp at h8

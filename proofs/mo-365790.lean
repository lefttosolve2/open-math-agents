import OMAStatements.S_mo_365790
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_365790.Pf

open OMA.S_mo_365790

lemma diag_eq {R : Type} [Ring R] (u : Rˣ) :
    diagUnit2 u u⁻¹ = elemUpperUnit (u : R) * elemLowerUnit (-((u⁻¹ : Rˣ) : R)) *
      elemUpperUnit (u : R) * (elemUpperUnit (-1) * elemLowerUnit 1 * elemUpperUnit (-1)) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagUnit2, elemUpperUnit, elemLowerUnit, Matrix.mul_apply, Fin.sum_univ_two]

lemma comm_eq {R : Type} [Ring R] (a b : Rˣ) :
    diagUnit2 (a * b * a⁻¹ * b⁻¹) 1 =
      diagUnit2 (a * b) (a * b)⁻¹ * diagUnit2 a⁻¹ a⁻¹⁻¹ * diagUnit2 b⁻¹ b⁻¹⁻¹ := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagUnit2, Matrix.mul_apply, Fin.sum_univ_two, mul_assoc]

lemma up_mem {R : Type} [Ring R] (r : R) : elemUpperUnit r ∈ elementarySubgroup2 R :=
  Subgroup.subset_closure (Or.inl ⟨r, rfl⟩)

lemma low_mem {R : Type} [Ring R] (r : R) : elemLowerUnit r ∈ elementarySubgroup2 R :=
  Subgroup.subset_closure (Or.inr ⟨r, rfl⟩)

lemma diag_mem {R : Type} [Ring R] (u : Rˣ) : diagUnit2 u u⁻¹ ∈ elementarySubgroup2 R := by
  rw [diag_eq]
  refine Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (up_mem _) (low_mem _))
    (up_mem _)) (Subgroup.mul_mem _ (Subgroup.mul_mem _ (up_mem _) (low_mem _)) (up_mem _))

lemma part1 : ∀ (R : Type) [Ring R] (u a b : Rˣ),
      diagUnit2 u u⁻¹ ∈ elementarySubgroup2 R ∧
      diagUnit2 (a * b * a⁻¹ * b⁻¹) 1 ∈ elementarySubgroup2 R := by
  intro R _ u a b
  refine ⟨diag_mem u, ?_⟩
  rw [comm_eq]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (diag_mem _) (diag_mem _)) (diag_mem _)

lemma unit_single (x : MonoidAlgebra ℤ Unit) : x = MonoidAlgebra.single () (x.coeff ()) := by
  ext
  simp [MonoidAlgebra.coeff_single]

lemma triv_unit (u : (MonoidAlgebra ℤ Unit)ˣ) : u ∈ trivialUnits Unit := by
  have h1 := unit_single (u : MonoidAlgebra ℤ Unit)
  have h2 := unit_single ((u⁻¹ : (MonoidAlgebra ℤ Unit)ˣ) : MonoidAlgebra ℤ Unit)
  have h3 : (u : MonoidAlgebra ℤ Unit) * ((u⁻¹ : (MonoidAlgebra ℤ Unit)ˣ) :
      MonoidAlgebra ℤ Unit) = 1 := u.mul_inv
  rw [h1, h2, MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def] at h3
  have h4 := MonoidAlgebra.single_right_injective h3
  refine ⟨(u : MonoidAlgebra ℤ Unit).coeff (), (), ?_, h1⟩
  exact Int.eq_one_or_neg_one_of_mul_eq_one h4

lemma part2a : Subsingleton (WhiteheadAb Unit) := by
  constructor
  intro x y
  induction x using QuotientGroup.induction_on with
  | H u =>
  induction y using QuotientGroup.induction_on with
  | H v =>
  rw [QuotientGroup.eq]
  exact triv_unit _

lemma part2b : ∀ (G H : Type) [CommGroup G] [CommGroup H] (φ : G →* H),
        ∃ Φ : WhiteheadAb G →* WhiteheadAb H,
          ∀ u : (MonoidAlgebra ℤ G)ˣ,
            Φ (QuotientGroup.mk u) =
              QuotientGroup.mk (Units.map (MonoidAlgebra.mapDomainRingHom ℤ φ).toMonoidHom u) := by
  intro G H _ _ φ
  refine ⟨QuotientGroup.map (trivialUnits G) (trivialUnits H)
    (Units.map (MonoidAlgebra.mapDomainRingHom ℤ φ).toMonoidHom) ?_, fun u => rfl⟩
  rintro u ⟨s, g, hs, hu⟩
  refine ⟨s, φ g, hs, ?_⟩
  simp [hu, MonoidAlgebra.mapDomainRingHom, MonoidAlgebra.mapDomain_single]

abbrev C5 := Multiplicative (ZMod 5)

noncomputable def hu : MonoidAlgebra ℤ C5 :=
  MonoidAlgebra.single (Multiplicative.ofAdd 0) (-1) +
  MonoidAlgebra.single (Multiplicative.ofAdd 1) 1 +
  MonoidAlgebra.single (Multiplicative.ofAdd 4) 1

noncomputable def hv : MonoidAlgebra ℤ C5 :=
  MonoidAlgebra.single (Multiplicative.ofAdd 0) (-1) +
  MonoidAlgebra.single (Multiplicative.ofAdd 2) 1 +
  MonoidAlgebra.single (Multiplicative.ofAdd 3) 1

lemma huv : hu * hv = 1 := by
  simp only [hu, hv, add_mul, mul_add, MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def,
    ← ofAdd_add]
  ext g
  simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, Finsupp.add_apply,
    Finsupp.single_apply]
  revert g
  decide


noncomputable def hU : (MonoidAlgebra ℤ C5)ˣ where
  val := hu
  inv := hv
  val_inv := huv
  inv_val := by rw [mul_comm]; exact huv

lemma hu_coeff0 : hu.coeff (Multiplicative.ofAdd 0) = -1 := by
  simp only [hu, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, Finsupp.add_apply,
    Finsupp.single_apply]
  decide

lemma hu_coeff1 : hu.coeff (Multiplicative.ofAdd 1) = 1 := by
  simp only [hu, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, Finsupp.add_apply,
    Finsupp.single_apply]
  decide

lemma part3 : ∃ x : WhiteheadAb (Multiplicative (ZMod 5)), x ≠ 1 := by
  refine ⟨QuotientGroup.mk hU, ?_⟩
  intro h
  rw [QuotientGroup.eq_one_iff] at h
  obtain ⟨s, g, hs, hg⟩ := h
  have e0 := hu_coeff0
  have e1 := hu_coeff1
  change hu = _ at hg
  rw [hg, MonoidAlgebra.coeff_single, Finsupp.single_apply] at e0 e1
  split_ifs at e0 e1 with h0 h1
  · rw [e0] at e1
    exact absurd e1 (by decide)
  all_goals simp_all

lemma part4 : ∀ (Obj : Type) (W : Obj → Type) [∀ X, AddCommGroup (W X)]
      (Hom : Obj → Obj → Type)
      (idHom : ∀ X, Hom X X)
      (compHom : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z)
      (isHomeo : ∀ {X Y}, Hom X Y → Prop)
      (push : ∀ {X Y}, Hom X Y → W X →+ W Y)
      (τ : ∀ {X Y}, Hom X Y → W Y),
      (∀ X, push (idHom X) = AddMonoidHom.id (W X)) →
      (∀ {X Y Z} (g : Hom Y Z) (f : Hom X Y),
        push (compHom g f) = (push g).comp (push f)) →
      (∀ {X Y Z} (g : Hom Y Z) (f : Hom X Y),
        τ (compHom g f) = τ g + push g (τ f)) →
      (∀ {X Y} (h : Hom X Y), isHomeo h → τ h = 0) →
      (∀ {X Y} (h : Hom X Y), isHomeo h →
        ∃ hinv : Hom Y X, compHom hinv h = idHom X ∧ compHom h hinv = idHom Y) →
      ∀ {X' X Y Y' : Obj} (hX : Hom X' X) (f : Hom X Y) (hY : Hom Y Y'),
        isHomeo hX → isHomeo hY →
          τ (compHom hY (compHom f hX)) = push hY (τ f) ∧
          (τ (compHom hY (compHom f hX)) = 0 ↔ τ f = 0) := by
  intro Obj W _ Hom idHom compHom isHomeo push τ hid hcomp htau hhom hinv X' X Y Y' hX f hY
    hXh hYh
  have key : τ (compHom hY (compHom f hX)) = push hY (τ f) := by
    rw [htau, htau, hhom hY hYh, hhom hX hXh, map_zero, add_zero, zero_add]
  refine ⟨key, ?_⟩
  rw [key]
  obtain ⟨g, hg1, _⟩ := hinv hY hYh
  constructor
  · intro h
    have h2 := congrArg (push g) h
    rw [map_zero, ← AddMonoidHom.comp_apply, ← hcomp, hg1, hid] at h2
    exact h2
  · intro h
    rw [h, map_zero]

end OMA.S_mo_365790.Pf

theorem OMA.solution : type_of% @OMA.S_mo_365790.main :=
  ⟨OMA.S_mo_365790.Pf.part1, ⟨OMA.S_mo_365790.Pf.part2a, OMA.S_mo_365790.Pf.part2b⟩,
    OMA.S_mo_365790.Pf.part3, OMA.S_mo_365790.Pf.part4⟩

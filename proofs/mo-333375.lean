import OMAStatements.S_mo_333375

open CategoryTheory CategoryTheory.Limits
open OMA.S_mo_333375

universe u v

namespace MO333375

variable {C : Type u} [Category.{v} C] [Abelian C] {X : C}

/-- A morphism into `B` dies in `B / A` exactly when it factors through `A`. -/
lemma comp_pi_eq_zero_iff {A B : Subobject X} (h : A ≤ B) {Z : C} (m : Z ⟶ (B : C)) :
    m ≫ cokernel.π (Subobject.ofLE A B h) = 0 ↔ A.Factors (m ≫ B.arrow) := by
  constructor
  · intro hm
    have e : m ≫ B.arrow = Abelian.monoLift (Subobject.ofLE A B h) m hm ≫ A.arrow := by
      rw [← Subobject.ofLE_arrow h, ← Category.assoc, Abelian.monoLift_comp]
    rw [e]
    exact Subobject.factors_comp_arrow _
  · intro hf
    have e : m = A.factorThru (m ≫ B.arrow) hf ≫ Subobject.ofLE A B h := by
      rw [← cancel_mono B.arrow, Category.assoc, Subobject.ofLE_arrow, Subobject.factorThru_arrow]
    rw [e, Category.assoc, cokernel.condition, comp_zero]

/-- If `B ≤ A ≤ B` the graded piece `B / A` vanishes. -/
lemma gr_zero_of_le {A B : Subobject X} (hAB : A ≤ B) (hBA : B ≤ A) :
    IsZero (cokernel (Subobject.ofLE A B hAB)) := by
  have hB : B.Factors (𝟙 (B : C) ≫ B.arrow) := Subobject.factors_comp_arrow _
  have h0 := (comp_pi_eq_zero_iff hAB (𝟙 _)).2 (Subobject.factors_of_le _ hBA hB)
  rw [Category.id_comp] at h0
  exact IsZero.of_epi_eq_zero _ h0

/-- A subquotient of a zero object is zero. -/
lemma subq_zero {Y Z : C} (h : IsSubquotient Y Z) (hz : IsZero Z) : IsZero Y := by
  obtain ⟨S, i, hi, q, hq, -⟩ := h
  exact IsZero.of_epi q (IsZero.of_mono i hz)

/-- The Zassenhaus-type step: if `A ≤ B`, `Cc ≤ D`, `B ⊓ Cc ≤ A` and `B ⊓ D` is not below `A`,
then `B / A` and `D / Cc` have a common nonzero subquotient. -/
lemma core {A B Cc D : Subobject X} (hAB : A ≤ B) (hCD : Cc ≤ D) (h1 : B ⊓ Cc ≤ A)
    (h2 : ¬ B ⊓ D ≤ A) :
    ∃ Y : C, ¬ IsZero Y ∧ IsSubquotient Y (cokernel (Subobject.ofLE A B hAB)) ∧
      IsSubquotient Y (cokernel (Subobject.ofLE Cc D hCD)) := by
  let g : ((B ⊓ D : Subobject X) : C) ⟶ cokernel (Subobject.ofLE A B hAB) :=
    Subobject.ofLE (B ⊓ D) B inf_le_left ≫ cokernel.π _
  let f : ((B ⊓ D : Subobject X) : C) ⟶ cokernel (Subobject.ofLE Cc D hCD) :=
    Subobject.ofLE (B ⊓ D) D inf_le_right ≫ cokernel.π _
  have hg : g ≠ 0 := by
    intro h0
    apply h2
    apply Subobject.le_of_factors
    have := (comp_pi_eq_zero_iff hAB (Subobject.ofLE (B ⊓ D) B inf_le_left)).1 h0
    rwa [Subobject.ofLE_arrow] at this
  have hkg : kernel.ι f ≫ g = 0 := by
    have hk : (kernel.ι f ≫ Subobject.ofLE (B ⊓ D) D inf_le_right) ≫
        cokernel.π (Subobject.ofLE Cc D hCD) = 0 := by
      rw [Category.assoc]
      exact kernel.condition f
    have hC := (comp_pi_eq_zero_iff hCD _).1 hk
    rw [Category.assoc, Subobject.ofLE_arrow] at hC
    have hB : B.Factors (kernel.ι f ≫ (B ⊓ D).arrow) := by
      rw [← Subobject.ofLE_arrow (inf_le_left : B ⊓ D ≤ B), ← Category.assoc]
      exact Subobject.factors_comp_arrow _
    have hBC : (B ⊓ Cc).Factors (kernel.ι f ≫ (B ⊓ D).arrow) :=
      (Subobject.inf_factors _).2 ⟨hB, hC⟩
    have hA := Subobject.factors_of_le _ h1 hBC
    change kernel.ι f ≫ Subobject.ofLE (B ⊓ D) B inf_le_left ≫
      cokernel.π (Subobject.ofLE A B hAB) = 0
    rw [← Category.assoc]
    apply (comp_pi_eq_zero_iff hAB _).2
    rw [Category.assoc, Subobject.ofLE_arrow]
    exact hA
  let h : Abelian.coimage f ⟶ cokernel (Subobject.ofLE A B hAB) :=
    cokernel.desc (kernel.ι f) g hkg
  have hfac : Abelian.coimage.π f ≫ h = g := cokernel.π_desc _ _ _
  refine ⟨Abelian.coimage h, ?_, ?_, ?_⟩
  · intro hz
    apply hg
    rw [← hfac, ← Abelian.coimage.fac h, hz.eq_of_tgt (Abelian.coimage.π h) 0, zero_comp,
      comp_zero]
  · exact ⟨Abelian.coimage h, Abelian.factorThruCoimage h, inferInstance, 𝟙 _, inferInstance,
      trivial⟩
  · exact ⟨Abelian.coimage f, Abelian.factorThruCoimage f, inferInstance, Abelian.coimage.π h,
      inferInstance, trivial⟩

/-- Every weight of a nonzero graded piece of one pure filtration is the weight of a nonzero
graded piece of any other pure filtration. -/
lemma weights_subset (W : WeightStructure C) (P Q : PureFiltration W X) :
    {z : ℤ | ∃ i : Fin P.n, P.w i = z ∧
      ¬ IsZero (cokernel (Subobject.ofLE (P.F i.castSucc) (P.F i.succ) (P.mono i)))} ⊆
    {z : ℤ | ∃ j : Fin Q.n, Q.w j = z ∧
      ¬ IsZero (cokernel (Subobject.ofLE (Q.F j.castSucc) (Q.F j.succ) (Q.mono j)))} := by
  classical
  rintro z ⟨i, rfl, hi⟩
  have hBA : ¬ P.F i.succ ≤ P.F i.castSucc := fun hle => hi (gr_zero_of_le _ hle)
  let QF : ℕ → Subobject X := fun k => if h : k < Q.n + 1 then Q.F ⟨k, h⟩ else ⊤
  have hQF : ∀ k (h : k < Q.n + 1), QF k = Q.F ⟨k, h⟩ := fun k h => dif_pos h
  have hex : ∃ k, ¬ (P.F i.succ ⊓ QF k ≤ P.F i.castSucc) :=
    ⟨Q.n, by rw [hQF Q.n (Nat.lt_succ_self _), Q.top, inf_top_eq]; exact hBA⟩
  obtain ⟨k, hk, hkmin⟩ : ∃ k, ¬ (P.F i.succ ⊓ QF k ≤ P.F i.castSucc) ∧
      ∀ m < k, P.F i.succ ⊓ QF m ≤ P.F i.castSucc :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => not_not.1 (Nat.find_min hex hm)⟩
  have hk0 : k ≠ 0 := by
    intro h0
    apply hk
    rw [h0, hQF 0 (Nat.succ_pos _), Q.zero, inf_bot_eq]
    exact bot_le
  have hkn : k ≤ Q.n := by
    by_contra hlt
    apply hBA
    have := hkmin Q.n (by omega)
    rwa [hQF Q.n (Nat.lt_succ_self _), Q.top, inf_top_eq] at this
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hjn : j < Q.n := by omega
  let jj : Fin Q.n := ⟨j, hjn⟩
  have e1 : QF j = Q.F jj.castSucc := hQF j (by omega)
  have e2 : QF (j + 1) = Q.F jj.succ := hQF (j + 1) (by omega)
  have h1 : P.F i.succ ⊓ Q.F jj.castSucc ≤ P.F i.castSucc := by
    rw [← e1]
    exact hkmin j (by omega)
  have h2 : ¬ P.F i.succ ⊓ Q.F jj.succ ≤ P.F i.castSucc := by
    rw [← e2, ← Nat.succ_eq_add_one, ← hj]
    exact hk
  obtain ⟨Y, hYnz, hY1, hY2⟩ := core (P.mono i) (Q.mono jj) h1 h2
  refine ⟨jj, ?_, ?_⟩
  · exact W.pure_unique (W.subquotient_pure (Q.pure jj) hY2) (W.subquotient_pure (P.pure i) hY1)
      hYnz
  · intro hz
    exact hYnz (subq_zero hY2 hz)

end MO333375

theorem OMA.solution : type_of% @OMA.S_mo_333375.main := by
  intro C _ _ W X P Q
  exact Set.Subset.antisymm (MO333375.weights_subset W P Q) (MO333375.weights_subset W Q P)

import OMAStatements.S_mo_293843

-- Credit: @para1lel

namespace OMA.R_mo_293843_R1

open Cardinal OMA.S_mo_293843

private theorem chooseHistory {I A : Type} [LT I] [WellFoundedLT I]
    (P : (i : I) → (∀ j : I, j < i → A) → A → Prop)
    (h : ∀ i prev, ∃ a, P i prev a) : ∃ f : I → A, ∀ i, P i (fun j _ => f j) (f i) := by
  classical
  let wf : WellFounded (fun j k : I => j < k) := wellFounded_lt
  let step (i : I) (prev : ∀ j : I, j < i → A) := (h i prev).choose
  let f : I → A := wf.fix step
  refine ⟨f, fun i => ?_⟩
  have hf : f i = step i (fun j _ => f j) := wf.fix_eq step i
  have hs : P i (fun j _ => f j) (step i (fun j _ => f j)) := (h i _).choose_spec
  exact hf.symm ▸ hs

private theorem mk_plane : #Plane = 𝔠 := by
  calc
    #Plane = #(ℝ × ℝ) := ((WithLp.equiv 2 (Fin 2 → ℝ)).trans (finTwoArrowEquiv ℝ)).cardinal_eq
    _ = 𝔠 := by simp only [Cardinal.mk_prod, Cardinal.lift_uzero, Cardinal.mk_real, Cardinal.continuum_mul_self]

/-- With a fixed midpoint and two old points, almost every choice in the sense
of category gives recurrent angle digits for the resulting four-point set. -/
def H1 : Prop :=
  ∀ p x y : Plane, IsMeagre {v : Plane | ¬ ∀ a ∈ ({v, AffineEquiv.pointReflection ℝ p v, x, y} : Set Plane),
    ∀ b ∈ ({v, AffineEquiv.pointReflection ℝ p v, x, y} : Set Plane),
    ∀ c ∈ ({v, AffineEquiv.pointReflection ℝ p v, x, y} : Set Plane),
      ¬ Collinear ℝ ({a, b, c} : Set Plane) →
      recurrentDigits (EuclideanGeometry.angle a b c / (2 * Real.pi))}

/-- Fewer than continuum many meagre subsets of the plane do not cover it. -/
def H2 : Prop :=
  ∀ (J : Type) (B : J → Set Plane), #J < 𝔠 → (∀ j, IsMeagre (B j)) →
    ∃ v : Plane, ∀ j, v ∉ B j

theorem main : H1 → H2 → type_of% @OMA.S_mo_293843.main := by
  classical
  intro hMeagre hAvoid
  let I := (𝔠 : Cardinal.{0}).ord.ToType
  have hEnum : #I = #Plane := (Cardinal.mk_ord_toType _).trans mk_plane.symm
  obtain ⟨e⟩ := Cardinal.eq.mp hEnum
  let J (i : I) := Option (Set.Iio i × Bool)
  let side (p v : Plane) (b : Bool) := if b then v else AffineEquiv.pointReflection ℝ p v
  let old (i : I) (prev : ∀ j : I, j < i → Plane) (a : J i) : Plane :=
    a.elim 0 (fun j => side (e j.1.val) (prev j.1.val j.1.property) j.2)
  let good (p v x y : Plane) : Prop :=
    ∀ a ∈ ({v, AffineEquiv.pointReflection ℝ p v, x, y} : Set Plane),
    ∀ b ∈ ({v, AffineEquiv.pointReflection ℝ p v, x, y} : Set Plane),
    ∀ c ∈ ({v, AffineEquiv.pointReflection ℝ p v, x, y} : Set Plane),
      ¬ Collinear ℝ ({a, b, c} : Set Plane) →
      recurrentDigits (EuclideanGeometry.angle a b c / (2 * Real.pi))
  have hJ (i : I) : #(J i × J i) < 𝔠 := by
    have hi : #(Set.Iio i) < 𝔠 := by
      simpa [I] using Cardinal.mk_Iio_lt i (by simp [I, Ordinal.type_toType])
    have h₂ : (2 : Cardinal) < 𝔠 := Cardinal.nat_lt_continuum 2
    have h₁ : (1 : Cardinal) < 𝔠 := Cardinal.nat_lt_continuum 1
    have hj : #(J i) < 𝔠 := by
      simp only [J, Cardinal.mk_option, Cardinal.mk_prod, Cardinal.mk_bool, Cardinal.lift_uzero]
      exact Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum
        (Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum hi h₂) h₁
    simp only [Cardinal.mk_prod, Cardinal.lift_uzero]
    exact Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum hj hj
  have choose_good (i : I) (prev : ∀ j : I, j < i → Plane) :
      ∃ v, ∀ x y : J i, good (e i) v (old i prev x) (old i prev y) := by
    let B : J i × J i → Set Plane := fun xy => {v | ¬ good (e i) v (old i prev xy.1) (old i prev xy.2)}
    obtain ⟨v, hv⟩ := hAvoid _ B (hJ i) (fun xy => hMeagre (e i) (old i prev xy.1) (old i prev xy.2))
    exact ⟨v, fun x y => not_not.mp (hv (x, y))⟩
  obtain ⟨f, f_good⟩ := chooseHistory
    (fun i prev v => ∀ x y : J i, good (e i) v (old i prev x) (old i prev y)) choose_good
  let vertex (i : I) (b : Bool) := side (e i) (f i) b
  have encode (i j : I) (h : j ≤ i) (b : Bool) :
      ∃ x : J i, vertex j b = old i (fun k _ => f k) x ∨
        vertex j b = f i ∨ vertex j b = AffineEquiv.pointReflection ℝ (e i) (f i) := by
    rcases lt_or_eq_of_le h with hlt | rfl
    · exact ⟨some (⟨j, hlt⟩, b), Or.inl rfl⟩
    · cases b
      · exact ⟨none, Or.inr (Or.inr rfl)⟩
      · exact ⟨none, Or.inr (Or.inl rfl)⟩
  have triangle_at (i j k : I) (b₁ b₂ b₃ : Bool) (hj : j ≤ i) (hk : k ≤ i) :
      ∀ a b c : Plane, ({a, b, c} : Set Plane) ⊆ {vertex i b₁, vertex j b₂, vertex k b₃} →
        ¬ Collinear ℝ ({a, b, c} : Set Plane) →
        recurrentDigits (EuclideanGeometry.angle a b c / (2 * Real.pi)) := by
    obtain ⟨x, hx⟩ := encode i j hj b₂
    obtain ⟨y, hy⟩ := encode i k hk b₃
    intro a b c hSub hCol
    have hQuartet : ({vertex i b₁, vertex j b₂, vertex k b₃} : Set Plane) ⊆
        {f i, AffineEquiv.pointReflection ℝ (e i) (f i), old i (fun j _ => f j) x,
          old i (fun j _ => f j) y} := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
      rcases hz with rfl | rfl | rfl
      · cases b₁
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
      · tauto
      · tauto
    have h := hSub.trans hQuartet
    exact f_good i x y a (h (by simp)) b (h (by simp)) c (h (by simp)) hCol
  let M : Set Plane := {x | ∃ i b, vertex i b = x}
  refine ⟨M, ?_, ?_⟩
  · rintro a ⟨i, b₁, rfl⟩ b ⟨j, b₂, rfl⟩ c ⟨k, b₃, rfl⟩ hCol
    rcases le_total i j with hij | hji
    · rcases le_total j k with hjk | hkj
      · exact triangle_at k i j b₃ b₁ b₂ (hij.trans hjk) hjk _ _ _ (by
          intro z
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          tauto) hCol
      · exact triangle_at j i k b₂ b₁ b₃ hij hkj _ _ _ (by
          intro z
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          tauto) hCol
    · rcases le_total i k with hik | hki
      · exact triangle_at k i j b₃ b₁ b₂ hik (hji.trans hik) _ _ _ (by
          intro z
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          tauto) hCol
      · exact triangle_at i j k b₁ b₂ b₃ hji hki _ _ _ Set.Subset.rfl hCol
  · intro p
    obtain ⟨i, rfl⟩ := e.surjective p
    exact Or.inr ⟨f i, ⟨i, true, rfl⟩, AffineEquiv.pointReflection ℝ (e i) (f i),
      ⟨i, false, rfl⟩, ((midpoint_eq_iff (R := ℝ)).mpr rfl).symm⟩

end OMA.R_mo_293843_R1

import OMAStatements.S_mo_85267

namespace OMA.X_mo_85267

open OMA.S_mo_85267 WeierstrassCurve

lemma elliptic : curve.IsElliptic := by
  constructor
  rw [isUnit_iff_ne_zero]
  norm_num [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

lemma coordinate_surjective : Function.Surjective coordinate := by
  intro u
  cases u with
  | infty => exact ⟨.zero, rfl⟩
  | coe x =>
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x^3-x) (n := 2) (by decide)
    have he : curve.toAffine.Equation x y := by
      simpa [Affine.equation_iff, curve, WeierstrassCurve.toAffine, sub_eq_add_neg] using hy
    have hn : curve.toAffine.Nonsingular x y :=
      (Affine.equation_iff_nonsingular_of_Δ_ne_zero
        (isUnit_iff_ne_zero.mp elliptic.isUnit)).mp he
    exact ⟨.some x y hn, rfl⟩

lemma coordinate_fiber (P Q : Point) : coordinate P = coordinate Q ↔ relation P Q := by
  cases P with
  | zero =>
    cases Q with
    | zero => simp [relation]
    | some x y h => simp [coordinate, relation, OnePoint.infty, OnePoint.some,
        ← Affine.Point.zero_def]
  | some x y h =>
    cases Q with
    | zero => simp [coordinate, relation, OnePoint.infty, OnePoint.some,
        Affine.Point.neg_some]
    | some u v k =>
      change (↑x : OnePoint ℂ) = ↑u ↔ _
      rw [OnePoint.coe_eq_coe, eq_comm (a := x)]
      exact Affine.Point.X_eq_iff

lemma quotient_coordinate : ∃ e : Quot relation ≃ OnePoint ℂ,
    ∀ P, e (Quot.mk relation P) = coordinate P := by
  let g : Quot relation → OnePoint ℂ :=
    Quot.lift coordinate fun P Q h => (coordinate_fiber P Q).mpr h
  have hg₁ : Function.Injective g := by
    intro a b
    refine Quot.inductionOn a ?_
    intro P
    refine Quot.inductionOn b ?_
    intro Q h
    exact Quot.sound ((coordinate_fiber P Q).mp h)
  have hg₂ : Function.Surjective g := by
    intro u
    obtain ⟨P, hP⟩ := coordinate_surjective u
    exact ⟨Quot.mk relation P, hP⟩
  exact ⟨Equiv.ofBijective g ⟨hg₁, hg₂⟩, fun _ => rfl⟩

lemma translation_witness : ∃ T : Point, T ≠ 0 ∧ T + T = 0 ∧
    Function.Involutive (diagonal T) ∧ ∀ P : Point × Point, diagonal T P ≠ P := by
  have hn : curve.toAffine.Nonsingular 0 0 := by
    rw [Affine.nonsingular_zero]
    norm_num [curve, WeierstrassCurve.toAffine]
  let T : Point := .some 0 0 hn
  have hne : T ≠ 0 := Affine.Point.some_ne_zero hn
  have hneg : -T = T := by
    dsimp only [T]
    rw [Affine.Point.neg_some hn]
    simp [Affine.negY, curve, WeierstrassCurve.toAffine] <;> rfl
  have hadd : T + T = 0 := by
    calc
      T + T = T + -T := by rw [hneg]
      _ = 0 := add_neg_cancel T
  refine ⟨T, hne, hadd, ?_, ?_⟩
  · rintro ⟨P, Q⟩
    simp [diagonal, add_assoc, hadd]
  · intro P hP
    have he := congrArg Prod.fst hP
    change P.1 + T = P.1 at he
    exact hne (add_left_cancel (he.trans (add_zero P.1).symm))

end OMA.X_mo_85267

open OMA.X_mo_85267

theorem OMA.solution : type_of% @OMA.S_mo_85267.main :=
  ⟨elliptic, coordinate_surjective, coordinate_fiber, quotient_coordinate, translation_witness⟩

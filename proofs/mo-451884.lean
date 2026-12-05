import OMAStatements.S_mo_451884
import Mathlib

namespace OMA.Aux451884

open OMA.S_mo_451884

variable (N : Type) [CommMonoid N]

/-- Componentwise product on the quotient. -/
def qmul : Quot (diagRel N) → Quot (diagRel N) → Quot (diagRel N) :=
  Quot.map₂ (fun p q => p * q)
    (by
      rintro a b₁ b₂ ⟨n, h⟩
      refine ⟨n, ?_⟩
      subst h
      exact Prod.ext (mul_assoc _ _ _).symm (mul_assoc _ _ _).symm)
    (by
      rintro a₁ a₂ b ⟨n, h⟩
      refine ⟨n, ?_⟩
      subst h
      exact Prod.ext (mul_right_comm _ _ _) (mul_right_comm _ _ _))

/-- Swapping the two coordinates descends to the quotient. -/
def qinv : Quot (diagRel N) → Quot (diagRel N) :=
  Quot.map (fun p => (p.2, p.1)) (by
    rintro p q ⟨n, h⟩
    refine ⟨n, ?_⟩
    subst h
    rfl)

instance grp : CommGroup (Quot (diagRel N)) where
  mul := qmul N
  one := Quot.mk _ (1, 1)
  inv := qinv N
  mul_assoc := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    exact congrArg (Quot.mk _) (mul_assoc a b c)
  one_mul := by
    rintro ⟨a⟩
    exact congrArg (Quot.mk _) (one_mul a)
  mul_one := by
    rintro ⟨a⟩
    exact congrArg (Quot.mk _) (mul_one a)
  mul_comm := by
    rintro ⟨a⟩ ⟨b⟩
    exact congrArg (Quot.mk _) (mul_comm a b)
  inv_mul_cancel := by
    rintro ⟨a, b⟩
    show Quot.mk (diagRel N) ((b, a) * (a, b)) = Quot.mk (diagRel N) (1, 1)
    refine (Quot.sound ⟨a * b, ?_⟩).symm
    exact Prod.ext (by simp [mul_comm]) (by simp)

theorem mk_mul (p q : N × N) :
    Quot.mk (diagRel N) p * Quot.mk (diagRel N) q = Quot.mk (diagRel N) (p * q) :=
  rfl

theorem mk_inv (p : N × N) :
    (Quot.mk (diagRel N) p)⁻¹ = Quot.mk (diagRel N) (p.2, p.1) :=
  rfl

end OMA.Aux451884

open OMA.S_mo_451884 OMA.Aux451884 in
theorem OMA.solution : type_of% @OMA.S_mo_451884.main := by
  intro N _
  refine ⟨grp N, ?_, ?_⟩
  · intro p q
    rfl
  · intro G _ f
    let g : Quot (diagRel N) →* G :=
      { toFun := Quot.lift (fun p : N × N => f p.2 / f p.1) (by
          rintro p q ⟨n, h⟩
          subst h
          simp [map_mul])
        map_one' := by
          show f 1 / f 1 = 1
          simp
        map_mul' := by
          rintro ⟨a⟩ ⟨b⟩
          show f (a * b).2 / f (a * b).1 = f a.2 / f a.1 * (f b.2 / f b.1)
          simp [map_mul, div_mul_div_comm] }
    refine ⟨g, ?_, ?_⟩
    · intro n
      show f n / f 1 = f n
      simp
    · intro g' hg'
      refine MonoidHom.ext (Quot.ind ?_)
      rintro ⟨a, b⟩
      have h1 : Quot.mk (diagRel N) (a, b) =
          Quot.mk (diagRel N) (1, b) * (Quot.mk (diagRel N) (1, a))⁻¹ := by
        rw [mk_inv, mk_mul]
        simp
      show g' (Quot.mk (diagRel N) (a, b)) = f b / f a
      rw [h1, map_mul, map_inv, hg', hg', div_eq_mul_inv]

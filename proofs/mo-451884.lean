import OMAStatements.S_mo_451884
import Mathlib

/-!
The componentwise product descends to the quotient by the diagonal action; the class of
`(1, 1)` is the unit and swapping the coordinates gives inverses. The induced hom sends the
class of `(a, b)` to `f b * (f a)⁻¹`, and it is unique since `[(a, b)] = [(1, b)] * [(1, a)]⁻¹`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_451884.main := by
  intro N _
  let mul : Quot (OMA.S_mo_451884.diagRel N) → Quot (OMA.S_mo_451884.diagRel N) →
      Quot (OMA.S_mo_451884.diagRel N) :=
    Quot.map₂ (fun p q : N × N => p * q)
      (fun a b₁ b₂ h => by
        obtain ⟨n, rfl⟩ := h
        exact ⟨n, Prod.ext (mul_assoc _ _ _).symm (mul_assoc _ _ _).symm⟩)
      (fun a₁ a₂ b h => by
        obtain ⟨n, rfl⟩ := h
        exact ⟨n, Prod.ext (mul_right_comm _ _ _) (mul_right_comm _ _ _)⟩)
  let inv : Quot (OMA.S_mo_451884.diagRel N) → Quot (OMA.S_mo_451884.diagRel N) :=
    Quot.map Prod.swap (by
      rintro p q ⟨n, rfl⟩
      exact ⟨n, rfl⟩)
  let inst : CommGroup (Quot (OMA.S_mo_451884.diagRel N)) :=
    { mul := mul
      mul_assoc := by
        rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
        exact congrArg (Quot.mk _) (mul_assoc a b c)
      one := Quot.mk _ (1, 1)
      one_mul := by
        rintro ⟨a⟩
        exact congrArg (Quot.mk _) (one_mul a)
      mul_one := by
        rintro ⟨a⟩
        exact congrArg (Quot.mk _) (mul_one a)
      inv := inv
      inv_mul_cancel := by
        rintro ⟨⟨a, b⟩⟩
        exact (Quot.sound (show OMA.S_mo_451884.diagRel N (1, 1) ((b, a) * (a, b)) from
          ⟨a * b, Prod.ext (by show b * a = 1 * (a * b); rw [one_mul, mul_comm])
            (one_mul _).symm⟩)).symm
      mul_comm := by
        rintro ⟨a⟩ ⟨b⟩
        exact congrArg (Quot.mk _) (mul_comm a b) }
  refine ⟨inst, ?_⟩
  refine ⟨fun p q => rfl, ?_⟩
  intro G _ f
  let g : Quot (OMA.S_mo_451884.diagRel N) →* G :=
    { toFun := Quot.lift (fun p : N × N => f p.2 * (f p.1)⁻¹) (by
        rintro p q ⟨n, rfl⟩
        show f p.2 * (f p.1)⁻¹ = f (p.2 * n) * (f (p.1 * n))⁻¹
        rw [map_mul, map_mul, mul_inv, mul_mul_mul_comm, mul_inv_cancel, mul_one])
      map_one' := by
        show f 1 * (f 1)⁻¹ = 1
        exact mul_inv_cancel _
      map_mul' := by
        rintro ⟨p⟩ ⟨q⟩
        show f (p.2 * q.2) * (f (p.1 * q.1))⁻¹ = (f p.2 * (f p.1)⁻¹) * (f q.2 * (f q.1)⁻¹)
        rw [map_mul, map_mul, mul_inv]
        exact mul_mul_mul_comm _ _ _ _ }
  have hg : ∀ n : N, g (Quot.mk (OMA.S_mo_451884.diagRel N) (1, n)) = f n := fun n =>
    show f n * (f 1)⁻¹ = f n by rw [map_one, inv_one, mul_one]
  refine ⟨g, hg, ?_⟩
  intro g' hg'
  refine MonoidHom.ext ?_
  rintro ⟨⟨a, b⟩⟩
  have key : Quot.mk (OMA.S_mo_451884.diagRel N) (a, b) =
      Quot.mk (OMA.S_mo_451884.diagRel N) (1, b) *
        (Quot.mk (OMA.S_mo_451884.diagRel N) (1, a))⁻¹ :=
    (congrArg (Quot.mk (OMA.S_mo_451884.diagRel N))
      (Prod.ext (one_mul a) (mul_one b) : ((1, b) * (a, 1) : N × N) = (a, b))).symm
  rw [key, map_mul, map_inv, map_mul, map_inv, hg', hg', hg, hg]

import OMAStatements.S_mo_451884
open OMA.S_mo_451884
namespace OMAAux_S_mo_451884

theorem main_aux : ∀ (N : Type) [CommMonoid N],
    ∃ inst : CommGroup (Quot (diagRel N)),
      letI := inst
      (∀ p q : N × N, Quot.mk (diagRel N) p * Quot.mk (diagRel N) q =
          Quot.mk (diagRel N) (p * q)) ∧
      ∀ (G : Type) [CommGroup G] (f : N →* G),
        ∃! g : Quot (diagRel N) →* G, ∀ n : N, g (Quot.mk (diagRel N) (1, n)) = f n  := by
  intro N _
  let R := OMA.S_mo_451884.diagRel N
  have ml : ∀ (c p q : N × N), R p q → R (c * p) (c * q) := by
    rintro c p q ⟨n, rfl⟩
    exact ⟨n, Prod.ext (mul_assoc _ _ _).symm (mul_assoc _ _ _).symm⟩
  have mr : ∀ (p q c : N × N), R p q → R (p * c) (q * c) := by
    intro p q c h
    rw [mul_comm p, mul_comm q]
    exact ml c p q h
  let mul : Quot R → Quot R → Quot R := Quot.map₂ (· * ·) ml mr
  let inv : Quot R → Quot R := Quot.map Prod.swap (fun p q ⟨n, h⟩ => ⟨n, by rw [h]; rfl⟩)
  let inst : CommGroup (Quot R) :=
    { mul := mul
      one := Quot.mk R 1
      inv := inv
      mul_assoc := by
        rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
        exact congrArg (Quot.mk R) (mul_assoc a b c)
      one_mul := by
        rintro ⟨a⟩
        exact congrArg (Quot.mk R) (one_mul a)
      mul_one := by
        rintro ⟨a⟩
        exact congrArg (Quot.mk R) (mul_one a)
      mul_comm := by
        rintro ⟨a⟩ ⟨b⟩
        exact congrArg (Quot.mk R) (mul_comm a b)
      inv_mul_cancel := by
        rintro ⟨a⟩
        refine (Quot.sound (r := R) ⟨a.1 * a.2, ?_⟩).symm
        refine Prod.ext ?_ ?_
        · show a.2 * a.1 = 1 * (a.1 * a.2)
          rw [one_mul, mul_comm]
        · show a.1 * a.2 = 1 * (a.1 * a.2)
          rw [one_mul] }
  refine ⟨inst, fun p q => rfl, ?_⟩
  intro G _ f
  let g0 : Quot R → G := Quot.lift (fun p => f p.2 / f p.1) (by
    rintro p q ⟨n, rfl⟩
    show f p.2 / f p.1 = f (p.2 * n) / f (p.1 * n)
    rw [map_mul, map_mul, mul_div_mul_right_eq_div])
  let g : Quot R →* G :=
    { toFun := g0
      map_one' := by
        show f 1 / f 1 = 1
        exact div_self' _
      map_mul' := by
        rintro ⟨a⟩ ⟨b⟩
        show f (a.2 * b.2) / f (a.1 * b.1) = f a.2 / f a.1 * (f b.2 / f b.1)
        rw [map_mul, map_mul, div_mul_div_comm] }
  refine ⟨g, fun n => ?_, fun h hh => ?_⟩
  · show f n / f 1 = f n
    rw [map_one, div_one]
  · refine MonoidHom.ext fun x => ?_
    induction x using Quot.ind with
    | mk a =>
      have e : (Quot.mk R a : Quot R) = Quot.mk R (1, a.2) * (Quot.mk R (1, a.1))⁻¹ := by
        show Quot.mk R a = Quot.mk R ((1 : N) * a.1, a.2 * 1)
        rw [one_mul, mul_one]
      rw [e, map_mul, map_mul, map_inv, map_inv, hh, hh]
      show _ = f a.2 / f 1 * (f a.1 / f 1)⁻¹
      rw [map_one, div_one, div_one]
end OMAAux_S_mo_451884

theorem OMA.solution : type_of% @OMA.S_mo_451884.main := by exact @OMAAux_S_mo_451884.main_aux

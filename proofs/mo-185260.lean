import OMAStatements.S_mo_185260

/-!
Witness in `Alt(17)` (the example Derek Holt communicated in the MathOverflow comments), with an
explicit shift `t ∈ Alt(17)` satisfying `t x t⁻¹ = y` and `t y t⁻¹ = x y`, the sufficient condition
from the question: conjugation by `t` then moves the Fibonacci sequence one step, so every term is
`t ^ k x t ^ (-k)`. Generation of `Alt(17)` uses Jordan's theorem: the group contains the
17-cycle `x x y x x y⁻¹`, so it is transitive on a prime number of points, hence primitive, and it
contains the 3-cycle `(x y x⁻¹ y⁻¹) ^ 7`.
-/

open Equiv Equiv.Perm MulAction

namespace OMA.MO185260

/-- A permutation of `Fin 17` from the table of its values and of its inverse. -/
def mk (f g : Fin 17 → Fin 17) (h₁ : ∀ i, g (f i) = i) (h₂ : ∀ i, f (g i) = i) :
    Perm (Fin 17) :=
  ⟨f, g, h₁, h₂⟩

/-- `x = (1,15,17,14,8,13,11,9,7,3,4)(2,16,10,6,12)` on `{1, …, 17}`, shifted to `Fin 17`. -/
def px : Perm (Fin 17) :=
  mk ![14, 15, 3, 0, 4, 11, 2, 12, 6, 5, 8, 1, 10, 7, 16, 9, 13]
    ![3, 11, 6, 2, 4, 9, 8, 13, 10, 15, 12, 5, 7, 16, 0, 1, 14] (by decide) (by decide)

/-- `y = (1,14,7,3,8)(2,15,11,17,10,12,9,13,6,5,16)` on `{1, …, 17}`, shifted to `Fin 17`. -/
def py : Perm (Fin 17) :=
  mk ![13, 14, 7, 3, 15, 4, 2, 0, 12, 11, 16, 8, 5, 6, 10, 1, 9]
    ![7, 15, 6, 3, 5, 12, 13, 2, 11, 16, 14, 9, 8, 0, 1, 4, 10] (by decide) (by decide)

/-- The shift: `t x t⁻¹ = y` and `t y t⁻¹ = x y`. -/
def pt : Perm (Fin 17) :=
  mk ![1, 7, 4, 15, 3, 6, 5, 9, 12, 13, 8, 2, 11, 16, 14, 0, 10]
    ![15, 0, 11, 4, 2, 6, 5, 1, 10, 7, 16, 12, 8, 9, 14, 3, 13] (by decide) (by decide)

theorem px_mem : px ∈ alternatingGroup (Fin 17) := mem_alternatingGroup.mpr (by decide)
theorem py_mem : py ∈ alternatingGroup (Fin 17) := mem_alternatingGroup.mpr (by decide)
theorem pt_mem : pt ∈ alternatingGroup (Fin 17) := mem_alternatingGroup.mpr (by decide)

theorem shift_x : pt * px * pt⁻¹ = py := by decide
theorem shift_y : pt * py * pt⁻¹ = px * py := by decide

/-- If conjugation by `t` sends `x ↦ y` and `y ↦ x y`, the Fibonacci sequence is its orbit. -/
theorem fibSeq_eq {G : Type*} [Group G] (x y t : G) (h₁ : t * x * t⁻¹ = y)
    (h₂ : t * y * t⁻¹ = x * y) (k : ℕ) :
    OMA.S_mo_185260.fibSeq x y k = (MulAut.conj t ^ k) x ∧
      OMA.S_mo_185260.fibSeq x y (k + 1) = (MulAut.conj t ^ (k + 1)) x := by
  have hx : MulAut.conj t x = y := by simpa using h₁
  have hy : MulAut.conj t y = x * y := by simpa using h₂
  induction k with
  | zero => exact ⟨rfl, by simp [OMA.S_mo_185260.fibSeq, hx]⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have e : OMA.S_mo_185260.fibSeq x y (k + 2) =
        OMA.S_mo_185260.fibSeq x y k * OMA.S_mo_185260.fibSeq x y (k + 1) := rfl
    rw [e, ih.1, ih.2, pow_succ, MulAut.mul_apply, hx, ← map_mul, ← hy, ← MulAut.mul_apply,
      ← pow_succ, ← hx, ← MulAut.mul_apply, ← pow_succ]

end OMA.MO185260

open OMA.MO185260 in
theorem OMA.solution : type_of% @OMA.S_mo_185260.main := by
  let A := alternatingGroup (Fin 17)
  let x : A := ⟨px, px_mem⟩
  let y : A := ⟨py, py_mem⟩
  let t : A := ⟨pt, pt_mem⟩
  refine ⟨17, x, y, by norm_num, ?_, fun k => ?_⟩
  · -- generation, via Jordan's theorem in `Perm (Fin 17)`
    set H := Subgroup.closure ({x, y} : Set A) with hH
    let K : Subgroup (Perm (Fin 17)) := H.map A.subtype
    have hxK : px ∈ K := ⟨x, Subgroup.subset_closure (by simp), rfl⟩
    have hyK : py ∈ K := ⟨y, Subgroup.subset_closure (by simp), rfl⟩
    -- a 17-cycle and a 3-cycle in `K`
    set c := px * px * py * px * px * py⁻¹ with hc
    have hcK : c ∈ K := by
      exact K.mul_mem (K.mul_mem (K.mul_mem (K.mul_mem (K.mul_mem hxK hxK) hyK) hxK) hxK)
        (K.inv_mem hyK)
    set g := (px * py * px⁻¹ * py⁻¹) ^ 7 with hg
    have hgK : g ∈ K :=
      K.pow_mem (K.mul_mem (K.mul_mem (K.mul_mem hxK hyK) (K.inv_mem hxK)) (K.inv_mem hyK)) 7
    have hg3 : g.IsThreeCycle := card_support_eq_three_iff.mp (by decide)
    have horbit : ∀ a : Fin 17, ∃ k, k < 17 ∧ (c ^ k) 0 = a := by decide
    have htrans : IsPretransitive K (Fin 17) := by
      refine ⟨fun a b => ?_⟩
      obtain ⟨ka, -, hka⟩ := horbit a
      obtain ⟨kb, -, hkb⟩ := horbit b
      refine ⟨⟨c ^ kb * (c ^ ka)⁻¹, K.mul_mem (K.pow_mem hcK _) (K.inv_mem (K.pow_mem hcK _))⟩, ?_⟩
      change (c ^ kb * (c ^ ka)⁻¹) a = b
      rw [Perm.mul_apply, ← hka, Perm.inv_def, Equiv.symm_apply_apply, hkb]
    have hprim : IsPreprimitive K (Fin 17) :=
      IsPreprimitive.of_prime_card (by norm_num [Nat.card_eq_fintype_card])
    have hle : alternatingGroup (Fin 17) ≤ K :=
      alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hprim hg3 hgK
    rw [eq_top_iff]
    intro z _
    obtain ⟨w, hw, hwz⟩ := hle z.2
    have : w = z := Subtype.ext hwz
    exact this ▸ hw
  · -- every term is conjugate to `x` by a power of `t`
    have h₁ : t * x * t⁻¹ = y := Subtype.ext shift_x
    have h₂ : t * y * t⁻¹ = x * y := Subtype.ext shift_y
    rw [(fibSeq_eq x y t h₁ h₂ k).1, ← map_pow]
    exact (isConj_iff.mpr ⟨t ^ k, rfl⟩).symm

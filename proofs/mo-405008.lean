import OMAStatements.S_mo_405008
import Mathlib

namespace OMA.Aux_mo_405008

abbrev A := Quaternion ℤ

def x : A := ⟨1, 1, 1, 0⟩
def e₁ : A := ⟨1, -1, 0, 0⟩
def e₂ : A := ⟨0, 0, 0, 1⟩
def qi : A := ⟨0, 1, 0, 0⟩

theorem key : x * e₁ + qi * (x * e₂) = 1 := by
  first | rfl | decide

theorem normSq_x : Quaternion.normSq x = 3 := by
  rw [Quaternion.normSq_def']; norm_num [x]

def S : Subring A where
  carrier := {q | ∃ (n : ℤ) (a : A), q = (n : A) + x * a}
  one_mem' := ⟨1, 0, by simp⟩
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨n, a, rfl⟩ ⟨m, b, rfl⟩
    exact ⟨n + m, a + b, by push_cast; noncomm_ring⟩
  neg_mem' := by
    rintro _ ⟨n, a, rfl⟩
    exact ⟨-n, -a, by push_cast; noncomm_ring⟩
  mul_mem' := by
    rintro _ _ ⟨n, a, rfl⟩ ⟨m, b, rfl⟩
    refine ⟨n * m, (n : A) * b + a * (m : A) + a * (x * b), ?_⟩
    have h1 : ∀ (k : ℤ) (y : A), (k : A) * y = y * k := fun k y => Int.cast_comm k y
    push_cast
    noncomm_ring
    rw [h1 n (x * b), h1 n b]
    noncomm_ring


universe u v

abbrev RR := ULift.{u} ↥S

def val (r : RR.{u}) : A := ((r.down : ↥S) : A)

theorem val_mul (r s : RR.{u}) : val (r * s) = val r * val s := rfl
theorem val_add (r s : RR.{u}) : val (r + s) = val r + val s := rfl
theorem val_one : val (1 : RR.{u}) = 1 := rfl
theorem val_zero : val (0 : RR.{u}) = 0 := rfl

theorem val_ext {r s : RR.{u}} (h : val r = val s) : r = s :=
  ULift.ext _ _ (Subtype.ext h)

theorem memS (a : A) : x * a ∈ S := ⟨0, a, by simp⟩

def mk (a : A) : RR.{u} := ⟨⟨x * a, memS a⟩⟩

theorem val_mk (a : A) : val (mk.{u} a) = x * a := rfl

theorem h1 (k : ℤ) (y : A) : (k : A) * y = y * k := Int.cast_comm k y

theorem isDomainR : IsDomain (RR.{u}) := by
  let f : RR.{u} →+* A := S.subtype.comp (ULift.ringEquiv : ULift.{u} ↥S ≃+* ↥S).toRingHom
  exact Function.Injective.isDomain f (fun a b h => val_ext h)

def I : Ideal (RR.{u}) where
  carrier := {r | ∃ a : A, val r = x * a}
  zero_mem' := ⟨0, by rw [val_zero]; simp⟩
  add_mem' := by
    rintro _ _ ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by rw [val_add, ha, hb, mul_add]⟩
  smul_mem' := by
    rintro c r ⟨a, ha⟩
    obtain ⟨n, b, hb⟩ := c.down.2
    refine ⟨n * a + b * (x * a), ?_⟩
    have hc : val c = n + x * b := hb
    show val (c * r) = _
    rw [val_mul, ha, hc, add_mul, h1 n (x * a), h1 n a]
    noncomm_ring

theorem I_ne_top : I.{u} ≠ ⊤ := by
  intro h
  have h1 : (1 : RR.{u}) ∈ I.{u} := h ▸ Submodule.mem_top
  obtain ⟨a, ha⟩ := h1
  have h2 : (1 : A) = x * a := by rw [← val_one]; exact ha
  have h3 := congrArg Quaternion.normSq h2
  rw [map_one, map_mul, normSq_x] at h3
  omega

def modN : Module (RR.{u})ᵐᵒᵖ (ULift.{v} A) where
  smul r n := ⟨n.down * val r.unop⟩
  one_smul := by
    intro n
    apply ULift.ext
    show n.down * val (1 : RR.{u}) = n.down
    rw [val_one, mul_one]
  mul_smul := by
    intro r s n
    apply ULift.ext
    show n.down * val (s.unop * r.unop) = (n.down * val s.unop) * val r.unop
    rw [val_mul, mul_assoc]
  smul_zero := by
    intro r
    apply ULift.ext
    show (0 : A) * val r.unop = 0
    rw [zero_mul]
  smul_add := by
    intro r m n
    apply ULift.ext
    show (m.down + n.down) * val r.unop = m.down * val r.unop + n.down * val r.unop
    rw [add_mul]
  add_smul := by
    intro r s n
    apply ULift.ext
    show n.down * val (r.unop + s.unop) = n.down * val r.unop + n.down * val s.unop
    rw [val_add, mul_add]
  zero_smul := by
    intro n
    apply ULift.ext
    show n.down * val (0 : RR.{u}) = 0
    rw [val_zero, mul_zero]

theorem smul_down (r : (RR.{u})ᵐᵒᵖ) (n : ULift.{v} A) :
    (letI := modN.{u, v}; (r • n).down) = n.down * val r.unop := rfl

theorem projN : letI := modN.{u, v}; Module.Projective (RR.{u})ᵐᵒᵖ (ULift.{v} A) := by
  letI := modN.{u, v}
  let i : ULift.{v} A →ₗ[(RR.{u})ᵐᵒᵖ] (Fin 2 → (RR.{u})ᵐᵒᵖ) :=
    { toFun := fun n => ![MulOpposite.op (mk (e₁ * n.down)), MulOpposite.op (mk (e₂ * n.down))]
      map_add' := by
        intro m n
        funext k
        fin_cases k
        · apply MulOpposite.unop_injective
          apply val_ext
          simp [val_mk, val_add, mul_add]
        · apply MulOpposite.unop_injective
          apply val_ext
          simp [val_mk, val_add, mul_add]
      map_smul' := by
        intro r n
        funext k
        fin_cases k
        · apply MulOpposite.unop_injective
          apply val_ext
          simp [val_mk, val_mul, smul_down, mul_assoc]
        · apply MulOpposite.unop_injective
          apply val_ext
          simp [val_mk, val_mul, smul_down, mul_assoc] }
  let s : (Fin 2 → (RR.{u})ᵐᵒᵖ) →ₗ[(RR.{u})ᵐᵒᵖ] ULift.{v} A :=
    { toFun := fun f => ⟨val (f 0).unop + qi * val (f 1).unop⟩
      map_add' := by
        intro f g
        apply ULift.ext
        simp [val_add, mul_add]
        abel
      map_smul' := by
        intro r f
        apply ULift.ext
        simp [val_mul, smul_down, mul_add, add_mul, mul_assoc] }
  refine Module.Projective.of_split i s ?_
  refine LinearMap.ext fun n => ?_
  apply ULift.ext
  have h := congrArg (fun q => q * n.down) key
  simp only [add_mul, one_mul, mul_assoc] at h
  simpa [i, s, val_mk] using h

theorem rp_top : letI := modN.{u, v}
    OMA.S_mo_405008.rightProducts (N := ULift.{v} A) (I.{u}) = ⊤ := by
  letI := modN.{u, v}
  rw [eq_top_iff]
  intro n _
  have hr : ∀ (e : A), (MulOpposite.op (mk.{u} (e * n.down))).unop ∈ I.{u} := fun e =>
    ⟨e * n.down, rfl⟩
  have hn : n = (MulOpposite.op (mk.{u} (e₁ * n.down))) • (⟨1⟩ : ULift.{v} A) +
      (MulOpposite.op (mk.{u} (e₂ * n.down))) • (⟨qi⟩ : ULift.{v} A) := by
    apply ULift.ext
    have h := congrArg (fun q => q * n.down) key
    simp only [add_mul, one_mul, mul_assoc] at h
    show n.down = 1 * (x * (e₁ * n.down)) + qi * (x * (e₂ * n.down))
    rw [one_mul]; exact h.symm
  rw [hn]
  exact add_mem (AddSubgroup.subset_closure ⟨⟨1⟩, _, hr e₁, rfl⟩)
    (AddSubgroup.subset_closure ⟨⟨qi⟩, _, hr e₂, rfl⟩)

end OMA.Aux_mo_405008

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405008.main) := by
  intro h
  exact @h (OMA.Aux_mo_405008.RR) _ OMA.Aux_mo_405008.isDomainR (ULift OMA.Aux_mo_405008.A) _
    (OMA.Aux_mo_405008.modN) _ OMA.Aux_mo_405008.projN OMA.Aux_mo_405008.I
    OMA.Aux_mo_405008.I_ne_top OMA.Aux_mo_405008.rp_top

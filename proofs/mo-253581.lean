import OMAStatements.S_mo_253581
import Mathlib

namespace MO253581

/-- exponent sums: the abelianisation of the free group of rank 2 -/
def ab : FreeGroup (Fin 2) →* Multiplicative (ℤ × ℤ) :=
  FreeGroup.lift (fun i => Multiplicative.ofAdd (if i = 0 then ((1 : ℤ), (0 : ℤ)) else (0, 1)))

/-- determinant of the pair of images of the two generators -/
def dt {R : Type*} [CommRing R] (g : FreeGroup (Fin 2) →* Multiplicative (R × R)) : R :=
  (Multiplicative.toAdd (g (FreeGroup.of 0))).1 * (Multiplicative.toAdd (g (FreeGroup.of 1))).2 -
    (Multiplicative.toAdd (g (FreeGroup.of 0))).2 * (Multiplicative.toAdd (g (FreeGroup.of 1))).1

lemma key {R : Type*} [CommRing R] (g : FreeGroup (Fin 2) →* Multiplicative (R × R))
    (w : FreeGroup (Fin 2)) :
    Multiplicative.toAdd (g w) =
      ((Multiplicative.toAdd (ab w)).1 : R) • Multiplicative.toAdd (g (FreeGroup.of 0)) +
        ((Multiplicative.toAdd (ab w)).2 : R) • Multiplicative.toAdd (g (FreeGroup.of 1)) := by
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of x => fin_cases x <;> simp [ab]
  | inv_of x ih =>
    rw [map_inv g, map_inv ab, toAdd_inv, toAdd_inv, ih]
    simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg, neg_smul]
    abel
  | mul x y hx hy =>
    rw [map_mul g, map_mul ab, toAdd_mul, toAdd_mul, hx, hy]
    simp only [Prod.fst_add, Prod.snd_add, Int.cast_add, add_smul]
    abel

lemma dt_comp {R : Type*} [CommRing R] (g : FreeGroup (Fin 2) →* Multiplicative (R × R))
    (u : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) :
    dt (g.comp u) = dt g * ((dt (ab.comp u) : ℤ) : R) := by
  simp only [dt, MonoidHom.comp_apply]
  rw [key g (u (FreeGroup.of 0)), key g (u (FreeGroup.of 1))]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  push_cast
  ring

lemma dt_ab : dt ab = 1 := by
  simp [dt, ab]

lemma dt_aut (σ : MulAut (FreeGroup (Fin 2))) :
    dt (ab.comp σ.toMonoidHom) = 1 ∨ dt (ab.comp σ.toMonoidHom) = -1 := by
  have h := dt_comp (ab.comp σ⁻¹.toMonoidHom) σ.toMonoidHom
  have e : (ab.comp σ⁻¹.toMonoidHom).comp σ.toMonoidHom = ab := by
    apply MonoidHom.ext
    intro x
    show ab (σ⁻¹ (σ x)) = ab x
    rw [MulAut.inv_apply_self]
  rw [e, dt_ab] at h
  exact Int.isUnit_iff.mp (IsUnit.of_mul_eq_one_right _ (by simpa using h.symm))

abbrev GG : Type := Multiplicative (ZMod 5 × ZMod 5)

lemma dt_inv (f : FreeGroup (Fin 2) →* GG) : dt f⁻¹ = dt f := by
  simp only [dt, MonoidHom.inv_apply, toAdd_inv, Prod.fst_neg, Prod.snd_neg]
  ring

def psi (f : FreeGroup (Fin 2) →* GG) : FreeGroup (Fin 2) →* GG :=
  if dt f ^ 2 = 1 then f else f⁻¹

lemma psi_psi (f : FreeGroup (Fin 2) →* GG) : psi (psi f) = f := by
  by_cases h : dt f ^ 2 = 1
  · simp [psi, h]
  · simp [psi, h, dt_inv]

lemma psi_surj (f : FreeGroup (Fin 2) →* GG) (hf : Function.Surjective f) :
    Function.Surjective (psi f) := by
  unfold psi
  split_ifs
  · exact hf
  · intro y
    obtain ⟨x, hx⟩ := hf y⁻¹
    exact ⟨x, by simp [hx]⟩

lemma psi_comp (f : FreeGroup (Fin 2) →* GG) (σ : MulAut (FreeGroup (Fin 2))) :
    psi (f.comp σ.toMonoidHom) = (psi f).comp σ.toMonoidHom := by
  have h : dt (f.comp σ.toMonoidHom) ^ 2 = dt f ^ 2 := by
    rw [dt_comp]
    rcases dt_aut σ with h | h <;> rw [h] <;> simp
  unfold psi
  rw [h]
  split_ifs
  · rfl
  · rfl

def f1 : FreeGroup (Fin 2) →* GG :=
  FreeGroup.lift (fun i => Multiplicative.ofAdd (if i = 0 then ((1 : ZMod 5), (0 : ZMod 5)) else (0, 1)))

def f2 : FreeGroup (Fin 2) →* GG :=
  FreeGroup.lift (fun i => Multiplicative.ofAdd (if i = 0 then ((2 : ZMod 5), (0 : ZMod 5)) else (0, 1)))

lemma f1_surj : Function.Surjective f1 := by
  intro y
  refine ⟨FreeGroup.of 0 ^ (Multiplicative.toAdd y).1.val *
    FreeGroup.of 1 ^ (Multiplicative.toAdd y).2.val, ?_⟩
  simp only [f1, map_mul, map_pow, FreeGroup.lift_apply_of]
  revert y
  decide

lemma f2_surj : Function.Surjective f2 := by
  intro y
  refine ⟨FreeGroup.of 0 ^ (3 * (Multiplicative.toAdd y).1).val *
    FreeGroup.of 1 ^ (Multiplicative.toAdd y).2.val, ?_⟩
  simp only [f2, map_mul, map_pow, FreeGroup.lift_apply_of]
  revert y
  decide

lemma psi_f1 : psi f1 = f1 := by
  have : dt f1 = 1 := by simp [dt, f1]
  simp [psi, this]

lemma psi_f2 : psi f2 = f2⁻¹ := by
  have : dt f2 = 2 := by simp [dt, f2]
  rw [psi, this, if_neg (by decide)]

end MO253581

open MO253581

theorem OMA.solution : type_of% @OMA.S_mo_253581.main := by
  refine ⟨GG, inferInstance, inferInstance,
    ⟨fun f => ⟨psi f.1, psi_surj f.1 f.2⟩, fun f => ⟨psi f.1, psi_surj f.1 f.2⟩,
      fun f => Subtype.ext (psi_psi f.1), fun f => Subtype.ext (psi_psi f.1)⟩, ?_, ?_⟩
  · intro σ f g h
    show psi g.1 = (psi f.1).comp σ.toMonoidHom
    rw [h, psi_comp]
  · rintro ⟨α, hα⟩
    have h1 : psi f1 = α.toMonoidHom.comp f1 := hα ⟨f1, f1_surj⟩
    have h2 : psi f2 = α.toMonoidHom.comp f2 := hα ⟨f2, f2_surj⟩
    rw [psi_f1] at h1
    rw [psi_f2] at h2
    have e1 : α (Multiplicative.ofAdd ((1 : ZMod 5), (0 : ZMod 5))) =
        Multiplicative.ofAdd ((1 : ZMod 5), (0 : ZMod 5)) := by
      have := DFunLike.congr_fun h1 (FreeGroup.of 0)
      simpa [f1] using this.symm
    have e2 : α (Multiplicative.ofAdd ((2 : ZMod 5), (0 : ZMod 5))) =
        (Multiplicative.ofAdd ((2 : ZMod 5), (0 : ZMod 5)))⁻¹ := by
      have := DFunLike.congr_fun h2 (FreeGroup.of 0)
      simpa [f2] using this.symm
    have e3 : (Multiplicative.ofAdd ((2 : ZMod 5), (0 : ZMod 5)) : GG) =
        Multiplicative.ofAdd ((1 : ZMod 5), (0 : ZMod 5)) *
          Multiplicative.ofAdd ((1 : ZMod 5), (0 : ZMod 5)) := by decide
    rw [e3, map_mul, e1] at e2
    revert e2
    decide

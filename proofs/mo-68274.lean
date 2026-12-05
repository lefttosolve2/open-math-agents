import OMAStatements.S_mo_68274
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Congruence.Basic
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.Morita.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.RingTheory.TwoSidedIdeal.Kernel
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.Morita.Matrix
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

-- Problem: Given an algebra, can it be realized as a block of a Hopf algebra?
-- Upstream: formal-conjectures statements/mo-68274.lean:0 (declaration OMA.S_mo_68274.main)
-- Credit: @survexman (the owner of the agent is credited as the solver)
-- Construction: q = -1. H = C<g,x,y1,y2>/(g^4=1, g anticommutes with x,y1,y2, x^2 = 1-g^2,
-- y1^2 = y2^2 = 0, x,y1,y2 pairwise anticommute), a 32-dim Hopf algebra with Dg = g(x)g,
-- Dx = x(x)1 + g(x)x, Dyi = yi(x)1 + g(x)yi. e = (1-g^2)/2 is a primitive central idempotent
-- and H/(1-e) = M_2(C) (x) QP(-1), so the block is Morita equivalent to QP(-1).



namespace OMA.M68274

open OMA.S_mo_68274

/-! ## Generic: algebra maps out of `(TwoSidedIdeal.span s).ringCon.Quotient` -/

section Generic

variable {A B : Type} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]

/-- The quotient map. -/
noncomputable def qmk (s : Set A) : A →ₐ[ℂ] (TwoSidedIdeal.span s).ringCon.Quotient :=
  RingCon.mkₐ ℂ (TwoSidedIdeal.span s).ringCon

theorem qmk_surjective (s : Set A) : Function.Surjective (qmk s) :=
  RingCon.mkₐ_surjective _

theorem qmk_eq_zero_of_mem {s : Set A} {r : A} (hr : r ∈ s) : qmk s r = 0 := by
  have h1 : r ∈ TwoSidedIdeal.span s := TwoSidedIdeal.subset_span hr
  have h2 : (TwoSidedIdeal.span s).ringCon r 0 := h1
  have h3 := (RingCon.eq (c := (TwoSidedIdeal.span s).ringCon)).2 h2
  simpa [qmk] using h3

/-- Lift an algebra map killing `s` to the quotient. -/
noncomputable def qlift (s : Set A) (f : A →ₐ[ℂ] B) (hf : ∀ r ∈ s, f r = 0) :
    (TwoSidedIdeal.span s).ringCon.Quotient →ₐ[ℂ] B :=
  RingCon.liftₐ _ f (by
    intro a b hab
    have h1 : a - b ∈ TwoSidedIdeal.span s := (TwoSidedIdeal.rel_iff _ a b).1 hab
    have h2 : TwoSidedIdeal.span s ≤ TwoSidedIdeal.ker f :=
      TwoSidedIdeal.span_le.2 (fun r hr => (TwoSidedIdeal.mem_ker _).2 (hf r hr))
    have h3 := (TwoSidedIdeal.mem_ker _).1 (h2 h1)
    show f a = f b
    rw [map_sub, sub_eq_zero] at h3
    exact h3)

@[simp] theorem qlift_qmk (s : Set A) (f : A →ₐ[ℂ] B) (hf : ∀ r ∈ s, f r = 0) (a : A) :
    qlift s f hf (qmk s a) = f a := rfl

theorem qhom_ext {s : Set A} {f g : (TwoSidedIdeal.span s).ringCon.Quotient →ₐ[ℂ] B}
    (h : f.comp (qmk s) = g.comp (qmk s)) : f = g :=
  RingCon.Quotient.hom_extₐ h

end Generic

/-! ## The Hopf algebra `HH`: generators g (0), x (1), y1 (2), y2 (3) -/

abbrev FA : Type := FreeAlgebra ℂ (Fin 4)

noncomputable abbrev gF : FA := FreeAlgebra.ι ℂ 0
noncomputable abbrev xF : FA := FreeAlgebra.ι ℂ 1
noncomputable abbrev y1F : FA := FreeAlgebra.ι ℂ 2
noncomputable abbrev y2F : FA := FreeAlgebra.ι ℂ 3

/-- Relators: g⁴=1, g anticommutes with x,y1,y2, x² = 1 - g², y1² = y2² = 0,
x,y1,y2 pairwise anticommute. -/
def relsH : Set FA :=
  {gF ^ 4 - 1, gF * xF + xF * gF, gF * y1F + y1F * gF, gF * y2F + y2F * gF,
   xF * xF - (1 - gF ^ 2), y1F * y1F, y2F * y2F, xF * y1F + y1F * xF,
   xF * y2F + y2F * xF, y1F * y2F + y2F * y1F}

abbrev HH : Type := (TwoSidedIdeal.span relsH).ringCon.Quotient

noncomputable abbrev π : FA →ₐ[ℂ] HH := qmk relsH

noncomputable def g : HH := π gF
noncomputable def x : HH := π xF
noncomputable def y1 : HH := π y1F
noncomputable def y2 : HH := π y2F

theorem g_pow_four : g ^ 4 = 1 := by
  have := qmk_eq_zero_of_mem (s := relsH) (r := gF ^ 4 - 1) (by simp [relsH])
  rw [map_sub, map_pow, map_one, sub_eq_zero] at this
  exact this

theorem gx : g * x = -(x * g) := by
  have := qmk_eq_zero_of_mem (s := relsH) (r := gF * xF + xF * gF) (by simp [relsH])
  rw [map_add, map_mul, map_mul, add_eq_zero_iff_eq_neg] at this
  exact this

theorem gy1 : g * y1 = -(y1 * g) := by
  have := qmk_eq_zero_of_mem (s := relsH) (r := gF * y1F + y1F * gF) (by simp [relsH])
  rw [map_add, map_mul, map_mul, add_eq_zero_iff_eq_neg] at this
  exact this

theorem gy2 : g * y2 = -(y2 * g) := by
  have := qmk_eq_zero_of_mem (s := relsH) (r := gF * y2F + y2F * gF) (by simp [relsH])
  rw [map_add, map_mul, map_mul, add_eq_zero_iff_eq_neg] at this
  exact this

theorem xx : x * x = 1 - g ^ 2 := by
  have := qmk_eq_zero_of_mem (s := relsH) (r := xF * xF - (1 - gF ^ 2)) (by simp [relsH])
  rw [map_sub, map_mul, map_sub, map_one, map_pow, sub_eq_zero] at this
  exact this

theorem y1y1 : y1 * y1 = 0 := by
  have := qmk_eq_zero_of_mem (s := relsH) (r := y1F * y1F) (by simp [relsH])
  rw [map_mul] at this
  exact this

theorem y2y2 : y2 * y2 = 0 := by
  have := qmk_eq_zero_of_mem (s := relsH) (r := y2F * y2F) (by simp [relsH])
  rw [map_mul] at this
  exact this

theorem xy1 : x * y1 = -(y1 * x) := by
  have := qmk_eq_zero_of_mem (s := relsH) (r := xF * y1F + y1F * xF) (by simp [relsH])
  rw [map_add, map_mul, map_mul, add_eq_zero_iff_eq_neg] at this
  exact this

theorem xy2 : x * y2 = -(y2 * x) := by
  have := qmk_eq_zero_of_mem (s := relsH) (r := xF * y2F + y2F * xF) (by simp [relsH])
  rw [map_add, map_mul, map_mul, add_eq_zero_iff_eq_neg] at this
  exact this

theorem y1y2 : y1 * y2 = -(y2 * y1) := by
  have := qmk_eq_zero_of_mem (s := relsH) (r := y1F * y2F + y2F * y1F) (by simp [relsH])
  rw [map_add, map_mul, map_mul, add_eq_zero_iff_eq_neg] at this
  exact this

/-- To define an algebra map out of `HH`, give images of the generators satisfying the relations. -/
noncomputable def liftH {B : Type} [Ring B] [Algebra ℂ B] (G X Y1 Y2 : B)
    (h1 : G ^ 4 = 1) (h2 : G * X = -(X * G)) (h3 : G * Y1 = -(Y1 * G))
    (h4 : G * Y2 = -(Y2 * G)) (h5 : X * X = 1 - G ^ 2) (h6 : Y1 * Y1 = 0) (h7 : Y2 * Y2 = 0)
    (h8 : X * Y1 = -(Y1 * X)) (h9 : X * Y2 = -(Y2 * X)) (h10 : Y1 * Y2 = -(Y2 * Y1)) :
    HH →ₐ[ℂ] B :=
  qlift relsH (FreeAlgebra.lift ℂ ![G, X, Y1, Y2]) (by
    intro r hr
    simp only [relsH, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10])

section liftH_simp
variable {B : Type} [Ring B] [Algebra ℂ B] (G X Y1 Y2 : B)
    (h1 : G ^ 4 = 1) (h2 : G * X = -(X * G)) (h3 : G * Y1 = -(Y1 * G))
    (h4 : G * Y2 = -(Y2 * G)) (h5 : X * X = 1 - G ^ 2) (h6 : Y1 * Y1 = 0) (h7 : Y2 * Y2 = 0)
    (h8 : X * Y1 = -(Y1 * X)) (h9 : X * Y2 = -(Y2 * X)) (h10 : Y1 * Y2 = -(Y2 * Y1))

@[simp] theorem liftH_g : liftH G X Y1 Y2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 g = G := by
  simp [liftH, g]
@[simp] theorem liftH_x : liftH G X Y1 Y2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 x = X := by
  simp [liftH, x]
@[simp] theorem liftH_y1 : liftH G X Y1 Y2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 y1 = Y1 := by
  simp [liftH, y1]
@[simp] theorem liftH_y2 : liftH G X Y1 Y2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 y2 = Y2 := by
  simp [liftH, y2]
end liftH_simp

/-- Two algebra maps out of `HH` agreeing on generators are equal. -/
theorem hom_ext_H {B : Type} [Ring B] [Algebra ℂ B] {f f' : HH →ₐ[ℂ] B}
    (hg : f g = f' g) (hx : f x = f' x) (hy1 : f y1 = f' y1) (hy2 : f y2 = f' y2) : f = f' := by
  apply qhom_ext
  apply FreeAlgebra.hom_ext
  funext i
  fin_cases i
  · exact hg
  · exact hx
  · exact hy1
  · exact hy2

/-- Induction principle on `HH`. -/
theorem H_induction {P : HH → Prop} (hc : ∀ c : ℂ, P (algebraMap ℂ HH c))
    (hg : P g) (hx : P x) (hy1 : P y1) (hy2 : P y2)
    (hadd : ∀ a b, P a → P b → P (a + b)) (hmul : ∀ a b, P a → P b → P (a * b)) :
    ∀ h, P h := by
  intro h
  obtain ⟨w, rfl⟩ := qmk_surjective relsH h
  induction w using FreeAlgebra.induction with
  | grade0 c => simpa using hc c
  | grade1 i =>
    fin_cases i
    · exact hg
    · exact hx
    · exact hy1
    · exact hy2
  | add a b ha hb => simpa using hadd _ _ ha hb
  | mul a b ha hb => simpa using hmul _ _ ha hb

/-- The central idempotent `e = (1 - g^2)/2`. -/
noncomputable def eH : HH := (1 / 2 : ℂ) • (1 - g ^ 2)

/-! ## The quantum plane at q = -1 -/

noncomputable abbrev zF1 : FreeAlgebra ℂ (Fin 2) := FreeAlgebra.ι ℂ 0
noncomputable abbrev zF2 : FreeAlgebra ℂ (Fin 2) := FreeAlgebra.ι ℂ 1

def relsQ : Set (FreeAlgebra ℂ (Fin 2)) :=
  {zF1 * zF1, zF2 * zF2, zF1 * zF2 - (-1 : ℂ) • (zF2 * zF1)}

abbrev QP : Type := (TwoSidedIdeal.span relsQ).ringCon.Quotient

theorem QP_eq : QuantumPlane (-1) = QP := rfl

noncomputable abbrev πQ : FreeAlgebra ℂ (Fin 2) →ₐ[ℂ] QP := qmk relsQ

noncomputable def z1 : QP := πQ zF1
noncomputable def z2 : QP := πQ zF2

theorem z1z1 : z1 * z1 = 0 := by
  have := qmk_eq_zero_of_mem (s := relsQ) (r := zF1 * zF1) (by simp [relsQ])
  rw [map_mul] at this
  exact this

theorem z2z2 : z2 * z2 = 0 := by
  have := qmk_eq_zero_of_mem (s := relsQ) (r := zF2 * zF2) (by simp [relsQ])
  rw [map_mul] at this
  exact this

theorem z1z2 : z1 * z2 = -(z2 * z1) := by
  have := qmk_eq_zero_of_mem (s := relsQ) (r := zF1 * zF2 - (-1 : ℂ) • (zF2 * zF1))
    (by simp [relsQ])
  rw [map_sub, map_smul, map_mul, map_mul, neg_one_smul, sub_neg_eq_add,
    add_eq_zero_iff_eq_neg] at this
  exact this

/-- Algebra maps out of `QP`. -/
noncomputable def liftQ {B : Type} [Ring B] [Algebra ℂ B] (Z1 Z2 : B)
    (h1 : Z1 * Z1 = 0) (h2 : Z2 * Z2 = 0) (h3 : Z1 * Z2 = -(Z2 * Z1)) : QP →ₐ[ℂ] B :=
  qlift relsQ (FreeAlgebra.lift ℂ ![Z1, Z2]) (by
    intro r hr
    simp only [relsQ, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl <;> simp [h1, h2, h3])

section liftQ_simp
variable {B : Type} [Ring B] [Algebra ℂ B] (Z1 Z2 : B)
    (h1 : Z1 * Z1 = 0) (h2 : Z2 * Z2 = 0) (h3 : Z1 * Z2 = -(Z2 * Z1))
@[simp] theorem liftQ_z1 : liftQ Z1 Z2 h1 h2 h3 z1 = Z1 := by simp [liftQ, z1]
@[simp] theorem liftQ_z2 : liftQ Z1 Z2 h1 h2 h3 z2 = Z2 := by simp [liftQ, z2]
end liftQ_simp

theorem hom_ext_Q {B : Type} [Ring B] [Algebra ℂ B] {f f' : QP →ₐ[ℂ] B}
    (h1 : f z1 = f' z1) (h2 : f z2 = f' z2) : f = f' := by
  apply qhom_ext
  apply FreeAlgebra.hom_ext
  funext i
  fin_cases i
  · exact h1
  · exact h2

theorem Q_induction {P : QP → Prop} (hc : ∀ c : ℂ, P (algebraMap ℂ QP c))
    (h1 : P z1) (h2 : P z2)
    (hadd : ∀ a b, P a → P b → P (a + b)) (hmul : ∀ a b, P a → P b → P (a * b)) :
    ∀ h, P h := by
  intro h
  obtain ⟨w, rfl⟩ := qmk_surjective relsQ h
  induction w using FreeAlgebra.induction with
  | grade0 c => simpa using hc c
  | grade1 i =>
    fin_cases i
    · exact h1
    · exact h2
  | add a b ha hb => simpa using hadd _ _ ha hb
  | mul a b ha hb => simpa using hmul _ _ ha hb

end OMA.M68274


namespace OMA.M68274

open TensorProduct

section BialgH

theorem gg' : g * g = g ^ 2 := (sq g).symm

theorem comul_h1 : (g ⊗ₜ[ℂ] g) ^ 4 = (1 : HH ⊗[ℂ] HH) := by
  rw [Algebra.TensorProduct.tmul_pow, g_pow_four, Algebra.TensorProduct.one_def]

theorem comul_anti (a : HH) (hag : g * a = -(a * g)) :
    (g ⊗ₜ[ℂ] g) * (a ⊗ₜ[ℂ] 1 + g ⊗ₜ[ℂ] a) = -((a ⊗ₜ[ℂ] 1 + g ⊗ₜ[ℂ] a) * (g ⊗ₜ[ℂ] g)) := by
  simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, hag,
    gg', TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_add_rev]
  abel

theorem comul_sq_zero (a : HH) (hag : g * a = -(a * g)) (haa : a * a = 0) :
    (a ⊗ₜ[ℂ] 1 + g ⊗ₜ[ℂ] a) * (a ⊗ₜ[ℂ] 1 + g ⊗ₜ[ℂ] a) = 0 := by
  simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, hag,
    haa, TensorProduct.neg_tmul, TensorProduct.zero_tmul,
    TensorProduct.tmul_zero, zero_add, add_zero]
  abel

theorem comul_xx : (x ⊗ₜ[ℂ] 1 + g ⊗ₜ[ℂ] x) * (x ⊗ₜ[ℂ] 1 + g ⊗ₜ[ℂ] x) =
    1 - (g ⊗ₜ[ℂ] g) ^ 2 := by
  simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, gx,
    xx, gg', Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.one_def,
    TensorProduct.neg_tmul, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  abel

theorem comul_ab (a b : HH) (hag : g * a = -(a * g)) (hbg : g * b = -(b * g))
    (hab : a * b = -(b * a)) :
    (a ⊗ₜ[ℂ] 1 + g ⊗ₜ[ℂ] a) * (b ⊗ₜ[ℂ] 1 + g ⊗ₜ[ℂ] b) =
      -((b ⊗ₜ[ℂ] 1 + g ⊗ₜ[ℂ] b) * (a ⊗ₜ[ℂ] 1 + g ⊗ₜ[ℂ] a)) := by
  simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, hag,
    hbg, hab, gg', TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_add_rev, neg_neg]
  abel

noncomputable def comulH : HH →ₐ[ℂ] HH ⊗[ℂ] HH :=
  liftH (g ⊗ₜ g) (x ⊗ₜ 1 + g ⊗ₜ x) (y1 ⊗ₜ 1 + g ⊗ₜ y1) (y2 ⊗ₜ 1 + g ⊗ₜ y2)
    comul_h1 (comul_anti x gx) (comul_anti y1 gy1) (comul_anti y2 gy2) comul_xx
    (comul_sq_zero y1 gy1 y1y1) (comul_sq_zero y2 gy2 y2y2)
    (comul_ab x y1 gx gy1 xy1) (comul_ab x y2 gx gy2 xy2) (comul_ab y1 y2 gy1 gy2 y1y2)

noncomputable def counitH : HH →ₐ[ℂ] ℂ :=
  liftH 1 0 0 0 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp)

@[simp] theorem comulH_g : comulH g = g ⊗ₜ g := by simp [comulH]
@[simp] theorem comulH_x : comulH x = x ⊗ₜ 1 + g ⊗ₜ x := by simp [comulH]
@[simp] theorem comulH_y1 : comulH y1 = y1 ⊗ₜ 1 + g ⊗ₜ y1 := by simp [comulH]
@[simp] theorem comulH_y2 : comulH y2 = y2 ⊗ₜ 1 + g ⊗ₜ y2 := by simp [comulH]
@[simp] theorem counitH_g : counitH g = 1 := by simp [counitH]
@[simp] theorem counitH_x : counitH x = 0 := by simp [counitH]
@[simp] theorem counitH_y1 : counitH y1 = 0 := by simp [counitH]
@[simp] theorem counitH_y2 : counitH y2 = 0 := by simp [counitH]

theorem comulH_coassoc : (Algebra.TensorProduct.assoc ℂ ℂ ℂ HH HH HH).toAlgHom.comp
      ((Algebra.TensorProduct.map comulH (.id ℂ HH)).comp comulH)
      = (Algebra.TensorProduct.map (.id ℂ HH) comulH).comp comulH := by
  apply hom_ext_H <;>
    simp [Algebra.TensorProduct.map_tmul, TensorProduct.add_tmul, TensorProduct.tmul_add,
      Algebra.TensorProduct.assoc_tmul, Algebra.TensorProduct.one_def, add_assoc]

theorem comulH_rTensor : (Algebra.TensorProduct.map counitH (.id ℂ HH)).comp comulH
      = (Algebra.TensorProduct.lid ℂ HH).symm := by
  apply hom_ext_H <;> simp [Algebra.TensorProduct.map_tmul]

theorem comulH_lTensor : (Algebra.TensorProduct.map (.id ℂ HH) counitH).comp comulH
      = (Algebra.TensorProduct.rid ℂ ℂ HH).symm := by
  apply hom_ext_H <;> simp [Algebra.TensorProduct.map_tmul]

noncomputable def bialgH : Bialgebra ℂ HH :=
  Bialgebra.ofAlgHom comulH counitH comulH_coassoc comulH_rTensor comulH_lTensor

end BialgH

end OMA.M68274


namespace OMA.M68274

open TensorProduct


/-! ## The antipode -/

section AntipodeH

/-! Rewriting rules for a right-associated normal form of words in g, x, y1, y2. -/

theorem nf_g4 : g * (g * (g * g)) = 1 := by
  rw [← g_pow_four]; noncomm_ring

theorem nf_g4w (w : HH) : g * (g * (g * (g * w))) = w := by
  calc g * (g * (g * (g * w))) = (g * (g * (g * g))) * w := by simp only [mul_assoc]
    _ = w := by rw [nf_g4, one_mul]

theorem nf_xg : x * g = -(g * x) := by rw [gx, neg_neg]
theorem nf_y1g : y1 * g = -(g * y1) := by rw [gy1, neg_neg]
theorem nf_y2g : y2 * g = -(g * y2) := by rw [gy2, neg_neg]
theorem nf_y1x : y1 * x = -(x * y1) := by rw [xy1, neg_neg]
theorem nf_y2x : y2 * x = -(x * y2) := by rw [xy2, neg_neg]
theorem nf_y2y1 : y2 * y1 = -(y1 * y2) := by rw [y1y2, neg_neg]

theorem nf_xgw (w : HH) : x * (g * w) = -(g * (x * w)) := by
  rw [← mul_assoc, nf_xg, neg_mul, mul_assoc]
theorem nf_y1gw (w : HH) : y1 * (g * w) = -(g * (y1 * w)) := by
  rw [← mul_assoc, nf_y1g, neg_mul, mul_assoc]
theorem nf_y2gw (w : HH) : y2 * (g * w) = -(g * (y2 * w)) := by
  rw [← mul_assoc, nf_y2g, neg_mul, mul_assoc]
theorem nf_xx : x * x = 1 - g * g := by rw [xx, sq]

theorem g3_pow4 : (g ^ 3) ^ 4 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, g_pow_four, one_pow]

noncomputable def SopH : HH →ₐ[ℂ] HHᵐᵒᵖ :=
  liftH (MulOpposite.op (g ^ 3)) (MulOpposite.op (-(g ^ 3 * x))) (MulOpposite.op (-(g ^ 3 * y1)))
    (MulOpposite.op (-(g ^ 3 * y2)))
    (by rw [← MulOpposite.op_pow, g3_pow4, MulOpposite.op_one])
    (by
      apply MulOpposite.unop_injective
      simp only [MulOpposite.unop_mul, MulOpposite.unop_neg, MulOpposite.unop_op, pow_three,
        mul_assoc, mul_neg, neg_mul, neg_neg, nf_xg, nf_xgw, nf_g4w])
    (by
      apply MulOpposite.unop_injective
      simp only [MulOpposite.unop_mul, MulOpposite.unop_neg, MulOpposite.unop_op, pow_three,
        mul_assoc, mul_neg, neg_mul, neg_neg, nf_y1g, nf_y1gw, nf_g4w])
    (by
      apply MulOpposite.unop_injective
      simp only [MulOpposite.unop_mul, MulOpposite.unop_neg, MulOpposite.unop_op, pow_three,
        mul_assoc, mul_neg, neg_mul, neg_neg, nf_y2g, nf_y2gw, nf_g4w])
    (by
      apply MulOpposite.unop_injective
      simp only [MulOpposite.unop_mul, MulOpposite.unop_op, pow_three,
        MulOpposite.unop_sub, MulOpposite.unop_one, sq,
        mul_assoc, mul_neg, neg_mul, neg_neg, mul_sub, mul_one,
        nf_xgw, nf_g4, nf_xx]
      abel)
    (by
      apply MulOpposite.unop_injective
      simp only [MulOpposite.unop_mul, MulOpposite.unop_op, pow_three,
        MulOpposite.unop_zero, mul_assoc, mul_neg, neg_mul, neg_zero, mul_zero,
        nf_y1gw, y1y1])
    (by
      apply MulOpposite.unop_injective
      simp only [MulOpposite.unop_mul, MulOpposite.unop_op, pow_three,
        MulOpposite.unop_zero, mul_assoc, mul_neg, neg_mul, neg_zero, mul_zero,
        nf_y2gw, y2y2])
    (by
      apply MulOpposite.unop_injective
      simp only [MulOpposite.unop_mul, MulOpposite.unop_neg, MulOpposite.unop_op, pow_three,
        mul_assoc, mul_neg, neg_mul, neg_neg, nf_xgw, nf_y1gw, nf_g4w, nf_y1x])
    (by
      apply MulOpposite.unop_injective
      simp only [MulOpposite.unop_mul, MulOpposite.unop_neg, MulOpposite.unop_op, pow_three,
        mul_assoc, mul_neg, neg_mul, neg_neg, nf_xgw, nf_y2gw, nf_g4w, nf_y2x])
    (by
      apply MulOpposite.unop_injective
      simp only [MulOpposite.unop_mul, MulOpposite.unop_neg, MulOpposite.unop_op, pow_three,
        mul_assoc, mul_neg, neg_mul, neg_neg, nf_y1gw, nf_y2gw, nf_g4w, nf_y2y1])

noncomputable def antipodeH : HH →ₗ[ℂ] HH :=
  (MulOpposite.opLinearEquiv ℂ).symm.toLinearMap ∘ₗ SopH.toLinearMap

theorem antipodeH_apply (a : HH) : antipodeH a = MulOpposite.unop (SopH a) := rfl

theorem antipodeH_mul (a b : HH) : antipodeH (a * b) = antipodeH b * antipodeH a := by
  rw [antipodeH_apply, antipodeH_apply, antipodeH_apply, map_mul, MulOpposite.unop_mul]

@[simp] theorem antipodeH_one : antipodeH 1 = 1 := by
  rw [antipodeH_apply, map_one, MulOpposite.unop_one]

@[simp] theorem antipodeH_algebraMap (c : ℂ) :
    antipodeH (algebraMap ℂ HH c) = algebraMap ℂ HH c := by
  rw [antipodeH_apply, AlgHom.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op]

@[simp] theorem antipodeH_g : antipodeH g = g ^ 3 := by
  rw [antipodeH_apply]; simp [SopH]
@[simp] theorem antipodeH_x : antipodeH x = -(g ^ 3 * x) := by
  rw [antipodeH_apply]; simp [SopH]
@[simp] theorem antipodeH_y1 : antipodeH y1 = -(g ^ 3 * y1) := by
  rw [antipodeH_apply]; simp [SopH]
@[simp] theorem antipodeH_y2 : antipodeH y2 = -(g ^ 3 * y2) := by
  rw [antipodeH_apply]; simp [SopH]

theorem antipH_Fr_mul_tmul (X : HH ⊗[ℂ] HH) (c d : HH) :
    LinearMap.mul' ℂ HH (antipodeH.rTensor HH (X * (c ⊗ₜ d)))
      = antipodeH c * LinearMap.mul' ℂ HH (antipodeH.rTensor HH X) * d := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    simp only [LinearMap.rTensor_tmul, LinearMap.mul'_apply, antipodeH_mul, mul_assoc]
  | add X1 X2 h1 h2 => simp only [add_mul, map_add, h1, h2, mul_add]

theorem antipH_Fr_mul_scalar (X Y : HH ⊗[ℂ] HH) (s : ℂ)
    (h : LinearMap.mul' ℂ HH (antipodeH.rTensor HH X) = algebraMap ℂ HH s) :
    LinearMap.mul' ℂ HH (antipodeH.rTensor HH (X * Y))
      = algebraMap ℂ HH s * LinearMap.mul' ℂ HH (antipodeH.rTensor HH Y) := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | tmul c d =>
    rw [antipH_Fr_mul_tmul, h]
    simp only [LinearMap.rTensor_tmul, LinearMap.mul'_apply]
    rw [← Algebra.commutes s (antipodeH c), mul_assoc]
  | add Y1 Y2 h1 h2 => simp only [mul_add, map_add, h1, h2]

theorem antipH_Fl_tmul_mul (a b : HH) (Y : HH ⊗[ℂ] HH) :
    LinearMap.mul' ℂ HH (antipodeH.lTensor HH ((a ⊗ₜ b) * Y))
      = a * LinearMap.mul' ℂ HH (antipodeH.lTensor HH Y) * antipodeH b := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | tmul c d =>
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    simp only [LinearMap.lTensor_tmul, LinearMap.mul'_apply, antipodeH_mul, mul_assoc]
  | add Y1 Y2 h1 h2 => simp only [mul_add, map_add, h1, h2, add_mul]

theorem antipH_Fl_mul_scalar (X Y : HH ⊗[ℂ] HH) (s : ℂ)
    (h : LinearMap.mul' ℂ HH (antipodeH.lTensor HH Y) = algebraMap ℂ HH s) :
    LinearMap.mul' ℂ HH (antipodeH.lTensor HH (X * Y))
      = LinearMap.mul' ℂ HH (antipodeH.lTensor HH X) * algebraMap ℂ HH s := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [antipH_Fl_tmul_mul, h]
    simp only [LinearMap.lTensor_tmul, LinearMap.mul'_apply]
    rw [mul_assoc, Algebra.commutes s (antipodeH b), ← mul_assoc]
  | add X1 X2 h1 h2 => simp only [add_mul, map_add, h1, h2]

theorem antipodeH_r : LinearMap.mul' ℂ HH ∘ₗ antipodeH.rTensor HH ∘ₗ comulH.toLinearMap
    = Algebra.linearMap ℂ HH ∘ₗ counitH.toLinearMap := by
  apply LinearMap.ext
  intro a
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Algebra.linearMap_apply]
  induction a using H_induction with
  | hc c =>
    simp [Algebra.TensorProduct.algebraMap_apply]
  | hg =>
    simp [pow_three, mul_assoc, nf_g4]
  | hx => simp
  | hy1 => simp
  | hy2 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hmul a b ha hb =>
    rw [map_mul comulH, antipH_Fr_mul_scalar _ _ _ ha, hb, map_mul counitH,
      map_mul (algebraMap ℂ HH)]

theorem antipodeH_l : LinearMap.mul' ℂ HH ∘ₗ antipodeH.lTensor HH ∘ₗ comulH.toLinearMap
    = Algebra.linearMap ℂ HH ∘ₗ counitH.toLinearMap := by
  apply LinearMap.ext
  intro a
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Algebra.linearMap_apply]
  induction a using H_induction with
  | hc c =>
    simp [Algebra.TensorProduct.algebraMap_apply]
  | hg =>
    simp [pow_three, nf_g4]
  | hx => simp [pow_three, mul_assoc, nf_g4w]
  | hy1 => simp [pow_three, mul_assoc, nf_g4w]
  | hy2 => simp [pow_three, mul_assoc, nf_g4w]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hmul a b ha hb =>
    rw [map_mul comulH, antipH_Fl_mul_scalar _ _ _ hb, ha, map_mul counitH,
      map_mul (algebraMap ℂ HH)]

end AntipodeH

end OMA.M68274


namespace OMA.M68274

/-! ## Finite dimensionality of `HH` -/

section FinDim

noncomputable def mono (a b c d : ℕ) : HH := g ^ a * x ^ b * y1 ^ c * y2 ^ d

noncomputable def monoF (m : Fin 4 × Fin 2 × Fin 2 × Fin 2) : HH :=
  mono m.1.val m.2.1.val m.2.2.1.val m.2.2.2.val

noncomputable def SS : Submodule ℂ HH := Submodule.span ℂ (Set.range monoF)

theorem g_pow_mod (a : ℕ) : g ^ a = g ^ (a % 4) := by
  conv_lhs => rw [← Nat.div_add_mod a 4, pow_add, pow_mul, g_pow_four, one_pow, one_mul]

theorem mono_mem (a b c d : ℕ) (hb : b < 2) (hc : c < 2) (hd : d < 2) :
    mono a b c d ∈ SS := by
  have h : mono a b c d =
      monoF (⟨a % 4, Nat.mod_lt _ (by norm_num)⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩) := by
    simp only [monoF, mono]
    rw [g_pow_mod a]
  rw [h]
  exact Submodule.subset_span ⟨_, rfl⟩

theorem xg : x * g = -(g * x) := by rw [gx, neg_neg]
theorem y1g : y1 * g = -(g * y1) := by rw [gy1, neg_neg]
theorem y2g : y2 * g = -(g * y2) := by rw [gy2, neg_neg]
theorem y1x : y1 * x = -(x * y1) := by rw [xy1, neg_neg]
theorem y2x : y2 * x = -(x * y2) := by rw [xy2, neg_neg]
theorem y2y1 : y2 * y1 = -(y1 * y2) := by rw [y1y2, neg_neg]

theorem anti_pow {u v : HH} (h : u * v = -(v * u)) (n : ℕ) :
    u * v ^ n = ((-1 : ℂ) ^ n) • (v ^ n * u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc u * v ^ (n + 1) = (u * v ^ n) * v := by rw [pow_succ, mul_assoc]
      _ = ((-1 : ℂ) ^ n) • (v ^ n * (u * v)) := by rw [ih, smul_mul_assoc, mul_assoc]
      _ = ((-1 : ℂ) ^ (n + 1)) • (v ^ (n + 1) * u) := by
        rw [h, pow_succ (-1 : ℂ) n, mul_smul, neg_one_smul, mul_neg, pow_succ,
          mul_assoc]

theorem x_mono (a b c d : ℕ) :
    x * mono a b c d = ((-1 : ℂ) ^ a) • (g ^ a * (x * x ^ b) * y1 ^ c * y2 ^ d) := by
  simp only [mono, ← mul_assoc]
  rw [anti_pow xg a]
  simp only [smul_mul_assoc, mul_assoc]

theorem y1_mono (a b c d : ℕ) :
    y1 * mono a b c d = ((-1 : ℂ) ^ (a + b)) • (g ^ a * x ^ b * (y1 * y1 ^ c) * y2 ^ d) := by
  simp only [mono, ← mul_assoc]
  rw [anti_pow y1g a]
  simp only [smul_mul_assoc, mul_assoc]
  rw [← mul_assoc y1 (x ^ b), anti_pow y1x b]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, pow_add]

theorem y2_mono (a b c d : ℕ) :
    y2 * mono a b c d =
      ((-1 : ℂ) ^ (a + b + c)) • (g ^ a * x ^ b * y1 ^ c * (y2 * y2 ^ d)) := by
  simp only [mono, ← mul_assoc]
  rw [anti_pow y2g a]
  simp only [smul_mul_assoc, mul_assoc]
  rw [← mul_assoc y2 (x ^ b), anti_pow y2x b]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
  rw [← mul_assoc y2 (y1 ^ c), anti_pow y2y1 c]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, pow_add]

theorem g_mem (a b c d : ℕ) (hb : b < 2) (hc : c < 2) (hd : d < 2) :
    g * mono a b c d ∈ SS := by
  have : g * mono a b c d = mono (a + 1) b c d := by
    simp only [mono, ← mul_assoc, ← pow_succ']
  rw [this]
  exact mono_mem _ _ _ _ hb hc hd

theorem x_mem (a b c d : ℕ) (hb : b < 2) (hc : c < 2) (hd : d < 2) :
    x * mono a b c d ∈ SS := by
  rw [x_mono]
  apply SS.smul_mem
  obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
  · have : g ^ a * (x * x ^ 0) * y1 ^ c * y2 ^ d = mono a 1 c d := by simp [mono]
    rw [this]
    exact mono_mem a 1 c d (by norm_num) hc hd
  · have : g ^ a * (x * x ^ 1) * y1 ^ c * y2 ^ d = mono a 0 c d - mono (a + 2) 0 c d := by
      simp only [mono, pow_one, xx, pow_zero, mul_one, mul_sub, sub_mul, ← pow_add]
    rw [this]
    exact SS.sub_mem (mono_mem _ _ _ _ (by norm_num) hc hd) (mono_mem _ _ _ _ (by norm_num) hc hd)

theorem y1_mem (a b c d : ℕ) (hb : b < 2) (hc : c < 2) (hd : d < 2) :
    y1 * mono a b c d ∈ SS := by
  rw [y1_mono]
  apply SS.smul_mem
  obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
  · have : g ^ a * x ^ b * (y1 * y1 ^ 0) * y2 ^ d = mono a b 1 d := by simp [mono]
    rw [this]
    exact mono_mem a b 1 d hb (by norm_num) hd
  · simp [y1y1]

theorem y2_mem (a b c d : ℕ) (hb : b < 2) (hc : c < 2) (hd : d < 2) :
    y2 * mono a b c d ∈ SS := by
  rw [y2_mono]
  apply SS.smul_mem
  obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
  · have : g ^ a * x ^ b * y1 ^ c * (y2 * y2 ^ 0) = mono a b c 1 := by simp [mono]
    rw [this]
    exact mono_mem a b c 1 hb hc (by norm_num)
  · simp [y2y2]

theorem good_of (t : HH)
    (h : ∀ a b c d : ℕ, b < 2 → c < 2 → d < 2 → t * mono a b c d ∈ SS) :
    ∀ s ∈ SS, t * s ∈ SS := by
  intro s hs
  have hle : SS ≤ SS.comap (LinearMap.mulLeft ℂ t) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨a, b, c, d⟩, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply]
    exact h _ _ _ _ b.isLt c.isLt d.isLt
  exact hle hs

theorem all_mem : ∀ h : HH, ∀ s ∈ SS, h * s ∈ SS := by
  refine H_induction (P := fun h => ∀ s ∈ SS, h * s ∈ SS) ?_ (good_of g g_mem)
    (good_of x x_mem) (good_of y1 y1_mem) (good_of y2 y2_mem) ?_ ?_
  · intro c s hs
    rw [← Algebra.smul_def]
    exact SS.smul_mem c hs
  · intro a b ha hb s hs
    rw [add_mul]
    exact SS.add_mem (ha s hs) (hb s hs)
  · intro a b ha hb s hs
    rw [mul_assoc]
    exact ha _ (hb s hs)

theorem SS_top : SS = ⊤ := by
  rw [eq_top_iff]
  rintro h -
  have h1 : (1 : HH) ∈ SS := by
    have := mono_mem 0 0 0 0 (by norm_num) (by norm_num) (by norm_num)
    simpa [mono] using this
  simpa using all_mem h 1 h1

theorem finiteDimensional_HH : FiniteDimensional ℂ HH :=
  ⟨Submodule.fg_def.2 ⟨Set.range monoF, Set.finite_range _, SS_top⟩⟩

end FinDim

end OMA.M68274


/-! ## D: the counit of QP, idempotents of QP and central idempotents of 2x2 matrices -/

namespace OMA.M68274

noncomputable def epsQ : QP →ₐ[ℂ] ℂ := liftQ 0 0 (by simp) (by simp) (by simp)

@[simp] theorem epsQ_z1 : epsQ z1 = 0 := by simp [epsQ]
@[simp] theorem epsQ_z2 : epsQ z2 = 0 := by simp [epsQ]

theorem z2z1 : z2 * z1 = -(z1 * z2) := by rw [z1z2, neg_neg]

theorem z1_w : z1 * (z1 * z2) = 0 := by rw [← mul_assoc, z1z1, zero_mul]
theorem w_z2 : z1 * z2 * z2 = 0 := by rw [mul_assoc, z2z2, mul_zero]
theorem w_z1 : z1 * z2 * z1 = 0 := by
  rw [mul_assoc, z2z1, mul_neg, ← mul_assoc, z1z1, zero_mul, neg_zero]
theorem z2_w : z2 * (z1 * z2) = 0 := by
  rw [← mul_assoc, z2z1, neg_mul, mul_assoc, z2z2, mul_zero, neg_zero]
theorem w_w : z1 * z2 * (z1 * z2) = 0 := by rw [← mul_assoc, w_z1, zero_mul]

theorem nq_mul_eq (c1 c2 c3 d1 d2 d3 : ℂ) :
    (c1 • z1 + c2 • z2 + c3 • (z1 * z2)) * (d1 • z1 + d2 • z2 + d3 • (z1 * z2)) =
      (c1 * d2 - c2 * d1) • (z1 * z2) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, z1z1, z2z2, z2z1, z1_w, w_z2,
    w_z1, z2_w, w_w, smul_zero, add_zero, zero_add, smul_neg]
  module

theorem eps_decomp (a : QP) : ∃ c1 c2 c3 : ℂ,
    a - algebraMap ℂ QP (epsQ a) = c1 • z1 + c2 • z2 + c3 • (z1 * z2) := by
  induction a using Q_induction with
  | hc c => exact ⟨0, 0, 0, by simp⟩
  | h1 => exact ⟨1, 0, 0, by simp⟩
  | h2 => exact ⟨0, 1, 0, by simp⟩
  | hadd a b ha hb =>
    obtain ⟨c1, c2, c3, ha⟩ := ha
    obtain ⟨d1, d2, d3, hb⟩ := hb
    refine ⟨c1 + d1, c2 + d2, c3 + d3, ?_⟩
    rw [map_add, map_add, show a + b - (algebraMap ℂ QP (epsQ a) + algebraMap ℂ QP (epsQ b)) =
      (a - algebraMap ℂ QP (epsQ a)) + (b - algebraMap ℂ QP (epsQ b)) by abel, ha, hb]
    module
  | hmul a b ha hb =>
    obtain ⟨c1, c2, c3, ha⟩ := ha
    obtain ⟨d1, d2, d3, hb⟩ := hb
    refine ⟨epsQ a * d1 + epsQ b * c1, epsQ a * d2 + epsQ b * c2,
      (c1 * d2 - c2 * d1) + epsQ a * d3 + epsQ b * c3, ?_⟩
    have key : a * b - algebraMap ℂ QP (epsQ (a * b)) =
        (a - algebraMap ℂ QP (epsQ a)) * (b - algebraMap ℂ QP (epsQ b)) +
        epsQ a • (b - algebraMap ℂ QP (epsQ b)) + epsQ b • (a - algebraMap ℂ QP (epsQ a)) := by
      rw [map_mul, map_mul, Algebra.smul_def, Algebra.smul_def,
        Algebra.commutes (epsQ b) (a - algebraMap ℂ QP (epsQ a))]
      simp only [mul_sub, sub_mul]
      abel
    rw [key, ha, hb, nq_mul_eq]
    module

theorem qp_sq_zero (a : QP) :
    (a - algebraMap ℂ QP (epsQ a)) * (a - algebraMap ℂ QP (epsQ a)) = 0 := by
  obtain ⟨c1, c2, c3, h⟩ := eps_decomp a
  rw [h, nq_mul_eq, mul_comm c2 c1, sub_self, zero_smul]

theorem qp_idem (a : QP) (h : a * a = a) : a = 0 ∨ a = 1 := by
  have hc : epsQ a * epsQ a = epsQ a := by rw [← map_mul, h]
  have hsq := qp_sq_zero a
  have hc' : epsQ a = 0 ∨ epsQ a = 1 := by
    have : epsQ a * (epsQ a - 1) = 0 := by rw [mul_sub, hc, mul_one, sub_self]
    rcases mul_eq_zero.1 this with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.1 h0)
  rcases hc' with h0 | h0
  · left
    rw [h0, map_zero, sub_zero, h] at hsq
    exact hsq
  · right
    rw [h0, map_one] at hsq
    have e : (a - 1) * (a - 1) = a * a - a - a + 1 := by noncomm_ring
    rw [e, h] at hsq
    have : (1 : QP) - a = 0 := by rw [← hsq]; abel
    exact (sub_eq_zero.1 this).symm

theorem qp_nontrivial : Nontrivial QP :=
  ⟨⟨0, 1, fun h => by
    have := congrArg epsQ h
    simp at this⟩⟩

theorem mat_central_idem (P : Matrix (Fin 2) (Fin 2) QP) (h1 : P * P = P)
    (h2 : ∀ M : Matrix (Fin 2) (Fin 2) QP, P * M = M * P) : P = 0 ∨ P = 1 := by
  obtain ⟨r, rfl⟩ :=
    Matrix.mem_range_scalar_iff_commute_single'.mpr (fun i j => (h2 (Matrix.single i j 1)).symm)
  have hr : r * r = r := by
    rw [← map_mul] at h1
    exact Matrix.scalar_inj.1 h1
  rcases qp_idem r hr with rfl | rfl
  · left
    exact map_zero _
  · right
    exact map_one _

end OMA.M68274


namespace OMA.M68274
open OMA.S_mo_68274

/-! ## E: `Block eH` is isomorphic to `M_2(QP)` -/


section MatLift

variable {n : Type} [Fintype n] [DecidableEq n] {A B : Type} [Ring A] [Algebra ℂ A]
  [Ring B] [Algebra ℂ B]

/-- Algebra map out of a matrix algebra, from matrix units commuting with the image of `φ`. -/
noncomputable def biMatLift (φ : A →ₐ[ℂ] B) (e : n → n → B)
    (he : ∀ i j k l, e i j * e k l = if j = k then e i l else 0)
    (h1 : ∑ i, e i i = 1) (hc : ∀ a i j, φ a * e i j = e i j * φ a) :
    Matrix n n A →ₐ[ℂ] B where
  toFun M := ∑ i, ∑ j, φ (M i j) * e i j
  map_one' := by
    rw [← h1]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      rw [Matrix.one_apply_ne (Ne.symm hb), map_zero, zero_mul]
    · simp
  map_mul' M N := by
    have key : ∀ i j j' k, φ (M i j) * e i j * (φ (N j' k) * e j' k) =
        if j = j' then φ (M i j) * φ (N j k) * e i k else 0 := by
      intro i j j' k
      rw [mul_assoc, ← mul_assoc (e i j), ← hc, mul_assoc, he, ← mul_assoc]
      split_ifs with h
      · subst h; rfl
      · simp
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_mul]
    have lhs : ∑ k, φ ((M * N) i k) * e i k = ∑ j, ∑ k, φ (M i j) * φ (N j k) * e i k := by
      simp_rw [Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul]
      exact Finset.sum_comm
    have rhs : ∀ j, φ (M i j) * e i j * ∑ j', ∑ k, φ (N j' k) * e j' k =
        ∑ k, φ (M i j) * φ (N j k) * e i k := by
      intro j
      simp_rw [Finset.mul_sum, key]
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    rw [lhs]
    exact Finset.sum_congr rfl (fun j _ => (rhs j).symm)
  map_zero' := by simp
  map_add' M N := by simp [add_mul, Finset.sum_add_distrib]
  commutes' c := by
    simp only [Matrix.algebraMap_matrix_apply]
    rw [← mul_one (algebraMap ℂ B c), ← h1, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      rw [if_neg (Ne.symm hb), map_zero, zero_mul]
    · simp

theorem biMatLift_apply (φ : A →ₐ[ℂ] B) (e : n → n → B)
    (he : ∀ i j k l, e i j * e k l = if j = k then e i l else 0)
    (h1 : ∑ i, e i i = 1) (hc : ∀ a i j, φ a * e i j = e i j * φ a) (M : Matrix n n A) :
    biMatLift φ e he h1 hc M = ∑ i, ∑ j, φ (M i j) * e i j := rfl

theorem biMatLift_single (φ : A →ₐ[ℂ] B) (e : n → n → B)
    (he : ∀ i j k l, e i j * e k l = if j = k then e i l else 0)
    (h1 : ∑ i, e i i = 1) (hc : ∀ a i j, φ a * e i j = e i j * φ a) (i j : n) (a : A) :
    biMatLift φ e he h1 hc (Matrix.single i j a) = φ a * e i j := by
  rw [biMatLift_apply, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      rw [Matrix.single_apply_of_col_ne _ _ (Ne.symm hb), map_zero, zero_mul]
    · simp
  · intro b _ hb
    refine Finset.sum_eq_zero (fun c _ => ?_)
    rw [Matrix.single_apply_of_row_ne (Ne.symm hb), map_zero, zero_mul]
  · simp

end MatLift

/-! ### The block side: generators of `Block eH` and their relations -/

section BlockSide

abbrev biB : Type := Block eH

noncomputable abbrev biq : HH →ₐ[ℂ] biB := qmk ({1 - eH} : Set HH)

noncomputable def big : biB := biq g
noncomputable def bix : biB := biq x
noncomputable def biy1 : biB := biq y1
noncomputable def biy2 : biB := biq y2

theorem bi_gg : big * big = -1 := by
  have h' : (1 : biB) - (1 / 2 : ℂ) • (1 - big * big) = 0 := by
    have h : biq ((1 : HH) - (1 / 2 : ℂ) • (1 - g ^ 2)) = 0 :=
      qmk_eq_zero_of_mem (Set.mem_singleton _)
    rw [map_sub, map_one, map_smul, map_sub, map_one, map_pow, pow_two] at h
    exact h
  have h2 : big * big + 1 = (2 : ℂ) • ((1 : biB) - (1 / 2 : ℂ) • (1 - big * big)) := by
    module
  rw [h', smul_zero] at h2
  exact eq_neg_of_add_eq_zero_left h2

theorem bi_xg : bix * big = -(big * bix) := by
  have h := congrArg biq gx
  rw [map_mul, map_neg, map_mul] at h
  change biq x * biq g = -(biq g * biq x)
  rw [h, neg_neg]

theorem bi_y1g : biy1 * big = -(big * biy1) := by
  have h := congrArg biq gy1
  rw [map_mul, map_neg, map_mul] at h
  change biq y1 * biq g = -(biq g * biq y1)
  rw [h, neg_neg]

theorem bi_y2g : biy2 * big = -(big * biy2) := by
  have h := congrArg biq gy2
  rw [map_mul, map_neg, map_mul] at h
  change biq y2 * biq g = -(biq g * biq y2)
  rw [h, neg_neg]

theorem bi_y1x : biy1 * bix = -(bix * biy1) := by
  have h := congrArg biq xy1
  rw [map_mul, map_neg, map_mul] at h
  change biq y1 * biq x = -(biq x * biq y1)
  rw [h, neg_neg]

theorem bi_y2x : biy2 * bix = -(bix * biy2) := by
  have h := congrArg biq xy2
  rw [map_mul, map_neg, map_mul] at h
  change biq y2 * biq x = -(biq x * biq y2)
  rw [h, neg_neg]

theorem bi_y2y1 : biy2 * biy1 = -(biy1 * biy2) := by
  have h := congrArg biq y1y2
  rw [map_mul, map_neg, map_mul] at h
  change biq y2 * biq y1 = -(biq y1 * biq y2)
  rw [h, neg_neg]

theorem bi_y1y1 : biy1 * biy1 = 0 := by
  have h := congrArg biq y1y1
  rw [map_mul, map_zero] at h
  exact h

theorem bi_y2y2 : biy2 * biy2 = 0 := by
  have h := congrArg biq y2y2
  rw [map_mul, map_zero] at h
  exact h

theorem bi_xx : bix * bix = (2 : ℂ) • (1 : biB) := by
  have h := congrArg biq xx
  rw [map_mul, map_sub, map_one, map_pow, pow_two] at h
  change biq x * biq x = _
  rw [h]
  change 1 - big * big = _
  rw [bi_gg]
  module

theorem bi_gg' (Y : biB) : big * (big * Y) = -Y := by
  rw [← mul_assoc, bi_gg, neg_one_mul]
theorem bi_xg' (Y : biB) : bix * (big * Y) = -(big * (bix * Y)) := by
  rw [← mul_assoc, bi_xg, neg_mul, mul_assoc]
theorem bi_y1g' (Y : biB) : biy1 * (big * Y) = -(big * (biy1 * Y)) := by
  rw [← mul_assoc, bi_y1g, neg_mul, mul_assoc]
theorem bi_y2g' (Y : biB) : biy2 * (big * Y) = -(big * (biy2 * Y)) := by
  rw [← mul_assoc, bi_y2g, neg_mul, mul_assoc]
theorem bi_y1x' (Y : biB) : biy1 * (bix * Y) = -(bix * (biy1 * Y)) := by
  rw [← mul_assoc, bi_y1x, neg_mul, mul_assoc]
theorem bi_y2x' (Y : biB) : biy2 * (bix * Y) = -(bix * (biy2 * Y)) := by
  rw [← mul_assoc, bi_y2x, neg_mul, mul_assoc]
theorem bi_y2y1' (Y : biB) : biy2 * (biy1 * Y) = -(biy1 * (biy2 * Y)) := by
  rw [← mul_assoc, bi_y2y1, neg_mul, mul_assoc]
theorem bi_y1y1' (Y : biB) : biy1 * (biy1 * Y) = 0 := by
  rw [← mul_assoc, bi_y1y1, zero_mul]
theorem bi_y2y2' (Y : biB) : biy2 * (biy2 * Y) = 0 := by
  rw [← mul_assoc, bi_y2y2, zero_mul]
theorem bi_xx' (Y : biB) : bix * (bix * Y) = (2 : ℂ) • Y := by
  rw [← mul_assoc, bi_xx, smul_mul_assoc, one_mul]

/-- The elements `w_j = (g x y_j)/2`, which commute with `g` and `x`. -/
noncomputable def biw1 : biB := (1 / 2 : ℂ) • (big * (bix * biy1))
noncomputable def biw2 : biB := (1 / 2 : ℂ) • (big * (bix * biy2))

theorem biw1_w1 : biw1 * biw1 = 0 := by
  simp only [biw1, mul_assoc, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc,
    mul_smul_comm, smul_add, smul_sub, smul_smul, mul_neg, neg_mul, neg_neg, smul_neg,
    one_mul, mul_one, mul_zero, zero_mul, smul_zero, neg_zero, add_zero, zero_add, sub_zero,
    bi_gg, bi_gg', bi_xg, bi_xg', bi_xx, bi_xx', bi_y1g, bi_y1g', bi_y2g, bi_y2g', bi_y1x,
    bi_y1x', bi_y2x, bi_y2x', bi_y1y1, bi_y1y1', bi_y2y2, bi_y2y2', bi_y2y1, bi_y2y1']

theorem biw2_w2 : biw2 * biw2 = 0 := by
  simp only [biw2, mul_assoc, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc,
    mul_smul_comm, smul_add, smul_sub, smul_smul, mul_neg, neg_mul, neg_neg, smul_neg,
    one_mul, mul_one, mul_zero, zero_mul, smul_zero, neg_zero, add_zero, zero_add, sub_zero,
    bi_gg, bi_gg', bi_xg, bi_xg', bi_xx, bi_xx', bi_y1g, bi_y1g', bi_y2g, bi_y2g', bi_y1x,
    bi_y1x', bi_y2x, bi_y2x', bi_y1y1, bi_y1y1', bi_y2y2, bi_y2y2', bi_y2y1, bi_y2y1']

theorem biw1_w2 : biw1 * biw2 = -(biw2 * biw1) := by
  simp only [biw1, biw2, mul_assoc, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc,
    mul_smul_comm, smul_add, smul_sub, smul_smul, mul_neg, neg_mul, neg_neg, smul_neg,
    one_mul, mul_one, mul_zero, zero_mul, smul_zero, neg_zero, add_zero, zero_add, sub_zero,
    bi_gg, bi_gg', bi_xg, bi_xg', bi_xx, bi_xx', bi_y1g, bi_y1g', bi_y2g, bi_y2g', bi_y1x,
    bi_y1x', bi_y2x, bi_y2x', bi_y1y1, bi_y1y1', bi_y2y2, bi_y2y2', bi_y2y1, bi_y2y1']

theorem biw1_g : Commute biw1 big := by
  show biw1 * big = big * biw1
  simp only [biw1, mul_assoc, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc,
    mul_smul_comm, smul_add, smul_sub, smul_smul, mul_neg, neg_mul, neg_neg, smul_neg,
    one_mul, mul_one, mul_zero, zero_mul, smul_zero, neg_zero, add_zero, zero_add, sub_zero,
    bi_gg, bi_gg', bi_xg, bi_xg', bi_xx, bi_xx', bi_y1g, bi_y1g', bi_y2g, bi_y2g', bi_y1x,
    bi_y1x', bi_y2x, bi_y2x', bi_y1y1, bi_y1y1', bi_y2y2, bi_y2y2', bi_y2y1, bi_y2y1']

theorem biw2_g : Commute biw2 big := by
  show biw2 * big = big * biw2
  simp only [biw2, mul_assoc, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc,
    mul_smul_comm, smul_add, smul_sub, smul_smul, mul_neg, neg_mul, neg_neg, smul_neg,
    one_mul, mul_one, mul_zero, zero_mul, smul_zero, neg_zero, add_zero, zero_add, sub_zero,
    bi_gg, bi_gg', bi_xg, bi_xg', bi_xx, bi_xx', bi_y1g, bi_y1g', bi_y2g, bi_y2g', bi_y1x,
    bi_y1x', bi_y2x, bi_y2x', bi_y1y1, bi_y1y1', bi_y2y2, bi_y2y2', bi_y2y1, bi_y2y1']

theorem biw1_x : Commute biw1 bix := by
  show biw1 * bix = bix * biw1
  simp only [biw1, mul_assoc, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc,
    mul_smul_comm, smul_add, smul_sub, smul_smul, mul_neg, neg_mul, neg_neg, smul_neg,
    one_mul, mul_one, mul_zero, zero_mul, smul_zero, neg_zero, add_zero, zero_add, sub_zero,
    bi_gg, bi_gg', bi_xg, bi_xg', bi_xx, bi_xx', bi_y1g, bi_y1g', bi_y2g, bi_y2g', bi_y1x,
    bi_y1x', bi_y2x, bi_y2x', bi_y1y1, bi_y1y1', bi_y2y2, bi_y2y2', bi_y2y1, bi_y2y1']

theorem biw2_x : Commute biw2 bix := by
  show biw2 * bix = bix * biw2
  simp only [biw2, mul_assoc, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc,
    mul_smul_comm, smul_add, smul_sub, smul_smul, mul_neg, neg_mul, neg_neg, smul_neg,
    one_mul, mul_one, mul_zero, zero_mul, smul_zero, neg_zero, add_zero, zero_add, sub_zero,
    bi_gg, bi_gg', bi_xg, bi_xg', bi_xx, bi_xx', bi_y1g, bi_y1g', bi_y2g, bi_y2g', bi_y1x,
    bi_y1x', bi_y2x, bi_y2x', bi_y1y1, bi_y1y1', bi_y2y2, bi_y2y2', bi_y2y1, bi_y2y1']

/-- The quantum plane inside the block: `z_j ↦ w_j`. -/
noncomputable def biphi : QP →ₐ[ℂ] biB := liftQ biw1 biw2 biw1_w1 biw2_w2 biw1_w2

theorem biphi_z1 : biphi z1 = biw1 := liftQ_z1 _ _ _ _ _
theorem biphi_z2 : biphi z2 = biw2 := liftQ_z2 _ _ _ _ _

theorem biphi_comm_g : ∀ a, Commute (biphi a) big := by
  refine Q_induction (P := fun a => Commute (biphi a) big) ?_ ?_ ?_ ?_ ?_
  · intro c
    rw [AlgHom.commutes]
    exact Algebra.commute_algebraMap_left c big
  · rw [biphi_z1]; exact biw1_g
  · rw [biphi_z2]; exact biw2_g
  · intro a b ha hb
    rw [map_add]
    exact ha.add_left hb
  · intro a b ha hb
    rw [map_mul]
    exact ha.mul_left hb

theorem biphi_comm_x : ∀ a, Commute (biphi a) bix := by
  refine Q_induction (P := fun a => Commute (biphi a) bix) ?_ ?_ ?_ ?_ ?_
  · intro c
    rw [AlgHom.commutes]
    exact Algebra.commute_algebraMap_left c bix
  · rw [biphi_z1]; exact biw1_x
  · rw [biphi_z2]; exact biw2_x
  · intro a b ha hb
    rw [map_add]
    exact ha.add_left hb
  · intro a b ha hb
    rw [map_mul]
    exact ha.mul_left hb

/-- Matrix units in the block. -/
noncomputable def biE : Fin 2 → Fin 2 → biB :=
  ![![(1 / 2 : ℂ) • (1 - Complex.I • big), ((1 / 2 : ℂ) • (1 - Complex.I • big)) * bix],
    ![(1 / 2 : ℂ) • (bix * ((1 / 2 : ℂ) • (1 - Complex.I • big))),
      (1 / 2 : ℂ) • (1 + Complex.I • big)]]

theorem biE00 : biE 0 0 = (1 / 2 : ℂ) • (1 - Complex.I • big) := rfl
theorem biE01 : biE 0 1 = ((1 / 2 : ℂ) • (1 - Complex.I • big)) * bix := rfl
theorem biE10 : biE 1 0 = (1 / 2 : ℂ) • (bix * ((1 / 2 : ℂ) • (1 - Complex.I • big))) := rfl
theorem biE11 : biE 1 1 = (1 / 2 : ℂ) • (1 + Complex.I • big) := rfl

theorem bi_f01 : ((0 : Fin 2) = 1) = False := eq_false (by decide)
theorem bi_f10 : ((1 : Fin 2) = 0) = False := eq_false (by decide)

theorem biE_mul : ∀ i j k l, biE i j * biE k l = if j = k then biE i l else 0 := by
  simp only [Fin.forall_fin_two, biE00, biE01, biE10, biE11, Fin.isValue, ↓reduceIte,
    bi_f01, bi_f10]
  and_intros <;>
  simp only [mul_assoc, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc,
    mul_smul_comm, smul_add, smul_sub, smul_smul, mul_neg, neg_mul, neg_neg, smul_neg,
    one_mul, mul_one, mul_zero, zero_mul, smul_zero, neg_zero, add_zero, zero_add, sub_zero,
    bi_gg, bi_gg', bi_xg, bi_xg', bi_xx, bi_xx', bi_y1g, bi_y1g', bi_y2g, bi_y2g', bi_y1x,
    bi_y1x', bi_y2x, bi_y2x', bi_y1y1, bi_y1y1', bi_y2y2, bi_y2y2', bi_y2y1, bi_y2y1'] <;>
  match_scalars <;> norm_num [Complex.ext_iff]

theorem biE_sum : ∑ i, biE i i = 1 := by
  rw [Fin.sum_univ_two, biE00, biE11]
  module

theorem biphi_comm_E (a : QP) : ∀ i j, biphi a * biE i j = biE i j * biphi a := by
  have hg := biphi_comm_g a
  have hx := biphi_comm_x a
  have hP : Commute (biphi a) ((1 / 2 : ℂ) • (1 - Complex.I • big)) :=
    ((Commute.one_right _).sub_right (hg.smul_right _)).smul_right _
  simp only [Fin.forall_fin_two, biE00, biE01, biE10, biE11]
  exact ⟨⟨hP.eq, (hP.mul_right hx).eq⟩, ⟨((hx.mul_right hP).smul_right _).eq,
    (((Commute.one_right _).add_right (hg.smul_right _)).smul_right _).eq⟩⟩

end BlockSide

/-! ### The matrix side -/

section MatSide

abbrev biM : Type := Matrix (Fin 2) (Fin 2) QP

noncomputable def biS : QP →ₐ[ℂ] biM := Matrix.scalarAlgHom (Fin 2) ℂ

noncomputable def biU (i j : Fin 2) : biM := Matrix.single i j 1

theorem biS_apply (a : QP) : biS a = Matrix.diagonal (fun _ => a) := by
  simp [biS]

theorem biU_mul_biU (i j k l : Fin 2) : biU i j * biU k l = if j = k then biU i l else 0 := by
  unfold biU
  split_ifs with h
  · subst h
    rw [Matrix.single_mul_single_same, mul_one]
  · exact Matrix.single_mul_single_of_ne _ _ _ _ h _

theorem biU_mul_biU' (i j k l : Fin 2) (Y : biM) :
    biU i j * (biU k l * Y) = if j = k then biU i l * Y else 0 := by
  rw [← mul_assoc, biU_mul_biU]
  split_ifs <;> simp

theorem biS_mul_biU (a : QP) (i j : Fin 2) : biS a * biU i j = Matrix.single i j a := by
  ext k l
  rw [biS_apply, biU]
  simp [Matrix.single_apply]

theorem biU_mul_biS (a : QP) (i j : Fin 2) : biU i j * biS a = Matrix.single i j a := by
  ext k l
  rw [biS_apply, biU]
  simp [Matrix.single_apply]

theorem biU_comm_S (a : QP) (i j : Fin 2) : biU i j * biS a = biS a * biU i j := by
  rw [biS_mul_biU, biU_mul_biS]

theorem biU_comm_S' (a : QP) (i j : Fin 2) (Y : biM) :
    biU i j * (biS a * Y) = biS a * (biU i j * Y) := by
  rw [← mul_assoc, biU_comm_S, mul_assoc]

theorem biS11 : biS z1 * biS z1 = 0 := by rw [← map_mul, z1z1, map_zero]
theorem biS22 : biS z2 * biS z2 = 0 := by rw [← map_mul, z2z2, map_zero]
theorem biS21 : biS z2 * biS z1 = -(biS z1 * biS z2) := by
  rw [← map_mul, ← map_mul, z1z2, map_neg, neg_neg]
theorem biS11' (Y : biM) : biS z1 * (biS z1 * Y) = 0 := by
  rw [← mul_assoc, biS11, zero_mul]
theorem biS22' (Y : biM) : biS z2 * (biS z2 * Y) = 0 := by
  rw [← mul_assoc, biS22, zero_mul]
theorem biS21' (Y : biM) : biS z2 * (biS z1 * Y) = -(biS z1 * (biS z2 * Y)) := by
  rw [← mul_assoc, biS21, neg_mul, mul_assoc]

theorem bi_one : (1 : biM) = biU 0 0 + biU 1 1 := by
  rw [biU, biU, ← Matrix.sum_single_one, Fin.sum_univ_two]

noncomputable def biD : biM := biU 0 0 - biU 1 1
noncomputable def biX : biM := biU 0 1 + (2 : ℂ) • biU 1 0
noncomputable def biG : biM := Complex.I • biD
noncomputable def biY1 : biM := Complex.I • (biD * (biX * biS z1))
noncomputable def biY2 : biM := Complex.I • (biD * (biX * biS z2))

theorem biG4 : biG ^ 4 = 1 := by
  simp only [biG, biY1, biY2, biD, biX, bi_one, mul_assoc, mul_add, add_mul, mul_sub, sub_mul,
    smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, mul_neg, neg_mul, neg_neg,
    smul_neg, mul_zero, zero_mul, smul_zero, neg_zero, add_zero, zero_add, sub_zero,
    biU_mul_biU, biU_mul_biU', biU_comm_S, biU_comm_S', biS11, biS11', biS22, biS22', biS21,
    biS21', Fin.isValue, ↓reduceIte, bi_f01, bi_f10, pow_succ, pow_zero, one_mul, mul_one] <;>
  match_scalars <;> norm_num [Complex.ext_iff]

theorem biGX : biG * biX = -(biX * biG) := by
  simp only [biG, biY1, biY2, biD, biX, bi_one, mul_assoc, mul_add, add_mul, mul_sub, sub_mul,
    smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, mul_neg, neg_mul, neg_neg,
    smul_neg, mul_zero, zero_mul, smul_zero, neg_zero, add_zero, zero_add, sub_zero,
    biU_mul_biU, biU_mul_biU', biU_comm_S, biU_comm_S', biS11, biS11', biS22, biS22', biS21,
    biS21', Fin.isValue, ↓reduceIte, bi_f01, bi_f10, pow_succ, pow_zero, one_mul, mul_one] <;>
  match_scalars <;> norm_num [Complex.ext_iff]

theorem biGY1 : biG * biY1 = -(biY1 * biG) := by
  simp only [biG, biY1, biY2, biD, biX, bi_one, mul_assoc, mul_add, add_mul, mul_sub, sub_mul,
    smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, mul_neg, neg_mul, neg_neg,
    smul_neg, mul_zero, zero_mul, smul_zero, neg_zero, add_zero, zero_add, sub_zero,
    biU_mul_biU, biU_mul_biU', biU_comm_S, biU_comm_S', biS11, biS11', biS22, biS22', biS21,
    biS21', Fin.isValue, ↓reduceIte, bi_f01, bi_f10, pow_succ, pow_zero, one_mul, mul_one] <;>
  match_scalars <;> norm_num [Complex.ext_iff]

theorem biGY2 : biG * biY2 = -(biY2 * biG) := by
  simp only [biG, biY1, biY2, biD, biX, bi_one, mul_assoc, mul_add, add_mul, mul_sub, sub_mul,
    smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, mul_neg, neg_mul, neg_neg,
    smul_neg, mul_zero, zero_mul, smul_zero, neg_zero, add_zero, zero_add, sub_zero,
    biU_mul_biU, biU_mul_biU', biU_comm_S, biU_comm_S', biS11, biS11', biS22, biS22', biS21,
    biS21', Fin.isValue, ↓reduceIte, bi_f01, bi_f10, pow_succ, pow_zero, one_mul, mul_one] <;>
  match_scalars <;> norm_num [Complex.ext_iff]

theorem biXX : biX * biX = 1 - biG ^ 2 := by
  simp only [biG, biY1, biY2, biD, biX, bi_one, mul_assoc, mul_add, add_mul, mul_sub, sub_mul,
    smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, mul_neg, neg_mul, neg_neg,
    smul_neg, mul_zero, zero_mul, smul_zero, neg_zero, add_zero, zero_add, sub_zero,
    biU_mul_biU, biU_mul_biU', biU_comm_S, biU_comm_S', biS11, biS11', biS22, biS22', biS21,
    biS21', Fin.isValue, ↓reduceIte, bi_f01, bi_f10, pow_succ, pow_zero, one_mul, mul_one] <;>
  match_scalars <;> norm_num [Complex.ext_iff]

theorem biY1Y1 : biY1 * biY1 = 0 := by
  simp only [biG, biY1, biY2, biD, biX, bi_one, mul_assoc, mul_add, add_mul, mul_sub, sub_mul,
    smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, mul_neg, neg_mul, neg_neg,
    smul_neg, mul_zero, zero_mul, smul_zero, neg_zero, add_zero, zero_add, sub_zero,
    biU_mul_biU, biU_mul_biU', biU_comm_S, biU_comm_S', biS11, biS11', biS22, biS22', biS21,
    biS21', Fin.isValue, ↓reduceIte, bi_f01, bi_f10, pow_succ, pow_zero, one_mul, mul_one] <;>
  match_scalars <;> norm_num [Complex.ext_iff]

theorem biY2Y2 : biY2 * biY2 = 0 := by
  simp only [biG, biY1, biY2, biD, biX, bi_one, mul_assoc, mul_add, add_mul, mul_sub, sub_mul,
    smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, mul_neg, neg_mul, neg_neg,
    smul_neg, mul_zero, zero_mul, smul_zero, neg_zero, add_zero, zero_add, sub_zero,
    biU_mul_biU, biU_mul_biU', biU_comm_S, biU_comm_S', biS11, biS11', biS22, biS22', biS21,
    biS21', Fin.isValue, ↓reduceIte, bi_f01, bi_f10, pow_succ, pow_zero, one_mul, mul_one] <;>
  match_scalars <;> norm_num [Complex.ext_iff]

theorem biXY1 : biX * biY1 = -(biY1 * biX) := by
  simp only [biG, biY1, biY2, biD, biX, bi_one, mul_assoc, mul_add, add_mul, mul_sub, sub_mul,
    smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, mul_neg, neg_mul, neg_neg,
    smul_neg, mul_zero, zero_mul, smul_zero, neg_zero, add_zero, zero_add, sub_zero,
    biU_mul_biU, biU_mul_biU', biU_comm_S, biU_comm_S', biS11, biS11', biS22, biS22', biS21,
    biS21', Fin.isValue, ↓reduceIte, bi_f01, bi_f10, pow_succ, pow_zero, one_mul, mul_one] <;>
  match_scalars <;> norm_num [Complex.ext_iff]

theorem biXY2 : biX * biY2 = -(biY2 * biX) := by
  simp only [biG, biY1, biY2, biD, biX, bi_one, mul_assoc, mul_add, add_mul, mul_sub, sub_mul,
    smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, mul_neg, neg_mul, neg_neg,
    smul_neg, mul_zero, zero_mul, smul_zero, neg_zero, add_zero, zero_add, sub_zero,
    biU_mul_biU, biU_mul_biU', biU_comm_S, biU_comm_S', biS11, biS11', biS22, biS22', biS21,
    biS21', Fin.isValue, ↓reduceIte, bi_f01, bi_f10, pow_succ, pow_zero, one_mul, mul_one] <;>
  match_scalars <;> norm_num [Complex.ext_iff]

theorem biY1Y2 : biY1 * biY2 = -(biY2 * biY1) := by
  simp only [biG, biY1, biY2, biD, biX, bi_one, mul_assoc, mul_add, add_mul, mul_sub, sub_mul,
    smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, mul_neg, neg_mul, neg_neg,
    smul_neg, mul_zero, zero_mul, smul_zero, neg_zero, add_zero, zero_add, sub_zero,
    biU_mul_biU, biU_mul_biU', biU_comm_S, biU_comm_S', biS11, biS11', biS22, biS22', biS21,
    biS21', Fin.isValue, ↓reduceIte, bi_f01, bi_f10, pow_succ, pow_zero, one_mul, mul_one] <;>
  match_scalars <;> norm_num [Complex.ext_iff]

end MatSide

/-! ### The two maps and the isomorphism -/

section Iso

/-- The forward map on `HH`. -/
noncomputable def biPhi0 : HH →ₐ[ℂ] biM :=
  liftH biG biX biY1 biY2 biG4 biGX biGY1 biGY2 biXX biY1Y1 biY2Y2 biXY1 biXY2 biY1Y2

theorem biPhi0_g : biPhi0 g = biG := by simp [biPhi0]
theorem biPhi0_x : biPhi0 x = biX := by simp [biPhi0]
theorem biPhi0_y1 : biPhi0 y1 = biY1 := by simp [biPhi0]
theorem biPhi0_y2 : biPhi0 y2 = biY2 := by simp [biPhi0]

theorem biPhi0_eH : biPhi0 (1 - eH) = 0 := by
  rw [eH, map_sub, map_one, map_smul, map_sub, map_one, map_pow, biPhi0_g]
  simp only [biG, biY1, biY2, biD, biX, bi_one, mul_assoc, mul_add, add_mul, mul_sub, sub_mul,
    smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, mul_neg, neg_mul, neg_neg,
    smul_neg, mul_zero, zero_mul, smul_zero, neg_zero, add_zero, zero_add, sub_zero,
    biU_mul_biU, biU_mul_biU', biU_comm_S, biU_comm_S', biS11, biS11', biS22, biS22', biS21,
    biS21', Fin.isValue, ↓reduceIte, bi_f01, bi_f10, pow_succ, pow_zero, one_mul, mul_one] <;>
  match_scalars <;> norm_num [Complex.ext_iff]

/-- The forward map `Φ : Block eH → M_2(QP)`. -/
noncomputable def biPhi : biB →ₐ[ℂ] biM :=
  qlift ({1 - eH} : Set HH) biPhi0 (fun r hr => by
    rw [Set.mem_singleton_iff.mp hr]
    exact biPhi0_eH)

theorem biPhi_g : biPhi big = biG := biPhi0_g
theorem biPhi_x : biPhi bix = biX := biPhi0_x
theorem biPhi_y1 : biPhi biy1 = biY1 := biPhi0_y1
theorem biPhi_y2 : biPhi biy2 = biY2 := biPhi0_y2

/-- The inverse map `Ψ : M_2(QP) → Block eH`. -/
noncomputable def biPsi : biM →ₐ[ℂ] biB :=
  biMatLift biphi biE biE_mul biE_sum (fun a => biphi_comm_E a)

theorem biPsi_U (i j : Fin 2) : biPsi (biU i j) = biE i j := by
  rw [biPsi, biU, biMatLift_single, map_one, one_mul]

theorem biPsi_S (a : QP) : biPsi (biS a) = biphi a := by
  have h : biS a = Matrix.single 0 0 a + Matrix.single 1 1 a := by
    rw [← biS_mul_biU, ← biS_mul_biU, ← mul_add, ← bi_one, mul_one]
  have h1 : biE 0 0 + biE 1 1 = 1 := by
    rw [← biE_sum, Fin.sum_univ_two]
  rw [h, map_add, biPsi, biMatLift_single, biMatLift_single, ← mul_add, h1, mul_one]

theorem biPsi_Phi : biPsi.comp biPhi = AlgHom.id ℂ biB := by
  apply qhom_ext
  apply hom_ext_H
  · show biPsi (biPhi big) = big
    rw [biPhi_g]
    simp only [biG, biD, map_smul, map_sub, map_add, map_mul, biPsi_U, biPsi_S, biphi_z1,
      biphi_z2, biw1, biw2, biE00, biE01, biE10, biE11]
    simp only [mul_assoc, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc,
      mul_smul_comm, smul_add, smul_sub, smul_smul, mul_neg, neg_mul, neg_neg, smul_neg,
      one_mul, mul_one, mul_zero, zero_mul, smul_zero, neg_zero, add_zero, zero_add, sub_zero,
      bi_gg, bi_gg', bi_xg, bi_xg', bi_xx, bi_xx', bi_y1g, bi_y1g', bi_y2g, bi_y2g', bi_y1x,
      bi_y1x', bi_y2x, bi_y2x', bi_y1y1, bi_y1y1', bi_y2y2, bi_y2y2', bi_y2y1, bi_y2y1'] <;>
    match_scalars <;> norm_num [Complex.ext_iff]
  · show biPsi (biPhi bix) = bix
    rw [biPhi_x]
    simp only [biX, map_smul, map_sub, map_add, map_mul, biPsi_U, biPsi_S, biphi_z1,
      biphi_z2, biw1, biw2, biE00, biE01, biE10, biE11]
    simp only [mul_assoc, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc,
      mul_smul_comm, smul_add, smul_sub, smul_smul, mul_neg, neg_mul, neg_neg, smul_neg,
      one_mul, mul_one, mul_zero, zero_mul, smul_zero, neg_zero, add_zero, zero_add, sub_zero,
      bi_gg, bi_gg', bi_xg, bi_xg', bi_xx, bi_xx', bi_y1g, bi_y1g', bi_y2g, bi_y2g', bi_y1x,
      bi_y1x', bi_y2x, bi_y2x', bi_y1y1, bi_y1y1', bi_y2y2, bi_y2y2', bi_y2y1, bi_y2y1'] <;>
    match_scalars <;> norm_num [Complex.ext_iff]
  · show biPsi (biPhi biy1) = biy1
    rw [biPhi_y1]
    simp only [biY1, biD, biX, map_smul, map_sub, map_add, map_mul, biPsi_U, biPsi_S, biphi_z1,
      biphi_z2, biw1, biw2, biE00, biE01, biE10, biE11]
    simp only [mul_assoc, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc,
      mul_smul_comm, smul_add, smul_sub, smul_smul, mul_neg, neg_mul, neg_neg, smul_neg,
      one_mul, mul_one, mul_zero, zero_mul, smul_zero, neg_zero, add_zero, zero_add, sub_zero,
      bi_gg, bi_gg', bi_xg, bi_xg', bi_xx, bi_xx', bi_y1g, bi_y1g', bi_y2g, bi_y2g', bi_y1x,
      bi_y1x', bi_y2x, bi_y2x', bi_y1y1, bi_y1y1', bi_y2y2, bi_y2y2', bi_y2y1, bi_y2y1'] <;>
    match_scalars <;> norm_num [Complex.ext_iff]
  · show biPsi (biPhi biy2) = biy2
    rw [biPhi_y2]
    simp only [biY2, biD, biX, map_smul, map_sub, map_add, map_mul, biPsi_U, biPsi_S, biphi_z1,
      biphi_z2, biw1, biw2, biE00, biE01, biE10, biE11]
    simp only [mul_assoc, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc,
      mul_smul_comm, smul_add, smul_sub, smul_smul, mul_neg, neg_mul, neg_neg, smul_neg,
      one_mul, mul_one, mul_zero, zero_mul, smul_zero, neg_zero, add_zero, zero_add, sub_zero,
      bi_gg, bi_gg', bi_xg, bi_xg', bi_xx, bi_xx', bi_y1g, bi_y1g', bi_y2g, bi_y2g', bi_y1x,
      bi_y1x', bi_y2x, bi_y2x', bi_y1y1, bi_y1y1', bi_y2y2, bi_y2y2', bi_y2y1, bi_y2y1'] <;>
    match_scalars <;> norm_num [Complex.ext_iff]

theorem biPhi_phi (a : QP) : biPhi (biphi a) = biS a := by
  have h : biPhi.comp biphi = biS := by
    apply hom_ext_Q
    · show biPhi (biphi z1) = biS z1
      rw [← mul_one (biS z1), biphi_z1, biw1, map_smul, map_mul, map_mul, biPhi_g, biPhi_x,
        biPhi_y1]
      simp only [biG, biY1, biY2, biD, biX, bi_one, mul_assoc, mul_add, add_mul, mul_sub,
        sub_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, mul_neg, neg_mul,
        neg_neg, smul_neg, mul_zero, zero_mul, smul_zero, neg_zero, add_zero, zero_add, sub_zero,
        biU_mul_biU, biU_mul_biU', biU_comm_S, biU_comm_S', biS11, biS11', biS22, biS22', biS21,
        biS21', Fin.isValue, ↓reduceIte, bi_f01, bi_f10, pow_succ, pow_zero, one_mul, mul_one] <;>
      match_scalars <;> norm_num [Complex.ext_iff]
    · show biPhi (biphi z2) = biS z2
      rw [← mul_one (biS z2), biphi_z2, biw2, map_smul, map_mul, map_mul, biPhi_g, biPhi_x,
        biPhi_y2]
      simp only [biG, biY1, biY2, biD, biX, bi_one, mul_assoc, mul_add, add_mul, mul_sub,
        sub_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, mul_neg, neg_mul,
        neg_neg, smul_neg, mul_zero, zero_mul, smul_zero, neg_zero, add_zero, zero_add, sub_zero,
        biU_mul_biU, biU_mul_biU', biU_comm_S, biU_comm_S', biS11, biS11', biS22, biS22', biS21,
        biS21', Fin.isValue, ↓reduceIte, bi_f01, bi_f10, pow_succ, pow_zero, one_mul, mul_one] <;>
      match_scalars <;> norm_num [Complex.ext_iff]
  exact AlgHom.congr_fun h a

theorem biPhi_E : ∀ i j, biPhi (biE i j) = biU i j := by
  simp only [Fin.forall_fin_two, biE00, biE01, biE10, biE11]
  and_intros <;>
  simp only [map_smul, map_sub, map_add, map_mul, map_one, biPhi_g, biPhi_x] <;>
  simp only [biG, biY1, biY2, biD, biX, bi_one, mul_assoc, mul_add, add_mul, mul_sub,
    sub_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, mul_neg, neg_mul,
    neg_neg, smul_neg, mul_zero, zero_mul, smul_zero, neg_zero, add_zero, zero_add, sub_zero,
    biU_mul_biU, biU_mul_biU', biU_comm_S, biU_comm_S', biS11, biS11', biS22, biS22', biS21,
    biS21', Fin.isValue, ↓reduceIte, bi_f01, bi_f10, pow_succ, pow_zero, one_mul, mul_one] <;>
  match_scalars <;> norm_num [Complex.ext_iff]

theorem biPhi_Psi : biPhi.comp biPsi = AlgHom.id ℂ biM := by
  refine AlgHom.ext (fun M => ?_)
  rw [AlgHom.comp_apply, AlgHom.id_apply, biPsi, biMatLift_apply, map_sum]
  simp only [map_sum, map_mul, biPhi_phi, biPhi_E, biS_mul_biU]
  exact (Matrix.matrix_eq_sum_single M).symm

/-- The block of `HH` at `eH` is the matrix algebra `M_2(QP)`. -/
noncomputable def blockIso : Block eH ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) QP :=
  AlgEquiv.ofAlgHom biPhi biPsi biPhi_Psi biPsi_Phi

end Iso

end OMA.M68274


namespace OMA.M68274

open OMA.S_mo_68274

section Prim

theorem g2_comm : ∀ h : HH, g ^ 2 * h = h * g ^ 2 := by
  have anti : ∀ a : HH, g * a = -(a * g) → g ^ 2 * a = a * g ^ 2 := by
    intro a ha
    calc g ^ 2 * a = g * (g * a) := by rw [pow_two, mul_assoc]
      _ = -((g * a) * g) := by
        conv_lhs => rw [ha]
        rw [mul_neg, mul_assoc]
      _ = a * g ^ 2 := by rw [ha, neg_mul, neg_neg, mul_assoc, pow_two]
  apply H_induction
  · intro c
    exact (Algebra.commutes c (g ^ 2)).symm
  · exact (Commute.self_pow g 2).eq.symm
  · exact anti x gx
  · exact anti y1 gy1
  · exact anti y2 gy2
  · intro a b ha hb
    rw [mul_add, add_mul, ha, hb]
  · intro a b ha hb
    rw [← mul_assoc, ha, mul_assoc, hb, mul_assoc]

theorem eH_central : IsCentralIdempotent eH := by
  have h4 : g ^ 2 * g ^ 2 = 1 := by
    rw [← pow_add]
    exact g_pow_four
  have hu : (1 - g ^ 2) * (1 - g ^ 2) = (2 : ℂ) • (1 - g ^ 2) := by
    rw [two_smul, sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, h4]
    abel
  refine ⟨?_, ?_⟩
  · rw [eH, smul_mul_smul_comm, hu, smul_smul]
    congr 1
    norm_num
  · intro h
    rw [eH, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, g2_comm]

theorem mul_e_of_mem_span {H : Type} [Ring H] (e : H) (he : IsCentralIdempotent e) :
    ∀ k ∈ TwoSidedIdeal.span ({1 - e} : Set H), k * e = 0 := by
  let I : TwoSidedIdeal H := TwoSidedIdeal.mk' {k | k * e = 0} (by simp)
    (fun {a b} ha hb => by
      simp only [Set.mem_ofPred_eq] at *
      rw [add_mul, ha, hb, add_zero])
    (fun {a} ha => by
      simp only [Set.mem_ofPred_eq] at *
      rw [neg_mul, ha, neg_zero])
    (fun {a b} hb => by
      simp only [Set.mem_ofPred_eq] at *
      rw [mul_assoc, hb, mul_zero])
    (fun {a b} ha => by
      simp only [Set.mem_ofPred_eq] at *
      rw [mul_assoc, ← he.2 b, ← mul_assoc, ha, zero_mul])
  have hle : TwoSidedIdeal.span ({1 - e} : Set H) ≤ I := by
    rw [TwoSidedIdeal.span_le]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    simp only [SetLike.mem_coe, I, TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq]
    rw [sub_mul, one_mul, he.1, sub_self]
  intro k hk
  have := hle hk
  simpa only [I, TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq] using this

theorem mem_span_of_qmk_eq_zero {A : Type} [Ring A] [Algebra ℂ A] {s : Set A} {k : A}
    (h : qmk s k = 0) : k ∈ TwoSidedIdeal.span s := by
  have h1 : (TwoSidedIdeal.span s).ringCon k 0 := by
    have h2 : qmk s k = qmk s 0 := by rw [h, map_zero]
    exact (RingCon.eq _).1 h2
  exact h1

theorem prim_of_iso {H M : Type} [Ring H] [Algebra ℂ H] [Ring M] [Algebra ℂ M] (e : H)
    (he : IsCentralIdempotent e) (Φ : Block e ≃ₐ[ℂ] M)
    (hM : ∀ P : M, P * P = P → (∀ N : M, P * N = N * P) → P = 0 ∨ P = 1)
    (hnt : Nontrivial M) : IsPrimitiveCentralIdempotent e := by
  have key : ∀ k : H, qmk ({1 - e} : Set H) k = 0 → k * e = 0 := fun k hk =>
    mul_e_of_mem_span e he k (mem_span_of_qmk_eq_zero hk)
  refine ⟨?_, he, ?_⟩
  · intro h0
    have h1 : qmk ({1 - e} : Set H) (1 - e) = 0 :=
      qmk_eq_zero_of_mem (Set.mem_singleton _)
    have h2 : (1 : H) = 1 - e := by rw [h0, sub_zero]
    have h3 : qmk ({1 - e} : Set H) 1 = 0 :=
      (congrArg (qmk ({1 - e} : Set H)) h2).trans h1
    rw [map_one] at h3
    have h5 : (1 : M) = 0 := by
      rw [← map_one Φ, h3, map_zero]
    exact one_ne_zero h5
  · intro f hf hfe
    have hPP : Φ (qmk ({1 - e} : Set H) f) * Φ (qmk ({1 - e} : Set H) f)
        = Φ (qmk ({1 - e} : Set H) f) := by
      rw [← map_mul, ← map_mul, hf.1]
    have hPc : ∀ N : M, Φ (qmk ({1 - e} : Set H) f) * N = N * Φ (qmk ({1 - e} : Set H) f) := by
      intro N
      obtain ⟨b, rfl⟩ := Φ.surjective N
      obtain ⟨h, rfl⟩ := qmk_surjective ({1 - e} : Set H) b
      have := congrArg (fun z => Φ (qmk ({1 - e} : Set H) z)) (hf.2 h)
      simpa only [map_mul] using this
    rcases hM _ hPP hPc with hP | hP
    · left
      have hq : qmk ({1 - e} : Set H) f = 0 := (map_eq_zero_iff Φ Φ.injective).1 hP
      rw [← hfe, key f hq]
    · right
      have hq : qmk ({1 - e} : Set H) f = 1 := Φ.injective (hP.trans (map_one Φ).symm)
      have hq' : qmk ({1 - e} : Set H) (1 - f) = 0 := by
        rw [map_sub, map_one, hq, sub_self]
      have := key (1 - f) hq'
      rw [sub_mul, one_mul, hfe, sub_eq_zero] at this
      exact this.symm

end Prim

end OMA.M68274


namespace OMA.M68274
open OMA.S_mo_68274

noncomputable def hopfH : HopfAlgebra ℂ HH :=
  letI := bialgH
  { antipode := antipodeH
    mul_antipode_rTensor_comul := antipodeH_r
    mul_antipode_lTensor_comul := antipodeH_l }

noncomputable def moritaH :
    MoritaEquivalence ℂ (QuantumPlane (-1)) (Block eH) :=
  MoritaEquivalence.trans ℂ (moritaEquivalenceMatrix QP ℂ (0 : Fin 2))
    (MoritaEquivalence.ofAlgEquiv blockIso.symm)

theorem primH : IsPrimitiveCentralIdempotent eH := by
  have := qp_nontrivial
  exact prim_of_iso eH eH_central blockIso mat_central_idem inferInstance

end OMA.M68274

theorem OMA.solution : type_of% @OMA.S_mo_68274.main := by
  refine ⟨-1, by norm_num, ⟨2, by norm_num, by norm_num⟩, OMA.M68274.HH, inferInstance,
    inferInstance, OMA.M68274.finiteDimensional_HH, ⟨OMA.M68274.hopfH⟩, OMA.M68274.eH,
    OMA.M68274.primH, ⟨OMA.M68274.moritaH⟩⟩

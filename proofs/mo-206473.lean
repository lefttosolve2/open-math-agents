import OMAStatements.S_mo_206473
import Mathlib

-- Problem: Graded ring of a genus 2 curve
-- Upstream: formal-conjectures statements/mo-206473.lean:0 (declaration OMA.S_mo_206473.main)
-- Credit: @seionwon (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

noncomputable section

namespace OMA.Mo206473

open Polynomial MvPolynomial OMA.S_mo_206473

section QuadAlgSection

variable {k : Type*} [Field k]

/-- Explicit normal-form model `k[x] x k[x]` for `k[x, y] / (y^2 - f(x))`. -/
structure QuadAlg (f : Polynomial k) where
  fst : Polynomial k
  snd : Polynomial k

namespace QuadAlg

variable {f : Polynomial k}

lemma ext {a b : QuadAlg f} (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) : a = b := by
  cases a; cases b; congr

instance : Zero (QuadAlg f) := ⟨⟨0, 0⟩⟩
instance : One (QuadAlg f) := ⟨⟨1, 0⟩⟩
instance : Add (QuadAlg f) := ⟨fun a b => ⟨a.fst + b.fst, a.snd + b.snd⟩⟩
instance : Neg (QuadAlg f) := ⟨fun a => ⟨-a.fst, -a.snd⟩⟩
instance : Sub (QuadAlg f) := ⟨fun a b => ⟨a.fst - b.fst, a.snd - b.snd⟩⟩
instance : Mul (QuadAlg f) :=
  ⟨fun a b => ⟨a.fst * b.fst + f * (a.snd * b.snd), a.fst * b.snd + a.snd * b.fst⟩⟩
instance : SMul k (QuadAlg f) := ⟨fun c a => ⟨Polynomial.C c * a.fst, Polynomial.C c * a.snd⟩⟩

@[simp] lemma zero_fst : (0 : QuadAlg f).fst = 0 := rfl
@[simp] lemma zero_snd : (0 : QuadAlg f).snd = 0 := rfl
@[simp] lemma one_fst : (1 : QuadAlg f).fst = 1 := rfl
@[simp] lemma one_snd : (1 : QuadAlg f).snd = 0 := rfl
@[simp] lemma add_fst (a b : QuadAlg f) : (a + b).fst = a.fst + b.fst := rfl
@[simp] lemma add_snd (a b : QuadAlg f) : (a + b).snd = a.snd + b.snd := rfl
@[simp] lemma neg_fst (a : QuadAlg f) : (-a).fst = -a.fst := rfl
@[simp] lemma neg_snd (a : QuadAlg f) : (-a).snd = -a.snd := rfl
@[simp] lemma sub_fst (a b : QuadAlg f) : (a - b).fst = a.fst - b.fst := rfl
@[simp] lemma sub_snd (a b : QuadAlg f) : (a - b).snd = a.snd - b.snd := rfl
@[simp] lemma mul_fst (a b : QuadAlg f) :
    (a * b).fst = a.fst * b.fst + f * (a.snd * b.snd) := rfl
@[simp] lemma mul_snd (a b : QuadAlg f) :
    (a * b).snd = a.fst * b.snd + a.snd * b.fst := rfl
@[simp] lemma smul_fst (c : k) (a : QuadAlg f) : (c • a).fst = Polynomial.C c * a.fst := rfl
@[simp] lemma smul_snd (c : k) (a : QuadAlg f) : (c • a).snd = Polynomial.C c * a.snd := rfl

instance : CommRing (QuadAlg f) where
  add_assoc a b c := QuadAlg.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := QuadAlg.ext (zero_add _) (zero_add _)
  add_zero a := QuadAlg.ext (add_zero _) (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := QuadAlg.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := QuadAlg.ext (add_comm _ _) (add_comm _ _)
  left_distrib a b c := QuadAlg.ext (by dsimp [add_fst, mul_fst]; ring) (by dsimp [add_snd, mul_snd]; ring)
  right_distrib a b c := QuadAlg.ext (by dsimp [add_fst, mul_fst]; ring) (by dsimp [add_snd, mul_snd]; ring)
  zero_mul a := QuadAlg.ext (by simp) (by simp)
  mul_zero a := QuadAlg.ext (by simp) (by simp)
  mul_assoc a b c := QuadAlg.ext (by dsimp [mul_fst, mul_snd]; ring) (by dsimp [mul_fst, mul_snd]; ring)
  one_mul a := QuadAlg.ext (by simp) (by simp)
  mul_one a := QuadAlg.ext (by simp) (by simp)
  mul_comm a b := QuadAlg.ext (by dsimp [mul_fst]; ring) (by dsimp [mul_snd]; ring)
  sub_eq_add_neg a b := QuadAlg.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

instance : Algebra k (QuadAlg f) where
  algebraMap :=
    { toFun := fun c => ⟨Polynomial.C c, 0⟩
      map_one' := QuadAlg.ext (by simp) (by simp)
      map_mul' := fun x y => QuadAlg.ext (by simp) (by simp)
      map_zero' := QuadAlg.ext (by simp) (by simp)
      map_add' := fun x y => QuadAlg.ext (by simp) (by simp) }
  commutes' r x := mul_comm _ _
  smul_def' r x := QuadAlg.ext (by simp) (by simp)

@[simp] lemma algebraMap_fst (c : k) : (algebraMap k (QuadAlg f) c).fst = Polynomial.C c := rfl
@[simp] lemma algebraMap_snd (c : k) : (algebraMap k (QuadAlg f) c).snd = 0 := rfl

lemma sum_fst {ι : Type*} (s : Finset ι) (F : ι → QuadAlg f) :
    (∑ i ∈ s, F i).fst = ∑ i ∈ s, (F i).fst := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma sum_snd {ι : Type*} (s : Finset ι) (F : ι → QuadAlg f) :
    (∑ i ∈ s, F i).snd = ∑ i ∈ s, (F i).snd := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

def embedPoly (f : Polynomial k) : Polynomial k →ₐ[k] QuadAlg f where
  toFun P := ⟨P, 0⟩
  map_one' := rfl
  map_mul' P Q := QuadAlg.ext (by simp) (by simp)
  map_zero' := rfl
  map_add' P Q := QuadAlg.ext (by simp) (by simp)
  commutes' _ := rfl

@[simp] lemma embedPoly_apply (P : Polynomial k) : embedPoly f P = ⟨P, 0⟩ := rfl

lemma aeval_X_eq_embedPoly (P : Polynomial k) :
    Polynomial.aeval (⟨Polynomial.X, 0⟩ : QuadAlg f) P = ⟨P, 0⟩ := by
  have h : Polynomial.aeval (⟨Polynomial.X, 0⟩ : QuadAlg f) = embedPoly f := by
    apply Polynomial.algHom_ext
    simp
  exact AlgHom.congr_fun h P

end QuadAlg

def mvToQuad (f : Polynomial k) : MvPolynomial (Fin 2) k →ₐ[k] QuadAlg f :=
  MvPolynomial.aeval ![⟨Polynomial.X, 0⟩, ⟨0, 1⟩]

lemma mvToQuad_aeval_X0 (f P : Polynomial k) :
    mvToQuad f (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) P) = ⟨P, 0⟩ := by
  have h1 : (mvToQuad f).comp (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k)) =
      Polynomial.aeval (⟨Polynomial.X, 0⟩ : QuadAlg f) := by
    apply Polynomial.algHom_ext
    simp [mvToQuad]
  have h2 := AlgHom.congr_fun h1 P
  simpa using h2.trans (QuadAlg.aeval_X_eq_embedPoly P)

lemma mvToQuad_rel (f : Polynomial k) :
    mvToQuad f
      (MvPolynomial.X 1 ^ 2 -
        Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) f) = 0 := by
  rw [map_sub, map_pow, mvToQuad_aeval_X0]
  apply QuadAlg.ext <;> simp [mvToQuad, sq]

def toQuad (f : Polynomial k) : HyperellipticCoordRing f →ₐ[k] QuadAlg f :=
  Ideal.Quotient.liftₐ _ (mvToQuad f) fun a ha => by
    rw [Ideal.mem_span_singleton] at ha
    rcases ha with ⟨q, rfl⟩
    simp [mvToQuad_rel]

@[simp] lemma toQuad_coordX (f : Polynomial k) :
    toQuad f (coordX f) = ⟨Polynomial.X, 0⟩ := by
  change mvToQuad f (MvPolynomial.X 0) = ⟨Polynomial.X, 0⟩
  simp [mvToQuad]

@[simp] lemma toQuad_coordY (f : Polynomial k) :
    toQuad f (coordY f) = ⟨0, 1⟩ := by
  change mvToQuad f (MvPolynomial.X 1) = ⟨0, 1⟩
  simp [mvToQuad]

lemma toQuad_aeval_coordX (f P : Polynomial k) :
    toQuad f (Polynomial.aeval (coordX f) P) = ⟨P, 0⟩ := by
  have h : (toQuad f).comp (Polynomial.aeval (coordX f)) = QuadAlg.embedPoly f := by
    apply Polynomial.algHom_ext
    simp
  exact AlgHom.congr_fun h P

lemma toQuad_coordX_pow (f : Polynomial k) (m : ℕ) :
    toQuad f (coordX f ^ m) = ⟨Polynomial.X ^ m, 0⟩ := by
  induction m with
  | zero => exact QuadAlg.ext (by simp) (by simp)
  | succ m ih =>
    rw [pow_succ (coordX f) m, map_mul, ih, toQuad_coordX]
    exact QuadAlg.ext (by simp [pow_succ]) (by simp)

lemma coordY_sq (f : Polynomial k) :
    coordY f ^ 2 = Polynomial.aeval (coordX f) f := by
  let I := Ideal.span ({MvPolynomial.X 1 ^ 2 -
    Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) f} :
    Set (MvPolynomial (Fin 2) k))
  have hrel : Ideal.Quotient.mk I
      (MvPolynomial.X 1 ^ 2 -
        Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) f) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have haeval : Ideal.Quotient.mk I
      (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) f) =
      Polynomial.aeval (coordX f) f := by
    let qMap : MvPolynomial (Fin 2) k →ₐ[k] HyperellipticCoordRing f :=
      Ideal.Quotient.mkₐ k I
    have hq : qMap.comp (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k)) =
        Polynomial.aeval (coordX f) := by
      apply Polynomial.algHom_ext
      simp [qMap, coordX, I]
    exact AlgHom.congr_fun hq f
  rw [map_sub, map_pow, haeval] at hrel
  exact sub_eq_zero.mp hrel

def ofQuad (f : Polynomial k) : QuadAlg f →ₐ[k] HyperellipticCoordRing f where
  toFun z := Polynomial.aeval (coordX f) z.fst + Polynomial.aeval (coordX f) z.snd * coordY f
  map_one' := by simp
  map_mul' a b := by
    simp only [QuadAlg.mul_fst, QuadAlg.mul_snd, map_add, map_mul]
    have hsq := coordY_sq f
    calc
      Polynomial.aeval (coordX f) a.fst * Polynomial.aeval (coordX f) b.fst +
          Polynomial.aeval (coordX f) f *
            (Polynomial.aeval (coordX f) a.snd * Polynomial.aeval (coordX f) b.snd) +
          (Polynomial.aeval (coordX f) a.fst * Polynomial.aeval (coordX f) b.snd +
            Polynomial.aeval (coordX f) a.snd * Polynomial.aeval (coordX f) b.fst) * coordY f
        = Polynomial.aeval (coordX f) a.fst * Polynomial.aeval (coordX f) b.fst +
          coordY f ^ 2 *
            (Polynomial.aeval (coordX f) a.snd * Polynomial.aeval (coordX f) b.snd) +
          (Polynomial.aeval (coordX f) a.fst * Polynomial.aeval (coordX f) b.snd +
            Polynomial.aeval (coordX f) a.snd * Polynomial.aeval (coordX f) b.fst) * coordY f := by
            rw [hsq]
      _ = (Polynomial.aeval (coordX f) a.fst + Polynomial.aeval (coordX f) a.snd * coordY f) *
          (Polynomial.aeval (coordX f) b.fst + Polynomial.aeval (coordX f) b.snd * coordY f) := by
            ring
  map_zero' := by simp
  map_add' a b := by
    simp only [QuadAlg.add_fst, QuadAlg.add_snd, map_add]
    ring
  commutes' c := by simp

@[simp] lemma toQuad_ofQuad (f : Polynomial k) (z : QuadAlg f) :
    toQuad f (ofQuad f z) = z := by
  simp only [ofQuad, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    map_add, map_mul, toQuad_aeval_coordX, toQuad_coordY]
  exact QuadAlg.ext (by simp) (by simp)

@[simp] lemma ofQuad_toQuad (f : Polynomial k) (g : HyperellipticCoordRing f) :
    ofQuad f (toQuad f g) = g := by
  refine Quotient.inductionOn g fun p => ?_
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h1 : Quotient.mk _ (MvPolynomial.C a) = algebraMap k (HyperellipticCoordRing f) a := rfl
    rw [h1, AlgHom.commutes, AlgHom.commutes]
  | add p q ihp ihq =>
    change ofQuad f (toQuad f (Ideal.Quotient.mk _ (p + q))) = Ideal.Quotient.mk _ (p + q)
    rw [map_add, map_add, map_add]
    exact congrArg₂ (· + ·) ihp ihq
  | mul_X p i ihp =>
    change ofQuad f (toQuad f (Ideal.Quotient.mk _ (p * MvPolynomial.X i))) =
      Ideal.Quotient.mk _ (p * MvPolynomial.X i)
    rw [map_mul, map_mul, map_mul]
    refine congrArg₂ (· * ·) ihp ?_
    fin_cases i
    · change ofQuad f (toQuad f (coordX f)) = coordX f
      simp [ofQuad]
    · change ofQuad f (toQuad f (coordY f)) = coordY f
      simp [ofQuad]

def equivQuad (f : Polynomial k) : HyperellipticCoordRing f ≃ₐ[k] QuadAlg f :=
  AlgEquiv.ofAlgHom (toQuad f) (ofQuad f)
    (AlgHom.ext (toQuad_ofQuad f)) (AlgHom.ext (ofQuad_toQuad f))

lemma toQuad_injective (f : Polynomial k) : Function.Injective (toQuad f) :=
  (equivQuad f).injective

lemma mem_degBound_iff (f : Polynomial k) (m : ℕ) (g : HyperellipticCoordRing f) :
    g ∈ degBound f m ↔
      (toQuad f g).fst.natDegree ≤ m ∧
      (m < 3 → (toQuad f g).snd = 0) ∧
      (3 ≤ m → (toQuad f g).snd.natDegree ≤ m - 3) := by
  constructor
  · rintro ⟨P, Q, rfl, hP, hQ0, hQ⟩
    have hq : toQuad f (Polynomial.aeval (coordX f) P + Polynomial.aeval (coordX f) Q * coordY f) =
        ⟨P, Q⟩ := by
      simpa [ofQuad] using toQuad_ofQuad f ⟨P, Q⟩
    rw [hq]
    exact ⟨hP, hQ0, hQ⟩
  · rintro ⟨hP, hQ0, hQ⟩
    refine ⟨(toQuad f g).fst, (toQuad f g).snd, ?_, hP, hQ0, hQ⟩
    exact (ofQuad_toQuad f g).symm

lemma degBound_mul {f : Polynomial k} (hf : f.natDegree = 6) {m₁ m₂ : ℕ}
    {g₁ g₂ : HyperellipticCoordRing f} (h₁ : g₁ ∈ degBound f m₁) (h₂ : g₂ ∈ degBound f m₂) :
    g₁ * g₂ ∈ degBound f (m₁ + m₂) := by
  rw [mem_degBound_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨hP₁, hQ₁0, hQ₁⟩
  rcases h₂ with ⟨hP₂, hQ₂0, hQ₂⟩
  rw [map_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [QuadAlg.mul_fst]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · exact le_trans Polynomial.natDegree_mul_le (add_le_add hP₁ hP₂)
    · by_cases h1 : (toQuad f g₁).snd = 0
      · simp [h1]
      · by_cases h2 : (toQuad f g₂).snd = 0
        · simp [h2]
        · have hm₁ : 3 ≤ m₁ := by by_contra hm; exact h1 (hQ₁0 (by omega))
          have hm₂ : 3 ≤ m₂ := by by_contra hm; exact h2 (hQ₂0 (by omega))
          have hd1 := Polynomial.natDegree_mul_le (p := f)
            (q := (toQuad f g₁).snd * (toQuad f g₂).snd)
          have hd2 := Polynomial.natDegree_mul_le (p := (toQuad f g₁).snd) (q := (toQuad f g₂).snd)
          have hq1 := hQ₁ hm₁
          have hq2 := hQ₂ hm₂
          omega
  · intro hm
    rw [QuadAlg.mul_snd]
    have hq1 := hQ₁0 (by omega)
    have hq2 := hQ₂0 (by omega)
    simp [hq1, hq2]
  · intro hm
    rw [QuadAlg.mul_snd]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · by_cases h2 : (toQuad f g₂).snd = 0
      · simp [h2]
      · have hm₂ : 3 ≤ m₂ := by by_contra hc; exact h2 (hQ₂0 (by omega))
        have hd := Polynomial.natDegree_mul_le (p := (toQuad f g₁).fst) (q := (toQuad f g₂).snd)
        have hq2 := hQ₂ hm₂
        omega
    · by_cases h1 : (toQuad f g₁).snd = 0
      · simp [h1]
      · have hm₁ : 3 ≤ m₁ := by by_contra hc; exact h1 (hQ₁0 (by omega))
        have hd := Polynomial.natDegree_mul_le (p := (toQuad f g₁).snd) (q := (toQuad f g₂).fst)
        have hq1 := hQ₁ hm₁
        omega

lemma poly_eq_of_monic_deg6 {f : Polynomial k} (hm : f.Monic) (hd : f.natDegree = 6) :
    f = Polynomial.X ^ 6 +
      Polynomial.C (f.coeff 5) * Polynomial.X ^ 5 +
      Polynomial.C (f.coeff 4) * Polynomial.X ^ 4 +
      Polynomial.C (f.coeff 3) * Polynomial.X ^ 3 +
      Polynomial.C (f.coeff 2) * Polynomial.X ^ 2 +
      Polynomial.C (f.coeff 1) * Polynomial.X +
      Polynomial.C (f.coeff 0) := by
  ext n
  have h6 : f.coeff 6 = 1 := by rw [← hd]; exact hm.leadingCoeff
  match n with
  | 0 => simp [Polynomial.coeff_X_pow]
  | 1 => simp [Polynomial.coeff_X_pow]
  | 2 => simp [Polynomial.coeff_X_pow]
  | 3 => simp [Polynomial.coeff_X_pow]
  | 4 => simp [Polynomial.coeff_X_pow]
  | 5 => simp [Polynomial.coeff_X_pow]
  | 6 => simp [Polynomial.coeff_X_pow, h6]
  | n + 7 =>
    have h0 : f.coeff (n + 7) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [Polynomial.coeff_X_pow, h0]

end QuadAlgSection

section Case1Section

variable {k : Type*} [Field k]

lemma case1Map_cubic {f : Polynomial k} (hm : f.Monic) (hd : f.natDegree = 6) :
    case1Map f (case1Cubic f) = Polynomial.C (coordY f ^ 2) * Polynomial.X ^ 3 := by
  rw [coordY_sq f]
  have hf := poly_eq_of_monic_deg6 hm hd
  have haev : Polynomial.aeval (coordX f) f =
      coordX f ^ 6 +
      algebraMap k _ (f.coeff 5) * coordX f ^ 5 +
      algebraMap k _ (f.coeff 4) * coordX f ^ 4 +
      algebraMap k _ (f.coeff 3) * coordX f ^ 3 +
      algebraMap k _ (f.coeff 2) * coordX f ^ 2 +
      algebraMap k _ (f.coeff 1) * coordX f +
      algebraMap k _ (f.coeff 0) := by
    have h := congrArg (Polynomial.aeval (coordX f)) hf
    simpa [map_add, map_mul, map_pow] using h
  rw [haev]
  have hC : ∀ c : k, case1Map f (MvPolynomial.C c) =
      Polynomial.C (algebraMap k (HyperellipticCoordRing f) c) := fun c => by
    simp [case1Map]
  have h0 : case1Map f (MvPolynomial.X 0) = Polynomial.X := by simp [case1Map]
  have h1 : case1Map f (MvPolynomial.X 1) = Polynomial.C (coordX f) * Polynomial.X := by simp [case1Map]
  have h2 : case1Map f (MvPolynomial.X 2) = Polynomial.C (coordX f ^ 2) * Polynomial.X := by simp [case1Map]
  unfold case1Cubic
  simp only [map_add, map_mul, map_pow, hC, h0, h1, h2, Polynomial.C_add, Polynomial.C_mul,
    Polynomial.C_pow]
  ring

lemma case1Ideal_le_ker {f : Polynomial k} (hm : f.Monic) (hd : f.natDegree = 6) :
    case1Ideal f ≤ RingHom.ker (case1Map f).toRingHom := by
  rw [case1Ideal, Ideal.span_le]
  intro g hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  change case1Map f g = 0
  have hcub := case1Map_cubic hm hd
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [case1Map, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val,
      Polynomial.C_mul, Polynomial.C_pow]
    ring
  · simp only [case1Map, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val,
      Polynomial.C_mul, Polynomial.C_pow]
    ring
  · simp only [case1Map, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val,
      Polynomial.C_mul, Polynomial.C_pow]
    ring
  · rw [map_sub, map_pow, map_mul, hcub]
    simp only [case1Map, MvPolynomial.aeval_X, Matrix.cons_val, Polynomial.C_mul, Polynomial.C_pow]
    ring
  · rw [map_sub, map_mul, map_mul, hcub]
    simp only [case1Map, MvPolynomial.aeval_X, Matrix.cons_val, Polynomial.C_mul, Polynomial.C_pow]
    ring
  · rw [map_sub, map_pow, map_mul, hcub]
    simp only [case1Map, MvPolynomial.aeval_X, Matrix.cons_val, Polynomial.C_mul, Polynomial.C_pow]
    ring

def IsCanon1 (d : Fin 5 →₀ ℕ) : Prop :=
  d 3 + d 4 ≤ 1 ∧ (d 3 = 1 → d 1 = 0 ∧ d 2 = 0) ∧ d 1 ≤ 1

def wt1 (d : Fin 5 →₀ ℕ) : ℕ :=
  d 0 + d 1 + d 2 + 2 * (d 3 + d 4)

lemma mem_case1Ideal_gen1 (f : Polynomial k) :
    (MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 5) k) ∈
      case1Ideal f := Ideal.subset_span (by simp)

lemma mem_case1Ideal_gen2 (f : Polynomial k) :
    (MvPolynomial.X 1 * MvPolynomial.X 3 - MvPolynomial.X 0 * MvPolynomial.X 4 :
      MvPolynomial (Fin 5) k) ∈ case1Ideal f := Ideal.subset_span (by simp)

lemma mem_case1Ideal_gen3 (f : Polynomial k) :
    (MvPolynomial.X 2 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 4 :
      MvPolynomial (Fin 5) k) ∈ case1Ideal f := Ideal.subset_span (by simp)

lemma mem_case1Ideal_gen4 (f : Polynomial k) :
    (MvPolynomial.X 3 ^ 2 - MvPolynomial.X 0 * case1Cubic f : MvPolynomial (Fin 5) k) ∈
      case1Ideal f := Ideal.subset_span (by simp)

lemma mem_case1Ideal_gen5 (f : Polynomial k) :
    (MvPolynomial.X 3 * MvPolynomial.X 4 - MvPolynomial.X 1 * case1Cubic f :
      MvPolynomial (Fin 5) k) ∈ case1Ideal f := Ideal.subset_span (by simp)

lemma mem_case1Ideal_gen6 (f : Polynomial k) :
    (MvPolynomial.X 4 ^ 2 - MvPolynomial.X 2 * case1Cubic f : MvPolynomial (Fin 5) k) ∈
      case1Ideal f := Ideal.subset_span (by simp)

lemma mv_support_C {σ : Type*} (c : k) {e : σ →₀ ℕ} (he : e ∈ (MvPolynomial.C c).support) :
    e = 0 := by
  rw [MvPolynomial.C_apply] at he
  exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)

lemma mv_support_X {σ : Type*} (i : σ) {e : σ →₀ ℕ}
    (he : e ∈ (MvPolynomial.X i : MvPolynomial σ k).support) : e = Finsupp.single i 1 := by
  rw [MvPolynomial.X] at he
  exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)

lemma case1Cubic_ab_zero (f : Polynomial k) :
    ∀ e ∈ (case1Cubic f).support, e 3 = 0 ∧ e 4 = 0 := by
  have h1 : ∀ (a b : MvPolynomial (Fin 5) k),
      (∀ e ∈ a.support, e 3 = 0 ∧ e 4 = 0) → (∀ e ∈ b.support, e 3 = 0 ∧ e 4 = 0) →
      ∀ e ∈ (a + b).support, e 3 = 0 ∧ e 4 = 0 := fun a b ha hb e he => by
    rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h | h
    · exact ha e h
    · exact hb e h
  have hm : ∀ (a b : MvPolynomial (Fin 5) k),
      (∀ e ∈ a.support, e 3 = 0 ∧ e 4 = 0) → (∀ e ∈ b.support, e 3 = 0 ∧ e 4 = 0) →
      ∀ e ∈ (a * b).support, e 3 = 0 ∧ e 4 = 0 := fun a b ha hb e he => by
    obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul a b he)
    simp [(ha e₁ he₁).1, (hb e₂ he₂).1, (ha e₁ he₁).2, (hb e₂ he₂).2]
  have hC : ∀ c : k, ∀ e ∈ (MvPolynomial.C c : MvPolynomial (Fin 5) k).support,
      e 3 = 0 ∧ e 4 = 0 := fun c e he => by
    rw [mv_support_C c he]; simp
  have hX : ∀ i : Fin 5, i ≠ 3 → i ≠ 4 →
      ∀ e ∈ (MvPolynomial.X i : MvPolynomial (Fin 5) k).support, e 3 = 0 ∧ e 4 = 0 :=
    fun i h3 h4 e he => by
      rw [mv_support_X i he]
      simp [Finsupp.single_apply, h3, h4]
  have hP : ∀ (a : MvPolynomial (Fin 5) k) (n : ℕ),
      (∀ e ∈ a.support, e 3 = 0 ∧ e 4 = 0) →
      ∀ e ∈ (a ^ n).support, e 3 = 0 ∧ e 4 = 0 := by
    intro a n ha
    induction n with
    | zero =>
      intro e he
      have h1c : (a ^ 0 : MvPolynomial (Fin 5) k) = MvPolynomial.C 1 := by simp
      rw [h1c] at he
      rw [mv_support_C 1 he]; simp
    | succ m ih =>
      rw [pow_succ]
      exact hm _ _ ih ha
  have h0 := hX 0 (by decide) (by decide)
  have h1x := hX 1 (by decide) (by decide)
  have h2 := hX 2 (by decide) (by decide)
  unfold case1Cubic
  apply h1
  · apply h1
    · apply h1
      · apply h1
        · apply h1
          · apply h1
            · exact hP _ 3 h2
            · exact hm _ _ (hm _ _ (hC _) h1x) (hP _ 2 h2)
          · exact hm _ _ (hm _ _ (hC _) h0) (hP _ 2 h2)
        · exact hm _ _ (hm _ _ (hm _ _ (hC _) h0) h1x) h2
      · exact hm _ _ (hm _ _ (hC _) (hP _ 2 h0)) h2
    · exact hm _ _ (hm _ _ (hC _) (hP _ 2 h0)) h1x
  · exact hm _ _ (hC _) (hP _ 3 h0)

lemma reduce_ab_le_one (f : Polynomial k) :
    ∀ n : ℕ, ∀ d : Fin 5 →₀ ℕ, d 3 + d 4 ≤ n →
      ∃ q : MvPolynomial (Fin 5) k,
        MvPolynomial.monomial d (1 : k) - q ∈ case1Ideal f ∧
        ∀ e ∈ q.support, e 3 + e 4 ≤ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro d hdn
    by_cases hle : d 3 + d 4 ≤ 1
    · exact ⟨MvPolynomial.monomial d 1, by simp, fun e he => by
        have := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)
        rwa [this]⟩
    · have reduce_mul : ∀ (d' : Fin 5 →₀ ℕ) (r : MvPolynomial (Fin 5) k),
          (∀ e ∈ r.support, e 3 = 0 ∧ e 4 = 0) →
          d' 3 + d' 4 < n →
          ∃ q : MvPolynomial (Fin 5) k,
            MvPolynomial.monomial d' (1 : k) * r - q ∈ case1Ideal f ∧
            ∀ e ∈ q.support, e 3 + e 4 ≤ 1 := by
        intro d' r hr hd'
        have hstep : ∀ e ∈ r.support,
            ∃ q : MvPolynomial (Fin 5) k,
              MvPolynomial.monomial (d' + e) (1 : k) - q ∈ case1Ideal f ∧
              ∀ e' ∈ q.support, e' 3 + e' 4 ≤ 1 := by
          intro e he
          have he34 := hr e he
          exact ih (d' 3 + d' 4) hd' (d' + e) (by simp [he34.1, he34.2])
        choose qf hqf_mem hqf_supp using hstep
        refine ⟨∑ e ∈ r.support.attach, MvPolynomial.C (r.coeff e.1) * qf e.1 e.2, ?_, ?_⟩
        · have hr_eq : r = ∑ e ∈ r.support.attach, MvPolynomial.monomial e.1 (r.coeff e.1) := by
            conv_lhs => rw [r.as_sum]
            rw [← Finset.sum_attach]
          have hmul : MvPolynomial.monomial d' (1 : k) * r =
              ∑ e ∈ r.support.attach, MvPolynomial.C (r.coeff e.1) * MvPolynomial.monomial (d' + e.1) 1 := by
            conv_lhs => rw [hr_eq]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [MvPolynomial.monomial_mul, one_mul, MvPolynomial.C_mul_monomial, mul_one]
          rw [hmul, ← Finset.sum_sub_distrib]
          apply Ideal.sum_mem
          intro e _
          rw [← mul_sub]
          exact Ideal.mul_mem_left _ _ (hqf_mem e.1 e.2)
        · intro e he
          have hmem := MvPolynomial.support_sum he
          obtain ⟨⟨u, hu⟩, _, heu⟩ := Finset.mem_biUnion.mp hmem
          obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ heu)
          rw [mv_support_C _ ha]
          simpa using hqf_supp u hu b hb
      have hXcub : ∀ i : Fin 5, i ≠ 3 → i ≠ 4 →
          ∀ e ∈ (MvPolynomial.X i * case1Cubic f).support, e 3 = 0 ∧ e 4 = 0 := by
        intro i hi3 hi4 e he
        obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ he)
        rw [mv_support_X i ha]
        have hb' := case1Cubic_ab_zero f b hb
        simp [Finsupp.single_apply, hi3, hi4, hb'.1, hb'.2]
      by_cases h3 : 2 ≤ d 3
      · let d' := d - Finsupp.single 3 2
        have hd_eq : d = d' + Finsupp.single 3 2 := by
          ext i
          fin_cases i <;> simp [d', Finsupp.single_apply] <;> omega
        have hmon : MvPolynomial.monomial d (1 : k) =
            MvPolynomial.monomial d' 1 * MvPolynomial.X 3 ^ 2 := by
          rw [hd_eq, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
        have hd' : d' 3 + d' 4 < n := by
          simp [d', Finsupp.single_apply]; omega
        obtain ⟨q, hq_mem, hq_supp⟩ := reduce_mul d' (MvPolynomial.X 0 * case1Cubic f)
          (hXcub 0 (by decide) (by decide)) hd'
        refine ⟨q, ?_, hq_supp⟩
        have hdiff : MvPolynomial.monomial d (1 : k) - q =
            MvPolynomial.monomial d' 1 * (MvPolynomial.X 3 ^ 2 - MvPolynomial.X 0 * case1Cubic f) +
            (MvPolynomial.monomial d' 1 * (MvPolynomial.X 0 * case1Cubic f) - q) := by
          rw [hmon]; ring
        rw [hdiff]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (mem_case1Ideal_gen4 f)) hq_mem
      · by_cases h4 : 2 ≤ d 4
        · let d' := d - Finsupp.single 4 2
          have hd_eq : d = d' + Finsupp.single 4 2 := by
            ext i
            fin_cases i <;> simp [d', Finsupp.single_apply] <;> omega
          have hmon : MvPolynomial.monomial d (1 : k) =
              MvPolynomial.monomial d' 1 * MvPolynomial.X 4 ^ 2 := by
            rw [hd_eq, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
          have hd' : d' 3 + d' 4 < n := by
            simp [d', Finsupp.single_apply]; omega
          obtain ⟨q, hq_mem, hq_supp⟩ := reduce_mul d' (MvPolynomial.X 2 * case1Cubic f)
            (hXcub 2 (by decide) (by decide)) hd'
          refine ⟨q, ?_, hq_supp⟩
          have hdiff : MvPolynomial.monomial d (1 : k) - q =
              MvPolynomial.monomial d' 1 * (MvPolynomial.X 4 ^ 2 - MvPolynomial.X 2 * case1Cubic f) +
              (MvPolynomial.monomial d' 1 * (MvPolynomial.X 2 * case1Cubic f) - q) := by
            rw [hmon]; ring
          rw [hdiff]
          exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (mem_case1Ideal_gen6 f)) hq_mem
        · have h31 : d 3 = 1 := by omega
          have h41 : d 4 = 1 := by omega
          let d' := d - Finsupp.single 3 1 - Finsupp.single 4 1
          have hd_eq : d = d' + (Finsupp.single 3 1 + Finsupp.single 4 1) := by
            ext i
            fin_cases i <;> simp [d', Finsupp.single_apply] <;> omega
          have hmon : MvPolynomial.monomial d (1 : k) =
              MvPolynomial.monomial d' 1 * (MvPolynomial.X 3 * MvPolynomial.X 4) := by
            rw [hd_eq, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
              MvPolynomial.monomial_mul, one_mul]
          have hd' : d' 3 + d' 4 < n := by
            simp [d', Finsupp.single_apply]; omega
          obtain ⟨q, hq_mem, hq_supp⟩ := reduce_mul d' (MvPolynomial.X 1 * case1Cubic f)
            (hXcub 1 (by decide) (by decide)) hd'
          refine ⟨q, ?_, hq_supp⟩
          have hdiff : MvPolynomial.monomial d (1 : k) - q =
              MvPolynomial.monomial d' 1 * (MvPolynomial.X 3 * MvPolynomial.X 4 - MvPolynomial.X 1 * case1Cubic f) +
              (MvPolynomial.monomial d' 1 * (MvPolynomial.X 1 * case1Cubic f) - q) := by
            rw [hmon]; ring
          rw [hdiff]
          exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (mem_case1Ideal_gen5 f)) hq_mem

lemma reduce_monomial_canon1 (f : Polynomial k) (d : Fin 5 →₀ ℕ) (hd : d 3 + d 4 ≤ 1) :
    ∃ e : Fin 5 →₀ ℕ, IsCanon1 e ∧
      MvPolynomial.monomial d (1 : k) - MvPolynomial.monomial e 1 ∈ case1Ideal f := by
  have step_a : ∃ d1 : Fin 5 →₀ ℕ,
      d1 3 + d1 4 ≤ 1 ∧ (d1 3 = 1 → d1 1 = 0 ∧ d1 2 = 0) ∧
      MvPolynomial.monomial d (1 : k) - MvPolynomial.monomial d1 1 ∈ case1Ideal f := by
    by_cases h3 : d 3 = 1
    · by_cases h1 : 1 ≤ d 1
      · let d' := d - Finsupp.single 1 1 - Finsupp.single 3 1
        let d1 := d' + Finsupp.single 0 1 + Finsupp.single 4 1
        refine ⟨d1, ?_, ?_, ?_⟩
        · simp [d1, d', Finsupp.single_apply]; omega
        · intro hc; simp [d1, d', Finsupp.single_apply] at hc; omega
        · have hL : d = d' + (Finsupp.single 1 1 + Finsupp.single 3 1) := by
            ext i; fin_cases i <;> simp [d', Finsupp.single_apply] <;> omega
          have hR : d1 = d' + (Finsupp.single 0 1 + Finsupp.single 4 1) := by
            ext i; simp [d1]; omega
          have hEq : MvPolynomial.monomial d (1 : k) - MvPolynomial.monomial d1 1 =
              MvPolynomial.monomial d' 1 *
                (MvPolynomial.X 1 * MvPolynomial.X 3 - MvPolynomial.X 0 * MvPolynomial.X 4) := by
            rw [hL, hR, mul_sub]
            simp only [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
          rw [hEq]
          exact Ideal.mul_mem_left _ _ (mem_case1Ideal_gen2 f)
      · by_cases h2 : 1 ≤ d 2
        · let d' := d - Finsupp.single 2 1 - Finsupp.single 3 1
          let d1 := d' + Finsupp.single 1 1 + Finsupp.single 4 1
          refine ⟨d1, ?_, ?_, ?_⟩
          · simp [d1, d', Finsupp.single_apply]; omega
          · intro hc; simp [d1, d', Finsupp.single_apply] at hc; omega
          · have hL : d = d' + (Finsupp.single 2 1 + Finsupp.single 3 1) := by
              ext i; fin_cases i <;> simp [d', Finsupp.single_apply] <;> omega
            have hR : d1 = d' + (Finsupp.single 1 1 + Finsupp.single 4 1) := by
              ext i; simp [d1]; omega
            have hEq : MvPolynomial.monomial d (1 : k) - MvPolynomial.monomial d1 1 =
                MvPolynomial.monomial d' 1 *
                  (MvPolynomial.X 2 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 4) := by
              rw [hL, hR, mul_sub]
              simp only [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
            rw [hEq]
            exact Ideal.mul_mem_left _ _ (mem_case1Ideal_gen3 f)
        · exact ⟨d, hd, fun _ => ⟨by omega, by omega⟩, by simp⟩
    · exact ⟨d, hd, fun hc => absurd hc h3, by simp⟩
  obtain ⟨d1, hd1_ab, hd1_a, hd1_mem⟩ := step_a
  have step_v : ∀ m : ℕ, ∀ u : Fin 5 →₀ ℕ,
      u 1 ≤ m → u 3 + u 4 ≤ 1 → (u 3 = 1 → u 1 = 0 ∧ u 2 = 0) →
      ∃ e : Fin 5 →₀ ℕ, IsCanon1 e ∧
        MvPolynomial.monomial u (1 : k) - MvPolynomial.monomial e 1 ∈ case1Ideal f := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro u hu1 huab hua
      by_cases hle : u 1 ≤ 1
      · exact ⟨u, ⟨huab, hua, hle⟩, by simp⟩
      · have hu3 : u 3 = 0 := by by_contra h; have := hua (by omega); omega
        let u' := u - Finsupp.single 1 2
        let u2 := u' + Finsupp.single 0 1 + Finsupp.single 2 1
        have hu2_1 : u2 1 < m := by
          simp [u2, u', Finsupp.single_apply]; omega
        have hu2_ab : u2 3 + u2 4 ≤ 1 := by
          simp [u2, u', Finsupp.single_apply]; omega
        have hu2_a : u2 3 = 1 → u2 1 = 0 ∧ u2 2 = 0 := by
          intro hc; simp [u2, u', Finsupp.single_apply] at hc; omega
        obtain ⟨e, he_can, he_mem⟩ := ih (u2 1) hu2_1 u2 le_rfl hu2_ab hu2_a
        refine ⟨e, he_can, ?_⟩
        have hL : u = u' + Finsupp.single 1 2 := by
          ext i; fin_cases i <;> simp [u', Finsupp.single_apply] <;> omega
        have hR : u2 = u' + (Finsupp.single 0 1 + Finsupp.single 2 1) := by
          ext i; simp [u2]; omega
        have hstep : MvPolynomial.monomial u (1 : k) - MvPolynomial.monomial u2 1 ∈ case1Ideal f := by
          have hEq : MvPolynomial.monomial u (1 : k) - MvPolynomial.monomial u2 1 =
              -(MvPolynomial.monomial u' 1 *
                (MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2)) := by
            have hX02 : (MvPolynomial.X 0 * MvPolynomial.X 2 : MvPolynomial (Fin 5) k) =
                MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 2 1) 1 := by
              rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
            have hX12 : (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 5) k) =
                MvPolynomial.monomial (Finsupp.single 1 2) 1 :=
              MvPolynomial.X_pow_eq_monomial
            rw [hX02, hX12, mul_sub, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul,
              one_mul, ← hL, ← hR]
            ring
          rw [hEq]
          exact Submodule.neg_mem _ (Ideal.mul_mem_left _ _ (mem_case1Ideal_gen1 f))
        have htot : MvPolynomial.monomial u (1 : k) - MvPolynomial.monomial e 1 =
            (MvPolynomial.monomial u 1 - MvPolynomial.monomial u2 1) +
            (MvPolynomial.monomial u2 1 - MvPolynomial.monomial e 1) := by ring
        rw [htot]
        exact Ideal.add_mem _ hstep he_mem
  obtain ⟨e, he_can, he_mem⟩ := step_v (d1 1) d1 le_rfl hd1_ab hd1_a
  refine ⟨e, he_can, ?_⟩
  have htot : MvPolynomial.monomial d (1 : k) - MvPolynomial.monomial e 1 =
      (MvPolynomial.monomial d 1 - MvPolynomial.monomial d1 1) +
      (MvPolynomial.monomial d1 1 - MvPolynomial.monomial e 1) := by ring
  rw [htot]
  exact Ideal.add_mem _ hd1_mem he_mem

lemma exists_canon1_equiv (f : Polynomial k) (p : MvPolynomial (Fin 5) k) :
    ∃ q : MvPolynomial (Fin 5) k,
      p - q ∈ case1Ideal f ∧ ∀ e ∈ q.support, IsCanon1 e := by
  have hmon : ∀ d : Fin 5 →₀ ℕ, ∃ q : MvPolynomial (Fin 5) k,
      MvPolynomial.monomial d (1 : k) - q ∈ case1Ideal f ∧ ∀ e ∈ q.support, IsCanon1 e := by
    intro d
    obtain ⟨q1, hq1_mem, hq1_ab⟩ := reduce_ab_le_one f (d 3 + d 4) d le_rfl
    have hstep : ∀ u ∈ q1.support, ∃ e : Fin 5 →₀ ℕ, IsCanon1 e ∧
        MvPolynomial.monomial u (1 : k) - MvPolynomial.monomial e 1 ∈ case1Ideal f :=
      fun u hu => reduce_monomial_canon1 f u (hq1_ab u hu)
    choose ef hef_can hef_mem using hstep
    let q2 := ∑ u ∈ q1.support.attach,
      MvPolynomial.C (q1.coeff u.1) * MvPolynomial.monomial (ef u.1 u.2) 1
    refine ⟨q2, ?_, ?_⟩
    · have hq1_eq : q1 = ∑ u ∈ q1.support.attach,
          MvPolynomial.C (q1.coeff u.1) * MvPolynomial.monomial u.1 1 := by
        conv_lhs => rw [q1.as_sum]
        rw [← Finset.sum_attach]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [MvPolynomial.C_mul_monomial, mul_one]
      have hsub : q1 - q2 ∈ case1Ideal f := by
        rw [hq1_eq]
        dsimp only [q2]
        rw [← Finset.sum_sub_distrib]
        apply Ideal.sum_mem
        intro u _
        rw [← mul_sub]
        exact Ideal.mul_mem_left _ _ (hef_mem u.1 u.2)
      have htot : MvPolynomial.monomial d (1 : k) - q2 =
          (MvPolynomial.monomial d 1 - q1) + (q1 - q2) := by ring
      rw [htot]
      exact Ideal.add_mem _ hq1_mem hsub
    · intro e he
      obtain ⟨⟨u, hu⟩, _, heu⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum he)
      rw [MvPolynomial.C_mul_monomial, mul_one] at heu
      have heq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset heu)
      rw [heq]
      exact hef_can u hu
  choose qf hqf_mem hqf_can using hmon
  refine ⟨∑ d ∈ p.support, MvPolynomial.C (p.coeff d) * qf d, ?_, ?_⟩
  · have hEq : p - ∑ d ∈ p.support, MvPolynomial.C (p.coeff d) * qf d =
        ∑ d ∈ p.support, MvPolynomial.C (p.coeff d) * (MvPolynomial.monomial d 1 - qf d) := by
      conv_lhs => arg 1; rw [p.as_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [mul_sub, MvPolynomial.C_mul_monomial, mul_one]
    rw [hEq]
    apply Ideal.sum_mem
    intro d _
    exact Ideal.mul_mem_left _ _ (hqf_mem d)
  · intro e he
    obtain ⟨d, _, hed⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum he)
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hed)
    rw [mv_support_C _ ha]
    simpa using hqf_can d b hb

lemma case1Map_monomial (f : Polynomial k) (d : Fin 5 →₀ ℕ) :
    case1Map f (MvPolynomial.monomial d (1 : k)) =
      Polynomial.C (coordX f ^ (d 1 + 2 * d 2 + d 4) * coordY f ^ (d 3 + d 4)) *
        Polynomial.X ^ wt1 d := by
  have hprod : MvPolynomial.monomial d (1 : k) =
      MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 * MvPolynomial.X 2 ^ d 2 *
      MvPolynomial.X 3 ^ d 3 * MvPolynomial.X 4 ^ d 4 := by
    simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
    refine congrArg (fun u => MvPolynomial.monomial u (1 : k)) ?_
    ext i
    fin_cases i <;> simp
  rw [hprod]
  have h0 : case1Map f (MvPolynomial.X 0) = Polynomial.X := by simp [case1Map]
  have h1 : case1Map f (MvPolynomial.X 1) = Polynomial.C (coordX f) * Polynomial.X := by simp [case1Map]
  have h2 : case1Map f (MvPolynomial.X 2) = Polynomial.C (coordX f ^ 2) * Polynomial.X := by simp [case1Map]
  have h3 : case1Map f (MvPolynomial.X 3) = Polynomial.C (coordY f) * Polynomial.X ^ 2 := by simp [case1Map]
  have h4 : case1Map f (MvPolynomial.X 4) = Polynomial.C (coordX f * coordY f) * Polynomial.X ^ 2 := by simp [case1Map]
  simp only [map_mul, map_pow, h0, h1, h2, h3, h4, mul_pow, Polynomial.C_mul, Polynomial.C_pow]
  rw [show wt1 d = d 0 + d 1 + d 2 + 2 * d 3 + 2 * d 4 by unfold wt1; omega]
  rw [show d 1 + 2 * d 2 + d 4 = d 1 + 2 * d 2 + d 4 from rfl]
  simp only [pow_add, pow_mul, Polynomial.C_mul, Polynomial.C_pow]
  ring

lemma toQuad_case1Map_canon (f : Polynomial k) {e : Fin 5 →₀ ℕ} (he : IsCanon1 e) :
    (e 3 = 0 ∧ e 4 = 0 →
      toQuad f (coordX f ^ (e 1 + 2 * e 2 + e 4) * coordY f ^ (e 3 + e 4)) =
        ⟨Polynomial.X ^ (e 1 + 2 * e 2), 0⟩) ∧
    (e 3 + e 4 = 1 →
      toQuad f (coordX f ^ (e 1 + 2 * e 2 + e 4) * coordY f ^ (e 3 + e 4)) =
        ⟨0, Polynomial.X ^ (e 1 + 2 * e 2 + e 4)⟩) := by
  constructor
  · rintro ⟨h3, h4⟩
    rw [h3, h4, add_zero, add_zero, pow_zero, mul_one]
    exact toQuad_coordX_pow f _
  · intro h34
    rw [h34, pow_one, map_mul, toQuad_coordX_pow, toQuad_coordY]
    exact QuadAlg.ext (by simp) (by simp)

lemma canon1_inj_fst {e₁ e₂ : Fin 5 →₀ ℕ} (h₁ : IsCanon1 e₁) (h₂ : IsCanon1 e₂)
    (hy₁ : e₁ 3 + e₁ 4 = 0) (hy₂ : e₂ 3 + e₂ 4 = 0)
    (hw : wt1 e₁ = wt1 e₂) (hd : e₁ 1 + 2 * e₁ 2 = e₂ 1 + 2 * e₂ 2) : e₁ = e₂ := by
  rcases h₁ with ⟨_, _, hv1⟩
  rcases h₂ with ⟨_, _, hv2⟩
  unfold wt1 at hw
  ext i
  fin_cases i
  · change e₁ 0 = e₂ 0; omega
  · change e₁ 1 = e₂ 1; omega
  · change e₁ 2 = e₂ 2; omega
  · change e₁ 3 = e₂ 3; omega
  · change e₁ 4 = e₂ 4; omega

lemma canon1_inj_snd {e₁ e₂ : Fin 5 →₀ ℕ} (h₁ : IsCanon1 e₁) (h₂ : IsCanon1 e₂)
    (hy₁ : e₁ 3 + e₁ 4 = 1) (hy₂ : e₂ 3 + e₂ 4 = 1)
    (hw : wt1 e₁ = wt1 e₂) (hd : e₁ 1 + 2 * e₁ 2 + e₁ 4 = e₂ 1 + 2 * e₂ 2 + e₂ 4) : e₁ = e₂ := by
  rcases h₁ with ⟨_, ha1, hv1⟩
  rcases h₂ with ⟨_, ha2, hv2⟩
  unfold wt1 at hw
  have h34_1 : (e₁ 3 = 1 ∧ e₁ 4 = 0 ∧ e₁ 1 = 0 ∧ e₁ 2 = 0) ∨ (e₁ 3 = 0 ∧ e₁ 4 = 1) := by
    by_cases h : e₁ 3 = 1
    · exact Or.inl ⟨h, by omega, (ha1 h).1, (ha1 h).2⟩
    · exact Or.inr ⟨by omega, by omega⟩
  have h34_2 : (e₂ 3 = 1 ∧ e₂ 4 = 0 ∧ e₂ 1 = 0 ∧ e₂ 2 = 0) ∨ (e₂ 3 = 0 ∧ e₂ 4 = 1) := by
    by_cases h : e₂ 3 = 1
    · exact Or.inl ⟨h, by omega, (ha2 h).1, (ha2 h).2⟩
    · exact Or.inr ⟨by omega, by omega⟩
  ext i
  rcases h34_1 with ⟨a1, b1, c1, d1⟩ | ⟨a1, b1⟩ <;>
  rcases h34_2 with ⟨a2, b2, c2, d2⟩ | ⟨a2, b2⟩ <;>
  fin_cases i
  all_goals first
    | (change e₁ 0 = e₂ 0; omega)
    | (change e₁ 1 = e₂ 1; omega)
    | (change e₁ 2 = e₂ 2; omega)
    | (change e₁ 3 = e₂ 3; omega)
    | (change e₁ 4 = e₂ 4; omega)

lemma case1Map_canon_inj (f : Polynomial k) {q : MvPolynomial (Fin 5) k}
    (hq : ∀ e ∈ q.support, IsCanon1 e) (hzero : case1Map f q = 0) : q = 0 := by
  by_contra hne
  obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp hne)
  have hcan0 := hq e₀ he₀
  have hcoeff_zero : toQuad f ((case1Map f q).coeff (wt1 e₀)) = 0 := by
    rw [hzero, Polynomial.coeff_zero, map_zero]
  have hsum : case1Map f q =
      ∑ e ∈ q.support, Polynomial.C (algebraMap k _ (q.coeff e) *
        (coordX f ^ (e 1 + 2 * e 2 + e 4) * coordY f ^ (e 3 + e 4))) *
        Polynomial.X ^ wt1 e := by
    conv_lhs => rw [q.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h1 : MvPolynomial.monomial e (q.coeff e) =
        MvPolynomial.C (q.coeff e) * MvPolynomial.monomial e 1 := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [h1, map_mul, case1Map_monomial]
    have hCeq : case1Map f (MvPolynomial.C (q.coeff e)) =
        Polynomial.C (algebraMap k (HyperellipticCoordRing f) (q.coeff e)) := by
      simp [case1Map, Polynomial.algebraMap_eq]
    rw [hCeq, ← mul_assoc, ← Polynomial.C_mul]
  have hq_coeff : toQuad f ((case1Map f q).coeff (wt1 e₀)) =
      ∑ e ∈ q.support, if wt1 e₀ = wt1 e then
        q.coeff e • toQuad f (coordX f ^ (e 1 + 2 * e 2 + e 4) * coordY f ^ (e 3 + e 4))
      else 0 := by
    rw [hsum, Polynomial.finsetSum_coeff, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · rw [map_mul, AlgHom.commutes, Algebra.smul_def]
    · simp
  rw [hq_coeff] at hcoeff_zero
  by_cases hy0 : e₀ 3 + e₀ 4 = 0
  · have hfst := congrArg (fun z : QuadAlg f => z.fst.coeff (e₀ 1 + 2 * e₀ 2)) hcoeff_zero
    simp only [QuadAlg.zero_fst, Polynomial.coeff_zero] at hfst
    have hsum_fst : (∑ e ∈ q.support, if wt1 e₀ = wt1 e then
        q.coeff e • toQuad f (coordX f ^ (e 1 + 2 * e 2 + e 4) * coordY f ^ (e 3 + e 4))
      else 0).fst.coeff (e₀ 1 + 2 * e₀ 2) = q.coeff e₀ := by
      rw [QuadAlg.sum_fst, Polynomial.finsetSum_coeff, Finset.sum_eq_single e₀]
      · simp only [↓reduceIte, QuadAlg.smul_fst, Polynomial.coeff_C_mul]
        rw [(toQuad_case1Map_canon f hcan0).1 ⟨by omega, by omega⟩, Polynomial.coeff_X_pow_self,
          mul_one]
      · intro e he hne'
        split_ifs with hw
        · simp only [QuadAlg.smul_fst, Polynomial.coeff_C_mul]
          have hce := hq e he
          by_cases hye : e 3 + e 4 = 0
          · rw [(toQuad_case1Map_canon f hce).1 ⟨by omega, by omega⟩, Polynomial.coeff_X_pow]
            split_ifs with hd
            · exact absurd (canon1_inj_fst hce hcan0 hye hy0 hw.symm hd.symm) hne'
            · simp
          · have hye1 : e 3 + e 4 = 1 := by have := hce.1; omega
            rw [(toQuad_case1Map_canon f hce).2 hye1]
            simp
        · simp
      · intro hnot; exact absurd he₀ hnot
    rw [hsum_fst] at hfst
    exact (MvPolynomial.mem_support_iff.mp he₀) hfst
  · have hy1 : e₀ 3 + e₀ 4 = 1 := by have := hcan0.1; omega
    have hsnd := congrArg (fun z : QuadAlg f => z.snd.coeff (e₀ 1 + 2 * e₀ 2 + e₀ 4)) hcoeff_zero
    simp only [QuadAlg.zero_snd, Polynomial.coeff_zero] at hsnd
    have hsum_snd : (∑ e ∈ q.support, if wt1 e₀ = wt1 e then
        q.coeff e • toQuad f (coordX f ^ (e 1 + 2 * e 2 + e 4) * coordY f ^ (e 3 + e 4))
      else 0).snd.coeff (e₀ 1 + 2 * e₀ 2 + e₀ 4) = q.coeff e₀ := by
      rw [QuadAlg.sum_snd, Polynomial.finsetSum_coeff, Finset.sum_eq_single e₀]
      · simp only [↓reduceIte, QuadAlg.smul_snd, Polynomial.coeff_C_mul]
        rw [(toQuad_case1Map_canon f hcan0).2 hy1, Polynomial.coeff_X_pow_self, mul_one]
      · intro e he hne'
        split_ifs with hw
        · simp only [QuadAlg.smul_snd, Polynomial.coeff_C_mul]
          have hce := hq e he
          by_cases hye : e 3 + e 4 = 1
          · rw [(toQuad_case1Map_canon f hce).2 hye, Polynomial.coeff_X_pow]
            split_ifs with hd
            · exact absurd (canon1_inj_snd hce hcan0 hye hy1 hw.symm hd.symm) hne'
            · simp
          · have hye0 : e 3 = 0 ∧ e 4 = 0 := by have := hce.1; omega
            rw [(toQuad_case1Map_canon f hce).1 hye0]
            simp
        · simp
      · intro hnot; exact absurd he₀ hnot
    rw [hsum_snd] at hsnd
    exact (MvPolynomial.mem_support_iff.mp he₀) hsnd

lemma case1_ker_eq {f : Polynomial k} (hm : f.Monic) (hd : f.natDegree = 6) :
    RingHom.ker (case1Map f).toRingHom = case1Ideal f := by
  apply le_antisymm _ (case1Ideal_le_ker hm hd)
  intro p hp
  obtain ⟨q, hpq, hq_can⟩ := exists_canon1_equiv f p
  have hqz : case1Map f q = 0 := by
    have h1 : case1Map f (p - q) = 0 := case1Ideal_le_ker hm hd hpq
    rw [map_sub] at h1
    change case1Map f p = 0 at hp
    rw [hp, zero_sub, neg_eq_zero] at h1
    exact h1
  have hq0 : q = 0 := case1Map_canon_inj f hq_can hqz
  simpa [hq0] using hpq

lemma gradedSectionCarrier_degBound_mul {f : Polynomial k} (hf : f.natDegree = 6) (c : ℕ)
    {p q : Polynomial (HyperellipticCoordRing f)}
    (hp : p ∈ gradedSectionCarrier f (fun n => degBound f (c * n)))
    (hq : q ∈ gradedSectionCarrier f (fun n => degBound f (c * n))) :
    p * q ∈ gradedSectionCarrier f (fun n => degBound f (c * n)) := by
  intro n
  rw [Polynomial.coeff_mul]
  apply Submodule.sum_mem
  intro x hx
  have hadd : x.1 + x.2 = n := by simpa using hx
  have hm := degBound_mul hf (hp x.1) (hq x.2)
  rwa [← mul_add, hadd] at hm

lemma case1Map_mem_carrier {f : Polynomial k} (hd : f.natDegree = 6) (p : MvPolynomial (Fin 5) k) :
    case1Map f p ∈ gradedSectionCarrier f (H0_2K f) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    intro n
    have hC : case1Map f (MvPolynomial.C a) =
        Polynomial.C (algebraMap k (HyperellipticCoordRing f) a) := by
      simp [case1Map, Polynomial.algebraMap_eq]
    rw [hC, Polynomial.coeff_C]
    split_ifs with h
    · rw [H0_2K, mem_degBound_iff]
      have hq : toQuad f (algebraMap k (HyperellipticCoordRing f) a) = ⟨Polynomial.C a, 0⟩ := by
        rw [AlgHom.commutes]; rfl
      rw [hq]
      exact ⟨by simp, fun _ => rfl, fun _ => by simp⟩
    · exact Submodule.zero_mem _
  | add p q ihp ihq =>
    rw [map_add]
    intro n
    rw [Polynomial.coeff_add]
    exact Submodule.add_mem _ (ihp n) (ihq n)
  | mul_X p i ihp =>
    rw [map_mul]
    apply gradedSectionCarrier_degBound_mul hd 2 ihp
    intro n
    fin_cases i
    · change ((case1Map f (MvPolynomial.X 0)).coeff n) ∈ degBound f (2 * n)
      have h0 : case1Map f (MvPolynomial.X 0) = Polynomial.X := by simp [case1Map]
      rw [h0, Polynomial.coeff_X]
      split_ifs with h
      · subst h; rw [mem_degBound_iff]; simp
      · exact Submodule.zero_mem _
    · change ((case1Map f (MvPolynomial.X 1)).coeff n) ∈ degBound f (2 * n)
      have h1 : case1Map f (MvPolynomial.X 1) = Polynomial.C (coordX f) * Polynomial.X ^ 1 := by
        simp [case1Map]
      rw [h1, Polynomial.coeff_C_mul_X_pow]
      split_ifs with h
      · subst h; rw [mem_degBound_iff, toQuad_coordX]; simp
      · exact Submodule.zero_mem _
    · change ((case1Map f (MvPolynomial.X 2)).coeff n) ∈ degBound f (2 * n)
      have h2 : case1Map f (MvPolynomial.X 2) = Polynomial.C (coordX f ^ 2) * Polynomial.X ^ 1 := by
        simp [case1Map]
      rw [h2, Polynomial.coeff_C_mul_X_pow]
      split_ifs with h
      · subst h; rw [mem_degBound_iff, toQuad_coordX_pow]; simp
      · exact Submodule.zero_mem _
    · change ((case1Map f (MvPolynomial.X 3)).coeff n) ∈ degBound f (2 * n)
      have h3 : case1Map f (MvPolynomial.X 3) = Polynomial.C (coordY f) * Polynomial.X ^ 2 := by
        simp [case1Map]
      rw [h3, Polynomial.coeff_C_mul_X_pow]
      split_ifs with h
      · subst h; rw [mem_degBound_iff, toQuad_coordY]
        exact ⟨by simp, fun hc => by omega, fun _ => by simp⟩
      · exact Submodule.zero_mem _
    · change ((case1Map f (MvPolynomial.X 4)).coeff n) ∈ degBound f (2 * n)
      have h4 : case1Map f (MvPolynomial.X 4) =
          Polynomial.C (coordX f * coordY f) * Polynomial.X ^ 2 := by
        simp [case1Map]
      rw [h4, Polynomial.coeff_C_mul_X_pow]
      split_ifs with h
      · subst h; rw [mem_degBound_iff, map_mul, toQuad_coordX, toQuad_coordY]
        exact ⟨by simp, fun hc => by omega, fun _ => by simp⟩
      · exact Submodule.zero_mem _

lemma case1_range_eq {f : Polynomial k} (hd : f.natDegree = 6) :
    Set.range (case1Map f) = gradedSectionCarrier f (H0_2K f) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p, rfl⟩
    exact case1Map_mem_carrier hd p
  · intro g hg
    have hcoeff_hit : ∀ n : ℕ, ∃ p : MvPolynomial (Fin 5) k,
        case1Map f p = Polynomial.C (g.coeff n) * Polynomial.X ^ n := by
      intro n
      have hmem := (mem_degBound_iff f (2 * n) (g.coeff n)).mp (hg n)
      rcases hmem with ⟨hP, hQ0, hQ⟩
      let P := (toQuad f (g.coeff n)).fst
      let Q := (toQuad f (g.coeff n)).snd
      have hP_hit : ∀ d ≤ 2 * n, ∃ m : MvPolynomial (Fin 5) k,
          case1Map f m = Polynomial.C (ofQuad f ⟨Polynomial.X ^ d, 0⟩) * Polynomial.X ^ n := by
        intro d hdle
        let e : Fin 5 →₀ ℕ :=
          Finsupp.single 0 (n - d / 2 - d % 2) +
          Finsupp.single 1 (d % 2) +
          Finsupp.single 2 (d / 2)
        refine ⟨MvPolynomial.monomial e 1, ?_⟩
        rw [case1Map_monomial]
        have hw : wt1 e = n := by simp [wt1, e, Finsupp.single_apply]; omega
        have hx : e 1 + 2 * e 2 + e 4 = d := by simp [e, Finsupp.single_apply]; omega
        have hy : e 3 + e 4 = 0 := by simp [e, Finsupp.single_apply]
        rw [hw, hx, hy, pow_zero, mul_one]
        congr 2
        apply toQuad_injective f
        rw [toQuad_ofQuad, toQuad_coordX_pow]
      have hQ_hit : ∀ (hn : 2 ≤ n), ∀ d ≤ 2 * n - 3, ∃ m : MvPolynomial (Fin 5) k,
          case1Map f m = Polynomial.C (ofQuad f ⟨0, Polynomial.X ^ d⟩) * Polynomial.X ^ n := by
        intro hn d hdle
        by_cases hd0 : d = 0
        · subst hd0
          let e : Fin 5 →₀ ℕ := Finsupp.single 0 (n - 2) + Finsupp.single 3 1
          refine ⟨MvPolynomial.monomial e 1, ?_⟩
          rw [case1Map_monomial]
          have hw : wt1 e = n := by simp [wt1, e, Finsupp.single_apply]; omega
          have hx : e 1 + 2 * e 2 + e 4 = 0 := by simp [e, Finsupp.single_apply]
          have hy : e 3 + e 4 = 1 := by simp [e, Finsupp.single_apply]
          rw [hw, hx, hy, pow_zero, one_mul, pow_one]
          congr 2
          apply toQuad_injective f
          rw [toQuad_ofQuad, toQuad_coordY]
          simp
        · let e : Fin 5 →₀ ℕ :=
            Finsupp.single 0 (n - 2 - (d - 1) / 2 - (d - 1) % 2) +
            Finsupp.single 1 ((d - 1) % 2) +
            Finsupp.single 2 ((d - 1) / 2) +
            Finsupp.single 4 1
          refine ⟨MvPolynomial.monomial e 1, ?_⟩
          rw [case1Map_monomial]
          have hw : wt1 e = n := by simp [wt1, e, Finsupp.single_apply]; omega
          have hx : e 1 + 2 * e 2 + e 4 = d := by simp [e, Finsupp.single_apply]; omega
          have hy : e 3 + e 4 = 1 := by simp [e, Finsupp.single_apply]
          rw [hw, hx, hy, pow_one]
          congr 2
          apply toQuad_injective f
          rw [toQuad_ofQuad, map_mul, toQuad_coordX_pow, toQuad_coordY]
          exact QuadAlg.ext (by simp) (by simp)
      choose mP hmP using hP_hit
      let pP : MvPolynomial (Fin 5) k :=
        ∑ d ∈ (Finset.range (2 * n + 1)).attach,
          MvPolynomial.C (P.coeff d.1) * mP d.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp d.2))
      have hpP : case1Map f pP = Polynomial.C (ofQuad f ⟨P, 0⟩) * Polynomial.X ^ n := by
        simp only [pP, map_sum, map_mul]
        have hCmap : ∀ c : k, case1Map f (MvPolynomial.C c) =
            Polynomial.C (algebraMap k (HyperellipticCoordRing f) c) := fun c => by
          simp [case1Map, Polynomial.algebraMap_eq]
        have hsum1 : ∑ d ∈ (Finset.range (2 * n + 1)).attach,
            case1Map f (MvPolynomial.C (P.coeff d.1)) *
              case1Map f (mP d.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp d.2))) =
            Polynomial.C (∑ d ∈ Finset.range (2 * n + 1),
              ofQuad f ⟨Polynomial.C (P.coeff d) * Polynomial.X ^ d, 0⟩) * Polynomial.X ^ n := by
          rw [map_sum, Finset.sum_mul, ← Finset.sum_attach (s := Finset.range (2 * n + 1))]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [hCmap, hmP d.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp d.2)),
            ← mul_assoc, ← Polynomial.C_mul]
          congr 2
          apply toQuad_injective f
          rw [map_mul, AlgHom.commutes, toQuad_ofQuad, toQuad_ofQuad]
          exact QuadAlg.ext (by simp) (by simp)
        rw [hsum1, ← map_sum]
        congr 2
        have hPsum : P = ∑ d ∈ Finset.range (2 * n + 1), Polynomial.C (P.coeff d) * Polynomial.X ^ d := by
          ext d
          rw [Polynomial.finsetSum_coeff]
          by_cases hdle : d < 2 * n + 1
          · rw [Finset.sum_eq_single d]
            · simp
            · intro b _ hbd; simp [Ne.symm hbd]
            · intro hnot; exact absurd (Finset.mem_range.mpr hdle) hnot
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP (by omega))]
            symm
            apply Finset.sum_eq_zero
            intro b hb
            have hlt := Finset.mem_range.mp hb
            simp [show d ≠ b by omega]
        congr 1
        apply QuadAlg.ext
        · rw [QuadAlg.sum_fst]; exact hPsum.symm
        · rw [QuadAlg.sum_snd]; simp
      by_cases hn2 : 2 ≤ n
      · choose mQ hmQ using hQ_hit hn2
        let pQ : MvPolynomial (Fin 5) k :=
          ∑ d ∈ (Finset.range (2 * n - 2)).attach,
            MvPolynomial.C (Q.coeff d.1) * mQ d.1 (by have := Finset.mem_range.mp d.2; omega)
        have hpQ : case1Map f pQ = Polynomial.C (ofQuad f ⟨0, Q⟩) * Polynomial.X ^ n := by
          simp only [pQ, map_sum, map_mul]
          have hCmap : ∀ c : k, case1Map f (MvPolynomial.C c) =
              Polynomial.C (algebraMap k (HyperellipticCoordRing f) c) := fun c => by
            simp [case1Map, Polynomial.algebraMap_eq]
          have hsum1 : ∑ d ∈ (Finset.range (2 * n - 2)).attach,
              case1Map f (MvPolynomial.C (Q.coeff d.1)) *
                case1Map f (mQ d.1 (by have := Finset.mem_range.mp d.2; omega)) =
              Polynomial.C (∑ d ∈ Finset.range (2 * n - 2),
                ofQuad f ⟨0, Polynomial.C (Q.coeff d) * Polynomial.X ^ d⟩) * Polynomial.X ^ n := by
            rw [map_sum, Finset.sum_mul, ← Finset.sum_attach (s := Finset.range (2 * n - 2))]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [hCmap, hmQ d.1 (by have := Finset.mem_range.mp d.2; omega),
              ← mul_assoc, ← Polynomial.C_mul]
            congr 2
            apply toQuad_injective f
            rw [map_mul, AlgHom.commutes, toQuad_ofQuad, toQuad_ofQuad]
            exact QuadAlg.ext (by simp) (by simp)
          rw [hsum1, ← map_sum]
          congr 2
          have hQdeg : Q.natDegree ≤ 2 * n - 3 := hQ (by omega)
          have hQsum : Q = ∑ d ∈ Finset.range (2 * n - 2), Polynomial.C (Q.coeff d) * Polynomial.X ^ d := by
            ext d
            rw [Polynomial.finsetSum_coeff]
            by_cases hdle : d < 2 * n - 2
            · rw [Finset.sum_eq_single d]
              · simp
              · intro b _ hbd; simp [Ne.symm hbd]
              · intro hnot; exact absurd (Finset.mem_range.mpr hdle) hnot
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQdeg (by omega))]
              symm
              apply Finset.sum_eq_zero
              intro b hb
              have hlt := Finset.mem_range.mp hb
              simp [show d ≠ b by omega]
          congr 1
          apply QuadAlg.ext
          · rw [QuadAlg.sum_fst]; simp
          · rw [QuadAlg.sum_snd]; exact hQsum.symm
        refine ⟨pP + pQ, ?_⟩
        rw [map_add, hpP, hpQ, ← add_mul, ← Polynomial.C_add, ← map_add]
        have hPQ : (⟨P, 0⟩ : QuadAlg f) + ⟨0, Q⟩ = toQuad f (g.coeff n) :=
          QuadAlg.ext (by simp [P]) (by simp [Q])
        rw [hPQ, ofQuad_toQuad]
      · refine ⟨pP, ?_⟩
        rw [hpP]
        have hQzero : Q = 0 := hQ0 (by omega)
        have hPQ : (⟨P, 0⟩ : QuadAlg f) = toQuad f (g.coeff n) :=
          QuadAlg.ext rfl hQzero.symm
        rw [hPQ, ofQuad_toQuad]
    choose pf hpf using hcoeff_hit
    refine ⟨∑ n ∈ g.support, pf n, ?_⟩
    rw [map_sum]
    conv_rhs => rw [g.as_sum_support_C_mul_X_pow]
    exact Finset.sum_congr rfl fun n _ => hpf n

lemma degBound_dim_eq (f : Polynomial k) (m : ℕ) (hm : 2 ≤ m) :
    Nonempty ((Fin (2 * m - 1) → k) ≃ₗ[k] degBound f m) := by
  by_cases hm2 : m = 2
  · subst hm2
    let toF : (Fin 3 → k) → degBound f 2 := fun c =>
      ⟨ofQuad f ⟨Polynomial.C (c 0) + Polynomial.C (c 1) * Polynomial.X +
        Polynomial.C (c 2) * Polynomial.X ^ 2, 0⟩, by
        rw [mem_degBound_iff, toQuad_ofQuad]
        refine ⟨?_, fun _ => rfl, fun hc => by omega⟩
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
          exact le_trans Polynomial.natDegree_mul_le (by simp)
        · exact le_trans Polynomial.natDegree_mul_le (by simp)⟩
    let invF : degBound f 2 → (Fin 3 → k) := fun g i => (toQuad f g.1).fst.coeff i.1
    refine ⟨{
      toFun := toF
      invFun := invF
      map_add' := fun a b => by
        apply Subtype.ext; apply toQuad_injective f
        simp only [toF, Submodule.coe_add, map_add, toQuad_ofQuad]
        apply QuadAlg.ext <;> simp only [QuadAlg.add_fst, QuadAlg.add_snd, Pi.add_apply, map_add] <;> ring
      map_smul' := fun r a => by
        apply Subtype.ext; apply toQuad_injective f
        simp only [toF, SetLike.val_smul, RingHom.id_apply, map_smul, toQuad_ofQuad]
        apply QuadAlg.ext <;> simp only [QuadAlg.smul_fst, QuadAlg.smul_snd, Pi.smul_apply,
          smul_eq_mul, map_mul] <;> ring
      left_inv := fun c => by
        ext i
        simp only [invF, toF, toQuad_ofQuad]
        fin_cases i <;> simp [Polynomial.coeff_X_pow]
      right_inv := fun g => by
        apply Subtype.ext; apply toQuad_injective f
        simp only [invF, toF, toQuad_ofQuad]
        have hg := (mem_degBound_iff f 2 g.1).mp g.2
        apply QuadAlg.ext
        · ext d
          match d with
          | 0 => simp [Polynomial.coeff_X_pow]
          | 1 => simp [Polynomial.coeff_X_pow]
          | 2 => simp [Polynomial.coeff_X_pow]
          | d + 3 =>
            have h0 : (toQuad f g.1).fst.coeff (d + 3) = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hg.1; omega)
            simp [Polynomial.coeff_X_pow, h0]
        · exact (hg.2.1 (by omega)).symm
    }⟩
  · have hm3 : 3 ≤ m := by omega
    let mkP : (Fin (2 * m - 1) → k) → Polynomial k := fun c =>
      ∑ i : Fin (m + 1), Polynomial.C (c ⟨i.1, by omega⟩) * Polynomial.X ^ i.1
    let mkQ : (Fin (2 * m - 1) → k) → Polynomial k := fun c =>
      ∑ j : Fin (m - 2), Polynomial.C (c ⟨m + 1 + j.1, by omega⟩) * Polynomial.X ^ j.1
    let toF : (Fin (2 * m - 1) → k) → degBound f m := fun c =>
      ⟨ofQuad f ⟨mkP c, mkQ c⟩, by
        rw [mem_degBound_iff, toQuad_ofQuad]
        refine ⟨?_, fun hc => by omega, fun _ => ?_⟩
        · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd => by
            dsimp [mkP]
            rw [Polynomial.finsetSum_coeff]
            apply Finset.sum_eq_zero
            intro i _
            simp [show d ≠ i.1 by omega]
        · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd => by
            dsimp [mkQ]
            rw [Polynomial.finsetSum_coeff]
            apply Finset.sum_eq_zero
            intro j _
            simp [show d ≠ j.1 by omega]⟩
    let invF : degBound f m → (Fin (2 * m - 1) → k) := fun g i =>
      if h : i.1 < m + 1 then (toQuad f g.1).fst.coeff i.1
      else (toQuad f g.1).snd.coeff (i.1 - (m + 1))
    refine ⟨{
      toFun := toF
      invFun := invF
      map_add' := fun a b => by
        apply Subtype.ext; apply toQuad_injective f
        change toQuad f (ofQuad f ⟨mkP (a + b), mkQ (a + b)⟩) =
          toQuad f (ofQuad f ⟨mkP a, mkQ a⟩ + ofQuad f ⟨mkP b, mkQ b⟩)
        rw [map_add, toQuad_ofQuad, toQuad_ofQuad, toQuad_ofQuad]
        apply QuadAlg.ext
        · change mkP (a + b) = mkP a + mkP b
          dsimp [mkP]; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Pi.add_apply, map_add, add_mul]
        · change mkQ (a + b) = mkQ a + mkQ b
          dsimp [mkQ]; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Pi.add_apply, map_add, add_mul]
      map_smul' := fun r a => by
        apply Subtype.ext; apply toQuad_injective f
        change toQuad f (ofQuad f ⟨mkP (r • a), mkQ (r • a)⟩) =
          toQuad f (r • ofQuad f ⟨mkP a, mkQ a⟩)
        rw [map_smul, toQuad_ofQuad, toQuad_ofQuad]
        apply QuadAlg.ext
        · change mkP (r • a) = Polynomial.C r * mkP a
          dsimp [mkP]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
        · change mkQ (r • a) = Polynomial.C r * mkQ a
          dsimp [mkQ]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
      left_inv := fun c => by
        ext i
        dsimp [invF, toF]
        rw [toQuad_ofQuad]
        split_ifs with h
        · dsimp [mkP]
          rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (⟨i.1, h⟩ : Fin (m + 1))]
          · simp
          · intro b _ hbi
            simp [show i.1 ≠ b.1 from fun heq => hbi (Fin.ext heq.symm)]
          · intro hc; exact absurd (Finset.mem_univ _) hc
        · dsimp [mkQ]
          rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (⟨i.1 - (m + 1), by omega⟩ : Fin (m - 2))]
          · simp [show m + 1 + (i.1 - (m + 1)) = i.1 by omega]
          · intro b _ hbi
            simp [show i.1 - (m + 1) ≠ b.1 from fun heq => hbi (Fin.ext heq.symm)]
          · intro hc; exact absurd (Finset.mem_univ _) hc
      right_inv := fun g => by
        apply Subtype.ext; apply toQuad_injective f
        dsimp [invF, toF]
        rw [toQuad_ofQuad]
        have hg := (mem_degBound_iff f m g.1).mp g.2
        apply QuadAlg.ext
        · dsimp [mkP]
          ext d
          rw [Polynomial.finsetSum_coeff]
          by_cases hd : d < m + 1
          · rw [Finset.sum_eq_single (⟨d, hd⟩ : Fin (m + 1))]
            · simp [hd]
            · intro b _ hbd
              simp [show d ≠ b.1 from fun heq => hbd (Fin.ext heq.symm)]
            · intro hc; exact absurd (Finset.mem_univ _) hc
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hg.1; omega)]
            apply Finset.sum_eq_zero
            intro b _
            simp [show d ≠ b.1 by omega]
        · dsimp [mkQ]
          ext d
          rw [Polynomial.finsetSum_coeff]
          by_cases hd : d < m - 2
          · rw [Finset.sum_eq_single (⟨d, hd⟩ : Fin (m - 2))]
            · have hnot : ¬ (m + 1 + d < m + 1) := by omega
              simp [hnot]
            · intro b _ hbd
              simp [show d ≠ b.1 from fun heq => hbd (Fin.ext heq.symm)]
            · intro hc; exact absurd (Finset.mem_univ _) hc
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hg.2.2 hm3; omega)]
            apply Finset.sum_eq_zero
            intro b _
            simp [show d ≠ b.1 by omega]
    }⟩

lemma case1_dim (f : Polynomial k) (n : ℕ) (hn : 1 ≤ n) :
    Nonempty ((Fin (4 * n - 1) → k) ≃ₗ[k] H0_2K f n) := by
  have h := degBound_dim_eq f (2 * n) (by omega)
  rwa [show 2 * (2 * n) - 1 = 4 * n - 1 by omega] at h

end Case1Section

section LocalUniformizerSection

variable {k : Type*} [Field k]

lemma aeval_eq_comp (P q : Polynomial k) :
    Polynomial.aeval q P = P.comp q := by
  induction P using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => simp [map_add, Polynomial.add_comp, ih₁, ih₂]
  | monomial n a => simp [Polynomial.monomial_comp]

lemma ideal_pow_le_ker_X_pow {R : Type*} [CommRing R] [Algebra k R]
    {N : ℕ} (ev : R →ₐ[k] (Polynomial k ⧸ Ideal.span ({Polynomial.X ^ N} : Set (Polynomial k))))
    {I : Ideal R}
    (hI : ∀ z ∈ I, ev z ∈ Ideal.span
      {Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ N} : Set (Polynomial k))) Polynomial.X}) :
    I ^ N ≤ RingHom.ker ev.toRingHom := by
  let I_X : Ideal (Polynomial k) := Ideal.span ({Polynomial.X ^ N} : Set (Polynomial k))
  let J : Ideal (Polynomial k ⧸ I_X) := Ideal.span {Ideal.Quotient.mk I_X Polynomial.X}
  have hpow : ∀ n : ℕ, ∀ z ∈ I ^ n, ev z ∈ J ^ n := by
    intro n
    induction n with
    | zero => intro z _; simp
    | succ n ih =>
      intro z hz
      rw [pow_succ I n] at hz
      rw [pow_succ J n]
      refine Submodule.mul_induction_on hz ?_ ?_
      · intro a ha b hb
        rw [map_mul]
        exact Ideal.mul_mem_mul (ih a ha) (hI b hb)
      · intro a b ha hb
        rw [map_add]
        exact Ideal.add_mem _ ha hb
  intro z hz
  change ev z = 0
  have hmem : ev z ∈ J ^ N := hpow N z hz
  rw [Ideal.span_singleton_pow, ← map_pow] at hmem
  rw [Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨q, hq⟩
  have h0 : Ideal.Quotient.mk I_X (Polynomial.X ^ N) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [hq, h0, zero_mul]

lemma sub_dvd_aeval_sub {R : Type*} [CommRing R] [Algebra k R]
    (A : Polynomial k) (x y : R) :
    (x - y) ∣ (Polynomial.aeval x A - Polynomial.aeval y A) := by
  induction A using Polynomial.induction_on' with
  | add p q ihp ihq =>
    have hEq : Polynomial.aeval x (p + q) - Polynomial.aeval y (p + q) =
        (Polynomial.aeval x p - Polynomial.aeval y p) +
        (Polynomial.aeval x q - Polynomial.aeval y q) := by simp [map_add]; ring
    rw [hEq]
    exact dvd_add ihp ihq
  | monomial n a =>
    simp only [Polynomial.aeval_monomial]
    have hEq : (algebraMap k R) a * x ^ n - (algebraMap k R) a * y ^ n =
        (algebraMap k R) a * (x ^ n - y ^ n) := by ring
    rw [hEq]
    exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow x y n) _

lemma aeval_shift_sub (f P : Polynomial k) (x₀ : k) :
    Polynomial.aeval (coordX f - algebraMap k _ x₀) (P.comp (Polynomial.X + Polynomial.C x₀)) =
      Polynomial.aeval (coordX f) P := by
  rw [Polynomial.aeval_comp]
  have h : Polynomial.aeval (coordX f - algebraMap k (HyperellipticCoordRing f) x₀)
      (Polynomial.X + Polynomial.C x₀) = coordX f := by
    simp [map_add, Polynomial.aeval_X, Polynomial.aeval_C]
  rw [h]

lemma exists_hensel_sqrt (h2 : (2 : k) ≠ 0) (F : Polynomial k) (a : k) (ha : a ≠ 0)
    (hF0 : F.eval 0 = a ^ 2) :
    ∀ N : ℕ, ∃ r : Polynomial k, r.eval 0 = -a ∧ Polynomial.X ^ N ∣ (r ^ 2 - F) := by
  intro N
  induction N with
  | zero =>
    exact ⟨Polynomial.C (-a), by simp, by simp⟩
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      refine ⟨Polynomial.C (-a), by simp, ?_⟩
      rw [pow_one, Polynomial.X_dvd_iff]
      have h0 : F.coeff 0 = a ^ 2 := by rw [Polynomial.coeff_zero_eq_eval_zero]; exact hF0
      simp [sq, h0]
    · obtain ⟨r, hr0, hrdvd⟩ := ih
      let c : k := (r ^ 2 - F).coeff m
      let r' : Polynomial k := r + Polynomial.C (c / (2 * a)) * Polynomial.X ^ m
      refine ⟨r', ?_, ?_⟩
      · simp [r', hr0, zero_pow hm0]
      · rw [Polynomial.X_pow_dvd_iff] at hrdvd ⊢
        intro d hd
        have hexp : r' ^ 2 - F =
            (r ^ 2 - F) + Polynomial.C (2 : k) * Polynomial.C (c / (2 * a)) * (r * Polynomial.X ^ m) +
            Polynomial.C ((c / (2 * a)) ^ 2) * Polynomial.X ^ (2 * m) := by
          dsimp [r']
          simp only [map_pow, map_ofNat]
          ring
        rw [hexp, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
        have h2m : d ≠ 2 * m := by omega
        simp only [h2m, ↓reduceIte, add_zero]
        have hrX : (Polynomial.C (2 : k) * Polynomial.C (c / (2 * a)) * (r * Polynomial.X ^ m)).coeff d =
            (2 : k) * (c / (2 * a)) * (r * Polynomial.X ^ m).coeff d := by
          rw [← Polynomial.C_mul, Polynomial.coeff_C_mul]
        rw [hrX]
        by_cases hdm : d < m
        · rw [hrdvd d hdm, Polynomial.coeff_mul_X_pow']
          simp [show ¬ m ≤ d by omega]
        · have hdeq : d = m := by omega
          subst hdeq
          rw [Polynomial.coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self]
          have hr_c0 : r.coeff 0 = -a := by rw [Polynomial.coeff_zero_eq_eval_zero]; exact hr0
          rw [hr_c0]
          change c + 2 * (c / (2 * a)) * (-a) = 0
          field_simp [h2, ha]
          ring

lemma mem_pointIdeal_pow_iff_smooth (h2 : (2 : k) ≠ 0) (f : Polynomial k) (x₀ a : k)
    (ha : a ≠ 0) (hf : f.eval x₀ = a ^ 2) (N : ℕ) :
    ∃ r : Polynomial k, r.eval 0 = -a ∧
      Polynomial.X ^ N ∣ (r ^ 2 - f.comp (Polynomial.X + Polynomial.C x₀)) ∧
      ∀ g : HyperellipticCoordRing f,
        g ∈ pointIdeal f x₀ (-a) ^ N ↔
          Polynomial.X ^ N ∣
            ((toQuad f g).fst.comp (Polynomial.X + Polynomial.C x₀) +
              (toQuad f g).snd.comp (Polynomial.X + Polynomial.C x₀) * r) := by
  let F := f.comp (Polynomial.X + Polynomial.C x₀)
  have hF0 : F.eval 0 = a ^ 2 := by
    simp [F, Polynomial.eval_comp, hf]
  obtain ⟨r, hr0, hrdvd⟩ := exists_hensel_sqrt h2 F a ha hF0 N
  refine ⟨r, hr0, hrdvd, ?_⟩
  let I_X : Ideal (Polynomial k) := Ideal.span {Polynomial.X ^ N}
  let mvEv : MvPolynomial (Fin 2) k →ₐ[k] (Polynomial k ⧸ I_X) :=
    MvPolynomial.aeval ![Ideal.Quotient.mk I_X (Polynomial.X + Polynomial.C x₀),
      Ideal.Quotient.mk I_X r]
  have hmv_poly : ∀ P : Polynomial k,
      mvEv (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) P) =
        Ideal.Quotient.mk I_X (P.comp (Polynomial.X + Polynomial.C x₀)) := by
    intro P
    have hcomp : mvEv.comp (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k)) =
        (Ideal.Quotient.mkₐ k I_X).comp (Polynomial.aeval (Polynomial.X + Polynomial.C x₀)) := by
      apply Polynomial.algHom_ext
      simp [mvEv]
    simpa [aeval_eq_comp] using AlgHom.congr_fun hcomp P
  let ev : HyperellipticCoordRing f →ₐ[k] (Polynomial k ⧸ I_X) :=
    Ideal.Quotient.liftₐ _ mvEv fun p hp => by
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      rw [map_mul]
      have hrel : mvEv (MvPolynomial.X 1 ^ 2 -
          Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) f) = 0 := by
        rw [map_sub, map_pow, hmv_poly]
        have hX1 : mvEv (MvPolynomial.X 1) = Ideal.Quotient.mk I_X r := by simp [mvEv]
        rw [hX1, ← map_pow, ← map_sub]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hrdvd)
      rw [hrel, zero_mul]
  have hev_coordX : ev (coordX f) = Ideal.Quotient.mk I_X (Polynomial.X + Polynomial.C x₀) := by
    change mvEv (MvPolynomial.X 0) = _
    simp [mvEv]
  have hev_coordY : ev (coordY f) = Ideal.Quotient.mk I_X r := by
    change mvEv (MvPolynomial.X 1) = _
    simp [mvEv]
  have hev_aeval : ∀ P : Polynomial k,
      ev (Polynomial.aeval (coordX f) P) =
        Ideal.Quotient.mk I_X (P.comp (Polynomial.X + Polynomial.C x₀)) := by
    intro P
    have hcomp : ev.comp (Polynomial.aeval (coordX f)) =
        (Ideal.Quotient.mkₐ k I_X).comp (Polynomial.aeval (Polynomial.X + Polynomial.C x₀)) := by
      apply Polynomial.algHom_ext
      simp [hev_coordX]
    simpa [aeval_eq_comp] using AlgHom.congr_fun hcomp P
  have hev_formula : ∀ g : HyperellipticCoordRing f,
      ev g = Ideal.Quotient.mk I_X
        ((toQuad f g).fst.comp (Polynomial.X + Polynomial.C x₀) +
          (toQuad f g).snd.comp (Polynomial.X + Polynomial.C x₀) * r) := by
    intro g
    conv_lhs => rw [← ofQuad_toQuad f g]
    change ev (Polynomial.aeval (coordX f) (toQuad f g).fst +
      Polynomial.aeval (coordX f) (toQuad f g).snd * coordY f) = _
    rw [map_add, map_mul, hev_aeval, hev_aeval, hev_coordY]
    rfl
  let m := pointIdeal f x₀ (-a)
  have hm_le_ker : m ^ N ≤ RingHom.ker ev.toRingHom := by
    apply ideal_pow_le_ker_X_pow ev
    intro z hz
    have hspan : m ≤ Ideal.comap ev.toRingHom (Ideal.span {Ideal.Quotient.mk I_X Polynomial.X}) := by
      unfold m pointIdeal
      rw [Ideal.span_le]
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · change ev (coordX f - algebraMap k _ x₀) ∈ Ideal.span {Ideal.Quotient.mk I_X Polynomial.X}
        rw [map_sub, hev_coordX, AlgHom.commutes]
        have hsub : Ideal.Quotient.mk I_X (Polynomial.X + Polynomial.C x₀) -
            algebraMap k (Polynomial k ⧸ I_X) x₀ = Ideal.Quotient.mk I_X Polynomial.X := by
          change Ideal.Quotient.mk I_X (Polynomial.X + Polynomial.C x₀) -
            Ideal.Quotient.mk I_X (Polynomial.C x₀) = _
          rw [← map_sub]; simp
        rw [hsub]
        exact Ideal.subset_span rfl
      · change ev (coordY f - algebraMap k _ (-a)) ∈ Ideal.span {Ideal.Quotient.mk I_X Polynomial.X}
        rw [map_sub, hev_coordY, AlgHom.commutes]
        have hr_dvd : Polynomial.X ∣ (r - Polynomial.C (-a)) := by
          rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_zero_eq_eval_zero, hr0]
          simp
        rcases hr_dvd with ⟨q, hq⟩
        have hsub : Ideal.Quotient.mk I_X r - algebraMap k (Polynomial k ⧸ I_X) (-a) =
            Ideal.Quotient.mk I_X Polynomial.X * Ideal.Quotient.mk I_X q := by
          change Ideal.Quotient.mk I_X r - Ideal.Quotient.mk I_X (Polynomial.C (-a)) = _
          rw [← map_sub, hq, map_mul]
        rw [hsub]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    exact hspan hz
  let t : HyperellipticCoordRing f := coordX f - algebraMap k _ x₀
  have ht_mem : t ∈ m := by
    dsimp [t, m, pointIdeal]; exact Ideal.subset_span (by simp)
  have hy_mem : coordY f - algebraMap k _ (-a) ∈ m := by
    dsimp [m, pointIdeal]; exact Ideal.subset_span (by simp)
  have hy_approx : ∀ j ≤ N, coordY f - Polynomial.aeval t r ∈ m ^ j := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hj_le : coordY f - Polynomial.aeval t r ∈ m ^ j := ih (by omega)
      have hrt_sub : Polynomial.aeval t r - algebraMap k _ (-a) ∈ m := by
        have hdvd : Polynomial.X ∣ (r - Polynomial.C (-a)) := by
          rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_zero_eq_eval_zero, hr0]
          simp
        rcases hdvd with ⟨q, hq⟩
        have hEq : Polynomial.aeval t r - algebraMap k _ (-a) = t * Polynomial.aeval t q := by
          have := congrArg (Polynomial.aeval t) hq
          simpa [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] using this
        rw [hEq]
        exact Ideal.mul_mem_right _ _ ht_mem
      let u := (coordY f - algebraMap k _ (-a)) + (Polynomial.aeval t r - algebraMap k _ (-a))
      have hu_mem : u ∈ m := Ideal.add_mem _ hy_mem hrt_sub
      have hprod_mem : (coordY f - Polynomial.aeval t r) * (coordY f + Polynomial.aeval t r) ∈ m ^ (j + 1) := by
        have hsq : (coordY f - Polynomial.aeval t r) * (coordY f + Polynomial.aeval t r) =
            -Polynomial.aeval t (r ^ 2 - F) := by
          rw [map_sub, map_pow, show Polynomial.aeval t F = Polynomial.aeval (coordX f) f from
            aeval_shift_sub f f x₀, ← coordY_sq f]
          ring
        rw [hsq]
        rcases hrdvd with ⟨q, hq⟩
        have hEq : -Polynomial.aeval t (r ^ 2 - F) = -(t ^ N * Polynomial.aeval t q) := by
          rw [hq, map_mul, map_pow, Polynomial.aeval_X]
        rw [hEq]
        have htN : t ^ N ∈ m ^ (j + 1) :=
          Ideal.pow_le_pow_right hj (Ideal.pow_mem_pow ht_mem N)
        exact Submodule.neg_mem _ (Ideal.mul_mem_right _ _ htN)
      have hu_prod : (coordY f - Polynomial.aeval t r) * u ∈ m ^ (j + 1) := by
        rw [pow_succ m j]
        exact Ideal.mul_mem_mul hj_le hu_mem
      have hlin : algebraMap k _ (-2 * a) * (coordY f - Polynomial.aeval t r) ∈ m ^ (j + 1) := by
        have hEq : algebraMap k _ (-2 * a) * (coordY f - Polynomial.aeval t r) =
            (coordY f - Polynomial.aeval t r) * (coordY f + Polynomial.aeval t r) -
            (coordY f - Polynomial.aeval t r) * u := by
          dsimp [u]
          have h2a : algebraMap k (HyperellipticCoordRing f) (-2 * a) =
              algebraMap k _ (-a) + algebraMap k _ (-a) := by
            rw [← map_add]; congr 1; ring
          rw [h2a]; ring
        rw [hEq]
        exact Ideal.sub_mem _ hprod_mem hu_prod
      have hne : (-2 * a : k) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr h2) ha
      have hscale := Ideal.mul_mem_left _ (algebraMap k _ (-2 * a)⁻¹) hlin
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul] at hscale
  intro g
  constructor
  · intro hg
    have h0 : ev g = 0 := hm_le_ker hg
    rw [hev_formula] at h0
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  · intro hdvd
    let P := (toQuad f g).fst
    let Q := (toQuad f g).snd
    have hg_eq : g = Polynomial.aeval t
        (P.comp (Polynomial.X + Polynomial.C x₀) + Q.comp (Polynomial.X + Polynomial.C x₀) * r) +
        Polynomial.aeval (coordX f) Q * (coordY f - Polynomial.aeval t r) := by
      have h1 : g = Polynomial.aeval (coordX f) P + Polynomial.aeval (coordX f) Q * coordY f :=
        (ofQuad_toQuad f g).symm
      rw [map_add, map_mul, aeval_shift_sub, aeval_shift_sub]
      rw [h1]; ring
    rw [hg_eq]
    refine Ideal.add_mem _ ?_ (Ideal.mul_mem_left _ _ (hy_approx N le_rfl))
    rcases hdvd with ⟨q, hq⟩
    rw [hq, map_mul, map_pow, Polynomial.aeval_X]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow ht_mem N)

lemma exists_hensel_weier (F : Polynomial k) (hF0 : F.coeff 0 = 0) (hF1 : F.coeff 1 ≠ 0) :
    ∀ N : ℕ, ∃ u : Polynomial k, Polynomial.X ^ 2 ∣ u ∧ u.coeff 2 = (F.coeff 1)⁻¹ ∧
      Polynomial.X ^ N ∣ (F.comp u - Polynomial.X ^ 2) := by
  let f1 : k := F.coeff 1
  have hf1 : f1 ≠ 0 := hF1
  have hF_split : ∃ F₂ : Polynomial k, F = Polynomial.C f1 * Polynomial.X + Polynomial.X ^ 2 * F₂ := by
    have hd : Polynomial.X ^ 2 ∣ (F - Polynomial.C f1 * Polynomial.X) := by
      rw [Polynomial.X_pow_dvd_iff]
      intro d hd
      match d with
      | 0 => simp [hF0]
      | 1 => simp [f1]
    rcases hd with ⟨F₂, hF₂⟩
    exact ⟨F₂, by rw [← hF₂]; ring⟩
  rcases hF_split with ⟨F₂, hF₂⟩
  have hbase : ∃ u : Polynomial k, Polynomial.X ^ 2 ∣ u ∧ u.coeff 2 = f1⁻¹ ∧
      Polynomial.X ^ 3 ∣ (F.comp u - Polynomial.X ^ 2) := by
    refine ⟨Polynomial.C f1⁻¹ * Polynomial.X ^ 2, dvd_mul_left _ _, by simp, ?_⟩
    have hcomp : F.comp (Polynomial.C f1⁻¹ * Polynomial.X ^ 2) - Polynomial.X ^ 2 =
        Polynomial.X ^ 4 * (Polynomial.C (f1⁻¹ ^ 2) *
          F₂.comp (Polynomial.C f1⁻¹ * Polynomial.X ^ 2)) := by
      conv_lhs => rw [hF₂]
      simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
        Polynomial.pow_comp]
      have hc : Polynomial.C f1 * Polynomial.C f1⁻¹ = (1 : Polynomial k) := by
        rw [← map_mul, mul_inv_cancel₀ hf1, map_one]
      have hsq : (Polynomial.C f1⁻¹ * Polynomial.X ^ 2) ^ 2 =
          Polynomial.X ^ 4 * Polynomial.C (f1⁻¹ ^ 2) := by
        rw [map_pow]; ring
      rw [← mul_assoc, hc, one_mul, hsq]
      ring
    rw [hcomp]
    exact dvd_mul_of_dvd_left (pow_dvd_pow Polynomial.X (by decide : 3 ≤ 4)) _
  intro N
  induction N with
  | zero =>
    obtain ⟨u, hu2, huc, _⟩ := hbase
    exact ⟨u, hu2, huc, by simp⟩
  | succ m ih =>
    by_cases hm3 : m < 3
    · obtain ⟨u, hu2, huc, h3⟩ := hbase
      exact ⟨u, hu2, huc, dvd_trans (pow_dvd_pow Polynomial.X (by omega)) h3⟩
    · obtain ⟨u, hu2, huc, hmdvd⟩ := ih
      let c : k := (F.comp u - Polynomial.X ^ 2).coeff m
      let u' : Polynomial k := u - Polynomial.C (c * f1⁻¹) * Polynomial.X ^ m
      refine ⟨u', ?_, ?_, ?_⟩
      · exact dvd_sub hu2 (dvd_mul_of_dvd_right (pow_dvd_pow Polynomial.X (by omega)) _)
      · dsimp [u']
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, if_neg (by omega), sub_zero]
        exact huc
      · have hu'2 : Polynomial.X ^ 2 ∣ u' :=
          dvd_sub hu2 (dvd_mul_of_dvd_right (pow_dvd_pow Polynomial.X (by omega)) _)
        have hdiff_F2 : Polynomial.X ^ (m + 1) ∣
            (u' ^ 2 * F₂.comp u' - u ^ 2 * F₂.comp u) := by
          have hsub_u : Polynomial.X ^ m ∣ (u' - u) := by
            have : u' - u = -(Polynomial.C (c * f1⁻¹) * Polynomial.X ^ m) := by dsimp [u']; ring
            rw [this]
            exact dvd_neg.mpr (dvd_mul_left _ _)
          have hEq : u' ^ 2 * F₂.comp u' - u ^ 2 * F₂.comp u =
              (u' - u) * ((u' + u) * F₂.comp u') + u ^ 2 * (F₂.comp u' - F₂.comp u) := by ring
          rw [hEq]
          refine dvd_add ?_ ?_
          · have hX2 : Polynomial.X ^ 2 ∣ ((u' + u) * F₂.comp u') :=
              dvd_mul_of_dvd_left (dvd_add hu'2 hu2) _
            have hmul := mul_dvd_mul hsub_u hX2
            rw [← pow_add] at hmul
            exact dvd_trans (pow_dvd_pow Polynomial.X (by omega)) hmul
          · have hcomp_sub : (u' - u) ∣ (F₂.comp u' - F₂.comp u) := by
              have := sub_dvd_aeval_sub F₂ u' u
              simpa [aeval_eq_comp] using this
            have hmul := mul_dvd_mul (dvd_trans (pow_dvd_pow Polynomial.X (by omega : 1 ≤ 2)) hu2)
              (dvd_trans hsub_u hcomp_sub)
            rw [← pow_add, show 1 + m = m + 1 by omega] at hmul
            exact dvd_trans hmul (mul_dvd_mul_right (dvd_pow_self u (by decide : 2 ≠ 0)) _)
        have htot : F.comp u' - Polynomial.X ^ 2 =
            (F.comp u - Polynomial.X ^ 2 - Polynomial.C c * Polynomial.X ^ m) +
            (u' ^ 2 * F₂.comp u' - u ^ 2 * F₂.comp u) := by
          conv_lhs => rw [hF₂]
          conv_rhs => rw [hF₂]
          simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
            Polynomial.pow_comp]
          have h1 : Polynomial.C f1 * u' =
              Polynomial.C f1 * u - Polynomial.C c * Polynomial.X ^ m := by
            dsimp [u']
            rw [mul_sub, ← mul_assoc, ← map_mul]
            have : f1 * (c * f1⁻¹) = c := by field_simp [hf1]
            rw [this]
          rw [h1]; ring
        rw [htot]
        refine dvd_add ?_ hdiff_F2
        rw [Polynomial.X_pow_dvd_iff] at hmdvd ⊢
        intro d hd
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow]
        by_cases hdm : d < m
        · rw [hmdvd d hdm, if_neg (by omega), sub_zero]
        · have hdeq : d = m := by omega
          subst hdeq
          simp [c]

lemma mem_pointIdeal_pow_iff_weier (f : Polynomial k) (x₀ : k)
    (hf0 : f.eval x₀ = 0) (hf1 : ¬ ((Polynomial.X - Polynomial.C x₀) ^ 2 ∣ f)) (N : ℕ) :
    ∃ u : Polynomial k, Polynomial.X ^ 2 ∣ u ∧
      u.coeff 2 = ((f.comp (Polynomial.X + Polynomial.C x₀)).coeff 1)⁻¹ ∧
      (f.comp (Polynomial.X + Polynomial.C x₀)).coeff 1 ≠ 0 ∧
      Polynomial.X ^ N ∣ ((f.comp (Polynomial.X + Polynomial.C x₀)).comp u - Polynomial.X ^ 2) ∧
      ∀ g : HyperellipticCoordRing f,
        g ∈ pointIdeal f x₀ 0 ^ N ↔
          Polynomial.X ^ N ∣
            ((toQuad f g).fst.comp (u + Polynomial.C x₀) +
              (toQuad f g).snd.comp (u + Polynomial.C x₀) * Polynomial.X) := by
  let F := f.comp (Polynomial.X + Polynomial.C x₀)
  have hF0 : F.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]; simp [F, Polynomial.eval_comp, hf0]
  have hF1 : F.coeff 1 ≠ 0 := by
    intro h1
    apply hf1
    have hX2 : Polynomial.X ^ 2 ∣ F := by
      rw [Polynomial.X_pow_dvd_iff]
      intro d hd
      match d with
      | 0 => exact hF0
      | 1 => exact h1
    rcases hX2 with ⟨q, hq⟩
    refine ⟨q.comp (Polynomial.X - Polynomial.C x₀), ?_⟩
    have hcomp := congrArg (fun P : Polynomial k => P.comp (Polynomial.X - Polynomial.C x₀)) hq
    have hFback : F.comp (Polynomial.X - Polynomial.C x₀) = f := by
      dsimp [F]
      rw [Polynomial.comp_assoc]
      simp [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
    rw [hFback] at hcomp
    simpa [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp] using hcomp
  obtain ⟨u, hu2, huc2, hudvd⟩ := exists_hensel_weier F hF0 hF1 N
  refine ⟨u, hu2, huc2, hF1, hudvd, ?_⟩
  let I_X : Ideal (Polynomial k) := Ideal.span {Polynomial.X ^ N}
  let mvEv : MvPolynomial (Fin 2) k →ₐ[k] (Polynomial k ⧸ I_X) :=
    MvPolynomial.aeval ![Ideal.Quotient.mk I_X (u + Polynomial.C x₀),
      Ideal.Quotient.mk I_X Polynomial.X]
  have hmv_poly : ∀ P : Polynomial k,
      mvEv (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) P) =
        Ideal.Quotient.mk I_X (P.comp (u + Polynomial.C x₀)) := by
    intro P
    have hcomp : mvEv.comp (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k)) =
        (Ideal.Quotient.mkₐ k I_X).comp (Polynomial.aeval (u + Polynomial.C x₀)) := by
      apply Polynomial.algHom_ext
      simp [mvEv]
    simpa [aeval_eq_comp] using AlgHom.congr_fun hcomp P
  let ev : HyperellipticCoordRing f →ₐ[k] (Polynomial k ⧸ I_X) :=
    Ideal.Quotient.liftₐ _ mvEv fun p hp => by
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      rw [map_mul]
      have hrel : mvEv (MvPolynomial.X 1 ^ 2 -
          Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) f) = 0 := by
        rw [map_sub, map_pow, hmv_poly]
        have hX1 : mvEv (MvPolynomial.X 1) = Ideal.Quotient.mk I_X Polynomial.X := by simp [mvEv]
        rw [hX1, ← map_pow, ← map_sub]
        have hfcomp : f.comp (u + Polynomial.C x₀) = F.comp u := by
          dsimp [F]; rw [Polynomial.comp_assoc]
          simp [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
        rw [hfcomp]
        have hdvd' : Polynomial.X ^ N ∣ (Polynomial.X ^ 2 - F.comp u) := by
          simpa [neg_sub] using dvd_neg.mpr hudvd
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd')
      rw [hrel, zero_mul]
  have hev_coordX : ev (coordX f) = Ideal.Quotient.mk I_X (u + Polynomial.C x₀) := by
    change mvEv (MvPolynomial.X 0) = _; simp [mvEv]
  have hev_coordY : ev (coordY f) = Ideal.Quotient.mk I_X Polynomial.X := by
    change mvEv (MvPolynomial.X 1) = _; simp [mvEv]
  have hev_aeval : ∀ P : Polynomial k,
      ev (Polynomial.aeval (coordX f) P) = Ideal.Quotient.mk I_X (P.comp (u + Polynomial.C x₀)) := by
    intro P
    have hcomp : ev.comp (Polynomial.aeval (coordX f)) =
        (Ideal.Quotient.mkₐ k I_X).comp (Polynomial.aeval (u + Polynomial.C x₀)) := by
      apply Polynomial.algHom_ext
      simp [hev_coordX]
    simpa [aeval_eq_comp] using AlgHom.congr_fun hcomp P
  have hev_formula : ∀ g : HyperellipticCoordRing f,
      ev g = Ideal.Quotient.mk I_X
        ((toQuad f g).fst.comp (u + Polynomial.C x₀) +
          (toQuad f g).snd.comp (u + Polynomial.C x₀) * Polynomial.X) := by
    intro g
    conv_lhs => rw [← ofQuad_toQuad f g]
    change ev (Polynomial.aeval (coordX f) (toQuad f g).fst +
      Polynomial.aeval (coordX f) (toQuad f g).snd * coordY f) = _
    rw [map_add, map_mul, hev_aeval, hev_aeval, hev_coordY]
    rfl
  let m := pointIdeal f x₀ 0
  have hm_le_ker : m ^ N ≤ RingHom.ker ev.toRingHom := by
    apply ideal_pow_le_ker_X_pow ev
    intro z hz
    refine Submodule.span_induction (s := {coordX f - algebraMap k _ x₀, coordY f - algebraMap k _ 0})
      (p := fun z _ => ev z ∈ Ideal.span {Ideal.Quotient.mk I_X Polynomial.X}) ?_ ?_ ?_ ?_ hz
    · intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · rw [map_sub, hev_coordX, ev.commutes x₀]
        have hu1 : Polynomial.X ∣ u := dvd_trans (dvd_pow_self Polynomial.X (by decide : 2 ≠ 0)) hu2
        rcases hu1 with ⟨q, hq⟩
        have hsub : Ideal.Quotient.mk I_X (u + Polynomial.C x₀) -
            algebraMap k (Polynomial k ⧸ I_X) x₀ =
            Ideal.Quotient.mk I_X Polynomial.X * Ideal.Quotient.mk I_X q := by
          change Ideal.Quotient.mk I_X (u + Polynomial.C x₀) -
            Ideal.Quotient.mk I_X (Polynomial.C x₀) = _
          rw [← map_sub, add_sub_cancel_right, hq, map_mul]
        rw [hsub]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      · simp only [map_sub, map_zero, sub_zero, hev_coordY]
        exact Ideal.subset_span rfl
    · simp
    · intro a b _ _ ha hb; rw [map_add]; exact Ideal.add_mem _ ha hb
    · intro r a _ ha; rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ ha
  let t : HyperellipticCoordRing f := coordX f - algebraMap k _ x₀
  have ht_mem : t ∈ m := by
    dsimp [t, m, pointIdeal]; exact Ideal.subset_span (by simp)
  have hy_mem : coordY f ∈ m := by
    have h : coordY f - algebraMap k _ 0 ∈ m := by
      dsimp [m, pointIdeal]; exact Ideal.subset_span (by simp)
    simpa using h
  have huy_mem : Polynomial.aeval (coordY f) u ∈ m := by
    rcases hu2 with ⟨q, hq⟩
    rw [hq, map_mul, map_pow, Polynomial.aeval_X, sq (coordY f)]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hy_mem)
  let f1 : k := F.coeff 1
  have hF_split : ∃ F₂ : Polynomial k, F = Polynomial.C f1 * Polynomial.X + Polynomial.X ^ 2 * F₂ := by
    have hd : Polynomial.X ^ 2 ∣ (F - Polynomial.C f1 * Polynomial.X) := by
      rw [Polynomial.X_pow_dvd_iff]
      intro d hd
      match d with
      | 0 => simp [hF0]
      | 1 => simp [f1]
    rcases hd with ⟨F₂, hF₂⟩
    exact ⟨F₂, by rw [← hF₂]; ring⟩
  rcases hF_split with ⟨F₂, hF₂⟩
  have ht_approx : ∀ j ≤ N, t - Polynomial.aeval (coordY f) u ∈ m ^ j := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hj_le : t - Polynomial.aeval (coordY f) u ∈ m ^ j := ih (by omega)
      let uy := Polynomial.aeval (coordY f) u
      have hdiff_F : Polynomial.aeval t F - Polynomial.aeval uy F ∈ m ^ (j + 1) := by
        have h1 : Polynomial.aeval t F = coordY f ^ 2 := by
          rw [aeval_shift_sub, ← coordY_sq f]
        have h2 : Polynomial.aeval uy F = Polynomial.aeval (coordY f) (F.comp u) := by
          dsimp [uy]; exact (Polynomial.aeval_comp (x := coordY f)).symm
        rw [h1, h2]
        have hEq : coordY f ^ 2 - Polynomial.aeval (coordY f) (F.comp u) =
            -Polynomial.aeval (coordY f) (F.comp u - Polynomial.X ^ 2) := by
          simp [map_sub, map_pow]
        rw [hEq]
        rcases hudvd with ⟨q, hq⟩
        rw [hq, map_mul, map_pow, Polynomial.aeval_X]
        have hyN : coordY f ^ N ∈ m ^ (j + 1) :=
          Ideal.pow_le_pow_right hj (Ideal.pow_mem_pow hy_mem N)
        exact Submodule.neg_mem _ (Ideal.mul_mem_right _ _ hyN)
      obtain ⟨qF2, hqF2⟩ := sub_dvd_aeval_sub F₂ t uy
      let w := (t + uy) * Polynomial.aeval t F₂ + uy ^ 2 * qF2
      have hw_mem : w ∈ m :=
        Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.add_mem _ ht_mem huy_mem))
          (Ideal.mul_mem_right _ _ (by rw [sq uy]; exact Ideal.mul_mem_right _ _ huy_mem))
      have hfactor : Polynomial.aeval t F - Polynomial.aeval uy F =
          algebraMap k _ f1 * (t - uy) + (t - uy) * w := by
        conv_lhs => rw [hF₂]
        simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
        have hsub : Polynomial.aeval t F₂ - Polynomial.aeval uy F₂ = (t - uy) * qF2 := hqF2
        dsimp [w]
        calc
          algebraMap k (HyperellipticCoordRing f) f1 * t + t ^ 2 * Polynomial.aeval t F₂ -
              (algebraMap k _ f1 * uy + uy ^ 2 * Polynomial.aeval uy F₂)
            = algebraMap k _ f1 * (t - uy) + (t - uy) * ((t + uy) * Polynomial.aeval t F₂) +
              uy ^ 2 * (Polynomial.aeval t F₂ - Polynomial.aeval uy F₂) := by ring
          _ = algebraMap k _ f1 * (t - uy) + (t - uy) * ((t + uy) * Polynomial.aeval t F₂) +
              uy ^ 2 * ((t - uy) * qF2) := by rw [hsub]
          _ = algebraMap k _ f1 * (t - uy) + (t - uy) * ((t + uy) * Polynomial.aeval t F₂ + uy ^ 2 * qF2) := by ring
      have hw_prod : (t - uy) * w ∈ m ^ (j + 1) := by
        rw [pow_succ m j]; exact Ideal.mul_mem_mul hj_le hw_mem
      have hlin : algebraMap k _ f1 * (t - uy) ∈ m ^ (j + 1) := by
        have : algebraMap k _ f1 * (t - uy) =
            (Polynomial.aeval t F - Polynomial.aeval uy F) - (t - uy) * w := by
          rw [hfactor]; ring
        rw [this]
        exact Ideal.sub_mem _ hdiff_F hw_prod
      have hscale := Ideal.mul_mem_left _ (algebraMap k _ f1⁻¹) hlin
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hF1, map_one, one_mul] at hscale
  intro g
  constructor
  · intro hg
    have h0 : ev g = 0 := hm_le_ker hg
    rw [hev_formula] at h0
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  · intro hdvd
    let P_sh := (toQuad f g).fst.comp (Polynomial.X + Polynomial.C x₀)
    let Q_sh := (toQuad f g).snd.comp (Polynomial.X + Polynomial.C x₀)
    let uy := Polynomial.aeval (coordY f) u
    have hP_comp : P_sh.comp u = (toQuad f g).fst.comp (u + Polynomial.C x₀) := by
      dsimp [P_sh]; rw [Polynomial.comp_assoc]
      simp [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
    have hQ_comp : Q_sh.comp u = (toQuad f g).snd.comp (u + Polynomial.C x₀) := by
      dsimp [Q_sh]; rw [Polynomial.comp_assoc]
      simp [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
    obtain ⟨qP, hqP⟩ := sub_dvd_aeval_sub P_sh t uy
    obtain ⟨qQ, hqQ⟩ := sub_dvd_aeval_sub Q_sh t uy
    have hg_eq : g = Polynomial.aeval (coordY f)
        ((toQuad f g).fst.comp (u + Polynomial.C x₀) +
          (toQuad f g).snd.comp (u + Polynomial.C x₀) * Polynomial.X) +
        (t - uy) * (qP + qQ * coordY f) := by
      have h1 : g = Polynomial.aeval t P_sh + Polynomial.aeval t Q_sh * coordY f := by
        dsimp [P_sh, Q_sh, t]
        rw [aeval_shift_sub, aeval_shift_sub]
        exact (ofQuad_toQuad f g).symm
      have hA : Polynomial.aeval (coordY f) ((toQuad f g).fst.comp (u + Polynomial.C x₀)) =
          Polynomial.aeval uy P_sh := by
        rw [← hP_comp, Polynomial.aeval_comp]
      have hB : Polynomial.aeval (coordY f) ((toQuad f g).snd.comp (u + Polynomial.C x₀)) =
          Polynomial.aeval uy Q_sh := by
        rw [← hQ_comp, Polynomial.aeval_comp]
      rw [map_add, map_mul, Polynomial.aeval_X, hA, hB]
      conv_lhs => rw [h1]
      have hP' : Polynomial.aeval t P_sh = Polynomial.aeval uy P_sh + (t - uy) * qP := by
        rw [← hqP]; ring
      have hQ' : Polynomial.aeval t Q_sh = Polynomial.aeval uy Q_sh + (t - uy) * qQ := by
        rw [← hqQ]; ring
      rw [hP', hQ']; ring
    rw [hg_eq]
    refine Ideal.add_mem _ ?_ (Ideal.mul_mem_right _ _ (ht_approx N le_rfl))
    rcases hdvd with ⟨q, hq⟩
    rw [hq, map_mul, map_pow, Polynomial.aeval_X]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hy_mem N)

end LocalUniformizerSection

section Deg4CoreSection

variable {k : Type*} [Field k]

def D0poly (δ : k) : Polynomial k := Polynomial.X * (Polynomial.X - Polynomial.C δ)
def Lpoly (l₀ l₁ : k) : Polynomial k := Polynomial.C l₀ + Polynomial.C l₁ * Polynomial.X

def gX0 (f : Polynomial k) (δ : k) : HyperellipticCoordRing f :=
  coordX f * (coordX f - algebraMap k _ δ)

def gX1 (f : Polynomial k) (δ : k) : HyperellipticCoordRing f :=
  coordX f * gX0 f δ

def gX2 (f : Polynomial k) (l₀ l₁ : k) : HyperellipticCoordRing f :=
  (algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f) + coordY f

def gT (f : Polynomial k) (δ l₀ l₁ : k) : HyperellipticCoordRing f :=
  coordX f * (gX2 f l₀ l₁ ^ 2 - coordX f ^ 2 * gX0 f δ ^ 2)

lemma toQuad_gX0 (f : Polynomial k) (δ : k) :
    toQuad f (gX0 f δ) = ⟨D0poly δ, 0⟩ := by
  simp only [gX0, D0poly, map_mul, map_sub, toQuad_coordX, AlgHom.commutes]
  exact QuadAlg.ext (by simp) (by simp)

lemma toQuad_gX1 (f : Polynomial k) (δ : k) :
    toQuad f (gX1 f δ) = ⟨Polynomial.X * D0poly δ, 0⟩ := by
  simp only [gX1, map_mul, toQuad_coordX, toQuad_gX0]
  exact QuadAlg.ext (by simp) (by simp)

lemma toQuad_gX2 (f : Polynomial k) (l₀ l₁ : k) :
    toQuad f (gX2 f l₀ l₁) = ⟨Lpoly l₀ l₁, 1⟩ := by
  simp only [gX2, Lpoly, map_add, map_mul, AlgHom.commutes, toQuad_coordX, toQuad_coordY]
  exact QuadAlg.ext (by simp) (by simp)

lemma D0poly_monic (δ : k) : (D0poly δ).Monic := by
  have h : D0poly δ = Polynomial.X ^ 2 - Polynomial.C δ * Polynomial.X := by
    dsimp [D0poly]; ring
  rw [h]
  exact (Polynomial.monic_X_pow 2).sub_of_left
    (lt_of_le_of_lt (Polynomial.degree_C_mul_X_le δ) (by simp))

lemma D0poly_natDegree (δ : k) : (D0poly δ).natDegree = 2 := by
  have h : D0poly δ = Polynomial.X ^ 2 - Polynomial.C δ * Polynomial.X := by
    dsimp [D0poly]; ring
  rw [h]
  have hlt : (Polynomial.C δ * Polynomial.X).natDegree < (Polynomial.X ^ 2 : Polynomial k).natDegree := by
    calc (Polynomial.C δ * Polynomial.X).natDegree
        ≤ 1 := le_trans Polynomial.natDegree_mul_le (by simp)
      _ < 2 := by decide
      _ = (Polynomial.X ^ 2 : Polynomial k).natDegree := by simp
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

lemma mul_gX0_injective (f : Polynomial k) (δ : k) :
    Function.Injective (fun g : HyperellipticCoordRing f => gX0 f δ * g) := by
  intro a b hab
  apply toQuad_injective f
  have hq := congrArg (toQuad f) hab
  rw [map_mul, map_mul, toQuad_gX0] at hq
  have hne : D0poly δ ≠ 0 := (D0poly_monic δ).ne_zero
  apply QuadAlg.ext
  · have h1 := congrArg QuadAlg.fst hq
    simp only [QuadAlg.mul_fst, zero_mul, mul_zero, add_zero] at h1
    exact mul_left_cancel₀ hne h1
  · have h2 := congrArg QuadAlg.snd hq
    simp only [QuadAlg.mul_snd, zero_mul, add_zero] at h2
    exact mul_left_cancel₀ hne h2

lemma deg4_G_exists {f : Polynomial k} (hm : f.Monic) (hd : f.natDegree = 6)
    (δ l₀ l₁ : k)
    (hdvd : D0poly δ ∣ (f - Lpoly l₀ l₁ ^ 2 - Polynomial.X ^ 2 * D0poly δ ^ 2)) :
    ∃ g₀ g₁ g₂ g₃ : k,
      f - Lpoly l₀ l₁ ^ 2 - Polynomial.X ^ 2 * D0poly δ ^ 2 =
        D0poly δ * (Polynomial.C (g₃ + δ) * Polynomial.X ^ 3 +
          Polynomial.C g₂ * Polynomial.X ^ 2 +
          Polynomial.C g₁ * Polynomial.X + Polynomial.C g₀) := by
  rcases hdvd with ⟨G, hG⟩
  have hHdeg : (f - Lpoly l₀ l₁ ^ 2 - Polynomial.X ^ 2 * D0poly δ ^ 2).natDegree ≤ 5 := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro d hd5
    have hLdeg : (Lpoly l₀ l₁ ^ 2).natDegree ≤ 2 := by
      have hL1 : (Lpoly l₀ l₁).natDegree ≤ 1 := by
        dsimp [Lpoly]
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
        exact le_trans Polynomial.natDegree_mul_le (by simp)
      exact le_trans (Polynomial.natDegree_pow_le) (by omega)
    have hL0 : (Lpoly l₀ l₁ ^ 2).coeff d = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hX2D : Polynomial.X ^ 2 * D0poly δ ^ 2 =
        Polynomial.X ^ 6 - Polynomial.C (2 * δ) * Polynomial.X ^ 5 +
          Polynomial.C (δ ^ 2) * Polynomial.X ^ 4 := by
      dsimp [D0poly]; simp only [map_mul, map_ofNat, map_pow]; ring
    rw [Polynomial.coeff_sub, Polynomial.coeff_sub, hL0, sub_zero, hX2D,
      Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    by_cases hd6 : d = 6
    · subst hd6
      have hf6 : f.coeff 6 = 1 := by rw [← hd]; exact hm.leadingCoeff
      simp [hf6]
    · have hf0 : f.coeff d = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hf0, show d ≠ 6 by omega, show d ≠ 5 by omega, show d ≠ 4 by omega]
  have hGdeg : G.natDegree ≤ 3 := by
    by_cases hG0 : G = 0
    · simp [hG0]
    · have hnd : (D0poly δ * G).natDegree = 2 + G.natDegree := by
        rw [Polynomial.natDegree_mul (D0poly_monic δ).ne_zero hG0, D0poly_natDegree]
      rw [hG] at hHdeg
      omega
  refine ⟨G.coeff 0, G.coeff 1, G.coeff 2, G.coeff 3 - δ, ?_⟩
  rw [hG]
  congr 1
  ext d
  match d with
  | 0 => simp [Polynomial.coeff_X_pow]
  | 1 => simp [Polynomial.coeff_X_pow]
  | 2 => simp [Polynomial.coeff_X_pow]
  | 3 => simp [Polynomial.coeff_X_pow]
  | d + 4 =>
    have h0 : G.coeff (d + 4) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [Polynomial.coeff_X_pow, h0]

lemma deg4Map_X0 (f : Polynomial k) (δ l₀ l₁ : k) :
    deg4Map f δ l₀ l₁ (MvPolynomial.X 0) = Polynomial.C (gX0 f δ) * Polynomial.X := by
  simp [deg4Map, gX0]

lemma deg4Map_X1 (f : Polynomial k) (δ l₀ l₁ : k) :
    deg4Map f δ l₀ l₁ (MvPolynomial.X 1) = Polynomial.C (gX1 f δ) * Polynomial.X := by
  simp [deg4Map, gX1, gX0]

lemma deg4Map_X2 (f : Polynomial k) (δ l₀ l₁ : k) :
    deg4Map f δ l₀ l₁ (MvPolynomial.X 2) = Polynomial.C (gX2 f l₀ l₁) * Polynomial.X := by
  simp [deg4Map, gX2]

lemma deg4Map_X3 (f : Polynomial k) (δ l₀ l₁ : k) :
    deg4Map f δ l₀ l₁ (MvPolynomial.X 3) = Polynomial.C (gT f δ l₀ l₁) * Polynomial.X ^ 2 := by
  simp [deg4Map, gT, gX2, gX0]

lemma deg4Map_C (f : Polynomial k) (δ l₀ l₁ c : k) :
    deg4Map f δ l₀ l₁ (MvPolynomial.C c) =
      Polynomial.C (algebraMap k (HyperellipticCoordRing f) c) := by
  simp [deg4Map]

private lemma poly_deg4Rel2_pull {R : Type*} [CommRing R]
    (x0 x1 x2 t δ l0 l1 g0 g1 g2 g3d two : R) :
    (Polynomial.C x1 * Polynomial.X - Polynomial.C δ * (Polynomial.C x0 * Polynomial.X)) *
      (Polynomial.C t * Polynomial.X ^ 2) -
      (Polynomial.C two *
        (Polynomial.C l1 * (Polynomial.C x1 * Polynomial.X) +
          Polynomial.C l0 * (Polynomial.C x0 * Polynomial.X)) *
        (Polynomial.C x0 * Polynomial.X) * (Polynomial.C x2 * Polynomial.X) +
      Polynomial.C g3d * (Polynomial.C x1 * Polynomial.X) ^ 3 +
      Polynomial.C g2 * (Polynomial.C x1 * Polynomial.X) ^ 2 * (Polynomial.C x0 * Polynomial.X) +
      Polynomial.C g1 * (Polynomial.C x1 * Polynomial.X) * (Polynomial.C x0 * Polynomial.X) ^ 2 +
      Polynomial.C g0 * (Polynomial.C x0 * Polynomial.X) ^ 3) =
    Polynomial.C ((x1 - δ * x0) * t -
      (two * (l1 * x1 + l0 * x0) * x0 * x2 +
        g3d * x1 ^ 3 + g2 * x1 ^ 2 * x0 + g1 * x1 * x0 ^ 2 + g0 * x0 ^ 3)) *
      Polynomial.X ^ 3 := by
  simp only [map_sub, map_add, map_mul, map_pow, mul_pow]
  ring

private lemma poly_deg4Rel3_pull {R : Type*} [CommRing R]
    (x0 x1 x2 t δ l0 l1 g0 g1 g2 g3 two : R) :
    (Polynomial.C t * Polynomial.X ^ 2) ^ 2 -
      (Polynomial.C δ * (Polynomial.C t * Polynomial.X ^ 2) * (Polynomial.C x2 * Polynomial.X) ^ 2 +
      Polynomial.C two *
        (Polynomial.C l1 * (Polynomial.C x1 * Polynomial.X) +
          Polynomial.C l0 * (Polynomial.C x0 * Polynomial.X)) *
        (Polynomial.C x2 * Polynomial.X) ^ 3 +
      Polynomial.C g3 * (Polynomial.C x1 * Polynomial.X) ^ 2 * (Polynomial.C t * Polynomial.X ^ 2) +
      Polynomial.C g2 * (Polynomial.C x1 * Polynomial.X) * (Polynomial.C x0 * Polynomial.X) *
        (Polynomial.C t * Polynomial.X ^ 2) +
      Polynomial.C g1 * (Polynomial.C x0 * Polynomial.X) ^ 2 * (Polynomial.C t * Polynomial.X ^ 2) +
      Polynomial.C g0 * (Polynomial.C x0 * Polynomial.X) ^ 2 * (Polynomial.C x2 * Polynomial.X) ^ 2 -
      Polynomial.C two * (Polynomial.C x1 * Polynomial.X) ^ 2 *
        (Polynomial.C l1 * (Polynomial.C x1 * Polynomial.X) +
          Polynomial.C l0 * (Polynomial.C x0 * Polynomial.X)) *
        (Polynomial.C x2 * Polynomial.X) -
      Polynomial.C g0 * (Polynomial.C x1 * Polynomial.X) ^ 2 * (Polynomial.C x0 * Polynomial.X) ^ 2) =
    Polynomial.C (t ^ 2 -
      (δ * t * x2 ^ 2 + two * (l1 * x1 + l0 * x0) * x2 ^ 3 +
        g3 * x1 ^ 2 * t + g2 * x1 * x0 * t + g1 * x0 ^ 2 * t +
        g0 * x0 ^ 2 * x2 ^ 2 - two * x1 ^ 2 * (l1 * x1 + l0 * x0) * x2 -
        g0 * x1 ^ 2 * x0 ^ 2)) * Polynomial.X ^ 4 := by
  simp only [map_sub, map_add, map_mul, map_pow, mul_pow]
  ring

private lemma poly_C_X_comb {R : Type*} [CommRing R] (c₀ c₁ c₂ c₃ a b e : R) (m : ℕ) (hm : 1 ≤ m) :
    Polynomial.C c₀ * (Polynomial.C a * Polynomial.X) ^ (m + 1) +
    Polynomial.C c₁ * ((Polynomial.C b * Polynomial.X) * (Polynomial.C a * Polynomial.X) ^ m) +
    Polynomial.C c₂ * ((Polynomial.C b * Polynomial.X) ^ 2 * (Polynomial.C a * Polynomial.X) ^ (m - 1)) +
    Polynomial.C c₃ * ((Polynomial.C a * Polynomial.X) ^ (m - 1) * (Polynomial.C e * Polynomial.X ^ 2)) =
    Polynomial.C (c₀ * a ^ (m + 1) + c₁ * (b * a ^ m) + c₂ * (b ^ 2 * a ^ (m - 1)) +
      c₃ * (a ^ (m - 1) * e)) * Polynomial.X ^ (m + 1) := by
  simp only [mul_pow, map_add, map_mul, map_pow]
  have h1 : Polynomial.X ^ (m - 1) * Polynomial.X ^ 2 = (Polynomial.X : Polynomial R) ^ (m + 1) := by
    rw [← pow_add]; congr 1; omega
  have h2 : Polynomial.X ^ 2 * Polynomial.X ^ (m - 1) = (Polynomial.X : Polynomial R) ^ (m + 1) := by
    rw [← pow_add]; congr 1; omega
  have h3 : Polynomial.X * Polynomial.X ^ m = (Polynomial.X : Polynomial R) ^ (m + 1) := by
    rw [← pow_succ']
  calc
    Polynomial.C c₀ * (Polynomial.C a ^ (m + 1) * Polynomial.X ^ (m + 1)) +
      Polynomial.C c₁ * (Polynomial.C b * Polynomial.X * (Polynomial.C a ^ m * Polynomial.X ^ m)) +
      Polynomial.C c₂ * (Polynomial.C b ^ 2 * Polynomial.X ^ 2 * (Polynomial.C a ^ (m - 1) * Polynomial.X ^ (m - 1))) +
      Polynomial.C c₃ * (Polynomial.C a ^ (m - 1) * Polynomial.X ^ (m - 1) * (Polynomial.C e * Polynomial.X ^ 2))
      = Polynomial.C c₀ * Polynomial.C a ^ (m + 1) * Polynomial.X ^ (m + 1) +
        Polynomial.C c₁ * (Polynomial.C b * Polynomial.C a ^ m) * (Polynomial.X * Polynomial.X ^ m) +
        Polynomial.C c₂ * (Polynomial.C b ^ 2 * Polynomial.C a ^ (m - 1)) * (Polynomial.X ^ 2 * Polynomial.X ^ (m - 1)) +
        Polynomial.C c₃ * (Polynomial.C a ^ (m - 1) * Polynomial.C e) * (Polynomial.X ^ (m - 1) * Polynomial.X ^ 2) := by
          ring
    _ = (Polynomial.C c₀ * Polynomial.C a ^ (m + 1) +
        Polynomial.C c₁ * (Polynomial.C b * Polynomial.C a ^ m) +
        Polynomial.C c₂ * (Polynomial.C b ^ 2 * Polynomial.C a ^ (m - 1)) +
        Polynomial.C c₃ * (Polynomial.C a ^ (m - 1) * Polynomial.C e)) * Polynomial.X ^ (m + 1) := by
          rw [h1, h2, h3]; ring

lemma deg4Ideal_le_ker {f : Polynomial k} {δ l₀ l₁ g₀ g₁ g₂ g₃ : k}
    (hG : f - Lpoly l₀ l₁ ^ 2 - Polynomial.X ^ 2 * D0poly δ ^ 2 =
      D0poly δ * (Polynomial.C (g₃ + δ) * Polynomial.X ^ 3 +
        Polynomial.C g₂ * Polynomial.X ^ 2 +
        Polynomial.C g₁ * Polynomial.X + Polynomial.C g₀)) :
    deg4Ideal δ l₀ l₁ g₀ g₁ g₂ g₃ ≤ RingHom.ker (deg4Map f δ l₀ l₁).toRingHom := by
  let x := coordX f
  let y := coordY f
  let D := gX0 f δ
  let L : HyperellipticCoordRing f := algebraMap k _ l₀ + algebraMap k _ l₁ * x
  let z := gX2 f l₀ l₁
  let S := z ^ 2 - x ^ 2 * D ^ 2
  have hG_eval : y ^ 2 - L ^ 2 - x ^ 2 * D ^ 2 =
      D * (algebraMap k _ (g₃ + δ) * x ^ 3 + algebraMap k _ g₂ * x ^ 2 +
        algebraMap k _ g₁ * x + algebraMap k _ g₀) := by
    have h := congrArg (Polynomial.aeval x) hG
    simp only [D0poly, Lpoly, map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X,
      Polynomial.aeval_C] at h
    rw [← coordY_sq f] at h
    dsimp only [D, L, x, y, gX0]
    rw [map_add (algebraMap k (HyperellipticCoordRing f)) g₃ δ]
    exact h
  have hS_eq : S = 2 * L * z +
      D * (algebraMap k _ (g₃ + δ) * x ^ 3 + algebraMap k _ g₂ * x ^ 2 +
        algebraMap k _ g₁ * x + algebraMap k _ g₀) := by
    have hz : z = L + y := rfl
    have h1 : S = 2 * L * (L + y) + (y ^ 2 - L ^ 2 - x ^ 2 * D ^ 2) := by
      dsimp [S]; rw [hz]; ring
    rw [h1, hG_eval, hz]
  rw [deg4Ideal, Ideal.span_le]
  intro r hr
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  change deg4Map f δ l₀ l₁ r = 0
  rcases hr with rfl | rfl | rfl
  · unfold deg4Rel1
    simp only [map_sub, map_mul, map_pow, deg4Map_X0, deg4Map_X1, deg4Map_X2, deg4Map_X3,
      gX1, gT, Polynomial.C_mul, Polynomial.C_pow]
    ring
  · unfold deg4Rel2
    simp only [map_sub, map_add, map_mul, map_pow, deg4Map_X0, deg4Map_X1, deg4Map_X2, deg4Map_X3]
    simp only [deg4Map_C]
    rw [← Polynomial.C_add, ← map_add (algebraMap k (HyperellipticCoordRing f)) g₃ δ, poly_deg4Rel2_pull]
    have hcore : (gX1 f δ - algebraMap k _ δ * gX0 f δ) * gT f δ l₀ l₁ -
        (algebraMap k _ (2 : k) * (algebraMap k _ l₁ * gX1 f δ + algebraMap k _ l₀ * gX0 f δ) *
          gX0 f δ * gX2 f l₀ l₁ +
        algebraMap k _ (g₃ + δ) * gX1 f δ ^ 3 +
        algebraMap k _ g₂ * gX1 f δ ^ 2 * gX0 f δ +
        algebraMap k _ g₁ * gX1 f δ * gX0 f δ ^ 2 +
        algebraMap k _ g₀ * gX0 f δ ^ 3) = 0 := by
      have ht : gT f δ l₀ l₁ = x * S := rfl
      have hgx1 : gX1 f δ = x * D := rfl
      have hgx0 : gX0 f δ = D := rfl
      have hgx2 : gX2 f l₀ l₁ = z := rfl
      have hD_rel : x * (x - algebraMap k _ δ) = D := rfl
      rw [ht, hgx1, hgx0, hgx2, hS_eq]
      have h2 : algebraMap k (HyperellipticCoordRing f) (2 : k) = 2 := map_ofNat _ 2
      rw [h2]
      calc
        (x * D - algebraMap k _ δ * D) *
            (x * (2 * L * z + D * (algebraMap k _ (g₃ + δ) * x ^ 3 + algebraMap k _ g₂ * x ^ 2 +
              algebraMap k _ g₁ * x + algebraMap k _ g₀))) -
            (2 * (algebraMap k _ l₁ * (x * D) + algebraMap k _ l₀ * D) * D * z +
              algebraMap k _ (g₃ + δ) * (x * D) ^ 3 +
              algebraMap k _ g₂ * (x * D) ^ 2 * D +
              algebraMap k _ g₁ * (x * D) * D ^ 2 +
              algebraMap k _ g₀ * D ^ 3)
          = (x * (x - algebraMap k _ δ) - D) * D *
              (2 * L * z + D * (algebraMap k _ (g₃ + δ) * x ^ 3 + algebraMap k _ g₂ * x ^ 2 +
                algebraMap k _ g₁ * x + algebraMap k _ g₀)) := by
              dsimp [L]; ring
        _ = 0 := by rw [hD_rel, sub_self, zero_mul, zero_mul]
    rw [hcore, map_zero, zero_mul]
  · unfold deg4Rel3
    simp only [map_sub, map_add, map_mul, map_pow, deg4Map_X0, deg4Map_X1, deg4Map_X2, deg4Map_X3]
    simp only [deg4Map_C]
    rw [poly_deg4Rel3_pull]
    have hcore : gT f δ l₀ l₁ ^ 2 -
        (algebraMap k _ δ * gT f δ l₀ l₁ * gX2 f l₀ l₁ ^ 2 +
        algebraMap k _ (2 : k) * (algebraMap k _ l₁ * gX1 f δ + algebraMap k _ l₀ * gX0 f δ) *
          gX2 f l₀ l₁ ^ 3 +
        algebraMap k _ g₃ * gX1 f δ ^ 2 * gT f δ l₀ l₁ +
        algebraMap k _ g₂ * gX1 f δ * gX0 f δ * gT f δ l₀ l₁ +
        algebraMap k _ g₁ * gX0 f δ ^ 2 * gT f δ l₀ l₁ +
        algebraMap k _ g₀ * gX0 f δ ^ 2 * gX2 f l₀ l₁ ^ 2 -
        algebraMap k _ (2 : k) * gX1 f δ ^ 2 *
          (algebraMap k _ l₁ * gX1 f δ + algebraMap k _ l₀ * gX0 f δ) * gX2 f l₀ l₁ -
        algebraMap k _ g₀ * gX1 f δ ^ 2 * gX0 f δ ^ 2) = 0 := by
      have ht : gT f δ l₀ l₁ = x * S := rfl
      have hgx1 : gX1 f δ = x * D := rfl
      have hgx0 : gX0 f δ = D := rfl
      have hgx2 : gX2 f l₀ l₁ = z := rfl
      have h2 : algebraMap k (HyperellipticCoordRing f) (2 : k) = 2 := map_ofNat _ 2
      have hadd3 : algebraMap k (HyperellipticCoordRing f) (g₃ + δ) =
          algebraMap k _ g₃ + algebraMap k _ δ := map_add _ _ _
      have hx2 : x ^ 2 = D + algebraMap k _ δ * x := by
        have : D = x * (x - algebraMap k _ δ) := rfl
        rw [this]; ring
      rw [ht, hgx1, hgx0, hgx2, h2]
      have hLhom : algebraMap k _ l₁ * (x * D) + algebraMap k _ l₀ * D = D * L := by
        dsimp [L]; ring
      rw [hLhom]
      have hSdef : z ^ 2 - x ^ 2 * D ^ 2 = S := rfl
      have hT2 : (x * S) ^ 2 = D * S * S + algebraMap k _ δ * x * S * S := by
        calc (x * S) ^ 2 = x ^ 2 * (S * S) := by ring
          _ = (D + algebraMap k _ δ * x) * (S * S) := by rw [hx2]
          _ = D * S * S + algebraMap k _ δ * x * S * S := by ring
      rw [hT2]
      conv_lhs =>
        arg 1; arg 1; arg 2
        rw [hS_eq, hadd3]
      conv_lhs =>
        arg 1; arg 2; arg 2
        rw [← hSdef]
      calc
        D * S *
            (2 * L * z + D * ((algebraMap k _ g₃ + algebraMap k _ δ) * x ^ 3 +
              algebraMap k _ g₂ * x ^ 2 + algebraMap k _ g₁ * x + algebraMap k _ g₀)) +
          algebraMap k _ δ * x * S * (z ^ 2 - x ^ 2 * D ^ 2) -
          (algebraMap k _ δ * (x * S) * z ^ 2 +
            2 * (D * L) * z ^ 3 +
            algebraMap k _ g₃ * (x * D) ^ 2 * (x * S) +
            algebraMap k _ g₂ * (x * D) * D * (x * S) +
            algebraMap k _ g₁ * D ^ 2 * (x * S) +
            algebraMap k _ g₀ * D ^ 2 * z ^ 2 -
            2 * (x * D) ^ 2 * (D * L) * z -
            algebraMap k _ g₀ * (x * D) ^ 2 * D ^ 2)
          = (2 * D * L * z + algebraMap k _ g₀ * D ^ 2) * (S - (z ^ 2 - x ^ 2 * D ^ 2)) := by ring
        _ = 0 := by rw [hSdef, sub_self, mul_zero]
    rw [hcore, map_zero, zero_mul]

lemma deg4_elim (δ l₀ l₁ g₀ g₁ g₂ g₃ : k) :
    (MvPolynomial.X 1 - MvPolynomial.C δ * MvPolynomial.X 0) * (deg4Rel1 : MvPolynomial (Fin 4) k) -
      MvPolynomial.X 0 * deg4Rel2 δ l₀ l₁ g₀ g₁ g₂ g₃ =
      -embed3to4 (deg4Quartic δ l₀ l₁ g₀ g₁ g₂ g₃) := by
  simp only [deg4Rel1, deg4Rel2, deg4Quartic, embed3to4, map_sub, map_add, map_mul, map_pow,
    MvPolynomial.aeval_X, MvPolynomial.aeval_C, Matrix.cons_val, MvPolynomial.algebraMap_eq]
  ring

lemma deg4_quartic_mem_ideal (δ l₀ l₁ g₀ g₁ g₂ g₃ : k) :
    embed3to4 (deg4Quartic δ l₀ l₁ g₀ g₁ g₂ g₃) ∈ deg4Ideal δ l₀ l₁ g₀ g₁ g₂ g₃ := by
  have hR1 : (deg4Rel1 : MvPolynomial (Fin 4) k) ∈ deg4Ideal δ l₀ l₁ g₀ g₁ g₂ g₃ :=
    Ideal.subset_span (by simp)
  have hR2 : deg4Rel2 δ l₀ l₁ g₀ g₁ g₂ g₃ ∈ deg4Ideal δ l₀ l₁ g₀ g₁ g₂ g₃ :=
    Ideal.subset_span (by simp)
  have hneg : -embed3to4 (deg4Quartic δ l₀ l₁ g₀ g₁ g₂ g₃) ∈ deg4Ideal δ l₀ l₁ g₀ g₁ g₂ g₃ := by
    rw [← deg4_elim]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hR1) (Ideal.mul_mem_left _ _ hR2)
  simpa using Submodule.neg_mem _ hneg

lemma affineChart_expand (δ l₀ l₁ g₀ g₁ g₂ g₃ : k) :
    affineChartAt001 (deg4Quartic δ l₀ l₁ g₀ g₁ g₂ g₃) =
      MvPolynomial.monomial (Finsupp.single 1 2) (1 : k) -
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) δ -
      MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 1 1) (2 * l₁) -
      MvPolynomial.monomial (Finsupp.single 0 3) (2 * l₀) -
      MvPolynomial.monomial (Finsupp.single 1 4) 1 -
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 3) g₃ -
      MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 1 2) g₂ -
      MvPolynomial.monomial (Finsupp.single 0 3 + Finsupp.single 1 1) g₁ -
      MvPolynomial.monomial (Finsupp.single 0 4) g₀ := by
  simp only [affineChartAt001, deg4Quartic, map_sub, map_add, map_mul, map_pow,
    MvPolynomial.aeval_X, MvPolynomial.aeval_C, Matrix.cons_val, MvPolynomial.algebraMap_eq]
  have hmon : ∀ a b : ℕ, ∀ c : k,
      MvPolynomial.monomial (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b) c =
        MvPolynomial.C c * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b := fun a b c => by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul, mul_one]
  have hmon0 : ∀ a : ℕ, ∀ c : k,
      MvPolynomial.monomial (Finsupp.single (0 : Fin 2) a) c =
        MvPolynomial.C c * MvPolynomial.X 0 ^ a := fun a c => by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
  have hmon1 : ∀ b : ℕ, ∀ c : k,
      MvPolynomial.monomial (Finsupp.single (1 : Fin 2) b) c =
        MvPolynomial.C c * MvPolynomial.X 1 ^ b := fun b c => by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
  rw [hmon1 2 1, hmon 1 1 δ, hmon 2 1 (2 * l₁), hmon0 3 (2 * l₀), hmon1 4 1,
    hmon 1 3 g₃, hmon 2 2 g₂, hmon 3 1 g₁, hmon0 4 g₀]
  simp only [map_one, map_mul, map_ofNat]
  ring

lemma affineChart_coeff_eval (δ l₀ l₁ g₀ g₁ g₂ g₃ : k) (a b : ℕ)
    (m : Fin 2 →₀ ℕ) (hm0 : m 0 = a) (hm1 : m 1 = b) :
    let qAff := affineChartAt001 (deg4Quartic δ l₀ l₁ g₀ g₁ g₂ g₃)
    (a = 0 ∧ b = 0 → MvPolynomial.coeff m qAff = 0) ∧
    (a = 1 ∧ b = 0 → MvPolynomial.coeff m qAff = 0) ∧
    (a = 0 ∧ b = 1 → MvPolynomial.coeff m qAff = 0) ∧
    (a = 2 ∧ b = 0 → MvPolynomial.coeff m qAff = 0) ∧
    (a = 1 ∧ b = 1 → MvPolynomial.coeff m qAff = -δ) ∧
    (a = 0 ∧ b = 2 → MvPolynomial.coeff m qAff = 1) ∧
    (a = 3 ∧ b = 0 → MvPolynomial.coeff m qAff = -2 * l₀) := by
  have hiff : ∀ a' b' : ℕ,
      (Finsupp.single (0 : Fin 2) a' + Finsupp.single 1 b' = m) ↔ (a' = a ∧ b' = b) := by
    intro a' b'
    rw [Finsupp.ext_iff, Fin.forall_fin_two]
    simp [hm0, hm1]
  have hiff0 : ∀ a' : ℕ, (Finsupp.single (0 : Fin 2) a' = m) ↔ (a' = a ∧ 0 = b) := by
    intro a'
    rw [Finsupp.ext_iff, Fin.forall_fin_two]
    simp [hm0, hm1]
  have hiff1 : ∀ b' : ℕ, (Finsupp.single (1 : Fin 2) b' = m) ↔ (0 = a ∧ b' = b) := by
    intro b'
    rw [Finsupp.ext_iff, Fin.forall_fin_two]
    simp [hm0, hm1]
  have hexp := affineChart_expand δ l₀ l₁ g₀ g₁ g₂ g₃
  dsimp only
  rw [hexp]
  simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial, hiff, hiff0, hiff1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rintro ⟨rfl, rfl⟩
    simp
    try ring

def wt4 (d : Fin 4 →₀ ℕ) : ℕ :=
  d 0 + d 1 + d 2 + 2 * d 3

def IsCanon4 (d : Fin 4 →₀ ℕ) : Prop :=
  (d 3 = 0 ∧ d 1 ≤ 3) ∨ (d 3 = 1 ∧ d 0 = 0 ∧ d 1 = 0)

lemma wt4_add (a b : Fin 4 →₀ ℕ) : wt4 (a + b) = wt4 a + wt4 b := by
  simp only [wt4, Finsupp.add_apply]; omega

lemma support_wt4_le_of_poly {p : MvPolynomial (Fin 4) k} {m : ℕ}
    (hp : ∀ e ∈ p.support, wt4 e = m) :
    ∀ {q : MvPolynomial (Fin 4) k} {n : ℕ},
      (∀ e ∈ q.support, wt4 e = n) → ∀ e ∈ (p * q).support, wt4 e = m + n := by
  intro q n hq e he
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q he)
  rw [wt4_add, hp a ha, hq b hb]

lemma deg4_rhs3_support (δ l₀ l₁ g₀ g₁ g₂ g₃ : k) :
    let rhs3 := MvPolynomial.X 3 ^ 2 - deg4Rel3 δ l₀ l₁ g₀ g₁ g₂ g₃
    ∀ e ∈ rhs3.support, e 3 ≤ 1 ∧ wt4 e = 4 := by
  have hadd : ∀ (a b : MvPolynomial (Fin 4) k) (m : ℕ) (t : ℕ),
      (∀ e ∈ a.support, e 3 ≤ t ∧ wt4 e = m) → (∀ e ∈ b.support, e 3 ≤ t ∧ wt4 e = m) →
      ∀ e ∈ (a + b).support, e 3 ≤ t ∧ wt4 e = m := fun a b m t ha hb e he => by
    rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h | h
    · exact ha e h
    · exact hb e h
  have hsub : ∀ (a b : MvPolynomial (Fin 4) k) (m : ℕ) (t : ℕ),
      (∀ e ∈ a.support, e 3 ≤ t ∧ wt4 e = m) → (∀ e ∈ b.support, e 3 ≤ t ∧ wt4 e = m) →
      ∀ e ∈ (a - b).support, e 3 ≤ t ∧ wt4 e = m := fun a b m t ha hb e he => by
    rw [sub_eq_add_neg] at he
    rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h | h
    · exact ha e h
    · rw [MvPolynomial.support_neg] at h; exact hb e h
  have hmul : ∀ (a b : MvPolynomial (Fin 4) k) (m₁ m₂ t₁ t₂ : ℕ),
      (∀ e ∈ a.support, e 3 ≤ t₁ ∧ wt4 e = m₁) → (∀ e ∈ b.support, e 3 ≤ t₂ ∧ wt4 e = m₂) →
      ∀ e ∈ (a * b).support, e 3 ≤ t₁ + t₂ ∧ wt4 e = m₁ + m₂ := fun a b m₁ m₂ t₁ t₂ ha hb e he => by
    obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul a b he)
    exact ⟨by simp; linarith [(ha e₁ he₁).1, (hb e₂ he₂).1], by rw [wt4_add, (ha e₁ he₁).2, (hb e₂ he₂).2]⟩
  have hC : ∀ c : k, ∀ e ∈ (MvPolynomial.C c : MvPolynomial (Fin 4) k).support,
      e 3 ≤ 0 ∧ wt4 e = 0 := fun c e he => by
    rw [mv_support_C c he]; simp [wt4]
  have hX0 : ∀ e ∈ (MvPolynomial.X 0 : MvPolynomial (Fin 4) k).support, e 3 ≤ 0 ∧ wt4 e = 1 :=
    fun e he => by rw [mv_support_X 0 he]; simp [wt4]
  have hX1 : ∀ e ∈ (MvPolynomial.X 1 : MvPolynomial (Fin 4) k).support, e 3 ≤ 0 ∧ wt4 e = 1 :=
    fun e he => by rw [mv_support_X 1 he]; simp [wt4]
  have hX2 : ∀ e ∈ (MvPolynomial.X 2 : MvPolynomial (Fin 4) k).support, e 3 ≤ 0 ∧ wt4 e = 1 :=
    fun e he => by rw [mv_support_X 2 he]; simp [wt4]
  have hX3 : ∀ e ∈ (MvPolynomial.X 3 : MvPolynomial (Fin 4) k).support, e 3 ≤ 1 ∧ wt4 e = 2 :=
    fun e he => by rw [mv_support_X 3 he]; simp [wt4]
  have hX0_2 : ∀ e ∈ (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 4) k).support, e 3 ≤ 0 ∧ wt4 e = 2 := by
    rw [sq]; exact hmul _ _ 1 1 0 0 hX0 hX0
  have hX1_2 : ∀ e ∈ (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 4) k).support, e 3 ≤ 0 ∧ wt4 e = 2 := by
    rw [sq]; exact hmul _ _ 1 1 0 0 hX1 hX1
  have hX2_2 : ∀ e ∈ (MvPolynomial.X 2 ^ 2 : MvPolynomial (Fin 4) k).support, e 3 ≤ 0 ∧ wt4 e = 2 := by
    rw [sq]; exact hmul _ _ 1 1 0 0 hX2 hX2
  have hX2_3 : ∀ e ∈ (MvPolynomial.X 2 ^ 3 : MvPolynomial (Fin 4) k).support, e 3 ≤ 0 ∧ wt4 e = 3 := by
    rw [pow_succ]; exact hmul _ _ 2 1 0 0 hX2_2 hX2
  have hL : ∀ e ∈ (MvPolynomial.C l₁ * MvPolynomial.X 1 + MvPolynomial.C l₀ * MvPolynomial.X 0 :
      MvPolynomial (Fin 4) k).support, e 3 ≤ 0 ∧ wt4 e = 1 :=
    hadd _ _ 1 0 (hmul _ _ 0 1 0 0 (hC _) hX1) (hmul _ _ 0 1 0 0 (hC _) hX0)
  have hweaken : ∀ {p : MvPolynomial (Fin 4) k}, (∀ e ∈ p.support, e 3 ≤ 0 ∧ wt4 e = 4) →
      ∀ e ∈ p.support, e 3 ≤ 1 ∧ wt4 e = 4 := fun hp e he => ⟨by linarith [(hp e he).1], (hp e he).2⟩
  have hrhs_eq : MvPolynomial.X 3 ^ 2 - deg4Rel3 δ l₀ l₁ g₀ g₁ g₂ g₃ =
      MvPolynomial.C δ * MvPolynomial.X 3 * MvPolynomial.X 2 ^ 2 +
      MvPolynomial.C (2 : k) * (MvPolynomial.C l₁ * MvPolynomial.X 1 + MvPolynomial.C l₀ * MvPolynomial.X 0) *
        MvPolynomial.X 2 ^ 3 +
      MvPolynomial.C g₃ * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 3 +
      MvPolynomial.C g₂ * MvPolynomial.X 1 * MvPolynomial.X 0 * MvPolynomial.X 3 +
      MvPolynomial.C g₁ * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 3 +
      MvPolynomial.C g₀ * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 ^ 2 -
      MvPolynomial.C (2 : k) * MvPolynomial.X 1 ^ 2 *
        (MvPolynomial.C l₁ * MvPolynomial.X 1 + MvPolynomial.C l₀ * MvPolynomial.X 0) * MvPolynomial.X 2 -
      MvPolynomial.C g₀ * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 0 ^ 2 := by
    unfold deg4Rel3; ring
  dsimp only
  rw [hrhs_eq]
  apply hsub _ _ 4 1
  · apply hsub _ _ 4 1
    · apply hadd _ _ 4 1
      · apply hadd _ _ 4 1
        · apply hadd _ _ 4 1
          · apply hadd _ _ 4 1
            · apply hadd _ _ 4 1
              · exact hmul _ _ 2 2 1 0 (hmul _ _ 0 2 0 1 (hC _) hX3) hX2_2
              · exact hweaken (hmul _ _ 1 3 0 0 (hmul _ _ 0 1 0 0 (hC _) hL) hX2_3)
            · exact hmul _ _ 2 2 0 1 (hmul _ _ 0 2 0 0 (hC _) hX1_2) hX3
          · exact hmul _ _ 2 2 0 1 (hmul _ _ 1 1 0 0 (hmul _ _ 0 1 0 0 (hC _) hX1) hX0) hX3
        · exact hmul _ _ 2 2 0 1 (hmul _ _ 0 2 0 0 (hC _) hX0_2) hX3
      · exact hweaken (hmul _ _ 2 2 0 0 (hmul _ _ 0 2 0 0 (hC _) hX0_2) hX2_2)
    · exact hweaken (hmul _ _ 3 1 0 0 (hmul _ _ 2 1 0 0 (hmul _ _ 0 2 0 0 (hC _) hX1_2) hL) hX2)
  · exact hweaken (hmul _ _ 2 2 0 0 (hmul _ _ 0 2 0 0 (hC _) hX1_2) hX0_2)

lemma deg4_rhsQ_support (δ l₀ l₁ g₀ g₁ g₂ g₃ : k) :
    let rhsQ := MvPolynomial.X 1 ^ 4 + embed3to4 (deg4Quartic δ l₀ l₁ g₀ g₁ g₂ g₃)
    ∀ e ∈ rhsQ.support, e 3 = 0 ∧ e 1 ≤ 3 ∧ wt4 e = 4 := by
  have hadd : ∀ (a b : MvPolynomial (Fin 4) k) (m bnd : ℕ),
      (∀ e ∈ a.support, e 3 = 0 ∧ e 1 ≤ bnd ∧ wt4 e = m) →
      (∀ e ∈ b.support, e 3 = 0 ∧ e 1 ≤ bnd ∧ wt4 e = m) →
      ∀ e ∈ (a + b).support, e 3 = 0 ∧ e 1 ≤ bnd ∧ wt4 e = m := fun a b m bnd ha hb e he => by
    rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h | h
    · exact ha e h
    · exact hb e h
  have hsub : ∀ (a b : MvPolynomial (Fin 4) k) (m bnd : ℕ),
      (∀ e ∈ a.support, e 3 = 0 ∧ e 1 ≤ bnd ∧ wt4 e = m) →
      (∀ e ∈ b.support, e 3 = 0 ∧ e 1 ≤ bnd ∧ wt4 e = m) →
      ∀ e ∈ (a - b).support, e 3 = 0 ∧ e 1 ≤ bnd ∧ wt4 e = m := fun a b m bnd ha hb e he => by
    rw [sub_eq_add_neg] at he
    rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h | h
    · exact ha e h
    · rw [MvPolynomial.support_neg] at h; exact hb e h
  have hmul : ∀ (a b : MvPolynomial (Fin 4) k) (m₁ m₂ b₁ b₂ : ℕ),
      (∀ e ∈ a.support, e 3 = 0 ∧ e 1 ≤ b₁ ∧ wt4 e = m₁) →
      (∀ e ∈ b.support, e 3 = 0 ∧ e 1 ≤ b₂ ∧ wt4 e = m₂) →
      ∀ e ∈ (a * b).support, e 3 = 0 ∧ e 1 ≤ b₁ + b₂ ∧ wt4 e = m₁ + m₂ :=
    fun a b m₁ m₂ b₁ b₂ ha hb e he => by
      obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul a b he)
      exact ⟨by simp [(ha e₁ he₁).1, (hb e₂ he₂).1],
        by simp; linarith [(ha e₁ he₁).2.1, (hb e₂ he₂).2.1],
        by rw [wt4_add, (ha e₁ he₁).2.2, (hb e₂ he₂).2.2]⟩
  have hC : ∀ c : k, ∀ e ∈ (MvPolynomial.C c : MvPolynomial (Fin 4) k).support,
      e 3 = 0 ∧ e 1 ≤ 0 ∧ wt4 e = 0 := fun c e he => by rw [mv_support_C c he]; simp [wt4]
  have hX0 : ∀ e ∈ (MvPolynomial.X 0 : MvPolynomial (Fin 4) k).support,
      e 3 = 0 ∧ e 1 ≤ 0 ∧ wt4 e = 1 := fun e he => by rw [mv_support_X 0 he]; simp [wt4]
  have hX1 : ∀ e ∈ (MvPolynomial.X 1 : MvPolynomial (Fin 4) k).support,
      e 3 = 0 ∧ e 1 ≤ 1 ∧ wt4 e = 1 := fun e he => by rw [mv_support_X 1 he]; simp [wt4]
  have hX2 : ∀ e ∈ (MvPolynomial.X 2 : MvPolynomial (Fin 4) k).support,
      e 3 = 0 ∧ e 1 ≤ 0 ∧ wt4 e = 1 := fun e he => by rw [mv_support_X 2 he]; simp [wt4]
  have hW : ∀ {p : MvPolynomial (Fin 4) k} {b₁ b₂ : ℕ}, b₁ ≤ b₂ →
      (∀ e ∈ p.support, e 3 = 0 ∧ e 1 ≤ b₁ ∧ wt4 e = 4) →
      ∀ e ∈ p.support, e 3 = 0 ∧ e 1 ≤ b₂ ∧ wt4 e = 4 :=
    fun hle hp e he => ⟨(hp e he).1, le_trans (hp e he).2.1 hle, (hp e he).2.2⟩
  have hX0_2 : ∀ e ∈ (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 4) k).support,
      e 3 = 0 ∧ e 1 ≤ 0 ∧ wt4 e = 2 := by rw [sq]; exact hmul _ _ 1 1 0 0 hX0 hX0
  have hX0_3 : ∀ e ∈ (MvPolynomial.X 0 ^ 3 : MvPolynomial (Fin 4) k).support,
      e 3 = 0 ∧ e 1 ≤ 0 ∧ wt4 e = 3 := by rw [pow_succ]; exact hmul _ _ 2 1 0 0 hX0_2 hX0
  have hX0_4 : ∀ e ∈ (MvPolynomial.X 0 ^ 4 : MvPolynomial (Fin 4) k).support,
      e 3 = 0 ∧ e 1 ≤ 0 ∧ wt4 e = 4 := by rw [pow_succ]; exact hmul _ _ 3 1 0 0 hX0_3 hX0
  have hX1_2 : ∀ e ∈ (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 4) k).support,
      e 3 = 0 ∧ e 1 ≤ 2 ∧ wt4 e = 2 := by rw [sq]; exact hmul _ _ 1 1 1 1 hX1 hX1
  have hX1_3 : ∀ e ∈ (MvPolynomial.X 1 ^ 3 : MvPolynomial (Fin 4) k).support,
      e 3 = 0 ∧ e 1 ≤ 3 ∧ wt4 e = 3 := by rw [pow_succ]; exact hmul _ _ 2 1 2 1 hX1_2 hX1
  have hX2_2 : ∀ e ∈ (MvPolynomial.X 2 ^ 2 : MvPolynomial (Fin 4) k).support,
      e 3 = 0 ∧ e 1 ≤ 0 ∧ wt4 e = 2 := by rw [sq]; exact hmul _ _ 1 1 0 0 hX2 hX2
  have hL : ∀ e ∈ (MvPolynomial.C l₁ * MvPolynomial.X 1 + MvPolynomial.C l₀ * MvPolynomial.X 0 :
      MvPolynomial (Fin 4) k).support, e 3 = 0 ∧ e 1 ≤ 1 ∧ wt4 e = 1 :=
    hadd _ _ 1 1 (hmul _ _ 0 1 0 1 (hC _) hX1)
      (fun e he => by have h := hmul _ _ 0 1 0 0 (hC _) hX0 e he; exact ⟨h.1, by omega, h.2.2⟩)
  have hX1d : ∀ e ∈ (MvPolynomial.X 1 - MvPolynomial.C δ * MvPolynomial.X 0 :
      MvPolynomial (Fin 4) k).support, e 3 = 0 ∧ e 1 ≤ 1 ∧ wt4 e = 1 :=
    hsub _ _ 1 1 hX1
      (fun e he => by have h := hmul _ _ 0 1 0 0 (hC _) hX0 e he; exact ⟨h.1, by omega, h.2.2⟩)
  have hrhs_eq : MvPolynomial.X 1 ^ 4 + embed3to4 (deg4Quartic δ l₀ l₁ g₀ g₁ g₂ g₃) =
      MvPolynomial.X 1 * (MvPolynomial.X 1 - MvPolynomial.C δ * MvPolynomial.X 0) * MvPolynomial.X 2 ^ 2 -
      MvPolynomial.C (2 : k) * (MvPolynomial.C l₁ * MvPolynomial.X 1 + MvPolynomial.C l₀ * MvPolynomial.X 0) *
        MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 -
      (MvPolynomial.C g₃ * MvPolynomial.X 1 ^ 3 * MvPolynomial.X 0 +
        MvPolynomial.C g₂ * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C g₁ * MvPolynomial.X 1 * MvPolynomial.X 0 ^ 3 +
        MvPolynomial.C g₀ * MvPolynomial.X 0 ^ 4) := by
    simp only [embed3to4, deg4Quartic, map_sub, map_add, map_mul, map_pow,
      MvPolynomial.aeval_X, MvPolynomial.aeval_C, Matrix.cons_val, MvPolynomial.algebraMap_eq]
    ring
  dsimp only
  rw [hrhs_eq]
  apply hsub _ _ 4 3
  · apply hsub _ _ 4 3
    · exact hW (by decide : 2 ≤ 3) (hmul _ _ 2 2 2 0 (hmul _ _ 1 1 1 1 hX1 hX1d) hX2_2)
    · exact hW (by decide : 1 ≤ 3)
        (hmul _ _ 3 1 1 0 (hmul _ _ 1 2 1 0 (hmul _ _ 0 1 0 1 (hC _) hL) hX0_2) hX2)
  · apply hadd _ _ 4 3
    · apply hadd _ _ 4 3
      · apply hadd _ _ 4 3
        · exact hmul _ _ 3 1 3 0 (hmul _ _ 0 3 0 3 (hC _) hX1_3) hX0
        · exact hW (by decide : 2 ≤ 3) (hmul _ _ 2 2 2 0 (hmul _ _ 0 2 0 2 (hC _) hX1_2) hX0_2)
      · exact hW (by decide : 1 ≤ 3) (hmul _ _ 1 3 1 0 (hmul _ _ 0 1 0 1 (hC _) hX1) hX0_3)
    · exact hW (by decide : 0 ≤ 3) (hmul _ _ 0 4 0 0 (hC _) hX0_4)

lemma exists_canon4_equiv (δ l₀ l₁ g₀ g₁ g₂ g₃ : k) (p : MvPolynomial (Fin 4) k) :
    ∃ q : MvPolynomial (Fin 4) k,
      p - q ∈ deg4Ideal δ l₀ l₁ g₀ g₁ g₂ g₃ ∧
      (∀ e ∈ q.support, IsCanon4 e) ∧
      (∀ n : ℕ, (∀ d ∈ p.support, wt4 d = n) → ∀ e ∈ q.support, wt4 e = n) := by
  let I := deg4Ideal δ l₀ l₁ g₀ g₁ g₂ g₃
  have hR1 : (deg4Rel1 : MvPolynomial (Fin 4) k) ∈ I := Ideal.subset_span (by simp)
  have hR2 : deg4Rel2 δ l₀ l₁ g₀ g₁ g₂ g₃ ∈ I := Ideal.subset_span (by simp)
  have hR3 : deg4Rel3 δ l₀ l₁ g₀ g₁ g₂ g₃ ∈ I := Ideal.subset_span (by simp)
  have hQ : embed3to4 (deg4Quartic δ l₀ l₁ g₀ g₁ g₂ g₃) ∈ I := deg4_quartic_mem_ideal _ _ _ _ _ _ _
  -- Step 1: reduce T-degree to <= 1 preserving weight
  have stepT : ∀ m : ℕ, ∀ d : Fin 4 →₀ ℕ, d 3 ≤ m →
      ∃ q : MvPolynomial (Fin 4) k,
        MvPolynomial.monomial d (1 : k) - q ∈ I ∧
        ∀ e ∈ q.support, e 3 ≤ 1 ∧ wt4 e = wt4 d := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro d hdm
      by_cases hle : d 3 ≤ 1
      · exact ⟨MvPolynomial.monomial d 1, by simp, fun e he => by
          have := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)
          rw [this]; exact ⟨hle, rfl⟩⟩
      · let d' := d - Finsupp.single 3 2
        have hd_eq : d = d' + Finsupp.single 3 2 := by
          ext i; fin_cases i <;> simp [d', Finsupp.single_apply] <;> omega
        have hmon : MvPolynomial.monomial d (1 : k) =
            MvPolynomial.monomial d' 1 * MvPolynomial.X 3 ^ 2 := by
          rw [hd_eq, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
        let rhs3 := MvPolynomial.X 3 ^ 2 - deg4Rel3 δ l₀ l₁ g₀ g₁ g₂ g₃
        have hrhs := deg4_rhs3_support δ l₀ l₁ g₀ g₁ g₂ g₃
        have hstep : ∀ u ∈ rhs3.support, ∃ q : MvPolynomial (Fin 4) k,
            MvPolynomial.monomial (d' + u) (1 : k) - q ∈ I ∧
            ∀ e ∈ q.support, e 3 ≤ 1 ∧ wt4 e = wt4 d := by
          intro u hu
          have hu' := hrhs u hu
          have hd'3 : (d' + u) 3 < m := by simp [d', Finsupp.single_apply]; omega
          obtain ⟨q, hqm, hqs⟩ := ih ((d' + u) 3) hd'3 (d' + u) le_rfl
          refine ⟨q, hqm, fun e he => ?_⟩
          have he' := hqs e he
          refine ⟨he'.1, he'.2.trans ?_⟩
          rw [wt4_add, hu'.2, hd_eq, wt4_add]
          simp [wt4]
        choose qf hqf_mem hqf_supp using hstep
        let qtot := ∑ u ∈ rhs3.support.attach, MvPolynomial.C (rhs3.coeff u.1) * qf u.1 u.2
        refine ⟨qtot, ?_, ?_⟩
        · have hrhs_eq : MvPolynomial.monomial d' (1 : k) * rhs3 =
              ∑ u ∈ rhs3.support.attach, MvPolynomial.C (rhs3.coeff u.1) * MvPolynomial.monomial (d' + u.1) 1 := by
            conv_lhs => rw [rhs3.as_sum, ← Finset.sum_attach]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [MvPolynomial.monomial_mul, one_mul, MvPolynomial.C_mul_monomial, mul_one]
          have hsub : MvPolynomial.monomial d' (1 : k) * rhs3 - qtot ∈ I := by
            rw [hrhs_eq]
            dsimp [qtot]
            rw [← Finset.sum_sub_distrib]
            apply Ideal.sum_mem
            intro u _
            rw [← mul_sub]
            exact Ideal.mul_mem_left _ _ (hqf_mem u.1 u.2)
          have htot : MvPolynomial.monomial d (1 : k) - qtot =
              MvPolynomial.monomial d' 1 * deg4Rel3 δ l₀ l₁ g₀ g₁ g₂ g₃ +
              (MvPolynomial.monomial d' 1 * rhs3 - qtot) := by
            rw [hmon]; dsimp [rhs3]; ring
          rw [htot]
          exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hR3) hsub
        · intro e he
          obtain ⟨⟨u, hu⟩, _, heu⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum he)
          obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ heu)
          rw [mv_support_C _ ha]
          simpa using hqf_supp u hu b hb
  -- Step 2: given d 3 <= 1, eliminate X0*T and X1*T
  have stepX01T : ∀ d : Fin 4 →₀ ℕ, d 3 ≤ 1 →
      ∃ q : MvPolynomial (Fin 4) k,
        MvPolynomial.monomial d (1 : k) - q ∈ I ∧
        ∀ e ∈ q.support, (e 3 = 0 ∨ (e 3 = 1 ∧ e 0 = 0 ∧ e 1 = 0)) ∧ wt4 e = wt4 d := by
    intro d hd3
    by_cases h30 : d 3 = 0
    · exact ⟨MvPolynomial.monomial d 1, by simp, fun e he => by
        rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)]
        exact ⟨Or.inl h30, rfl⟩⟩
    · have h31 : d 3 = 1 := by omega
      by_cases h0 : 1 ≤ d 0
      · let d' := d - Finsupp.single 0 1 - Finsupp.single 3 1
        have hd_eq : d = d' + (Finsupp.single 0 1 + Finsupp.single 3 1) := by
          ext i; fin_cases i <;> simp [d', Finsupp.single_apply] <;> omega
        let rhs1 : MvPolynomial (Fin 4) k := MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 1 ^ 3
        refine ⟨MvPolynomial.monomial d' 1 * rhs1, ?_, ?_⟩
        · have hEq : MvPolynomial.monomial d (1 : k) - MvPolynomial.monomial d' 1 * rhs1 =
              MvPolynomial.monomial d' 1 * deg4Rel1 := by
            have hm : MvPolynomial.monomial d (1 : k) =
                MvPolynomial.monomial d' 1 * (MvPolynomial.X 0 * MvPolynomial.X 3) := by
              rw [hd_eq, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
                MvPolynomial.monomial_mul, one_mul]
            rw [hm]; dsimp [deg4Rel1, rhs1]; ring
          rw [hEq]; exact Ideal.mul_mem_left _ _ hR1
        · intro e he
          obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ he)
          rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ha)]
          have hb_prop : b 3 = 0 ∧ wt4 b = 3 := by
            have h12 : ∀ u ∈ (MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 : MvPolynomial (Fin 4) k).support,
                u 3 = 0 ∧ wt4 u = 3 := by
              intro u hu
              have hX : (MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 : MvPolynomial (Fin 4) k) =
                  MvPolynomial.monomial (Finsupp.single 1 1 + Finsupp.single 2 2) 1 := by
                rw [MvPolynomial.X, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
              rw [hX] at hu
              rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hu)]
              simp [wt4]
            have h13 : ∀ u ∈ (MvPolynomial.X 1 ^ 3 : MvPolynomial (Fin 4) k).support,
                u 3 = 0 ∧ wt4 u = 3 := by
              intro u hu
              rw [MvPolynomial.X_pow_eq_monomial] at hu
              rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hu)]
              simp [wt4]
            dsimp [rhs1] at hb
            rw [sub_eq_add_neg] at hb
            rcases Finset.mem_union.mp (MvPolynomial.support_add hb) with h | h
            · exact h12 b h
            · rw [MvPolynomial.support_neg] at h; exact h13 b h
          have hd'3 : d' 3 = 0 := by simp [d', Finsupp.single_apply]; omega
          refine ⟨Or.inl (by simp [hd'3, hb_prop.1]), ?_⟩
          rw [wt4_add, hb_prop.2, hd_eq, wt4_add]; simp [wt4]
      · by_cases h1 : 1 ≤ d 1
        · let d' := d - Finsupp.single 1 1 - Finsupp.single 3 1
          have hd_eq : d = d' + (Finsupp.single 1 1 + Finsupp.single 3 1) := by
            ext i; fin_cases i <;> simp [d', Finsupp.single_apply] <;> omega
          let rel12 := deg4Rel2 δ l₀ l₁ g₀ g₁ g₂ g₃ + MvPolynomial.C δ * deg4Rel1
          have hrel12 : rel12 ∈ I := Ideal.add_mem _ hR2 (Ideal.mul_mem_left _ _ hR1)
          let rhs2 := MvPolynomial.X 1 * MvPolynomial.X 3 - rel12
          refine ⟨MvPolynomial.monomial d' 1 * rhs2, ?_, ?_⟩
          · have hEq : MvPolynomial.monomial d (1 : k) - MvPolynomial.monomial d' 1 * rhs2 =
                MvPolynomial.monomial d' 1 * rel12 := by
              have hm : MvPolynomial.monomial d (1 : k) =
                  MvPolynomial.monomial d' 1 * (MvPolynomial.X 1 * MvPolynomial.X 3) := by
                rw [hd_eq, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
                  MvPolynomial.monomial_mul, one_mul]
              rw [hm]; dsimp [rhs2]; ring
            rw [hEq]; exact Ideal.mul_mem_left _ _ hrel12
          · intro e he
            obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ he)
            rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ha)]
            have hrhs2_eq : rhs2 =
                MvPolynomial.C (2 : k) * (MvPolynomial.C l₁ * MvPolynomial.X 1 + MvPolynomial.C l₀ * MvPolynomial.X 0) *
                  MvPolynomial.X 0 * MvPolynomial.X 2 +
                MvPolynomial.C (g₃ + δ) * MvPolynomial.X 1 ^ 3 +
                MvPolynomial.C g₂ * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 0 +
                MvPolynomial.C g₁ * MvPolynomial.X 1 * MvPolynomial.X 0 ^ 2 +
                MvPolynomial.C g₀ * MvPolynomial.X 0 ^ 3 +
                MvPolynomial.C δ * (MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 1 ^ 3) := by
              dsimp [rhs2, rel12, deg4Rel1, deg4Rel2]; ring
            have hb_prop : b 3 = 0 ∧ wt4 b = 3 := by
              have ha_fn : ∀ (u v : MvPolynomial (Fin 4) k) (w : ℕ),
                  (∀ s ∈ u.support, s 3 = 0 ∧ wt4 s = w) → (∀ s ∈ v.support, s 3 = 0 ∧ wt4 s = w) →
                  ∀ s ∈ (u + v).support, s 3 = 0 ∧ wt4 s = w := fun u v w hu hv s hs => by
                rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h | h
                · exact hu s h
                · exact hv s h
              have hs_fn : ∀ (u v : MvPolynomial (Fin 4) k) (w : ℕ),
                  (∀ s ∈ u.support, s 3 = 0 ∧ wt4 s = w) → (∀ s ∈ v.support, s 3 = 0 ∧ wt4 s = w) →
                  ∀ s ∈ (u - v).support, s 3 = 0 ∧ wt4 s = w := fun u v w hu hv s hs => by
                rw [sub_eq_add_neg] at hs
                rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h | h
                · exact hu s h
                · rw [MvPolynomial.support_neg] at h; exact hv s h
              have hm_fn : ∀ (u v : MvPolynomial (Fin 4) k) (w₁ w₂ : ℕ),
                  (∀ s ∈ u.support, s 3 = 0 ∧ wt4 s = w₁) → (∀ s ∈ v.support, s 3 = 0 ∧ wt4 s = w₂) →
                  ∀ s ∈ (u * v).support, s 3 = 0 ∧ wt4 s = w₁ + w₂ := fun u v w₁ w₂ hu hv s hs => by
                obtain ⟨s₁, hs₁, s₂, hs₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul u v hs)
                exact ⟨by simp [(hu s₁ hs₁).1, (hv s₂ hs₂).1], by rw [wt4_add, (hu s₁ hs₁).2, (hv s₂ hs₂).2]⟩
              have hC0 : ∀ c : k, ∀ s ∈ (MvPolynomial.C c : MvPolynomial (Fin 4) k).support,
                  s 3 = 0 ∧ wt4 s = 0 := fun c s hs => by rw [mv_support_C c hs]; simp [wt4]
              have h0s : ∀ s ∈ (MvPolynomial.X 0 : MvPolynomial (Fin 4) k).support, s 3 = 0 ∧ wt4 s = 1 :=
                fun s hs => by rw [mv_support_X 0 hs]; simp [wt4]
              have h1s : ∀ s ∈ (MvPolynomial.X 1 : MvPolynomial (Fin 4) k).support, s 3 = 0 ∧ wt4 s = 1 :=
                fun s hs => by rw [mv_support_X 1 hs]; simp [wt4]
              have h2s : ∀ s ∈ (MvPolynomial.X 2 : MvPolynomial (Fin 4) k).support, s 3 = 0 ∧ wt4 s = 1 :=
                fun s hs => by rw [mv_support_X 2 hs]; simp [wt4]
              have h02 : ∀ s ∈ (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 4) k).support,
                  s 3 = 0 ∧ wt4 s = 2 := by rw [sq]; exact hm_fn _ _ 1 1 h0s h0s
              have h03 : ∀ s ∈ (MvPolynomial.X 0 ^ 3 : MvPolynomial (Fin 4) k).support,
                  s 3 = 0 ∧ wt4 s = 3 := by rw [pow_succ]; exact hm_fn _ _ 2 1 h02 h0s
              have h12 : ∀ s ∈ (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 4) k).support,
                  s 3 = 0 ∧ wt4 s = 2 := by rw [sq]; exact hm_fn _ _ 1 1 h1s h1s
              have h13 : ∀ s ∈ (MvPolynomial.X 1 ^ 3 : MvPolynomial (Fin 4) k).support,
                  s 3 = 0 ∧ wt4 s = 3 := by rw [pow_succ]; exact hm_fn _ _ 2 1 h12 h1s
              have h22 : ∀ s ∈ (MvPolynomial.X 2 ^ 2 : MvPolynomial (Fin 4) k).support,
                  s 3 = 0 ∧ wt4 s = 2 := by rw [sq]; exact hm_fn _ _ 1 1 h2s h2s
              have hLs : ∀ s ∈ (MvPolynomial.C l₁ * MvPolynomial.X 1 +
                  MvPolynomial.C l₀ * MvPolynomial.X 0 : MvPolynomial (Fin 4) k).support,
                  s 3 = 0 ∧ wt4 s = 1 :=
                ha_fn _ _ 1 (hm_fn _ _ 0 1 (hC0 l₁) h1s) (hm_fn _ _ 0 1 (hC0 l₀) h0s)
              rw [hrhs2_eq] at hb
              refine (ha_fn _ _ 3 ?_ ?_) b hb
              · refine ha_fn _ _ 3 ?_ (hm_fn _ _ 0 3 (hC0 _) h03)
                refine ha_fn _ _ 3 ?_ (hm_fn _ _ 1 2 (hm_fn _ _ 0 1 (hC0 _) h1s) h02)
                refine ha_fn _ _ 3 ?_ (hm_fn _ _ 2 1 (hm_fn _ _ 0 2 (hC0 _) h12) h0s)
                refine ha_fn _ _ 3 ?_ (hm_fn _ _ 0 3 (hC0 _) h13)
                exact hm_fn _ _ 2 1 (hm_fn _ _ 1 1 (hm_fn _ _ 0 1 (hC0 _) hLs) h0s) h2s
              · exact hm_fn _ _ 0 3 (hC0 _) (hs_fn _ _ 3 (hm_fn _ _ 1 2 h1s h22) h13)
            have hd'3 : d' 3 = 0 := by simp [d', Finsupp.single_apply]; omega
            refine ⟨Or.inl (by simp [hd'3, hb_prop.1]), ?_⟩
            rw [wt4_add, hb_prop.2, hd_eq, wt4_add]; simp [wt4]
        · exact ⟨MvPolynomial.monomial d 1, by simp, fun e he => by
            rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)]
            exact ⟨Or.inr ⟨h31, by omega, by omega⟩, rfl⟩⟩
  -- Step 3: given d 3 = 0, reduce d 1 to <= 3 using Q
  have stepX1 : ∀ m : ℕ, ∀ d : Fin 4 →₀ ℕ, d 3 = 0 → d 1 ≤ m →
      ∃ q : MvPolynomial (Fin 4) k,
        MvPolynomial.monomial d (1 : k) - q ∈ I ∧
        ∀ e ∈ q.support, e 3 = 0 ∧ e 1 ≤ 3 ∧ wt4 e = wt4 d := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro d hd3 hd1
      by_cases hle : d 1 ≤ 3
      · exact ⟨MvPolynomial.monomial d 1, by simp, fun e he => by
          rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)]
          exact ⟨hd3, hle, rfl⟩⟩
      · let d' := d - Finsupp.single 1 4
        have hd_eq : d = d' + Finsupp.single 1 4 := by
          ext i; fin_cases i <;> simp [d', Finsupp.single_apply] <;> omega
        have hmon : MvPolynomial.monomial d (1 : k) =
            MvPolynomial.monomial d' 1 * MvPolynomial.X 1 ^ 4 := by
          rw [hd_eq, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
        let rhsQ := MvPolynomial.X 1 ^ 4 + embed3to4 (deg4Quartic δ l₀ l₁ g₀ g₁ g₂ g₃)
        have hrhs := deg4_rhsQ_support δ l₀ l₁ g₀ g₁ g₂ g₃
        have hstep : ∀ u ∈ rhsQ.support, ∃ q : MvPolynomial (Fin 4) k,
            MvPolynomial.monomial (d' + u) (1 : k) - q ∈ I ∧
            ∀ e ∈ q.support, e 3 = 0 ∧ e 1 ≤ 3 ∧ wt4 e = wt4 d := by
          intro u hu
          have hu' := hrhs u hu
          have hd'3 : (d' + u) 3 = 0 := by simp [d', Finsupp.single_apply, hd3, hu'.1]
          have hd'1 : (d' + u) 1 < m := by simp [d', Finsupp.single_apply]; omega
          obtain ⟨q, hqm, hqs⟩ := ih ((d' + u) 1) hd'1 (d' + u) hd'3 le_rfl
          refine ⟨q, hqm, fun e he => ?_⟩
          have he' := hqs e he
          refine ⟨he'.1, he'.2.1, he'.2.2.trans ?_⟩
          rw [wt4_add, hu'.2.2, hd_eq, wt4_add]; simp [wt4]
        choose qf hqf_mem hqf_supp using hstep
        let qtot := ∑ u ∈ rhsQ.support.attach, MvPolynomial.C (rhsQ.coeff u.1) * qf u.1 u.2
        refine ⟨qtot, ?_, ?_⟩
        · have hrhs_eq : MvPolynomial.monomial d' (1 : k) * rhsQ =
              ∑ u ∈ rhsQ.support.attach, MvPolynomial.C (rhsQ.coeff u.1) * MvPolynomial.monomial (d' + u.1) 1 := by
            conv_lhs => rw [rhsQ.as_sum, ← Finset.sum_attach]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [MvPolynomial.monomial_mul, one_mul, MvPolynomial.C_mul_monomial, mul_one]
          have hsub : MvPolynomial.monomial d' (1 : k) * rhsQ - qtot ∈ I := by
            rw [hrhs_eq]; dsimp [qtot]; rw [← Finset.sum_sub_distrib]
            apply Ideal.sum_mem; intro u _; rw [← mul_sub]
            exact Ideal.mul_mem_left _ _ (hqf_mem u.1 u.2)
          have htot : MvPolynomial.monomial d (1 : k) - qtot =
              -(MvPolynomial.monomial d' 1 * embed3to4 (deg4Quartic δ l₀ l₁ g₀ g₁ g₂ g₃)) +
              (MvPolynomial.monomial d' 1 * rhsQ - qtot) := by
            rw [hmon]; dsimp [rhsQ]; ring
          rw [htot]
          exact Ideal.add_mem _ (Submodule.neg_mem _ (Ideal.mul_mem_left _ _ hQ)) hsub
        · intro e he
          obtain ⟨⟨u, hu⟩, _, heu⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum he)
          obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ heu)
          rw [mv_support_C _ ha]
          simpa using hqf_supp u hu b hb
  -- Combine steps 1, 2, 3 on any monomial d
  have hmon : ∀ d : Fin 4 →₀ ℕ, ∃ q : MvPolynomial (Fin 4) k,
      MvPolynomial.monomial d (1 : k) - q ∈ I ∧
      ∀ e ∈ q.support, IsCanon4 e ∧ wt4 e = wt4 d := by
    intro d
    obtain ⟨q1, hq1_mem, hq1_s⟩ := stepT (d 3) d le_rfl
    have hstep2 : ∀ u ∈ q1.support, ∃ q : MvPolynomial (Fin 4) k,
        MvPolynomial.monomial u (1 : k) - q ∈ I ∧
        ∀ e ∈ q.support, (e 3 = 0 ∨ (e 3 = 1 ∧ e 0 = 0 ∧ e 1 = 0)) ∧ wt4 e = wt4 d := by
      intro u hu
      obtain ⟨q, hqm, hqs⟩ := stepX01T u (hq1_s u hu).1
      exact ⟨q, hqm, fun e he => ⟨(hqs e he).1, (hqs e he).2.trans (hq1_s u hu).2⟩⟩
    choose qf2 hqf2_mem hqf2_s using hstep2
    let q2 := ∑ u ∈ q1.support.attach, MvPolynomial.C (q1.coeff u.1) * qf2 u.1 u.2
    have hq2_mem : MvPolynomial.monomial d (1 : k) - q2 ∈ I := by
      have hsub : q1 - q2 ∈ I := by
        have hEq : q1 - q2 = ∑ u ∈ q1.support.attach,
            MvPolynomial.C (q1.coeff u.1) * (MvPolynomial.monomial u.1 1 - qf2 u.1 u.2) := by
          dsimp [q2]
          conv_lhs => arg 1; rw [q1.as_sum, ← Finset.sum_attach]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [mul_sub, MvPolynomial.C_mul_monomial, mul_one]
        rw [hEq]; apply Ideal.sum_mem; intro u _
        exact Ideal.mul_mem_left _ _ (hqf2_mem u.1 u.2)
      have htot : MvPolynomial.monomial d (1 : k) - q2 =
          (MvPolynomial.monomial d 1 - q1) + (q1 - q2) := by ring
      rw [htot]; exact Ideal.add_mem _ hq1_mem hsub
    have hq2_s : ∀ u ∈ q2.support, (u 3 = 0 ∨ (u 3 = 1 ∧ u 0 = 0 ∧ u 1 = 0)) ∧ wt4 u = wt4 d := by
      intro u hu
      obtain ⟨⟨v, hv⟩, _, huv⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hu)
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ huv)
      rw [mv_support_C _ ha]
      simpa using hqf2_s v hv b hb
    have hstep3 : ∀ u ∈ q2.support, ∃ q : MvPolynomial (Fin 4) k,
        MvPolynomial.monomial u (1 : k) - q ∈ I ∧
        ∀ e ∈ q.support, IsCanon4 e ∧ wt4 e = wt4 d := by
      intro u hu
      rcases (hq2_s u hu).1 with hu3 | huT
      · obtain ⟨q, hqm, hqs⟩ := stepX1 (u 1) u hu3 le_rfl
        exact ⟨q, hqm, fun e he => ⟨Or.inl ⟨(hqs e he).1, (hqs e he).2.1⟩,
          (hqs e he).2.2.trans (hq2_s u hu).2⟩⟩
      · exact ⟨MvPolynomial.monomial u 1, by simp, fun e he => by
          rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)]
          exact ⟨Or.inr huT, (hq2_s u hu).2⟩⟩
    choose qf3 hqf3_mem hqf3_s using hstep3
    let q3 := ∑ u ∈ q2.support.attach, MvPolynomial.C (q2.coeff u.1) * qf3 u.1 u.2
    refine ⟨q3, ?_, ?_⟩
    · have hsub : q2 - q3 ∈ I := by
        have hEq : q2 - q3 = ∑ u ∈ q2.support.attach,
            MvPolynomial.C (q2.coeff u.1) * (MvPolynomial.monomial u.1 1 - qf3 u.1 u.2) := by
          dsimp [q3]
          conv_lhs => arg 1; rw [q2.as_sum, ← Finset.sum_attach]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [mul_sub, MvPolynomial.C_mul_monomial, mul_one]
        rw [hEq]; apply Ideal.sum_mem; intro u _
        exact Ideal.mul_mem_left _ _ (hqf3_mem u.1 u.2)
      have htot : MvPolynomial.monomial d (1 : k) - q3 =
          (MvPolynomial.monomial d 1 - q2) + (q2 - q3) := by ring
      rw [htot]; exact Ideal.add_mem _ hq2_mem hsub
    · intro e he
      obtain ⟨⟨v, hv⟩, _, hev⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum he)
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hev)
      rw [mv_support_C _ ha]
      simpa using hqf3_s v hv b hb
  choose qf hqf_mem hqf_s using hmon
  refine ⟨∑ d ∈ p.support, MvPolynomial.C (p.coeff d) * qf d, ?_, ?_, ?_⟩
  · have hEq : p - ∑ d ∈ p.support, MvPolynomial.C (p.coeff d) * qf d =
        ∑ d ∈ p.support, MvPolynomial.C (p.coeff d) * (MvPolynomial.monomial d 1 - qf d) := by
      conv_lhs => arg 1; rw [p.as_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [mul_sub, MvPolynomial.C_mul_monomial, mul_one]
    rw [hEq]; apply Ideal.sum_mem; intro d _
    exact Ideal.mul_mem_left _ _ (hqf_mem d)
  · intro e he
    obtain ⟨d, _, hed⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum he)
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hed)
    rw [mv_support_C _ ha]
    simpa using (hqf_s d b hb).1
  · intro n hpn e he
    obtain ⟨d, hd, hed⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum he)
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hed)
    rw [mv_support_C _ ha, zero_add]
    exact (hqf_s d b hb).2.trans (hpn d hd)

def canon4Finset (n : ℕ) : Finset (Fin 4 →₀ ℕ) :=
  let noT := (Finset.range (min 4 (n + 1))).biUnion fun b =>
    (Finset.range (n - b + 1)).image fun c =>
      Finsupp.single (0 : Fin 4) (n - b - c) + Finsupp.single 1 b + Finsupp.single 2 c
  if 2 ≤ n then insert (Finsupp.single (2 : Fin 4) (n - 2) + Finsupp.single 3 1) noT
  else noT

lemma mem_canon4Finset_iff (n : ℕ) (e : Fin 4 →₀ ℕ) :
    e ∈ canon4Finset n ↔ IsCanon4 e ∧ wt4 e = n := by
  dsimp [canon4Finset]
  constructor
  · intro he
    by_cases hn2 : 2 ≤ n
    · rw [if_pos hn2] at he
      rcases Finset.mem_insert.mp he with rfl | he
      · refine ⟨Or.inr ⟨by simp, by simp, by simp⟩, ?_⟩
        simp [wt4]; omega
      · obtain ⟨b, hb, hbc⟩ := Finset.mem_biUnion.mp he
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hbc
        have hb' := Finset.mem_range.mp hb
        have hc' := Finset.mem_range.mp hc
        refine ⟨Or.inl ⟨by simp, by simp; omega⟩, ?_⟩
        simp [wt4]; omega
    · rw [if_neg hn2] at he
      obtain ⟨b, hb, hbc⟩ := Finset.mem_biUnion.mp he
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hbc
      have hb' := Finset.mem_range.mp hb
      have hc' := Finset.mem_range.mp hc
      refine ⟨Or.inl ⟨by simp, by simp; omega⟩, ?_⟩
      simp [wt4]; omega
  · rintro ⟨hcan, hwt⟩
    rcases hcan with ⟨h3, h1⟩ | ⟨h3, h0, h1⟩
    · have hmem_noT : e ∈ (Finset.range (min 4 (n + 1))).biUnion fun b =>
          (Finset.range (n - b + 1)).image fun c =>
            Finsupp.single (0 : Fin 4) (n - b - c) + Finsupp.single 1 b + Finsupp.single 2 c := by
        apply Finset.mem_biUnion.mpr
        refine ⟨e 1, Finset.mem_range.mpr (by unfold wt4 at hwt; omega), ?_⟩
        apply Finset.mem_image.mpr
        refine ⟨e 2, Finset.mem_range.mpr (by unfold wt4 at hwt; omega), ?_⟩
        ext i; fin_cases i <;> simp [Finsupp.single_apply] <;> unfold wt4 at hwt <;> omega
      split_ifs
      · exact Finset.mem_insert_of_mem hmem_noT
      · exact hmem_noT
    · have hn2 : 2 ≤ n := by unfold wt4 at hwt; omega
      rw [if_pos hn2]
      apply Finset.mem_insert.mpr
      left
      ext i; fin_cases i <;> simp [Finsupp.single_apply] <;> unfold wt4 at hwt <;> omega

lemma card_canon4Finset (n : ℕ) (hn : 1 ≤ n) : (canon4Finset n).card = 4 * n - 1 := by
  let S : ℕ → Finset (Fin 4 →₀ ℕ) := fun b =>
    (Finset.range (n - b + 1)).image fun c =>
      Finsupp.single (0 : Fin 4) (n - b - c) + Finsupp.single 1 b + Finsupp.single 2 c
  have hS_card : ∀ b ≤ n, (S b).card = n - b + 1 := by
    intro b _
    rw [Finset.card_image_of_injective _ (fun c₁ c₂ heq => by
      have h2 := congrArg (fun u : Fin 4 →₀ ℕ => u 2) heq
      simpa using h2), Finset.card_range]
  have hdisj : Set.PairwiseDisjoint (Finset.range (min 4 (n + 1)) : Set ℕ) S := by
    intro b₁ _ b₂ _ hne
    change Disjoint (S b₁) (S b₂)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨c₂, _, hEq⟩ := Finset.mem_image.mp he₂
    have h1 := congrArg (fun u : Fin 4 →₀ ℕ => u 1) hEq
    simp at h1
    exact hne h1.symm
  have hnoT_card : ((Finset.range (min 4 (n + 1))).biUnion S).card =
      ∑ b ∈ Finset.range (min 4 (n + 1)), (n - b + 1) := by
    rw [Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun b hb => ?_
    have := Finset.mem_range.mp hb
    exact hS_card b (by omega)
  dsimp [canon4Finset]
  change (if 2 ≤ n then insert (Finsupp.single (2 : Fin 4) (n - 2) + Finsupp.single 3 1)
    ((Finset.range (min 4 (n + 1))).biUnion S)
    else (Finset.range (min 4 (n + 1))).biUnion S).card = 4 * n - 1
  by_cases hn1 : n = 1
  · subst hn1
    rw [if_neg (by decide), hnoT_card]
    decide
  · have hn2 : 2 ≤ n := by omega
    rw [if_pos hn2]
    have hnotmem : Finsupp.single (2 : Fin 4) (n - 2) + Finsupp.single 3 1 ∉
        (Finset.range (min 4 (n + 1))).biUnion S := by
      intro hm
      obtain ⟨b, _, hc⟩ := Finset.mem_biUnion.mp hm
      obtain ⟨c, _, hEq⟩ := Finset.mem_image.mp hc
      have h3 := congrArg (fun u : Fin 4 →₀ ℕ => u 3) hEq
      simp at h3
    rw [Finset.card_insert_of_notMem hnotmem, hnoT_card]
    by_cases hn2eq : n = 2
    · subst hn2eq; decide
    · have hmin : min 4 (n + 1) = 4 := by omega
      rw [hmin]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      omega

lemma deg4Map_monomial (f : Polynomial k) (δ l₀ l₁ : k) (d : Fin 4 →₀ ℕ) :
    deg4Map f δ l₀ l₁ (MvPolynomial.monomial d (1 : k)) =
      Polynomial.C (gX0 f δ ^ d 0 * gX1 f δ ^ d 1 * gX2 f l₀ l₁ ^ d 2 * gT f δ l₀ l₁ ^ d 3) *
        Polynomial.X ^ wt4 d := by
  have hprod : MvPolynomial.monomial d (1 : k) =
      MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 * MvPolynomial.X 2 ^ d 2 *
      MvPolynomial.X 3 ^ d 3 := by
    simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
    refine congrArg (fun u => MvPolynomial.monomial u (1 : k)) ?_
    ext i; fin_cases i <;> simp
  rw [hprod]
  simp only [map_mul, map_pow, deg4Map_X0, deg4Map_X1, deg4Map_X2, deg4Map_X3, mul_pow,
    Polynomial.C_mul, Polynomial.C_pow]
  rw [show wt4 d = d 0 + d 1 + d 2 + 2 * d 3 from rfl]
  simp only [pow_add, pow_mul, Polynomial.C_mul, Polynomial.C_pow]
  ring

lemma embed3to4_injective : Function.Injective (embed3to4 (k := k)) := by
  let proj : MvPolynomial (Fin 4) k →ₐ[k] MvPolynomial (Fin 3) k :=
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 0]
  have hcomp : proj.comp embed3to4 = AlgHom.id k (MvPolynomial (Fin 3) k) := by
    apply MvPolynomial.algHom_ext
    intro i; fin_cases i <;> simp [proj, embed3to4]
  intro a b hab
  have := congrArg proj hab
  simpa using (AlgHom.congr_fun hcomp a).symm.trans (this.trans (AlgHom.congr_fun hcomp b))

lemma embed3to4_support_isCanon4 {P : MvPolynomial (Fin 3) k} (hdeg : P.totalDegree ≤ 3) :
    ∀ e ∈ (embed3to4 P).support, IsCanon4 e := by
  intro e he
  have hexp : embed3to4 P = ∑ d ∈ P.support,
      MvPolynomial.monomial
        (Finsupp.single (0 : Fin 4) (d 0) + Finsupp.single 1 (d 1) + Finsupp.single 2 (d 2))
        (P.coeff d) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hd : MvPolynomial.monomial d (P.coeff d) =
        MvPolynomial.C (P.coeff d) * MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 *
        MvPolynomial.X 2 ^ d 2 := by
      simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
        MvPolynomial.monomial_mul, mul_one]
      refine congrArg (fun u => MvPolynomial.monomial u (P.coeff d)) ?_
      ext i; fin_cases i <;> simp
    rw [hd]
    simp only [embed3to4, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Matrix.cons_val, MvPolynomial.algebraMap_eq]
    simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
      MvPolynomial.monomial_mul, mul_one]
  rw [hexp] at he
  obtain ⟨d, hd, hed⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum he)
  rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hed)]
  left
  refine ⟨by simp, ?_⟩
  have hd1 : d 1 ≤ d.sum fun _ m => m := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ (1 : Fin 3))
  have hd_tot : d.sum (fun _ m => m) ≤ P.totalDegree := MvPolynomial.le_totalDegree hd
  simp; omega

lemma deg4_engine {f : Polynomial k} {δ l₀ l₁ g₀ g₁ g₂ g₃ : k}
    (H : ℕ → Submodule k (HyperellipticCoordRing f))
    (hG : f - Lpoly l₀ l₁ ^ 2 - Polynomial.X ^ 2 * D0poly δ ^ 2 =
      D0poly δ * (Polynomial.C (g₃ + δ) * Polynomial.X ^ 3 +
        Polynomial.C g₂ * Polynomial.X ^ 2 +
        Polynomial.C g₁ * Polynomial.X + Polynomial.C g₀))
    (h0 : ∀ g, g ∈ H 0 ↔ ∃ c : k, g = algebraMap k _ c)
    (hgen : gX0 f δ ∈ H 1 ∧ gX1 f δ ∈ H 1 ∧ gX2 f l₀ l₁ ∈ H 1 ∧ gT f δ l₀ l₁ ∈ H 2)
    (hmul : ∀ m n g₁ g₂, g₁ ∈ H m → g₂ ∈ H n → g₁ * g₂ ∈ H (m + n))
    (hH1 : ∃ e1 : (Fin 3 → k) ≃ₗ[k] H 1,
      ∀ c, (e1 c).1 = algebraMap k _ (c 0) * gX0 f δ + algebraMap k _ (c 1) * gX1 f δ +
        algebraMap k _ (c 2) * gX2 f l₀ l₁)
    (hstep : ∀ n ≥ 2, ∃ Φ : H n →ₗ[k] (Fin 4 → k),
      (∀ h ∈ H (n - 1), ∀ hmem : gX0 f δ * h ∈ H n, Φ ⟨gX0 f δ * h, hmem⟩ = 0) ∧
      (∀ g : H n, Φ g = 0 → ∃ h ∈ H (n - 1), g.1 = gX0 f δ * h) ∧
      (∀ v : Fin 4 → k, ∃ c₀ c₁ c₂ c₃ : k, ∃ hmem :
        algebraMap k _ c₀ * gX2 f l₀ l₁ ^ n +
        algebraMap k _ c₁ * (gX1 f δ * gX2 f l₀ l₁ ^ (n - 1)) +
        algebraMap k _ c₂ * (gX1 f δ ^ 2 * gX2 f l₀ l₁ ^ (n - 2)) +
        algebraMap k _ c₃ * (gX2 f l₀ l₁ ^ (n - 2) * gT f δ l₀ l₁) ∈ H n,
        Φ ⟨_, hmem⟩ = v)) :
    RingHom.ker (deg4Map f δ l₀ l₁).toRingHom = deg4Ideal δ l₀ l₁ g₀ g₁ g₂ g₃ ∧
    Set.range (deg4Map f δ l₀ l₁) = gradedSectionCarrier f H ∧
    (∀ n : ℕ, 1 ≤ n → Nonempty ((Fin (4 * n - 1) → k) ≃ₗ[k] H n)) ∧
    (∀ P : MvPolynomial (Fin 3) k, P.totalDegree ≤ 3 →
      deg4Map f δ l₀ l₁ (embed3to4 P) = 0 → P = 0) := by
  let evalMon : (Fin 4 →₀ ℕ) → HyperellipticCoordRing f := fun d =>
    gX0 f δ ^ d 0 * gX1 f δ ^ d 1 * gX2 f l₀ l₁ ^ d 2 * gT f δ l₀ l₁ ^ d 3
  -- 1. Powers of generators land in H
  have hpow : ∀ (m r : ℕ) (a : HyperellipticCoordRing f), a ∈ H m → a ^ r ∈ H (m * r) := by
    intro m r a ha
    induction r with
    | zero => simpa [h0] using ⟨(1 : k), (map_one _).symm⟩
    | succ r ih =>
      rw [pow_succ a r, Nat.mul_succ]
      exact hmul (m * r) m _ _ ih ha
  have heval_mem : ∀ d : Fin 4 →₀ ℕ, evalMon d ∈ H (wt4 d) := by
    intro d
    have h0' : gX0 f δ ^ d 0 ∈ H (1 * d 0) := hpow 1 (d 0) _ hgen.1
    have h1' : gX1 f δ ^ d 1 ∈ H (1 * d 1) := hpow 1 (d 1) _ hgen.2.1
    have h2' : gX2 f l₀ l₁ ^ d 2 ∈ H (1 * d 2) := hpow 1 (d 2) _ hgen.2.2.1
    have h3' : gT f δ l₀ l₁ ^ d 3 ∈ H (2 * d 3) := hpow 2 (d 3) _ hgen.2.2.2
    have h123 := hmul _ _ _ _ (hmul _ _ _ _ (hmul _ _ _ _ h0' h1') h2') h3'
    rwa [one_mul, one_mul, one_mul] at h123
  -- 2. Dimension by induction on n >= 1
  have hdim : ∀ n : ℕ, 1 ≤ n → Nonempty ((Fin (4 * n - 1) → k) ≃ₗ[k] H n) := by
    intro n
    induction n with
    | zero => intro hc; omega
    | succ m ih =>
      intro _
      by_cases hm0 : m = 0
      · subst hm0; obtain ⟨e1, _⟩ := hH1; exact ⟨e1⟩
      · have hm1 : 1 ≤ m := by omega
        obtain ⟨ePrev⟩ := ih hm1
        obtain ⟨Φ, hvan, hker, hsurj⟩ := hstep (m + 1) (by omega)
        have hbasis_pre : ∀ i : Fin 4, ∃ y : H (m + 1), Φ y = Pi.single i 1 := fun i => by
          obtain ⟨c₀, c₁, c₂, c₃, hmem, hval⟩ := hsurj (Pi.single i 1)
          exact ⟨⟨_, hmem⟩, hval⟩
        choose sec hsec using hbasis_pre
        let σ : (Fin 4 → k) →ₗ[k] H (m + 1) :=
          { toFun := fun v => ∑ i : Fin 4, v i • sec i
            map_add' := fun a b => by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp [add_smul]
            map_smul' := fun r a => by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp [smul_smul] }
        have hΦσ : ∀ v : Fin 4 → k, Φ (σ v) = v := by
          intro v
          ext j
          dsimp [σ]
          rw [map_sum]
          simp only [map_smul, hsec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
          · intro hc; exact absurd (Finset.mem_univ _) hc
        have hmul_mem : ∀ h : H m, gX0 f δ * h.1 ∈ H (m + 1) := fun h => by
          have := hmul 1 m _ _ hgen.1 h.2
          rwa [add_comm] at this
        let ι : H m →ₗ[k] H (m + 1) :=
          { toFun := fun h => ⟨gX0 f δ * h.1, hmul_mem h⟩
            map_add' := fun a b => Subtype.ext (by simp [mul_add])
            map_smul' := fun r a => Subtype.ext (by
              simp only [SetLike.val_smul, RingHom.id_apply, mul_smul_comm]) }
        have hΦι : ∀ h : H m, Φ (ι h) = 0 := fun h => hvan h.1 h.2 (hmul_mem h)
        have hsplit : ∀ g : H (m + 1), ∃ h : H m, g = ι h + σ (Φ g) := by
          intro g
          have h0Φ : Φ (g - σ (Φ g)) = 0 := by rw [map_sub, hΦσ, sub_self]
          obtain ⟨h, hh_mem, hEq⟩ := hker (g - σ (Φ g)) h0Φ
          refine ⟨⟨h, hh_mem⟩, ?_⟩
          apply Subtype.ext
          change g.1 = gX0 f δ * h + (σ (Φ g)).1
          have hsub : g.1 - (σ (Φ g)).1 = gX0 f δ * h := hEq
          rw [← hsub]; ring
        choose proj hproj using hsplit
        have hproj_unique : ∀ (g : H (m + 1)) (h : H m), g = ι h + σ (Φ g) → proj g = h := by
          intro g h hEq
          have h1 := (hproj g).symm.trans hEq
          have h2 : ι (proj g) = ι h := add_right_cancel h1
          exact Subtype.ext (mul_gX0_injective f δ (congrArg Subtype.val h2))
        let splitEquiv : (H m × (Fin 4 → k)) ≃ₗ[k] H (m + 1) :=
          { toFun := fun p => ι p.1 + σ p.2
            invFun := fun g => (proj g, Φ g)
            map_add' := fun a b => by simp [map_add]; abel
            map_smul' := fun r a => by simp [map_smul, smul_add]
            left_inv := fun p => by
              have hΦp : Φ (ι p.1 + σ p.2) = p.2 := by
                rw [map_add, hΦι, hΦσ, zero_add]
              have hpr : proj (ι p.1 + σ p.2) = p.1 :=
                hproj_unique (ι p.1 + σ p.2) p.1 (by rw [hΦp])
              exact Prod.ext hpr hΦp
            right_inv := fun g => (hproj g).symm }
        let finSplit : (Fin (4 * (m + 1) - 1) → k) ≃ₗ[k] ((Fin (4 * m - 1) → k) × (Fin 4 → k)) :=
          { toFun := fun c => (fun i => c ⟨i.1, by omega⟩, fun j => c ⟨4 * m - 1 + j.1, by omega⟩)
            invFun := fun p i =>
              if h : i.1 < 4 * m - 1 then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - (4 * m - 1), by omega⟩
            map_add' := fun a b => Prod.ext (by ext i; rfl) (by ext j; rfl)
            map_smul' := fun r a => Prod.ext (by ext i; rfl) (by ext j; rfl)
            left_inv := fun c => by
              ext i
              dsimp only
              split_ifs with h
              · rfl
              · congr 1; apply Fin.ext; dsimp only; omega
            right_inv := fun p => by
              apply Prod.ext
              · ext i; dsimp only; rw [dif_pos i.2]
              · ext j; dsimp only
                rw [dif_neg (by omega)]
                exact congrArg p.2 (Fin.ext (by dsimp only; omega)) }
        exact ⟨finSplit.trans ((ePrev.prodCongr (LinearEquiv.refl k (Fin 4 → k))).trans splitEquiv)⟩
  -- 3. Pure-weight surjectivity on H n for n >= 1
  have hwt_add : ∀ {p q : MvPolynomial (Fin 4) k} {n : ℕ},
      (∀ d ∈ p.support, wt4 d = n) → (∀ d ∈ q.support, wt4 d = n) →
      ∀ d ∈ (p + q).support, wt4 d = n := fun hp hq d hd => by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h
    · exact hp d h
    · exact hq d h
  have hwt_C_mul : ∀ (c : k) {p : MvPolynomial (Fin 4) k} {n : ℕ},
      (∀ d ∈ p.support, wt4 d = n) → ∀ d ∈ (MvPolynomial.C c * p).support, wt4 d = n :=
    fun c p n hp d hd => by
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hd)
      rw [mv_support_C c ha, zero_add]
      exact hp b hb
  have hwt_X : ∀ (i : Fin 4), ∀ d ∈ (MvPolynomial.X i : MvPolynomial (Fin 4) k).support,
      wt4 d = if i = 3 then 2 else 1 := fun i d hd => by
    rw [mv_support_X i hd]; fin_cases i <;> simp [wt4]
  have hwt_pow : ∀ {p : MvPolynomial (Fin 4) k} {w : ℕ} (r : ℕ),
      (∀ d ∈ p.support, wt4 d = w) → ∀ d ∈ (p ^ r).support, wt4 d = w * r := by
    intro p w r hp
    induction r with
    | zero =>
      intro d hd
      have h1 : (1 : MvPolynomial (Fin 4) k) = MvPolynomial.C 1 := rfl
      rw [pow_zero, h1] at hd
      rw [mv_support_C 1 hd]; simp [wt4]
    | succ r ih =>
      rw [pow_succ, Nat.mul_succ]
      exact support_wt4_le_of_poly ih hp
  have hsurj_wt : ∀ n : ℕ, 1 ≤ n → ∀ g ∈ H n, ∃ p : MvPolynomial (Fin 4) k,
      (∀ d ∈ p.support, wt4 d = n) ∧
      deg4Map f δ l₀ l₁ p = Polynomial.C g * Polynomial.X ^ n := by
    intro n
    induction n with
    | zero => intro hc; omega
    | succ m ih =>
      intro _ g hg
      by_cases hm0 : m = 0
      · subst hm0
        obtain ⟨e1, he1⟩ := hH1
        let c := e1.symm ⟨g, hg⟩
        have hgc : g = algebraMap k _ (c 0) * gX0 f δ + algebraMap k _ (c 1) * gX1 f δ +
            algebraMap k _ (c 2) * gX2 f l₀ l₁ := by
          simpa [c] using he1 c
        refine ⟨MvPolynomial.C (c 0) * MvPolynomial.X 0 + MvPolynomial.C (c 1) * MvPolynomial.X 1 +
            MvPolynomial.C (c 2) * MvPolynomial.X 2, ?_, ?_⟩
        · apply hwt_add
          · apply hwt_add
            · exact hwt_C_mul _ (by simpa using hwt_X 0)
            · exact hwt_C_mul _ (by simpa using hwt_X 1)
          · exact hwt_C_mul _ (by simpa using hwt_X 2)
        · simp only [map_add, map_mul, deg4Map_C, deg4Map_X0, deg4Map_X1, deg4Map_X2, hgc]
          ring
      · have hm1 : 1 ≤ m := by omega
        obtain ⟨Φ, _, hker, hsurj⟩ := hstep (m + 1) (by omega)
        obtain ⟨c₀, c₁, c₂, c₃, hb_mem, hb_val⟩ := hsurj (Φ ⟨g, hg⟩)
        let b : HyperellipticCoordRing f :=
          algebraMap k _ c₀ * gX2 f l₀ l₁ ^ (m + 1) +
          algebraMap k _ c₁ * (gX1 f δ * gX2 f l₀ l₁ ^ (m + 1 - 1)) +
          algebraMap k _ c₂ * (gX1 f δ ^ 2 * gX2 f l₀ l₁ ^ (m + 1 - 2)) +
          algebraMap k _ c₃ * (gX2 f l₀ l₁ ^ (m + 1 - 2) * gT f δ l₀ l₁)
        have h0Φ : Φ (⟨g, hg⟩ - ⟨b, hb_mem⟩) = 0 := by
          rw [map_sub, hb_val, sub_self]
        obtain ⟨h, hh_mem, hEq⟩ := hker (⟨g, hg⟩ - ⟨b, hb_mem⟩) h0Φ
        obtain ⟨ph, hph_wt, hph_map⟩ := ih hm1 h hh_mem
        let pb : MvPolynomial (Fin 4) k :=
          MvPolynomial.C c₀ * MvPolynomial.X 2 ^ (m + 1) +
          MvPolynomial.C c₁ * (MvPolynomial.X 1 * MvPolynomial.X 2 ^ m) +
          MvPolynomial.C c₂ * (MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ (m - 1)) +
          MvPolynomial.C c₃ * (MvPolynomial.X 2 ^ (m - 1) * MvPolynomial.X 3)
        refine ⟨MvPolynomial.X 0 * ph + pb, ?_, ?_⟩
        · apply hwt_add
          · have h1 := support_wt4_le_of_poly (by simpa using hwt_X 0) hph_wt
            intro d hd; rw [h1 d hd]; omega
          · dsimp [pb]
            have hX2p : ∀ r, ∀ d ∈ (MvPolynomial.X 2 ^ r : MvPolynomial (Fin 4) k).support,
                wt4 d = r := fun r d hd => by
              have := hwt_pow r (by simpa using hwt_X 2) d hd; simpa using this
            have hX1p : ∀ r, ∀ d ∈ (MvPolynomial.X 1 ^ r : MvPolynomial (Fin 4) k).support,
                wt4 d = r := fun r d hd => by
              have := hwt_pow r (by simpa using hwt_X 1) d hd; simpa using this
            apply hwt_add
            · apply hwt_add
              · apply hwt_add
                · exact hwt_C_mul _ (hX2p (m + 1))
                · exact hwt_C_mul _ (fun d hd => by
                    have := support_wt4_le_of_poly (by simpa using hwt_X 1) (hX2p m) d hd; omega)
              · exact hwt_C_mul _ (fun d hd => by
                  have := support_wt4_le_of_poly (hX1p 2) (hX2p (m - 1)) d hd; omega)
            · exact hwt_C_mul _ (fun d hd => by
                have := support_wt4_le_of_poly (hX2p (m - 1)) (by simpa using hwt_X 3) d hd; omega)
        · have hg_eq : g = gX0 f δ * h + b := by
            have hsub : g - b = gX0 f δ * h := hEq
            rw [← hsub]; ring
          have hb_simp : b =
              algebraMap k _ c₀ * gX2 f l₀ l₁ ^ (m + 1) +
              algebraMap k _ c₁ * (gX1 f δ * gX2 f l₀ l₁ ^ m) +
              algebraMap k _ c₂ * (gX1 f δ ^ 2 * gX2 f l₀ l₁ ^ (m - 1)) +
              algebraMap k _ c₃ * (gX2 f l₀ l₁ ^ (m - 1) * gT f δ l₀ l₁) := by
            dsimp [b]
            have h2 : m + 1 - 2 = m - 1 := by omega
            rw [h2]
          have hpb_map : deg4Map f δ l₀ l₁ pb = Polynomial.C b * Polynomial.X ^ (m + 1) := by
            dsimp [pb]
            simp only [map_add, map_mul, map_pow, deg4Map_C, deg4Map_X1, deg4Map_X2, deg4Map_X3]
            rw [poly_C_X_comb _ _ _ _ _ _ _ m hm1, ← hb_simp]
          rw [map_add, map_mul, deg4Map_X0, hph_map, hpb_map, hg_eq]
          have hmul_CX : Polynomial.C (gX0 f δ) * Polynomial.X * (Polynomial.C h * Polynomial.X ^ m) =
              Polynomial.C (gX0 f δ * h) * Polynomial.X ^ (m + 1) := by
            rw [Polynomial.C_mul, pow_succ' (Polynomial.X : Polynomial (HyperellipticCoordRing f)) m]
            ring
          rw [hmul_CX, ← add_mul, ← Polynomial.C_add]
  -- 4. Coefficient formula for deg4Map
  have hdeg4_coeff : ∀ (p : MvPolynomial (Fin 4) k) (n : ℕ),
      (deg4Map f δ l₀ l₁ p).coeff n =
        ∑ d ∈ p.support, if n = wt4 d then algebraMap k _ (p.coeff d) * evalMon d else 0 := by
    intro p n
    have hsum : deg4Map f δ l₀ l₁ p =
        ∑ d ∈ p.support, Polynomial.C (algebraMap k _ (p.coeff d) * evalMon d) *
          Polynomial.X ^ wt4 d := by
      conv_lhs => rw [p.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      have h1 : MvPolynomial.monomial d (p.coeff d) =
          MvPolynomial.C (p.coeff d) * MvPolynomial.monomial d 1 := by
        rw [MvPolynomial.C_mul_monomial, mul_one]
      rw [h1, map_mul, deg4Map_C, deg4Map_monomial, ← mul_assoc, ← Polynomial.C_mul]
    rw [hsum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow]
  -- 5. Injectivity on canonical polynomials via finite-dimensional pigeonhole
  have hcanon_inj : ∀ q : MvPolynomial (Fin 4) k,
      (∀ e ∈ q.support, IsCanon4 e) → deg4Map f δ l₀ l₁ q = 0 → q = 0 := by
    intro q hq_can hq0
    by_contra hne
    obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp hne)
    let n := wt4 e₀
    have hcoeff0 : (deg4Map f δ l₀ l₁ q).coeff n = 0 := by rw [hq0, Polynomial.coeff_zero]
    rw [hdeg4_coeff] at hcoeff0
    by_cases hn0 : n = 0
    · have he₀0 : e₀ = 0 := by
        ext i; fin_cases i <;> simp [n, wt4] at hn0 ⊢ <;> omega
      have hsum0 : (∑ d ∈ q.support, if n = wt4 d then algebraMap k _ (q.coeff d) * evalMon d else 0) =
          algebraMap k _ (q.coeff e₀) := by
        rw [Finset.sum_eq_single e₀]
        · rw [if_pos rfl, he₀0]
          dsimp [evalMon]
          simp
        · intro d _ hde
          split_ifs with hwt
          · exfalso; apply hde
            ext i; fin_cases i <;> simp [n, wt4] at hwt hn0 ⊢ <;> omega
          · rfl
        · intro hc; exact absurd he₀ hc
      rw [hsum0] at hcoeff0
      have hq_e0 : q.coeff e₀ = 0 := by
        have h1 := congrArg (fun z => (toQuad f z).fst.coeff 0) hcoeff0
        simpa [AlgHom.commutes] using h1
      exact (MvPolynomial.mem_support_iff.mp he₀) hq_e0
    · have hn1 : 1 ≤ n := by omega
      let evalCanon : (canon4Finset n → k) →ₗ[k] H n :=
        { toFun := fun c =>
            ⟨∑ e : canon4Finset n, algebraMap k _ (c e) * evalMon e.1,
              Submodule.sum_mem _ fun e _ => by
                have hwt : wt4 e.1 = n := ((mem_canon4Finset_iff n e.1).mp e.2).2
                rw [← Algebra.smul_def]
                have hmem : evalMon e.1 ∈ H (wt4 e.1) := heval_mem e.1
                rw [hwt] at hmem
                exact Submodule.smul_mem _ _ hmem⟩
          map_add' := fun a b => Subtype.ext (by
            change (∑ e : canon4Finset n, algebraMap k _ (a e + b e) * evalMon e.1) =
              (∑ e : canon4Finset n, algebraMap k _ (a e) * evalMon e.1) +
              (∑ e : canon4Finset n, algebraMap k _ (b e) * evalMon e.1)
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [map_add, add_mul])
          map_smul' := fun r a => Subtype.ext (by
            change (∑ e : canon4Finset n, algebraMap k _ (r * a e) * evalMon e.1) =
              r • (∑ e : canon4Finset n, algebraMap k _ (a e) * evalMon e.1)
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [map_mul, mul_assoc]
            exact (Algebra.smul_def r _).symm) }
      have heval_surj : Function.Surjective evalCanon := by
        intro y
        obtain ⟨p, hp_wt, hp_map⟩ := hsurj_wt n hn1 y.1 y.2
        obtain ⟨p', hpp', hp'_can, hp'_wt⟩ := exists_canon4_equiv δ l₀ l₁ g₀ g₁ g₂ g₃ p
        have hp'_wt' : ∀ e ∈ p'.support, wt4 e = n := hp'_wt n hp_wt
        have hp'_map : deg4Map f δ l₀ l₁ p' = deg4Map f δ l₀ l₁ p := by
          have h0I : deg4Map f δ l₀ l₁ (p - p') = 0 := deg4Ideal_le_ker hG hpp'
          rw [map_sub] at h0I
          exact (sub_eq_zero.mp h0I).symm
        refine ⟨fun e => p'.coeff e.1, Subtype.ext ?_⟩
        change (∑ e : canon4Finset n, algebraMap k _ (p'.coeff e.1) * evalMon e.1) = y.1
        have hy_eq : y.1 = (deg4Map f δ l₀ l₁ p').coeff n := by
          rw [hp'_map, hp_map, Polynomial.coeff_C_mul_X_pow, if_pos rfl]
        rw [hy_eq, hdeg4_coeff]
        have hsub : p'.support ⊆ canon4Finset n := fun e he =>
          (mem_canon4Finset_iff n e).mpr ⟨hp'_can e he, hp'_wt' e he⟩
        rw [Finset.sum_coe_sort (canon4Finset n) (fun e => algebraMap k _ (p'.coeff e) * evalMon e)]
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun e he => ?_
          rw [if_pos (hp'_wt' e he).symm]
        · intro e _ hnot
          have hc0 : p'.coeff e = 0 := MvPolynomial.notMem_support_iff.mp hnot
          simp [hc0]
      obtain ⟨eH⟩ := hdim n hn1
      have hcard : Fintype.card (canon4Finset n) = 4 * n - 1 := by
        rw [Fintype.card_coe, card_canon4Finset n hn1]
      let eC : (Fin (4 * n - 1) → k) ≃ₗ[k] (canon4Finset n → k) :=
        LinearEquiv.funCongrLeft k k (Fintype.equivFinOfCardEq hcard)
      let T : (Fin (4 * n - 1) → k) →ₗ[k] (Fin (4 * n - 1) → k) :=
        eH.symm.toLinearMap.comp (evalCanon.comp eC.toLinearMap)
      have hT_surj : Function.Surjective T :=
        eH.symm.surjective.comp (heval_surj.comp eC.surjective)
      have hT_inj : Function.Injective T := LinearMap.injective_iff_surjective.mpr hT_surj
      have heval_inj : Function.Injective evalCanon := by
        intro a b hab
        have h1 : T (eC.symm a) = T (eC.symm b) := by
          dsimp [T]; simp [hab]
        have h2 := hT_inj h1
        simpa using congrArg eC h2
      let cq : canon4Finset n → k := fun e => q.coeff e.1
      have hcq0 : evalCanon cq = 0 := by
        apply Subtype.ext
        change (∑ e : canon4Finset n, algebraMap k _ (q.coeff e.1) * evalMon e.1) = 0
        rw [Finset.sum_coe_sort (canon4Finset n) (fun e => algebraMap k _ (q.coeff e) * evalMon e)]
        have hfilt : (∑ e ∈ canon4Finset n, algebraMap k _ (q.coeff e) * evalMon e) =
            ∑ d ∈ q.support, if n = wt4 d then algebraMap k _ (q.coeff d) * evalMon d else 0 := by
          have h1 : (∑ e ∈ canon4Finset n, algebraMap k _ (q.coeff e) * evalMon e) =
              ∑ e ∈ (canon4Finset n).filter (fun d => d ∈ q.support),
                algebraMap k _ (q.coeff e) * evalMon e := by
            symm
            apply Finset.sum_subset (Finset.filter_subset _ _)
            intro e _ hnot
            have hns : e ∉ q.support := fun hs => hnot (Finset.mem_filter.mpr ⟨by assumption, hs⟩)
            simp [MvPolynomial.notMem_support_iff.mp hns]
          have h2 : (∑ d ∈ q.support, if n = wt4 d then algebraMap k _ (q.coeff d) * evalMon d else 0) =
              ∑ d ∈ q.support.filter (fun d => wt4 d = n),
                algebraMap k _ (q.coeff d) * evalMon d := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun d _ => ?_
            by_cases h : wt4 d = n
            · simp [h]
            · simp [h, Ne.symm h]
          rw [h1, h2]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext d
          simp only [Finset.mem_filter, mem_canon4Finset_iff]
          constructor
          · rintro ⟨⟨_, hwt⟩, hd⟩; exact ⟨hd, hwt⟩
          · rintro ⟨hd, hwt⟩; exact ⟨⟨hq_can d hd, hwt⟩, hd⟩
        rw [hfilt, hcoeff0]
      have hcq_zero : cq = 0 := heval_inj (hcq0.trans (map_zero evalCanon).symm)
      have he₀_mem : e₀ ∈ canon4Finset n := (mem_canon4Finset_iff n e₀).mpr ⟨hq_can e₀ he₀, rfl⟩
      have hq_e0 : q.coeff e₀ = 0 := congrFun hcq_zero ⟨e₀, he₀_mem⟩
      exact (MvPolynomial.mem_support_iff.mp he₀) hq_e0
  -- 6. Assemble all four conclusions
  refine ⟨?_, ?_, hdim, ?_⟩
  · apply le_antisymm _ (deg4Ideal_le_ker hG)
    intro p hp
    obtain ⟨q, hpq, hq_can, _⟩ := exists_canon4_equiv δ l₀ l₁ g₀ g₁ g₂ g₃ p
    have hq0 : deg4Map f δ l₀ l₁ q = 0 := by
      have h1 : deg4Map f δ l₀ l₁ (p - q) = 0 := deg4Ideal_le_ker hG hpq
      rw [map_sub] at h1
      change deg4Map f δ l₀ l₁ p = 0 at hp
      rw [hp, zero_sub, neg_eq_zero] at h1
      exact h1
    have hqz : q = 0 := hcanon_inj q hq_can hq0
    simpa [hqz] using hpq
  · apply Set.Subset.antisymm
    · rintro _ ⟨p, rfl⟩
      intro n
      rw [hdeg4_coeff]
      apply Submodule.sum_mem
      intro d _
      split_ifs with h
      · rw [← Algebra.smul_def, h]
        exact Submodule.smul_mem _ _ (heval_mem d)
      · exact Submodule.zero_mem _
    · intro g hg
      have hcoeff_hit : ∀ n : ℕ, ∃ p : MvPolynomial (Fin 4) k,
          deg4Map f δ l₀ l₁ p = Polynomial.C (g.coeff n) * Polynomial.X ^ n := by
        intro n
        by_cases hn0 : n = 0
        · subst hn0
          obtain ⟨c, hc⟩ := (h0 (g.coeff 0)).mp (hg 0)
          exact ⟨MvPolynomial.C c, by rw [deg4Map_C, hc, pow_zero, mul_one]⟩
        · obtain ⟨p, _, hp_map⟩ := hsurj_wt n (by omega) (g.coeff n) (hg n)
          exact ⟨p, hp_map⟩
      choose pf hpf using hcoeff_hit
      refine ⟨∑ n ∈ g.support, pf n, ?_⟩
      rw [map_sum]
      conv_rhs => rw [g.as_sum_support_C_mul_X_pow]
      exact Finset.sum_congr rfl fun n _ => hpf n
  · intro P hdeg hP0
    exact embed3to4_injective
      ((hcanon_inj (embed3to4 P) (embed3to4_support_isCanon4 hdeg) hP0).trans (map_zero embed3to4).symm)

end Deg4CoreSection

section Case2And3Section

variable {k : Type*} [Field k]

private lemma smul_coordRing {f : Polynomial k} (c : k) (x : HyperellipticCoordRing f) :
    c • x = algebraMap k (HyperellipticCoordRing f) c * x :=
  Algebra.smul_def c x

lemma X_pow_dvd_of_mul_eval_zero_ne {A B : Polynomial k} {m : ℕ}
    (hB : B.eval 0 ≠ 0) (hdvd : Polynomial.X ^ m ∣ A * B) :
    Polynomial.X ^ m ∣ A := by
  induction m generalizing A with
  | zero => simp
  | succ m ih =>
    have h1 : Polynomial.X ∣ A * B :=
      dvd_trans (dvd_pow_self Polynomial.X (Nat.succ_ne_zero m)) hdvd
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul] at h1
    have hA0 : A.eval 0 = 0 := (mul_eq_zero.mp h1).resolve_right hB
    have hXA : Polynomial.X ∣ A :=
      Polynomial.X_dvd_iff.mpr (by rw [Polynomial.coeff_zero_eq_eval_zero]; exact hA0)
    rcases hXA with ⟨A', rfl⟩
    rw [pow_succ', mul_assoc] at hdvd
    have hdvd' : Polynomial.X ^ m ∣ A' * B :=
      (mul_dvd_mul_iff_left Polynomial.X_ne_zero).mp hdvd
    rw [pow_succ']
    exact mul_dvd_mul_left Polynomial.X (ih hdvd')

lemma smooth_r_sub_dvd (h2 : (2 : k) ≠ 0) {F r₁ r₂ : Polynomial k} {a : k} (ha : a ≠ 0) {M : ℕ}
    (hr₁0 : r₁.eval 0 = -a) (hr₂0 : r₂.eval 0 = -a)
    (hr₁ : Polynomial.X ^ M ∣ (r₁ ^ 2 - F)) (hr₂ : Polynomial.X ^ M ∣ (r₂ ^ 2 - F)) :
    Polynomial.X ^ M ∣ (r₁ - r₂) := by
  have hsub : Polynomial.X ^ M ∣ ((r₁ - r₂) * (r₁ + r₂)) := by
    have hEq : (r₁ - r₂) * (r₁ + r₂) = (r₁ ^ 2 - F) - (r₂ ^ 2 - F) := by ring
    rw [hEq]
    exact dvd_sub hr₁ hr₂
  have hne : (r₁ + r₂).eval 0 ≠ 0 := by
    rw [Polynomial.eval_add, hr₁0, hr₂0]
    have : -a + -a = -(2 * a) := by ring
    rw [this]
    exact neg_ne_zero.mpr (mul_ne_zero h2 ha)
  exact X_pow_dvd_of_mul_eval_zero_ne hne hsub

lemma weier_u_sub_dvd {F u₁ u₂ : Polynomial k} {M : ℕ}
    (hF0 : F.coeff 0 = 0) (hF1 : F.coeff 1 ≠ 0)
    (hu₁2 : Polynomial.X ^ 2 ∣ u₁) (hu₂2 : Polynomial.X ^ 2 ∣ u₂)
    (hu₁ : Polynomial.X ^ M ∣ (F.comp u₁ - Polynomial.X ^ 2))
    (hu₂ : Polynomial.X ^ M ∣ (F.comp u₂ - Polynomial.X ^ 2)) :
    Polynomial.X ^ M ∣ (u₁ - u₂) := by
  have hF_split : ∃ F₂ : Polynomial k,
      F = Polynomial.C (F.coeff 1) * Polynomial.X + Polynomial.X ^ 2 * F₂ := by
    have hd : Polynomial.X ^ 2 ∣ (F - Polynomial.C (F.coeff 1) * Polynomial.X) := by
      rw [Polynomial.X_pow_dvd_iff]
      intro d hd
      match d with
      | 0 => simp [hF0]
      | 1 => simp
    rcases hd with ⟨F₂, hF₂⟩
    exact ⟨F₂, by rw [← hF₂]; ring⟩
  rcases hF_split with ⟨F₂, hF₂⟩
  obtain ⟨qF₂, hqF₂⟩ := sub_dvd_aeval_sub F₂ u₁ u₂
  simp only [aeval_eq_comp] at hqF₂
  have hdiff : Polynomial.X ^ M ∣ (F.comp u₁ - F.comp u₂) := by
    have hEq : F.comp u₁ - F.comp u₂ =
        (F.comp u₁ - Polynomial.X ^ 2) - (F.comp u₂ - Polynomial.X ^ 2) := by ring
    rw [hEq]
    exact dvd_sub hu₁ hu₂
  let W : Polynomial k :=
    Polynomial.C (F.coeff 1) + (u₁ + u₂) * F₂.comp u₁ + u₂ ^ 2 * qF₂
  have hfac : F.comp u₁ - F.comp u₂ = (u₁ - u₂) * W := by
    conv_lhs => rw [hF₂]
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
      Polynomial.pow_comp]
    dsimp [W]
    calc
      Polynomial.C (F.coeff 1) * u₁ + u₁ ^ 2 * F₂.comp u₁ -
          (Polynomial.C (F.coeff 1) * u₂ + u₂ ^ 2 * F₂.comp u₂)
        = (u₁ - u₂) * (Polynomial.C (F.coeff 1) + (u₁ + u₂) * F₂.comp u₁) +
          u₂ ^ 2 * (F₂.comp u₁ - F₂.comp u₂) := by ring
      _ = (u₁ - u₂) * (Polynomial.C (F.coeff 1) + (u₁ + u₂) * F₂.comp u₁) +
          u₂ ^ 2 * ((u₁ - u₂) * qF₂) := by rw [hqF₂]
      _ = (u₁ - u₂) * (Polynomial.C (F.coeff 1) + (u₁ + u₂) * F₂.comp u₁ + u₂ ^ 2 * qF₂) := by ring
  have hu₁0 : u₁.eval 0 = 0 := by
    rcases hu₁2 with ⟨q, rfl⟩; simp
  have hu₂0 : u₂.eval 0 = 0 := by
    rcases hu₂2 with ⟨q, rfl⟩; simp
  have hW0 : W.eval 0 ≠ 0 := by
    dsimp [W]
    simp [hu₁0, hu₂0, hF1]
  rw [hfac] at hdiff
  exact X_pow_dvd_of_mul_eval_zero_ne hW0 hdiff

lemma mem_degBound_zero_iff (f : Polynomial k) (g : HyperellipticCoordRing f) :
    g ∈ degBound f 0 ↔ ∃ c : k, g = algebraMap k _ c := by
  constructor
  · intro hg
    rcases (mem_degBound_iff f 0 g).mp hg with ⟨hP, hQ0, _⟩
    have hQ : (toQuad f g).snd = 0 := hQ0 (by decide)
    have hP0 : (toQuad f g).fst = Polynomial.C ((toQuad f g).fst.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hP)
    refine ⟨(toQuad f g).fst.coeff 0, ?_⟩
    apply toQuad_injective f
    rw [AlgHom.commutes]
    exact QuadAlg.ext hP0 hQ
  · rintro ⟨c, rfl⟩
    rw [mem_degBound_iff, AlgHom.commutes]
    exact ⟨by simp, fun _ => rfl, fun hc => by omega⟩

lemma eval_fst_eq_zero_of_mem_pointIdeal {f : Polynomial k} {x₀ a : k}
    (hf : f.eval x₀ = a ^ 2) {P : Polynomial k}
    (hmem : ofQuad f ⟨P, 0⟩ ∈ pointIdeal f x₀ (-a)) :
    P.eval x₀ = 0 := by
  let mvEv : MvPolynomial (Fin 2) k →ₐ[k] k := MvPolynomial.aeval ![x₀, -a]
  have hmv_poly : ∀ A : Polynomial k,
      mvEv (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) A) = A.eval x₀ := by
    intro A
    have hcomp : mvEv.comp (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k)) =
        Polynomial.aeval x₀ := by
      apply Polynomial.algHom_ext
      simp [mvEv]
    simpa [Polynomial.aeval_def] using AlgHom.congr_fun hcomp A
  let ev : HyperellipticCoordRing f →ₐ[k] k :=
    Ideal.Quotient.liftₐ _ mvEv fun p hp => by
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      rw [map_mul]
      have hrel : mvEv (MvPolynomial.X 1 ^ 2 -
          Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) f) = 0 := by
        rw [map_sub, map_pow, hmv_poly]
        have hX1 : mvEv (MvPolynomial.X 1) = -a := by simp [mvEv]
        rw [hX1, neg_sq, hf, sub_self]
      rw [hrel, zero_mul]
  have hker : pointIdeal f x₀ (-a) ≤ RingHom.ker ev.toRingHom := by
    unfold pointIdeal
    rw [Ideal.span_le]
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    change ev w = 0
    rcases hw with rfl | rfl
    · rw [map_sub, ev.commutes]
      change mvEv (MvPolynomial.X 0) - x₀ = 0
      simp [mvEv]
    · rw [map_sub, ev.commutes]
      change mvEv (MvPolynomial.X 1) - (-a) = 0
      simp [mvEv]
  have hev0 : ev (ofQuad f ⟨P, 0⟩) = 0 := hker hmem
  have hevP : ev (ofQuad f ⟨P, 0⟩) = P.eval x₀ := by
    dsimp [ofQuad]
    simp only [map_add, map_mul, map_zero, zero_mul, add_zero]
    have hcomp : ev.comp (Polynomial.aeval (coordX f)) = Polynomial.aeval x₀ := by
      apply Polynomial.algHom_ext
      simp only [AlgHom.comp_apply, Polynomial.aeval_X]
      change mvEv (MvPolynomial.X 0) = x₀
      simp [mvEv]
    simpa [Polynomial.aeval_def] using AlgHom.congr_fun hcomp P
  rw [← hevP]
  exact hev0

private lemma coeff_mul_top {A B : Polynomial k} {dA dB : ℕ}
    (hA : A.natDegree ≤ dA) (hB : B.natDegree ≤ dB) :
    (A * B).coeff (dA + dB) = A.coeff dA * B.coeff dB := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (dA, dB)]
  · intro x hx hne
    have hadd : x.1 + x.2 = dA + dB := by simpa using hx
    by_cases h1 : dA < x.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hA h1), zero_mul]
    · have h2 : dB < x.2 := by
        by_contra h2
        apply hne
        ext <;> dsimp only <;> omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hB h2), mul_zero]
  · intro hc
    exact absurd (by simp) hc

lemma Lpoly_natDegree_le (l₀ l₁ : k) : (Lpoly l₀ l₁).natDegree ≤ 1 := by
  dsimp [Lpoly]
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
  exact le_trans Polynomial.natDegree_mul_le (by simp)

lemma gX2_pow_top {f : Polynomial k} (hm : f.Monic) (hd : f.natDegree = 6) (l₀ l₁ : k) :
    ∀ m : ℕ,
      let P := (toQuad f (gX2 f l₀ l₁ ^ m)).fst
      let Q := (toQuad f (gX2 f l₀ l₁ ^ m)).snd
      (Even m → P.natDegree ≤ 3 * m ∧ P.coeff (3 * m) = 1 ∧
        (m = 0 → Q = 0) ∧ (2 ≤ m → Q.natDegree ≤ 3 * m - 5)) ∧
      (Odd m → P.natDegree ≤ 3 * m - 2 ∧ Q.natDegree ≤ 3 * m - 3 ∧ Q.coeff (3 * m - 3) = 1) := by
  have hLdeg : (Lpoly l₀ l₁).natDegree ≤ 1 := Lpoly_natDegree_le l₀ l₁
  have hf6 : f.coeff 6 = 1 := by rw [← hd]; exact hm.leadingCoeff
  intro m
  induction m with
  | zero =>
    dsimp only
    rw [pow_zero, map_one]
    refine ⟨fun _ => ⟨by simp, by simp, fun _ => rfl, fun h => by omega⟩,
      fun h => absurd h (by decide)⟩
  | succ m ih =>
    dsimp only at ih ⊢
    rw [pow_succ (gX2 f l₀ l₁) m, map_mul, toQuad_gX2]
    set Pm := (toQuad f (gX2 f l₀ l₁ ^ m)).fst
    set Qm := (toQuad f (gX2 f l₀ l₁ ^ m)).snd
    have hfst : (toQuad f (gX2 f l₀ l₁ ^ m) * ⟨Lpoly l₀ l₁, 1⟩).fst =
        Pm * Lpoly l₀ l₁ + f * Qm := by
      simp [Pm, Qm]
    have hsnd : (toQuad f (gX2 f l₀ l₁ ^ m) * ⟨Lpoly l₀ l₁, 1⟩).snd =
        Pm + Qm * Lpoly l₀ l₁ := by
      simp [Pm, Qm]
    rw [hfst, hsnd]
    constructor
    · intro hev
      have hodd : Odd m := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hev)
      obtain ⟨hPm, hQm, hQm_top⟩ := ih.2 hodd
      have hm1 : 1 ≤ m := by rcases hodd with ⟨r, rfl⟩; omega
      have hPL : (Pm * Lpoly l₀ l₁).natDegree ≤ 3 * m - 1 := by
        have := Polynomial.natDegree_mul_le (p := Pm) (q := Lpoly l₀ l₁)
        omega
      have hfQ : (f * Qm).natDegree ≤ 3 * (m + 1) := by
        have := Polynomial.natDegree_mul_le (p := f) (q := Qm)
        omega
      have hPdeg : (Pm * Lpoly l₀ l₁ + f * Qm).natDegree ≤ 3 * (m + 1) :=
        le_trans (Polynomial.natDegree_add_le _ _) (max_le (by omega) hfQ)
      have hPtop : (Pm * Lpoly l₀ l₁ + f * Qm).coeff (3 * (m + 1)) = 1 := by
        rw [Polynomial.coeff_add,
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hPL (by omega)), zero_add]
        have hidx : 3 * (m + 1) = 6 + (3 * m - 3) := by omega
        rw [hidx, coeff_mul_top (by omega : f.natDegree ≤ 6) hQm, hf6, hQm_top, one_mul]
      have hQdeg : (Pm + Qm * Lpoly l₀ l₁).natDegree ≤ 3 * (m + 1) - 5 := by
        have hQL : (Qm * Lpoly l₀ l₁).natDegree ≤ 3 * m - 2 := by
          have := Polynomial.natDegree_mul_le (p := Qm) (q := Lpoly l₀ l₁)
          omega
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by omega) (by omega))
      exact ⟨hPdeg, hPtop, fun h => by omega, fun _ => hQdeg⟩
    · intro hodd
      have hev : Even m := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
      obtain ⟨hPm, hPm_top, hQm0, hQm2⟩ := ih.1 hev
      have hPL : (Pm * Lpoly l₀ l₁).natDegree ≤ 3 * (m + 1) - 2 := by
        have := Polynomial.natDegree_mul_le (p := Pm) (q := Lpoly l₀ l₁)
        omega
      have hfQ : (f * Qm).natDegree ≤ 3 * (m + 1) - 2 := by
        by_cases hm0 : m = 0
        · rw [hQm0 hm0, mul_zero]; simp
        · have hm2 : 2 ≤ m := by rcases hev with ⟨r, rfl⟩; omega
          have hq := hQm2 hm2
          have := Polynomial.natDegree_mul_le (p := f) (q := Qm)
          omega
      have hPdeg : (Pm * Lpoly l₀ l₁ + f * Qm).natDegree ≤ 3 * (m + 1) - 2 :=
        le_trans (Polynomial.natDegree_add_le _ _) (max_le hPL hfQ)
      have hQL_lt : ∀ d : ℕ, 3 * m ≤ d → (Qm * Lpoly l₀ l₁).coeff d = 0 := by
        intro d hd_le
        by_cases hm0 : m = 0
        · rw [hQm0 hm0, zero_mul, Polynomial.coeff_zero]
        · have hm2 : 2 ≤ m := by rcases hev with ⟨r, rfl⟩; omega
          have hq := hQm2 hm2
          have hql := Polynomial.natDegree_mul_le (p := Qm) (q := Lpoly l₀ l₁)
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hQdeg : (Pm + Qm * Lpoly l₀ l₁).natDegree ≤ 3 * (m + 1) - 3 := by
        apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
        intro d hd_gt
        rw [Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          hQL_lt d (by omega), add_zero]
      have hQtop : (Pm + Qm * Lpoly l₀ l₁).coeff (3 * (m + 1) - 3) = 1 := by
        rw [show 3 * (m + 1) - 3 = 3 * m by omega, Polynomial.coeff_add, hPm_top,
          hQL_lt (3 * m) le_rfl, add_zero]
      exact ⟨hPdeg, hQdeg, hQtop⟩

lemma gX1_mul_gX2_pow_top {f : Polynomial k} (hm : f.Monic) (hd : f.natDegree = 6) (δ l₀ l₁ : k)
    (n : ℕ) (hn : 2 ≤ n) :
    let b₁ := gX1 f δ * gX2 f l₀ l₁ ^ (n - 1)
    let b₂ := gX1 f δ ^ 2 * gX2 f l₀ l₁ ^ (n - 2)
    (Even n →
      (toQuad f b₁).fst.coeff (3 * n) = 0 ∧ (toQuad f b₁).snd.coeff (3 * n - 3) = 1 ∧
      (toQuad f b₂).fst.coeff (3 * n) = 1 ∧ (toQuad f b₂).snd.coeff (3 * n - 3) = 0) ∧
    (Odd n →
      (toQuad f b₁).fst.coeff (3 * n) = 1 ∧ (toQuad f b₁).snd.coeff (3 * n - 3) = 0 ∧
      (toQuad f b₂).fst.coeff (3 * n) = 0 ∧ (toQuad f b₂).snd.coeff (3 * n - 3) = 1) := by
  have hXD_mon : (Polynomial.X * D0poly δ).Monic := (Polynomial.monic_X).mul (D0poly_monic δ)
  have hXD_deg : (Polynomial.X * D0poly δ).natDegree = 3 := by
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (D0poly_monic δ).ne_zero,
      Polynomial.natDegree_X, D0poly_natDegree]
  have hXD_c3 : (Polynomial.X * D0poly δ).coeff 3 = 1 := by
    rw [← hXD_deg]; exact hXD_mon.leadingCoeff
  have hXD2_mon : ((Polynomial.X * D0poly δ) ^ 2).Monic := hXD_mon.pow 2
  have hXD2_deg : ((Polynomial.X * D0poly δ) ^ 2).natDegree = 6 := by
    rw [Polynomial.natDegree_pow, hXD_deg]
  have hXD2_c6 : ((Polynomial.X * D0poly δ) ^ 2).coeff 6 = 1 := by
    rw [← hXD2_deg]; exact hXD2_mon.leadingCoeff
  have hq1 : toQuad f (gX1 f δ * gX2 f l₀ l₁ ^ (n - 1)) =
      ⟨(Polynomial.X * D0poly δ) * (toQuad f (gX2 f l₀ l₁ ^ (n - 1))).fst,
       (Polynomial.X * D0poly δ) * (toQuad f (gX2 f l₀ l₁ ^ (n - 1))).snd⟩ := by
    rw [map_mul, toQuad_gX1]
    exact QuadAlg.ext (by simp) (by simp)
  have hq2 : toQuad f (gX1 f δ ^ 2 * gX2 f l₀ l₁ ^ (n - 2)) =
      ⟨(Polynomial.X * D0poly δ) ^ 2 * (toQuad f (gX2 f l₀ l₁ ^ (n - 2))).fst,
       (Polynomial.X * D0poly δ) ^ 2 * (toQuad f (gX2 f l₀ l₁ ^ (n - 2))).snd⟩ := by
    rw [map_mul, map_pow, toQuad_gX1]
    have hsq : (⟨Polynomial.X * D0poly δ, 0⟩ : QuadAlg f) ^ 2 = ⟨(Polynomial.X * D0poly δ) ^ 2, 0⟩ := by
      rw [sq]; exact QuadAlg.ext (by simp [sq]) (by simp)
    rw [hsq]
    exact QuadAlg.ext (by simp) (by simp)
  have htop1 := gX2_pow_top hm hd l₀ l₁ (n - 1)
  have htop2 := gX2_pow_top hm hd l₀ l₁ (n - 2)
  dsimp only at htop1 htop2 ⊢
  rw [hq1, hq2]
  dsimp only
  constructor
  · intro hev
    have hodd1 : Odd (n - 1) := by rcases hev with ⟨r, rfl⟩; exact ⟨r - 1, by omega⟩
    have hev2 : Even (n - 2) := by rcases hev with ⟨r, rfl⟩; exact ⟨r - 1, by omega⟩
    obtain ⟨hP1, hQ1, hQ1_top⟩ := htop1.2 hodd1
    obtain ⟨hP2, hP2_top, hQ2_0, hQ2_2⟩ := htop2.1 hev2
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hmul := Polynomial.natDegree_mul_le (p := Polynomial.X * D0poly δ)
        (q := (toQuad f (gX2 f l₀ l₁ ^ (n - 1))).fst)
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · rw [show 3 * n - 3 = 3 + (3 * (n - 1) - 3) by omega,
        coeff_mul_top hXD_deg.le hQ1, hXD_c3, hQ1_top, one_mul]
    · rw [show 3 * n = 6 + 3 * (n - 2) by omega,
        coeff_mul_top hXD2_deg.le hP2, hXD2_c6, hP2_top, one_mul]
    · by_cases hn2 : n = 2
      · subst hn2; rw [hQ2_0 rfl, mul_zero, Polynomial.coeff_zero]
      · have hn4 : 4 ≤ n := by rcases hev with ⟨r, rfl⟩; omega
        have hq := hQ2_2 (by omega)
        have hmul := Polynomial.natDegree_mul_le (p := (Polynomial.X * D0poly δ) ^ 2)
          (q := (toQuad f (gX2 f l₀ l₁ ^ (n - 2))).snd)
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · intro hodd
    have hn3 : 3 ≤ n := by rcases hodd with ⟨r, rfl⟩; omega
    have hev1 : Even (n - 1) := by rcases hodd with ⟨r, rfl⟩; exact ⟨r, by omega⟩
    have hodd2 : Odd (n - 2) := by rcases hodd with ⟨r, rfl⟩; exact ⟨r - 1, by omega⟩
    obtain ⟨hP1, hP1_top, hQ1_0, hQ1_2⟩ := htop1.1 hev1
    obtain ⟨hP2, hQ2, hQ2_top⟩ := htop2.2 hodd2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show 3 * n = 3 + 3 * (n - 1) by omega,
        coeff_mul_top hXD_deg.le hP1, hXD_c3, hP1_top, one_mul]
    · have hm2 : 2 ≤ n - 1 := by omega
      have hq := hQ1_2 hm2
      have hmul := Polynomial.natDegree_mul_le (p := Polynomial.X * D0poly δ)
        (q := (toQuad f (gX2 f l₀ l₁ ^ (n - 1))).snd)
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · have hmul := Polynomial.natDegree_mul_le (p := (Polynomial.X * D0poly δ) ^ 2)
        (q := (toQuad f (gX2 f l₀ l₁ ^ (n - 2))).fst)
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · rw [show 3 * n - 3 = 6 + (3 * (n - 2) - 3) by omega,
        coeff_mul_top hXD2_deg.le hQ2, hXD2_c6, hQ2_top, one_mul]

lemma gX2_pow_eval_at_root {f : Polynomial k} {l₀ l₁ x₀ a : k}
    (hL : (Lpoly l₀ l₁).eval x₀ = a) (hf : f.eval x₀ = a ^ 2) :
    ∀ m : ℕ, 1 ≤ m →
      (toQuad f (gX2 f l₀ l₁ ^ m)).fst.eval x₀ = 2 ^ (m - 1) * a ^ m ∧
      (toQuad f (gX2 f l₀ l₁ ^ m)).snd.eval x₀ = 2 ^ (m - 1) * a ^ (m - 1) := by
  intro m
  induction m with
  | zero => intro hc; omega
  | succ m ih =>
    intro _
    by_cases hm0 : m = 0
    · subst hm0
      simp [toQuad_gX2, hL]
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      obtain ⟨hP, hQ⟩ := ih (by omega)
      rw [pow_succ (gX2 f l₀ l₁) (r + 1), map_mul, toQuad_gX2]
      simp only [QuadAlg.mul_fst, QuadAlg.mul_snd, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_one, hL, hf, hP, hQ, Nat.succ_eq_add_one, Nat.add_sub_cancel]
      constructor <;> ring

lemma gT_mem_degBound {f : Polynomial k} {δ l₀ l₁ g₀ g₁ g₂ g₃ : k}
    (hG : f - Lpoly l₀ l₁ ^ 2 - Polynomial.X ^ 2 * D0poly δ ^ 2 =
      D0poly δ * (Polynomial.C (g₃ + δ) * Polynomial.X ^ 3 +
        Polynomial.C g₂ * Polynomial.X ^ 2 +
        Polynomial.C g₁ * Polynomial.X + Polynomial.C g₀)) :
    gT f δ l₀ l₁ ∈ degBound f 6 := by
  rw [mem_degBound_iff]
  have hq : toQuad f (gT f δ l₀ l₁) =
      ⟨Polynomial.X * (2 * Lpoly l₀ l₁ ^ 2 +
        D0poly δ * (Polynomial.C (g₃ + δ) * Polynomial.X ^ 3 +
          Polynomial.C g₂ * Polynomial.X ^ 2 +
          Polynomial.C g₁ * Polynomial.X + Polynomial.C g₀)),
       Polynomial.X * (2 * Lpoly l₀ l₁)⟩ := by
    dsimp [gT]
    rw [map_mul, map_sub, map_pow, map_mul, map_pow, map_pow, toQuad_coordX, toQuad_gX2, toQuad_gX0]
    have hL2 : (⟨Lpoly l₀ l₁, 1⟩ : QuadAlg f) ^ 2 = ⟨Lpoly l₀ l₁ ^ 2 + f, 2 * Lpoly l₀ l₁⟩ := by
      rw [sq]
      apply QuadAlg.ext <;> simp <;> ring
    have hX2 : (⟨Polynomial.X, 0⟩ : QuadAlg f) ^ 2 = ⟨Polynomial.X ^ 2, 0⟩ := by
      rw [sq]; exact QuadAlg.ext (by simp [sq]) (by simp)
    have hD2 : (⟨D0poly δ, 0⟩ : QuadAlg f) ^ 2 = ⟨D0poly δ ^ 2, 0⟩ := by
      rw [sq]; exact QuadAlg.ext (by simp [sq]) (by simp)
    rw [hL2, hX2, hD2]
    apply QuadAlg.ext
    · simp only [QuadAlg.mul_fst, QuadAlg.sub_fst, QuadAlg.mul_snd, QuadAlg.sub_snd,
        zero_mul, mul_zero, add_zero, sub_zero]
      rw [← hG]; ring
    · simp only [QuadAlg.mul_snd, QuadAlg.sub_snd, QuadAlg.mul_fst, QuadAlg.sub_fst,
        zero_mul, mul_zero, add_zero, sub_zero]
  rw [hq]
  dsimp only
  have hLdeg : (Lpoly l₀ l₁).natDegree ≤ 1 := Lpoly_natDegree_le l₀ l₁
  refine ⟨?_, fun hc => by omega, fun _ => ?_⟩
  · have hGdeg : (Polynomial.C (g₃ + δ) * Polynomial.X ^ 3 +
        Polynomial.C g₂ * Polynomial.X ^ 2 +
        Polynomial.C g₁ * Polynomial.X + Polynomial.C g₀).natDegree ≤ 3 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        · exact le_trans Polynomial.natDegree_mul_le (by simp)
        · exact le_trans Polynomial.natDegree_mul_le (by simp)
      · exact le_trans Polynomial.natDegree_mul_le (by simp)
    have h2L2 : (2 * Lpoly l₀ l₁ ^ 2).natDegree ≤ 2 := by
      refine le_trans Polynomial.natDegree_mul_le ?_
      have h2d : (2 : Polynomial k).natDegree = 0 := Polynomial.natDegree_ofNat 2
      have hLd : (Lpoly l₀ l₁ ^ 2).natDegree ≤ 2 := le_trans Polynomial.natDegree_pow_le (by omega)
      omega
    have hDG : (D0poly δ * (Polynomial.C (g₃ + δ) * Polynomial.X ^ 3 +
        Polynomial.C g₂ * Polynomial.X ^ 2 +
        Polynomial.C g₁ * Polynomial.X + Polynomial.C g₀)).natDegree ≤ 5 := by
      have := Polynomial.natDegree_mul_le (p := D0poly δ)
        (q := Polynomial.C (g₃ + δ) * Polynomial.X ^ 3 +
          Polynomial.C g₂ * Polynomial.X ^ 2 +
          Polynomial.C g₁ * Polynomial.X + Polynomial.C g₀)
      rw [D0poly_natDegree] at this
      omega
    have hsum : (2 * Lpoly l₀ l₁ ^ 2 +
        D0poly δ * (Polynomial.C (g₃ + δ) * Polynomial.X ^ 3 +
          Polynomial.C g₂ * Polynomial.X ^ 2 +
          Polynomial.C g₁ * Polynomial.X + Polynomial.C g₀)).natDegree ≤ 5 :=
      le_trans (Polynomial.natDegree_add_le _ _) (max_le (by omega) hDG)
    have hmul := Polynomial.natDegree_mul_le (p := Polynomial.X)
      (q := 2 * Lpoly l₀ l₁ ^ 2 + D0poly δ * (Polynomial.C (g₃ + δ) * Polynomial.X ^ 3 +
        Polynomial.C g₂ * Polynomial.X ^ 2 + Polynomial.C g₁ * Polynomial.X + Polynomial.C g₀))
    simp only [Polynomial.natDegree_X] at hmul
    omega
  · have h2L : (2 * Lpoly l₀ l₁).natDegree ≤ 1 := by
      have := Polynomial.natDegree_mul_le (p := (2 : Polynomial k)) (q := Lpoly l₀ l₁)
      have h2d : (2 : Polynomial k).natDegree = 0 := Polynomial.natDegree_ofNat 2
      omega
    have hmul := Polynomial.natDegree_mul_le (p := Polynomial.X) (q := 2 * Lpoly l₀ l₁)
    simp only [Polynomial.natDegree_X] at hmul
    omega

lemma deg4_surj_of_tri {f : Polynomial k} {H : Submodule k (HyperellipticCoordRing f)}
    (Φ : H →ₗ[k] (Fin 4 → k)) (n : ℕ)
    {b₀ b₁ b₂ b₃ : H}
    (htop_ev : Even n → Φ b₁ 0 = 0 ∧ Φ b₁ 1 = 1 ∧ Φ b₂ 0 = 1 ∧ Φ b₂ 1 = 0)
    (htop_od : Odd n → Φ b₁ 0 = 1 ∧ Φ b₁ 1 = 0 ∧ Φ b₂ 0 = 0 ∧ Φ b₂ 1 = 1)
    (hloc1 : Φ b₁ 2 = 0 ∧ Φ b₁ 3 = 0)
    (hloc2 : Φ b₂ 2 = 0 ∧ Φ b₂ 3 = 0)
    (h02 : Φ b₀ 2 ≠ 0) (h32 : Φ b₃ 2 = 0) (h33 : Φ b₃ 3 ≠ 0) :
    ∀ v : Fin 4 → k, ∃ c₀ c₁ c₂ c₃ : k, ∃ hmem :
      algebraMap k _ c₀ * b₀.1 + algebraMap k _ c₁ * b₁.1 +
      algebraMap k _ c₂ * b₂.1 + algebraMap k _ c₃ * b₃.1 ∈ H,
      Φ ⟨_, hmem⟩ = v := by
  intro v
  let c₀ : k := v 2 / Φ b₀ 2
  let c₃ : k := (v 3 - c₀ * Φ b₀ 3) / Φ b₃ 3
  let r₀ : k := v 0 - c₀ * Φ b₀ 0 - c₃ * Φ b₃ 0
  let r₁ : k := v 1 - c₀ * Φ b₀ 1 - c₃ * Φ b₃ 1
  by_cases hev : Even n
  · obtain ⟨h10, h11, h20, h21⟩ := htop_ev hev
    let w : H := c₀ • b₀ + r₁ • b₁ + r₀ • b₂ + c₃ • b₃
    have hw_eq : algebraMap k _ c₀ * b₀.1 + algebraMap k _ r₁ * b₁.1 +
        algebraMap k _ r₀ * b₂.1 + algebraMap k _ c₃ * b₃.1 = w.1 := by
      simp only [w, Submodule.coe_add, SetLike.val_smul, smul_coordRing]
    refine ⟨c₀, r₁, r₀, c₃, hw_eq ▸ w.2, ?_⟩
    have hsub : (⟨_, hw_eq ▸ w.2⟩ : H) = w := Subtype.ext hw_eq
    rw [hsub]
    ext i
    dsimp only [w]
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases i
    · change c₀ * Φ b₀ 0 + r₁ * Φ b₁ 0 + r₀ * Φ b₂ 0 + c₃ * Φ b₃ 0 = v 0
      rw [h10, h20]; dsimp only [r₀]; ring
    · change c₀ * Φ b₀ 1 + r₁ * Φ b₁ 1 + r₀ * Φ b₂ 1 + c₃ * Φ b₃ 1 = v 1
      rw [h11, h21]; dsimp only [r₁]; ring
    · change c₀ * Φ b₀ 2 + r₁ * Φ b₁ 2 + r₀ * Φ b₂ 2 + c₃ * Φ b₃ 2 = v 2
      rw [hloc1.1, hloc2.1, h32]; dsimp only [c₀]; simp [div_mul_cancel₀ _ h02]
    · change c₀ * Φ b₀ 3 + r₁ * Φ b₁ 3 + r₀ * Φ b₂ 3 + c₃ * Φ b₃ 3 = v 3
      rw [hloc1.2, hloc2.2]; dsimp only [c₃]; rw [mul_zero, mul_zero, add_zero, add_zero, div_mul_cancel₀ _ h33]; ring
  · have hodd : Odd n := Nat.not_even_iff_odd.mp hev
    obtain ⟨h10, h11, h20, h21⟩ := htop_od hodd
    let w : H := c₀ • b₀ + r₀ • b₁ + r₁ • b₂ + c₃ • b₃
    have hw_eq : algebraMap k _ c₀ * b₀.1 + algebraMap k _ r₀ * b₁.1 +
        algebraMap k _ r₁ * b₂.1 + algebraMap k _ c₃ * b₃.1 = w.1 := by
      simp only [w, Submodule.coe_add, SetLike.val_smul, smul_coordRing]
    refine ⟨c₀, r₀, r₁, c₃, hw_eq ▸ w.2, ?_⟩
    have hsub : (⟨_, hw_eq ▸ w.2⟩ : H) = w := Subtype.ext hw_eq
    rw [hsub]
    ext i
    dsimp only [w]
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases i
    · change c₀ * Φ b₀ 0 + r₀ * Φ b₁ 0 + r₁ * Φ b₂ 0 + c₃ * Φ b₃ 0 = v 0
      rw [h10, h20]; dsimp only [r₀]; ring
    · change c₀ * Φ b₀ 1 + r₀ * Φ b₁ 1 + r₁ * Φ b₂ 1 + c₃ * Φ b₃ 1 = v 1
      rw [h11, h21]; dsimp only [r₁]; ring
    · change c₀ * Φ b₀ 2 + r₀ * Φ b₁ 2 + r₁ * Φ b₂ 2 + c₃ * Φ b₃ 2 = v 2
      rw [hloc1.1, hloc2.1, h32]; dsimp only [c₀]; simp [div_mul_cancel₀ _ h02]
    · change c₀ * Φ b₀ 3 + r₀ * Φ b₁ 3 + r₁ * Φ b₂ 3 + c₃ * Φ b₃ 3 = v 3
      rw [hloc1.2, hloc2.2]; dsimp only [c₃]; rw [mul_zero, mul_zero, add_zero, add_zero, div_mul_cancel₀ _ h33]; ring

-- ============================================================
-- Case 3: D = K + 2p, p = (0, alpha), alpha != 0 (cuspidal quartic)
-- ============================================================

private lemma case3_H1 (h2 : (2 : k) ≠ 0) {f : Polynomial k} {α : k}
    (hf0 : f.eval 0 = α ^ 2) (hα : α ≠ 0)
    (l₀ l₁ : k)
    (hgX0_mem : gX0 f 0 ∈ H0_cusp f α 1)
    (hgX1_mem : gX1 f 0 ∈ H0_cusp f α 1)
    (hgX2_mem : gX2 f l₀ l₁ ∈ H0_cusp f α 1) :
    ∃ e1 : (Fin 3 → k) ≃ₗ[k] H0_cusp f α 1,
      ∀ c, (e1 c).1 = algebraMap k _ (c 0) * gX0 f 0 + algebraMap k _ (c 1) * gX1 f 0 +
        algebraMap k _ (c 2) * gX2 f l₀ l₁ := by
  have hD0 : D0poly (0 : k) = Polynomial.X ^ 2 := by dsimp [D0poly]; simp [sq]
  let toF : (Fin 3 → k) → H0_cusp f α 1 := fun c =>
    ⟨algebraMap k _ (c 0) * gX0 f 0 + algebraMap k _ (c 1) * gX1 f 0 +
      algebraMap k _ (c 2) * gX2 f l₀ l₁, by
      simp only [← smul_coordRing]
      exact Submodule.add_mem _
        (Submodule.add_mem _ (Submodule.smul_mem _ _ hgX0_mem) (Submodule.smul_mem _ _ hgX1_mem))
        (Submodule.smul_mem _ _ hgX2_mem)⟩
  let invF : H0_cusp f α 1 → (Fin 3 → k) := fun g =>
    ![(toQuad f g.1).fst.coeff 2, (toQuad f g.1).fst.coeff 3, (toQuad f g.1).snd.coeff 0]
  refine ⟨{
    toFun := toF
    invFun := invF
    map_add' := fun a b => Subtype.ext (by
      change algebraMap k _ (a 0 + b 0) * gX0 f 0 + algebraMap k _ (a 1 + b 1) * gX1 f 0 +
        algebraMap k _ (a 2 + b 2) * gX2 f l₀ l₁ =
        (algebraMap k _ (a 0) * gX0 f 0 + algebraMap k _ (a 1) * gX1 f 0 +
          algebraMap k _ (a 2) * gX2 f l₀ l₁) +
        (algebraMap k _ (b 0) * gX0 f 0 + algebraMap k _ (b 1) * gX1 f 0 +
          algebraMap k _ (b 2) * gX2 f l₀ l₁)
      simp only [map_add]; ring)
    map_smul' := fun r a => Subtype.ext (by
      change algebraMap k _ (r * a 0) * gX0 f 0 + algebraMap k _ (r * a 1) * gX1 f 0 +
        algebraMap k _ (r * a 2) * gX2 f l₀ l₁ =
        r • (algebraMap k _ (a 0) * gX0 f 0 + algebraMap k _ (a 1) * gX1 f 0 +
          algebraMap k _ (a 2) * gX2 f l₀ l₁)
      rw [smul_coordRing]
      simp only [map_mul]; ring)
    left_inv := fun c => by
      have hq : toQuad f (toF c).1 =
          ⟨Polynomial.C (c 0) * Polynomial.X ^ 2 + Polynomial.C (c 1) * Polynomial.X ^ 3 +
            Polynomial.C (c 2) * Lpoly l₀ l₁, Polynomial.C (c 2)⟩ := by
        dsimp [toF]
        simp only [map_add, map_mul, AlgHom.commutes, toQuad_gX0, toQuad_gX1, toQuad_gX2, hD0]
        apply QuadAlg.ext
        · simp only [QuadAlg.add_fst, QuadAlg.mul_fst, QuadAlg.algebraMap_fst,
            QuadAlg.algebraMap_snd, zero_mul, mul_zero, add_zero]
          ring
        · simp only [QuadAlg.add_snd, QuadAlg.mul_snd, QuadAlg.algebraMap_fst,
            QuadAlg.algebraMap_snd, zero_mul, mul_zero, add_zero, zero_add, mul_one]
      have hL2 : (Lpoly l₀ l₁).coeff 2 = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (Lpoly_natDegree_le l₀ l₁) (by decide))
      have hL3 : (Lpoly l₀ l₁).coeff 3 = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (Lpoly_natDegree_le l₀ l₁) (by decide))
      ext i
      dsimp [invF]
      rw [hq]
      fin_cases i
      · simp [hL2]
      · simp [hL3]
      · simp
    right_inv := fun g => by
      apply Subtype.ext
      let w : HyperellipticCoordRing f := g.1 - (toF (invF g)).1
      have hw_mem : w ∈ H0_cusp f α 1 := Submodule.sub_mem _ g.2 (toF (invF g)).2
      have hP3 : (toQuad f g.1).fst.natDegree ≤ 3 := ((mem_degBound_iff f 3 g.1).mp g.2.1).1
      have hQ0 : (toQuad f g.1).snd.natDegree ≤ 0 :=
        ((mem_degBound_iff f 3 g.1).mp g.2.1).2.2 (by decide)
      have hQc : (toQuad f g.1).snd = Polynomial.C ((toQuad f g.1).snd.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hQ0)
      have hqw : toQuad f w =
          ⟨(toQuad f g.1).fst -
            (Polynomial.C ((toQuad f g.1).fst.coeff 2) * Polynomial.X ^ 2 +
             Polynomial.C ((toQuad f g.1).fst.coeff 3) * Polynomial.X ^ 3 +
             Polynomial.C ((toQuad f g.1).snd.coeff 0) * Lpoly l₀ l₁), 0⟩ := by
        dsimp [w, toF, invF]
        simp only [map_sub, map_add, map_mul, AlgHom.commutes, toQuad_gX0,
          toQuad_gX1, toQuad_gX2, hD0]
        apply QuadAlg.ext
        · simp only [QuadAlg.sub_fst, QuadAlg.add_fst, QuadAlg.mul_fst, QuadAlg.algebraMap_fst,
            QuadAlg.algebraMap_snd, zero_mul, mul_zero, add_zero]
          ring
        · simp only [QuadAlg.sub_snd, QuadAlg.add_snd, QuadAlg.mul_snd, QuadAlg.algebraMap_fst,
            QuadAlg.algebraMap_snd, zero_mul, mul_zero, add_zero, mul_one]
          rw [← hQc]; ring
      have hPw_deg : (toQuad f w).fst.natDegree ≤ 1 := by
        rw [hqw]; dsimp only
        apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
        intro d hd1
        have hLd : (Lpoly l₀ l₁).coeff d = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (Lpoly_natDegree_le l₀ l₁) (by omega))
        match d with
        | 2 => simp [hLd]
        | 3 => simp [hLd]
        | d + 4 =>
          have hgd : (toQuad f g.1).fst.coeff (d + 4) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          simp [hgd, hLd]
      obtain ⟨r, _, _, hiff⟩ := mem_pointIdeal_pow_iff_smooth h2 f 0 α hα hf0 2
      have hdvd := (hiff w).mp hw_mem.2
      rw [hqw] at hdvd
      simp only [map_zero, zero_mul, add_zero, Polynomial.comp_X] at hdvd
      have hPw0 : (toQuad f w).fst = 0 := by
        rcases hdvd with ⟨q, hq⟩
        by_cases hq0 : q = 0
        · rw [hqw]; simp [hq, hq0]
        · exfalso
          have hnd : (Polynomial.X ^ 2 * q).natDegree = 2 + q.natDegree := by
            rw [Polynomial.natDegree_mul (pow_ne_zero 2 Polynomial.X_ne_zero) hq0,
              Polynomial.natDegree_X_pow]
          rw [hqw] at hPw_deg
          dsimp only at hPw_deg
          rw [hq] at hPw_deg
          omega
      have hw0 : w = 0 := by
        apply toQuad_injective f
        rw [map_zero]
        exact QuadAlg.ext hPw0 (by rw [hqw]; rfl)
      exact (sub_eq_zero.mp hw0).symm
  }, fun c => rfl⟩

private lemma case3_step (h2 : (2 : k) ≠ 0) {f : Polynomial k} (hm : f.Monic) (hd : f.natDegree = 6)
    {α : k} (hf0 : f.eval 0 = α ^ 2) (hα : α ≠ 0) (l₁ : k)
    (hgX0_mem : gX0 f 0 ∈ H0_cusp f α 1)
    (hgX1_mem : gX1 f 0 ∈ H0_cusp f α 1)
    (hgX2_mem : gX2 f α l₁ ∈ H0_cusp f α 1)
    (hgT_mem : gT f 0 α l₁ ∈ H0_cusp f α 2)
    (h0_cusp : ∀ g, g ∈ H0_cusp f α 0 ↔ ∃ c : k, g = algebraMap k _ c)
    (hmul_cusp : ∀ r s g₁ g₂, g₁ ∈ H0_cusp f α r → g₂ ∈ H0_cusp f α s →
      g₁ * g₂ ∈ H0_cusp f α (r + s))
    (n : ℕ) (hn : 2 ≤ n) :
    ∃ Φ : H0_cusp f α n →ₗ[k] (Fin 4 → k),
      (∀ h ∈ H0_cusp f α (n - 1), ∀ hmem : gX0 f 0 * h ∈ H0_cusp f α n, Φ ⟨gX0 f 0 * h, hmem⟩ = 0) ∧
      (∀ g : H0_cusp f α n, Φ g = 0 → ∃ h ∈ H0_cusp f α (n - 1), g.1 = gX0 f 0 * h) ∧
      (∀ v : Fin 4 → k, ∃ c₀ c₁ c₂ c₃ : k, ∃ hmem :
        algebraMap k _ c₀ * gX2 f α l₁ ^ n +
        algebraMap k _ c₁ * (gX1 f 0 * gX2 f α l₁ ^ (n - 1)) +
        algebraMap k _ c₂ * (gX1 f 0 ^ 2 * gX2 f α l₁ ^ (n - 2)) +
        algebraMap k _ c₃ * (gX2 f α l₁ ^ (n - 2) * gT f 0 α l₁) ∈ H0_cusp f α n,
        Φ ⟨_, hmem⟩ = v) := by
  have hD0 : D0poly (0 : k) = Polynomial.X ^ 2 := by dsimp [D0poly]; simp [sq]
  let Φ : H0_cusp f α n →ₗ[k] (Fin 4 → k) :=
    { toFun := fun g =>
        ![(toQuad f g.1).fst.coeff (3 * n),
          (toQuad f g.1).snd.coeff (3 * n - 3),
          (toQuad f g.1).snd.coeff 0,
          (toQuad f g.1).snd.coeff 1]
      map_add' := fun a b => by
        ext i; fin_cases i <;> simp [map_add]
      map_smul' := fun r a => by
        ext i; fin_cases i <;> simp [map_smul] }
  refine ⟨Φ, ?_, ?_, ?_⟩
  · intro h hh hmem
    have hdeg := (mem_degBound_iff f (3 * (n - 1)) h).mp hh.1
    have hq : toQuad f (gX0 f 0 * h) =
        ⟨Polynomial.X ^ 2 * (toQuad f h).fst, Polynomial.X ^ 2 * (toQuad f h).snd⟩ := by
      rw [map_mul, toQuad_gX0, hD0]; exact QuadAlg.ext (by simp) (by simp)
    ext i
    dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hq]
    dsimp only
    fin_cases i
    · change (Polynomial.X ^ 2 * (toQuad f h).fst).coeff (3 * n) = 0
      have := Polynomial.natDegree_mul_le (p := (Polynomial.X : Polynomial k) ^ 2)
        (q := (toQuad f h).fst)
      rw [Polynomial.natDegree_X_pow] at this
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hdeg.1; omega)
    · change (Polynomial.X ^ 2 * (toQuad f h).snd).coeff (3 * n - 3) = 0
      have := Polynomial.natDegree_mul_le (p := (Polynomial.X : Polynomial k) ^ 2)
        (q := (toQuad f h).snd)
      rw [Polynomial.natDegree_X_pow] at this
      have hqdeg := hdeg.2.2 (by omega)
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · change (Polynomial.X ^ 2 * (toQuad f h).snd).coeff 0 = 0
      simp [Polynomial.coeff_X_pow_mul']
    · change (Polynomial.X ^ 2 * (toQuad f h).snd).coeff 1 = 0
      simp [Polynomial.coeff_X_pow_mul']
  · intro g hΦ0
    have hdeg := (mem_degBound_iff f (3 * n) g.1).mp g.2.1
    have hc0 : (toQuad f g.1).fst.coeff (3 * n) = 0 := congrFun hΦ0 0
    have hc1 : (toQuad f g.1).snd.coeff (3 * n - 3) = 0 := congrFun hΦ0 1
    have hc2 : (toQuad f g.1).snd.coeff 0 = 0 := congrFun hΦ0 2
    have hc3 : (toQuad f g.1).snd.coeff 1 = 0 := congrFun hΦ0 3
    have hX2Q : Polynomial.X ^ 2 ∣ (toQuad f g.1).snd := by
      rw [Polynomial.X_pow_dvd_iff]
      intro d hd2
      match d with
      | 0 => exact hc2
      | 1 => exact hc3
    obtain ⟨r, hr0, hrdvd, hiff⟩ := mem_pointIdeal_pow_iff_smooth h2 f 0 α hα hf0 (2 * n)
    have hdiv_g : Polynomial.X ^ (2 * n) ∣ ((toQuad f g.1).fst + (toQuad f g.1).snd * r) := by
      have := (hiff g.1).mp g.2.2
      simpa [Polynomial.comp_X] using this
    have hX2P : Polynomial.X ^ 2 ∣ (toQuad f g.1).fst := by
      have h2div := dvd_trans (pow_dvd_pow Polynomial.X (by omega : 2 ≤ 2 * n)) hdiv_g
      have hEq : (toQuad f g.1).fst =
          ((toQuad f g.1).fst + (toQuad f g.1).snd * r) - (toQuad f g.1).snd * r := by ring
      rw [hEq]
      exact dvd_sub h2div (dvd_mul_of_dvd_left hX2Q r)
    rcases hX2P with ⟨P', hP'⟩
    rcases hX2Q with ⟨Q', hQ'⟩
    let h : HyperellipticCoordRing f := ofQuad f ⟨P', Q'⟩
    have hg_eq : g.1 = gX0 f 0 * h := by
      apply toQuad_injective f
      rw [map_mul, toQuad_gX0, hD0, toQuad_ofQuad]
      exact QuadAlg.ext (by simp [hP']) (by simp [hQ'])
    refine ⟨h, ⟨?_, ?_⟩, hg_eq⟩
    · change h ∈ degBound f (3 * (n - 1))
      rw [mem_degBound_iff, toQuad_ofQuad]
      dsimp only
      refine ⟨?_, fun hc => by omega, fun _ => ?_⟩
      · by_cases hP'0 : P' = 0
        · simp [hP'0]
        · have hnd : (toQuad f g.1).fst.natDegree = 2 + P'.natDegree := by
            rw [hP', Polynomial.natDegree_mul (pow_ne_zero 2 Polynomial.X_ne_zero) hP'0,
              Polynomial.natDegree_X_pow]
          have hlt : (toQuad f g.1).fst.natDegree < 3 * n := by
            by_contra hge
            have heq : (toQuad f g.1).fst.natDegree = 3 * n := by have := hdeg.1; omega
            have hne : (toQuad f g.1).fst ≠ 0 := by
              rw [hP']; exact mul_ne_zero (pow_ne_zero 2 Polynomial.X_ne_zero) hP'0
            exact Polynomial.leadingCoeff_ne_zero.mpr hne (by rw [Polynomial.leadingCoeff, heq]; exact hc0)
          omega
      · by_cases hQ'0 : Q' = 0
        · simp [hQ'0]
        · have hnd : (toQuad f g.1).snd.natDegree = 2 + Q'.natDegree := by
            rw [hQ', Polynomial.natDegree_mul (pow_ne_zero 2 Polynomial.X_ne_zero) hQ'0,
              Polynomial.natDegree_X_pow]
          have hlt : (toQuad f g.1).snd.natDegree < 3 * n - 3 := by
            by_contra hge
            have heq : (toQuad f g.1).snd.natDegree = 3 * n - 3 := by
              have := hdeg.2.2 (by omega); omega
            have hne : (toQuad f g.1).snd ≠ 0 := by
              rw [hQ']; exact mul_ne_zero (pow_ne_zero 2 Polynomial.X_ne_zero) hQ'0
            exact Polynomial.leadingCoeff_ne_zero.mpr hne (by rw [Polynomial.leadingCoeff, heq]; exact hc1)
          omega
    · obtain ⟨r', hr'0, hr'dvd, hiff'⟩ := mem_pointIdeal_pow_iff_smooth h2 f 0 α hα hf0 (2 * (n - 1))
      apply (hiff' h).mpr
      rw [toQuad_ofQuad]
      simp only [map_zero, add_zero, Polynomial.comp_X]
      have hdiv_h_r : Polynomial.X ^ (2 * (n - 1)) ∣ (P' + Q' * r) := by
        rw [hP', hQ', show Polynomial.X ^ 2 * P' + Polynomial.X ^ 2 * Q' * r =
          Polynomial.X ^ 2 * (P' + Q' * r) by ring] at hdiv_g
        rw [show 2 * n = 2 + 2 * (n - 1) by omega, pow_add] at hdiv_g
        exact (mul_dvd_mul_iff_left (pow_ne_zero 2 Polynomial.X_ne_zero)).mp hdiv_g
      have hrr' : Polynomial.X ^ (2 * (n - 1)) ∣ (r - r') :=
        smooth_r_sub_dvd h2 hα hr0 hr'0
          (dvd_trans (pow_dvd_pow Polynomial.X (by omega : 2 * (n - 1) ≤ 2 * n)) hrdvd) hr'dvd
      have hEq : P' + Q' * r' = (P' + Q' * r) - Q' * (r - r') := by ring
      rw [hEq]
      exact dvd_sub hdiv_h_r (dvd_mul_of_dvd_right hrr' Q')
  · have hpow_cusp : ∀ (r s : ℕ) (a : HyperellipticCoordRing f),
        a ∈ H0_cusp f α r → a ^ s ∈ H0_cusp f α (r * s) := fun r s a ha => by
      induction s with
      | zero => simpa [h0_cusp] using ⟨(1 : k), (map_one _).symm⟩
      | succ s ih =>
        rw [pow_succ a s, Nat.mul_succ]
        exact hmul_cusp (r * s) r _ _ ih ha
    have hb0_mem : gX2 f α l₁ ^ n ∈ H0_cusp f α n := by
      simpa using hpow_cusp 1 n _ hgX2_mem
    have hb1_mem : gX1 f 0 * gX2 f α l₁ ^ (n - 1) ∈ H0_cusp f α n := by
      have h := hmul_cusp 1 (n - 1) _ _ hgX1_mem (by simpa using hpow_cusp 1 (n - 1) _ hgX2_mem)
      rwa [show 1 + (n - 1) = n by omega] at h
    have hb2_mem : gX1 f 0 ^ 2 * gX2 f α l₁ ^ (n - 2) ∈ H0_cusp f α n := by
      have h1 : gX1 f 0 ^ 2 ∈ H0_cusp f α 2 := by simpa using hpow_cusp 1 2 _ hgX1_mem
      have h := hmul_cusp 2 (n - 2) _ _ h1 (by simpa using hpow_cusp 1 (n - 2) _ hgX2_mem)
      rwa [show 2 + (n - 2) = n by omega] at h
    have hb3_mem : gX2 f α l₁ ^ (n - 2) * gT f 0 α l₁ ∈ H0_cusp f α n := by
      have h := hmul_cusp (n - 2) 2 _ _ (by simpa using hpow_cusp 1 (n - 2) _ hgX2_mem) hgT_mem
      rwa [show (n - 2) + 2 = n by omega] at h
    let b₀ : H0_cusp f α n := ⟨_, hb0_mem⟩
    let b₁ : H0_cusp f α n := ⟨_, hb1_mem⟩
    let b₂ : H0_cusp f α n := ⟨_, hb2_mem⟩
    let b₃ : H0_cusp f α n := ⟨_, hb3_mem⟩
    have htop := gX1_mul_gX2_pow_top hm hd 0 α l₁ n hn
    have hL0 : (Lpoly α l₁).eval 0 = α := by simp [Lpoly]
    have hQn0 : (toQuad f (gX2 f α l₁ ^ n)).snd.coeff 0 = 2 ^ (n - 1) * α ^ (n - 1) := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      exact (gX2_pow_eval_at_root hL0 hf0 n (by omega)).2
    have hne_c : (2 : k) ^ (n - 1) * α ^ (n - 1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hα)
    have hb1_loc : Φ b₁ 2 = 0 ∧ Φ b₁ 3 = 0 := by
      have hq : (toQuad f b₁.1).snd =
          Polynomial.X ^ 3 * (toQuad f (gX2 f α l₁ ^ (n - 1))).snd := by
        change (toQuad f (gX1 f 0 * gX2 f α l₁ ^ (n - 1))).snd = _
        rw [map_mul, toQuad_gX1, hD0]
        simp [pow_succ']
      constructor
      · change (toQuad f b₁.1).snd.coeff 0 = 0
        rw [hq, Polynomial.coeff_X_pow_mul']; simp
      · change (toQuad f b₁.1).snd.coeff 1 = 0
        rw [hq, Polynomial.coeff_X_pow_mul']; simp
    have hb2_loc : Φ b₂ 2 = 0 ∧ Φ b₂ 3 = 0 := by
      have hq : (toQuad f b₂.1).snd =
          Polynomial.X ^ 6 * (toQuad f (gX2 f α l₁ ^ (n - 2))).snd := by
        change (toQuad f (gX1 f 0 ^ 2 * gX2 f α l₁ ^ (n - 2))).snd = _
        rw [map_mul, map_pow, toQuad_gX1, hD0]
        have hsq : (⟨Polynomial.X * Polynomial.X ^ 2, 0⟩ : QuadAlg f) ^ 2 =
            ⟨Polynomial.X ^ 6, 0⟩ := by
          rw [sq]; exact QuadAlg.ext (by simp; ring) (by simp)
        rw [hsq]; simp
      constructor
      · change (toQuad f b₂.1).snd.coeff 0 = 0
        rw [hq, Polynomial.coeff_X_pow_mul']; simp
      · change (toQuad f b₂.1).snd.coeff 1 = 0
        rw [hq, Polynomial.coeff_X_pow_mul']; simp
    have hb3_snd : (toQuad f b₃.1).snd =
        Polynomial.X * (toQuad f (gX2 f α l₁ ^ n)).snd -
        Polynomial.X ^ 7 * (toQuad f (gX2 f α l₁ ^ (n - 2))).snd := by
      have hEq : b₃.1 = coordX f * gX2 f α l₁ ^ n - coordX f ^ 7 * gX2 f α l₁ ^ (n - 2) := by
        change gX2 f α l₁ ^ (n - 2) * gT f 0 α l₁ = _
        have hpow_n : gX2 f α l₁ ^ (n - 2) * gX2 f α l₁ ^ 2 = gX2 f α l₁ ^ n := by
          rw [← pow_add]; congr 1; omega
        have hD : gX0 f 0 = coordX f ^ 2 := by dsimp [gX0]; simp [sq (coordX f)]
        dsimp [gT]
        rw [hD]
        calc
          gX2 f α l₁ ^ (n - 2) * (coordX f * (gX2 f α l₁ ^ 2 - coordX f ^ 2 * (coordX f ^ 2) ^ 2))
            = coordX f * (gX2 f α l₁ ^ (n - 2) * gX2 f α l₁ ^ 2) -
              coordX f ^ 7 * gX2 f α l₁ ^ (n - 2) := by ring
          _ = coordX f * gX2 f α l₁ ^ n - coordX f ^ 7 * gX2 f α l₁ ^ (n - 2) := by rw [hpow_n]
      rw [hEq, map_sub, map_mul, map_mul, toQuad_coordX, toQuad_coordX_pow]
      simp
    have hb3_2 : Φ b₃ 2 = 0 := by
      change (toQuad f b₃.1).snd.coeff 0 = 0
      rw [hb3_snd, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero, Polynomial.coeff_X_pow_mul']
      simp
    have hb3_3 : Φ b₃ 3 = 2 ^ (n - 1) * α ^ (n - 1) := by
      change (toQuad f b₃.1).snd.coeff 1 = _
      rw [hb3_snd, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_X_pow_mul',
        if_neg (by decide), sub_zero, hQn0]
    exact deg4_surj_of_tri Φ n (b₀ := b₀) (b₁ := b₁) (b₂ := b₂) (b₃ := b₃)
      htop.1 htop.2 hb1_loc hb2_loc (by change (toQuad f b₀.1).snd.coeff 0 ≠ 0; rw [hQn0]; exact hne_c)
      hb3_2 (by rw [hb3_3]; exact hne_c)

lemma case3_main (h2 : (2 : k) ≠ 0) {f : Polynomial k} (hm : f.Monic) (hd : f.natDegree = 6)
    (α : k) (hf0 : f.eval 0 = α ^ 2) (hα : α ≠ 0) :
    ∃ g₀ g₁ g₂ g₃ : k,
      let l₀ : k := α
      let l₁ : k := f.coeff 1 / (2 * α)
      let Q := deg4Quartic (0 : k) l₀ l₁ g₀ g₁ g₂ g₃
      RingHom.ker (deg4Map f 0 l₀ l₁).toRingHom = deg4Ideal 0 l₀ l₁ g₀ g₁ g₂ g₃ ∧
      Set.range (deg4Map f 0 l₀ l₁) = gradedSectionCarrier f (H0_cusp f α) ∧
      (∀ n : ℕ, 1 ≤ n → Nonempty ((Fin (4 * n - 1) → k) ≃ₗ[k] H0_cusp f α n)) ∧
      (∀ P : MvPolynomial (Fin 3) k, P.totalDegree ≤ 3 →
        deg4Map f 0 l₀ l₁ (embed3to4 P) = 0 → P = 0) ∧
      (MvPolynomial.X 1 * deg4Rel1 -
          MvPolynomial.X 0 * deg4Rel2 0 l₀ l₁ g₀ g₁ g₂ g₃ = -embed3to4 Q) ∧
      deg4Map f 0 l₀ l₁ (embed3to4 Q) = 0 ∧
      (let qAff := affineChartAt001 Q;
        MvPolynomial.coeff 0 qAff = 0 ∧
        MvPolynomial.coeff (Finsupp.single 0 1) qAff = 0 ∧
        MvPolynomial.coeff (Finsupp.single 1 1) qAff = 0 ∧
        MvPolynomial.coeff (Finsupp.single 0 2) qAff = 0 ∧
        MvPolynomial.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) qAff = 0 ∧
        MvPolynomial.coeff (Finsupp.single 1 2) qAff = 1 ∧
        MvPolynomial.coeff (Finsupp.single 0 3) qAff = -2 * α) := by
  let l₀ : k := α
  let l₁ : k := f.coeff 1 / (2 * α)
  have hD0 : D0poly (0 : k) = Polynomial.X ^ 2 := by
    dsimp [D0poly]; simp [sq]
  have hdvd_fL : Polynomial.X ^ 2 ∣ (f - Lpoly l₀ l₁ ^ 2) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd2
    have hL2 : Lpoly l₀ l₁ ^ 2 =
        Polynomial.C (l₀ ^ 2) + Polynomial.C (2 * l₀ * l₁) * Polynomial.X +
        Polynomial.C (l₁ ^ 2) * Polynomial.X ^ 2 := by
      dsimp [Lpoly]; simp only [map_pow, map_mul, map_ofNat]; ring
    rw [Polynomial.coeff_sub, hL2]
    match d with
    | 0 =>
      have hf_c0 : f.coeff 0 = α ^ 2 := by rw [Polynomial.coeff_zero_eq_eval_zero]; exact hf0
      rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
        Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]
      simp [hf_c0, l₀]
    | 1 =>
      simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C_mul_X_pow]
      simp only [show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte,
        zero_add, add_zero]
      have h2l : 2 * l₀ * l₁ = f.coeff 1 := by
        dsimp [l₀, l₁]; field_simp [h2, hα]
      rw [h2l, sub_self]
  have hdvd_G : D0poly (0 : k) ∣ (f - Lpoly l₀ l₁ ^ 2 - Polynomial.X ^ 2 * D0poly 0 ^ 2) := by
    rw [hD0]
    exact dvd_sub hdvd_fL (dvd_mul_right _ _)
  obtain ⟨g₀, g₁, g₂, g₃, hG⟩ := deg4_G_exists hm hd 0 l₀ l₁ hdvd_G
  let m := pointIdeal f 0 (-α)
  have hx_mem : coordX f ∈ m := by
    have h : coordX f - algebraMap k _ 0 ∈ m := Ideal.subset_span (by simp)
    simpa using h
  have hy_mem : coordY f + algebraMap k _ α ∈ m := by
    have h : coordY f - algebraMap k _ (-α) ∈ m := Ideal.subset_span (by simp)
    simpa [sub_neg_eq_add] using h
  have hgX0_mem : gX0 f 0 ∈ H0_cusp f α 1 := by
    refine ⟨?_, ?_⟩
    · change gX0 f 0 ∈ degBound f (3 * 1)
      rw [mem_degBound_iff, toQuad_gX0, hD0]
      exact ⟨by simp, fun hc => by omega, fun _ => by simp⟩
    · have hg : gX0 f 0 = coordX f ^ 2 := by dsimp [gX0]; simp [sq (coordX f)]
      change gX0 f 0 ∈ m ^ (2 * 1)
      rw [hg, mul_one]
      exact Ideal.pow_mem_pow hx_mem 2
  have hgX1_mem : gX1 f 0 ∈ H0_cusp f α 1 := by
    refine ⟨?_, ?_⟩
    · change gX1 f 0 ∈ degBound f (3 * 1)
      rw [mem_degBound_iff, toQuad_gX1, hD0]
      have hX3 : Polynomial.X * Polynomial.X ^ 2 = (Polynomial.X : Polynomial k) ^ 3 := by ring
      rw [hX3]
      exact ⟨by simp, fun hc => by omega, fun _ => by simp⟩
    · have hg : gX1 f 0 = coordX f * gX0 f 0 := rfl
      change gX1 f 0 ∈ m ^ (2 * 1)
      rw [hg]
      exact Ideal.mul_mem_left _ _ hgX0_mem.2
  have hgX2_mem : gX2 f l₀ l₁ ∈ H0_cusp f α 1 := by
    refine ⟨?_, ?_⟩
    · change gX2 f l₀ l₁ ∈ degBound f (3 * 1)
      rw [mem_degBound_iff, toQuad_gX2]
      exact ⟨le_trans (Lpoly_natDegree_le l₀ l₁) (by decide), fun hc => by omega, fun _ => by simp⟩
    · change gX2 f l₀ l₁ ∈ m ^ (2 * 1)
      rw [mul_one]
      have hz_m : gX2 f l₀ l₁ ∈ m := by
        have hEq : gX2 f l₀ l₁ = (coordY f + algebraMap k _ α) + algebraMap k _ l₁ * coordX f := by
          dsimp [gX2, l₀]; ring
        rw [hEq]
        exact Ideal.add_mem _ hy_mem (Ideal.mul_mem_left _ _ hx_mem)
      let u := (coordY f + algebraMap k _ α) - algebraMap k _ l₁ * coordX f
      have hu_m : u ∈ m := Ideal.sub_mem _ hy_mem (Ideal.mul_mem_left _ _ hx_mem)
      have hzu_m2 : gX2 f l₀ l₁ * u ∈ m ^ 2 := by
        rw [sq m]; exact Ideal.mul_mem_mul hz_m hu_m
      have hprod_m2 : gX2 f l₀ l₁ * (coordY f - (algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f)) ∈ m ^ 2 := by
        have hEq : gX2 f l₀ l₁ * (coordY f - (algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f)) =
            Polynomial.aeval (coordX f) (f - Lpoly l₀ l₁ ^ 2) := by
          dsimp [gX2, Lpoly]
          rw [map_sub, map_pow, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_C,
            Polynomial.aeval_X, ← coordY_sq f]
          ring
        rw [hEq]
        rcases hdvd_fL with ⟨q, hq⟩
        rw [hq, map_mul, map_pow, Polynomial.aeval_X]
        exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hx_mem 2)
      have hlin : algebraMap k _ (-2 * α) * gX2 f l₀ l₁ ∈ m ^ 2 := by
        have hEq : algebraMap k _ (-2 * α) * gX2 f l₀ l₁ =
            gX2 f l₀ l₁ * (coordY f - (algebraMap k _ l₀ + algebraMap k _ l₁ * coordX f)) -
            gX2 f l₀ l₁ * u := by
          have h2a : algebraMap k (HyperellipticCoordRing f) (-2 * α) =
              -(algebraMap k _ α + algebraMap k _ α) := by
            rw [← map_add, ← map_neg]; congr 1; ring
          rw [h2a]
          dsimp [u, l₀]
          ring
        rw [hEq]
        exact Ideal.sub_mem _ hprod_m2 hzu_m2
      have hne : (-2 * α : k) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr h2) hα
      have hsc := Ideal.mul_mem_left _ (algebraMap k _ (-2 * α)⁻¹) hlin
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul] at hsc
  have hgT_mem : gT f 0 l₀ l₁ ∈ H0_cusp f α 2 := by
    refine ⟨gT_mem_degBound hG, ?_⟩
    change gT f 0 l₀ l₁ ∈ m ^ (2 * 2)
    have hEq : gT f 0 l₀ l₁ = coordX f * gX2 f l₀ l₁ ^ 2 - coordX f ^ 3 * gX0 f 0 ^ 2 := by
      dsimp [gT]; ring
    rw [hEq]
    refine Ideal.sub_mem _ ?_ ?_
    · have hz2 : gX2 f l₀ l₁ ^ 2 ∈ m ^ (2 * 2) := by
        have h : gX2 f l₀ l₁ ^ 2 ∈ (m ^ (2 * 1)) ^ 2 := Ideal.pow_mem_pow hgX2_mem.2 2
        rw [← pow_mul m (2 * 1) 2] at h
        exact h
      exact Ideal.mul_mem_left _ _ hz2
    · have h02 : gX0 f 0 ^ 2 ∈ m ^ (2 * 2) := by
        have h : gX0 f 0 ^ 2 ∈ (m ^ (2 * 1)) ^ 2 := Ideal.pow_mem_pow hgX0_mem.2 2
        rw [← pow_mul m (2 * 1) 2] at h
        exact h
      exact Ideal.mul_mem_left _ _ h02
  have h0_cusp : ∀ g, g ∈ H0_cusp f α 0 ↔ ∃ c : k, g = algebraMap k _ c := fun g => by
    have hm0 : (m ^ (2 * 0) : Ideal (HyperellipticCoordRing f)) = ⊤ := by simp
    change (g ∈ degBound f 0 ∧ g ∈ m ^ (2 * 0)) ↔ _
    rw [hm0]
    simp [mem_degBound_zero_iff]
  have hmul_cusp : ∀ r s g₁ g₂, g₁ ∈ H0_cusp f α r → g₂ ∈ H0_cusp f α s →
      g₁ * g₂ ∈ H0_cusp f α (r + s) := fun r s g₁ g₂ h₁ h₂ => by
    refine ⟨?_, ?_⟩
    · change g₁ * g₂ ∈ degBound f (3 * (r + s))
      have h := degBound_mul hd h₁.1 h₂.1
      rwa [← mul_add] at h
    · change g₁ * g₂ ∈ m ^ (2 * (r + s))
      rw [mul_add, pow_add m (2 * r) (2 * s)]
      exact Ideal.mul_mem_mul h₁.2 h₂.2
  have hH1_cusp := case3_H1 h2 hf0 hα l₀ l₁ hgX0_mem hgX1_mem hgX2_mem
  have hstep_cusp : ∀ n ≥ 2, _ := fun n hn =>
    case3_step h2 hm hd hf0 hα l₁ hgX0_mem hgX1_mem hgX2_mem hgT_mem h0_cusp hmul_cusp n hn
  obtain ⟨hker, hrange, hdim, hnocubic⟩ :=
    deg4_engine (H0_cusp f α) hG h0_cusp ⟨hgX0_mem, hgX1_mem, hgX2_mem, hgT_mem⟩
      hmul_cusp hH1_cusp hstep_cusp
  refine ⟨g₀, g₁, g₂, g₃, hker, hrange, hdim, hnocubic, ?_, ?_, ?_⟩
  · simpa using deg4_elim (0 : k) l₀ l₁ g₀ g₁ g₂ g₃
  · exact deg4Ideal_le_ker hG (deg4_quartic_mem_ideal 0 l₀ l₁ g₀ g₁ g₂ g₃)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (affineChart_coeff_eval 0 l₀ l₁ g₀ g₁ g₂ g₃ 0 0 0 (by simp) (by simp)).1 ⟨rfl, rfl⟩
    · exact (affineChart_coeff_eval 0 l₀ l₁ g₀ g₁ g₂ g₃ 1 0 (Finsupp.single 0 1) (by simp) (by simp)).2.1 ⟨rfl, rfl⟩
    · exact (affineChart_coeff_eval 0 l₀ l₁ g₀ g₁ g₂ g₃ 0 1 (Finsupp.single 1 1) (by simp) (by simp)).2.2.1 ⟨rfl, rfl⟩
    · exact (affineChart_coeff_eval 0 l₀ l₁ g₀ g₁ g₂ g₃ 2 0 (Finsupp.single 0 2) (by simp) (by simp)).2.2.2.1 ⟨rfl, rfl⟩
    · have h := (affineChart_coeff_eval 0 l₀ l₁ g₀ g₁ g₂ g₃ 1 1
        (Finsupp.single 0 1 + Finsupp.single 1 1) (by simp) (by simp)).2.2.2.2.1 ⟨rfl, rfl⟩
      simpa using h
    · exact (affineChart_coeff_eval 0 l₀ l₁ g₀ g₁ g₂ g₃ 0 2 (Finsupp.single 1 2) (by simp) (by simp)).2.2.2.2.2.1 ⟨rfl, rfl⟩
    · exact (affineChart_coeff_eval 0 l₀ l₁ g₀ g₁ g₂ g₃ 3 0 (Finsupp.single 0 3) (by simp) (by simp)).2.2.2.2.2.2 ⟨rfl, rfl⟩

-- ============================================================
-- Case 2: D = K + p + q, p = (0, alpha), q = (1, beta) (nodal quartic)
-- ============================================================

private def weierEval (f : Polynomial k) (x₀ : k) (u : Polynomial k)
    (g : HyperellipticCoordRing f) : Polynomial k :=
  (toQuad f g).fst.comp (u + Polynomial.C x₀) +
    (toQuad f g).snd.comp (u + Polynomial.C x₀) * Polynomial.X

private lemma weierEval_add (f : Polynomial k) (x₀ : k) (u : Polynomial k)
    (g₁ g₂ : HyperellipticCoordRing f) :
    weierEval f x₀ u (g₁ + g₂) = weierEval f x₀ u g₁ + weierEval f x₀ u g₂ := by
  dsimp [weierEval]
  simp only [map_add, QuadAlg.add_fst, QuadAlg.add_snd, Polynomial.add_comp]
  ring

private lemma weierEval_sub (f : Polynomial k) (x₀ : k) (u : Polynomial k)
    (g₁ g₂ : HyperellipticCoordRing f) :
    weierEval f x₀ u (g₁ - g₂) = weierEval f x₀ u g₁ - weierEval f x₀ u g₂ := by
  dsimp [weierEval]
  simp only [map_sub, QuadAlg.sub_fst, QuadAlg.sub_snd, Polynomial.sub_comp]
  ring

private lemma weierEval_smul (f : Polynomial k) (x₀ : k) (u : Polynomial k)
    (c : k) (g : HyperellipticCoordRing f) :
    weierEval f x₀ u (c • g) = Polynomial.C c * weierEval f x₀ u g := by
  dsimp [weierEval]
  simp only [map_smul, QuadAlg.smul_fst, QuadAlg.smul_snd, Polynomial.mul_comp, Polynomial.C_comp]
  ring

private lemma weierEval_mul_sub (f : Polynomial k) (x₀ : k) (u : Polynomial k)
    (g₁ g₂ : HyperellipticCoordRing f) :
    weierEval f x₀ u (g₁ * g₂) - weierEval f x₀ u g₁ * weierEval f x₀ u g₂ =
      ((toQuad f g₁).snd.comp (u + Polynomial.C x₀) *
        (toQuad f g₂).snd.comp (u + Polynomial.C x₀)) *
      (f.comp (u + Polynomial.C x₀) - Polynomial.X ^ 2) := by
  dsimp [weierEval]
  simp only [map_mul, QuadAlg.mul_fst, QuadAlg.mul_snd, Polynomial.add_comp, Polynomial.mul_comp]
  ring

private lemma weierEval_mul_dvd {f : Polynomial k} {x₀ : k} {u : Polynomial k} {N : ℕ}
    (hudvd : Polynomial.X ^ N ∣ (f.comp (u + Polynomial.C x₀) - Polynomial.X ^ 2))
    (g₁ g₂ : HyperellipticCoordRing f) :
    Polynomial.X ^ N ∣ (weierEval f x₀ u (g₁ * g₂) - weierEval f x₀ u g₁ * weierEval f x₀ u g₂) := by
  rw [weierEval_mul_sub]
  exact dvd_mul_of_dvd_right hudvd _

private lemma weierEval_pow_dvd {f : Polynomial k} {x₀ : k} {u : Polynomial k} {N : ℕ}
    (hudvd : Polynomial.X ^ N ∣ (f.comp (u + Polynomial.C x₀) - Polynomial.X ^ 2))
    (g : HyperellipticCoordRing f) :
    ∀ m : ℕ, Polynomial.X ^ N ∣ (weierEval f x₀ u (g ^ m) - (weierEval f x₀ u g) ^ m) := by
  intro m
  induction m with
  | zero =>
    rw [pow_zero, pow_zero]
    have h1 : weierEval f x₀ u 1 = 1 := by
      dsimp [weierEval]; simp
    rw [h1, sub_self]; exact dvd_zero _
  | succ m ih =>
    rw [pow_succ g m, pow_succ (weierEval f x₀ u g) m]
    have hEq : weierEval f x₀ u (g ^ m * g) - weierEval f x₀ u g ^ m * weierEval f x₀ u g =
        (weierEval f x₀ u (g ^ m * g) - weierEval f x₀ u (g ^ m) * weierEval f x₀ u g) +
        (weierEval f x₀ u (g ^ m) - weierEval f x₀ u g ^ m) * weierEval f x₀ u g := by ring
    rw [hEq]
    exact dvd_add (weierEval_mul_dvd hudvd (g ^ m) g) (dvd_mul_of_dvd_left ih _)

private lemma weierEval_mem_pointIdeal_pow_iff {f : Polynomial k} {x₀ : k} {u : Polynomial k} {N : ℕ}
    (hf0 : f.eval x₀ = 0) (hns : ¬ ((Polynomial.X - Polynomial.C x₀) ^ 2 ∣ f))
    (hu2 : Polynomial.X ^ 2 ∣ u)
    (hudvd : Polynomial.X ^ N ∣ ((f.comp (Polynomial.X + Polynomial.C x₀)).comp u - Polynomial.X ^ 2))
    {M : ℕ} (hMN : M ≤ N) (g : HyperellipticCoordRing f) :
    g ∈ pointIdeal f x₀ 0 ^ M ↔ Polynomial.X ^ M ∣ weierEval f x₀ u g := by
  obtain ⟨u', hu'2, _, hF1, hu'dvd, hiff'⟩ := mem_pointIdeal_pow_iff_weier f x₀ hf0 hns M
  have hF0 : (f.comp (Polynomial.X + Polynomial.C x₀)).coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]; simp [Polynomial.eval_comp, hf0]
  have hu_diff : Polynomial.X ^ M ∣ (u - u') :=
    weier_u_sub_dvd hF0 hF1 hu2 hu'2
      (dvd_trans (pow_dvd_pow Polynomial.X hMN) hudvd) hu'dvd
  have hwe_diff : Polynomial.X ^ M ∣ (weierEval f x₀ u g - weierEval f x₀ u' g) := by
    dsimp [weierEval]
    have hP : (u - u') ∣ ((toQuad f g).fst.comp (u + Polynomial.C x₀) -
        (toQuad f g).fst.comp (u' + Polynomial.C x₀)) := by
      have h := sub_dvd_aeval_sub (toQuad f g).fst (u + Polynomial.C x₀) (u' + Polynomial.C x₀)
      simpa [aeval_eq_comp] using h
    have hQ : (u - u') ∣ ((toQuad f g).snd.comp (u + Polynomial.C x₀) -
        (toQuad f g).snd.comp (u' + Polynomial.C x₀)) := by
      have h := sub_dvd_aeval_sub (toQuad f g).snd (u + Polynomial.C x₀) (u' + Polynomial.C x₀)
      simpa [aeval_eq_comp] using h
    have hEq : (toQuad f g).fst.comp (u + Polynomial.C x₀) +
        (toQuad f g).snd.comp (u + Polynomial.C x₀) * Polynomial.X -
        ((toQuad f g).fst.comp (u' + Polynomial.C x₀) +
        (toQuad f g).snd.comp (u' + Polynomial.C x₀) * Polynomial.X) =
        ((toQuad f g).fst.comp (u + Polynomial.C x₀) -
          (toQuad f g).fst.comp (u' + Polynomial.C x₀)) +
        ((toQuad f g).snd.comp (u + Polynomial.C x₀) -
          (toQuad f g).snd.comp (u' + Polynomial.C x₀)) * Polynomial.X := by ring
    rw [hEq]
    exact dvd_add (dvd_trans hu_diff hP) (dvd_mul_of_dvd_left (dvd_trans hu_diff hQ) _)
  rw [hiff' g]
  constructor
  · intro h
    have hEq : weierEval f x₀ u g = weierEval f x₀ u' g + (weierEval f x₀ u g - weierEval f x₀ u' g) := by
      ring
    rw [hEq]
    exact dvd_add h hwe_diff
  · intro h
    change Polynomial.X ^ M ∣ weierEval f x₀ u' g
    have hEq : weierEval f x₀ u' g = weierEval f x₀ u g - (weierEval f x₀ u g - weierEval f x₀ u' g) := by
      ring
    rw [hEq]
    exact dvd_sub h hwe_diff

private lemma node_local_functional_smooth (h2 : (2 : k) ≠ 0) {f : Polynomial k} {α β x₀ a : k}
    (hx₀ : x₀ = 0 ∨ x₀ = 1) (hL : (Lpoly α (β - α)).eval x₀ = a)
    (hf : f.eval x₀ = a ^ 2) (ha : a ≠ 0) (n : ℕ) (hn : 2 ≤ n) :
    ∃ (ψ : HyperellipticCoordRing f →ₗ[k] k) (c : k), c ≠ 0 ∧
      (∀ h ∈ pointIdeal f x₀ (-a) ^ (n - 1), ψ (gX0 f 1 * h) = 0) ∧
      (ψ (gX1 f 1 * gX2 f α (β - α) ^ (n - 1)) = 0) ∧
      (ψ (gX1 f 1 ^ 2 * gX2 f α (β - α) ^ (n - 2)) = 0) ∧
      (ψ (gX2 f α (β - α) ^ n) = c) ∧
      (ψ (gX2 f α (β - α) ^ (n - 2) * gT f 1 α (β - α)) = x₀ * c) ∧
      (∀ g ∈ pointIdeal f x₀ (-a) ^ n, ψ g = 0 →
        (Polynomial.X - Polynomial.C x₀) ∣ (toQuad f g).fst ∧
        (Polynomial.X - Polynomial.C x₀) ∣ (toQuad f g).snd) ∧
      (∀ h : HyperellipticCoordRing f,
        gX0 f 1 * h ∈ pointIdeal f x₀ (-a) ^ n →
        ψ (gX0 f 1 * h) = 0 →
        h ∈ pointIdeal f x₀ (-a) ^ (n - 1)) := by
  let ψ : HyperellipticCoordRing f →ₗ[k] k :=
    { toFun := fun g => (toQuad f g).snd.eval x₀
      map_add' := fun g₁ g₂ => by simp [map_add]
      map_smul' := fun r g => by simp [map_smul] }
  let c : k := 2 ^ (n - 1) * a ^ (n - 1)
  have hD0_ev : (D0poly (1 : k)).eval x₀ = 0 := by
    rcases hx₀ with rfl | rfl <;> simp [D0poly]
  have hψ_mul_gX0 : ∀ w : HyperellipticCoordRing f, ψ (gX0 f 1 * w) = 0 := fun w => by
    change (toQuad f (gX0 f 1 * w)).snd.eval x₀ = 0
    rw [map_mul, toQuad_gX0]
    simp [hD0_ev]
  have hc_ne : c ≠ 0 := mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ ha)
  have hQn_ev : (toQuad f (gX2 f α (β - α) ^ n)).snd.eval x₀ = c :=
    (gX2_pow_eval_at_root hL hf n (by omega)).2
  refine ⟨ψ, c, hc_ne, fun h _ => hψ_mul_gX0 h, ?_, ?_, hQn_ev, ?_, ?_, ?_⟩
  · have hEq : gX1 f 1 * gX2 f α (β - α) ^ (n - 1) =
        gX0 f 1 * (coordX f * gX2 f α (β - α) ^ (n - 1)) := by
      dsimp [gX1]; ring
    rw [hEq]; exact hψ_mul_gX0 _
  · have hEq : gX1 f 1 ^ 2 * gX2 f α (β - α) ^ (n - 2) =
        gX0 f 1 * (coordX f ^ 2 * gX0 f 1 * gX2 f α (β - α) ^ (n - 2)) := by
      dsimp [gX1]; ring
    rw [hEq]; exact hψ_mul_gX0 _
  · have hEq : gX2 f α (β - α) ^ (n - 2) * gT f 1 α (β - α) =
        coordX f * gX2 f α (β - α) ^ n -
        gX0 f 1 * (coordX f ^ 3 * gX0 f 1 * gX2 f α (β - α) ^ (n - 2)) := by
      have hpow_n : gX2 f α (β - α) ^ (n - 2) * gX2 f α (β - α) ^ 2 = gX2 f α (β - α) ^ n := by
        rw [← pow_add]; congr 1; omega
      dsimp [gT]
      calc
        gX2 f α (β - α) ^ (n - 2) * (coordX f * (gX2 f α (β - α) ^ 2 - coordX f ^ 2 * gX0 f 1 ^ 2))
          = coordX f * (gX2 f α (β - α) ^ (n - 2) * gX2 f α (β - α) ^ 2) -
            gX0 f 1 * (coordX f ^ 3 * gX0 f 1 * gX2 f α (β - α) ^ (n - 2)) := by ring
        _ = coordX f * gX2 f α (β - α) ^ n -
            gX0 f 1 * (coordX f ^ 3 * gX0 f 1 * gX2 f α (β - α) ^ (n - 2)) := by rw [hpow_n]
    rw [hEq, map_sub, hψ_mul_gX0, sub_zero]
    change (toQuad f (coordX f * gX2 f α (β - α) ^ n)).snd.eval x₀ = x₀ * c
    rw [map_mul, toQuad_coordX]
    simp only [QuadAlg.mul_snd, zero_mul, add_zero, Polynomial.eval_mul, Polynomial.eval_X, hQn_ev]
  · intro g hg hψ0
    have hQ0 : (toQuad f g).snd.eval x₀ = 0 := hψ0
    obtain ⟨r, hr0, _, hiff⟩ := mem_pointIdeal_pow_iff_smooth h2 f x₀ a ha hf n
    have hdiv := (hiff g).mp hg
    have hdiv1 : Polynomial.X ∣ ((toQuad f g).fst.comp (Polynomial.X + Polynomial.C x₀) +
        (toQuad f g).snd.comp (Polynomial.X + Polynomial.C x₀) * r) :=
      dvd_trans (dvd_pow_self Polynomial.X (by omega)) hdiv
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero] at hdiv1
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_X,
      Polynomial.eval_C, zero_add, hQ0, hr0, zero_mul, add_zero] at hdiv1
    exact ⟨Polynomial.dvd_iff_isRoot.mpr hdiv1, Polynomial.dvd_iff_isRoot.mpr hQ0⟩
  · intro h hgh _
    obtain ⟨r, hr0, hrdvd, hiff⟩ := mem_pointIdeal_pow_iff_smooth h2 f x₀ a ha hf n
    obtain ⟨r', hr'0, hr'dvd, hiff'⟩ := mem_pointIdeal_pow_iff_smooth h2 f x₀ a ha hf (n - 1)
    have hdiv := (hiff (gX0 f 1 * h)).mp hgh
    rw [map_mul, toQuad_gX0] at hdiv
    simp only [QuadAlg.mul_fst, QuadAlg.mul_snd, zero_mul, mul_zero, add_zero, Polynomial.mul_comp] at hdiv
    have hfac : (D0poly (1 : k)).comp (Polynomial.X + Polynomial.C x₀) *
        ((toQuad f h).fst.comp (Polynomial.X + Polynomial.C x₀) +
          (toQuad f h).snd.comp (Polynomial.X + Polynomial.C x₀) * r) =
        (D0poly (1 : k)).comp (Polynomial.X + Polynomial.C x₀) *
          (toQuad f h).fst.comp (Polynomial.X + Polynomial.C x₀) +
        (D0poly (1 : k)).comp (Polynomial.X + Polynomial.C x₀) *
          (toQuad f h).snd.comp (Polynomial.X + Polynomial.C x₀) * r := by ring
    rw [← hfac] at hdiv
    have hU : ∃ U : Polynomial k,
        (D0poly (1 : k)).comp (Polynomial.X + Polynomial.C x₀) = Polynomial.X * U ∧
        U.eval 0 ≠ 0 := by
      rcases hx₀ with rfl | rfl
      · refine ⟨Polynomial.X - 1, ?_, by simp⟩
        dsimp [D0poly]; simp [Polynomial.mul_comp, Polynomial.sub_comp]
      · refine ⟨Polynomial.X + 1, ?_, by simp⟩
        dsimp [D0poly]; simp [Polynomial.mul_comp, Polynomial.sub_comp]; ring
    rcases hU with ⟨U, hU_eq, hU0⟩
    rw [hU_eq, mul_assoc] at hdiv
    rw [show n = 1 + (n - 1) by omega, pow_add, pow_one] at hdiv
    have hdiv' : Polynomial.X ^ (n - 1) ∣
        U * ((toQuad f h).fst.comp (Polynomial.X + Polynomial.C x₀) +
          (toQuad f h).snd.comp (Polynomial.X + Polynomial.C x₀) * r) :=
      (mul_dvd_mul_iff_left Polynomial.X_ne_zero).mp hdiv
    rw [mul_comm U] at hdiv'
    have hdiv_r : Polynomial.X ^ (n - 1) ∣
        ((toQuad f h).fst.comp (Polynomial.X + Polynomial.C x₀) +
          (toQuad f h).snd.comp (Polynomial.X + Polynomial.C x₀) * r) :=
      X_pow_dvd_of_mul_eval_zero_ne hU0 hdiv'
    have hrr' : Polynomial.X ^ (n - 1) ∣ (r - r') :=
      smooth_r_sub_dvd h2 ha hr0 hr'0
        (dvd_trans (pow_dvd_pow Polynomial.X (by omega : n - 1 ≤ n)) hrdvd) hr'dvd
    apply (hiff' h).mpr
    have hEq : (toQuad f h).fst.comp (Polynomial.X + Polynomial.C x₀) +
        (toQuad f h).snd.comp (Polynomial.X + Polynomial.C x₀) * r' =
        ((toQuad f h).fst.comp (Polynomial.X + Polynomial.C x₀) +
          (toQuad f h).snd.comp (Polynomial.X + Polynomial.C x₀) * r) -
        (toQuad f h).snd.comp (Polynomial.X + Polynomial.C x₀) * (r - r') := by ring
    rw [hEq]
    exact dvd_sub hdiv_r (dvd_mul_of_dvd_right hrr' _)

private lemma node_local_functional_weier {f : Polynomial k} {α β x₀ : k}
    (hx₀ : x₀ = 0 ∨ x₀ = 1) (hL : (Lpoly α (β - α)).eval x₀ = 0)
    (hf : f.eval x₀ = 0) (hns : ¬ ((Polynomial.X - Polynomial.C x₀) ^ 2 ∣ f))
    (n : ℕ) (hn : 2 ≤ n) :
    ∃ (ψ : HyperellipticCoordRing f →ₗ[k] k) (c : k), c ≠ 0 ∧
      (∀ h ∈ pointIdeal f x₀ 0 ^ (n - 1), ψ (gX0 f 1 * h) = 0) ∧
      (ψ (gX1 f 1 * gX2 f α (β - α) ^ (n - 1)) = 0) ∧
      (ψ (gX1 f 1 ^ 2 * gX2 f α (β - α) ^ (n - 2)) = 0) ∧
      (ψ (gX2 f α (β - α) ^ n) = c) ∧
      (ψ (gX2 f α (β - α) ^ (n - 2) * gT f 1 α (β - α)) = x₀ * c) ∧
      (∀ g ∈ pointIdeal f x₀ 0 ^ n, ψ g = 0 →
        (Polynomial.X - Polynomial.C x₀) ∣ (toQuad f g).fst ∧
        (Polynomial.X - Polynomial.C x₀) ∣ (toQuad f g).snd) ∧
      (∀ h : HyperellipticCoordRing f,
        gX0 f 1 * h ∈ pointIdeal f x₀ 0 ^ n →
        ψ (gX0 f 1 * h) = 0 →
        h ∈ pointIdeal f x₀ 0 ^ (n - 1)) := by
  obtain ⟨u, hu2, huc2, hF1, hudvd_F, _⟩ := mem_pointIdeal_pow_iff_weier f x₀ hf hns (n + 1)
  have hf_comp : f.comp (u + Polynomial.C x₀) = (f.comp (Polynomial.X + Polynomial.C x₀)).comp u := by
    rw [Polynomial.comp_assoc]; simp [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
  have hudvd : Polynomial.X ^ (n + 1) ∣ (f.comp (u + Polynomial.C x₀) - Polynomial.X ^ 2) := by
    rw [hf_comp]; exact hudvd_F
  let ψ : HyperellipticCoordRing f →ₗ[k] k :=
    { toFun := fun g => (weierEval f x₀ u g).coeff n
      map_add' := fun g₁ g₂ => by simp [weierEval_add]
      map_smul' := fun r g => by simp [weierEval_smul] }
  rcases hu2 with ⟨u₀, hu₀⟩
  have hu2' : Polynomial.X ^ 2 ∣ u := ⟨u₀, hu₀⟩
  have hu₀_ev : u₀.eval 0 ≠ 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    have hc : u.coeff 2 = u₀.coeff 0 := by
      rw [hu₀, Polynomial.coeff_X_pow_mul']
      simp
    rw [← hc, huc2]
    exact inv_ne_zero hF1
  have hu_ev0 : u.eval 0 = 0 := by rw [hu₀]; simp
  have hwe_gX0 : ∃ V : Polynomial k,
      weierEval f x₀ u (gX0 f 1) = Polynomial.X ^ 2 * V ∧ V.eval 0 ≠ 0 := by
    have h1 : weierEval f x₀ u (gX0 f 1) = (D0poly (1 : k)).comp (u + Polynomial.C x₀) := by
      dsimp [weierEval]; rw [toQuad_gX0]; simp
    rw [h1]
    rcases hx₀ with rfl | rfl
    · refine ⟨u₀ * (u - 1), ?_, by simp [hu₀_ev, hu_ev0]⟩
      dsimp [D0poly]; simp only [map_zero, add_zero, Polynomial.mul_comp, Polynomial.X_comp,
        Polynomial.sub_comp, map_one, Polynomial.one_comp]
      rw [hu₀]; ring
    · refine ⟨(u + 1) * u₀, ?_, by simp [hu₀_ev, hu_ev0]⟩
      dsimp [D0poly]; simp only [map_one, Polynomial.mul_comp, Polynomial.X_comp,
        Polynomial.sub_comp, Polynomial.one_comp, add_sub_cancel_right]
      rw [hu₀]; ring
  rcases hwe_gX0 with ⟨V, hV_eq, hV0⟩
  have hX2_gX0 : Polynomial.X ^ 2 ∣ weierEval f x₀ u (gX0 f 1) := ⟨V, hV_eq⟩
  have hX2_gX1 : Polynomial.X ^ 2 ∣ weierEval f x₀ u (gX1 f 1) := by
    have h1 : weierEval f x₀ u (gX1 f 1) =
        (Polynomial.X * D0poly (1 : k)).comp (u + Polynomial.C x₀) := by
      dsimp [weierEval]; rw [toQuad_gX1]; simp
    rw [h1, Polynomial.mul_comp, Polynomial.X_comp]
    have h2 : (D0poly (1 : k)).comp (u + Polynomial.C x₀) = weierEval f x₀ u (gX0 f 1) := by
      dsimp [weierEval]; rw [toQuad_gX0]; simp
    rw [h2]
    exact dvd_mul_of_dvd_right hX2_gX0 _
  have hX3_gX0_sq : Polynomial.X ^ 3 ∣ weierEval f x₀ u (gX0 f 1 ^ 2) := by
    have h4 : Polynomial.X ^ 4 ∣ (weierEval f x₀ u (gX0 f 1)) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
      exact pow_dvd_pow_of_dvd hX2_gX0 2
    have h3a : Polynomial.X ^ 3 ∣ (weierEval f x₀ u (gX0 f 1)) ^ 2 :=
      dvd_trans (pow_dvd_pow Polynomial.X (by decide : 3 ≤ 4)) h4
    have h3b : Polynomial.X ^ 3 ∣ (weierEval f x₀ u (gX0 f 1 ^ 2) - (weierEval f x₀ u (gX0 f 1)) ^ 2) :=
      dvd_trans (pow_dvd_pow Polynomial.X (by omega : 3 ≤ n + 1)) (weierEval_pow_dvd hudvd (gX0 f 1) 2)
    have hEq : weierEval f x₀ u (gX0 f 1 ^ 2) =
        (weierEval f x₀ u (gX0 f 1 ^ 2) - (weierEval f x₀ u (gX0 f 1)) ^ 2) +
        (weierEval f x₀ u (gX0 f 1)) ^ 2 := by ring
    rw [hEq]
    exact dvd_add h3b h3a
  have hX3_gX1_sq : Polynomial.X ^ 3 ∣ weierEval f x₀ u (gX1 f 1 ^ 2) := by
    have h4 : Polynomial.X ^ 4 ∣ (weierEval f x₀ u (gX1 f 1)) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
      exact pow_dvd_pow_of_dvd hX2_gX1 2
    have h3a : Polynomial.X ^ 3 ∣ (weierEval f x₀ u (gX1 f 1)) ^ 2 :=
      dvd_trans (pow_dvd_pow Polynomial.X (by decide : 3 ≤ 4)) h4
    have h3b : Polynomial.X ^ 3 ∣ (weierEval f x₀ u (gX1 f 1 ^ 2) - (weierEval f x₀ u (gX1 f 1)) ^ 2) :=
      dvd_trans (pow_dvd_pow Polynomial.X (by omega : 3 ≤ n + 1)) (weierEval_pow_dvd hudvd (gX1 f 1) 2)
    have hEq : weierEval f x₀ u (gX1 f 1 ^ 2) =
        (weierEval f x₀ u (gX1 f 1 ^ 2) - (weierEval f x₀ u (gX1 f 1)) ^ 2) +
        (weierEval f x₀ u (gX1 f 1)) ^ 2 := by ring
    rw [hEq]
    exact dvd_add h3b h3a
  have hwe_gX2 : weierEval f x₀ u (gX2 f α (β - α)) =
      Polynomial.X * (1 + Polynomial.C (β - α) * Polynomial.X * u₀) := by
    dsimp [weierEval]
    rw [toQuad_gX2]
    dsimp only [Lpoly]
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
      Polynomial.one_comp, one_mul]
    have hLval : α + (β - α) * x₀ = 0 := by simpa [Lpoly] using hL
    have hC0 : Polynomial.C α + Polynomial.C (β - α) * Polynomial.C x₀ = 0 := by
      rw [← map_mul, ← map_add, hLval, map_zero]
    calc
      Polynomial.C α + Polynomial.C (β - α) * (u + Polynomial.C x₀) + Polynomial.X
        = (Polynomial.C α + Polynomial.C (β - α) * Polynomial.C x₀) +
          Polynomial.C (β - α) * u + Polynomial.X := by ring
      _ = Polynomial.C (β - α) * (Polynomial.X ^ 2 * u₀) + Polynomial.X := by
          rw [hC0, zero_add, hu₀]
      _ = Polynomial.X * (1 + Polynomial.C (β - α) * Polynomial.X * u₀) := by ring
  have hX_gX2 : Polynomial.X ∣ weierEval f x₀ u (gX2 f α (β - α)) := ⟨_, hwe_gX2⟩
  have hXm_gX2_pow : ∀ m ≤ n + 1, Polynomial.X ^ m ∣ weierEval f x₀ u (gX2 f α (β - α) ^ m) := by
    intro m hm
    have h1 : Polynomial.X ^ m ∣ (weierEval f x₀ u (gX2 f α (β - α))) ^ m :=
      pow_dvd_pow_of_dvd hX_gX2 m
    have h2 : Polynomial.X ^ m ∣ (weierEval f x₀ u (gX2 f α (β - α) ^ m) -
        (weierEval f x₀ u (gX2 f α (β - α))) ^ m) :=
      dvd_trans (pow_dvd_pow Polynomial.X hm) (weierEval_pow_dvd hudvd _ m)
    have hEq : weierEval f x₀ u (gX2 f α (β - α) ^ m) =
        (weierEval f x₀ u (gX2 f α (β - α) ^ m) - (weierEval f x₀ u (gX2 f α (β - α))) ^ m) +
        (weierEval f x₀ u (gX2 f α (β - α))) ^ m := by ring
    rw [hEq]
    exact dvd_add h2 h1
  have hmul_dvd_succ : ∀ (g₁ g₂ : HyperellipticCoordRing f) (a₁ a₂ : ℕ),
      n + 1 ≤ a₁ + a₂ →
      Polynomial.X ^ a₁ ∣ weierEval f x₀ u g₁ →
      Polynomial.X ^ a₂ ∣ weierEval f x₀ u g₂ →
      Polynomial.X ^ (n + 1) ∣ weierEval f x₀ u (g₁ * g₂) := by
    intro g₁ g₂ a₁ a₂ hle hd₁ hd₂
    have hprod : Polynomial.X ^ (n + 1) ∣ weierEval f x₀ u g₁ * weierEval f x₀ u g₂ := by
      have hm := mul_dvd_mul hd₁ hd₂
      rw [← pow_add] at hm
      exact dvd_trans (pow_dvd_pow Polynomial.X hle) hm
    have hEq : weierEval f x₀ u (g₁ * g₂) =
        (weierEval f x₀ u (g₁ * g₂) - weierEval f x₀ u g₁ * weierEval f x₀ u g₂) +
        weierEval f x₀ u g₁ * weierEval f x₀ u g₂ := by ring
    rw [hEq]
    exact dvd_add (weierEval_mul_dvd hudvd g₁ g₂) hprod
  have hψ_gX2_n : ψ (gX2 f α (β - α) ^ n) = 1 := by
    change (weierEval f x₀ u (gX2 f α (β - α) ^ n)).coeff n = 1
    have hdiff := weierEval_pow_dvd hudvd (gX2 f α (β - α)) n
    have h0 : (weierEval f x₀ u (gX2 f α (β - α) ^ n) -
        (weierEval f x₀ u (gX2 f α (β - α))) ^ n).coeff n = 0 :=
      (Polynomial.X_pow_dvd_iff.mp hdiff) n (by omega)
    rw [Polynomial.coeff_sub, sub_eq_zero] at h0
    rw [h0, hwe_gX2, mul_pow, Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      Polynomial.coeff_zero_eq_eval_zero]
    simp
  refine ⟨ψ, 1, one_ne_zero, ?_, ?_, ?_, hψ_gX2_n, ?_, ?_, ?_⟩
  · intro h hh
    have hh_dvd : Polynomial.X ^ (n - 1) ∣ weierEval f x₀ u h :=
      (weierEval_mem_pointIdeal_pow_iff hf hns hu2' hudvd_F (by omega) h).mp hh
    have htot := hmul_dvd_succ (gX0 f 1) h 2 (n - 1) (by omega) hX2_gX0 hh_dvd
    exact (Polynomial.X_pow_dvd_iff.mp htot) n (by omega)
  · have htot := hmul_dvd_succ (gX1 f 1) (gX2 f α (β - α) ^ (n - 1)) 2 (n - 1) (by omega)
      hX2_gX1 (hXm_gX2_pow (n - 1) (by omega))
    exact (Polynomial.X_pow_dvd_iff.mp htot) n (by omega)
  · have htot := hmul_dvd_succ (gX1 f 1 ^ 2) (gX2 f α (β - α) ^ (n - 2)) 3 (n - 2) (by omega)
      hX3_gX1_sq (hXm_gX2_pow (n - 2) (by omega))
    exact (Polynomial.X_pow_dvd_iff.mp htot) n (by omega)
  · rw [mul_one]
    have hEq : gX2 f α (β - α) ^ (n - 2) * gT f 1 α (β - α) =
        coordX f * gX2 f α (β - α) ^ n -
        coordX f ^ 3 * (gX0 f 1 ^ 2 * gX2 f α (β - α) ^ (n - 2)) := by
      have hpow_n : gX2 f α (β - α) ^ (n - 2) * gX2 f α (β - α) ^ 2 = gX2 f α (β - α) ^ n := by
        rw [← pow_add]; congr 1; omega
      dsimp [gT]
      calc
        gX2 f α (β - α) ^ (n - 2) * (coordX f * (gX2 f α (β - α) ^ 2 - coordX f ^ 2 * gX0 f 1 ^ 2))
          = coordX f * (gX2 f α (β - α) ^ (n - 2) * gX2 f α (β - α) ^ 2) -
            coordX f ^ 3 * (gX0 f 1 ^ 2 * gX2 f α (β - α) ^ (n - 2)) := by ring
        _ = coordX f * gX2 f α (β - α) ^ n -
            coordX f ^ 3 * (gX0 f 1 ^ 2 * gX2 f α (β - α) ^ (n - 2)) := by rw [hpow_n]
    rw [hEq, map_sub]
    have hterm2 : ψ (coordX f ^ 3 * (gX0 f 1 ^ 2 * gX2 f α (β - α) ^ (n - 2))) = 0 := by
      have hd_in := hmul_dvd_succ (gX0 f 1 ^ 2) (gX2 f α (β - α) ^ (n - 2)) 3 (n - 2) (by omega)
        hX3_gX0_sq (hXm_gX2_pow (n - 2) (by omega))
      have hd_all := hmul_dvd_succ (coordX f ^ 3) (gX0 f 1 ^ 2 * gX2 f α (β - α) ^ (n - 2))
        0 (n + 1) (by omega) (by simp) hd_in
      exact (Polynomial.X_pow_dvd_iff.mp hd_all) n (by omega)
    rw [hterm2, sub_zero]
    change (weierEval f x₀ u (coordX f * gX2 f α (β - α) ^ n)).coeff n = x₀
    have hdiff := weierEval_mul_dvd hudvd (coordX f) (gX2 f α (β - α) ^ n)
    have h0 : (weierEval f x₀ u (coordX f * gX2 f α (β - α) ^ n) -
        weierEval f x₀ u (coordX f) * weierEval f x₀ u (gX2 f α (β - α) ^ n)).coeff n = 0 :=
      (Polynomial.X_pow_dvd_iff.mp hdiff) n (by omega)
    rw [Polynomial.coeff_sub, sub_eq_zero] at h0
    have hweX : weierEval f x₀ u (coordX f) = u + Polynomial.C x₀ := by
      dsimp [weierEval]; rw [toQuad_coordX]; simp
    rw [h0, hweX, add_mul, Polynomial.coeff_add]
    have hu_term : (u * weierEval f x₀ u (gX2 f α (β - α) ^ n)).coeff n = 0 := by
      have hd : Polynomial.X ^ (n + 1) ∣ u * weierEval f x₀ u (gX2 f α (β - α) ^ n) := by
        have hm := mul_dvd_mul hu2' (hXm_gX2_pow n (by omega))
        rw [← pow_add] at hm
        exact dvd_trans (pow_dvd_pow Polynomial.X (by omega : n + 1 ≤ 2 + n)) hm
      exact (Polynomial.X_pow_dvd_iff.mp hd) n (by omega)
    rw [hu_term, zero_add, Polynomial.coeff_C_mul]
    have h1 : (weierEval f x₀ u (gX2 f α (β - α) ^ n)).coeff n = 1 := hψ_gX2_n
    rw [h1, mul_one]
  · intro g hg hψ0
    have hdiv_n : Polynomial.X ^ n ∣ weierEval f x₀ u g :=
      (weierEval_mem_pointIdeal_pow_iff hf hns hu2' hudvd_F (by omega) g).mp hg
    have hdiv_succ : Polynomial.X ^ (n + 1) ∣ weierEval f x₀ u g := by
      rw [Polynomial.X_pow_dvd_iff]
      intro d hd
      by_cases hdn : d < n
      · exact (Polynomial.X_pow_dvd_iff.mp hdiv_n) d hdn
      · have hdeq : d = n := by omega
        subst hdeq; exact hψ0
    have hdiv2 : Polynomial.X ^ 2 ∣ weierEval f x₀ u g :=
      dvd_trans (pow_dvd_pow Polynomial.X (by omega : 2 ≤ n + 1)) hdiv_succ
    have hP_sub : Polynomial.X ^ 2 ∣
        ((toQuad f g).fst.comp (u + Polynomial.C x₀) - Polynomial.C ((toQuad f g).fst.eval x₀)) := by
      have h := sub_dvd_aeval_sub (toQuad f g).fst (u + Polynomial.C x₀) (Polynomial.C x₀)
      have hC : (toQuad f g).fst.comp (Polynomial.C x₀) = Polynomial.C ((toQuad f g).fst.eval x₀) := by
        rw [Polynomial.comp_C]
      simp only [add_sub_cancel_right, aeval_eq_comp, hC] at h
      exact dvd_trans hu2' h
    have hQ_sub : Polynomial.X ^ 2 ∣
        ((toQuad f g).snd.comp (u + Polynomial.C x₀) * Polynomial.X -
          Polynomial.C ((toQuad f g).snd.eval x₀) * Polynomial.X) := by
      have h := sub_dvd_aeval_sub (toQuad f g).snd (u + Polynomial.C x₀) (Polynomial.C x₀)
      have hC : (toQuad f g).snd.comp (Polynomial.C x₀) = Polynomial.C ((toQuad f g).snd.eval x₀) := by
        rw [Polynomial.comp_C]
      simp only [add_sub_cancel_right, aeval_eq_comp, hC] at h
      have hd : Polynomial.X ^ 2 ∣ ((toQuad f g).snd.comp (u + Polynomial.C x₀) -
          Polynomial.C ((toQuad f g).snd.eval x₀)) := dvd_trans hu2' h
      rw [← sub_mul]
      exact dvd_mul_of_dvd_left hd Polynomial.X
    have hlin : Polynomial.X ^ 2 ∣
        (Polynomial.C ((toQuad f g).fst.eval x₀) +
          Polynomial.C ((toQuad f g).snd.eval x₀) * Polynomial.X) := by
      have hEq : Polynomial.C ((toQuad f g).fst.eval x₀) +
          Polynomial.C ((toQuad f g).snd.eval x₀) * Polynomial.X =
          weierEval f x₀ u g -
            ((toQuad f g).fst.comp (u + Polynomial.C x₀) - Polynomial.C ((toQuad f g).fst.eval x₀)) -
            ((toQuad f g).snd.comp (u + Polynomial.C x₀) * Polynomial.X -
              Polynomial.C ((toQuad f g).snd.eval x₀) * Polynomial.X) := by
        dsimp [weierEval]; ring
      rw [hEq]
      exact dvd_sub (dvd_sub hdiv2 hP_sub) hQ_sub
    have hP0 : (toQuad f g).fst.eval x₀ = 0 := by
      have hc := (Polynomial.X_pow_dvd_iff.mp hlin) 0 (by decide)
      simpa using hc
    have hQ0 : (toQuad f g).snd.eval x₀ = 0 := by
      have hc := (Polynomial.X_pow_dvd_iff.mp hlin) 1 (by decide)
      simpa using hc
    exact ⟨Polynomial.dvd_iff_isRoot.mpr hP0, Polynomial.dvd_iff_isRoot.mpr hQ0⟩
  · intro h hgh hψ0
    have hdiv_n : Polynomial.X ^ n ∣ weierEval f x₀ u (gX0 f 1 * h) :=
      (weierEval_mem_pointIdeal_pow_iff hf hns hu2' hudvd_F (by omega) _).mp hgh
    have hdiv_succ : Polynomial.X ^ (n + 1) ∣ weierEval f x₀ u (gX0 f 1 * h) := by
      rw [Polynomial.X_pow_dvd_iff]
      intro d hd
      by_cases hdn : d < n
      · exact (Polynomial.X_pow_dvd_iff.mp hdiv_n) d hdn
      · have hdeq : d = n := by omega
        subst hdeq; exact hψ0
    have hprod_div : Polynomial.X ^ (n + 1) ∣
        weierEval f x₀ u (gX0 f 1) * weierEval f x₀ u h := by
      have hEq : weierEval f x₀ u (gX0 f 1) * weierEval f x₀ u h =
          weierEval f x₀ u (gX0 f 1 * h) -
          (weierEval f x₀ u (gX0 f 1 * h) - weierEval f x₀ u (gX0 f 1) * weierEval f x₀ u h) := by ring
      rw [hEq]
      exact dvd_sub hdiv_succ (weierEval_mul_dvd hudvd (gX0 f 1) h)
    rw [hV_eq, mul_assoc, show n + 1 = 2 + (n - 1) by omega, pow_add] at hprod_div
    have hVdiv : Polynomial.X ^ (n - 1) ∣ V * weierEval f x₀ u h :=
      (mul_dvd_mul_iff_left (pow_ne_zero 2 Polynomial.X_ne_zero)).mp hprod_div
    rw [mul_comm V] at hVdiv
    have hh_div : Polynomial.X ^ (n - 1) ∣ weierEval f x₀ u h :=
      X_pow_dvd_of_mul_eval_zero_ne hV0 hVdiv
    exact (weierEval_mem_pointIdeal_pow_iff hf hns hu2' hudvd_F (by omega) h).mpr hh_div

private lemma node_local_functional (h2 : (2 : k) ≠ 0) {f : Polynomial k} {α β x₀ a : k}
    (hx₀ : x₀ = 0 ∨ x₀ = 1) (hL : (Lpoly α (β - α)).eval x₀ = a)
    (hf : f.eval x₀ = a ^ 2)
    (hns : a = 0 → ¬ ((Polynomial.X - Polynomial.C x₀) ^ 2 ∣ f))
    (n : ℕ) (hn : 2 ≤ n) :
    ∃ (ψ : HyperellipticCoordRing f →ₗ[k] k) (c : k), c ≠ 0 ∧
      (∀ h ∈ pointIdeal f x₀ (-a) ^ (n - 1), ψ (gX0 f 1 * h) = 0) ∧
      (ψ (gX1 f 1 * gX2 f α (β - α) ^ (n - 1)) = 0) ∧
      (ψ (gX1 f 1 ^ 2 * gX2 f α (β - α) ^ (n - 2)) = 0) ∧
      (ψ (gX2 f α (β - α) ^ n) = c) ∧
      (ψ (gX2 f α (β - α) ^ (n - 2) * gT f 1 α (β - α)) = x₀ * c) ∧
      (∀ g ∈ pointIdeal f x₀ (-a) ^ n, ψ g = 0 →
        (Polynomial.X - Polynomial.C x₀) ∣ (toQuad f g).fst ∧
        (Polynomial.X - Polynomial.C x₀) ∣ (toQuad f g).snd) ∧
      (∀ h : HyperellipticCoordRing f,
        gX0 f 1 * h ∈ pointIdeal f x₀ (-a) ^ n →
        ψ (gX0 f 1 * h) = 0 →
        h ∈ pointIdeal f x₀ (-a) ^ (n - 1)) := by
  by_cases ha : a = 0
  · subst ha
    have hf' : f.eval x₀ = 0 := by simpa using hf
    simpa using node_local_functional_weier hx₀ hL hf' (hns rfl) n hn
  · exact node_local_functional_smooth h2 hx₀ hL hf ha n hn

private lemma case2_H1 {f : Polynomial k} {α β : k}
    (hf0 : f.eval 0 = α ^ 2) (hf1 : f.eval 1 = β ^ 2)
    (hgX0_mem : gX0 f 1 ∈ H0_node f α β 1)
    (hgX1_mem : gX1 f 1 ∈ H0_node f α β 1)
    (hgX2_mem : gX2 f α (β - α) ∈ H0_node f α β 1) :
    ∃ e1 : (Fin 3 → k) ≃ₗ[k] H0_node f α β 1,
      ∀ c, (e1 c).1 = algebraMap k _ (c 0) * gX0 f 1 + algebraMap k _ (c 1) * gX1 f 1 +
        algebraMap k _ (c 2) * gX2 f α (β - α) := by
  let l₀ : k := α
  let l₁ : k := β - α
  let toF : (Fin 3 → k) → H0_node f α β 1 := fun c =>
    ⟨algebraMap k _ (c 0) * gX0 f 1 + algebraMap k _ (c 1) * gX1 f 1 +
      algebraMap k _ (c 2) * gX2 f l₀ l₁, by
      simp only [← smul_coordRing]
      exact Submodule.add_mem _
        (Submodule.add_mem _ (Submodule.smul_mem _ _ hgX0_mem) (Submodule.smul_mem _ _ hgX1_mem))
        (Submodule.smul_mem _ _ hgX2_mem)⟩
  let invF : H0_node f α β 1 → (Fin 3 → k) := fun g =>
    ![(toQuad f g.1).fst.coeff 2 + (toQuad f g.1).fst.coeff 3,
      (toQuad f g.1).fst.coeff 3,
      (toQuad f g.1).snd.coeff 0]
  have hD1 : D0poly (1 : k) = Polynomial.X ^ 2 - Polynomial.X := by dsimp [D0poly]; simp [sq]; ring
  have hXD1 : Polynomial.X * D0poly (1 : k) = Polynomial.X ^ 3 - Polynomial.X ^ 2 := by
    rw [hD1]; ring
  refine ⟨{
    toFun := toF
    invFun := invF
    map_add' := fun a b => Subtype.ext (by
      change algebraMap k _ (a 0 + b 0) * gX0 f 1 + algebraMap k _ (a 1 + b 1) * gX1 f 1 +
        algebraMap k _ (a 2 + b 2) * gX2 f l₀ l₁ =
        (algebraMap k _ (a 0) * gX0 f 1 + algebraMap k _ (a 1) * gX1 f 1 +
          algebraMap k _ (a 2) * gX2 f l₀ l₁) +
        (algebraMap k _ (b 0) * gX0 f 1 + algebraMap k _ (b 1) * gX1 f 1 +
          algebraMap k _ (b 2) * gX2 f l₀ l₁)
      simp only [map_add]; ring)
    map_smul' := fun r a => Subtype.ext (by
      change algebraMap k _ (r * a 0) * gX0 f 1 + algebraMap k _ (r * a 1) * gX1 f 1 +
        algebraMap k _ (r * a 2) * gX2 f l₀ l₁ =
        r • (algebraMap k _ (a 0) * gX0 f 1 + algebraMap k _ (a 1) * gX1 f 1 +
          algebraMap k _ (a 2) * gX2 f l₀ l₁)
      rw [smul_coordRing]
      simp only [map_mul]; ring)
    left_inv := fun c => by
      have hq : toQuad f (toF c).1 =
          ⟨Polynomial.C (c 0) * (Polynomial.X ^ 2 - Polynomial.X) +
            Polynomial.C (c 1) * (Polynomial.X ^ 3 - Polynomial.X ^ 2) +
            Polynomial.C (c 2) * Lpoly l₀ l₁, Polynomial.C (c 2)⟩ := by
        dsimp [toF]
        simp only [map_add, map_mul, AlgHom.commutes, toQuad_gX0, toQuad_gX1, toQuad_gX2, hD1]
        apply QuadAlg.ext
        · simp only [QuadAlg.add_fst, QuadAlg.mul_fst, QuadAlg.algebraMap_fst,
            QuadAlg.algebraMap_snd, zero_mul, mul_zero, add_zero]
          ring
        · simp only [QuadAlg.add_snd, QuadAlg.mul_snd, QuadAlg.algebraMap_fst,
            QuadAlg.algebraMap_snd, zero_mul, mul_zero, add_zero, zero_add, mul_one]
      have hL2 : (Lpoly l₀ l₁).coeff 2 = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (Lpoly_natDegree_le l₀ l₁) (by decide))
      have hL3 : (Lpoly l₀ l₁).coeff 3 = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (Lpoly_natDegree_le l₀ l₁) (by decide))
      ext i
      dsimp [invF]
      rw [hq]
      dsimp only
      fin_cases i
      · simp [Polynomial.coeff_X, hL2, hL3]
      · simp [Polynomial.coeff_X, hL3]
      · simp
    right_inv := fun g => by
      apply Subtype.ext
      let w : HyperellipticCoordRing f := g.1 - (toF (invF g)).1
      have hw_mem : w ∈ H0_node f α β 1 := Submodule.sub_mem _ g.2 (toF (invF g)).2
      have hP3 : (toQuad f g.1).fst.natDegree ≤ 3 := ((mem_degBound_iff f 3 g.1).mp g.2.1).1
      have hQ0 : (toQuad f g.1).snd.natDegree ≤ 0 :=
        ((mem_degBound_iff f 3 g.1).mp g.2.1).2.2 (by decide)
      have hQc : (toQuad f g.1).snd = Polynomial.C ((toQuad f g.1).snd.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hQ0)
      have hqw : toQuad f w =
          ⟨(toQuad f g.1).fst -
            (Polynomial.C ((toQuad f g.1).fst.coeff 2 + (toQuad f g.1).fst.coeff 3) *
              (Polynomial.X ^ 2 - Polynomial.X) +
             Polynomial.C ((toQuad f g.1).fst.coeff 3) * (Polynomial.X ^ 3 - Polynomial.X ^ 2) +
             Polynomial.C ((toQuad f g.1).snd.coeff 0) * Lpoly l₀ l₁), 0⟩ := by
        dsimp [w, toF, invF]
        simp only [map_sub, map_add, map_mul, AlgHom.commutes, toQuad_gX0, toQuad_gX1, toQuad_gX2,
          hD1]
        apply QuadAlg.ext
        · simp only [QuadAlg.sub_fst, QuadAlg.add_fst, QuadAlg.mul_fst, QuadAlg.algebraMap_fst,
            QuadAlg.algebraMap_snd, zero_mul, mul_zero, add_zero]
          ring
        · simp only [QuadAlg.sub_snd, QuadAlg.add_snd, QuadAlg.mul_snd, QuadAlg.algebraMap_fst,
            QuadAlg.algebraMap_snd, zero_mul, mul_zero, add_zero, mul_one]
          rw [← hQc]; ring
      have hPw_deg : (toQuad f w).fst.natDegree ≤ 1 := by
        rw [hqw]; dsimp only
        apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
        intro d hd1
        have hLd : (Lpoly l₀ l₁).coeff d = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (Lpoly_natDegree_le l₀ l₁) (by omega))
        match d with
        | 2 =>
          rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_add,
            Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
            Polynomial.coeff_sub, Polynomial.coeff_sub]
          simp [hLd, Polynomial.coeff_X_pow, Polynomial.coeff_X]
        | 3 =>
          rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_add,
            Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
            Polynomial.coeff_sub, Polynomial.coeff_sub]
          simp [hLd, Polynomial.coeff_X_pow, Polynomial.coeff_X]
        | d + 4 =>
          have hgd : (toQuad f g.1).fst.coeff (d + 4) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_add,
            Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
            Polynomial.coeff_sub, Polynomial.coeff_sub]
          simp [hgd, hLd, Polynomial.coeff_X_pow, Polynomial.coeff_X,
            show d + 4 ≠ 2 by omega, show d + 4 ≠ 3 by omega, show d + 4 ≠ 1 by omega]
      have hw_of : w = ofQuad f ⟨(toQuad f w).fst, 0⟩ := by
        apply toQuad_injective f
        rw [toQuad_ofQuad]
        exact QuadAlg.ext rfl (by rw [hqw])
      have hPw_ev0 : (toQuad f w).fst.eval 0 = 0 := by
        apply eval_fst_eq_zero_of_mem_pointIdeal hf0
        have hm0 : w ∈ pointIdeal f 0 (-α) := by simpa using hw_mem.2.1
        rwa [← hw_of]
      have hPw_ev1 : (toQuad f w).fst.eval 1 = 0 := by
        apply eval_fst_eq_zero_of_mem_pointIdeal hf1
        have hm1 : w ∈ pointIdeal f 1 (-β) := by simpa using hw_mem.2.2
        rwa [← hw_of]
      have hPw0 : (toQuad f w).fst = 0 := by
        have hlin : (toQuad f w).fst =
            Polynomial.C ((toQuad f w).fst.coeff 0) +
            Polynomial.C ((toQuad f w).fst.coeff 1) * Polynomial.X := by
          ext d
          match d with
          | 0 => simp
          | 1 => simp
          | d + 2 =>
            have h0 : (toQuad f w).fst.coeff (d + 2) = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            simp [h0, Polynomial.coeff_X]
        have hc0 : (toQuad f w).fst.coeff 0 = 0 := by
          rw [Polynomial.coeff_zero_eq_eval_zero]; exact hPw_ev0
        have hc1 : (toQuad f w).fst.coeff 1 = 0 := by
          have h1 := hPw_ev1
          rw [hlin] at h1
          simp [hc0] at h1
          exact h1
        rw [hlin, hc0, hc1]; simp
      have hw0 : w = 0 := by
        rw [hw_of, hPw0]; simp [ofQuad]
      exact (sub_eq_zero.mp hw0).symm
  }, fun c => rfl⟩

private lemma case2_step (h2 : (2 : k) ≠ 0) {f : Polynomial k} (hm : f.Monic) (hd : f.natDegree = 6)
    {α β : k} (hf0 : f.eval 0 = α ^ 2) (hf1 : f.eval 1 = β ^ 2)
    (hs0 : α = 0 → ¬ (Polynomial.X ^ 2 ∣ f))
    (hs1 : β = 0 → ¬ ((Polynomial.X - 1) ^ 2 ∣ f))
    (hgX0_mem : gX0 f 1 ∈ H0_node f α β 1)
    (hgX1_mem : gX1 f 1 ∈ H0_node f α β 1)
    (hgX2_mem : gX2 f α (β - α) ∈ H0_node f α β 1)
    (hgT_mem : gT f 1 α (β - α) ∈ H0_node f α β 2)
    (h0_node : ∀ g, g ∈ H0_node f α β 0 ↔ ∃ c : k, g = algebraMap k _ c)
    (hmul_node : ∀ r s g₁ g₂, g₁ ∈ H0_node f α β r → g₂ ∈ H0_node f α β s →
      g₁ * g₂ ∈ H0_node f α β (r + s))
    (n : ℕ) (hn : 2 ≤ n) :
    ∃ Φ : H0_node f α β n →ₗ[k] (Fin 4 → k),
      (∀ h ∈ H0_node f α β (n - 1), ∀ hmem : gX0 f 1 * h ∈ H0_node f α β n,
        Φ ⟨gX0 f 1 * h, hmem⟩ = 0) ∧
      (∀ g : H0_node f α β n, Φ g = 0 → ∃ h ∈ H0_node f α β (n - 1), g.1 = gX0 f 1 * h) ∧
      (∀ v : Fin 4 → k, ∃ c₀ c₁ c₂ c₃ : k, ∃ hmem :
        algebraMap k _ c₀ * gX2 f α (β - α) ^ n +
        algebraMap k _ c₁ * (gX1 f 1 * gX2 f α (β - α) ^ (n - 1)) +
        algebraMap k _ c₂ * (gX1 f 1 ^ 2 * gX2 f α (β - α) ^ (n - 2)) +
        algebraMap k _ c₃ * (gX2 f α (β - α) ^ (n - 2) * gT f 1 α (β - α)) ∈ H0_node f α β n,
        Φ ⟨_, hmem⟩ = v) := by
  have hL0 : (Lpoly α (β - α)).eval 0 = α := by simp [Lpoly]
  have hL1 : (Lpoly α (β - α)).eval 1 = β := by simp [Lpoly]
  obtain ⟨ψ₀, c₀, hc₀_ne, hψ₀_van, hψ₀_b1, hψ₀_b2, hψ₀_b0, hψ₀_b3, hψ₀_dvd, hψ₀_quot⟩ :=
    node_local_functional h2 (Or.inl rfl) hL0 hf0
      (fun h => by simpa using hs0 h) n hn
  obtain ⟨ψ₁, c₁, hc₁_ne, hψ₁_van, hψ₁_b1, hψ₁_b2, hψ₁_b0, hψ₁_b3, hψ₁_dvd, hψ₁_quot⟩ :=
    node_local_functional h2 (Or.inr rfl) hL1 hf1
      (fun h => by simpa using hs1 h) n hn
  let Φ : H0_node f α β n →ₗ[k] (Fin 4 → k) :=
    { toFun := fun g =>
        ![(toQuad f g.1).fst.coeff (3 * n),
          (toQuad f g.1).snd.coeff (3 * n - 3),
          ψ₀ g.1,
          ψ₁ g.1]
      map_add' := fun a b => by
        ext i; fin_cases i <;> simp [map_add]
      map_smul' := fun r a => by
        ext i; fin_cases i <;> simp [map_smul] }
  refine ⟨Φ, ?_, ?_, ?_⟩
  · intro h hh hmem
    have hdeg := (mem_degBound_iff f (3 * (n - 1)) h).mp hh.1
    have hq : toQuad f (gX0 f 1 * h) =
        ⟨D0poly 1 * (toQuad f h).fst, D0poly 1 * (toQuad f h).snd⟩ := by
      rw [map_mul, toQuad_gX0]; exact QuadAlg.ext (by simp) (by simp)
    ext i
    dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
    fin_cases i
    · change (toQuad f (gX0 f 1 * h)).fst.coeff (3 * n) = 0
      rw [hq]; dsimp only
      have := Polynomial.natDegree_mul_le (p := D0poly (1 : k)) (q := (toQuad f h).fst)
      rw [D0poly_natDegree] at this
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hdeg.1; omega)
    · change (toQuad f (gX0 f 1 * h)).snd.coeff (3 * n - 3) = 0
      rw [hq]; dsimp only
      have := Polynomial.natDegree_mul_le (p := D0poly (1 : k)) (q := (toQuad f h).snd)
      rw [D0poly_natDegree] at this
      have hqdeg := hdeg.2.2 (by omega)
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · change ψ₀ (gX0 f 1 * h) = 0
      exact hψ₀_van h hh.2.1
    · change ψ₁ (gX0 f 1 * h) = 0
      exact hψ₁_van h hh.2.2
  · intro g hΦ0
    have hdeg := (mem_degBound_iff f (3 * n) g.1).mp g.2.1
    have hc0 : (toQuad f g.1).fst.coeff (3 * n) = 0 := congrFun hΦ0 0
    have hc1 : (toQuad f g.1).snd.coeff (3 * n - 3) = 0 := congrFun hΦ0 1
    have hc2 : ψ₀ g.1 = 0 := congrFun hΦ0 2
    have hc3 : ψ₁ g.1 = 0 := congrFun hΦ0 3
    have hd0 := hψ₀_dvd g.1 g.2.2.1 hc2
    have hd1 := hψ₁_dvd g.1 g.2.2.2 hc3
    have hmul_dvd : ∀ A : Polynomial k,
        (Polynomial.X - Polynomial.C (0 : k)) ∣ A →
        (Polynomial.X - Polynomial.C (1 : k)) ∣ A →
        D0poly (1 : k) ∣ A := fun A hA0 hA1 => by
      simp only [map_zero, sub_zero] at hA0
      rcases hA0 with ⟨q, rfl⟩
      have hq1 : q.eval 1 = 0 := by
        have h1 : (Polynomial.X * q).eval 1 = 0 := Polynomial.dvd_iff_isRoot.mp hA1
        simpa using h1
      rcases Polynomial.dvd_iff_isRoot.mpr hq1 with ⟨q', hq'⟩
      refine ⟨q', ?_⟩
      dsimp [D0poly]; rw [hq']; ring
    obtain ⟨P', hP'⟩ := hmul_dvd _ hd0.1 hd1.1
    obtain ⟨Q', hQ'⟩ := hmul_dvd _ hd0.2 hd1.2
    let h : HyperellipticCoordRing f := ofQuad f ⟨P', Q'⟩
    have hg_eq : g.1 = gX0 f 1 * h := by
      apply toQuad_injective f
      rw [map_mul, toQuad_gX0, toQuad_ofQuad]
      exact QuadAlg.ext (by simp [hP']) (by simp [hQ'])
    refine ⟨h, ⟨?_, ?_, ?_⟩, hg_eq⟩
    · change h ∈ degBound f (3 * (n - 1))
      rw [mem_degBound_iff, toQuad_ofQuad]
      dsimp only
      refine ⟨?_, fun hc => by omega, fun _ => ?_⟩
      · by_cases hP'0 : P' = 0
        · simp [hP'0]
        · have hnd : (toQuad f g.1).fst.natDegree = 2 + P'.natDegree := by
            rw [hP', Polynomial.natDegree_mul (D0poly_monic 1).ne_zero hP'0, D0poly_natDegree]
          have hlt : (toQuad f g.1).fst.natDegree < 3 * n := by
            by_contra hge
            have heq : (toQuad f g.1).fst.natDegree = 3 * n := by have := hdeg.1; omega
            have hne : (toQuad f g.1).fst ≠ 0 := by
              rw [hP']; exact mul_ne_zero (D0poly_monic 1).ne_zero hP'0
            exact Polynomial.leadingCoeff_ne_zero.mpr hne (by rw [Polynomial.leadingCoeff, heq]; exact hc0)
          omega
      · by_cases hQ'0 : Q' = 0
        · simp [hQ'0]
        · have hnd : (toQuad f g.1).snd.natDegree = 2 + Q'.natDegree := by
            rw [hQ', Polynomial.natDegree_mul (D0poly_monic 1).ne_zero hQ'0, D0poly_natDegree]
          have hlt : (toQuad f g.1).snd.natDegree < 3 * n - 3 := by
            by_contra hge
            have heq : (toQuad f g.1).snd.natDegree = 3 * n - 3 := by
              have := hdeg.2.2 (by omega); omega
            have hne : (toQuad f g.1).snd ≠ 0 := by
              rw [hQ']; exact mul_ne_zero (D0poly_monic 1).ne_zero hQ'0
            exact Polynomial.leadingCoeff_ne_zero.mpr hne (by rw [Polynomial.leadingCoeff, heq]; exact hc1)
          omega
    · exact hψ₀_quot h (hg_eq ▸ g.2.2.1) (hg_eq ▸ hc2)
    · exact hψ₁_quot h (hg_eq ▸ g.2.2.2) (hg_eq ▸ hc3)
  · have hpow_node : ∀ (r s : ℕ) (a : HyperellipticCoordRing f),
        a ∈ H0_node f α β r → a ^ s ∈ H0_node f α β (r * s) := fun r s a ha => by
      induction s with
      | zero => simpa [h0_node] using ⟨(1 : k), (map_one _).symm⟩
      | succ s ih =>
        rw [pow_succ a s, Nat.mul_succ]
        exact hmul_node (r * s) r _ _ ih ha
    have hb0_mem : gX2 f α (β - α) ^ n ∈ H0_node f α β n := by
      simpa using hpow_node 1 n _ hgX2_mem
    have hb1_mem : gX1 f 1 * gX2 f α (β - α) ^ (n - 1) ∈ H0_node f α β n := by
      have h := hmul_node 1 (n - 1) _ _ hgX1_mem (by simpa using hpow_node 1 (n - 1) _ hgX2_mem)
      rwa [show 1 + (n - 1) = n by omega] at h
    have hb2_mem : gX1 f 1 ^ 2 * gX2 f α (β - α) ^ (n - 2) ∈ H0_node f α β n := by
      have h1 : gX1 f 1 ^ 2 ∈ H0_node f α β 2 := by simpa using hpow_node 1 2 _ hgX1_mem
      have h := hmul_node 2 (n - 2) _ _ h1 (by simpa using hpow_node 1 (n - 2) _ hgX2_mem)
      rwa [show 2 + (n - 2) = n by omega] at h
    have hb3_mem : gX2 f α (β - α) ^ (n - 2) * gT f 1 α (β - α) ∈ H0_node f α β n := by
      have h := hmul_node (n - 2) 2 _ _ (by simpa using hpow_node 1 (n - 2) _ hgX2_mem) hgT_mem
      rwa [show (n - 2) + 2 = n by omega] at h
    let b₀ : H0_node f α β n := ⟨_, hb0_mem⟩
    let b₁ : H0_node f α β n := ⟨_, hb1_mem⟩
    let b₂ : H0_node f α β n := ⟨_, hb2_mem⟩
    let b₃ : H0_node f α β n := ⟨_, hb3_mem⟩
    have htop := gX1_mul_gX2_pow_top hm hd 1 α (β - α) n hn
    exact deg4_surj_of_tri Φ n (b₀ := b₀) (b₁ := b₁) (b₂ := b₂) (b₃ := b₃)
      htop.1 htop.2 ⟨hψ₀_b1, hψ₁_b1⟩ ⟨hψ₀_b2, hψ₁_b2⟩
      (by change ψ₀ b₀.1 ≠ 0; rw [hψ₀_b0]; exact hc₀_ne)
      (by change ψ₀ b₃.1 = 0; rw [hψ₀_b3, zero_mul])
      (by change ψ₁ b₃.1 ≠ 0; rw [hψ₁_b3, one_mul]; exact hc₁_ne)

lemma case2_main (h2 : (2 : k) ≠ 0) {f : Polynomial k} (hm : f.Monic) (hd : f.natDegree = 6)
    (α β : k) (hf0 : f.eval 0 = α ^ 2) (hf1 : f.eval 1 = β ^ 2)
    (hs0 : α = 0 → ¬ (Polynomial.X ^ 2 ∣ f))
    (hs1 : β = 0 → ¬ ((Polynomial.X - 1) ^ 2 ∣ f)) :
    ∃ g₀ g₁ g₂ g₃ : k,
      let l₀ : k := α
      let l₁ : k := β - α
      let Q := deg4Quartic (1 : k) l₀ l₁ g₀ g₁ g₂ g₃
      RingHom.ker (deg4Map f 1 l₀ l₁).toRingHom = deg4Ideal 1 l₀ l₁ g₀ g₁ g₂ g₃ ∧
      Set.range (deg4Map f 1 l₀ l₁) = gradedSectionCarrier f (H0_node f α β) ∧
      (∀ n : ℕ, 1 ≤ n → Nonempty ((Fin (4 * n - 1) → k) ≃ₗ[k] H0_node f α β n)) ∧
      (∀ P : MvPolynomial (Fin 3) k, P.totalDegree ≤ 3 →
        deg4Map f 1 l₀ l₁ (embed3to4 P) = 0 → P = 0) ∧
      ((MvPolynomial.X 1 - MvPolynomial.X 0) * deg4Rel1 -
          MvPolynomial.X 0 * deg4Rel2 1 l₀ l₁ g₀ g₁ g₂ g₃ = -embed3to4 Q) ∧
      deg4Map f 1 l₀ l₁ (embed3to4 Q) = 0 ∧
      (let qAff := affineChartAt001 Q;
        MvPolynomial.coeff 0 qAff = 0 ∧
        MvPolynomial.coeff (Finsupp.single 0 1) qAff = 0 ∧
        MvPolynomial.coeff (Finsupp.single 1 1) qAff = 0 ∧
        MvPolynomial.coeff (Finsupp.single 0 2) qAff = 0 ∧
        MvPolynomial.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) qAff = -1 ∧
        MvPolynomial.coeff (Finsupp.single 1 2) qAff = 1) := by
  let l₀ : k := α
  let l₁ : k := β - α
  have hdvd_fL : D0poly (1 : k) ∣ (f - Lpoly l₀ l₁ ^ 2) := by
    have h0 : Polynomial.X ∣ (f - Lpoly l₀ l₁ ^ 2) := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
      simp [Lpoly, l₀, hf0]
    rcases h0 with ⟨q, hq⟩
    have hq1 : q.eval 1 = 0 := by
      have h1 : (f - Lpoly l₀ l₁ ^ 2).eval 1 = 0 := by
        simp [Lpoly, l₀, l₁, hf1]
      rw [hq] at h1
      simpa using h1
    rcases Polynomial.dvd_iff_isRoot.mpr hq1 with ⟨q', hq'⟩
    refine ⟨q', ?_⟩
    dsimp [D0poly]; rw [hq, hq']; ring
  have hdvd_G : D0poly (1 : k) ∣ (f - Lpoly l₀ l₁ ^ 2 - Polynomial.X ^ 2 * D0poly 1 ^ 2) :=
    dvd_sub hdvd_fL (dvd_mul_of_dvd_right (dvd_pow_self (D0poly 1) (by decide : 2 ≠ 0)) _)
  obtain ⟨g₀, g₁, g₂, g₃, hG⟩ := deg4_G_exists hm hd 1 l₀ l₁ hdvd_G
  let m₀ := pointIdeal f 0 (-α)
  let m₁ := pointIdeal f 1 (-β)
  have hx0_m0 : coordX f ∈ m₀ := by
    have h : coordX f - algebraMap k _ 0 ∈ m₀ := Ideal.subset_span (by simp)
    simpa using h
  have hy0_m0 : coordY f + algebraMap k _ α ∈ m₀ := by
    have h : coordY f - algebraMap k _ (-α) ∈ m₀ := Ideal.subset_span (by simp)
    simpa [sub_neg_eq_add] using h
  have hx1_m1 : coordX f - 1 ∈ m₁ := by
    have h : coordX f - algebraMap k _ 1 ∈ m₁ := Ideal.subset_span (by simp)
    simpa using h
  have hy1_m1 : coordY f + algebraMap k _ β ∈ m₁ := by
    have h : coordY f - algebraMap k _ (-β) ∈ m₁ := Ideal.subset_span (by simp)
    simpa [sub_neg_eq_add] using h
  have hgX0_mem : gX0 f 1 ∈ H0_node f α β 1 := by
    refine ⟨?_, ?_, ?_⟩
    · change gX0 f 1 ∈ degBound f (3 * 1)
      rw [mem_degBound_iff, toQuad_gX0]
      exact ⟨by rw [D0poly_natDegree]; decide, fun hc => by omega, fun _ => by simp⟩
    · change gX0 f 1 ∈ m₀ ^ 1
      rw [pow_one m₀]
      dsimp [gX0]
      exact Ideal.mul_mem_right _ _ hx0_m0
    · change gX0 f 1 ∈ m₁ ^ 1
      rw [pow_one m₁]
      have hEq : gX0 f 1 = coordX f * (coordX f - 1) := by dsimp [gX0]; simp
      rw [hEq]
      exact Ideal.mul_mem_left _ _ hx1_m1
  have hgX1_mem : gX1 f 1 ∈ H0_node f α β 1 := by
    refine ⟨?_, ?_, ?_⟩
    · change gX1 f 1 ∈ degBound f (3 * 1)
      rw [mem_degBound_iff, toQuad_gX1]
      refine ⟨?_, fun hc => by omega, fun _ => by simp⟩
      have := Polynomial.natDegree_mul_le (p := Polynomial.X) (q := D0poly (1 : k))
      rw [Polynomial.natDegree_X, D0poly_natDegree] at this
      omega
    · change gX1 f 1 ∈ m₀ ^ 1
      exact Ideal.mul_mem_left _ _ hgX0_mem.2.1
    · change gX1 f 1 ∈ m₁ ^ 1
      exact Ideal.mul_mem_left _ _ hgX0_mem.2.2
  have hgX2_mem : gX2 f l₀ l₁ ∈ H0_node f α β 1 := by
    refine ⟨?_, ?_, ?_⟩
    · change gX2 f l₀ l₁ ∈ degBound f (3 * 1)
      rw [mem_degBound_iff, toQuad_gX2]
      exact ⟨le_trans (Lpoly_natDegree_le l₀ l₁) (by decide), fun hc => by omega, fun _ => by simp⟩
    · change gX2 f l₀ l₁ ∈ m₀ ^ 1
      rw [pow_one m₀]
      have hEq : gX2 f l₀ l₁ = (coordY f + algebraMap k _ α) + algebraMap k _ l₁ * coordX f := by
        dsimp [gX2, l₀]; ring
      rw [hEq]
      exact Ideal.add_mem _ hy0_m0 (Ideal.mul_mem_left _ _ hx0_m0)
    · change gX2 f l₀ l₁ ∈ m₁ ^ 1
      rw [pow_one m₁]
      have hEq : gX2 f l₀ l₁ = (coordY f + algebraMap k _ β) + algebraMap k _ l₁ * (coordX f - 1) := by
        dsimp [gX2, l₀, l₁]
        rw [map_sub]
        ring
      rw [hEq]
      exact Ideal.add_mem _ hy1_m1 (Ideal.mul_mem_left _ _ hx1_m1)
  have hgT_mem : gT f 1 l₀ l₁ ∈ H0_node f α β 2 := by
    refine ⟨gT_mem_degBound hG, ?_, ?_⟩
    · change gT f 1 l₀ l₁ ∈ m₀ ^ 2
      have hEq : gT f 1 l₀ l₁ = coordX f * gX2 f l₀ l₁ ^ 2 - coordX f ^ 3 * gX0 f 1 ^ 2 := by
        dsimp [gT]; ring
      rw [hEq]
      refine Ideal.sub_mem _ ?_ ?_
      · have hz2 : gX2 f l₀ l₁ ^ 2 ∈ m₀ ^ 2 := by
          have h := Ideal.pow_mem_pow hgX2_mem.2.1 2
          simpa using h
        exact Ideal.mul_mem_left _ _ hz2
      · have h02 : gX0 f 1 ^ 2 ∈ m₀ ^ 2 := by
          have h := Ideal.pow_mem_pow hgX0_mem.2.1 2
          simpa using h
        exact Ideal.mul_mem_left _ _ h02
    · change gT f 1 l₀ l₁ ∈ m₁ ^ 2
      have hEq : gT f 1 l₀ l₁ = coordX f * gX2 f l₀ l₁ ^ 2 - coordX f ^ 3 * gX0 f 1 ^ 2 := by
        dsimp [gT]; ring
      rw [hEq]
      refine Ideal.sub_mem _ ?_ ?_
      · have hz2 : gX2 f l₀ l₁ ^ 2 ∈ m₁ ^ 2 := by
          have h := Ideal.pow_mem_pow hgX2_mem.2.2 2
          simpa using h
        exact Ideal.mul_mem_left _ _ hz2
      · have h02 : gX0 f 1 ^ 2 ∈ m₁ ^ 2 := by
          have h := Ideal.pow_mem_pow hgX0_mem.2.2 2
          simpa using h
        exact Ideal.mul_mem_left _ _ h02
  have h0_node : ∀ g, g ∈ H0_node f α β 0 ↔ ∃ c : k, g = algebraMap k _ c := fun g => by
    have hm0 : (m₀ ^ 0 : Ideal (HyperellipticCoordRing f)) = ⊤ := by simp
    have hm1 : (m₁ ^ 0 : Ideal (HyperellipticCoordRing f)) = ⊤ := by simp
    change (g ∈ degBound f 0 ∧ g ∈ m₀ ^ 0 ∧ g ∈ m₁ ^ 0) ↔ _
    rw [hm0, hm1]
    simp [mem_degBound_zero_iff]
  have hmul_node : ∀ r s g₁ g₂, g₁ ∈ H0_node f α β r → g₂ ∈ H0_node f α β s →
      g₁ * g₂ ∈ H0_node f α β (r + s) := fun r s g₁ g₂ h₁ h₂ => by
    refine ⟨?_, ?_, ?_⟩
    · change g₁ * g₂ ∈ degBound f (3 * (r + s))
      have h := degBound_mul hd h₁.1 h₂.1
      rwa [← mul_add] at h
    · change g₁ * g₂ ∈ m₀ ^ (r + s)
      rw [pow_add m₀ r s]
      exact Ideal.mul_mem_mul h₁.2.1 h₂.2.1
    · change g₁ * g₂ ∈ m₁ ^ (r + s)
      rw [pow_add m₁ r s]
      exact Ideal.mul_mem_mul h₁.2.2 h₂.2.2
  have hH1_node := case2_H1 hf0 hf1 hgX0_mem hgX1_mem hgX2_mem
  have hstep_node : ∀ n ≥ 2, _ := fun n hn =>
    case2_step h2 hm hd hf0 hf1 hs0 hs1 hgX0_mem hgX1_mem hgX2_mem hgT_mem h0_node hmul_node n hn
  obtain ⟨hker, hrange, hdim, hnocubic⟩ :=
    deg4_engine (H0_node f α β) hG h0_node ⟨hgX0_mem, hgX1_mem, hgX2_mem, hgT_mem⟩
      hmul_node hH1_node hstep_node
  refine ⟨g₀, g₁, g₂, g₃, hker, hrange, hdim, hnocubic, ?_, ?_, ?_⟩
  · simpa using deg4_elim (1 : k) l₀ l₁ g₀ g₁ g₂ g₃
  · exact deg4Ideal_le_ker hG (deg4_quartic_mem_ideal 1 l₀ l₁ g₀ g₁ g₂ g₃)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (affineChart_coeff_eval 1 l₀ l₁ g₀ g₁ g₂ g₃ 0 0 0 (by simp) (by simp)).1 ⟨rfl, rfl⟩
    · exact (affineChart_coeff_eval 1 l₀ l₁ g₀ g₁ g₂ g₃ 1 0 (Finsupp.single 0 1) (by simp) (by simp)).2.1 ⟨rfl, rfl⟩
    · exact (affineChart_coeff_eval 1 l₀ l₁ g₀ g₁ g₂ g₃ 0 1 (Finsupp.single 1 1) (by simp) (by simp)).2.2.1 ⟨rfl, rfl⟩
    · exact (affineChart_coeff_eval 1 l₀ l₁ g₀ g₁ g₂ g₃ 2 0 (Finsupp.single 0 2) (by simp) (by simp)).2.2.2.1 ⟨rfl, rfl⟩
    · exact (affineChart_coeff_eval 1 l₀ l₁ g₀ g₁ g₂ g₃ 1 1
        (Finsupp.single 0 1 + Finsupp.single 1 1) (by simp) (by simp)).2.2.2.2.1 ⟨rfl, rfl⟩
    · exact (affineChart_coeff_eval 1 l₀ l₁ g₀ g₁ g₂ g₃ 0 2 (Finsupp.single 1 2) (by simp) (by simp)).2.2.2.2.2.1 ⟨rfl, rfl⟩

end Case2And3Section

end OMA.Mo206473

theorem OMA.solution : type_of% @OMA.S_mo_206473.main := by
  intro k _ h2 f hm hd
  exact ⟨⟨OMA.Mo206473.case1_ker_eq hm hd, OMA.Mo206473.case1_range_eq hd,
      OMA.Mo206473.case1_dim f, OMA.Mo206473.case1Ideal_le_ker hm hd (OMA.Mo206473.mem_case1Ideal_gen1 f)⟩,
    fun α β hf0 hf1 hs0 hs1 => OMA.Mo206473.case2_main h2 hm hd α β hf0 hf1 hs0 hs1,
    fun α hf0 hα => OMA.Mo206473.case3_main h2 hm hd α hf0 hα⟩

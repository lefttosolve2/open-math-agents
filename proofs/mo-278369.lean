import OMAStatements.S_mo_278369
import Mathlib

open OMA.S_mo_278369
open scoped BigOperators

namespace OMA.P_mo_278369

variable {F : Type*} [Field F] (D : DiscreteValField F)

lemma vone : D.v 1 = 0 := by
  have h := D.v_mul 1 1 one_ne_zero one_ne_zero
  simp at h
  omega

lemma vp {x : F} (hx : x ≠ 0) (n : ℕ) : D.v (x ^ n) = (n : ℤ) * D.v x := by
  induction n with
  | zero => simp [vone D]
  | succ n ih =>
    rw [pow_succ, D.v_mul _ _ (pow_ne_zero _ hx) hx, ih, Nat.cast_succ]
    ring

lemma vi {x : F} (hx : x ≠ 0) : D.v x⁻¹ = -D.v x := by
  have h := D.v_mul x x⁻¹ hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, vone D] at h
  omega

lemma iadd {x y : F} (hx : isInt D x) (hy : isInt D y) : isInt D (x+y) := by
  rcases hx with rfl | hx
  · simpa using hy
  rcases hy with rfl | hy
  · exact Or.inr (by simpa using hx)
  by_cases h : x+y=0
  · exact Or.inl h
  by_cases hx0 : x=0
  · simp [hx0, isInt, hy]
  by_cases hy0 : y=0
  · simp [hy0, isInt, hx]
  exact Or.inr ((le_min hx hy).trans (D.v_add_ge _ _ hx0 hy0 h))

lemma imul {x y : F} (hx : isInt D x) (hy : isInt D y) : isInt D (x*y) := by
  by_cases h : x*y=0
  · exact Or.inl h
  have hx0 : x ≠ 0 := fun e => h (by simp [e])
  have hy0 : y ≠ 0 := fun e => h (by simp [e])
  exact Or.inr (by rw [D.v_mul _ _ hx0 hy0]; exact add_nonneg (hx.resolve_left hx0) (hy.resolve_left hy0))

lemma ineg {x : F} (hx : isInt D x) : isInt D (-x) := by
  by_cases h : x=0
  · simp [h, isInt]
  exact Or.inr (by rw [D.v_neg _ h]; exact hx.resolve_left h)

lemma itp (n : ℕ) : isInt D (D.t ^ n) := by
  right
  rw [vp D D.t_ne_zero, D.v_t, mul_one]
  exact Int.natCast_nonneg n

def intRing : Subring F where
  carrier := {x | isInt D x}
  zero_mem' := Or.inl rfl
  one_mem' := Or.inr (by rw [vone D])
  add_mem' := iadd D
  mul_mem' := imul D
  neg_mem' := ineg D

lemma idet {r : ℕ} {A : Matrix (Fin r) (Fin r) F} (h : isIntMat D A) : isInt D A.det := by
  classical
  change A.det ∈ intRing D
  rw [Matrix.det_apply]
  apply (intRing D).sum_mem
  intro s hs
  have hp : (∏ i, A (s i) i) ∈ intRing D := (intRing D).prod_mem (fun i _ => h _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign s) with h1 | h1
  · simpa [h1] using hp
  · simpa [h1] using (intRing D).neg_mem hp

lemma vu {r : ℕ} {U W : Matrix (Fin r) (Fin r) F}
    (hu : isIntMat D U) (hw : isIntMat D W) (h : U*W=1) : U.det ≠ 0 ∧ D.v U.det = 0 := by
  have he : U.det * W.det = 1 := by rw [← Matrix.det_mul, h, Matrix.det_one]
  have hn : U.det ≠ 0 := by intro hz; simp [hz] at he
  have hm : W.det ≠ 0 := by intro hz; simp [hz] at he
  have hv := D.v_mul _ _ hn hm
  rw [he, vone D] at hv
  have h1 := (idet D hu).resolve_left hn
  have h2 := (idet D hw).resolve_left hm
  exact ⟨hn, by omega⟩

lemma vprod {ι : Type*} (s : Finset ι) (f : ι → F) (h : ∀ i ∈ s, f i ≠ 0) :
    D.v (∏ i ∈ s, f i) = ∑ i ∈ s, D.v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [vone D]
  | insert i s hi ih =>
    have hh : ∀ j ∈ s, f j ≠ 0 := fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.sum_insert hi, D.v_mul _ _ (h i (Finset.mem_insert_self _ _)) (Finset.prod_ne_zero_iff.mpr hh), ih hh]

lemma p1 : Part1 := by
  intro F _ D r GM hGM
  have law (A : Matrix (Fin r) (Fin r) F) (ha : A.det ≠ 0) :
      (A.transpose * GM * A).det = A.det ^ 2 * GM.det ∧
      (A.transpose * GM * A).det ≠ 0 ∧
      D.v (A.transpose * GM * A).det - D.v GM.det = 2 * D.v A.det := by
    have e : (A.transpose * GM * A).det = A.det ^ 2 * GM.det := by
      simp only [Matrix.det_mul, Matrix.det_transpose]
      ring
    refine ⟨e, e.symm ▸ mul_ne_zero (pow_ne_zero _ ha) hGM, ?_⟩
    rw [e, D.v_mul _ _ (pow_ne_zero _ ha) hGM, vp D ha]
    norm_num
  refine ⟨law, ?_, ?_, ?_⟩
  · intro U W hu hw h
    obtain ⟨hn,hv⟩ := vu D hu hw h
    exact ⟨hn,hv,by have hh := (law U hn).2.2; omega⟩
  · intro A U W V Z a hu hw h hv hz h' e
    obtain ⟨hU,vU⟩ := vu D hu hw h
    obtain ⟨hV,vV⟩ := vu D hv hz h'
    let B := Matrix.diagonal (fun i : Fin r => D.t ^ a i)
    have hB : B.det ≠ 0 := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ D.t_ne_zero)
    have vB : D.v B.det = ∑ i : Fin r, (a i : ℤ) := by
      rw [Matrix.det_diagonal, vprod D _ _ (fun i _ => pow_ne_zero _ D.t_ne_zero)]
      simp [vp D D.t_ne_zero, D.v_t]
    have ee : A.det = U.det * B.det * V.det := by rw [e, Matrix.det_mul, Matrix.det_mul]
    have hA : A.det ≠ 0 := ee.symm ▸ mul_ne_zero (mul_ne_zero hU hB) hV
    refine ⟨hA, ?_⟩
    have va := (law A hA).2.2
    rw [ee, D.v_mul _ _ (mul_ne_zero hU hB) hV, D.v_mul _ _ hU hB, vU, vV, vB] at va
    omega
  · intros
    ring

lemma cint (d : ℕ) (c : F) : isIntMat2 D ⟨c, c*D.t^d, c, c⟩ ↔ isInt D c := by
  constructor
  · exact fun h => h.1
  · intro h
    exact ⟨h,imul D h (itp D d),h,h⟩

lemma oddcase (m : ℕ) (x z : F) (h : x ^ 2 - z ^ 2 * D.t ^ (2*m+1) = 1) :
    x ≠ 0 ∧ D.v x = 0 ∧ (z=0 ∨ -(m:ℤ) ≤ D.v z) := by
  have qv (hz : z ≠ 0) : D.v (z^2 * D.t^(2*m+1)) = 2*D.v z + 2*(m:ℤ)+1 := by
    rw [D.v_mul _ _ (pow_ne_zero _ hz) (pow_ne_zero _ D.t_ne_zero), vp D hz, vp D D.t_ne_zero, D.v_t]
    push_cast
    ring
  have hx : x ≠ 0 := by
    intro e
    have he : z^2 * D.t^(2*m+1) = -1 := by rw [e] at h; linear_combination -h
    have hz : z ≠ 0 := by intro ez; simp [ez] at he
    have hv := qv hz
    rw [he, D.v_neg _ one_ne_zero, vone D] at hv
    omega
  by_cases hz : z=0
  · have he : x^2 = 1 := by simpa [hz] using h
    have hv := vp D hx 2
    rw [he, vone D] at hv
    exact ⟨hx, by omega, Or.inl hz⟩
  let p := x^2
  let q := z^2 * D.t^(2*m+1)
  have hp : p ≠ 0 := pow_ne_zero _ hx
  have hq : q ≠ 0 := mul_ne_zero (pow_ne_zero _ hz) (pow_ne_zero _ D.t_ne_zero)
  have pe : p = 1+q := by dsimp [p,q]; linear_combination h
  have qe : q = p + -1 := by dsimp [p,q]; linear_combination -h
  have he : p + -q = 1 := by dsimp [p,q]; linear_combination h
  have h1 := D.v_add_ge 1 q one_ne_zero hq (pe ▸ hp)
  have h2 := D.v_add_ge p (-1) hp (neg_ne_zero.mpr one_ne_zero) (qe ▸ hq)
  have h3 := D.v_add_ge p (-q) hp (neg_ne_zero.mpr hq) (he.symm ▸ one_ne_zero)
  rw [← pe, vone D] at h1
  rw [← qe, D.v_neg _ one_ne_zero, vone D] at h2
  rw [he, D.v_neg _ hq, vone D] at h3
  have pv : D.v p = 2*D.v x := by simpa [p] using vp D hx 2
  have qvv : D.v q = 2*D.v z + 2*(m:ℤ)+1 := qv hz
  rw [pv,qvv] at h1 h2 h3
  exact ⟨hx, by omega, Or.inr (by omega)⟩

lemma p2 : Part2 := by
  intro F _ D htwo vtwo
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd
    dsimp
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro X
      cases X with
      | mk a b c e =>
        simp only [tr2,mul2,regElem,smul2,mul_zero,zero_mul,mul_one,one_mul,zero_add,add_zero,Mat2.mk.injEq]
        constructor
        · rintro ⟨ht, hbc, had, hea, hcb⟩
          have hzero : a * 2 = 0 := by linear_combination ht - hea
          have ha := (mul_eq_zero.mp hzero).resolve_right htwo
          exact ⟨c,ha,hcb.symm,rfl,hea.trans ha⟩
        · rintro ⟨s,rfl,rfl,rfl,rfl⟩
          simp [mul_comm]
    · intro c
      have he : -det2 (smul2 c (regElem D d)) = c^2 * D.t^d := by
        simp [det2,smul2,regElem]; ring
      rw [he]
      by_cases hc : c=0
      · simp [hc,isInt]
      have hn := mul_ne_zero (pow_ne_zero 2 hc) (pow_ne_zero d D.t_ne_zero)
      simp only [isInt,hn,hc,false_or]
      rw [D.v_mul _ _ (pow_ne_zero _ hc) (pow_ne_zero _ D.t_ne_zero),vp D hc,vp D D.t_ne_zero,D.v_t]
      norm_num
      omega
    · intro c
      simp only [isIntMat2,smul2,regElem,mul_zero,mul_one]
      constructor
      · exact fun h => h.2.2.1
      · intro h
        exact ⟨Or.inl rfl, imul D h (itp D d), h, Or.inl rfl⟩
    · let t := D.t
      have ht : t ≠ 0 := D.t_ne_zero
      have h8 : (8:F) ≠ 0 := by
        have e : (8:F) = 2^3 := by ring
        rw [e]; exact pow_ne_zero _ htwo
      have v8 : D.v (8:F) = 0 := by
        have e : (8:F) = 2^3 := by ring
        rw [e,vp D htwo,vtwo,mul_zero]
      have e1 : sl2Killing (regElem D d) (regElem D d) = 8*t^d := by simp [sl2Killing,tr2,mul2,regElem,t]; ring
      have e2 : sl2Killing (smul2 (t^(d/2))⁻¹ (regElem D d)) (smul2 (t^(d/2))⁻¹ (regElem D d)) = 8*t^d*((t^(d/2))⁻¹)^2 := by
        simp [sl2Killing,tr2,mul2,smul2,regElem,t]; ring
      have hn := mul_ne_zero h8 (pow_ne_zero d ht)
      have hv : D.v (8*t^d) = (d:ℤ) := by rw [D.v_mul _ _ h8 (pow_ne_zero _ ht),v8,vp D ht]; simp [t,D.v_t]
      have hi : (t^(d/2))⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ ht)
      have hv2 : D.v (8*t^d*((t^(d/2))⁻¹)^2) = (d:ℤ)-2*(d/2:ℕ) := by
        rw [D.v_mul _ _ hn (pow_ne_zero _ hi),hv,vp D hi,vi D (pow_ne_zero _ ht),vp D ht]
        simp [t,D.v_t]; ring
      change _ ≠ 0 ∧ _ ≠ 0 ∧ _ = _ ∧ _ = _ ∧ _ = _
      rw [e1,e2,hv,hv2]
      exact ⟨hn,mul_ne_zero hn (pow_ne_zero _ hi),rfl,rfl,by omega⟩
  · intro d g hd
    cases g with
    | mk a b c e =>
      simp only [det2,mul2,regElem,mul_zero,zero_mul,mul_one,one_mul,zero_add,add_zero,Mat2.mk.injEq]
      constructor
      · rintro ⟨hd,hbc,hae,hea,hcb⟩
        refine ⟨a,c,⟨rfl,hcb.symm,rfl,hea⟩,?_⟩
        rw [← hcb,hea] at hd
        linear_combination hd
      · rintro ⟨x,z,⟨rfl,rfl,rfl,rfl⟩,h⟩
        refine ⟨?_,?_,?_,rfl,rfl⟩ <;> first | linear_combination h | ring
  · intro m x z h
    obtain ⟨hx,hvx,hz⟩ := oddcase D m x z h
    refine ⟨hx,hvx,hz,⟨fun h => h.2.2.1,fun h => ?_⟩⟩
    have hxi : isInt D x := Or.inr (by omega)
    exact ⟨hxi,imul D h (itp D _),h,hxi⟩
  · intro m x z h
    dsimp
    let t := D.t^m
    have ht : t ≠ 0 := pow_ne_zero _ D.t_ne_zero
    let l := x+z*t
    have hpow : D.t^(2*m) = t^2 := by rw [Nat.mul_comm,pow_mul]
    rw [hpow] at h
    have hp : l*(x-z*t)=1 := by dsimp [l]; linear_combination h
    have hl : l≠0 := by intro e; simp [e] at hp
    have hi : x-z*t = l⁻¹ := by
      apply (mul_left_cancel₀ hl)
      rw [hp,mul_inv_cancel₀ hl]
    have ex : x = (l+l⁻¹)/2 := by rw [← hi]; dsimp [l]; field_simp; ring
    have ez : z*t = (l-l⁻¹)/2 := by rw [← hi]; dsimp [l]; field_simp; ring
    have ez' : (l-l⁻¹)/(2*t) = z := by
      rw [← hi]; dsimp [l]; field_simp; ring
    refine ⟨hl,hi,ex,ez,?_⟩
    change isIntMat2 D _ ↔ D.v l = 0 ∧ isInt D ((l-l⁻¹)/(2*t))
    rw [ez']
    constructor
    · intro hg
      have hx : isInt D x := hg.1
      have hz : isInt D z := hg.2.2.1
      have ht' := imul D hz (itp D m)
      have v1 : 0 ≤ D.v l := (iadd D hx ht').resolve_left hl
      have hli : isInt D l⁻¹ := by
        rw [← hi,sub_eq_add_neg]
        exact iadd D hx (ineg D ht')
      have v2 := hli.resolve_left (inv_ne_zero hl)
      rw [vi D hl] at v2
      exact ⟨by omega,hz⟩
    · rintro ⟨hv,hz⟩
      have hl' : isInt D l := Or.inr (by omega)
      have hli : isInt D l⁻¹ := Or.inr (by rw [vi D hl,hv,neg_zero])
      have h2i : isInt D (2:F)⁻¹ := Or.inr (by rw [vi D htwo,vtwo,neg_zero])
      have hx : isInt D x := by rw [ex,div_eq_mul_inv]; exact imul D (iadd D hl' hli) h2i
      exact ⟨hx,imul D hz (itp D _),hz,hx⟩

end OMA.P_mo_278369

theorem OMA.solution : type_of% @OMA.S_mo_278369.main := by
  exact ⟨OMA.P_mo_278369.p1, OMA.P_mo_278369.p2⟩

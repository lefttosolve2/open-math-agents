import OMAStatements.S_mo_351392
import Mathlib.Tactic
import Mathlib.RingTheory.LocalRing.Basic


namespace D8Val
open Matrix

variable {R : Type*} [CommRing R]
def companion (t d : R) : Matrix (Fin 2) (Fin 2) R := !![0,-d;1,t]
def cyclic (C : Matrix (Fin 2) (Fin 2) R) (x y : R) : Matrix (Fin 2) (Fin 2) R :=
  !![x,C 0 0*x+C 0 1*y;y,C 1 0*x+C 1 1*y]

lemma cyclic_intertwines (C : Matrix (Fin 2) (Fin 2) R) (x y : R) :
    C*cyclic C x y=cyclic C x y*companion C.trace C.det := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cyclic,companion,Matrix.mul_apply,Fin.sum_univ_two,Matrix.trace,Matrix.det_fin_two] <;> ring

lemma unit_add_nonunit [IsLocalRing R] (a b : R) (ha : IsUnit a) (hb : ¬ IsUnit b) : IsUnit (a+b) := by
  by_contra h
  have hn : -b ∈ nonunits R := by simpa using hb
  have hc := IsLocalRing.nonunits_add h hn
  apply hc
  simpa using ha

lemma cyclic_exists [IsLocalRing R] (C : Matrix (Fin 2) (Fin 2) R)
    (hp : IsUnit (C 1 0) ∨ IsUnit (C 0 1) ∨ IsUnit (C 1 1-C 0 0)) :
    ∃ P : Matrix (Fin 2) (Fin 2) R, IsUnit P.det ∧
      C*P=P*companion C.trace C.det := by
  classical
  by_cases h10 : IsUnit (C 1 0)
  · exact ⟨cyclic C 1 0,by simpa [cyclic,Matrix.det_fin_two] using h10,cyclic_intertwines C 1 0⟩
  by_cases h01 : IsUnit (C 0 1)
  · exact ⟨cyclic C 0 1,by simpa [cyclic,Matrix.det_fin_two] using h01.neg,cyclic_intertwines C 0 1⟩
  have hd : IsUnit (C 1 1-C 0 0) := hp.resolve_left h10 |>.resolve_left h01
  have hn01 : -C 0 1 ∈ nonunits R := by simpa using h01
  have hnu : C 1 0-C 0 1 ∈ nonunits R := by
    simpa only [sub_eq_add_neg] using IsLocalRing.nonunits_add h10 hn01
  have hu := unit_add_nonunit (C 1 1-C 0 0) (C 1 0-C 0 1) hd hnu
  refine ⟨cyclic C 1 1,?_,cyclic_intertwines C 1 1⟩
  convert hu using 1 <;> simp [cyclic,Matrix.det_fin_two] <;> ring

end D8Val
namespace D8Val
open Matrix
abbrev M2 (S : Type*) := Matrix (Fin 2) (Fin 2) S

variable {R S : Type*} [CommRing R] [CommRing S]

def mapped (φ : R →+* S) (P : Matrix.GeneralLinearGroup (Fin 2) R) : M2 S :=
  φ.mapMatrix (P : M2 R)

lemma mapped_inv_mul (φ : R →+* S) (P : Matrix.GeneralLinearGroup (Fin 2) R) :
    mapped φ P⁻¹*mapped φ P=1 := by
  unfold mapped
  rw [← map_mul,Units.inv_mul,map_one]
lemma mapped_mul_inv (φ : R →+* S) (P : Matrix.GeneralLinearGroup (Fin 2) R) :
    mapped φ P*mapped φ P⁻¹=1 := by
  unfold mapped
  rw [← map_mul,Units.mul_inv,map_one]

lemma conjugate_eq (φ : R →+* S) (P : Matrix.GeneralLinearGroup (Fin 2) R)
    (A B : M2 S) (h : A*mapped φ P=mapped φ P*B) :
    B=mapped φ P⁻¹*A*mapped φ P := by
  have hc (X : M2 S) : mapped φ P⁻¹*(mapped φ P*X)=X := by
    rw [← mul_assoc,mapped_inv_mul,one_mul]
  calc
    B=mapped φ P⁻¹*(mapped φ P*B) := (hc B).symm
    _ = mapped φ P⁻¹*(A*mapped φ P) := by rw [h]
    _ = mapped φ P⁻¹*A*mapped φ P := by rw [mul_assoc]

lemma intertwine_symm (φ : R →+* S) (P : Matrix.GeneralLinearGroup (Fin 2) R)
    (A B : M2 S) (h : A*mapped φ P=mapped φ P*B) :
    B*mapped φ P⁻¹=mapped φ P⁻¹*A := by
  rw [conjugate_eq φ P A B h]
  rw [mul_assoc,mapped_mul_inv,mul_one]

def Decomp (φ : R →+* S) (A : M2 S) (a r : S) : Prop :=
  ∃ C : M2 R, A=a • 1+r • φ.mapMatrix C

lemma decomp_transport (φ : R →+* S) (P : Matrix.GeneralLinearGroup (Fin 2) R)
    (A B : M2 S) (h : A*mapped φ P=mapped φ P*B) (a r : S) :
    Decomp φ A a r → Decomp φ B a r := by
  rintro ⟨C,hC⟩
  refine ⟨((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) : M2 R)*C*(P : M2 R),?_⟩
  rw [conjugate_eq φ P A B h,hC]
  simp only [map_mul,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul]
  rw [mapped_inv_mul]
  rfl

lemma trace_eq (φ : R →+* S) (P : Matrix.GeneralLinearGroup (Fin 2) R)
    (A B : M2 S) (h : A*mapped φ P=mapped φ P*B) : A.trace=B.trace := by
  rw [conjugate_eq φ P A B h]
  exact (Matrix.trace_units_conj' (Matrix.GeneralLinearGroup.map φ P) A).symm

lemma det_eq (φ : R →+* S) (P : Matrix.GeneralLinearGroup (Fin 2) R)
    (A B : M2 S) (h : A*mapped φ P=mapped φ P*B) : A.det=B.det := by
  rw [conjugate_eq φ P A B h]
  exact (Matrix.det_units_conj' (Matrix.GeneralLinearGroup.map φ P) A).symm

end D8Val





namespace D8Val
open ValuativeRel OMA.S_mo_351392
open scoped Pointwise

variable {F : Type*} [Field F] [ValuativeRel F]

lemma scale_val (γ : (ValueGroupWithZero F)ˣ) : valuation F (scale γ) = γ :=
  Classical.choose_spec (valuation_surjective (γ : ValueGroupWithZero F))
lemma scale_ne_zero (γ : (ValueGroupWithZero F)ˣ) : scale γ ≠ 0 := by
  intro h
  have hh := scale_val γ
  rw [h,map_zero] at hh
  exact γ.ne_zero hh.symm

lemma integer_unit (a : Integers F) (ha : valuation F (a : F)=1) : IsUnit a := by
  by_contra hn
  have hm : a ∈ IsLocalRing.maximalIdeal (Integers F) := hn
  have hlt := (Valuation.mem_maximalIdeal_iff F (v := valuation F)).mp hm
  rw [ha] at hlt
  exact lt_irrefl _ hlt

lemma map_companion {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (t d : R) :
    φ.mapMatrix (companion t d)=companion (φ t) (φ d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [companion]

lemma normal_lower (γ : (ValueGroupWithZero F)ˣ) (q : ScalarCoset F) (t d : Integers F) :
    normalForm γ q t d 1 0=scale γ := by
  simp [normalForm,OMA.S_mo_351392.companion]
lemma normal_diag (γ : (ValueGroupWithZero F)ˣ) (q : ScalarCoset F) (t d : Integers F) :
    normalForm γ q t d 0 0=scale γ*q.out := by
  simp [normalForm,OMA.S_mo_351392.companion,smul_eq_mul]

lemma normal_decomp (γ : (ValueGroupWithZero F)ˣ) (q : ScalarCoset F) (t d : Integers F) :
    Decomp (Integers F).toSubring.subtype (normalForm γ q t d) (scale γ*q.out) (scale γ) := by
  refine ⟨companion t d,?_⟩
  rw [map_companion]
  change scale γ • (q.out • (1 : M2 F)+companion (t : F) (d : F)) = _
  rw [smul_add,smul_smul]
  rfl

lemma decomp_lower {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (A : M2 S) (a r : S) (h : Decomp φ A a r) : ∃ c : R, A 1 0=r*φ c := by
  rcases h with ⟨C,hC⟩
  refine ⟨C 1 0,?_⟩
  have hh := congrArg (fun M : M2 S => M 1 0) hC
  simpa using hh

lemma lower_val_le (A : M2 F) (a r : F)
    (h : Decomp (Integers F).toSubring.subtype A a r) : valuation F (A 1 0) ≤ valuation F r := by
  obtain ⟨c,hc⟩ := decomp_lower _ A a r h
  have hm : valuation F (c : F) ≤ 1 := c.property
  rw [hc,map_mul]
  calc
    valuation F r*valuation F (c : F) ≤ valuation F r*1 := by gcongr
    _ = valuation F r := mul_one _

lemma normal_trace (γ : (ValueGroupWithZero F)ˣ) (q : ScalarCoset F) (t d : Integers F) :
    (normalForm γ q t d).trace=scale γ*(2*q.out+(t : F)) := by
  simp [normalForm,OMA.S_mo_351392.companion,Matrix.trace,Fin.sum_univ_two,smul_eq_mul]
  ring
lemma normal_det (γ : (ValueGroupWithZero F)ˣ) (q : ScalarCoset F) (t d : Integers F) :
    (normalForm γ q t d).det=(scale γ)^2*(q.out^2+q.out*(t : F)+(d : F)) := by
  simp [normalForm,OMA.S_mo_351392.companion,Matrix.det_fin_two,smul_eq_mul]
  ring

end D8Val

namespace D8Val
open ValuativeRel OMA.S_mo_351392
variable {F : Type*} [Field F] [ValuativeRel F]

lemma normalize_triple (x y z : F) (hxyz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    ∃ (γ : (ValueGroupWithZero F)ˣ) (u v w : Integers F),
      x=scale γ*(u : F) ∧ y=scale γ*(v : F) ∧ z=scale γ*(w : F) ∧
        (IsUnit u ∨ IsUnit v ∨ IsUnit w) := by
  classical
  obtain ⟨μ,hμmem,hmax⟩ := Finset.exists_max_image ({x,y,z} : Finset F) (valuation F) (by simp)
  have hμ : μ ≠ 0 := by
    intro hzero
    have hz (a : F) (ha : a ∈ ({x,y,z} : Finset F)) : a=0 := by
      by_contra hn
      have hp := (valuation F).pos_iff.mpr hn
      have hb := hmax a ha
      rw [hzero,map_zero] at hb
      exact (not_lt_of_ge hb) hp
    rcases hxyz with hx | hy | hz'
    · exact hx (hz x (by simp))
    · exact hy (hz y (by simp))
    · exact hz' (hz z (by simp))
  let γ : (ValueGroupWithZero F)ˣ := Units.mk0 (valuation F μ) ((valuation F).ne_zero_iff.mpr hμ)
  let b := scale γ
  have hbn : b ≠ 0 := scale_ne_zero γ
  have hbval : valuation F b=valuation F μ := by simpa [b,γ] using scale_val γ
  have hint (a : F) (ha : valuation F a ≤ valuation F μ) : a/b ∈ Integers F := by
    change valuation F (a/b) ≤ 1
    rw [Valuation.map_div,div_le_one₀ ((valuation F).pos_iff.mpr hbn),hbval]
    exact ha
  let u : Integers F := ⟨x/b,hint x (hmax x (by simp))⟩
  let v : Integers F := ⟨y/b,hint y (hmax y (by simp))⟩
  let w : Integers F := ⟨z/b,hint z (hmax z (by simp))⟩
  have hunit : valuation F (μ/b)=1 := by
    rw [Valuation.map_div,hbval,div_self ((valuation F).ne_zero_iff.mpr hμ)]
  refine ⟨γ,u,v,w,?_,?_,?_,?_⟩
  · change x=b*(x/b)
    field_simp [hbn] <;> ring
  · change y=b*(y/b)
    field_simp [hbn] <;> ring
  · change z=b*(z/b)
    field_simp [hbn] <;> ring
  · have hm : μ=x ∨ μ=y ∨ μ=z := by simpa using hμmem
    rcases hm with hx | hy | hz
    · exact Or.inl (integer_unit u (by simpa only [u,← hx] using hunit))
    · exact Or.inr (Or.inl (integer_unit v (by simpa only [v,← hy] using hunit)))
    · exact Or.inr (Or.inr (integer_unit w (by simpa only [w,← hz] using hunit)))

lemma out_difference (a : F) : a-(a : ScalarCoset F).out ∈ Integers F := by
  have he : (a : ScalarCoset F)=((a : ScalarCoset F).out : ScalarCoset F) :=
    (Quotient.out_eq' (a : ScalarCoset F)).symm
  exact QuotientAddGroup.eq_iff_sub_mem.mp he

end D8Val

namespace D8Val
open ValuativeRel OMA.S_mo_351392
variable {F : Type*} [Field F] [ValuativeRel F]

lemma nonscalar_rep (A : M2 F) (hn : A 0 1 ≠ 0 ∨ A 1 0 ≠ 0 ∨ A 1 1-A 0 0 ≠ 0) :
    ∃ B : M2 F, IsRepresentative B ∧ IntegralConjugate A B := by
  classical
  obtain ⟨γ,u,v,w,hx,hy,hz,hprim⟩ := normalize_triple (A 0 1) (A 1 0) (A 1 1-A 0 0) hn
  let φ := (Integers F).toSubring.subtype
  let a := A 0 0/scale γ
  let q : ScalarCoset F := (a : ScalarCoset F)
  let k : Integers F := ⟨a-q.out,out_difference a⟩
  let C : M2 (Integers F) := !![k,u;v,k+w]
  have hbn := scale_ne_zero γ
  have hba : scale γ*a=A 0 0 := by
    dsimp [a]
    field_simp [hbn] <;> ring
  have hAform : A=scale γ • (q.out • 1+φ.mapMatrix C) := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [C,k,φ,smul_eq_mul]
      linear_combination -hba
    · simpa [C,φ,smul_eq_mul] using hx
    · simpa [C,φ,smul_eq_mul] using hy
    · simp [C,k,φ,smul_eq_mul]
      linear_combination hz-hba
  have hp : IsUnit (C 1 0) ∨ IsUnit (C 0 1) ∨ IsUnit (C 1 1-C 0 0) := by
    rcases hprim with hu | hv | hw
    · exact Or.inr (Or.inl (by simpa [C] using hu))
    · exact Or.inl (by simpa [C] using hv)
    · exact Or.inr (Or.inr (by simpa [C] using hw))
  obtain ⟨P,hPd,hCP⟩ := cyclic_exists C hp
  let Q := Matrix.GeneralLinearGroup.mk'' P hPd
  have hQ : mapped φ Q=φ.mapMatrix P := rfl
  have hCPf := congrArg φ.mapMatrix hCP
  simp only [map_mul,map_companion] at hCPf
  refine ⟨normalForm γ q C.trace C.det,Or.inr ⟨γ,q,C.trace,C.det,rfl⟩,Q,?_⟩
  change A*mapped φ Q=mapped φ Q*normalForm γ q C.trace C.det
  rw [hQ,hAform]
  change (scale γ • (q.out • 1+φ.mapMatrix C))*φ.mapMatrix P =
    φ.mapMatrix P*(scale γ • (q.out • 1+companion (C.trace : F) (C.det : F)))
  simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul]
  rw [hCPf]
  rfl

end D8Val

namespace D8Val
open ValuativeRel OMA.S_mo_351392
variable {F : Type*} [Field F] [ValuativeRel F]

lemma normal_unique (γ₁ γ₂ : (ValueGroupWithZero F)ˣ) (q₁ q₂ : ScalarCoset F)
    (t₁ d₁ t₂ d₂ : Integers F)
    (h : IntegralConjugate (normalForm γ₁ q₁ t₁ d₁) (normalForm γ₂ q₂ t₂ d₂)) :
    normalForm γ₁ q₁ t₁ d₁=normalForm γ₂ q₂ t₂ d₂ := by
  classical
  let φ := (Integers F).toSubring.subtype
  obtain ⟨P,hP⟩ := h
  change normalForm γ₁ q₁ t₁ d₁*mapped φ P=mapped φ P*normalForm γ₂ q₂ t₂ d₂ at hP
  have h12 := lower_val_le (normalForm γ₂ q₂ t₂ d₂) (scale γ₁*q₁.out) (scale γ₁)
    (decomp_transport φ P _ _ hP _ _ (normal_decomp γ₁ q₁ t₁ d₁))
  have h21 := lower_val_le (normalForm γ₁ q₁ t₁ d₁) (scale γ₂*q₂.out) (scale γ₂)
    (decomp_transport φ P⁻¹ _ _ (intertwine_symm φ P _ _ hP) _ _ (normal_decomp γ₂ q₂ t₂ d₂))
  simp only [normal_lower,scale_val] at h12 h21
  have hγ : γ₁=γ₂ := Units.ext (le_antisymm h21 h12)
  subst γ₂
  obtain ⟨C,hC⟩ := decomp_transport φ P _ _ hP _ _ (normal_decomp γ₁ q₁ t₁ d₁)
  have hh := congrArg (fun M : M2 F => M 0 0) hC
  have h00 : scale γ₁*q₂.out=scale γ₁*q₁.out+scale γ₁*(C 0 0 : F) := by
    simpa [φ,normalForm,OMA.S_mo_351392.companion,smul_eq_mul] using hh
  have ha : q₂.out=q₁.out+(C 0 0 : F) :=
    mul_left_cancel₀ (scale_ne_zero γ₁) (by simpa only [mul_add] using h00)
  have hdif : q₂.out-q₁.out ∈ Integers F := by
    have he : q₂.out-q₁.out=(C 0 0 : F) := by rw [ha]; ring
    rw [he]
    exact (C 0 0).property
  have hout (q : ScalarCoset F) : (q.out : ScalarCoset F)=q := Quotient.out_eq' q
  have hq' : (q₂.out : ScalarCoset F)=(q₁.out : ScalarCoset F) :=
    QuotientAddGroup.eq_iff_sub_mem.mpr hdif
  have hq : q₂=q₁ := by simpa only [hout] using hq'
  subst q₂
  have ht := trace_eq φ P _ _ hP
  rw [normal_trace,normal_trace] at ht
  have htf : (t₁ : F)=(t₂ : F) := add_left_cancel (mul_left_cancel₀ (scale_ne_zero γ₁) ht)
  have htt : t₁=t₂ := Subtype.ext htf
  subst t₂
  have hd := det_eq φ P _ _ hP
  rw [normal_det,normal_det] at hd
  have hdf : (d₁ : F)=(d₂ : F) := add_left_cancel
    (mul_left_cancel₀ (pow_ne_zero 2 (scale_ne_zero γ₁)) hd)
  have hdd : d₁=d₂ := Subtype.ext hdf
  subst d₂
  rfl

end D8Val


namespace D8Val
open ValuativeRel OMA.S_mo_351392
variable {F : Type*} [Field F] [ValuativeRel F]

lemma integral_refl (A : M2 F) : IntegralConjugate A A := by
  refine ⟨1,?_⟩
  change A*mapped (Integers F).toSubring.subtype 1=mapped (Integers F).toSubring.subtype 1*A
  simp [mapped]

lemma integral_symm (A B : M2 F) (h : IntegralConjugate A B) : IntegralConjugate B A := by
  obtain ⟨P,hP⟩ := h
  refine ⟨P⁻¹,?_⟩
  exact intertwine_symm (Integers F).toSubring.subtype P A B hP

lemma integral_trans (A B C : M2 F) (hAB : IntegralConjugate A B) (hBC : IntegralConjugate B C) :
    IntegralConjugate A C := by
  obtain ⟨P,hP⟩ := hAB
  obtain ⟨Q,hQ⟩ := hBC
  let φ := (Integers F).toSubring.subtype
  change A*mapped φ P=mapped φ P*B at hP
  change B*mapped φ Q=mapped φ Q*C at hQ
  refine ⟨P*Q,?_⟩
  change A*mapped φ (P*Q)=mapped φ (P*Q)*C
  have hm : mapped φ (P*Q)=mapped φ P*mapped φ Q := by simp [mapped]
  rw [hm]
  calc
    A*(mapped φ P*mapped φ Q)=(A*mapped φ P)*mapped φ Q := by rw [mul_assoc]
    _ = (mapped φ P*B)*mapped φ Q := by rw [hP]
    _ = mapped φ P*(B*mapped φ Q) := by rw [mul_assoc]
    _ = mapped φ P*(mapped φ Q*C) := by rw [hQ]
    _ = (mapped φ P*mapped φ Q)*C := by rw [mul_assoc]

lemma scalar_conjugate (a : F) (B : M2 F) (h : IntegralConjugate (a • 1) B) : B=a • 1 := by
  obtain ⟨P,hP⟩ := h
  rw [conjugate_eq (Integers F).toSubring.subtype P (a • 1) B hP]
  simp only [mul_smul_comm,smul_mul_assoc,mul_one,mapped_inv_mul]

lemma representative_unique (A B : M2 F) (ha : IsRepresentative A) (hb : IsRepresentative B)
    (h : IntegralConjugate A B) : A=B := by
  rcases ha with ⟨a,rfl⟩ | ⟨γ₁,q₁,t₁,d₁,rfl⟩
  · exact (scalar_conjugate a B h).symm
  · rcases hb with ⟨b,rfl⟩ | ⟨γ₂,q₂,t₂,d₂,rfl⟩
    · exact scalar_conjugate b _ (integral_symm _ _ h)
    · exact normal_unique γ₁ γ₂ q₁ q₂ t₁ d₁ t₂ d₂ h

lemma exists_representative (A : M2 F) : ∃ B : M2 F, IsRepresentative B ∧ IntegralConjugate A B := by
  classical
  by_cases hs : ∃ a : F, A=a • 1
  · exact ⟨A,Or.inl hs,integral_refl A⟩
  apply nonscalar_rep A
  by_contra hn
  push_neg at hn
  apply hs
  refine ⟨A 0 0,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp_all [smul_eq_mul,Matrix.one_apply,sub_eq_zero]

lemma integral_det_eq (A B : M2 F) (h : IntegralConjugate A B) : A.det=B.det := by
  obtain ⟨P,hP⟩ := h
  exact det_eq (Integers F).toSubring.subtype P A B hP

lemma full (A : M2 F) (hA : A.det ≠ 0) :
    ∃! B : M2 F, B.det ≠ 0 ∧ IsRepresentative B ∧ IntegralConjugate A B := by
  obtain ⟨B,hB,hAB⟩ := exists_representative A
  have hd := integral_det_eq A B hAB
  refine ⟨B,⟨by rw [← hd]; exact hA,hB,hAB⟩,?_⟩
  intro C hC
  exact representative_unique C B hC.2.1 hB
    (integral_trans C A B (integral_symm A C hC.2.2) hAB)

end D8Val

theorem OMA.solution : type_of% @OMA.S_mo_351392.main := by
  intro F _ _ _ _ A hA
  exact D8Val.full A hA

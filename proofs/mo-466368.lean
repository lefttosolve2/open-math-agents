import OMAStatements.S_mo_466368
import Mathlib

/-!
# Linear-length dyadic norm lifting

Before the break, agreement of the norms forces successively higher
coordinate congruences. In the two parities, the leading error comes
from different coordinates. At the break the same computation shows
that the one-coordinate sweep covers every possible next digit. Beyond
it the chosen derivative dominates the square term and never vanishes.
For an unramified basis the trace is already a unit.
-/

namespace OMA.S_mo_466368
variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [Finite K] [CharP K 2]

omit [Finite K] in
lemma injSq (x y : K) (h : x^2 = y^2) : x=y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e|e
  · exact e
  · have a : y+y=0 := by rw [← two_mul,show (2:K) = 0 by exact_mod_cast CharP.cast_eq_zero K 2,zero_mul]
    exact e.trans (neg_eq_of_add_eq_zero_left a)

omit [IsDomain R] in
lemma sqrtLift (ρ : R →+* K) (hs : Function.Surjective ρ) (d : K) : ∃ c, (ρ c)^2 = d := by
  have h : Function.Injective (fun x : K => x^2) := fun x y => injSq x y
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective h d
  obtain ⟨c,rfl⟩ := hs x
  exact ⟨c,hx⟩

def digit (ρ : R →+* K) (p : R) (i : ℕ) (x : R) (d : K) :=
  ∃ b, x=p^i*b ∧ ρ b=d

variable {ρ : R →+* K} {p T a : R} {i t : ℕ}

omit [Finite K] [CharP K 2] in
lemma compare (hp : p≠0) (hk : ∀ x, ρ x = 0 ↔ p ∣ x) {x y : R} {b c : K}
    (hx : digit ρ p i x b) (hy : digit ρ p i y c) :
    p^(i+1) ∣ x-y ↔ b=c := by
  obtain ⟨b',rfl,rfl⟩ := hx
  obtain ⟨c',rfl,rfl⟩ := hy
  rw [pow_succ, ← mul_sub,mul_dvd_mul_iff_left (pow_ne_zero _ hp),← hk,map_sub,sub_eq_zero]

omit [Finite K] [CharP K 2] in
lemma test (hp : p≠0) (hk : ∀ x, ρ x = 0 ↔ p ∣ x) {P : R} {w z : R × R} {u d : K}
    (e : digit ρ p i (a - normQ T P w) d)
    (f : digit ρ p i (normQ T P z - normQ T P w) u) :
    good p T P a (i+1) z ↔ u=d := by
  have H := compare hp hk e f
  rw [sub_sub_sub_cancel_right,eq_comm] at H
  exact H

def nearby (p : R) (i : ℕ) (w z : R × R) :=
  ∃ u v : R, z = (w.1 + p^((i+1)/2)*u, w.2+p^(i/2)*v)

def active (i : ℕ) (u v : R) := if i%2=0 then u else v

omit [IsDomain R] [Finite K] [CharP K 2] in
lemma lead (h0 : ρ p=0) (w : R × R) (u v B D : R)
    (hb : 2 = p^((i+1)/2)*B) (hd : T = p^(i/2+1)*D) :
    digit ρ p i (normQ T p (w.1+p^((i+1)/2)*u,w.2+p^(i/2)*v) - normQ T p w)
      ((ρ (active i u v))^2 + (if i%2=0 then ρ B else ρ D)*ρ w.1*ρ (active i u v)) := by
  obtain ⟨x,y⟩ := w
  obtain ⟨k,h|h⟩ := Nat.even_or_odd' i
  · rw [show (i+1)/2=k by omega,show i/2=k by omega] at *
    refine ⟨u^2+B*x*u+p*(v^2+B*y*v+D*x*v+D*y*u+p^k*D*u*v),?_,?_⟩
    · simp only [normQ,hd,pow_succ,h,two_mul k,pow_add]
      linear_combination (p^k*x*u + p^k*p*y*v)*hb
    · simp [active,show i%2=0 by omega,h0]
  · rw [show (i+1)/2=k+1 by omega,show i/2=k by omega] at *
    refine ⟨v^2+D*x*v+p*(u^2+B*x*u+B*y*v+D*y*u+p^k*D*u*v),?_,?_⟩
    · simp only [normQ,hd,pow_succ,h,two_mul k,pow_add]
      linear_combination (p^k*p*x*u + p^k*p*y*v)*hb
    · simp [active,show i%2=1 by omega,h0]

end OMA.S_mo_466368

namespace OMA.S_mo_466368

variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [Finite K] [CharP K 2]
variable {ρ : R →+* K} {p T a : R} {i t : ℕ}

omit [Finite K] in
lemma approxEq (hp : p ≠ 0) (hk : ∀ x, ρ x = 0 ↔ p ∣ x)
    (sc : scale ρ p T t) (hi : i ≤ t) (w z : R × R)
    (h : p^i ∣ normQ T p z - normQ T p w) :
    nearby p i w z := by
  have h0 := (hk p).mpr (dvd_refl _)
  induction i with
  | zero =>
    exact ⟨z.1-w.1,z.2-w.2,by simp⟩
  | succ i ih =>
    obtain ⟨u,v,e⟩ := ih (by omega) (dvd_trans (pow_dvd_pow p (by omega)) h)
    subst z
    obtain ⟨B,D,hb,hd,he⟩ := sc i (by omega)
    have hz : (if i%2=0 then ρ B else ρ D)=0 := by by_contra ne; exact (show i≠t by omega) (he.mp ne)
    have h1 := lead h0 w u v B D hb hd
    have h2 := (compare hp hk h1 (show digit ρ p i 0 0 from ⟨0,by simp,by simp⟩)).mp (by simpa)
    rw [hz,zero_mul,zero_mul,add_zero] at h2
    have dv : p ∣ active i u v := (hk _).mp (sq_eq_zero_iff.mp h2)
    by_cases ev : i%2=0
    · simp [active,ev] at dv
      obtain ⟨r,rfl⟩ := dv
      refine ⟨r,v,?_⟩
      rw [show (i+1+1)/2 = (i+1)/2+1 by omega,show i/2=(i+1)/2 by omega,pow_succ]
      simp [mul_assoc]
    · simp [active,ev] at dv
      obtain ⟨r,rfl⟩ := dv
      refine ⟨u,r,?_⟩
      rw [show (i+1+1)/2 = (i+1)/2 by omega,show (i+1)/2=i/2+1 by omega]
      simp [pow_succ, mul_assoc]

omit [IsDomain R] [Finite K] [CharP K 2] in
lemma later (h0 : ρ p=0) (w : R × R) (c B D : R) (u : ℕ)
    (hb : 2 = p^((t+1)/2)*B) (hd : T = p^(t/2+1)*D) :
    digit ρ p (t+(u+1))
      (normQ T p (adjust p t (t+(u+1)) w c) - normQ T p w)
      ((if t%2=0 then ρ B else ρ D)*ρ w.1*ρ c) := by
  simp only [adjust,min_eq_right (by omega : t ≤ t+(u+1)),Nat.add_sub_cancel_left]
  obtain ⟨x,y⟩ := w
  obtain ⟨k,h|h⟩ := Nat.even_or_odd' t
  · rw [show (t+1)/2=k by omega] at hb
    rw [show t/2=k by omega] at hd ⊢
    simp only [if_pos (show t%2=0 by omega)]
    refine ⟨B*x*c+p*D*y*c+p^(u+1)*c^2,?_,?_⟩
    · simp only [normQ,hd,pow_succ,h,two_mul k,pow_add]
      linear_combination (p^k*p^u*p*x*c)*hb
    · simp [h0,pow_succ]
  · rw [show (t+1)/2=k+1 by omega] at hb
    rw [show t/2=k by omega] at hd ⊢
    simp only [if_neg (show t%2≠0 by omega)]
    refine ⟨D*x*c+p*B*y*c+p^(u+1)*c^2,?_,?_⟩
    · simp only [normQ,hd,pow_succ,h,two_mul k,pow_add]
      linear_combination (p^k*p^u*p*p*y*c)*hb
    · simp [h0,pow_succ]

end OMA.S_mo_466368

namespace OMA.S_mo_466368
variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [Finite K] [CharP K 2]
variable {ρ : R →+* K} {p T a : R} {i t : ℕ}

omit [IsDomain R] [Finite K] [CharP K 2] in
lemma unitCoord (hk : ∀ x, ρ x = 0 ↔ p ∣ x) (ha : ρ a ≠ 0)
    (sc : scale ρ p T t) (hi : 0 < i) {w : R × R} (hw : good p T p a i w) : ρ w.1 ≠ 0 := by
  obtain ⟨_,D,_,he,_⟩ := sc 0 (Nat.zero_le _)
  have h0 := (hk p).mpr (dvd_refl _)
  have hz : ρ (a - normQ T p w) = 0 := (hk _).mpr (dvd_trans (dvd_pow_self _ hi.ne') hw)
  intro e
  simp [normQ,e,h0,he] at hz
  exact ha hz

omit [IsDomain R] [Finite K] [CharP K 2] in
lemma earlyAdjust (h0 : ρ p=0) (hi : i ≤ t) (w : R × R) (c B D : R)
    (hb : 2 = p^((i+1)/2)*B) (hd : T = p^(i/2+1)*D) :
    digit ρ p i (normQ T p (adjust p t i w c) - normQ T p w)
      ((ρ c)^2 + (if i%2=0 then ρ B else ρ D)*ρ w.1*ρ c) := by
  by_cases h : i%2=0
  · simpa [adjust,min_eq_left hi,h,active,show (i+1)/2=i/2 by omega] using
      lead h0 w c 0 B D hb hd
  · simpa [adjust,min_eq_left hi,h,active] using lead h0 w 0 c B D hb hd

lemma ramStep (hp : p≠0) (hs : Function.Surjective ρ)
    (hk : ∀ x, ρ x = 0 ↔ p ∣ x) (ha : ρ a ≠ 0)
    (ht : 0 < t) (sc : scale ρ p T t)
    (i : ℕ) (w : R × R) (hw : good p T p a i w) : stepLaw ρ p T a t i w := by
  have h0 := (hk p).mpr (dvd_refl _)
  obtain ⟨d,hd⟩ := hw
  have e : digit ρ p i (a - normQ T p w) (ρ d) := ⟨d,hd,rfl⟩
  by_cases hi : i ≤ t
  · obtain ⟨B,D,hb,hD,hk'⟩ := sc i hi
    let L := (if i%2=0 then ρ B else ρ D)*ρ w.1
    have eq (c) : good p T p a (i+1) (adjust p t i w c) ↔ 1*(ρ c)^2+L*ρ c=ρ d := by
      rw [one_mul]
      exact test hp hk e (earlyAdjust h0 hi w c B D hb hD)
    have hL : L=0 ↔ i < t := by
      constructor
      · intro h
        by_contra! h'
        have hit : i=t := le_antisymm hi h'
        exact mul_ne_zero (hk'.mpr hit) (unitCoord hk ha sc (by omega : 0 < i)
          (show good p T p a i w from ⟨d,hd⟩)) h
      · intro lt
        have hj : (if i%2=0 then ρ B else ρ D)=0 := by by_contra h; exact lt.ne (hk'.mp h)
        unfold L; rw [hj,zero_mul]
    refine ⟨1,L,ρ d,by simp [hi],hL,eq,⟨?_,?_⟩,?_⟩
    · rintro ⟨z,hz⟩
      have hdv : p^i ∣ normQ T p z - normQ T p w := by
        have h := dvd_sub (show p^i ∣ a-normQ T p w from ⟨d,hd⟩)
          (dvd_trans (pow_dvd_pow p (by omega : i ≤ i+1)) hz)
        rwa [sub_sub_sub_cancel_left] at h
      obtain ⟨u,v,rfl⟩ := approxEq hp hk sc hi w z hdv
      refine ⟨active i u v,?_⟩
      rw [one_mul]
      exact (test hp hk e (lead h0 w u v B D hb hD)).mp hz
    · rintro ⟨c,hc⟩
      exact ⟨_,(eq c).mpr hc⟩
    · intro h
      obtain ⟨c,hc⟩ := sqrtLift ρ hs (ρ d)
      exact ⟨c,by simp [hL.mpr (lt_of_le_of_ne hi h),hc]⟩
  · obtain ⟨B,D,hb,hD,hk'⟩ := sc t le_rfl
    let L := (if t%2=0 then ρ B else ρ D)*ρ w.1
    have nz : L ≠ 0 := mul_ne_zero (hk'.mpr rfl) (unitCoord hk ha sc (by omega : 0 < i)
      (show good p T p a i w from ⟨d,hd⟩))
    have eq (c) : good p T p a (i+1) (adjust p t i w c) ↔ 0*(ρ c)^2+L*ρ c=ρ d := by
      rw [zero_mul,zero_add]
      have h : digit ρ p i (normQ T p (adjust p t i w c) - normQ T p w) (L*ρ c) := by
        obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_lt (lt_of_not_ge hi)
        rw [show i=t+(u+1) by omega]
        exact later h0 w c B D u hb hD
      exact test hp hk e h
    obtain ⟨c,hc⟩ := hs (ρ d/L)
    have h : 0*(ρ c)^2+L*ρ c=ρ d := by rw [zero_mul,zero_add,hc,mul_div_cancel₀ _ nz]
    refine ⟨0,L,ρ d,by simp [hi],by simp [nz,show ¬ i < t by omega],eq,?_,fun _ => ⟨c,h⟩⟩
    exact ⟨fun _ => ⟨c,h⟩,fun _ => ⟨_,(eq c).mpr h⟩⟩

end OMA.S_mo_466368

open OMA.S_mo_466368

theorem OMA.S_mo_466368.digitLaw :
    ∀ (R K : Type) [CommRing R] [IsDomain R] [Field K] [Finite K] [CharP K 2],
    ∀ (ρ : R →+* K) (p T a : R), p ≠ 0 → Function.Surjective ρ →
    (∀ x, ρ x = 0 ↔ p ∣ x) → ρ a ≠ 0 →
    (∀ t : ℕ, 0 < t → scale ρ p T t →
      (∀ (i : ℕ) (w : R × R), good p T p a i w → stepLaw ρ p T a t i w) ∧
      ∀ n : ℕ, (∃ w, good p T p a n w) ∨
        (t < n ∧ ∃ w, good p T p a t w ∧ ∀ z, ¬ good p T p a (t+1) z)) ∧
    (ρ T ≠ 0 → ∀ P : R, (∃ x, ρ x ≠ 0 ∧ good p T P a 1 (x,0)) ∧
      ∀ (i : ℕ), 0 < i → ∀ x y, ρ x ≠ 0 → good p T P a i (x,y) →
        ∃ D : K, (∀ c : R, good p T P a (i+1) (x,y+p^i*c) ↔ ρ c = D) ∧
          ∃ c : R, good p T P a (i+1) (x,y+p^i*c)) := by
  intro R K _ _ _ _ _ ρ p T a hp hs hk ha
  have h0 := (hk p).mpr (dvd_refl _)
  constructor
  · intro t ht sc
    have law := ramStep hp hs hk ha ht sc
    refine ⟨law,?_⟩
    intro n
    induction n with
    | zero => exact Or.inl ⟨(0,0),by simp [good]⟩
    | succ n ih =>
      rcases ih with ⟨w,hw⟩ | ⟨hn,old⟩
      · by_cases hit : ∃ z, good p T p a (n+1) z
        · exact Or.inl hit
        have eq : n=t := by
          by_contra h
          obtain ⟨_,_,_,_,_,_,e,l⟩ := law n w hw
          exact hit (e.mpr (l h))
        subst n
        exact Or.inr ⟨Nat.lt_succ_self _,w,hw,not_exists.mp hit⟩
      · exact Or.inr ⟨by omega,old⟩
  · intro ht P
    constructor
    · obtain ⟨x,hx⟩ := sqrtLift ρ hs (ρ a)
      refine ⟨x,?_,?_⟩
      · intro he
        apply ha
        simpa [he] using hx.symm
      · simp [good,pow_one,← hk,normQ,hx]
    · intro i hi x y hx hw
      obtain ⟨d,hd⟩ := hw
      have de : digit ρ p i (a - normQ T P (x,y)) (ρ d) := ⟨d,hd,rfl⟩
      have ht' := mul_ne_zero ht hx
      let v := ρ d / (ρ T * ρ x)
      have eq (c : R) : good p T P a (i+1) (x,y+p^i*c) ↔ ρ c = v := by
        have d1 : digit ρ p i (normQ T P (x,y+p^i*c)-normQ T P (x,y)) (ρ T*ρ x*ρ c) := by
          refine ⟨T*x*c + 2*P*y*c + P*p^i*c^2,?_,?_⟩
          · simp only [normQ]
            ring
          · have h2 : (2:K)=0 := by exact_mod_cast CharP.cast_eq_zero K 2
            have h20 : ρ 2 = 0 := by rw [map_ofNat, h2]
            simp [h0,h20,hi.ne']
        rw [test hp hk de d1]
        unfold v
        rw [eq_div_iff ht',mul_comm (ρ c)]
      obtain ⟨c,hc⟩ := hs v
      exact ⟨v,eq,c,(eq c).mpr hc⟩

namespace OMA.S_mo_466368
open Polynomial IsLocalRing
variable {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
variable {ρ : R →+* K} {p : R}

lemma unitOf (hp : Irreducible p) (hk : ∀ x, ρ x = 0 ↔ p ∣ x)
    {a : R} (ha : ρ a ≠ 0) : IsUnit a := by
  have an : a ≠ 0 := by rintro rfl; simp at ha
  obtain ⟨n,u,h⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible an hp
  cases n with
  | zero => rw [h,pow_zero,mul_one];exact u.isUnit
  | succ n =>
    exfalso
    apply ha
    rw [hk,h,pow_succ]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

lemma adjustSquare [HenselianLocalRing R] (hp : Irreducible p) (a : R)
    (hd : p ∣ a) : ∃ z : R, (1+2*z)^2 = 1+2^2*a := by
  let f : R[X] := X^2 + (X - C a)
  have mon : f.Monic := by
    apply monic_X_pow_add
    exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt (by simp) ((degree_C_le).trans_lt (by simp)))
  have nn : p ∈ maximalIdeal R := by
    exact (mem_maximalIdeal p).mpr hp.not_isUnit
  have ma : a ∈ maximalIdeal R := (maximalIdeal R).mem_of_dvd hd nn
  have h : f.eval 0 ∈ maximalIdeal R := by simpa [f] using ma
  have u : IsUnit (f.derivative.eval 0) := by simp [f]
  obtain ⟨z,hz,_⟩ := HenselianLocalRing.is_henselian f mon 0 h u
  simp only [Polynomial.IsRoot.def,f,eval_add,eval_pow,eval_X,eval_sub,eval_C] at hz
  exact ⟨z, by linear_combination 4*hz⟩

lemma finalSquare [HenselianLocalRing R] (hp : Irreducible p) {a q : R} {e : ℕ}
    (e0 : 0 < e) (hu : IsUnit a) (he : Associated (2:R) (p^e))
    (h : p^(2*e+1) ∣ a-q) : ∃ z : R, IsUnit z ∧ q = a*z^2 := by
  have d : (2:R)^2*p*a ∣ q-a := by
    rw [hu.mul_right_dvd]
    have d2 : Associated ((2:R)^2) ((p^e)^2) := he.pow_pow
    have d3 := d2.mul_right p
    rw [d3.dvd_iff_dvd_left, ← pow_mul, ← pow_succ, mul_comm e 2]
    exact (dvd_sub_comm).mp h
  obtain ⟨x,hx⟩ := d
  obtain ⟨z,hz⟩ := adjustSquare hp (p*x) (dvd_mul_right _ _)
  refine ⟨1+2*z,?_,?_⟩
  · have two : p ∣ (2:R) := he.dvd_iff_dvd_right.mpr (dvd_pow (dvd_refl p) e0.ne')
    have hh := (mem_maximalIdeal p).mpr hp.not_isUnit
    have h1 : 2*z ∈ maximalIdeal R := (maximalIdeal R).mem_of_dvd (dvd_mul_of_dvd_left two z) hh
    apply notMem_maximalIdeal.mp
    intro bad
    have hf : 1 ∈ maximalIdeal R := by simpa using (maximalIdeal R).sub_mem bad h1
    exact (notMem_maximalIdeal.mpr isUnit_one) hf
  · rw [hz]
    linear_combination hx

end OMA.S_mo_466368

namespace OMA.S_mo_466368
variable {R K : Type} [CommRing R] [IsDomain R] [Field K]
variable {ρ : R →+* K} {p q T : R} {e : ℕ}

lemma coeff {x : R} (h : Associated x (p^e)) :
    ∃ u : R, IsUnit u ∧ x=p^e*u := by
  obtain ⟨u,hu⟩ := h.symm
  exact ⟨u,u.isUnit,hu.symm⟩

lemma atLevel (h0 : ρ p=0) {x : R} (h : Associated x (p^e)) (i : ℕ) (hi : i ≤ e) :
    ∃ c : R, x=p^i*c ∧ (ρ c ≠ 0 ↔ i = e) := by
  obtain ⟨u,hu,hx⟩ := coeff h
  refine ⟨p^(e-i)*u,?_,?_⟩
  · rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hi,hx]
  · have hn := (hu.map ρ).ne_zero
    by_cases ee : i=e
    · simp [ee,hn]
    · simp [map_pow,h0,show e-i≠0 by omega,ee]

lemma ramCase (h0 : ρ q=0) (he : Associated (2:R) (q^e)) (ep : 0 < e)
    (ht : T=0 ∨ ∃ s : ℕ, 0 < s ∧ s ≤ e ∧ Associated T (q^s)) :
    ∃ t : ℕ, 0 < t ∧ t ≤ 2*e ∧ scale ρ q T t := by
  rcases ht with rfl|⟨s,hs,hse,ht⟩
  · refine ⟨2*e,by omega,le_rfl,?_⟩
    intro i hi
    obtain ⟨B,hB,nb⟩ := atLevel h0 he ((i+1)/2) (by omega)
    refine ⟨B,0,hB,(mul_zero _).symm,?_⟩
    split
    · rw [nb]
      omega
    · simp
      omega
  · refine ⟨2*s-1,by omega,by omega,?_⟩
    intro i hi
    obtain ⟨B,hB,nb⟩ := atLevel h0 he ((i+1)/2) (by omega)
    obtain ⟨D,hD,nd⟩ := atLevel h0 ht (i/2+1) (by omega)
    refine ⟨B,D,hB,hD,?_⟩
    split
    · rw [nb]
      omega
    · rw [nd]
      omega

lemma ordOne [IsDiscreteValuationRing R] (hp : Irreducible p) (hk : ∀ x, ρ x = 0 ↔ p ∣ x)
    (hpq : p ∣ q) (hn : ¬ p^2 ∣ q) : Associated p q := by
  obtain ⟨u,rfl⟩ := hpq
  have h : ρ u ≠ 0 := by
    intro h
    apply hn
    rw [pow_two]
    exact mul_dvd_mul (dvd_refl _) ((hk u).mp h)
  exact associated_mul_unit_right p u (unitOf hp hk h)

lemma removeSquare [IsDiscreteValuationRing R] (hp : Irreducible p) {d : R} (hd : d ≠ 0) :
    ∃ g x : R, g ≠ 0 ∧ d=g^2*x ∧ (IsUnit x ∨ Associated p x) := by
  obtain ⟨n,u,hn⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hd hp
  refine ⟨p^(n/2),p^(n%2)*u,pow_ne_zero _ hp.ne_zero,?_,?_⟩
  · rw [← pow_mul,← mul_assoc,← pow_add,show n/2*2+n%2=n by omega,mul_comm,hn]
  · rcases Nat.mod_two_eq_zero_or_one n with h|h
    · left;simpa [h] using u.isUnit
    · right;rw [h,pow_one];exact associated_mul_unit_right p u u.isUnit

end OMA.S_mo_466368

namespace OMA.S_mo_466368
variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [CharP K 2]
variable {ρ : R →+* K} {p d : R} {e : ℕ}

lemma oneMore [Finite K] (hs : Function.Surjective ρ) (hk : ∀ x, ρ x = 0 ↔ p ∣ x)
    (he : Associated (2:R) (p^e)) {j : ℕ} (hj : j < e)
    {u : R} (h : p^(2*j) ∣ d-u^2) :
    ∃ c : R, p^(2*j+1) ∣ d-(u+p^j*c)^2 := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨c,hc⟩ := sqrtLift ρ hs (ρ b)
  obtain ⟨v,hv⟩ := (hk (b-c^2)).mp (by rw [map_sub,map_pow,hc,sub_self])
  obtain ⟨w,hw⟩ := he.dvd_iff_dvd_right.mpr (pow_dvd_pow p hj)
  refine ⟨c,v - w*u*c,?_⟩
  have e1 : 2*p^j = p^(2*j+1)*w := by
    calc
      _ = p^(j+1)*w*p^j := congrArg (fun z => z*p^j) hw
      _ = _ := by rw [mul_right_comm,← pow_add,show j+1+j=2*j+1 by omega]
  rw [show 2*j+1= j*2+1 by omega, pow_succ p (j*2),pow_mul p j 2]
  rw [show 2*j = j*2 by omega,pow_mul] at hb
  rw [show 2*j+1= j*2+1 by omega,pow_succ p (j*2),pow_mul p j 2] at e1
  linear_combination hb + (p^j)^2*hv - u*c*e1

lemma normalizeUnit [IsDiscreteValuationRing R] [Finite K] (hp : Irreducible p)
    (hs : Function.Surjective ρ) (hk : ∀ x, ρ x = 0 ↔ p ∣ x)
    (he : Associated (2:R) (p^e)) (ep : 0 < e) (hd : IsUnit d) :
    ∃ (j : ℕ) (u P : R), j ≤ e ∧ IsUnit u ∧
      d=u^2-(p^j)^2*P ∧ (j=e ∨ j < e ∧ Associated p P) := by
  classical
  let close := fun j : ℕ => ∃ u : R, p^(2*j) ∣ d-u^2
  let j := Nat.findGreatest close e
  have high : j ≤ e := Nat.findGreatest_le _
  have h : close j := Nat.findGreatest_spec (Nat.zero_le e) (show close 0 from ⟨0,by simp⟩)
  have chooseU : ∃ u : R, p^(2*j) ∣ d-u^2 ∧ p ∣ d-u^2 ∧
      (j < e → p^(2*j+1) ∣ d-u^2) := by
    obtain ⟨u,h⟩ := h
    rcases high.eq_or_lt with eq|lt
    · exact ⟨u,h,dvd_trans (dvd_pow (dvd_refl _) (by omega)) h,fun bad => (by omega)⟩
    · obtain ⟨c,hc⟩ := oneMore hs hk he lt h
      exact ⟨u+p^j*c,dvd_trans (pow_dvd_pow _ (by omega)) hc,
        dvd_trans (dvd_pow (dvd_refl _) (by omega)) hc,fun _ => hc⟩
  obtain ⟨u,h1,h2,h3⟩ := chooseU
  have hu : IsUnit u := by
    apply unitOf hp hk
    intro h
    have v := (hk _).mpr h2
    rw [map_sub,map_pow,h,zero_pow (by decide : 2 ≠ 0),sub_zero] at v
    exact (hd.map ρ).ne_zero v
  obtain ⟨P,hP⟩ := (dvd_sub_comm.mp h1)
  have hP' : d = u^2-(p^j)^2*P := by
    rw [mul_comm 2 j,pow_mul] at hP
    exact by linear_combination -hP
  refine ⟨j,u,P,high,hu,hP',?_⟩
  rcases high.eq_or_lt with eq|lt
  · exact Or.inl eq
  right
  refine ⟨lt,ordOne hp hk ?_ ?_⟩
  · have h4 := dvd_sub_comm.mp (h3 lt)
    rw [hP,pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)] at h4
    exact h4
  · intro h4
    have h5 : close (j+1) := by
      refine ⟨u,dvd_sub_comm.mpr ?_⟩
      rw [hP,Nat.mul_add,mul_one,pow_add]
      exact mul_dvd_mul (dvd_refl _) h4
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self j) lt h5
end OMA.S_mo_466368

namespace OMA.S_mo_466368
variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [CharP K 2]
variable {ρ : R →+* K} {p d : R} {e : ℕ}

lemma squareClose (hp : p ≠ 0) (hk : ∀ x, ρ x = 0 ↔ p ∣ x)
    (he : Associated (2:R) (p^e)) (u v : R) (j : ℕ) (hj : j < e)
    (hu : p^(2*j+1) ∣ d-u^2) (hv : p^(2*j+1) ∣ d-v^2) :
    p^(j+1) ∣ u-v := by
  induction j with
  | zero =>
    rw [zero_add,pow_one,← hk,map_sub,sub_eq_zero]
    norm_num at hu hv
    have z := (hk _).mpr (dvd_sub hv hu)
    simp only [map_sub,map_pow,sub_sub_sub_cancel_left,sub_eq_zero] at z
    exact injSq _ _ z
  | succ j ih =>
    obtain ⟨b,hb⟩ := ih (by omega)
      (dvd_trans (pow_dvd_pow _ (by omega)) hu) (dvd_trans (pow_dvd_pow _ (by omega)) hv)
    obtain ⟨c,hc⟩ := he.dvd_iff_dvd_right.mpr (pow_dvd_pow p hj)
    have h1 := dvd_sub hv hu
    rw [sub_sub_sub_cancel_left] at h1
    obtain ⟨x,hx⟩ := h1
    have dv : p ∣ b^2 := by
      refine ⟨x-c*b*v,mul_left_cancel₀ (pow_ne_zero (2*(j+1)) hp) ?_⟩
      have eq : u = v+p^(j+1)*b := by linear_combination hb
      rw [eq,pow_succ p (2*(j+1)),mul_comm 2 (j+1),pow_mul] at hx
      rw [mul_comm 2 (j+1),pow_mul]
      rw [pow_succ p (j+1)] at hc
      linear_combination hx - v*p^(j+1)*b*hc
    have q := (hk _).mpr dv
    have z : p ∣ b := (hk b).mp (by simpa using q)
    rw [hb,pow_succ p (j+1)]
    exact mul_dvd_mul (dvd_refl _) z
lemma uniqueExtension [Finite K] (hp : p ≠ 0) (hs : Function.Surjective ρ)
    (hk : ∀ x, ρ x = 0 ↔ p ∣ x) (he : Associated (2:R) (p^e))
    (u : R) (j : ℕ) (hj : j < e) (hu : p^(2*j) ∣ d-u^2) :
    ∃ c : R, p^(2*j+1) ∣ d-(u+p^j*c)^2 ∧
      (∀ v, p^(2*j+1) ∣ d-v^2 → p^(j+1) ∣ v-(u+p^j*c)) ∧
      ((∃ v, p^(2*j+2) ∣ d-v^2) ↔ p^(2*j+2) ∣ d-(u+p^j*c)^2) := by
  obtain ⟨c,hc⟩ := oneMore hs hk he hj hu
  let a := u+p^j*c
  have h (v : R) (hv : p^(2*j+1) ∣ d-v^2) := squareClose hp hk he v a j hj hv hc
  refine ⟨c,hc,h,?_,fun hd => ⟨a,hd⟩⟩
  rintro ⟨v,hv⟩
  obtain ⟨b,hb⟩ := h v (dvd_trans (pow_dvd_pow _ (by omega)) hv)
  obtain ⟨z,hz⟩ := he.dvd_iff_dvd_right.mpr (pow_dvd_pow p (show j+1 ≤ e from hj))
  have heq : v=a+p^(j+1)*b := by linear_combination hb
  have hm : p^(2*j+2) ∣ v^2-a^2 := by
    refine ⟨z*a*b+b^2,?_⟩
    rw [heq,show 2*j+2=(j+1)*2 by omega,pow_mul]
    linear_combination a*p^(j+1)*b*hz
  exact by simpa [a] using dvd_add hv hm
end OMA.S_mo_466368

namespace OMA.S_mo_466368
variable {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
variable {ρ : R →+* K} {p d : R} {e : ℕ}

lemma build [CharP K 2] [Finite K] (hp : Irreducible p)
    (hs : Function.Surjective ρ) (hk : ∀ x, ρ x = 0 ↔ p ∣ x)
    (he : Associated (2:R) (p^e)) (ep : 0 < e) (hd : d ≠ 0) :
    ∃ (g : R) (j : ℕ) (u T P : R), g ≠ 0 ∧ j ≤ e ∧
      d=g^2*(u^2-(p^j)^2*P) ∧ p^j*T=2*u ∧
      (ρ T ≠ 0 ∨ (Associated p P ∧ ∃ t : ℕ, 0 < t ∧ t ≤ 2*e ∧ scale ρ P T t)) := by
  obtain ⟨g,x,hg,hdx,hx⟩ := removeSquare hp hd
  rcases hx with hu|hu
  · obtain ⟨j,u,P,le,hU,dx,alt⟩ := normalizeUnit hp hs hk he ep hu
    obtain ⟨b,hb,hb2⟩ := coeff he
    let T := p^(e-j)*(b*u)
    have hT : Associated T (p^(e-j)) := associated_mul_unit_left _ _ (hb.mul hU)
    refine ⟨g,j,u,T,P,hg,le,by rw [hdx,dx],?_,?_⟩
    · unfold T
      rw [← mul_assoc,← pow_add,Nat.add_sub_of_le le,hb2,mul_assoc]
    · rcases alt with rfl|⟨hj,aq⟩
      · left
        have nu : IsUnit T := hT.isUnit_iff.mpr (by simp)
        exact (nu.map ρ).ne_zero
      · right
        refine ⟨aq,ramCase ((hk _).mpr aq.dvd) (he.trans aq.pow_pow) ep (Or.inr ?_)⟩
        exact ⟨e-j,by omega,by omega,hT.trans aq.pow_pow⟩
  · have aq : Associated p (-x) := hu.trans (by
      exact associated_of_dvd_dvd (by simp) (by simp))
    refine ⟨g,0,0,0,-x,hg,Nat.zero_le _,?_,by simp,Or.inr ⟨aq,?_⟩⟩
    · simpa using hdx
    · exact ramCase ((hk _).mpr aq.dvd) (he.trans aq.pow_pow) ep (Or.inl rfl)
end OMA.S_mo_466368

namespace OMA.S_mo_466368
variable {R K : Type} [CommRing R] [IsDomain R] [Field K]
variable {ρ : R →+* K} {P T p a : R}

lemma divideCoords (hp : P ≠ 0) (hk : ∀ x, ρ x = 0 ↔ P ∣ x) (ht : P ∣ T)
    (n : ℕ) {x y : R} (h : (P^n)^2 ∣ normQ T P (x,y)) : P^n ∣ x ∧ P^n ∣ y := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    have h2 : P^2 ∣ normQ T P (x,y) :=
      dvd_trans (pow_dvd_pow_of_dvd (dvd_pow (dvd_refl P) (Nat.succ_ne_zero n)) 2) h
    have h0 := (hk P).mpr (dvd_refl _)
    have t0 := (hk T).mpr ht
    have hx : ρ (normQ T P (x,y)) = 0 := (hk _).mpr (dvd_trans (dvd_pow (dvd_refl _) (by decide : 2≠0)) h2)
    simp [normQ,h0,t0] at hx
    obtain ⟨x',rfl⟩ := (hk x).mp hx
    have hy : P ∣ y^2 := by
      obtain ⟨z,hz⟩ := h2
      obtain ⟨w,rfl⟩ := ht
      refine ⟨z-x'^2-w*x'*y, mul_left_cancel₀ hp ?_⟩
      simp only [normQ] at hz
      linear_combination hz
    have yy : ρ y = 0 := by
      have g := (hk _).mpr hy
      simpa using g
    obtain ⟨y',rfl⟩ := (hk _).mp yy
    have e : normQ T P (P*x',P*y') = P^2 * normQ T P (x',y') := by simp only [normQ];ring
    rw [e,pow_succ' P n,mul_pow,mul_dvd_mul_iff_left (pow_ne_zero _ hp)] at h
    obtain ⟨u,v⟩ := ih h
    rw [pow_succ' P n]
    exact ⟨mul_dvd_mul (dvd_refl _) u,mul_dvd_mul (dvd_refl _) v⟩

lemma integralCoords [IsDiscreteValuationRing R] (hp : Irreducible P)
    (hk : ∀ x, ρ x = 0 ↔ P ∣ x) (ht : P ∣ T)
    {x y s : R} (hs : s ≠ 0) {i : ℕ}
    (d : P^i*s^2 ∣ a*s^2 - normQ T P (x,y)) :
    ∃ z : R × R, good P T P a i z := by
  have hQ : s^2 ∣ normQ T P (x,y) := (dvd_sub_right (dvd_mul_left _ _)).mp
    (dvd_trans (dvd_mul_left _ _) d)
  obtain ⟨n,u,he⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hs hp
  have hs1 : Associated s (P^n) := by rw [he];exact associated_unit_mul_left _ _ u.isUnit
  have t : (P^n)^2 ∣ normQ T P (x,y) := hs1.pow_pow.dvd_iff_dvd_left.mp hQ
  obtain ⟨h1,h2⟩ := divideCoords hp.ne_zero hk ht n t
  obtain ⟨x',rfl⟩ := hs1.dvd_iff_dvd_left.mpr h1
  obtain ⟨y',rfl⟩ := hs1.dvd_iff_dvd_left.mpr h2
  refine ⟨(x',y'),?_⟩
  have e : a*s^2 - normQ T P (s*x',s*y') =
      (a - normQ T P (x',y'))*s^2 := by simp only [normQ];ring
  rw [e, mul_dvd_mul_iff_right (pow_ne_zero _ hs)] at d
  exact d
end OMA.S_mo_466368

namespace OMA.S_mo_466368
variable {R K : Type} [CommRing R] [IsDomain R] [Field K]
variable {ρ : R →+* K} {p q a g u T P D B : R} {i j e : ℕ}

lemma rawId (hd : D*B=g^2*(u^2-(p^j)^2*P)) (hT : p^j*T=2*u) (w : R × R) :
    B*(g*(p^j*w.1+u*w.2))^2 - D*(B*w.2)^2 =
      B*(g*p^j)^2 * normQ T P w := by
  unfold normQ
  linear_combination -B*w.2^2*hd - B*g^2*p^j*w.1*w.2*hT

lemma adjustCoord {m : R} (hm : m ≠ 0) (x : R) : ∃ y : R, y ≠ 0 ∧ m ∣ y^2-x^2 := by
  by_cases h : x=0
  · exact ⟨m,hm,by simpa [h] using (dvd_pow (dvd_refl m) (by decide : 2≠0))⟩
  exact ⟨x,h,by simp⟩

lemma downToRaw (hp : p ≠ 0) (hg : g ≠ 0) (hB : B ≠ 0) (hq : Associated p q)
    (hd : D*B=g^2*(u^2-(p^j)^2*P)) (hT : p^j*T=2*u)
    {w : R × R} (hw : good q T P a i w) : original D B a p i true := by
  let s := g*p^j
  have sn : s ≠ 0 := mul_ne_zero hg (pow_ne_zero _ hp)
  let m := p^i*B*s^2
  have mn : m ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp) hB) (pow_ne_zero _ sn)
  obtain ⟨x,hx,dx⟩ := adjustCoord mn (g*(p^j*w.1+u*w.2))
  obtain ⟨y,hy,dy⟩ := adjustCoord mn (B*w.2)
  refine ⟨x,y,s,sn,fun _ => ⟨hx,hy⟩,?_⟩
  have d : p^i ∣ a - normQ T P w := hq.pow_pow.dvd_iff_dvd_left.mpr hw
  have e := mul_dvd_mul_right (mul_dvd_mul_right d B) (s^2)
  have h := dvd_add (dvd_sub e (dvd_mul_of_dvd_right dx B)) (dvd_mul_of_dvd_right dy D)
  convert h using 1
  dsimp [s]
  linear_combination -rawId hd hT w

lemma exactFrom (hp : p ≠ 0) (hg : g ≠ 0)
    (hd : D*B=g^2*(u^2-(p^j)^2*P)) (hT : p^j*T=2*u)
    {w : R × R} {z : R} (hz : IsUnit z) (hw : normQ T P w=a*z^2) :
    isNorm D B a := by
  refine ⟨g*(p^j*w.1+u*w.2),B*w.2,g*p^j*z,
    mul_ne_zero (mul_ne_zero hg (pow_ne_zero _ hp)) hz.ne_zero,?_⟩
  rw [rawId hd hT w,hw]
  ring

lemma returnToBasis [IsDiscreteValuationRing R] (hp : Irreducible p)
    (hk : ∀ x, ρ x = 0 ↔ p ∣ x) (hB : B ≠ 0) (hq : Associated p P)
    (ht : P ∣ T) (hd : D*B=g^2*(u^2-(p^j)^2*P)) (hT : p^j*T=2*u)
    (h : original D B a p i false) : ∃ z, good P T P a i z := by
  obtain ⟨x,y,s,hs,_,h⟩ := h
  have hq0 : Irreducible P := (hq.irreducible_iff).mp hp
  have kk : ∀ x, ρ x = 0 ↔ P ∣ x := fun x => (hk x).trans hq.dvd_iff_dvd_left
  apply integralCoords hq0 kk ht (x:=B*x-g*u*y) (y:=g*p^j*y) (mul_ne_zero hB hs)
  have e : a*(B*s)^2 - normQ T P (B*x-g*u*y,g*p^j*y) =
      B*(a*B*s^2 - (B*x^2-D*y^2)) := by
    simp only [normQ]
    linear_combination -y^2*hd - g*y*(B*x-g*u*y)*hT
  rw [e,← (hq.pow_pow.mul_right ((B*s)^2)).dvd_iff_dvd_left,
    show p^i*(B*s)^2 = B*(p^i*B*s^2) by ring]
  exact mul_dvd_mul (dvd_refl _) h
end OMA.S_mo_466368

open OMA.S_mo_466368

theorem OMA.solution : type_of% @OMA.S_mo_466368.main := by
  intro R K _ _ _ _ _ _ _ ρ p e hp hs hk ep he
  refine ⟨fun _ _ _ hj h => uniqueExtension hp.ne_zero hs hk he _ _ hj h,?_⟩
  intro D B a hn hb ha
  obtain ⟨g,j,u,T,P,hg,hj,hd,hT,alt⟩ := build hp hs hk he ep (mul_ne_zero hn hb)
  have ok (q : R) (aq : Associated p q) (w : R × R) (hw : good q T P a (2*e+1) w) :
      ∃ z, IsUnit z ∧ normQ T P w = a*z^2 :=
    finalSquare hp ep (unitOf hp hk ha) he (aq.pow_pow.dvd_iff_dvd_left.mpr hw)
  have done (q : R) (aq : Associated p q) (sol : ∃ w, good q T P a (2*e+1) w) :
      outcome D B a p q T P e := by
    refine ⟨ok q aq,⟨fun h => ?_,fun _ => sol⟩,Or.inl sol⟩
    obtain ⟨w,hw⟩ := h
    obtain ⟨z,hz,pr⟩ := ok q aq w hw
    exact exactFrom hp.ne_zero hg hd hT hz pr
  rcases alt with unit|⟨aq,t,ht,hbnd,sc⟩
  · obtain ⟨start,step⟩ := (digitLaw R K ρ p T a hp.ne_zero hs hk ha).2 unit P
    refine ⟨g,j,u,T,P,p,hg,hj,Associated.refl _,hd,hT,rawId hd hT,
      Or.inr ⟨unit,start,step⟩,done p (Associated.refl _) ?_⟩
    obtain ⟨x,hx,h⟩ := start
    have reach (m : ℕ) : ∃ y, good p T P a (m+1) (x,y) := by
      induction m with
      | zero => exact ⟨0,h⟩
      | succ n ih =>
        obtain ⟨y,hy⟩ := ih
        obtain ⟨_,_,c,hc⟩ := step _ (Nat.succ_pos n) _ _ hx hy
        exact ⟨_,hc⟩
    obtain ⟨y,hy⟩ := reach (2*e)
    exact ⟨_,hy⟩
  · have pp := (aq.irreducible_iff.mp hp).ne_zero
    have ky : ∀ x, ρ x = 0 ↔ P ∣ x := fun x => (hk x).trans aq.dvd_iff_dvd_left
    obtain ⟨law,all⟩ := (digitLaw R K ρ P T a pp hs ky ha).1 _ ht sc
    refine ⟨g,j,u,T,P,P,hg,hj,aq,hd,hT,rawId hd hT,Or.inl ⟨rfl,t,ht,hbnd,sc,law⟩,?_⟩
    rcases all (2*e+1) with sol|⟨_,w,hw,fail⟩
    · exact done P aq sol
    obtain ⟨_,y,_,hy,_⟩ := sc 0 (Nat.zero_le _)
    have dy : P ∣ T := ⟨y,by simpa using hy⟩
    have bad : ¬ original D B a p (t+1) false := by
      intro h
      obtain ⟨z,hz⟩ := returnToBasis hp hk hb aq dy hd hT h
      exact fail z hz
    refine ⟨ok P aq,⟨?_,?_⟩, Or.inr ⟨t,ht,hbnd,⟨w,hw⟩,
      downToRaw hp.ne_zero hg hb aq hd hT hw,bad,not_exists.mpr fail⟩⟩
    · rintro ⟨z,hz⟩
      exact (fail z (dvd_trans (pow_dvd_pow P (show t+1 ≤ 2*e+1 by omega)) hz)).elim
    · rintro ⟨x,y,s,hn,eq⟩
      exact (bad ⟨x,y,s,hn,by simp,by rw [eq,sub_self];exact dvd_zero _⟩).elim

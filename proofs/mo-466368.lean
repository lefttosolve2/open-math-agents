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

theorem OMA.solution : type_of% @OMA.S_mo_466368.main := by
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

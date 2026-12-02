import OMAReductions.R_oeis_a094405_R2
import Mathlib

/-! An abstract carry trace for the modular sum recurrence. -/
namespace SeidovCarries

structure Trace where
  b : ℕ → ℤ
  c : ℕ → ℤ
  d : ℕ → ℤ
  offset : ℕ
  blo : ∀ n, 0 ≤ b n
  bhi : ∀ n, b n ≤ (n : ℤ)+offset
  clo : ∀ n, 0 ≤ c n
  cd : ∀ n, c n ≤ d n
  dhi : ∀ n, d n ≤ 1
  step : ∀ n, b (n+1) = 2*b n-((n : ℤ)+offset)*d n-2*c n

def Period (d : ℕ → ℤ) (p : ℕ) : Prop := ∃ s, ∀ n ≥ s, d (n+p) = d n

/-- A linearly bounded quantity cannot outrun an expanding affine map. -/
private lemma cap_four (f : ℕ → ℤ) (C : ℤ) (N : ℕ)
    (cap : ∀ n, f n ≤ 2*(n : ℤ)+C) (e : ∀ n ≥ N, 2*f n-4 ≤ f (n+1))
    (s : ℕ) (hs : N ≤ s) : f s ≤ 4 := by
  by_contra! bad
  have m1 := e s hs
  have m2 := e (s+1) (by omega)
  change 2*f (s+1)-4 ≤ f (s+2) at m2
  have run (j : ℕ) : 8+4*(j : ℤ) ≤ f (s+2+j) := by
    induction j with
    | zero => simp only [Nat.cast_zero, mul_zero, add_zero]; omega
    | succ j ih =>
      have := e (s+2+j) (by omega)
      change 8+4*((j : ℤ)+1) ≤ f (s+2+j+1)
      omega
  let j := (2*(s : ℤ)+C).toNat
  have h := run j
  have w := cap (s+2+j)
  have jj : 2*(s : ℤ)+C ≤ j := by dsimp [j]; omega
  push_cast at w
  omega

private def curv (o : Trace) (p n : ℕ) : ℤ :=
  o.b (n+p+p)-2*o.b (n+p)+o.b n

/-- At a zero of a periodic digit word the spatial second difference vanishes. -/
private theorem curvature_zero (o : Trace) {p N : ℕ} (hp : 0 < p)
    (per : ∀ n ≥ N, o.d (n+p) = o.d n) {s : ℕ} (hs : N+1 ≤ s) (zero : o.d s=0) :
    curv o p s = 0 := by
  let w := curv o p
  let z (n : ℕ) := o.c (n+p+p)-2*o.c (n+p)+o.c n
  have zbound (n : ℕ) : -2 ≤ z n ∧ z n ≤ 2 := by
    dsimp [z]
    have a:=o.clo n; have b:=o.clo (n+p); have c:=o.clo (n+p+p)
    have d:=o.cd n; have e:=o.cd (n+p); have f:=o.cd (n+p+p)
    have g:=o.dhi n; have h:=o.dhi (n+p); have i:=o.dhi (n+p+p)
    omega
  have update (n : ℕ) (hn : N ≤ n) : w (n+1)=2*w n-2*z n := by
    dsimp [w,curv,z]
    rw [show n+1+p=n+p+1 by omega, show n+p+1+p=n+p+p+1 by omega,
      o.step (n+p+p), o.step (n+p), o.step n, per (n+p) (by omega), per n hn]
    push_cast
    ring
  have bounds (n : ℕ) : -(2*(n : ℤ)+2*p+2*o.offset) ≤ w n ∧
      w n ≤ 2*(n : ℤ)+2*p+2*o.offset := by
    dsimp [w,curv]
    have a:=o.blo n; have b:=o.blo (n+p); have c:=o.blo (n+p+p)
    have d:=o.bhi n; have e:=o.bhi (n+p); have f:=o.bhi (n+p+p)
    push_cast at e f
    omega
  have small (n : ℕ) (hn : N ≤ n) : -4 ≤ w n ∧ w n ≤ 4 := by
    constructor
    · have aux := cap_four (fun j => -w j) (2*p+2*o.offset) N
        (fun j => by have := (bounds j).1; omega)
        (fun j hj => by have := update j hj; have := (zbound j).1; omega) n hn
      omega
    · exact cap_four w (2*p+2*o.offset) N (fun j => by have := (bounds j).2; omega)
        (fun j hj => by have := update j hj; have := (zbound j).2; omega) n hn
  have zz (n : ℕ) (hn : N ≤ n) (hd : o.d n=0) : z n=0 := by
    have a:=o.cd n; have b:=o.cd (n+p); have c:=o.cd (n+p+p)
    rw [per n hn,hd] at b
    rw [per (n+p) (by omega),per n hn,hd] at c
    have aa:=o.clo n;have bb:=o.clo (n+p);have cc:=o.clo (n+p+p)
    dsimp [z]
    omega
  have w1 := update s (by omega)
  rw [zz s (by omega) zero] at w1
  have zlast := zz (s+p) (by omega) (by rw [per s (by omega), zero])
  have bounded := small (s+1) (by omega)
  have tail := small (s+p+1) (by omega)
  have last := update (s+p) (by omega)
  rw [zlast] at last
  have stuck (sign : ℤ) (hu : sign=1 ∨ sign= -1) (hval : w (s+1)=4*sign) :
      w (s+p)=4*sign := by
    have walk (i : ℕ) (hi : s+1 ≤ i) : w i=4*sign := by
      induction i,hi using Nat.le_induction with
      | base => exact hval
      | succ i hi ih =>
        have h:=update i (by omega)
        have g:=small (i+1) (by omega)
        have b:=zbound i
        rcases hu with rfl | rfl <;> omega
    exact walk (s+p) (by omega)
  have even : ∃ a : ℤ, w s=2*a := by
    have e:= update (s-1) (by omega)
    rw [show s-1+1=s by omega] at e
    exact ⟨w (s-1)-z (s-1),by omega⟩
  obtain ⟨a,ha⟩:=even
  change w s=0
  by_contra fail
  by_cases a>0
  · have h:=stuck 1 (Or.inl rfl) (by omega)
    omega
  · have h:=stuck (-1) (Or.inr rfl) (by omega)
    omega

private lemma slopes (o : Trace) {N p s : ℕ} (hp : 0 < p) (hs : N+1 ≤ s)
    (per : ∀ n ≥ N, o.d (n+p)=o.d n) (zero : o.d s=0) :
    ∃ F : ℕ → ℤ, (∀ j, 0 ≤ F j ∧ F j ≤ p) ∧
      ∀ j, F (j+1)=2*F j-(p : ℤ)*o.d (s+j) := by
  have repeated (n k : ℕ) (hn : N ≤ n) : o.d (n+k*p)=o.d n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, per _ (by omega), ih]
  let D := o.b (s+p)-o.b s
  have increment (k : ℕ) : o.b (s+k*p+p)-o.b (s+k*p)=D := by
    induction k with
    | zero => simp [D]
    | succ k ih =>
      have hw:= curvature_zero o hp per (s := s+k*p) (by omega) (by rw [repeated s k (by omega),zero])
      dsimp [curv] at hw
      rw [Nat.succ_mul, ← Nat.add_assoc]
      omega
  have linear (k : ℕ) : o.b (s+k*p)=o.b s + D*k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, Nat.cast_succ, mul_add, mul_one]
      have := increment k
      omega
  let F : ℕ → ℤ := Nat.rec D (fun j v => 2*v-(p : ℤ)*o.d (s+j))
  have evolution (j : ℕ) : F (j+1)=2*F j-(p : ℤ)*o.d (s+j) := rfl
  have close (j : ℕ) : ∃ C : ℤ, ∀ k : ℕ,
      -C ≤ o.b (s+j+k*p)-F j*k ∧ o.b (s+j+k*p)-F j*k ≤ C := by
    induction j with
    | zero =>
      refine ⟨o.b s,fun k => ?_⟩
      simpa [F,linear] using (show -o.b s ≤ o.b s ∧ o.b s ≤ o.b s by have := o.blo s; omega)
    | succ j ih =>
      obtain ⟨C,close⟩:=ih
      let A : ℤ := ((s : ℤ)+j+o.offset)*o.d (s+j)
      refine ⟨2*C+|A|+2,fun k => ?_⟩
      let n := s+j+k*p
      have hstep:=o.step n
      have deq : o.d n=o.d (s+j) := repeated _ k (by omega)
      have diff : o.b (s+(j+1)+k*p)-F (j+1)*k =
          2*(o.b n-F j*k)-A-2*o.c n := by
        rw [show s+(j+1)+k*p=n+1 by dsimp [n];omega, hstep, deq, evolution]
        dsimp [n,A]
        ring
      rw [diff]
      have prev:=close k
      change -C ≤ o.b n-F j*k ∧ o.b n-F j*k ≤ C at prev
      have c0:=o.clo n; have c1:=o.cd n; have c2:=o.dhi n
      have a0:=neg_abs_le A; have a1:=le_abs_self A
      omega
  refine ⟨F,fun j => ?_,evolution⟩
  obtain ⟨C,h⟩:=close j
  let k := (C+(s : ℤ)+j+o.offset).toNat+1
  have big : C+(s : ℤ)+j+o.offset < k := by dsimp [k];omega
  have cap:=h k
  have b0:=o.blo (s+j+k*p); have b1:=o.bhi (s+j+k*p)
  push_cast at b1
  constructor
  · by_contra! neg
    have w:=mul_le_mul_of_nonneg_right (show F j ≤ -1 by omega) (show 0 ≤ (k : ℤ) by positivity)
    have js : 0 ≤ (s : ℤ)+j+o.offset := by positivity
    linarith [cap.2]
  · by_contra! too
    have w:=mul_le_mul_of_nonneg_right (show (p : ℤ)+1 ≤ F j by omega) (show 0 ≤ (k : ℤ) by positivity)
    linarith [cap.1]

/-- Every eventually periodic digit itinerary is eventually constant. -/
theorem periodic_constant (o : Trace) (ex : ∃ p, 0 < p ∧ Period o.d p) :
    ∃ a : ℤ, ∃ N : ℕ, ∀ n ≥ N, o.d n = a := by
  classical
  by_contra! vary
  let p := Nat.find ex
  obtain ⟨hp,N,per⟩ := (Nat.find_spec ex : 0 < p ∧ Period o.d p)
  change 0 < p at hp
  change ∀ n ≥ N, o.d (n+p)=o.d n at per
  have bit (n : ℕ) : o.d n=0 ∨ o.d n=1 := by
    have := o.clo n; have := o.cd n; have := o.dhi n;omega
  obtain ⟨s,hs,zero⟩:=vary 1 (N+1)
  obtain ⟨F,bounds,ev⟩:=slopes o hp hs per (by rcases bit s with h|h <;> omega)
  have extremes (a : ℤ) (ha : a=0 ∨ a=1) (j : ℕ) (eq : F j=(p : ℤ)*a) :
      o.d (s+j)=a ∧ F (j+1)=(p : ℤ)*a := by
    have low : 0 ≤ F (j+1) := (bounds _).1
    have high : F (j+1) ≤ (p : ℤ) := (bounds _).2
    have pp : 0 < (p : ℤ) := by exact_mod_cast hp
    have w:=ev j
    change F (j+1) = 2*F j-(p : ℤ)*o.d (s+j) at w
    rcases ha with rfl|rfl <;> rcases bit (s+j) with h|h <;> rw [h] at w ⊢ <;>
      simp only [mul_one, mul_zero] at w eq ⊢ <;> constructor <;> first | rfl | trivial | linarith only [w,eq,low,high,pp]
  have inside (j : ℕ) : 0 < F j ∧ F j < p := by
    have no (a : ℤ) (ha : a=0 ∨ a=1) : F j ≠ (p : ℤ)*a := by
      intro bad
      have walk (l : ℕ) (hl : j ≤ l) : F l=(p : ℤ)*a := by
        induction l,hl using Nat.le_induction with
        | base => exact bad
        | succ l hl ih => exact (extremes a ha l ih).2
      obtain ⟨n,hn,hn'⟩:=vary a (s+j)
      have r:= (extremes a ha (n-s) (walk _ (by omega))).1
      rw [show s+(n-s)=n by omega] at r
      exact hn' r
    have n0:=no 0 (Or.inl rfl);have np:=no 1 (Or.inr rfl)
    have := bounds j
    simp only [mul_zero,mul_one] at n0 np
    omega
  let f (i : Fin p) : Fin (p-1) :=
    ⟨(F i-1).toNat,by have := inside i;omega⟩
  obtain ⟨i,j,ne,same⟩:=Fintype.exists_ne_map_eq_of_card_lt f (by simp;omega)
  have eq : F i=F j := by
    have h:=congrArg Fin.val same
    change (F i-1).toNat=(F j-1).toNat at h
    have := inside i;have := inside j;omega
  have determin (i j : ℕ) (same : F i=F j) :
      o.d (s+i)=o.d (s+j) ∧ F (i+1)=F (j+1) := by
    have e:=ev i;have e':=ev j;have h:=inside (i+1);have h':=inside (j+1)
    rcases bit (s+i) with hi|hi <;> rcases bit (s+j) with hj|hj <;>
      rw [hi] at e <;> rw [hj] at e' <;> simp_all <;> omega
  have shorter (i j : ℕ) (lt : i < j) (high : j < p) (same : F i=F j) : False := by
    have walk (l : ℕ) : F (i+l)=F (j+l) := by
      induction l with
      | zero => simpa using same
      | succ l ih => exact (determin _ _ ih).2
    have short : Period o.d (j-i) := by
      refine ⟨s+i,fun n hn => ?_⟩
      have z:=(determin _ _ (walk (n-(s+i)))).1
      rw [show s+(i+(n-(s+i)))=n by omega, show s+(j+(n-(s+i)))=n+(j-i) by omega] at z
      exact z.symm
    have hh : p ≤ j-i := Nat.find_min' ex ⟨by omega,short⟩
    omega
  have notsame : i.val ≠ j.val := fun h => ne (Fin.ext h)
  rcases lt_or_gt_of_ne notsame with h|h
  · exact shorter i j h j.isLt eq
  · exact shorter j i h i.isLt eq.symm

/-- A periodic itinerary eventually has zero centered remainder. -/
theorem periodic_zero (o : Trace) (ex : ∃ p, 0 < p ∧ Period o.d p) :
    ∃ N, ∀ n ≥ N, o.b n=0 := by
  obtain ⟨a,N,tail⟩:= periodic_constant o ex
  have ha:=tail N le_rfl
  have cd:=o.cd N;have cl:=o.clo N;have dh:=o.dhi N
  rcases (show a=0 ∨ a=1 by omega) with rfl|rfl
  · refine ⟨N,fun n hn => ?_⟩
    have small:=cap_four (fun t => o.b t+4) (o.offset+4) N
      (fun t => by have := o.bhi t;omega)
      (fun t ht => by
        have h:=o.step t;rw [tail t ht,mul_zero] at h
        have c:=o.cd t;rw [tail t ht] at c
        have :=o.clo t;omega) n hn
    have :=o.blo n
    omega
  · let f (t : ℕ) : ℤ := (t : ℤ)+o.offset+1-o.b t+4
    have small:=cap_four f (o.offset+5) N
      (fun t => by dsimp [f];have :=o.blo t;omega)
      (fun t ht => by
        have h:=o.step t;rw [tail t ht,mul_one] at h
        dsimp [f];have := o.clo t;omega) N le_rfl
    dsimp [f] at small
    have :=o.bhi N
    omega

end SeidovCarries

namespace SeidovItinerary
open OMA.S_oeis_a094405 SeidovCarries

def prior (m t : ℕ) : ℕ := (step m (t-1)).2
def level (m t : ℕ) : ℕ := prior m t/(t+1)
def residual (m t : ℕ) : ℕ := prior m t%(t+1)

private lemma recurrence (m t : ℕ) (ht : 2 ≤ t) :
    seq m t = prior m t % t ∧ prior m (t+1) = prior m t + seq m t := by
  match t with
  | 0 | 1 => omega
  | t+2 => exact ⟨rfl,rfl⟩

private lemma mass_bound (m i : ℕ) : 2*prior m (i+2) ≤ 2*m+i*(i+1) := by
  induction i with
  | zero => simp [prior,step]
  | succ i ih =>
    have h:=recurrence m (i+2) (by omega)
    have hl:=Nat.mod_lt (prior m (i+2)) (show 0 < i+2 by omega)
    change 2*prior m (i+2+1) ≤ 2*m+(i+1)*(i+1+1)
    rw [h.2,h.1]
    nlinarith

private lemma level_bound (m t : ℕ) (ht : m+2 ≤ t) : 2*level m t ≤ t := by
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show 2 ≤ t by omega)
  have h:=mass_bound m i
  have kl:=Nat.div_mul_le_self (prior m (2+i)) (2+i+1)
  apply Nat.le_of_mul_le_mul_right (c := 2+i+1) _ (by omega)
  change 2*(prior m (2+i)/(2+i+1))*(2+i+1) ≤ (2+i)*(2+i+1)
  rw [show i+2=2+i by omega] at h
  nlinarith

/-- The two binary decisions use the sum before index t. -/
def digits (m t : ℕ) : ℕ × ℕ :=
  if t ≤ level m t + residual m t then (0,1)
  else if t+2 ≤ 2*residual m t then (1,1) else (0,0)

private lemma decode (m t : ℕ) (ht : m+2 ≤ t) :
    (residual m (t+1) : ℤ) = 2*(residual m t : ℤ)-(t : ℤ)*(digits m t).2-2*(digits m t).1 := by
  let l:=level m t
  let b:=residual m t
  have h:=recurrence m t (by omega)
  have cap : 2*l ≤ t := level_bound m t ht
  have rb : b ≤ t := by
    have := Nat.mod_lt (prior m t) (show 0 < t+1 by omega)
    dsimp [b,residual];omega
  have split : prior m t=l*(t+1)+b := by
    dsimp [l,b,level,residual]
    have u:=Nat.mod_add_div (prior m t) (t+1)
    simpa [Nat.mul_comm, Nat.add_comm] using u.symm
  have decomp : prior m t=l*t+(l+b) := by rw [split];ring
  have rem_eq : seq m t=(l+b)%t := by rw [h.1,decomp,Nat.mul_add_mod_self_right]
  change (↑(prior m (t+1)%(t+2)) : ℤ) = _
  by_cases big : t ≤ l+b
  · have less : l+b-t < t := by omega
    have rt : seq m t=l+b-t := by
      rw [rem_eq, Nat.mod_eq_sub_mod big, Nat.mod_eq_of_lt less]
    have expr : prior m (t+1)=l*(t+2)+(2*b-t) := by
      rw [h.2,rt,split]
      simp only [Nat.mul_add,Nat.mul_one,Nat.mul_two]
      omega
    rw [expr,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (show 2*b-t < t+2 by omega)]
    have dig : digits m t=(0,1) := if_pos big
    rw [dig]
    change (↑(2*b-t) : ℤ) = 2*(b : ℤ)-(t : ℤ)*1-2*0
    omega
  · have rt : seq m t=l+b := by rw [rem_eq,Nat.mod_eq_of_lt (by omega)]
    have expr : prior m (t+1)=l*(t+2)+2*b := by rw [h.2,rt,split];ring
    rw [expr,Nat.mul_add_mod_self_right]
    by_cases cross : t+2 ≤ 2*b
    · rw [Nat.mod_eq_sub_mod cross,Nat.mod_eq_of_lt (show 2*b-(t+2) < t+2 by omega)]
      have dig : digits m t=(1,1) := by unfold digits;rw [if_neg big, if_pos cross]
      rw [dig]
      change (↑(2*b-(t+2)) : ℤ) = 2*(b : ℤ)-(t : ℤ)*1-2*1
      omega
    · rw [Nat.mod_eq_of_lt (show 2*b < t+2 by omega)]
      have dig : digits m t=(0,0) := by unfold digits;rw [if_neg big, if_neg cross]
      rw [dig]
      change (↑(2*b) : ℤ) = 2*(b : ℤ)-(t : ℤ)*0-2*0
      omega

def trace (m : ℕ) : Trace where
  offset := m+2
  b n := residual m (n+(m+2))
  c n := (digits m (n+(m+2))).1
  d n := (digits m (n+(m+2))).2
  blo n := by positivity
  bhi n := by
    have := Nat.mod_lt (prior m (n+(m+2))) (show 0 < (n+(m+2))+1 by omega)
    change (↑(residual m (n+(m+2))) : ℤ) ≤ (n : ℤ)+↑(m+2)
    unfold residual
    omega
  clo n := by positivity
  cd n := by unfold digits;split <;> first | split <;> decide | decide
  dhi n := by unfold digits;split <;> first | split <;> decide | decide
  step n := by
    have h:= decode m (n+(m+2)) (by omega)
    rw [show n+(m+2)+1=n+1+(m+2) by omega,Nat.cast_add n (m+2)] at h
    exact h

/-- A zero residual gives the required fixed line at an index where k < t. -/
theorem hit_of_periodic (m : ℕ) (ex : ∃ p, 0 < p ∧ Period (trace m).d p) :
    ∃ t ≥ 2, ∃ k < t, (step m (t-1)).2 = k*(t+1) := by
  obtain ⟨N,z⟩ := periodic_zero _ ex
  let t := N+(m+2)
  have ht : m+2 ≤ t := by dsimp [t]; omega
  have bound := level_bound m t ht
  have zk := z N le_rfl
  change (↑(residual m t) : ℤ) = 0 at zk
  have zero : prior m t % (t+1) = 0 := by exact_mod_cast zk
  have div := Nat.mod_add_div (prior m t) (t+1)
  rw [zero, zero_add, Nat.mul_comm] at div
  exact ⟨t, by omega, level m t, by omega, div.symm⟩

end SeidovItinerary

theorem OMA.solution : OMA.R_oeis_a094405_R2.H1 := by
  exact fun m => SeidovItinerary.hit_of_periodic m

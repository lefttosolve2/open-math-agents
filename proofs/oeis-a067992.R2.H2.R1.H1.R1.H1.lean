import OMAReductions.R_oeis_a067992_R2_H2_R1_H1_R1

-- Step oeis-a067992.R2.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a067992.R2.H2.R1.H1.R1
-- Credit: @dysfunctionalsapien
-- H1 := ∀ u v : ℕ, 2 ≤ u → u < v → v ≤ 6 * u → Nat.Coprime u v →     2 * cnt u v + 2 * cnt (5 * u) v ≤ cnt (5 * u) (5 * v)

open Finset
namespace CountFive

/- Count positive integers up to x avoiding the primes of u. Adjoining a
new prime p subtracts exactly the count at x/p. The same subtraction
therefore works for the linear combination E below. Bound tracks the
error after centering E at the expected density, with an extra offset
at u = 1 that cancels on the first subtraction. Each new prime doubles
the error budget r and multiplies the density numerator h by p-1. -/

def C (a x : ℕ) : ℕ := ((Icc 1 x).filter (Nat.Coprime a)).card

lemma repeated {p u : ℕ} (_hp : p.Prime) (hd : p ∣ u) (x : ℕ) :
    C (p*u) x = C u x := by
  unfold C
  congr 1
  ext i
  simp only [mem_filter, Nat.coprime_mul_iff_left]
  exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,h.2.of_dvd_left hd,h.2⟩⟩

lemma fresh {p u : ℕ} (hp : p.Prime) (hd : ¬ p ∣ u) (x : ℕ) :
    C (p*u) x + C u (x/p) = C u x := by
  let S := (Icc 1 x).filter (Nat.Coprime u)
  have h₁ : C (p*u) x = (S.filter (fun i => ¬ p ∣ i)).card := by
    unfold C
    congr 1
    ext i
    simp only [S, mem_filter, Nat.coprime_mul_iff_left, hp.coprime_iff_not_dvd]
    tauto
  have h₂ : C u (x/p) = (S.filter (fun i => p ∣ i)).card := by
    apply card_bij (fun i _ => i*p)
    · intro i hi
      obtain ⟨hi,hc⟩ := mem_filter.mp hi
      obtain ⟨hl,hr⟩ := mem_Icc.mp hi
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
        ⟨Nat.mul_pos hl hp.pos,(Nat.le_div_iff_mul_le hp.pos).mp hr⟩,
        hc.mul_right (hp.coprime_iff_not_dvd.mpr hd).symm⟩, dvd_mul_left p i⟩
    · intro i _ j _ hij
      exact Nat.eq_of_mul_eq_mul_right hp.pos hij
    · intro j hj
      obtain ⟨hj,hdj⟩ := mem_filter.mp hj
      obtain ⟨hj,hc⟩ := mem_filter.mp hj
      obtain ⟨hl,hr⟩ := mem_Icc.mp hj
      obtain ⟨i,rfl⟩ := hdj
      refine ⟨i,mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,hc.of_dvd_right (dvd_mul_left i p)⟩,mul_comm _ _⟩
      · by_contra! h
        have : i = 0 := by omega
        simp [this] at hl
      · rw [Nat.le_div_iff_mul_le hp.pos, mul_comm]
        exact hr
  rw [h₁,h₂,add_comm]
  exact card_filter_add_card_filter_not (fun i => p ∣ i)

-- x = 5v - 1. The two formulas distinguish whether 5 already divides u.
def E (u x m : ℕ) (b : Bool) : ℤ :=
  if b then (C u (x/m) : ℤ) - 4 * C u (x/5/m)
  else (C u (x/m) : ℤ) - 5 * C u (x/5/m) + 2 * C u (x/25/m)

def scale (b : Bool) : ℤ := if b then 5 else 2

def Bound (u h r : ℕ) : Prop :=
  ∀ (x m : ℕ), 0 < m → ∀ b : Bool,
    |(m:ℤ)*u*(25*E u x m b - (if u = 1 then 25 else 0)) -
      scale b*x*h| ≤ 75*m*u*r

lemma base : Bound 1 1 1 := by
  intro x m hm b
  have hc (n : ℕ) : C 1 n = n := by simp [C, Nat.card_Icc]
  have h5 : x/5/m = x/m/5 := by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  have h25 : x/25/m = x/m/25 := by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  have h₁ : (m:ℤ)*(x/m : ℕ) ≤ x := by exact_mod_cast Nat.mul_div_le x m
  have h₂ : (x:ℤ) < (m:ℤ)*((x/m : ℕ)+1 : ℤ) := by
    exact_mod_cast Nat.lt_mul_div_succ x hm
  have H : -40 ≤ 25*E 1 x m b - scale b * (x/m : ℕ) ∧
      25*E 1 x m b - scale b * (x/m : ℕ) ≤ 100 := by
    cases b <;> simp only [E,scale,hc,h5,h25, Bool.false_eq_true, if_false, if_true] <;> omega
  have hl := mul_le_mul_of_nonneg_left H.1 (Int.natCast_nonneg m)
  have hu := mul_le_mul_of_nonneg_left H.2 (Int.natCast_nonneg m)
  simp only [if_true, Nat.cast_one, mul_one]
  rw [abs_le]
  cases b <;> simp only [scale, Bool.false_eq_true, if_false, if_true] at hl hu ⊢ <;> constructor <;> linarith

lemma oldBound {p u h r : ℕ} (hp : p.Prime) (hd : p ∣ u)
    (hu : 1 < u) (H : Bound u h r) : Bound (p*u) (p*h) r := by
  intro x m hm b
  have hpu : p*u ≠ 1 := by nlinarith [hp.two_le]
  have eq : E (p*u) x m b = E u x m b := by simp only [E,repeated hp hd]
  have h₀ := H x m hm b
  rw [if_neg (by omega : u ≠ 1)] at h₀
  rw [if_neg hpu, eq, Nat.cast_mul, Nat.cast_mul]
  rw [abs_le] at h₀ ⊢
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₀.1 (Int.natCast_nonneg p)]
  · linarith only [mul_le_mul_of_nonneg_left h₀.2 (Int.natCast_nonneg p)]

lemma newBound {p u h r : ℕ} (hp : p.Prime) (hd : ¬ p ∣ u)
    (hu : 0 < u) (H : Bound u h r) : Bound (p*u) ((p-1)*h) (2*r) := by
  intro x m hm b
  have hpu : p*u ≠ 1 := by nlinarith [hp.two_le]
  have eq : E (p*u) x m b = E u x m b - E u x (m*p) b := by
    have aux (y : ℕ) : (C (p*u) (y/m) : ℤ) = C u (y/m) - (C u (y/(m*p)) : ℤ) := by
      rw [← Nat.div_div_eq_div_mul]
      have := fresh hp hd (y/m)
      omega
    cases b <;> simp only [E, aux, Bool.false_eq_true, if_false, if_true] <;> ring
  have h₀ := H x m hm b
  have h₁ := H x (m*p) (Nat.mul_pos hm hp.pos) b
  rw [if_neg hpu, eq]
  push_cast [Nat.cast_sub hp.one_le]
  rw [Nat.cast_mul, abs_le] at h₁
  rw [abs_le] at h₀ ⊢
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₀.1 (Int.natCast_nonneg p),h₁.2]
  · linarith only [mul_le_mul_of_nonneg_left h₀.2 (Int.natCast_nonneg p),h₁.1]

-- Exact exceptional triples (modulus, totient, number of squarefree divisors).
def small : List (ℕ × ℕ × ℕ) :=
  [(1,1,1),
   (2,1,2),
   (3,2,2),
   (4,2,2),
   (5,4,2),
   (6,2,4),
   (7,6,2),
   (8,4,2),
   (9,6,2),
   (10,4,4),
   (11,10,2),
   (12,4,4),
   (13,12,2),
   (14,6,4),
   (15,8,4),
   (16,8,2),
   (17,16,2),
   (18,6,4),
   (19,18,2),
   (20,8,4),
   (21,12,4),
   (22,10,4),
   (23,22,2),
   (24,8,4),
   (26,12,4),
   (27,18,2),
   (28,12,4),
   (29,28,2),
   (30,8,8),
   (33,20,4),
   (34,16,4),
   (36,12,4),
   (38,18,4),
   (39,24,4),
   (42,12,8),
   (44,20,4),
   (46,22,4),
   (48,16,4),
   (51,32,4),
   (52,24,4),
   (54,18,4),
   (56,24,4),
   (57,36,4),
   (58,28,4),
   (60,16,8),
   (63,36,4),
   (66,20,8),
   (69,44,4),
   (72,24,4),
   (78,24,8),
   (84,24,8),
   (87,56,4),
   (102,32,8),
   (114,36,8),
   (126,36,8),
   (132,40,8),
   (138,44,8),
   (156,48,8),
   (168,48,8),
   (174,56,8)]

def wt (u : ℕ) := if 2 ∣ u then 1 else 2
def coeff (u : ℕ) := if 5 ∣ u then 5 else 2
def ok (u h r : ℕ) : Bool :=
  decide (15*r*wt u ≤ coeff u * h) || decide ((u,h,r) ∈ small)

def stepOK (u h r p : ℕ) : Bool :=
  if p ∣ u then ok (p*u) (p*h) r else ok (p*u) ((p-1)*h) (2*r)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma cert : (small.all fun t =>
    decide (t.2.2 * wt t.1 ≤ 2 * t.2.1) &&
    (([2,3,5,7,11,13,17,19,23,29,31] : List ℕ).all fun p =>
      stepOK t.1 t.2.1 t.2.2 p)) = true := by decide +kernel

lemma propagate {u h r p : ℕ} (hp : p.Prime) (ho : ok u h r = true) :
    stepOK u h r p = true := by
  have hc : coeff u ≤ coeff (p*u) := by
    unfold coeff
    split
    · next hd => rw [if_pos (dvd_mul_of_dvd_right hd p)]
    · split <;> decide
  have hw : wt (p*u) ≤ wt u := by
    unfold wt
    by_cases hd : 2 ∣ u
    · rw [if_pos hd, if_pos (dvd_mul_of_dvd_right hd p)]
    · rw [if_neg hd]; split <;> decide
  simp only [ok, Bool.or_eq_true, decide_eq_true_eq] at ho
  by_cases hs : (u,h,r) ∈ small ∧ p < 32
  · have hh := Bool.and_eq_true_iff.mp (List.all_eq_true.mp cert _ hs.1)
    have hp' := hs.2
    have hmem : p ∈ ([2,3,5,7,11,13,17,19,23,29,31] : List ℕ) := by
      interval_cases p <;> first | decide | norm_num at hp
    exact List.all_eq_true.mp hh.2 p hmem
  have hl : 15*r*wt u ≤ coeff u * h ∨ (32 ≤ p ∧ r * wt u ≤ 2 * h) := by
    rcases ho with h | h
    · exact Or.inl h
    have hh := Bool.and_eq_true_iff.mp (List.all_eq_true.mp cert _ h)
    exact Or.inr ⟨Nat.le_of_not_gt (fun hh => hs ⟨h,hh⟩), of_decide_eq_true hh.1⟩
  have hpp := hp.two_le
  have hbig : 32 ≤ p → r * wt u ≤ 2 * h →
      15*(2*r)*wt (p*u) ≤ coeff (p*u)*((p-1)*h) := by
    intro h₁ h₂
    have he : 2 ≤ coeff (p*u) := by unfold coeff; split <;> decide
    have ha := Nat.mul_le_mul he (Nat.mul_le_mul_right h (show 30 ≤ p-1 by omega))
    nlinarith only [ha,h₂,Nat.mul_le_mul_left r hw]
  unfold stepOK
  split
  · next hd =>
    simp only [ok, Bool.or_eq_true, decide_eq_true_eq]
    left
    rcases hl with h₀ | ⟨h₁,h₂⟩
    · have ha := Nat.mul_le_mul hc (show h ≤ p*h by nlinarith)
      nlinarith only [ha,h₀,Nat.mul_le_mul_left r hw]
    · exact le_trans (by nlinarith : 15*r*wt (p*u) ≤ 15*(2*r)*wt (p*u))
        ((hbig h₁ h₂).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right h (Nat.sub_le p 1))))
  · next hd =>
    simp only [ok, Bool.or_eq_true, decide_eq_true_eq]
    left
    rcases hl with h₀ | ⟨h₁,h₂⟩
    · by_cases he : p = 2
      · subst p
        have he' : wt (2*u) = 1 := if_pos (dvd_mul_right _ _)
        have he'' : wt u = 2 := if_neg hd
        rw [he''] at h₀
        rw [he']
        norm_num
        nlinarith only [h₀, Nat.mul_le_mul_right h hc]
      · have ha := Nat.mul_le_mul hc (Nat.mul_le_mul_right h (show 2 ≤ p-1 by omega))
        nlinarith only [ha,h₀,Nat.mul_le_mul_left r hw]
    · exact hbig h₁ h₂

lemma classify (u : ℕ) (hu : 0 < u) : ∃ h r, Bound u h r ∧ ok u h r = true := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    by_cases h₁ : u = 1
    · subst u
      exact ⟨1,1,base,by decide⟩
    obtain ⟨p,hp,m,rfl⟩ := Nat.exists_prime_and_dvd h₁
    have hm : 0 < m := Nat.pos_of_mul_pos_left hu
    have lt : m < p*m := by nlinarith [hp.two_le]
    obtain ⟨h,r,H,hc⟩ := ih m lt hm
    have hh := propagate hp hc
    unfold stepOK at hh
    split at hh
    · next hd =>
      exact ⟨_,_,oldBound hp hd (lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd hm hd)) H,hh⟩
    · next hd => exact ⟨_,_,newBound hp hd hm H,hh⟩

def cnt (a n : ℕ) := ((range n).filter (Nat.Coprime a)).card

def tick (a n c : ℕ) := c + (if Nat.gcd a n = 1 then 1 else 0)

lemma tick_eq (a n : ℕ) : tick a n (cnt a n) = cnt a (n+1) := by
  unfold tick cnt
  rw [range_add_one, filter_insert]
  split
  · next h =>
    rw [card_insert_of_notMem (by simp)]
  · simp

def five (a n c : ℕ) :=
  tick a (n+4) (tick a (n+3) (tick a (n+2) (tick a (n+1) (tick a n c))))

lemma five_eq (a n : ℕ) : five a n (cnt a n) = cnt a (n+5) := by
  simp only [five,tick_eq]

-- Advance the three counts together so each prefix is computed once.
def scan (u : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | k+1, v, a, b, c =>
    (decide (v ≤ u) || decide (2*a+2*b ≤ c)) &&
    scan u k (v+1) (tick u v a) (tick (5*u) v b) (five (5*u) (5*v) c)

lemma scan_ok (u k v : ℕ)
    (hs : scan u k v (cnt u v) (cnt (5*u) v) (cnt (5*u) (5*v)) = true)
    (w : ℕ) (hl : v ≤ w) (hr : w < v+k) (hw : u < w) :
    2*cnt u w + 2*cnt (5*u) w ≤ cnt (5*u) (5*w) := by
  induction k generalizing v with
  | zero => omega
  | succ k ih =>
    rw [scan, Bool.and_eq_true, tick_eq, tick_eq, five_eq, ← Nat.mul_succ] at hs
    rcases eq_or_lt_of_le hl with rfl | h
    · have hc := hs.1
      simp only [Bool.or_eq_true,decide_eq_true_eq] at hc
      omega
    exact ih (v+1) hs.2 (by omega) (by omega)


set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma checked : (small.all fun t =>
    decide (t.1 = 1) || scan t.1 (6*t.1+1) 0 0 0 0) = true := by
  decide +kernel

lemma short (u v h r : ℕ) (hu : 1 < u) (hv : u < v) (hm : v ≤ 6*u)
    (hs : (u,h,r) ∈ small) :
    2*cnt u v + 2*cnt (5*u) v ≤ cnt (5*u) (5*v) := by
  have hc : (decide (u = 1) || scan u (6*u+1) 0 0 0 0) = true :=
    List.all_eq_true.mp checked _ hs
  rw [Bool.or_eq_true,decide_eq_true_eq] at hc
  have hz (a : ℕ) : cnt a 0 = 0 := by simp [cnt]
  apply scan_ok u (6*u+1) 0 _ v (by omega) (by omega) hv
  simpa only [mul_zero,hz] using hc.resolve_left (by omega)

lemma cnt_eq {u v : ℕ} (hu : 1 < u) (hv : 0 < v) :
    cnt u v = C u (v-1) := by
  unfold cnt C
  congr 1
  ext i
  by_cases hi : i = 0
  · subst i
    simp [show u ≠ 1 by omega]
  · simp only [mem_filter,mem_range,mem_Icc]
    omega

lemma link (u v : ℕ) (hu : 1 < u) (hv : 0 < v) :
    E u (5*v-1) 1 (decide (5 ∣ u)) =
      (cnt (5*u) (5*v) : ℤ) - 2*cnt u v - 2*cnt (5*u) v := by
  have hu' : 1 < 5*u := by omega
  rw [cnt_eq hu' (by omega),cnt_eq hu hv,cnt_eq hu' hv]
  have h₁ : (5*v-1)/5 = v-1 := by omega
  have h₂ : (5*v-1)/25 = (v-1)/5 := by omega
  have hp : Nat.Prime 5 := by decide
  by_cases hd : 5 ∣ u
  · simp only [E,decide_eq_true hd,if_true,Nat.div_one,h₁,repeated hp hd]
    ring
  · have ha := fresh hp hd (5*v-1)
    have hb := fresh hp hd (v-1)
    rw [h₁] at ha
    simp only [E,decide_eq_false hd,Bool.false_eq_true,if_false,Nat.div_one,h₁,h₂]
    omega

lemma enough (u v h r : ℕ) (hu : 1 < u) (hv : u < v)
    (H : Bound u h r) (hl : 15*r*wt u ≤ coeff u*h) :
    2*cnt u v + 2*cnt (5*u) v ≤ cnt (5*u) (5*v) := by
  have hw : 1 ≤ wt u := by unfold wt; split <;> decide
  have hl' : 15*r ≤ coeff u*h := le_trans (by nlinarith) hl
  have hscale : scale (decide (5 ∣ u)) = (coeff u : ℤ) := by
    by_cases hd : 5 ∣ u <;> simp [scale,coeff,hd]
  have he := (abs_le.mp (H (5*v-1) 1 (by decide) (decide (5 ∣ u)))).1
  rw [hscale, if_neg (by omega : u ≠ 1), link u v hu (by omega)] at he
  have hprod : 5*u*(15*r) ≤ (5*v-1)*(coeff u*h) :=
    Nat.mul_le_mul (by omega) hl'
  have hh : (5:ℤ)*u*(15*r) ≤ ((5*v-1:ℕ):ℤ)*(coeff u*h : ℤ) := by exact_mod_cast hprod
  by_contra! hbad
  have hh' : (cnt (5*u) (5*v) : ℤ) < 2*cnt u v + 2*cnt (5*u) v := by exact_mod_cast hbad
  have hu' : (0:ℤ) < u := by omega
  simp only [Nat.cast_one,one_mul,mul_one,sub_zero] at he
  linarith only [he,hh,mul_lt_mul_of_pos_left hh' hu']

end CountFive

open CountFive

theorem OMA.solution : OMA.R_oeis_a067992_R2_H2_R1_H1_R1.H1 := by
  intro u v hu hv hm _
  obtain ⟨h,r,H,hc⟩ := classify u (by omega)
  simp only [ok,Bool.or_eq_true,decide_eq_true_eq] at hc
  rcases hc with hbig | hsmall
  · exact enough u v h r hu hv H hbig
  · exact short u v h r hu hv hm hsmall


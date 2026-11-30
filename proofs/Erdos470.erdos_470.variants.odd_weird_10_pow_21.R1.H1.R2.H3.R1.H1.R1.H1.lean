import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1

/-!
An odd primitive abundant integer in this case has six distinct prime factors
beginning with 3 and 5, where 3 divides it exactly once. Abundance restricts the next two primes to a short
list. For each possible support a checked seed fills an interval of sums of
proper divisors. Increasing prime exponents and adjoining the remaining two
prime powers preserves this interval. The final arithmetic check ensures
that the interval contains the integer itself.
-/

open ArithmeticFunction
namespace OMA.WeirdSeven

def factValue : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,e) :: t => p^e * factValue t

def geom (p : ℕ) (e : ℕ) : ℕ := ∑ i ∈ Finset.range (e+1), p^i

def factSigma : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,e) :: t => geom p e * factSigma t

def factValid : List (ℕ × ℕ) → Bool
  | [] => true
  | (p,_) :: t => decide p.Prime && decide (p.Coprime (factValue t)) && factValid t

theorem sigmaFact (fs : List (ℕ × ℕ)) (h : factValid fs = true) :
    sigma 1 (factValue fs) = factSigma fs := by
  induction fs with
  | nil => simp [factValue, factSigma]
  | cons pe t ih =>
    obtain ⟨p,e⟩ := pe
    simp only [factValid, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [factValue, factSigma, isMultiplicative_sigma.map_mul_of_coprime (h.1.2.pow_left e),
      sigma_one_apply_prime_pow h.1.1, geom, ih h.2]

end OMA.WeirdSeven

open ArithmeticFunction
namespace OMA.WeirdSeven

theorem primePowerMap_value (ps : List ℕ) (e : ℕ → ℕ) :
    factValue (ps.map fun p => (p, e p)) = (ps.map fun p => p ^ e p).prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [factValue, ih]

theorem primePowerMap_coprime {p : ℕ} (hp : p.Prime) (e : ℕ → ℕ) (ps : List ℕ)
    (hprime : ∀ q ∈ ps, q.Prime) (hnot : p ∉ ps) :
    p.Coprime (factValue (ps.map fun q => (q, e q))) := by
  induction ps with
  | nil => simp [factValue]
  | cons q qs ih =>
    simp only [List.mem_cons, not_or] at hnot
    have hq := hprime q (by simp)
    apply Nat.coprime_mul_iff_right.mpr
    exact ⟨((Nat.coprime_primes hp hq).mpr hnot.1).pow_right _, ih
      (fun r hr => hprime r (List.mem_cons_of_mem _ hr)) hnot.2⟩

theorem primePowerMap_valid (ps : List ℕ) (e : ℕ → ℕ) (hd : ps.Nodup)
    (hprime : ∀ p ∈ ps, p.Prime) : factValid (ps.map fun p => (p, e p)) = true := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rcases List.nodup_cons.mp hd with ⟨hnot, hd⟩
    have hp := hprime p (by simp)
    have ht : ∀ q ∈ ps, q.Prime := fun q hq => hprime q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, factValid, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hp, primePowerMap_coprime hp e ps ht hnot⟩, ih hd ht⟩

theorem factors_of_primeFactorsList {n : ℕ} (hn : n ≠ 0) (ps : List ℕ) (hd : ps.Nodup)
    (hs : ps.toFinset = n.primeFactors) :
    let fs := ps.map fun p => (p, n.factorization p)
    factValue fs = n ∧ factValid fs = true ∧ ∀ pe ∈ fs, pe.1.Prime ∧ 0 < pe.2 := by
  dsimp only
  have hmem (p : ℕ) (hp : p ∈ ps) : p ∈ n.primeFactors :=
    hs ▸ List.mem_toFinset.mpr hp
  refine ⟨?_, primePowerMap_valid ps n.factorization hd
    (fun p hp => Nat.prime_of_mem_primeFactors (hmem p hp)), ?_⟩
  · rw [primePowerMap_value, ← List.prod_toFinset _ hd, hs]
    exact (Nat.prod_primeFactors_pow_factorization hn).symm
  · intro pe hpe
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hpe
    have hprime := Nat.prime_of_mem_primeFactors (hmem p hp)
    exact ⟨hprime, hprime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors (hmem p hp))⟩

theorem factValue_append_factors (xs ys : List (ℕ × ℕ)) :
    factValue (xs ++ ys) = factValue xs * factValue ys := by
  induction xs with
  | nil => simp [factValue]
  | cons a xs ih => rcases a with ⟨p,e⟩; simp [factValue, ih, mul_assoc]

theorem factValid_append_split {xs ys : List (ℕ × ℕ)} (h : factValid (xs ++ ys) = true) :
    factValid xs = true ∧ factValid ys = true ∧ (factValue xs).Coprime (factValue ys) := by
  induction xs with
  | nil => simpa [factValid, factValue] using h
  | cons a xs ih =>
    obtain ⟨p,e⟩ := a
    simp only [List.cons_append, factValid, Bool.and_eq_true, decide_eq_true_eq,
      factValue_append_factors, Nat.coprime_mul_iff_right] at h
    obtain ⟨hx,hy,hxy⟩ := ih h.2
    exact ⟨by simpa only [factValid, Bool.and_eq_true, decide_eq_true_eq] using And.intro (And.intro h.1.1 h.1.2.1) hx, hy,
      Nat.coprime_mul_iff_left.mpr ⟨h.1.2.2.pow_left e, hxy⟩⟩

theorem factValue_pos_of_valid {xs : List (ℕ × ℕ)} (hv : factValid xs = true) :
    0 < factValue xs := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    obtain ⟨p,e⟩ := a
    simp only [factValid, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact Nat.mul_pos (pow_pos hv.1.1.pos _) (ih hv.2)

theorem factValue_one_lt_of_nonempty {xs : List (ℕ × ℕ)} (hv : factValid xs = true)
    (hexp : ∀ pe ∈ xs, 0 < pe.2) (hne : xs ≠ []) : 1 < factValue xs := by
  obtain ⟨⟨p,e⟩,tail,rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [factValid, Bool.and_eq_true, decide_eq_true_eq] at hv
  have he := hexp (p,e) (by simp)
  have hpow : 1 < p ^ e := one_lt_pow₀ hv.1.1.one_lt (Nat.ne_of_gt he)
  exact hpow.trans_le (Nat.le_mul_of_pos_right _ (factValue_pos_of_valid hv.2))

theorem prefixSigmaLt {pre tail : List (ℕ × ℕ)} {n : ℕ}
    (hval : factValue (pre ++ tail) = n) (hv : factValid (pre ++ tail) = true)
    (hexp : ∀ pe ∈ tail, 0 < pe.2) (ht : tail ≠ [])
    (primitive : ∀ d ∈ n.properDivisors, d.Deficient) :
    factSigma pre < 2 * factValue pre := by
  obtain ⟨hpre, htail, _⟩ := factValid_append_split hv
  have hp := factValue_pos_of_valid hpre
  have hgt := factValue_one_lt_of_nonempty htail hexp ht
  rw [factValue_append_factors] at hval
  have hlt : factValue pre < n := by
    rw [← hval]
    simpa using (Nat.mul_lt_mul_of_pos_left hgt hp)
  have hd := primitive _ (Nat.mem_properDivisors.mpr ⟨⟨_, hval.symm⟩, hlt⟩)
  rw [← sigmaFact pre hpre, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient at hd
  omega

end OMA.WeirdSeven

open ArithmeticFunction OMA.WeirdSeven

namespace OMA.WeirdSix.H1

def powersOf (n : ℕ) (ps : List ℕ) : List (ℕ × ℕ) :=
  ps.map (fun p => (p, n.factorization p))

structure SixFactors (n r s t q : ℕ) : Prop where
  sorted : n.primeFactors.sort = [3,5,r,s,t,q]
  primes : r.Prime ∧ s.Prime ∧ t.Prime ∧ q.Prime
  order : 7 ≤ r ∧ r < s ∧ s < t ∧ t < q
  floors : 11 ≤ s ∧ 13 ≤ t ∧ 17 ≤ q
  firstPower : n.factorization 3 = 1
  r_le_19 : r ≤ 19
  smallPrime : r ∈ ({7,11,13,17,19} : Finset ℕ)
  value : factValue (powersOf n [3,5,r,s,t,q]) = n
  valid : factValid (powersOf n [3,5,r,s,t,q]) = true
  sigma_eq : sigma 1 n = factSigma (powersOf n [3,5,r,s,t,q])
  positive : ∀ p ∈ ([3,5,r,s,t,q] : List ℕ), 1 ≤ n.factorization p
  deficientPrefix : ∀ pre tail : List (ℕ × ℕ),
    pre ++ tail = powersOf n [3,5,r,s,t,q] → tail ≠ [] → factSigma pre < 2*factValue pre

set_option maxHeartbeats 900000 in
theorem sixFactorization {n : ℕ} (_hsize : n < 10^21) (ho : Odd n) (ab : n.Abundant)
    (primitive : ∀ d ∈ n.properDivisors, d.Deficient) (hc : n.primeFactors.card = 6)
    (he : n.factorization 3 = 1) (h5 : 5 ∣ n)
    (hsmall : ∃ p ∈ ({7,11,13,17,19} : Finset ℕ), p ∣ n) :
    ∃ r s t q, SixFactors n r s t q := by
  have h3 : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have psMem {p : ℕ} (h : p ∈ n.primeFactors.sort) : p.Prime ∧ p ∣ n ∧ Odd p := by
    have hmem : p ∈ n.primeFactors := by simpa using h
    have hd := Nat.dvd_of_mem_primeFactors hmem
    exact ⟨Nat.prime_of_mem_primeFactors hmem, hd, ho.of_dvd_nat hd⟩
  have toSort {p : ℕ} (hp : p.Prime) (hd : p ∣ n) : p ∈ n.primeFactors.sort := by
    simpa using Nat.mem_primeFactors.mpr ⟨hp, hd, ab.pos.ne'⟩
  have hlen : n.primeFactors.sort.length = 6 := by simpa using hc
  obtain ⟨x, xs, hx, lx⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨y, ys, hy, ly⟩ := List.length_eq_succ_iff.mp lx
  obtain ⟨r, rs, hr, lr⟩ := List.length_eq_succ_iff.mp ly
  obtain ⟨s, ss, hs, ls⟩ := List.length_eq_succ_iff.mp lr
  obtain ⟨t, ts, ht, lt'⟩ := List.length_eq_succ_iff.mp ls
  obtain ⟨q, qs, hq, lq⟩ := List.length_eq_succ_iff.mp lt'
  have hsort : n.primeFactors.sort = [x,y,r,s,t,q] := by
    rw [← hx, ← hy, ← hr, ← hs, ← ht, ← hq, List.length_eq_zero_iff.mp lq]
  have X := psMem (p := x) (by simp [hsort])
  have Y := psMem (p := y) (by simp [hsort])
  have R := psMem (p := r) (by simp [hsort])
  have S := psMem (p := s) (by simp [hsort])
  have T := psMem (p := t) (by simp [hsort])
  have Q := psMem (p := q) (by simp [hsort])
  have pairwise := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
  rw [hsort] at pairwise
  have hxy := (List.pairwise_cons.mp pairwise).1 y (by simp)
  have hsub := (List.pairwise_cons.mp pairwise).2
  have hyr := (List.pairwise_cons.mp hsub).1 r (by simp)
  have hsub := (List.pairwise_cons.mp hsub).2
  have hrs := (List.pairwise_cons.mp hsub).1 s (by simp)
  have hsub := (List.pairwise_cons.mp hsub).2
  have hst := (List.pairwise_cons.mp hsub).1 t (by simp)
  have hsub := (List.pairwise_cons.mp hsub).2
  have htq := (List.pairwise_cons.mp hsub).1 q (by simp)
  have force {p : ℕ} (hp : p.Prime) (hpd : p ∣ n) :
      p = x ∨ p = y ∨ p = r ∨ p = s ∨ p = t ∨ p = q := by
    simpa [hsort] using toSort hp hpd
  have ex : x = 3 := by
    have xm := X.1.two_le
    obtain ⟨w,hw⟩ := X.2.2
    have := force Nat.prime_three h3
    omega
  subst x
  have ey : y = 5 := by
    have := force (by decide : Nat.Prime 5) h5
    obtain ⟨w,hw⟩ := Y.2.2
    omega
  subst y
  have r7 : 7 ≤ r := by
    obtain ⟨w,hw⟩ := R.2.2
    omega
  have s11 : 11 ≤ s := by
    by_contra! sh
    have h : 8 ≤ s := by omega
    have prime := S.1
    interval_cases s <;> norm_num at prime
  have t13 : 13 ≤ t := by
    obtain ⟨w,hw⟩ := T.2.2
    omega
  have q17 : 17 ≤ q := by
    by_contra! qh
    have h : 14 ≤ q := by omega
    have prime := Q.1
    interval_cases q <;> norm_num at prime
  have r19 : r ≤ 19 := by
    obtain ⟨w,hw,hd⟩ := hsmall
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    all_goals have := force (by decide) hd; omega
  have rsmall : r ∈ ({7,11,13,17,19} : Finset ℕ) := by
    have pr := R.1
    interval_cases r <;> first | decide | norm_num at pr
  let ps : List ℕ := [3,5,r,s,t,q]
  have hn : ps.Nodup := by
    rw [show ps = n.primeFactors.sort from hsort.symm]
    exact Finset.sort_nodup _ _
  have psEq : ps.toFinset = n.primeFactors := by
    rw [show ps = n.primeFactors.sort from hsort.symm]
    exact Finset.sort_toFinset _ _
  obtain ⟨vv,vf,vents⟩ := factors_of_primeFactorsList ab.pos.ne' ps hn psEq
  refine ⟨r,s,t,q,⟨hsort,⟨R.1,S.1,T.1,Q.1⟩,⟨r7,hrs,hst,htq⟩,
    ⟨s11,t13,q17⟩,he,r19,rsmall,vv,vf,(congrArg (sigma 1) vv).symm.trans (sigmaFact _ vf),?_,?_⟩⟩
  · intro p h
    exact (vents (p,n.factorization p) (List.mem_map.mpr ⟨p,h,rfl⟩)).2
  · intro pre tail eqv nonempty
    apply prefixSigmaLt (eqv ▸ vv) (eqv ▸ vf) _ nonempty primitive
    intro pe hp
    have hmem : pe ∈ powersOf n [3,5,r,s,t,q] := eqv ▸ List.mem_append_right pre hp
    exact (vents pe hmem).2


theorem SixFactors.sharpBounds {n r s t q : ℕ} (h : SixFactors n r s t q)
    (hsize : n < 10^21) :
    n.factorization 3 = 1 ∧ n.factorization 5 ≤ 23 ∧ n.factorization r ≤ 19 ∧
    n.factorization s ≤ 15 ∧ n.factorization t ≤ 14 ∧ n.factorization q ≤ 13 := by
  let E := n.factorization
  have hn : 3^(E 3)*5^(E 5)*r^(E r)*s^(E s)*t^(E t)*q^(E q) < 10^21 := by
    have hx := h.value.trans_lt hsize
    simpa only [powersOf, List.map_cons, List.map_nil, factValue, mul_one, mul_assoc] using hx
  have ⟨hs,ht,hq⟩ := h.floors
  have hr := h.order.1
  have mono {m p i j : ℕ} (hb : m ≤ p) (hp : 0 < p) (he : i ≤ j) : m^i ≤ p^j :=
    (Nat.pow_le_pow_left hb _).trans (Nat.pow_le_pow_right hp he)
  have floor (a b c d e f : ℕ) (ha : a ≤ E 3) (hb : b ≤ E 5) (hc : c ≤ E r)
      (hd : d ≤ E s) (he : e ≤ E t) (hf : f ≤ E q) :
      3^a*5^b*7^c*11^d*13^e*17^f < 10^21 := by
    apply lt_of_le_of_lt _ hn
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (mono (le_refl 3) (by decide) ha) (mono (le_refl 5) (by decide) hb))
      (mono hr (by omega) hc)) (mono hs (by omega) hd)) (mono ht (by omega) he))
      (mono hq (by omega) hf)
  have h3 : 1 ≤ E 3 := h.positive _ (by simp)
  have h5 : 1 ≤ E 5 := h.positive _ (by simp)
  have hrp : 1 ≤ E r := h.positive _ (by simp)
  have hsp : 1 ≤ E s := h.positive _ (by simp)
  have htp : 1 ≤ E t := h.positive _ (by simp)
  have hqp : 1 ≤ E q := h.positive _ (by simp)
  refine ⟨h.firstPower, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra! hb
    exact (by decide : ¬ 3^1*5^24*7^1*11^1*13^1*17^1 < 10^21) (floor 1 24 1 1 1 1 h3 hb hrp hsp htp hqp)
  · by_contra! hb
    exact (by decide : ¬ 3^1*5^1*7^20*11^1*13^1*17^1 < 10^21) (floor 1 1 20 1 1 1 h3 h5 hb hsp htp hqp)
  · by_contra! hb
    exact (by decide : ¬ 3^1*5^1*7^1*11^16*13^1*17^1 < 10^21) (floor 1 1 1 16 1 1 h3 h5 hrp hb htp hqp)
  · by_contra! hb
    exact (by decide : ¬ 3^1*5^1*7^1*11^1*13^15*17^1 < 10^21) (floor 1 1 1 1 15 1 h3 h5 hrp hsp hb hqp)
  · by_contra! hb
    exact (by decide : ¬ 3^1*5^1*7^1*11^1*13^1*17^14 < 10^21) (floor 1 1 1 1 1 14 h3 h5 hrp hsp htp hb)

end OMA.WeirdSix.H1

namespace OMA.WeirdSeven

private theorem deficitSplit {k s : ℕ} (hd : s < 2*k) (q : ℕ) :
    q*(2*k-s) + s*q = 2*k*q := by
  calc
    _ = ((2*k-s)+s)*q := by ring
    _ = _ := by rw [Nat.sub_add_cancel hd.le]

private theorem predMulAdd (x y : ℕ) (hx : 0 < x) : (x-1)*y+y = x*y := by
  calc
    _ = ((x-1)+1)*y := by ring
    _ = _ := by rw [Nat.sub_add_cancel hx]

theorem terminalRemovedLower {h u q : ℕ} (hd : u < 2*h)
    (hprev : u*(q+1) < 2*h*q) : u/(2*h-u) < q := by
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  have hs := deficitSplit hd q
  rw [Nat.mul_add, Nat.mul_one] at hprev
  omega

theorem terminalRepeatedBounds {k s q : ℕ} (hd : s < 2*k)
    (hprev : s*(q+1) < 2*k*q) (hcap : 2*k*(q-1) < s*q) :
    s < q*(2*k-s) ∧ q*(2*k-s) < s+(2*k-s) ∧ q = s/(2*k-s)+1 := by
  have hdiv := terminalRemovedLower hd hprev
  have hlo := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*k-s)).mp hdiv
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hdiv
  have hscale := predMulAdd q (2*k) hq
  rw [Nat.mul_comm (q-1), Nat.mul_comm q] at hscale
  have hsplit := deficitSplit hd q
  have hhi : q*(2*k-s) < s+(2*k-s) := by omega
  have hpred := predMulAdd q (2*k-s) hq
  have hpredDiv : q-1 ≤ s/(2*k-s) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  exact ⟨hlo, hhi, by omega⟩

theorem terminalLinearBounds {k s q cap : ℕ} (hd : s < 2*k)
    (hab : 2*k*q < s*(q+1)) (hcap : k*q < cap) :
    q ≤ (s-1)/(2*k-s) ∧ q ≤ (cap-1)/k ∧ s*(q+1)-2*k*q = s-(2*k-s)*q := by
  have hsplit := deficitSplit hd q
  rw [Nat.mul_add, Nat.mul_one] at hab ⊢
  refine ⟨(Nat.le_div_iff_mul_le (by omega)).mpr (by omega),
    (Nat.le_div_iff_mul_le (by omega)).mpr ?_, ?_⟩
  · rw [Nat.mul_comm]
    omega
  · rw [Nat.mul_comm (2*k-s)]
    omega

end OMA.WeirdSeven

namespace OMA.WeirdSeven.H3

def cap : ℕ := 10^21

def scalarRange (L k s lo hi : ℕ) : Bool :=
  let S := s-k
  decide (2*L ≤ S) && decide (hi*L+2*L ≤ S+1) && decide (k+2*L ≤ lo*S+1)

def geomExec (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 => geomExec q e*q+1

/-- Tests exponents from 2 through 9; z and g are the preceding power and sum. -/
def repeatedOK (L k s q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel+1, z, g =>
    let n := k*(z*q)
    let y := s*(g*q+1)
    if cap ≤ n ∨ 2*k*z ≤ s*g then true
    else if 2*n < y then scalarRange L k s q q && decide (2*n+L ≤ y)
    else repeatedOK L k s q fuel (z*q) (g*q+1)

/-- Every feasible largest factor q^e, q ≥ first and 1 ≤ e ≤ 9, must satisfy
the scalar block inequalities and its abundance excess must be ≥ L. -/
def terminalOK (L k s first : ℕ) : Bool :=
  if 2*k ≤ s then true else
    let d := 2*k-s
    let hi := min ((s-1)/d) ((cap-1)/k)
    let q := s/d+1
    (decide (hi < first) || (scalarRange L k s first hi && decide (hi*d+L ≤ s))) &&
    (decide (q < first ∨ 2*k ≤ q*d ∨ cap ≤ k*q*q) ||
      repeatedOK L k s q 8 q (q+1))

/-- Side conditions on a nonempty remaining suffix of r large prime factors. -/
def excluded (k s first r : ℕ) : Bool :=
  let up := first^r
  decide (cap ≤ k*up) || decide (s*up ≤ 2*k*(first-1)^r)

/-- Every exponent with remaining factors. x,y describe the prefix including
the selected power; next is called only on a feasible deficient prefix. -/
def eachPower (k s p first r : ℕ) (next : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel+1, z, g =>
    let zz := z*p
    let gg := g*p+1
    let x := k*zz
    let y := s*gg
    if cap ≤ x*first^r ∨ 2*x ≤ y then true
    else (excluded x y first r || next x y) && eachPower k s p first r next fuel zz gg

/-- 'ps' is an increasing list of the remaining possible primes. The
sentinel guard checks that all larger primes can be discarded. -/
def eachPrime (L k s r sentinel : ℕ) (next : ℕ → ℕ → ℕ → List ℕ → Bool) :
    List ℕ → Bool
  | [] => excluded k s sentinel (r+1)
  | p :: ps =>
    if excluded k s p (r+1) then true else
      let first := ps.headD sentinel
      let checked := eachPower k s p first r
        (fun x y => scalarRange L k s p p && next x y first ps) 16 1 1
      checked && eachPrime L k s r sentinel next ps

/-- First four prime powers have been selected and their proper divisor cover
proved. 'ps' starts immediately after their largest prime. -/
def afterFourOK (L k s sentinel : ℕ) (ps : List ℕ) : Bool :=
  decide (2*k ≤ s) || eachPrime L k s 2 sentinel
    (fun x y _ rest => eachPrime L x y 1 sentinel
      (fun u v first _ => terminalOK L u v first) rest) ps

end OMA.WeirdSeven.H3

open OMA.WeirdSeven OMA.WeirdSeven.H3
namespace OMA.WeirdSix.H1

abbrev TailTest := Nat → Nat → Nat → Nat → List Nat → Bool

def sixRowD (T : TailTest) (L s k y f : Nat) (ps : List Nat) : Bool :=
  (List.range 15).all fun j =>
    let d := j+1
    let m := k*s^d
    let z := y*geomExec s d
    decide (2*m ≤ z) || excluded m z f 2 || T L m z 3000 ps

def sixRowC (T : TailTest) (L r s k y f : Nat) (ps : List Nat) : Bool :=
  (List.range 19).all fun j =>
    let c := j+1
    let m := k*r^c
    let z := y*geomExec r c
    decide (cap ≤ m*s*f^2 ∨ 2*m ≤ z) || sixRowD T L s m z f ps

def sixRowB (T : TailTest) (L r s b f : Nat) (ps : List Nat) : Bool :=
  let m := 3*5^b
  let z := 4*geomExec 5 b
  decide (cap ≤ m*r*s*f^2 ∨ 2*m ≤ z) || sixRowC T L r s m z f ps

theorem sixRowB_extract {T : TailTest} {L r s b c d f : Nat} {ps : List Nat}
    (row : sixRowB T L r s b f ps = true)
    (hc : 1 ≤ c ∧ c ≤ 19) (hd : 1 ≤ d ∧ d ≤ 15)
    (hr : 0 < r) (hs : 0 < s)
    (bd : 4*geomExec 5 b < 2*(3*5^b))
    (cd : 4*geomExec 5 b*geomExec r c < 2*(3*5^b*r^c))
    (dd : 4*geomExec 5 b*geomExec r c*geomExec s d < 2*(3*5^b*r^c*s^d))
    (size : 3*5^b*r^c*s^d*f^2 < cap)
    (cut : 2*(3*5^b*r^c*s^d)*(f-1)^2 < 4*geomExec 5 b*geomExec r c*geomExec s d*f^2) :
    T L (3*5^b*r^c*s^d) (4*geomExec 5 b*geomExec r c*geomExec s d) 3000 ps = true := by
  have hpowr : r ≤ r^c := by simpa using Nat.pow_le_pow_right hr hc.1
  have hpows : s ≤ s^d := by simpa using Nat.pow_le_pow_right hs hd.1
  have cs : 3*5^b*r^c*s*f^2 < cap :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpows)) size
  have bs : 3*5^b*r*s*f^2 < cap :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpowr))) cs
  have h := row
  change (decide (_ ∨ _) || sixRowC _ _ _ _ _ _ _ _) = true at h
  rw [Bool.or_eq_true, decide_eq_true_eq] at h
  have hC := h.resolve_left (not_or.mpr ⟨not_le_of_gt bs,not_le_of_gt bd⟩)
  have h' := List.all_eq_true.mp hC (c-1) (List.mem_range.mpr (by omega))
  rw [show c-1+1=c by omega] at h'
  rw [Bool.or_eq_true, decide_eq_true_eq] at h'
  have hD := h'.resolve_left (not_or.mpr ⟨not_le_of_gt cs,not_le_of_gt cd⟩)
  have h'' := List.all_eq_true.mp hD (d-1) (List.mem_range.mpr (by omega))
  rw [show d-1+1=d by omega] at h''
  simp only [excluded, Bool.or_eq_true, decide_eq_true_eq] at h''
  exact h''.resolve_left (not_or.mpr ⟨not_le_of_gt dd, not_or.mpr ⟨not_le_of_gt size,not_le_of_gt cut⟩⟩)

end OMA.WeirdSix.H1

namespace OMA.WeirdSeven.SixOne

open scoped BigOperators

private def powerIndex (p e : ℕ) : ℚ :=
  (∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i) / (p : ℚ) ^ e

private def ceiling (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

private theorem ceiling_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ ceiling p := by
  have h : (1 : ℚ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  unfold ceiling
  exact div_nonneg (by positivity) (sub_nonneg.mpr h)

private theorem ceiling_antitone {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    ceiling q ≤ ceiling p := by
  have ppos : (1 : ℚ) < p := by exact_mod_cast (by omega : 1 < p)
  have qpos : (1 : ℚ) < q := by exact_mod_cast (by omega : 1 < q)
  have pq : (p : ℚ) ≤ q := by exact_mod_cast hpq
  rw [ceiling, ceiling, div_le_div_iff₀ (sub_pos.mpr qpos) (sub_pos.mpr ppos)]
  nlinarith only [pq]

private theorem powerIndex_le_ceiling {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    powerIndex p e ≤ ceiling p := by
  have ppos : (0 : ℚ) < p := by exact_mod_cast (by omega : 0 < p)
  have hone : (1 : ℚ) < p := by exact_mod_cast (by omega : 1 < p)
  rw [powerIndex, ceiling, div_le_div_iff₀ (pow_pos ppos _) (sub_pos.mpr hone),
    geom_sum_mul, pow_succ]
  nlinarith

private theorem powerIndex_nonneg (p e : ℕ) : 0 ≤ powerIndex p e := by
  unfold powerIndex
  positivity

private theorem tailIndex_nonneg (n : ℕ) (ps : List ℕ) :
    0 ≤ (ps.map fun p => powerIndex p (n.factorization p)).prod := by
  refine List.prod_nonneg fun x hx => ?_
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
  exact powerIndex_nonneg _ _

private theorem tailBound (n : ℕ) {bs ps : List ℕ}
    (h : List.Forall₂ (fun b p => 2 ≤ b ∧ b ≤ p) bs ps) :
    (ps.map fun p => powerIndex p (n.factorization p)).prod ≤ (bs.map ceiling).prod := by
  induction h with
  | nil => simp
  | @cons b p bs ps hb _ ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_le_mul
      ((powerIndex_le_ceiling (hb.1.trans hb.2) _).trans (ceiling_antitone hb.1 hb.2))
      ih (tailIndex_nonneg n ps) (ceiling_nonneg hb.1)

private theorem sortedIndex {n : ℕ} (hn : n ≠ 0) :
    n.abundancyIndex =
      ((n.primeFactors.sort).map fun p => powerIndex p (n.factorization p)).prod := by
  have castProduct : (n : ℚ) =
      ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p := by
    simpa only [Nat.cast_prod, Nat.cast_pow] using
      congrArg (fun a : ℕ => (a : ℚ)) (Nat.prod_primeFactors_pow_factorization hn)
  rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset,
    Nat.abundancyIndex, ← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  simp only [powerIndex, mul_one, Nat.cast_prod, Nat.cast_sum, Nat.cast_pow, Finset.prod_div_distrib]
  rw [← castProduct]

private theorem exceedsTailBound {n : ℕ} (ha : n.Abundant) {ps bs : List ℕ}
    (hs : n.primeFactors.sort = 3 :: ps)
    (h : List.Forall₂ (fun b p => 2 ≤ b ∧ b ≤ p) bs ps) {a : ℚ}
    (h3 : powerIndex 3 (n.factorization 3) ≤ a) :
    2 < a * (bs.map ceiling).prod := by
  have hi := Nat.abundant_iff_two_lt_abundancyIndex.mp ha
  rw [sortedIndex ha.pos.ne', hs, List.map_cons, List.prod_cons] at hi
  exact hi.trans_le (mul_le_mul h3 (tailBound n h)
    (tailIndex_nonneg n ps) ((powerIndex_nonneg 3 _).trans h3))

def sixOnePrefixes : List (ℕ × ℕ) :=
  [(7,11), (7,13), (7,17), (7,19), (7,23), (7,29), (7,31), (7,37), (7,41), (7,43), (7,47), (7,53), (7,59), (7,61), (7,67), (7,71), (7,73), (7,79), (7,83), (7,89), (7,97), (7,101), (7,103), (11,13), (11,17), (11,19), (11,23), (11,29), (13,17), (13,19), (13,23), (17,19)]

private def nextBound (s : ℕ) : ℕ :=
  if s < 2 then 2 else if s < 3 then 3 else if s < 5 then 5 else if s < 7 then 7 else if s < 11 then 11 else if s < 13 then 13 else if s < 17 then 17 else if s < 19 then 19 else if s < 23 then 23 else if s < 29 then 29 else if s < 31 then 31 else if s < 37 then 37 else if s < 41 then 41 else if s < 43 then 43 else if s < 47 then 47 else if s < 53 then 53 else if s < 59 then 59 else if s < 61 then 61 else if s < 67 then 67 else if s < 71 then 71 else if s < 73 then 73 else if s < 79 then 79 else if s < 83 then 83 else if s < 89 then 89 else if s < 97 then 97 else if s < 101 then 101 else if s < 103 then 103 else if s < 107 then 107 else if s < 109 then 109 else 113

private theorem next_le {s q : ℕ} (h : s < q) (hq : q.Prime) (hs : s ≤ 109) : nextBound s ≤ q := by
  by_cases high : 113 ≤ q
  · have all : ∀ s : Fin 110, nextBound s.val ≤ 113 := by decide +kernel
    exact (all ⟨s, by omega⟩).trans high
  · have all : ∀ s : Fin 110, ∀ q : Fin 113, s.val < q.val → q.val.Prime → nextBound s.val ≤ q.val := by decide +kernel
    exact all ⟨s, by omega⟩ ⟨q, by omega⟩ h hq

set_option maxRecDepth 100000 in
private theorem classified : ∀ r : Fin 20, ∀ s : Fin 108,
    5 < r.val → r.val.Prime → s.val.Prime → r.val < s.val →
    2 < (4/3 : ℚ) * ([5,r.val,s.val,nextBound s.val,nextBound (nextBound s.val)].map ceiling).prod →
    s.val < 107 ∧ (r.val,s.val) ∈ sixOnePrefixes := by decide +kernel

theorem sixOnePrefixes_complete {n r s t u : ℕ} (ab : n.Abundant)
    (sorted : n.primeFactors.sort = [3,5,r,s,t,u]) (v3 : n.factorization 3 = 1) (hr : r ≤ 19) :
    (r,s) ∈ sixOnePrefixes := by
  have primeOf (p : ℕ) (h : p ∈ [3,5,r,s,t,u]) : p.Prime :=
    Nat.prime_of_mem_primeFactors (by simpa [← sorted] using h)
  have ord := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
  rw [sorted] at ord
  have hor : 5<r ∧ r<s ∧ s<t ∧ t<u := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true] at ord
    omega
  obtain ⟨h5,hrs,hst,htu⟩ := hor
  let S := min s 107
  have hS : S ≤ s := min_le_left _ _
  have hs107 : S ≤ 107 := min_le_right _ _
  have hSp : S.Prime := by
    unfold S
    rcases le_total s 107 with h | h
    · simpa [min_eq_left h] using primeOf s (by simp)
    · rw [min_eq_right h]; decide
  have htb := next_le (hS.trans_lt hst) (primeOf t (by simp)) (by omega)
  have htb109 : nextBound S ≤ 109 := by
    have h : ∀ v : Fin 108, nextBound v.val ≤ 109 := by decide +kernel
    exact h ⟨S, by omega⟩
  have hub := next_le (htb.trans_lt htu) (primeOf u (by simp)) htb109
  have hl : List.Forall₂ (fun b p => 2 ≤ b ∧ b ≤ p)
      [5,r,S,nextBound S,nextBound (nextBound S)] [5,r,s,t,u] := by
    have hg : ∀ v : Fin 110, 2 ≤ nextBound v.val := by decide +kernel
    exact .cons ⟨by decide, le_rfl⟩ (.cons ⟨by omega,le_rfl⟩ (.cons ⟨hSp.two_le,hS⟩
      (.cons ⟨hg ⟨S, by omega⟩,htb⟩ (.cons ⟨hg ⟨nextBound S, by omega⟩,hub⟩ .nil))))
  have hb : powerIndex 3 (n.factorization 3) ≤ 4/3 := by
    rw [v3]
    decide +kernel
  have exceed := exceedsTailBound ab sorted hl hb
  have hc := classified ⟨r, by omega⟩ ⟨S, by omega⟩ h5 (primeOf r (by simp)) hSp
    (by change r < min s 107; omega) exceed
  have heqs : S = s := by have := hc.1; dsimp [S] at *; omega
  simpa only [← heqs] using hc.2

theorem sixOneLinearFive {n r s t u : ℕ} (ab : n.Abundant)
    (sorted : n.primeFactors.sort = [3,5,r,s,t,u]) (v3 : n.factorization 3 = 1) (hr : r ≤ 19)
    (v5 : n.factorization 5 = 1) : (r=7 ∧ s≤41) ∨ (r=11 ∧ s≤19) ∨ (r=13 ∧ s=17) := by
  have hmem := sixOnePrefixes_complete ab sorted v3 hr
  let pred (a : ℕ × ℕ) : Bool := decide (a.2 ≤ 103 ∧
    (2 < (4/3 : ℚ) * (6/5 * ([a.1,a.2,nextBound a.2,nextBound (nextBound a.2)].map ceiling).prod) →
      (a.1=7 ∧ a.2≤41) ∨ (a.1=11 ∧ a.2≤19) ∨ (a.1=13 ∧ a.2=17)))
  have checked : sixOnePrefixes.all pred = true := by decide +kernel
  have point := List.all_eq_true.mp checked (r,s) hmem
  simp only [pred, decide_eq_true_eq] at point
  have p {v : ℕ} (h : v ∈ [3,5,r,s,t,u]) : v.Prime :=
    Nat.prime_of_mem_primeFactors (by simpa [← sorted] using h)
  have ord := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
  rw [sorted] at ord
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true] at ord
  have hn : nextBound s ≤ t := next_le (by omega) (p (by simp)) (by omega)
  have hn109 : nextBound s ≤ 109 := by
    have h : ∀ v : Fin 108, nextBound v.val ≤ 109 := by decide +kernel
    exact h ⟨s, by omega⟩
  have hu : nextBound (nextBound s) ≤ u := next_le (by omega) (p (by simp)) hn109
  have hg : ∀ v : Fin 110, 2 ≤ nextBound v.val := by decide +kernel
  have htail : List.Forall₂ (fun b p => 2≤b ∧ b≤p)
      [r,s,nextBound s,nextBound (nextBound s)] [r,s,t,u] :=
    .cons ⟨by omega,le_rfl⟩ (.cons ⟨by omega,le_rfl⟩ (.cons ⟨hg ⟨s,by omega⟩,hn⟩
      (.cons ⟨hg ⟨nextBound s,by omega⟩,hu⟩ .nil)))
  have bound := tailBound n htail
  have hi := Nat.abundant_iff_two_lt_abundancyIndex.mp ab
  rw [sortedIndex ab.pos.ne', sorted] at hi
  change 2 < powerIndex 3 (n.factorization 3) * (powerIndex 5 (n.factorization 5) *
    ([r,s,t,u].map (fun p => powerIndex p (n.factorization p))).prod) at hi
  rw [v3, v5, show powerIndex 3 1 = 4/3 by decide +kernel,
    show powerIndex 5 1 = 6/5 by decide +kernel] at hi
  apply point.2
  exact hi.trans_le (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound (by norm_num)) (by norm_num))

end OMA.WeirdSeven.SixOne

namespace OMA.WeirdSeven.H3

structure Atlas (lo sentinel : ℕ) (ps : List ℕ) : Prop where
  le_sentinel : lo ≤ sentinel
  complete : ∀ p : ℕ, p.Prime → lo ≤ p → p < sentinel → p ∈ ps
  sorted : ps.Pairwise (· < ·)
  bounds : ∀ p ∈ ps, lo ≤ p ∧ p < sentinel

theorem Atlas.tail {lo sentinel x : ℕ} {ps : List ℕ} (h : Atlas lo sentinel (x::ps)) :
    Atlas (x+1) sentinel ps := by
  refine ⟨(h.bounds x (by simp)).2, ?_, (List.pairwise_cons.mp h.sorted).2, ?_⟩
  · intro q hq hlt hhi
    have hx := (h.bounds x (by simp)).1
    rcases List.mem_cons.mp (h.complete q hq (by omega) hhi) with eq | mem
    · omega
    · exact mem
  · intro y hy
    exact ⟨(List.pairwise_cons.mp h.sorted).1 y hy,
      (h.bounds y (List.mem_cons_of_mem _ hy)).2⟩

theorem Atlas.head_le {lo sentinel q : ℕ} {ps : List ℕ} (h : Atlas lo sentinel ps)
    (prime : q.Prime) (low : lo ≤ q) : ps.headD sentinel ≤ q := by
  by_cases high : sentinel ≤ q
  · cases ps with
    | nil => exact high
    | cons x ps => exact le_trans (h.bounds x (by simp)).2.le high
  · have mem := h.complete q prime low (by omega)
    cases ps with
    | nil => simp at mem
    | cons x ps =>
      rcases List.mem_cons.mp mem with rfl | mem
      · exact le_rfl
      · exact ((List.pairwise_cons.mp h.sorted).1 _ mem).le

theorem eachPrime_sound {L k s r sentinel lo p : ℕ} {ps : List ℕ}
    {next : ℕ → ℕ → ℕ → List ℕ → Bool} (hA : Atlas lo sentinel ps)
    (prime : p.Prime) (lp : lo ≤ p)
    (live : ∀ a, lo ≤ a → a ≤ p → excluded k s a (r+1) = false)
    (ok : eachPrime L k s r sentinel next ps = true) :
    ∃ post : List ℕ, Atlas (p+1) sentinel post ∧
      eachPower k s p (post.headD sentinel) r
        (fun x y => scalarRange L k s p p && next x y (post.headD sentinel) post) 16 1 1 = true := by
  induction ps generalizing lo with
  | nil =>
    have hi : sentinel ≤ p := by
      by_contra! h; have m := hA.complete p prime lp h; simp at m
    exact False.elim (by
      have c := live sentinel hA.le_sentinel hi
      change excluded k s sentinel (r+1) = true at ok
      simp_all)
  | cons x ps ih =>
    have hxlo := (hA.bounds x (by simp)).1
    have hxp : x ≤ p := hA.head_le prime lp
    have hfalse := live x hxlo hxp
    simp only [eachPrime, hfalse, Bool.false_eq_true, if_false, Bool.and_eq_true] at ok
    rcases Nat.eq_or_lt_of_le hxp with eq | hlt
    · subst p
      exact ⟨ps, hA.tail, ok.1⟩
    · exact ih hA.tail (by omega) (fun a la ap => live a (by omega) ap) ok.2

end OMA.WeirdSeven.H3

namespace OMA.WeirdSeven

theorem factValuePos {t : List (ℕ × ℕ)}
    (pr : ∀ a ∈ t, 2 ≤ a.1 ∧ 1 ≤ a.2) : 0 < factValue t := by
  induction t with
  | nil => decide
  | cons a t ih =>
    obtain ⟨p,e⟩ := a
    have h : 2 ≤ p := (pr _ (.head _)).1
    exact Nat.mul_pos (pow_pos (by omega : 0 < p) e)
      (ih fun a ha => pr a (.tail _ ha))

theorem minProdLe {t : List (ℕ × ℕ)}
    (pr : ∀ a ∈ t, 2 ≤ a.1 ∧ 1 ≤ a.2) : (t.map Prod.fst).prod ≤ factValue t := by
  induction t with
  | nil => decide
  | cons a t ih =>
    obtain ⟨p,e⟩ := a
    obtain ⟨hp,he⟩ := pr (p,e) (.head _)
    change 2 ≤ p at hp
    change 1 ≤ e at he
    have h : p^1 ≤ p^e := Nat.pow_le_pow_right (by omega) he
    rw [pow_one] at h
    exact Nat.mul_le_mul h (ih fun a ha => pr a (.tail _ ha))

private theorem sigmaProdLeValueProd {t : List (ℕ × ℕ)}
    (pr : ∀ a ∈ t, 2 ≤ a.1 ∧ 1 ≤ a.2) :
    factSigma t * (t.map fun a => a.1 - 1).prod ≤ factValue t * (t.map Prod.fst).prod := by
  induction t with
  | nil => decide
  | cons a t ih =>
    obtain ⟨p,e⟩ := a
    have hp : 2 ≤ p := (pr _ (.head _)).1
    have hg : geom p e * (p - 1) ≤ p^e * p := by
      rw [geom, geom_sum_mul_of_one_le (show 1 ≤ p by omega), pow_succ]
      exact Nat.sub_le _ _
    have ht := ih fun a ha => pr a (.tail _ ha)
    simpa only [factSigma, factValue, List.map_cons, List.prod_cons, mul_comm, mul_left_comm,
      mul_assoc] using Nat.mul_le_mul hg ht

theorem upperForTrace {x y : ℕ} {t : List (ℕ × ℕ)}
    (pr : ∀ a ∈ t, 2 ≤ a.1 ∧ 1 ≤ a.2)
    (ab : 2 * (x * factValue t) < y * factSigma t) :
    2*x*(t.map fun a => a.1-1).prod < y*(t.map Prod.fst).prod := by
  have hpos : 0 < (t.map fun a => a.1 - 1).prod := by
    apply List.prod_pos
    intro n hn
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hn
    exact Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 2) (pr a ha).1)
  have h₁ := Nat.mul_lt_mul_of_pos_right ab hpos
  have h₂ := Nat.mul_le_mul_left y (sigmaProdLeValueProd pr)
  refine lt_of_mul_lt_mul_right (a := factValue t) ?_ (Nat.zero_le _)
  calc
    _ = (2 * (x * factValue t)) * (t.map fun a => a.1-1).prod := by ac_rfl
    _ < _ := h₁
    _ = y * (factSigma t * (t.map fun a => a.1-1).prod) := by ac_rfl
    _ ≤ _ := h₂
    _ = _ := by ac_rfl

end OMA.WeirdSeven

namespace OMA.WeirdSeven

private theorem prefixProductFloor {t : List (ℕ × ℕ)} {p : ℕ}
    (h : ∀ a ∈ t, p ≤ a.1) :
    p^t.length ≤ (t.map Prod.fst).prod := by
  induction t with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul (h a (.head _)) (ih fun b hb => h b (.tail _ hb))

private theorem commonPrimeRatio {t : List (ℕ × ℕ)} {p : ℕ} (hp : 2 ≤ p)
    (h : ∀ a ∈ t, p ≤ a.1) :
    (p-1)^t.length * (t.map Prod.fst).prod ≤
    p^t.length * (t.map fun a => a.1-1).prod := by
  induction t with
  | nil => simp
  | cons a t ih =>
    have hq := h a (.head _)
    have h1 : p-1 + 1 = p := by omega
    have h2 : a.1-1 + 1 = a.1 := by omega
    have step : (p-1) * a.1 ≤ p * (a.1-1) := by
      nlinarith only [h1, h2, hq, congrArg (fun n => n * a.1) h1,
        congrArg (fun n => p * n) h2]
    have sub := ih fun b hb => h b (.tail _ hb)
    simpa only [List.length_cons, List.map_cons, List.prod_cons, pow_succ, mul_assoc,
      mul_comm, mul_left_comm] using Nat.mul_le_mul step sub

/-- Bound the next prime from the size and abundance of every completion. -/
theorem prefixCut {k s p cap : ℕ} {t : List (ℕ × ℕ)}
    (hp : 2 ≤ p) (h : ∀ a ∈ t, p ≤ a.1 ∧ 1 ≤ a.2)
    (hcap : k*factValue t < cap) (hab : 2*(k*factValue t) < s*factSigma t) :
    k*p^t.length < cap ∧ 2*k*(p-1)^t.length < s*p^t.length := by
  have hmin := fun a ha => (h a ha).1
  have hfac : ∀ a ∈ t, 2 ≤ a.1 ∧ 1 ≤ a.2 :=
    fun a ha => ⟨hp.trans (h a ha).1, (h a ha).2⟩
  refine ⟨lt_of_le_of_lt (Nat.mul_le_mul_left k ((prefixProductFloor hmin).trans (minProdLe hfac))) hcap, ?_⟩
  have hab' := upperForTrace hfac hab
  have hr := commonPrimeRatio hp hmin
  let D := (t.map fun a => a.1-1).prod
  refine lt_of_mul_lt_mul_right (a := D) ?_ (Nat.zero_le _)
  calc
    (2*k*(p-1)^t.length)*D = (2*k*D)*(p-1)^t.length := by ac_rfl
    _ < (s*(t.map Prod.fst).prod)*(p-1)^t.length :=
      Nat.mul_lt_mul_of_pos_right hab' (pow_pos (by omega) _)
    _ = s*((p-1)^t.length*(t.map Prod.fst).prod) := by ac_rfl
    _ ≤ s*(p^t.length*D) := Nat.mul_le_mul_left s hr
    _ = _ := by ac_rfl

/-- A homogeneous form of Bernoulli's inequality, valid for every positive p. -/
private theorem prefixBernoulli {p : ℕ} (hp : 0 < p) (m : ℕ) :
    p^(m+1) ≤ p*(p-1)^m + m*p^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : p - 1 + 1 = p := by omega
    have hmul := Nat.mul_le_mul_right (p-1) ih
    have hlo := Nat.mul_le_mul_left (m*p^m) (Nat.sub_le p 1)
    calc
      p^(m+1+1) = p^(m+1)*(p-1) + p^(m+1) := by
        rw [pow_succ p (m+1), ← Nat.mul_succ]
        exact congrArg (p^(m+1) * ·) hsplit.symm
      _ ≤ (p*(p-1)^m + m*p^m)*(p-1) + p^(m+1) := Nat.add_le_add_right hmul _
      _ = p*(p-1)^(m+1) + (m*p^m)*(p-1) + p^(m+1) := by rw [pow_succ (p-1)]; ring
      _ ≤ p*(p-1)^(m+1) + (m*p^m)*p + p^(m+1) := by omega
      _ = p*(p-1)^(m+1) + (m+1)*p^(m+1) := by rw [pow_succ p]; ring

/-- The scalar bound gives a finite prime loop whenever the prefix is deficient. -/
theorem prefixPrimeScalar {k s p m : ℕ} (hk : 0 < k) (hp : 2 ≤ p) (hm : 0 < m)
    (hu : 2*k*(p-1)^m < s*p^m) : p*(2*k-s) < 2*k*m := by
  by_cases hsk : s ≤ 2*k
  · have hb := Nat.mul_le_mul_left (2*k) (prefixBernoulli (by omega : 0 < p) m)
    have hscaled := Nat.mul_lt_mul_of_pos_left hu (by omega : 0 < p)
    have hsub := Nat.sub_add_cancel hsk
    have hsubst := congrArg (fun a : ℕ => a * p * p^m) hsub
    rw [pow_succ] at hb
    refine lt_of_mul_lt_mul_right (a := p^m) ?_ (Nat.zero_le _)
    nlinarith only [hb, hscaled, hsubst]
  · have hz : 2*k-s = 0 := by omega
    rw [hz, Nat.mul_zero]
    positivity

end OMA.WeirdSeven

namespace OMA.WeirdSeven.H3

private theorem eachPower_geom_succ (p i : ℕ) : geom p (i+1) = geom p i * p + 1 := by
  unfold geom
  rw [geom_sum_succ, Nat.mul_comm p]

private theorem eachPower_from_sound {k s p first r e j fuel : ℕ} {next : ℕ → ℕ → Bool}
    (hlo : j < e) (hhi : e ≤ j + fuel)
    (hprefix : ∀ i, 1 ≤ i → i ≤ e →
      k*p^i*first^r < cap ∧ s*geom p i < 2*(k*p^i))
    (hex : excluded (k*p^e) (s*geom p e) first r = false)
    (h : eachPower k s p first r next fuel (p^j) (geom p j) = true) :
    next (k*p^e) (s*geom p e) = true := by
  induction fuel generalizing j with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨hcap, hdef⟩ := hprefix (j+1) (by omega) (by omega)
    rw [eachPower, ← pow_succ, ← eachPower_geom_succ,
      if_neg (not_or_intro (not_le_of_gt hcap) (not_le_of_gt hdef)),
      Bool.and_eq_true] at h
    by_cases hlast : e = j+1
    · subst e
      simpa [hex] using h.1
    · exact ih (by omega) (by omega) h.2

/-- Recover the callback for any admissible exponent checked by the sixteen-step loop. -/
theorem eachPower_sound {k s p first r e : ℕ} {next : ℕ → ℕ → Bool}
    (hlo : 1 ≤ e) (hhi : e ≤ 16)
    (hprefix : ∀ i, 1 ≤ i → i ≤ e →
      k*p^i*first^r < cap ∧ s*geom p i < 2*(k*p^i))
    (hex : excluded (k*p^e) (s*geom p e) first r = false)
    (h : eachPower k s p first r next 16 1 1 = true) :
    next (k*p^e) (s*geom p e) = true := by
  apply eachPower_from_sound (j := 0) (fuel := 16) (by omega) (by omega) hprefix hex
  simpa [geom] using h

end OMA.WeirdSeven.H3

open ArithmeticFunction

namespace OMA.WeirdSeven

def Cover (D : Finset ℕ) (L H : ℕ) : Prop :=
  ∀ z, L ≤ z → z ≤ H → ∃ T ⊆ D, T.sum id = z

theorem Cover.mono {D D' : Finset ℕ} {L H : ℕ}
    (h : Cover D L H) (hsub : D ⊆ D') : Cover D' L H := by
  intro z hl hh
  obtain ⟨T, hT, hsum⟩ := h z hl hh
  exact ⟨T, hT.trans hsub, hsum⟩

theorem Cover.extend {D : Finset ℕ} {L H a : ℕ}
    (h : Cover D L H) (hfresh : a ∉ D) (hLH : L ≤ H)
    (hgap : a ≤ H - L + 1) : Cover (insert a D) L (H + a) := by
  intro z hl hh
  by_cases hlow : z ≤ H
  · exact h.mono (Finset.subset_insert a D) z hl hlow
  · obtain ⟨T, hT, hsum⟩ := h (z - a) (by omega) (by omega)
    have hnot : a ∉ T := fun ha => hfresh (hT ha)
    refine ⟨insert a T, Finset.insert_subset_insert _ hT, ?_⟩
    rw [Finset.sum_insert hnot, hsum, id_eq]
    omega

theorem pseudoOfExcessCover {D : Finset ℕ} {L H n E : ℕ} (hn : 0 < n)
    (hD : D ⊆ n.properDivisors) (h : Cover D L H)
    (hs : sigma 1 n = 2 * n + E) (hl : L ≤ E) (hh : E ≤ H) : n.Pseudoperfect := by
  obtain ⟨T, hT, hsum⟩ := h E hl hh
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hcomp := Finset.sum_sdiff (hT.trans hD) (f := id)
  rw [hsum] at hcomp
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hs
  simp only [id_eq] at hcomp
  omega

def coverGaps (width : ℕ) : List ℕ → Bool
  | [] => true
  | a :: as => decide (a ≤ width) && coverGaps (width + a) as

theorem Cover.extendList {D : Finset ℕ} {L H : ℕ} (h : Cover D L H) (hLH : L ≤ H)
    (as : List ℕ) (hd : as.Nodup) (hfresh : ∀ a ∈ as, a ∉ D)
    (hg : coverGaps (H - L + 1) as = true) :
    Cover (D ∪ as.toFinset) L (H + as.sum) := by
  induction as generalizing D H with
  | nil => simpa using h
  | cons a as ih =>
    rcases List.nodup_cons.mp hd with ⟨ha, hnd⟩
    have hag := hfresh a (by simp)
    simp only [coverGaps, Bool.and_eq_true, decide_eq_true_eq] at hg
    have hstep := h.extend hag hLH hg.1
    have hmore := ih hstep (by omega) hnd (fun x hx hmem => by
      rcases Finset.mem_insert.mp hmem with rfl | hmem
      · exact ha hx
      · exact hfresh x (List.mem_cons_of_mem _ hx) hmem) (by
        rw [show H + a - L + 1 = H - L + 1 + a by omega]
        exact hg.2)
    simpa [Finset.insert_union, Finset.union_insert, Nat.add_assoc] using hmore

end OMA.WeirdSeven

namespace OMA.WeirdSeven

private theorem scaledMiddle {L H t z : ℕ} (hstep : t ≤ H - L + 1) (hLH : L ≤ H)
    (lo hi : ℕ) (hlo : lo ≤ hi) (hzl : L + t * lo ≤ z) (hzh : z ≤ H + t * hi) :
    ∃ j, lo ≤ j ∧ j ≤ hi ∧ L + t * j ≤ z ∧ z ≤ H + t * j := by
  induction hi with
  | zero =>
    exact ⟨lo, le_rfl, hlo, hzl, by simpa [show lo = 0 by omega] using hzh⟩
  | succ k ih =>
    by_cases h : z ≤ H + t * k ∧ lo ≤ k
    · obtain ⟨j, h1, h2, h3, h4⟩ := ih h.2 h.1
      exact ⟨j, h1, by omega, h3, h4⟩
    · refine ⟨k+1, hlo, le_rfl, ?_, hzh⟩
      by_cases heq : lo = k+1
      · simpa [← heq] using hzl
      · rw [Nat.mul_succ]
        omega

theorem scaledIndex {L A S t z : ℕ}
    (hL : 1 ≤ L) (hA : 2*L ≤ A) (hSL : 2*L ≤ S) (gap : t*L ≤ A-2*L+1)
    (hzl : L ≤ z) (hzh : z ≤ A + t*S - L) :
    ∃ j, (j = 0 ∨ (L ≤ j ∧ j ≤ S-L) ∨ j = S) ∧ L + t*j ≤ z ∧ z ≤ A-L + t*j := by
  by_cases low : z ≤ A-L
  · exact ⟨0, Or.inl rfl, by simpa using hzl, by simpa using low⟩
  by_cases high : L + t*S ≤ z
  · exact ⟨S, Or.inr (Or.inr rfl), high, by omega⟩
  have ht : t ≤ t*L := by simpa using Nat.mul_le_mul_left t hL
  have split : t*S = t*(S-L) + t*L := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  obtain ⟨j, hlo, hhi, h1, h2⟩ := scaledMiddle (L := L) (H := A-L) (t := t) (z := z)
    (by omega) (by omega) L (S-L) (by omega) (by omega) (by omega)
  exact ⟨j, Or.inr (Or.inl ⟨hlo, hhi⟩), h1, h2⟩

theorem Cover.scaledChoice {D : Finset ℕ} {L S t j : ℕ} (h : Cover D L (S-L))
    (hS : D.sum id = S) (hj : j = 0 ∨ (L ≤ j ∧ j ≤ S-L) ∨ j = S) :
    ∃ U ⊆ D.image (t * ·), U.sum id = t*j := by
  by_cases ht : t = 0
  · exact ⟨∅, Finset.empty_subset _, by simp [ht]⟩
  obtain ⟨T, hT, hv⟩ : ∃ T ⊆ D, T.sum id = j := by
    rcases hj with rfl | ⟨hlo, hhi⟩ | rfl
    · exact ⟨∅, Finset.empty_subset _, by simp⟩
    · exact h j hlo hhi
    · exact ⟨D, le_rfl, hS⟩
  refine ⟨T.image (t * ·), Finset.image_mono _ hT, ?_⟩
  rw [Finset.sum_image (fun _ _ _ _ heq => Nat.eq_of_mul_eq_mul_left (by omega : 0 < t) heq)]
  simp only [id_eq]
  simpa [Finset.mul_sum] using congrArg (t * ·) hv

theorem Cover.addScaled {C D : Finset ℕ} {L A S t : ℕ}
    (hC : Cover C L (A-L)) (hD : Cover D L (S-L)) (hS : D.sum id = S)
    (hd : Disjoint C (D.image (t * ·))) (hL : 1 ≤ L) (hA : 2*L ≤ A)
    (hSL : 2*L ≤ S) (gap : t*L ≤ A-2*L+1) :
    Cover (C ∪ D.image (t * ·)) L (A+t*S-L) := by
  intro z hzl hzh
  obtain ⟨j, hj, h1, h2⟩ := scaledIndex hL hA hSL gap hzl hzh
  obtain ⟨T, hT, hv⟩ := hC (z - t*j) (by omega) (by omega)
  obtain ⟨U, hU, hu⟩ := hD.scaledChoice (t := t) hS hj
  exact ⟨T ∪ U, Finset.union_subset_union hT hU, by
    rw [Finset.sum_union (hd.mono hT hU), hv, hu]
    omega⟩

end OMA.WeirdSeven

open ArithmeticFunction

namespace OMA.WeirdSeven

/-- The sum of the first r powers, omitting p^r. -/
def blockPowSum (p r : ℕ) := ∑ i ∈ Finset.range r, p^i

private theorem blockPowSum_succ (p r : ℕ) :
    blockPowSum p (r+1) = blockPowSum p r + p^r := Finset.sum_range_succ ..

private theorem blockPowSum_pos (p r : ℕ) : 0 < blockPowSum p (r+1) := by
  have h := Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _)
    (show 0 ∈ Finset.range (r+1) by simp)
  exact Nat.succ_le_iff.mp (by simpa [blockPowSum] using h)

/-- All proper divisors of k in the layers from 0 to r. -/
def primeBlocks (k p r : ℕ) :=
  (Finset.range (r+1)).biUnion (fun i => k.properDivisors.image (p^i * ·))

/-- Add the full divisor k in the first j layers. -/
def withBlockTops (k p e j : ℕ) :=
  primeBlocks k p e ∪ (Finset.range j).image (fun i => p^i*k)

private theorem memPrimeBlocks {k p r x : ℕ} : x ∈ primeBlocks k p r ↔
    ∃ i ≤ r, ∃ d ∈ k.properDivisors, p^i * d = x := by
  simp only [primeBlocks, Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff, Finset.mem_image]

private theorem blockValuation {p k d : ℕ} (hp : p.Prime) (hc : p.Coprime k)
    (hk : 0 < k) (hd : d ∣ k) (i : ℕ) : (p^i * d).factorization p = i := by
  have hnd : ¬p ∣ d := hp.coprime_iff_not_dvd.mp (hc.coprime_dvd_right hd)
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (Nat.pos_of_dvd_of_pos hd hk).ne',
    Finsupp.add_apply, Nat.factorization_pow_self hp, Nat.factorization_eq_zero_of_not_dvd hnd,
    Nat.add_zero]

theorem primeBlocks_disjoint_next {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hc : p.Coprime k) (r : ℕ) :
    Disjoint (primeBlocks k p r) (k.properDivisors.image (p^(r+1) * ·)) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi,d,hd,rfl⟩ := memPrimeBlocks.mp hx
  obtain ⟨v,hv,heq⟩ := Finset.mem_image.mp hy
  have h := congrArg (fun n : ℕ => n.factorization p) heq
  simp only [blockValuation hp hc hk (Nat.mem_properDivisors.mp hv).1,
    blockValuation hp hc hk (Nat.mem_properDivisors.mp hd).1] at h
  omega

theorem blockTop_fresh {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (hc : p.Coprime k)
    (e j : ℕ) : p^j * k ∉ withBlockTops k p e j := by
  intro hx
  rcases Finset.mem_union.mp hx with h | h
  · obtain ⟨i,hi,d,hd,heq⟩ := memPrimeBlocks.mp h
    have v := congrArg (fun n : ℕ => n.factorization p) heq
    simp only [blockValuation hp hc hk (Nat.mem_properDivisors.mp hd).1,
      blockValuation hp hc hk dvd_rfl] at v
    subst i
    have := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos j) heq
    have := (Nat.mem_properDivisors.mp hd).2
    omega
  · obtain ⟨i,hi,heq⟩ := Finset.mem_image.mp h
    have v := congrArg (fun n : ℕ => n.factorization p) heq
    simp only [blockValuation hp hc hk dvd_rfl] at v
    exact (Finset.mem_range.mp hi).ne v

theorem primeBlocks_subset_proper {k p e : ℕ} (hp : p.Prime) :
    primeBlocks k p e ⊆ (k*p^e).properDivisors := by
  intro x hx
  obtain ⟨i,hi,d,hd,rfl⟩ := memPrimeBlocks.mp hx
  obtain ⟨hdk,hlt⟩ := Nat.mem_properDivisors.mp hd
  rw [mul_comm k]
  exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul (pow_dvd_pow p hi) hdk,
    (Nat.mul_lt_mul_of_pos_left hlt (pow_pos hp.pos i)).trans_le
      (Nat.mul_le_mul_right k (Nat.pow_le_pow_right hp.pos hi))⟩

theorem withBlockTops_subset_proper {k p e : ℕ} (hp : p.Prime) (hk : 0 < k) :
    withBlockTops k p e e ⊆ (k*p^e).properDivisors := by
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · exact primeBlocks_subset_proper hp h
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    have h := Finset.mem_range.mp hi
    rw [mul_comm k]
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul (pow_dvd_pow p h.le) dvd_rfl,
      Nat.mul_lt_mul_of_pos_right ((pow_right_strictMono₀ hp.one_lt) h) hk⟩


private theorem primeBlocksCover {p k S L e : ℕ}
    (hp : p.Prime) (hk : 0 < k) (hc : p.Coprime k)
    (hL : 1 ≤ L) (hS : 2*L ≤ S) (hsum : k.properDivisors.sum id = S)
    (hbase : Cover k.properDivisors L (S-L))
    (hgap : ∀ i < e, p^(i+1)*L ≤ S*blockPowSum p (i+1) - 2*L + 1) :
    Cover (primeBlocks k p e) L (S*blockPowSum p (e+1)-L) := by
  induction e with
  | zero => simpa [primeBlocks, blockPowSum] using hbase
  | succ e ih =>
    have hold := ih fun i hi => hgap i (by omega)
    have ha : S ≤ S * blockPowSum p (e+1) := Nat.le_mul_of_pos_right S (blockPowSum_pos p e)
    have hnew := hold.addScaled hbase hsum (primeBlocks_disjoint_next hp hk hc e) hL
      (hS.trans ha) hS (hgap e (by omega))
    rw [primeBlocks, Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
    change Cover (primeBlocks k p e ∪ _) L _
    rw [blockPowSum_succ p (e+1), Nat.mul_add, Nat.mul_comm S (p^(e+1))]
    exact hnew

private theorem blockTopCover {p k S L e j : ℕ} (hp : p.Prime) (hk : 0 < k) (hc : p.Coprime k)
    (hS : 2*L ≤ S)
    (hbase : Cover (primeBlocks k p e) L (S*blockPowSum p (e+1)-L))
    (hgap : ∀ i < j, k*p^i ≤ S*blockPowSum p (e+1) + k*blockPowSum p i - 2*L + 1) :
    Cover (withBlockTops k p e j) L
      (S*blockPowSum p (e+1) + k*blockPowSum p j - L) := by
  induction j with
  | zero => simpa [withBlockTops, blockPowSum] using hbase
  | succ j ih =>
    have hold := ih fun i hi => hgap i (by omega)
    have hA : 2*L ≤ S*blockPowSum p (e+1) :=
      hS.trans (Nat.le_mul_of_pos_right S (blockPowSum_pos p e))
    have hg := hgap j (by omega)
    rw [mul_comm k (p^j)] at hg
    have hnew := hold.extend (blockTop_fresh hp hk hc e j) (by omega) (by omega)
    rw [withBlockTops, Finset.range_add_one, Finset.image_insert, Finset.union_insert]
    change Cover (insert _ (withBlockTops k p e j)) L _
    rw [blockPowSum_succ p j, Nat.mul_add, Nat.mul_comm k (p^j)]
    convert hnew using 1
    omega

/-- Extend a middle interval of subset sums from the proper divisors of k to
those of k*p^e. The two gap hypotheses correspond to adding all scaled
copies of the original proper divisors and then the missing copies of k. -/
theorem coverPrimePowerBlocks {k p e L S : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hc : p.Coprime k) (hsigma : sigma 1 k = S+k) (hL : 1 ≤ L)
    (hS : 2*L ≤ S) (hbase : Cover k.properDivisors L (S-L))
    (hblocks : ∀ i < e, p^(i+1)*L ≤ S*blockPowSum p (i+1) - 2*L + 1)
    (htops : ∀ j < e, k*p^j ≤ S*blockPowSum p (e+1) + k*blockPowSum p j - 2*L + 1) :
    Cover (k*p^e).properDivisors L (sigma 1 (k*p^e)-k*p^e-L) := by
  have hsum : k.properDivisors.sum id = S := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsigma
    exact Nat.add_right_cancel hsigma
  have h := primeBlocksCover hp hk hc hL hS hsum hbase hblocks
  have result := (blockTopCover hp hk hc hS h htops).mono (withBlockTops_subset_proper hp hk)
  have heq : sigma 1 (k*p^e) =
      S*blockPowSum p (e+1) + k*blockPowSum p e + k*p^e := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (hc.symm.pow_right e),
      sigma_one_apply_prime_pow hp, hsigma]
    change (S+k) * blockPowSum p (e+1) = _
    rw [blockPowSum_succ]
    ring
  rw [heq, Nat.add_sub_cancel]
  exact result

end OMA.WeirdSeven

open ArithmeticFunction
namespace OMA.WeirdSeven

private theorem powerLeBlock {p i r : ℕ} (hi : i < r) : p^i ≤ blockPowSum p r := by
  exact Finset.single_le_sum (f := fun j => p^j) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr hi)

private theorem scaleSlack {A B L t : ℕ} (hL : 1 ≤ L) (h : A+2*L ≤ B+1)
    (ht : 0<t) : t*A+2*L ≤ t*B+1 := by
  have slack : 2*L - 1 + 1 = 2*L := by omega
  have a : A+(2*L-1) ≤ B := by omega
  have m := Nat.mul_le_mul_left t a
  have w := Nat.le_mul_of_pos_left (2*L-1) ht
  rw [Nat.mul_add] at m
  omega

theorem coverPrimePowerScalar {k p e L S : ℕ} (hp : p.Prime) (hk : 0<k)
    (hc : p.Coprime k) (hs : sigma 1 k = S+k) (hL : 1≤L) (hS : 2*L≤S)
    (base : Cover k.properDivisors L (S-L))
    (small : p*L+2*L ≤ S+1) (large : k+2*L ≤ p*S+1) :
    Cover (k*p^e).properDivisors L (sigma 1 (k*p^e)-k*p^e-L) := by
  apply coverPrimePowerBlocks hp hk hc hs hL hS base
  · intro i hi
    have h := scaleSlack hL small (pow_pos hp.pos i)
    have le := Nat.mul_le_mul_left S (powerLeBlock (p:=p) (Nat.lt_succ_self i))
    rw [pow_succ]
    rw [← Nat.mul_assoc] at h
    rw [Nat.mul_comm S (p^i)] at le
    change p^i*S ≤ S*blockPowSum p (i+1) at le
    omega
  · intro j hj
    have h := scaleSlack hL large (pow_pos hp.pos j)
    have le := Nat.mul_le_mul_left S (powerLeBlock (p:=p) (show j+1 < e+1 by omega))
    rw [pow_succ, Nat.mul_comm S (_*_), Nat.mul_assoc] at le
    rw [Nat.mul_comm (p^j) k] at h
    omega

end OMA.WeirdSeven

open ArithmeticFunction

namespace OMA.WeirdSeven.H3


theorem scalarRange_at {L k s lo hi q}
    (h : scalarRange L k s lo hi = true) (hl : lo ≤ q) (hh : q ≤ hi) :
    scalarRange L k s q q = true := by
  simp only [scalarRange, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨⟨h.1.1, (Nat.add_le_add_right (Nat.mul_le_mul_right L hh) _).trans h.1.2⟩,
    h.2.trans (Nat.add_le_add_right (Nat.mul_le_mul_right (s-k) hl) _)⟩

theorem repeatedOK_sound {k s L q e} (hq : 0 < q)
    (hfit : k*q^e < cap) (hab : 2*(k*q^e) < s*geomExec q e)
    (hprev : ∀ i < e, s*geomExec q i < 2*k*q^i)
    {fuel j : ℕ} (hj : j<e) (hf : e≤j+fuel)
    (ok : repeatedOK L k s q fuel (q^j) (geomExec q j) = true) :
    scalarRange L k s q q = true ∧ 2*(k*q^e)+L ≤ s*geomExec q e := by
  induction fuel generalizing j with
  | zero => omega
  | succ f ih =>
    have hpow := Nat.pow_le_pow_right hq (show j+1 ≤ e by omega)
    have hsmall := (Nat.mul_le_mul_left k hpow).trans_lt hfit
    have hweak := hprev j hj
    rw [repeatedOK, ← pow_succ, ← show geomExec q (j+1) = geomExec q j*q+1 from rfl] at ok
    rw [if_neg (by omega)] at ok
    by_cases hj' : j+1=e
    · subst e
      rw [if_pos hab, Bool.and_eq_true, decide_eq_true_eq] at ok
      exact ok
    · have hnext := hprev (j+1) (by omega)
      rw [if_neg (by simpa only [← Nat.mul_assoc] using not_lt_of_ge hnext.le)] at ok
      exact ih (by omega : j+1<e) (by omega) ok

theorem terminalOK_sound {k s L first q e : ℕ}
    (ok : terminalOK L k s first = true) (hq : 1 < q) (hfirst : first ≤ q)
    (he : 1 ≤ e) (he9 : e ≤ 9) (hfit : k*q^e < cap)
    (hab : 2*(k*q^e) < s*geomExec q e)
    (hprev : ∀ i < e, s*geomExec q i < 2*k*q^i)
    (hsup : 2*k*(q-1)<s*q) :
    scalarRange L k s q q = true ∧ 2*(k*q^e)+L ≤ s*geomExec q e := by
  have hd : s<2*k := by simpa [geomExec] using hprev 0 (by omega)
  unfold terminalOK at ok
  simp only [if_neg (not_le_of_gt hd), Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at ok
  rcases ok with ⟨hlinear,hrepeat⟩
  by_cases heq : e=1
  · subst e
    simp only [geomExec, one_mul, pow_one] at hfit hab ⊢
    have ⟨hq1,hq2,hex⟩ := terminalLinearBounds hd (by simpa [Nat.mul_assoc] using hab) hfit
    have hhi := le_min hq1 hq2
    rcases hlinear with h | ⟨good,large⟩
    · omega
    · refine ⟨scalarRange_at good hfirst hhi, ?_⟩
      have h := Nat.mul_le_mul_right (2*k-s) hhi
      rw [Nat.mul_comm (2*k-s)] at hex
      rw [Nat.mul_assoc] at hex
      omega
  · have h1 : s*(q+1)<2*k*q := by simpa [geomExec] using hprev 1 (by omega)
    have ⟨_,hupper,hqeq⟩ := terminalRepeatedBounds hd h1 hsup
    have hsmall := (Nat.mul_le_mul_left k (Nat.pow_le_pow_right (by omega : 0<q)
      (show 2≤e by omega))).trans_lt hfit
    rw [pow_two, ← Nat.mul_assoc] at hsmall
    have hadd : s+(2*k-s)=2*k := by omega
    rw [←hqeq] at hrepeat
    rcases hrepeat with h | check
    · omega
    · apply repeatedOK_sound (j:=1) (fuel:=8) (by omega) hfit hab hprev (by omega) (by omega)
      simpa [geomExec] using check

theorem geomExec_eq_geom (q e : ℕ) : geomExec q e = geom q e := by
  induction e with
  | zero => simp [geomExec, geom]
  | succ e ih =>
    rw [geomExec, ih]
    unfold geom
    rw [geom_sum_succ (n := e+1), Nat.mul_comm q]

theorem sigma_mul_lastPower {q k : ℕ} (hp : q.Prime) (hc : q.Coprime k) (e : ℕ) :
    sigma 1 (k*q^e) = sigma 1 k * geomExec q e := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (hc.symm.pow_right e),
    sigma_one_apply_prime_pow hp, geomExec_eq_geom, geom]

theorem terminalUpper_of_abundant {k s q e : ℕ} (hq : 1 < q)
    (hab : 2*(k*q^e) < s*geomExec q e) : 2*k*(q-1) < s*q := by
  have hg : geomExec q e*(q-1) ≤ q^e*q := by
    rw [geomExec_eq_geom, geom, geom_sum_mul_of_one_le (by omega : 1 ≤ q), pow_succ]
    exact Nat.sub_le _ _
  have h1 := Nat.mul_lt_mul_of_pos_right hab (Nat.sub_pos_of_lt hq)
  have h2 := Nat.mul_le_mul_left s hg
  have h3 : (2*k*(q-1))*q^e < (s*q)*q^e := by
    calc
      _ = (2*(k*q^e))*(q-1) := by ring
      _ < (s*geomExec q e)*(q-1) := h1
      _ ≤ _ := by simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h2
  exact Nat.lt_of_mul_lt_mul_right h3

theorem terminalPseudo {k q e s L first : ℕ} (ok : terminalOK L k s first = true)
    (hk : 0 < k) (hs : sigma 1 k = s) (hp : q.Prime) (hc : q.Coprime k)
    (hfirst : first ≤ q) (he : 1 ≤ e) (he9 : e ≤ 9) (hfit : k*q^e < cap)
    (hab : 2*(k*q^e) < sigma 1 (k*q^e))
    (hprev : ∀ i < e, sigma 1 (k*q^i) < 2*(k*q^i)) (hL : 1 ≤ L)
    (base : Cover k.properDivisors L (s-k-L)) : (k*q^e).Pseudoperfect := by
  have hsig (i : ℕ) : sigma 1 (k*q^i) = s*geomExec q i := by
    rw [sigma_mul_lastPower hp hc, hs]
  have ha := hab
  rw [hsig] at ha
  have hpre (i : ℕ) (hi : i < e) : s*geomExec q i < 2*k*q^i := by
    simpa only [hsig, Nat.mul_assoc] using hprev i hi
  have ⟨hscalar, hlarge⟩ := terminalOK_sound ok hp.one_lt hfirst he he9 hfit ha hpre
    (terminalUpper_of_abundant hp.one_lt ha)
  simp only [scalarRange, Bool.and_eq_true, decide_eq_true_eq] at hscalar
  have hks : k ≤ s := by
    rw [← hs, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hcov := coverPrimePowerScalar (e := e) hp hk hc (hs.trans (Nat.sub_add_cancel hks).symm)
    hL hscalar.1.1 base hscalar.1.2 hscalar.2
  have hkdef : s < 2*k := by simpa [geomExec] using hpre 0 (by omega)
  have hkn : k ≤ k*q^e := Nat.le_mul_of_pos_right k (pow_pos hp.pos _)
  rw [← hsig] at hlarge
  apply pseudoOfExcessCover (E := sigma 1 (k*q^e)-2*(k*q^e))
    (Nat.mul_pos hk (pow_pos hp.pos _)) (fun _ hx => hx) hcov
  all_goals omega

end OMA.WeirdSeven.H3

open ArithmeticFunction

namespace OMA.WeirdSeven.H3

theorem sigmaLower (k : ℕ) : k ≤ sigma 1 k := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

/-- A partial prime power in a primitive number is deficient whenever a
further power or a nontrivial cofactor remains. -/
theorem intermediateDef {k p e R n s : ℕ} (hk : 0 < k) (hp : p.Prime)
    (hc : p.Coprime k) (hR : 0 < R) (hn : n = k*p^e*R)
    (hs : s = sigma 1 k) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (i : ℕ) (hi : i ≤ e) (hproper : i < e ∨ 1 < R) :
    s*geom p i < 2*(k*p^i) := by
  have hdvd : k*p^i ∣ k*p^e := Nat.mul_dvd_mul dvd_rfl (pow_dvd_pow p hi)
  have hpos : 0 < k*p^e := Nat.mul_pos hk (pow_pos hp.pos e)
  have hlt : k*p^i < k*p^e*R := by
    rcases hproper with hi' | hR'
    · exact (Nat.mul_lt_mul_of_pos_left ((pow_right_strictMono₀ hp.one_lt) hi') hk).trans_le
        (Nat.le_mul_of_pos_right _ hR)
    · exact (Nat.le_of_dvd hpos hdvd).trans_lt (lt_mul_of_one_lt_right hpos hR')
  have hm : k*p^i ∈ n.properDivisors := by
    rw [hn, Nat.mem_properDivisors]
    exact ⟨hdvd.trans (dvd_mul_right _ _), hlt⟩
  have hdef := hprim (k*p^i) hm
  have h : sigma 1 (k*p^i) < 2*(k*p^i) := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at hdef
    omega
  rwa [sigma_mul_lastPower hp hc, geomExec_eq_geom, ← hs] at h

end OMA.WeirdSeven.H3

open ArithmeticFunction
namespace OMA.WeirdSeven.H3

theorem h3SigmaAppend (s t : List (ℕ × ℕ)) :
    factSigma (s ++ t) = factSigma s * factSigma t := by
  induction s with
  | nil => simp [factSigma]
  | cons a s ih => rcases a with ⟨p,e⟩; simp [factSigma, ih, mul_assoc]

theorem h3PrimeIn {fs : List (ℕ × ℕ)} (h : factValid fs = true) {a} (ha : a∈fs) :
    a.1.Prime := by
  induction fs with
  | nil => simp at ha
  | cons pe fs ih =>
    obtain ⟨p,e⟩ := pe
    simp only [factValid, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp ha with rfl | mem
    · exact h.1.1
    · exact ih h.2 mem

private theorem liveFrom {k s first : ℕ} {rest : List (ℕ×ℕ)} (low : 2 ≤ first)
    (h : ∀ a∈rest, first ≤ a.1 ∧ 1 ≤ a.2) (size : k*factValue rest < cap)
    (ab : 2*(k*factValue rest) < s*factSigma rest) :
    excluded k s first rest.length = false := by
  obtain ⟨u,v⟩ := prefixCut low h size ab
  simp [excluded, Nat.not_le_of_lt u, Nat.not_le_of_lt v]

theorem advancePrime (pre tail : List (ℕ×ℕ)) {L n p e lo sentinel : ℕ}
    {ps : List ℕ} {next : ℕ→ℕ→ℕ→List ℕ→Bool}
    (value : factValue (pre ++ (p,e)::tail) = n)
    (valid : factValid (pre ++ (p,e)::tail) = true) (small : n<cap)
    (ab : n.Abundant) (primitive : ∀ d∈n.properDivisors,d.Deficient)
    (hL : 1≤L) (low2 : 2≤lo) (lp : lo≤p) (ex : 1≤e ∧ e≤16)
    (tails : ∀ a∈tail,p<a.1 ∧ 1≤a.2) (nonempty : tail ≠ [])
    (ha : Atlas lo sentinel ps)
    (cover : Cover (factValue pre).properDivisors L (factSigma pre-factValue pre-L))
    (check : eachPrime L (factValue pre) (factSigma pre) tail.length sentinel next ps = true) :
    ∃ post : List ℕ, Atlas (p+1) sentinel post ∧
      let pre' := pre ++ [(p,e)]
      Cover (factValue pre').properDivisors L (factSigma pre'-factValue pre'-L) ∧
      next (factValue pre') (factSigma pre') (post.headD sentinel) post = true := by
  obtain ⟨hv, hrest, cop⟩ := factValid_append_split valid
  have pr := h3PrimeIn hrest (List.mem_cons_self (a := (p,e)) (l := tail))
  change p.Prime at pr
  have cp : p.Coprime (factValue pre) := by
    apply Nat.Coprime.symm
    apply cop.coprime_dvd_right
    exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega : e ≠ 0)) _
  have sn := sigmaFact _ valid
  rw [value] at sn
  have abundance : 2*n < factSigma (pre ++ (p,e)::tail) := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at sn
    unfold Nat.Abundant at ab
    omega
  have val := value
  rw [factValue_append_factors] at val
  have sizeA : factValue pre * factValue ((p,e)::tail) < cap := val ▸ small
  have abA : 2*(factValue pre * factValue ((p,e)::tail)) <
      factSigma pre * factSigma ((p,e)::tail) := by
    rw [val, ← h3SigmaAppend]; exact abundance
  have live (a) (la : lo≤a) (ap : a≤p) :
      excluded (factValue pre) (factSigma pre) a (tail.length+1) = false := by
    apply liveFrom (rest := (p,e)::tail) (low2.trans la) _ sizeA abA
    intro b hb
    rcases List.mem_cons.mp hb with rfl | h
    · exact ⟨ap, ex.1⟩
    · exact ⟨ap.trans (tails b h).1.le, (tails b h).2⟩
  obtain ⟨post, pa, powOk⟩ := eachPrime_sound ha pr lp live check
  let first := post.headD sentinel
  have first2 : 2 ≤ first := by
    cases post with
    | nil => change 2 ≤ sentinel; have := pa.le_sentinel; omega
    | cons x l => change 2 ≤ x; have := (pa.bounds x (by simp)).1; omega
  have tv := hrest
  simp only [factValid, Bool.and_eq_true, decide_eq_true_eq] at tv
  have ht (b) (mem : b∈tail) : first ≤ b.1 ∧ 1 ≤ b.2 :=
    ⟨pa.head_le (h3PrimeIn tv.2 mem) (tails b mem).1, (tails b mem).2⟩
  have tailBig := factValue_one_lt_of_nonempty tv.2 (fun b mem => (tails b mem).2) nonempty
  have sizeB : (factValue pre * p^e)*factValue tail < cap := by
    simpa [factValue, Nat.mul_assoc] using sizeA
  have abB : 2*((factValue pre*p^e)*factValue tail) <
      (factSigma pre*geom p e)*factSigma tail := by simpa [factValue, factSigma, Nat.mul_assoc] using abA
  have missed := liveFrom first2 ht sizeB abB
  obtain ⟨minSize,_⟩ := prefixCut first2 ht sizeB abB
  have eqn : n = factValue pre*p^e*factValue tail := by simpa [factValue, Nat.mul_assoc] using val.symm
  have hk := factValue_pos_of_valid hv
  have hs := sigmaFact pre hv
  have prefixOk (i) (_ : 1 ≤ i) (ie : i ≤ e) :
      factValue pre*p^i*first^tail.length < cap ∧
      factSigma pre*geom p i < 2*(factValue pre*p^i) := by
    refine ⟨?_, intermediateDef hk pr cp (by omega) eqn hs.symm primitive i ie (Or.inr tailBig)⟩
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right pr.pos ie))) minSize
  have hit := eachPower_sound ex.1 ex.2 prefixOk missed powOk
  simp only [Bool.and_eq_true] at hit
  obtain ⟨sc, nx⟩ := hit
  simp only [scalarRange, Bool.and_eq_true, decide_eq_true_eq] at sc
  have hks : factValue pre ≤ factSigma pre := hs ▸ sigmaLower _
  have hs' : sigma 1 (factValue pre) = (factSigma pre-factValue pre)+factValue pre := by omega
  have cover' := coverPrimePowerScalar (e:=e) pr hk cp hs' hL sc.1.1 cover sc.1.2 sc.2
  have ss := sigma_mul_lastPower pr cp e
  rw [hs, geomExec_eq_geom] at ss
  rw [ss] at cover'
  refine ⟨post, pa, ?_⟩
  simpa [factValue_append_factors, h3SigmaAppend, factValue, factSigma] using And.intro cover' nx

end OMA.WeirdSeven.H3

open ArithmeticFunction OMA.WeirdSeven OMA.WeirdSeven.H3
namespace OMA.WeirdSix.H1

def primeUpper (n : ℕ) : ℕ := if n = 205 then 204 else n

def terminalSixOK (L k s first : ℕ) : Bool :=
  if 2*k ≤ s then true else
    let d := 2*k-s
    let hi := primeUpper (min ((s-1)/d) ((cap-1)/k))
    let q := s/d+1
    (decide (hi < first) || (scalarRange L k s first hi && decide (hi*d+L ≤ s))) &&
    (decide (q < first ∨ 2*k ≤ q*d ∨ cap ≤ k*q*q) ||
      repeatedOK L k s q 12 q (q+1))

theorem terminalSixOK_sound {k s L first q e : ℕ}
    (ok : terminalSixOK L k s first = true) (hq : 1 < q) (hn205 : q ≠ 205) (hfirst : first ≤ q)
    (he : 1 ≤ e) (he13 : e ≤ 13) (hfit : k*q^e < cap)
    (hab : 2*(k*q^e) < s*geomExec q e)
    (hprev : ∀ i < e, s*geomExec q i < 2*k*q^i)
    (hsup : 2*k*(q-1)<s*q) :
    scalarRange L k s q q = true ∧ 2*(k*q^e)+L ≤ s*geomExec q e := by
  have hd : s<2*k := by simpa [geomExec] using hprev 0 (by omega)
  unfold terminalSixOK at ok
  simp only [if_neg (not_le_of_gt hd), Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at ok
  rcases ok with ⟨hlinear,hrepeat⟩
  by_cases heq : e=1
  · subst e
    simp only [geomExec, one_mul, pow_one] at hfit hab ⊢
    have ⟨hq1,hq2,hex⟩ := terminalLinearBounds hd (by simpa [Nat.mul_assoc] using hab) hfit
    have raw := le_min hq1 hq2
    have hhi : q ≤ primeUpper (min ((s-1)/(2*k-s)) ((cap-1)/k)) := by
      unfold primeUpper
      split <;> omega
    rcases hlinear with h | ⟨good,large⟩
    · omega
    · refine ⟨scalarRange_at good hfirst hhi, ?_⟩
      have h := Nat.mul_le_mul_right (2*k-s) hhi
      rw [Nat.mul_comm (2*k-s)] at hex
      rw [Nat.mul_assoc] at hex
      omega
  · have h1 : s*(q+1)<2*k*q := by simpa [geomExec] using hprev 1 (by omega)
    have ⟨_,hupper,hqeq⟩ := terminalRepeatedBounds hd h1 hsup
    have hsmall := (Nat.mul_le_mul_left k (Nat.pow_le_pow_right (by omega : 0<q)
      (show 2≤e by omega))).trans_lt hfit
    rw [pow_two, ← Nat.mul_assoc] at hsmall
    have hadd : s+(2*k-s)=2*k := by omega
    rw [←hqeq] at hrepeat
    rcases hrepeat with h | check
    · omega
    · apply repeatedOK_sound (j:=1) (fuel:=12) (by omega) hfit hab hprev (by omega) (by omega)
      simpa [geomExec] using check

theorem terminalSixPseudo {k q e s L first : ℕ} (ok : terminalSixOK L k s first = true)
    (hk : 0 < k) (hs : sigma 1 k = s) (hp : q.Prime) (hc : q.Coprime k)
    (hfirst : first ≤ q) (he : 1 ≤ e) (he13 : e ≤ 13) (hfit : k*q^e < cap)
    (hab : 2*(k*q^e) < sigma 1 (k*q^e))
    (hprev : ∀ i < e, sigma 1 (k*q^i) < 2*(k*q^i)) (hL : 1 ≤ L)
    (base : Cover k.properDivisors L (s-k-L)) : (k*q^e).Pseudoperfect := by
  have hsig (i : ℕ) : sigma 1 (k*q^i) = s*geomExec q i := by
    rw [sigma_mul_lastPower hp hc, hs]
  have ha := hab
  rw [hsig] at ha
  have hpre (i : ℕ) (hi : i < e) : s*geomExec q i < 2*k*q^i := by
    simpa only [hsig, Nat.mul_assoc] using hprev i hi
  have hn205 : q ≠ 205 := by rintro rfl; norm_num at hp
  have ⟨hscalar, hlarge⟩ := terminalSixOK_sound ok hp.one_lt hn205 hfirst he he13 hfit ha hpre
    (terminalUpper_of_abundant hp.one_lt ha)
  simp only [scalarRange, Bool.and_eq_true, decide_eq_true_eq] at hscalar
  have hks : k ≤ s := by
    rw [← hs, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hcov := coverPrimePowerScalar (e := e) hp hk hc (hs.trans (Nat.sub_add_cancel hks).symm)
    hL hscalar.1.1 base hscalar.1.2 hscalar.2
  have hkdef : s < 2*k := by simpa [geomExec] using hpre 0 (by omega)
  have hkn : k ≤ k*q^e := Nat.le_mul_of_pos_right k (pow_pos hp.pos _)
  rw [← hsig] at hlarge
  apply pseudoOfExcessCover (E := sigma 1 (k*q^e)-2*(k*q^e))
    (Nat.mul_pos hk (pow_pos hp.pos _)) (fun _ hx => hx) hcov
  all_goals omega

def afterFourSixOK (L k s sentinel : ℕ) (ps : List ℕ) : Bool :=
  decide (2*k ≤ s) || eachPrime L k s 1 sentinel
    (fun u v first _ => terminalSixOK L u v first) ps

theorem afterFourSixSound (pre : List (ℕ×ℕ)) {n L lo sentinel t q et eq : ℕ}
    {ps : List ℕ} (atlas : Atlas lo sentinel ps)
    (value : factValue (pre ++ [(t,et),(q,eq)]) = n)
    (valid : factValid (pre ++ [(t,et),(q,eq)]) = true)
    (small : n < cap) (ab : n.Abundant) (primitive : ∀ d ∈ n.properDivisors, d.Deficient)
    (hL : 1 ≤ L) (hlo : 2 ≤ lo) (order : lo ≤ t ∧ t < q)
    (exp : 1≤et ∧ et≤16 ∧ 1≤eq ∧ eq≤13)
    (cover : Cover (factValue pre).properDivisors L (factSigma pre-factValue pre-L))
    (check : afterFourSixOK L (factValue pre) (factSigma pre) sentinel ps = true) :
    n.Pseudoperfect := by
  obtain ⟨hlt,htq⟩ := order
  obtain ⟨ht0,ht16,hq0,hq13⟩ := exp
  have posExp : ∀ a ∈ [(t,et),(q,eq)], 0 < a.2 := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> assumption
  have hdef := prefixSigmaLt value valid posExp (by simp) primitive
  simp only [afterFourSixOK, Bool.or_eq_true, decide_eq_true_eq] at check
  have htCheck := check.resolve_left (not_le_of_gt hdef)
  have tTail : ∀ a ∈ [(q,eq)], t < a.1 ∧ 1 ≤ a.2 := by
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact ⟨htq,hq0⟩
  let pre2 := pre ++ [(t,et)]
  obtain ⟨post, atlasU, coverU, checkU⟩ := advancePrime pre [(q,eq)]
    (next := fun x y first _ => terminalSixOK L x y first)
    value valid small ab primitive hL hlo hlt ⟨ht0,ht16⟩ tTail (by simp)
    atlas cover htCheck
  have valueU : factValue (pre2 ++ [(q,eq)]) = n := by simpa [pre2] using value
  have validU : factValid (pre2 ++ [(q,eq)]) = true := by simpa [pre2] using valid
  have ⟨hv, h1, hcop⟩ := factValid_append_split validU
  have hp : q.Prime := by simpa [factValid, factValue] using h1
  have hc : q.Coprime (factValue pre2) := (Nat.coprime_pow_left_iff hq0 _ _).mp
    (by simpa [factValue] using hcop.symm)
  have hk := factValue_pos_of_valid hv
  have hs := sigmaFact pre2 hv
  have hn : factValue pre2*q^eq = n := by simpa [factValue_append_factors, factValue] using valueU
  have abundance : 2*n < sigma 1 n := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Abundant at ab
    omega
  rw [← hn]
  apply terminalSixPseudo (s := factSigma pre2) checkU hk hs hp hc (atlasU.head_le hp htq)
    hq0 hq13 (hn ▸ small) (hn ▸ abundance) _ hL coverU
  intro i hi
  rw [sigma_mul_lastPower hp hc, geomExec_eq_geom, hs]
  exact intermediateDef (R:=1) (n:=n) hk hp hc (by decide) (by simpa using hn.symm)
    hs.symm primitive i hi.le (Or.inl hi)

end OMA.WeirdSix.H1

/- Connect the six-prime row certificates to the odd primitive-abundant leaf. -/

open ArithmeticFunction OMA.WeirdSeven OMA.WeirdSeven.SixOne OMA.WeirdSeven.H3
namespace OMA.WeirdSix.H1

abbrev SixLinear (b r s : ℕ) : Prop :=
  b = 1 → ((r=7 ∧ s≤41) ∨ (r=11 ∧ s≤19) ∨ (r=13 ∧ s=17))

abbrev SixTableFor (T : TailTest) (lower : ℕ → ℕ → ℕ → ℕ) (atlas : List ℕ) : Prop :=
  ∀ b r s : ℕ, 1 ≤ b → b ≤ 23 → (r,s) ∈ sixOnePrefixes → SixLinear b r s →
    let ps := atlas.dropWhile (fun p => decide (p ≤ s))
    sixRowB T (lower b r s) r s b (ps.headD 3000) ps = true

abbrev SixInitialFor (lower : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ b c d r s : ℕ, 1 ≤ b → 1 ≤ c → 1 ≤ d → (r,s) ∈ sixOnePrefixes → SixLinear b r s →
    let k := 3*5^b*r^c*s^d
    let L := lower b r s
    Cover k.properDivisors L (sigma 1 k - k - L)

abbrev SixAtlasFor (atlas : List ℕ) : Prop :=
  ∀ {s : ℕ}, 11 ≤ s ∧ s < 3000 →
    Atlas (s+1) 3000 (atlas.dropWhile (fun p => decide (p ≤ s)))

abbrev SixTailSound (T : TailTest) : Prop :=
  ∀ (pre : List (ℕ×ℕ)) {n L lo sentinel t q et eq : ℕ} {ps : List ℕ},
    Atlas lo sentinel ps →
    factValue (pre ++ [(t,et),(q,eq)]) = n → factValid (pre ++ [(t,et),(q,eq)]) = true →
    n < cap → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    1 ≤ L → 2 ≤ lo → (lo ≤ t ∧ t < q) → (1 ≤ et ∧ et ≤ 16 ∧ 1 ≤ eq ∧ eq ≤ 13) →
    Cover (factValue pre).properDivisors L (factSigma pre - factValue pre - L) →
    T L (factValue pre) (factSigma pre) sentinel ps = true → n.Pseudoperfect

theorem sixFinalFactors {T : TailTest} {lower : ℕ → ℕ → ℕ → ℕ} {atlas : List ℕ}
    (table : SixTableFor T lower atlas) (afterSound : SixTailSound T)
    (initial : SixInitialFor lower) (atlasAfter : SixAtlasFor atlas)
    (limits : ∀ b r s, 1 ≤ b → b ≤ 23 → (r,s) ∈ sixOnePrefixes → SixLinear b r s →
       1 ≤ lower b r s ∧ s < 3000)
    (linear : ∀ {n r s t q : ℕ}, n.Abundant → SixFactors n r s t q → SixLinear (n.factorization 5) r s) :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1.H1 := by
  intro n size odd ab primitive card v3 d5 small
  obtain ⟨r,s,t,q,h⟩ := sixFactorization size odd ab primitive card v3 d5 small
  let E := n.factorization
  let pre := [(3,E 3),(5,E 5),(r,E r),(s,E s)]
  let tail := [(t,E t),(q,E q)]
  let L := lower (E 5) r s
  let ps := atlas.dropWhile (fun p => decide (p ≤ s))
  let f := ps.headD 3000
  have pos := h.positive
  have ea : E 3 = 1 := v3
  have g31 : geom 3 1 = 4 := by decide
  have eb : 1 ≤ E 5 := pos _ (by simp)
  have ec : 1 ≤ E r := pos _ (by simp)
  have ed : 1 ≤ E s := pos _ (by simp)
  have et : 1 ≤ E t := pos _ (by simp)
  have eq : 1 ≤ E q := pos _ (by simp)
  obtain ⟨_,b23,c19,d15,e14,f13⟩ := h.sharpBounds size
  have pair := sixOnePrefixes_complete ab h.sorted h.firstPower h.r_le_19
  have tight := linear ab h
  have ⟨hL, hsmax⟩ := limits (E 5) r s eb b23 pair tight
  have hA : Atlas (s+1) 3000 ps := atlasAfter ⟨h.floors.1,hsmax⟩
  obtain ⟨_, _, st, tq⟩ := h.order
  have hft : f ≤ t := hA.head_le h.primes.2.2.1 st
  have flo : 2 ≤ s+1 := by have := h.floors.1; omega
  have fpos : 2 ≤ f := by
    change 2 ≤ ps.headD 3000
    cases hh : ps with
    | nil => decide
    | cons x xs =>
      have hx : x ∈ ps := by rw [hh]; simp
      exact flo.trans (hA.bounds x hx).1
  have value : factValue (pre ++ tail) = n := h.value
  have valid : factValid (pre ++ tail) = true := h.valid
  have vs : factValue pre * factValue tail = n := (factValue_append_factors pre tail).symm.trans value
  have sig : sigma 1 n = factSigma pre * factSigma tail := by
    rw [h.sigma_eq]
    simp only [pre,tail,powersOf,List.map_cons,List.map_nil,factSigma,mul_one,mul_assoc,E]
  have abundance : 2*(factValue pre * factValue tail) < factSigma pre*factSigma tail := by
    rw [vs, ←sig, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Abundant at ab
    omega
  have hcut := prefixCut (t := tail) fpos (k := factValue pre) (s := factSigma pre)
    (fun pe hp => by
      change pe ∈ [(t,E t),(q,E q)] at hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl
      · exact ⟨hft,et⟩
      · exact ⟨hft.trans tq.le,eq⟩)
    (vs ▸ size : factValue pre*factValue tail < cap) abundance
  have def2 := h.deficientPrefix [(3,E 3),(5,E 5)] [(r,E r),(s,E s),(t,E t),(q,E q)] rfl (by simp)
  have def3 := h.deficientPrefix [(3,E 3),(5,E 5),(r,E r)] [(s,E s),(t,E t),(q,E q)] rfl (by simp)
  have def4 := h.deficientPrefix pre tail rfl (by simp [tail])
  have row := table (E 5) r s eb b23 pair tight
  have result := @sixRowB_extract T L r s (E 5) (E r) (E s) f ps row ⟨ec,c19⟩ ⟨ed,d15⟩
    h.primes.1.pos h.primes.2.1.pos
    (by simpa only [ea,pow_one,g31,geomExec_eq_geom,factValue,factSigma,mul_one,mul_assoc] using def2)
    (by simpa only [ea,pow_one,g31,geomExec_eq_geom,factValue,factSigma,mul_one,mul_assoc] using def3)
    (by simpa only [pre,ea,pow_one,g31,geomExec_eq_geom,factValue,factSigma,mul_one,mul_assoc] using def4)
    (by simpa only [pre,tail,ea,pow_one,factValue,List.length_cons,List.length_nil,mul_one,mul_assoc] using hcut.1)
    (by simpa only [pre,tail,ea,pow_one,g31,factValue,factSigma,List.length_cons,List.length_nil,geomExec_eq_geom,mul_one,mul_assoc] using hcut.2)
  apply afterSound pre hA value valid size ab primitive hL flo ⟨st,tq⟩ ⟨et,e14.trans (by decide),eq,f13⟩
  · have vi := (factValid_append_split valid).1
    rw [←sigmaFact pre vi]
    simpa only [pre,ea,pow_one,factValue,mul_one,mul_assoc] using initial (E 5) (E r) (E s) r s eb ec ed pair tight
  · simpa only [pre,ea,pow_one,g31,factValue,factSigma,geomExec_eq_geom,mul_one,mul_assoc] using result


end OMA.WeirdSix.H1

open ArithmeticFunction

namespace OMA.WeirdSeven

private def seedBits : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
      let bits := seedBits ds
      bits ||| (bits <<< d)

private theorem seedBits_sound {ds : List ℕ} (hd : ds.Nodup) {z : ℕ}
    (hz : (seedBits ds).testBit z = true) : ∃ T ⊆ ds.toFinset, T.sum id = z := by
  induction ds generalizing z with
  | nil =>
    have he := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hz
    exact ⟨∅, Finset.empty_subset _, by simp [he]⟩
  | cons d ds ih =>
    rcases List.nodup_cons.mp hd with ⟨hnot, hnd⟩
    simp only [seedBits, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hz
    rcases hz with hold | ⟨hle, hnew⟩
    · obtain ⟨T, hs, hsum⟩ := ih hnd hold
      exact ⟨T, hs.trans (by simp), hsum⟩
    · obtain ⟨T, hs, hsum⟩ := ih hnd hnew
      have hf : d ∉ T := fun h => hnot (List.mem_toFinset.mp (hs h))
      refine ⟨insert d T, by simpa using Finset.insert_subset_insert d hs, ?_⟩
      rw [Finset.sum_insert hf, id_eq, hsum]
      omega

private theorem seedCover_by_bits (ds : List ℕ) (L H : ℕ) (hd : ds.Nodup)
    (hb : ((seedBits ds >>> L) % (2 ^ (H-L+1))) = 2 ^ (H-L+1) - 1) :
    Cover ds.toFinset L H := by
  intro z hL hH
  apply seedBits_sound hd
  have hv := congrArg (fun w : ℕ => w.testBit (z-L)) hb
  have hindex : z-L < H-L+1 := by omega
  simpa [hindex, show L + (z-L) = z by omega] using hv

private theorem seed_full_cover (n L H : ℕ) (ds extra : List ℕ) (hd : ds.Nodup)
    (hb : ((seedBits ds >>> L) % (2 ^ (H-L+1))) = 2 ^ (H-L+1) - 1)
    (hLH : L ≤ H) (hex : extra.Nodup)
    (hf : (extra.all fun a => decide (a ∉ ds)) = true)
    (hg : coverGaps (H-L+1) extra = true)
    (hdiv : ((ds ++ extra).all fun d => decide (n % d = 0 ∧ d < n)) = true) :
    Cover n.properDivisors L (H + extra.sum) := by
  apply ((seedCover_by_bits ds L H hd hb).extendList hLH extra hex
    (fun a ha hmem => (of_decide_eq_true <| List.all_eq_true.mp hf a ha) (List.mem_toFinset.mp hmem)) hg).mono
  intro d h
  have hh : d ∈ ds ++ extra := by simpa using h
  obtain ⟨hmod, hlt⟩ := of_decide_eq_true (List.all_eq_true.mp hdiv d hh)
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hmod, hlt⟩

private theorem seed_sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  simpa [Finset.sum_range_succ, Nat.add_comm] using (sigma_one_apply_prime_pow (i := 1) hp)

private theorem seed_sigma_calc (r s : ℕ) (hr : r.Prime) (hs : s.Prime)
    (c1 : Nat.Coprime 99 r) (c2 : Nat.Coprime (99*r) s) :
    sigma 1 (99*r*s) = 156*(r+1)*(s+1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime c2, isMultiplicative_sigma.map_mul_of_coprime c1,
    show 99 = 9*11 by decide,
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 9 11),
    show 9 = 3^2 by decide, sigma_one_apply_prime_pow Nat.prime_three,
    seed_sigma_prime (by decide : Nat.Prime 11), seed_sigma_prime hr, seed_sigma_prime hs]
  rfl

theorem seed_13_17 : Cover (Nat.properDivisors 21879) 36 (39312 - 21879 - 36) := by
  exact seed_full_cover 21879 36 90 [1, 3, 9, 11, 13, 17, 33, 39]
    [51, 99, 117, 143, 153, 187, 221, 429, 561, 663, 1287, 1683, 1989, 2431, 7293]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)

theorem seedSigma_13_17 : sigma 1 21879 = 39312 :=
  seed_sigma_calc 13 17 (by decide) (by decide) (by decide) (by decide)

theorem seed_13_19 : Cover (Nat.properDivisors 24453) 39 (43680 - 24453 - 39) := by
  exact seed_full_cover 24453 39 146 [1, 3, 9, 11, 13, 19, 33, 39, 57]
    [99, 117, 143, 171, 209, 247, 429, 627, 741, 1287, 1881, 2223, 2717, 8151]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)

theorem seedSigma_13_19 : sigma 1 24453 = 43680 :=
  seed_sigma_calc 13 19 (by decide) (by decide) (by decide) (by decide)

theorem seed_13_23 : Cover (Nat.properDivisors 29601) 42 (52416 - 29601 - 42) := by
  exact seed_full_cover 29601 42 159 [1, 3, 9, 11, 13, 23, 33, 39, 69]
    [99, 117, 143, 207, 253, 299, 429, 759, 897, 1287, 2277, 2691, 3289, 9867]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)

theorem seedSigma_13_23 : sigma 1 29601 = 52416 :=
  seed_sigma_calc 13 23 (by decide) (by decide) (by decide) (by decide)

theorem seed_13_29 : Cover (Nat.properDivisors 37323) 36 (65520 - 37323 - 36) := by
  exact seed_full_cover 37323 36 189 [1, 3, 9, 11, 13, 29, 33, 39, 87]
    [99, 117, 143, 261, 319, 377, 429, 957, 1131, 1287, 2871, 3393, 4147, 12441]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)

theorem seedSigma_13_29 : sigma 1 37323 = 65520 :=
  seed_sigma_calc 13 29 (by decide) (by decide) (by decide) (by decide)

theorem seed_17_19 : Cover (Nat.properDivisors 31977) 36 (56160 - 31977 - 36) := by
  exact seed_full_cover 31977 36 165 [1, 3, 9, 11, 17, 19, 33, 51, 57]
    [99, 153, 171, 187, 209, 323, 561, 627, 969, 1683, 1881, 2907, 3553, 10659]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)

theorem seedSigma_17_19 : sigma 1 31977 = 56160 :=
  seed_sigma_calc 17 19 (by decide) (by decide) (by decide) (by decide)

theorem seed_17_23 : Cover (Nat.properDivisors 38709) 59 (67392 - 38709 - 59) := by
  exact seed_full_cover 38709 59 158 [1, 3, 9, 11, 17, 23, 33, 51, 69]
    [99, 153, 187, 207, 253, 391, 561, 759, 1173, 1683, 2277, 3519, 4301, 12903]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)

theorem seedSigma_17_23 : sigma 1 38709 = 67392 :=
  seed_sigma_calc 17 23 (by decide) (by decide) (by decide) (by decide)

theorem seed_19_23 : Cover (Nat.properDivisors 43263) 75 (74880 - 43263 - 75) := by
  exact seed_full_cover 43263 75 249 [1, 3, 9, 11, 19, 23, 33, 57, 69, 99]
    [171, 207, 209, 253, 437, 627, 759, 1311, 1881, 2277, 3933, 4807, 14421]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)

theorem seedSigma_19_23 : sigma 1 43263 = 74880 :=
  seed_sigma_calc 19 23 (by decide) (by decide) (by decide) (by decide)

end OMA.WeirdSeven

open ArithmeticFunction

namespace OMA.WeirdSeven

def raiseShell (p a u : ℕ) : Finset ℕ :=
  insert (p^a*u) (u.properDivisors.image (p^(a+1) * ·))

private theorem nextPower_not_dvd {p a u : ℕ} (hp : p.Prime) (hu : ¬ p ∣ u) :
    ¬ p^(a+1) ∣ p^a*u := by
  rw [pow_succ, Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)]
  exact hu

theorem raiseShell_notMem_image {p a u : ℕ} (hp : p.Prime) (hu : ¬ p ∣ u) :
    p^a*u ∉ u.properDivisors.image (p^(a+1) * ·) := by
  rintro h
  obtain ⟨x, _, heq⟩ := Finset.mem_image.mp h
  exact nextPower_not_dvd hp hu ⟨x, heq.symm⟩

theorem raiseShell_disjoint {p a u : ℕ} (hp : p.Prime) (hu : ¬ p ∣ u) :
    Disjoint (p^a*u).properDivisors (raiseShell p a u) := by
  apply Finset.disjoint_left.mpr
  intro x hx hnew
  rcases Finset.mem_insert.mp hnew with rfl | hi
  · exact Nat.self_notMem_properDivisors hx
  · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hi
    exact nextPower_not_dvd hp hu ((Nat.dvd_mul_right _ _).trans (Nat.mem_properDivisors.mp hx).1)

theorem raiseShell_union {p a u : ℕ} (hp : p.Prime) (hu : ¬ p ∣ u) :
    (p*(p^a*u)).properDivisors = (p^a*u).properDivisors ∪ raiseShell p a u := by
  have hu0 : 0 < u := Nat.pos_of_ne_zero (fun heq => hu (heq ▸ dvd_zero _))
  have hk : 0 < p^a*u := Nat.mul_pos (pow_pos hp.pos _) hu0
  have hraise : p*(p^a*u) = p^(a+1)*u := by ring
  have hasc : p^a*u < p^(a+1)*u := by
    rw [← hraise]
    simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hk
  have hbase : p^a*u ∣ p^(a+1)*u := Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (by omega)) dvd_rfl
  rw [hraise]
  ext x
  constructor
  · intro hx
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hx
    obtain ⟨d,v,hd,hv,rfl⟩ := Nat.dvd_mul.mp hdiv
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
    by_cases hle : i ≤ a
    · have hdk := Nat.mul_dvd_mul (Nat.pow_dvd_pow p hle) hv
      by_cases heq : p^i*v = p^a*u
      · exact Finset.mem_union_right _ (Finset.mem_insert.mpr (Or.inl heq))
      · exact Finset.mem_union_left _ (Nat.mem_properDivisors.mpr ⟨hdk, lt_of_le_of_ne (Nat.le_of_dvd hk hdk) heq⟩)
    · have hi' : i = a+1 := by omega
      subst i
      exact Finset.mem_union_right _ (Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr
        ⟨v, Nat.mem_properDivisors.mpr ⟨hv, Nat.lt_of_mul_lt_mul_left hlt⟩, rfl⟩)))
  · intro hx
    rcases Finset.mem_union.mp hx with hold | hnew
    · obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hold
      exact Nat.mem_properDivisors.mpr ⟨hdiv.trans hbase, hlt.trans hasc⟩
    · rcases Finset.mem_insert.mp hnew with rfl | hscaled
      · exact Nat.mem_properDivisors.mpr ⟨hbase, hasc⟩
      · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hscaled
        obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hv
        exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul dvd_rfl hdiv,
          (Nat.mul_lt_mul_left (pow_pos hp.pos _)).mpr hlt⟩

private theorem properSum_eq_sigmaSub (n : ℕ) : n.properDivisors.sum id = sigma 1 n - n := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  simp

theorem raiseShell_sum {p a u : ℕ} (hp : p.Prime) (hu : ¬ p ∣ u) :
    (sigma 1 (p^a*u) - p^a*u) + (raiseShell p a u).sum id =
      sigma 1 (p*(p^a*u)) - p*(p^a*u) := by
  rw [← properSum_eq_sigmaSub, ← properSum_eq_sigmaSub, raiseShell_union hp hu,
    Finset.sum_union (raiseShell_disjoint hp hu)]

theorem raiseShell_sum_eq_sub {p a u : ℕ} (hp : p.Prime) (hu : ¬ p ∣ u) :
    (raiseShell p a u).sum id =
      sigma 1 (p*(p^a*u)) - p*(p^a*u) - (sigma 1 (p^a*u) - p^a*u) := by
  have h := raiseShell_sum (a := a) hp hu
  omega

theorem raiseShell_sum_formula {p a u : ℕ} (hp : p.Prime) (hu : ¬ p ∣ u) :
    (raiseShell p a u).sum id = p^a*u + p^(a+1)*(sigma 1 u - u) := by
  rw [raiseShell, Finset.sum_insert (raiseShell_notMem_image hp hu),
    Finset.sum_image (fun _ _ _ _ heq => Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) heq),
    ← properSum_eq_sigmaSub, Finset.mul_sum]
  rfl

theorem Cover.raiseExponent {p a u L : ℕ} (hp : p.Prime) (hu : ¬ p ∣ u)
    (h : Cover (p^a*u).properDivisors L (sigma 1 (p^a*u) - p^a*u - L))
    (hLH : L ≤ sigma 1 (p^a*u) - p^a*u - L) (as : List ℕ) (hd : as.Nodup)
    (hs : as.toFinset = raiseShell p a u)
    (hg : coverGaps (sigma 1 (p^a*u) - p^a*u - L - L + 1) as = true) :
    Cover (p*(p^a*u)).properDivisors L (sigma 1 (p*(p^a*u)) - p*(p^a*u) - L) := by
  have hsum : (raiseShell p a u).sum id = as.sum := by simpa [← hs] using List.sum_toFinset id hd
  have hfresh : ∀ x ∈ as, x ∉ (p^a*u).properDivisors := by
    intro x hx hold
    exact Finset.disjoint_left.mp (raiseShell_disjoint hp hu) hold (hs ▸ List.mem_toFinset.mpr hx)
  have hcover := h.extendList hLH as hd hfresh hg
  rw [hs, ← raiseShell_union hp hu] at hcover
  have hsums := raiseShell_sum (a := a) hp hu
  rw [hsum] at hsums
  convert hcover using 1
  omega

end OMA.WeirdSeven

open ArithmeticFunction
open scoped Pointwise

namespace OMA.WeirdSeven

def firstFourDivs : List (ℕ × ℕ) → Finset ℕ
  | [] => {1}
  | (p,e)::fs => ((Finset.range (e+1)).image (p^·)) * firstFourDivs fs

theorem firstFourDivs_eq {fs : List (ℕ × ℕ)} (hv : factValid fs = true) :
    firstFourDivs fs = (factValue fs).divisors := by
  induction fs with
  | nil => simp [firstFourDivs, factValue]
  | cons x fs ih =>
    obtain ⟨p,e⟩ := x
    simp only [factValid, Bool.and_eq_true, decide_eq_true_eq] at hv
    simp only [firstFourDivs, factValue, Nat.divisors_mul, ih hv.2, Nat.divisors_prime_pow hv.1.1,
      Finset.map_eq_image, Function.Embedding.coeFn_mk]

def firstFourShell (p e : ℕ) (fs : List (ℕ × ℕ)) : Finset ℕ :=
  let u := factValue fs
  insert (p^e * u) (((firstFourDivs fs).erase u).image (p^(e+1) * ·))

private theorem firstFourShell_eq {p e : ℕ} {fs : List (ℕ × ℕ)} (hv : factValid fs = true) :
    firstFourShell p e fs = raiseShell p e (factValue fs) := by
  rw [firstFourShell, raiseShell, firstFourDivs_eq hv]
  congr 2
  ext x
  simp only [Finset.mem_erase, Nat.mem_divisors, Nat.mem_properDivisors]
  constructor
  · rintro ⟨hne, hd, hn⟩
    exact ⟨hd, lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩
  · rintro ⟨hd, hlt⟩
    exact ⟨hlt.ne, hd, by omega⟩

def firstFourDivList : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p,e)::fs => (List.range (e+1)).flatMap fun i => (firstFourDivList fs).map ((p^i) * ·)

private theorem firstFourDivList_eq (fs : List (ℕ × ℕ)) :
    (firstFourDivList fs).toFinset = firstFourDivs fs := by
  induction fs with
  | nil => simp [firstFourDivList, firstFourDivs]
  | cons x fs ih =>
    obtain ⟨p,e⟩ := x
    ext k
    simp only [firstFourDivList, firstFourDivs, List.mem_toFinset, List.mem_flatMap,
      List.mem_range, List.mem_map, Finset.mem_mul, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, y, hy, heq⟩
      exact ⟨_, ⟨i,hi,rfl⟩,y, ih ▸ List.mem_toFinset.mpr hy, heq⟩
    · rintro ⟨x, ⟨i, hi, rfl⟩, y, hy, heq⟩
      exact ⟨i,hi,y,List.mem_toFinset.mp (ih.symm ▸ hy),heq⟩

def firstFourShellList (p e : ℕ) (fs : List (ℕ × ℕ)) : List ℕ :=
  let u := factValue fs
  let ds := (firstFourDivList fs).filter (fun d => d != u)
  ((p^e*u :: ds.map (p^(e+1)*·)).dedup).insertionSort (· ≤ ·)

private theorem firstFourShellList_nd (p e : ℕ) (fs : List (ℕ × ℕ)) :
    (firstFourShellList p e fs).Nodup :=
  (List.perm_insertionSort (· ≤ ·) _).nodup_iff.mpr (List.nodup_dedup _)

private theorem firstFourShellList_eq (p e : ℕ) (fs : List (ℕ × ℕ)) :
    (firstFourShellList p e fs).toFinset = firstFourShell p e fs := by
  ext x
  simp only [firstFourShellList, firstFourShell, List.mem_toFinset, List.mem_insertionSort,
    List.mem_dedup, List.mem_cons, List.mem_map, List.mem_filter, bne_iff_ne, Finset.mem_insert,
    Finset.mem_image, Finset.mem_erase, ← firstFourDivList_eq fs, List.mem_toFinset]
  grind

theorem firstFourShellList_spec (p e : ℕ) {fs : List (ℕ × ℕ)} (hv : factValid fs = true) :
    (firstFourShellList p e fs).Nodup ∧
    (firstFourShellList p e fs).toFinset = raiseShell p e (factValue fs) :=
  ⟨firstFourShellList_nd _ _ _, (firstFourShellList_eq _ _ _).trans (firstFourShell_eq hv)⟩

def firstFourRaises (p : ℕ) (fs : List (ℕ × ℕ)) (L e : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 =>
      let S := geom p e * factSigma fs - p^e * factValue fs
      decide (L ≤ S - L) && coverGaps (S - L - L + 1) (firstFourShellList p e fs) &&
        firstFourRaises p fs L (e+1) n

def firstFourPhase (p : ℕ) (fs : List (ℕ × ℕ)) (L start target : ℕ) : Bool :=
  decide (start ≤ target) && factValid ((p,0)::fs) && firstFourRaises p fs L start (target-start)

private def FourSym (n L : ℕ) : Prop :=
  Cover n.properDivisors L (sigma 1 n - n - L)

private theorem firstFourRaises_sound {p L : ℕ} {fs : List (ℕ × ℕ)}
    (hv : factValid ((p,0)::fs) = true) (e n : ℕ)
    (hcheck : firstFourRaises p fs L e n = true) (hc : FourSym (p^e * factValue fs) L) :
    FourSym (p^(e+n) * factValue fs) L := by
  induction n generalizing e with
  | zero => simpa using hc
  | succ n ih =>
    simp only [firstFourRaises, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    have hv' : factValid ((p,e)::fs) = true := hv
    have sig := sigmaFact ((p,e)::fs) hv'
    simp only [factValue, factSigma] at sig
    have hh := hv
    simp only [factValid, Bool.and_eq_true, decide_eq_true_eq] at hh
    obtain ⟨⟨hp, hcop⟩, ht⟩ := hh
    have hu := hp.coprime_iff_not_dvd.mp hcop
    have hshell := (firstFourShellList_eq p e fs).trans (firstFourShell_eq ht)
    have next := Cover.raiseExponent (a := e) hp hu hc (by rw [sig]; exact hcheck.1.1)
      (firstFourShellList p e fs) (firstFourShellList_nd p e fs) hshell
      (by simpa only [sig] using hcheck.1.2)
    have next' : FourSym (p^(e+1)*factValue fs) L := by
      rw [pow_succ, Nat.mul_comm (p^e) p, Nat.mul_assoc]
      exact next
    simpa [show e+(n+1) = (e+1)+n by omega] using ih (e+1) hcheck.2 next'

private theorem firstFourPhase_sound {p L start target : ℕ} {fs : List (ℕ × ℕ)}
    (hcheck : firstFourPhase p fs L start target = true)
    (h : FourSym (p^start * factValue fs) L) : FourSym (p^target * factValue fs) L := by
  simp only [firstFourPhase, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  have hres := firstFourRaises_sound hcheck.1.2 start (target-start) hcheck.2 h
  simpa only [Nat.add_sub_of_le hcheck.1.1] using hres

def firstFourLower : ℕ → ℕ → ℕ
  | 13,17 => 36
  | 13,19 => 39
  | 13,23 => 42
  | 13,29 => 36
  | 17,19 => 36
  | 17,23 => 59
  | 19,23 => 75
  | _,_ => 0

abbrev FirstFourSeed (r s : ℕ) : Prop :=
  (r = 13 ∧ s = 17) ∨ (r = 13 ∧ s = 19) ∨ (r = 13 ∧ s = 23) ∨
  (r = 13 ∧ s = 29) ∨ (r = 17 ∧ s = 19) ∨ (r = 17 ∧ s = 23) ∨ (r = 19 ∧ s = 23)

private theorem firstFourSeed_cover {r s : ℕ} (hs : FirstFourSeed r s) :
    FourSym (3^2*11*r*s) (firstFourLower r s) := by
  rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [show 3^2*11*13*17 = 21879 by decide, show firstFourLower 13 17 = 36 by decide, FourSym, seedSigma_13_17]; exact seed_13_17
  · rw [show 3^2*11*13*19 = 24453 by decide, show firstFourLower 13 19 = 39 by decide, FourSym, seedSigma_13_19]; exact seed_13_19
  · rw [show 3^2*11*13*23 = 29601 by decide, show firstFourLower 13 23 = 42 by decide, FourSym, seedSigma_13_23]; exact seed_13_23
  · rw [show 3^2*11*13*29 = 37323 by decide, show firstFourLower 13 29 = 36 by decide, FourSym, seedSigma_13_29]; exact seed_13_29
  · rw [show 3^2*11*17*19 = 31977 by decide, show firstFourLower 17 19 = 36 by decide, FourSym, seedSigma_17_19]; exact seed_17_19
  · rw [show 3^2*11*17*23 = 38709 by decide, show firstFourLower 17 23 = 59 by decide, FourSym, seedSigma_17_23]; exact seed_17_23
  · rw [show 3^2*11*19*23 = 43263 by decide, show firstFourLower 19 23 = 75 by decide, FourSym, seedSigma_19_23]; exact seed_19_23

def firstFourCheck (r s a b c d : ℕ) : Bool :=
  let L := firstFourLower r s
  decide (FirstFourSeed r s) &&
    firstFourPhase 3 [(11,1),(r,1),(s,1)] L 2 a &&
    firstFourPhase 11 [(3,a),(r,1),(s,1)] L 1 b &&
    firstFourPhase r [(3,a),(11,b),(s,1)] L 1 c &&
    firstFourPhase s [(3,a),(11,b),(r,c)] L 1 d

theorem firstFourCheck_sound {r s a b c d : ℕ}
    (h : firstFourCheck r s a b c d = true) :
    let k := 3^a*11^b*r^c*s^d
    let L := firstFourLower r s
    Cover k.properDivisors L (sigma 1 k - k - L) := by
  change FourSym (3^a*11^b*r^c*s^d) _
  simp only [firstFourCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hseed,h3⟩,h11⟩,hr⟩,hs⟩ := h
  have base := firstFourSeed_cover hseed
  have v3 := firstFourPhase_sound h3 (by
    simpa only [factValue, pow_one, mul_one, mul_assoc, mul_comm, mul_left_comm] using base)
  have v11 := firstFourPhase_sound h11 (by
    simpa only [factValue, pow_one, mul_one, mul_assoc, mul_comm, mul_left_comm] using v3)
  have vr := firstFourPhase_sound hr (by
    simpa only [factValue, pow_one, mul_one, mul_assoc, mul_comm, mul_left_comm] using v11)
  have vs := firstFourPhase_sound hs (by
    simpa only [factValue, pow_one, mul_one, mul_assoc, mul_comm, mul_left_comm] using vr)
  simpa only [factValue, pow_one, mul_one, mul_assoc, mul_comm, mul_left_comm] using vs

end OMA.WeirdSeven

namespace OMA.WeirdSeven

def GrowSeed (m p L : ℕ) : Prop :=
  1 ≤ L ∧ 2*L ≤ m.properDivisors.sum id ∧ ∃ xs : List ℕ,
    xs.Nodup ∧ (∀ x ∈ xs, x ∈ (p*m).properDivisors ∧ x ∉ m.properDivisors) ∧
    coverGaps (m.properDivisors.sum id-2*L+1) xs = true ∧
    p*m ≤ 2*(m.properDivisors.sum id-2*L+1+xs.sum)

end OMA.WeirdSeven

namespace OMA.WeirdSeven

theorem scaledProperMem {D x m : ℕ} (hD : 0 < D) :
    D*x ∈ (D*m).properDivisors ↔ x ∈ m.properDivisors := by
  rw [Nat.mem_properDivisors, Nat.mem_properDivisors,
    Nat.mul_dvd_mul_iff_left hD, Nat.mul_lt_mul_left hD]

theorem scaledProperSum {D m : ℕ} (hD : 0 < D) :
    D*(m.properDivisors.sum id) ≤ (D*m).properDivisors.sum id := by
  have hs : m.properDivisors.image (D * ·) ⊆ (D*m).properDivisors := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    exact (scaledProperMem hD).mpr hv
  have h := Finset.sum_le_sum_of_subset (f := id) hs
  rw [Finset.sum_image (fun _ _ _ _ heq => Nat.eq_of_mul_eq_mul_left hD heq)] at h
  simpa only [id_eq, Finset.mul_sum] using h

theorem doubleLeOfProper {x n : ℕ} (hx : x ∈ n.properDivisors) : 2*x ≤ n := by
  have hn := (Nat.mem_properDivisors.mp hx).2
  obtain ⟨c,hc,rfl⟩ := (Nat.mem_properDivisors_iff_exists (by omega : n ≠ 0)).mp hx
  rw [mul_comm x]
  exact Nat.mul_le_mul_right x hc

end OMA.WeirdSeven

namespace OMA.WeirdSeven

theorem coverGaps_scale {W W' D : ℕ} {as : List ℕ} (hg : coverGaps W as = true)
    (hw : D*W ≤ W') : coverGaps W' (as.map (D * ·)) = true := by
  induction as generalizing W W' with
  | nil => rfl
  | cons a as ih =>
    simp only [coverGaps, Bool.and_eq_true, decide_eq_true_eq] at hg
    simp only [List.map_cons, coverGaps, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨(Nat.mul_le_mul_left D hg.1).trans hw,
      ih hg.2 (by rw [Nat.mul_add]; exact Nat.add_le_add_right hw _)⟩

theorem coverGaps_of_bound {W : ℕ} {bs : List ℕ} (hb : ∀ b ∈ bs, b ≤ W) :
    coverGaps W bs = true := by
  induction bs generalizing W with
  | nil => rfl
  | cons b bs ih =>
    simp only [coverGaps, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hb b (.head _), ih (fun y hy => (hb y (.tail _ hy)).trans (Nat.le_add_right _ _))⟩

theorem coverGaps_suffix {W : ℕ} {as bs : List ℕ} (has : coverGaps W as = true)
    (hb : ∀ b ∈ bs, b ≤ W+as.sum) : coverGaps W (as++bs) = true := by
  induction as generalizing W with
  | nil => exact coverGaps_of_bound (by simpa using hb)
  | cons a as ih =>
    simp only [coverGaps, Bool.and_eq_true, decide_eq_true_eq] at has
    simp only [List.cons_append, coverGaps, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨has.1, ih has.2 (by simpa [Nat.add_assoc] using hb)⟩

theorem Cover.extendFinset {A B : Finset ℕ} {L H : ℕ} (h : Cover A L H)
    (hLH : L ≤ H) (hfresh : Disjoint A B) (hb : ∀ b ∈ B, b ≤ H-L+1) :
    Cover (A ∪ B) L (H+B.sum id) := by
  classical
  have hleft : ∀ b ∈ B.toList, b ∉ A := fun b hm ha =>
    Finset.disjoint_left.mp hfresh ha (Finset.mem_toList.mp hm)
  have hgap := coverGaps_of_bound (bs := B.toList) (fun b hm => hb b (Finset.mem_toList.mp hm))
  have hnew := h.extendList hLH B.toList B.nodup_toList hleft hgap
  simpa using hnew

end OMA.WeirdSeven

open ArithmeticFunction
namespace OMA.WeirdSeven

abbrev GrowCover (n L : ℕ) : Prop :=
  Cover n.properDivisors L (n.properDivisors.sum id-L)

private theorem growWidth {D L S T : ℕ} (hD : 0<D) (hL : 1≤L) (hS : 2*L≤S) (hT : D*S≤T) :
    2*L ≤ T ∧ D*(S-2*L+1) ≤ T-2*L+1 := by
  have hsplit : S-2*L+1+(2*L-1)=S := by omega
  have hmul := congrArg (D*·) hsplit
  change D*(S-2*L+1+(2*L-1))=D*S at hmul
  rw [Nat.mul_add] at hmul
  have hlo := Nat.le_mul_of_pos_left (2*L-1) hD
  have hle := Nat.le_mul_of_pos_left S hD
  omega

theorem GrowSeed.raise {m p L k : ℕ} (seed : GrowSeed m p L) (hp : 0<p)
    (hk : 0<k) (hd : m ∣ k) (old : GrowCover k L) : GrowCover (p*k) L := by
  obtain ⟨D,hD⟩ := hd
  rw [Nat.mul_comm] at hD
  subst k
  have Dpos : 0<D := Nat.pos_of_mul_pos_right hk
  obtain ⟨Lpos,baseWidth,xs,nd,mem,gaps,room⟩ := seed
  let A := (D*m).properDivisors
  let F := (p*(D*m)).properDivisors
  let ys := xs.map (D*·)
  let C := A ∪ ys.toFinset
  have newWidth := growWidth Dpos Lpos baseWidth (scaledProperSum (m:=m) Dpos)
  change 2*L ≤ A.sum id ∧ D*(m.properDivisors.sum id-2*L+1) ≤ A.sum id-2*L+1 at newWidth
  have ysum : ys.sum = D*xs.sum := by
    simpa [ys] using List.sum_map_mul_left xs id D
  have ndy : ys.Nodup := nd.map (fun _ _ he => Nat.eq_of_mul_eq_mul_left Dpos he)
  have incoming (y) (hy : y∈ys) : y∈F ∧ y∉A := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    obtain ⟨hf,ha⟩ := mem x hx
    exact ⟨by simpa only [F,mul_left_comm D p m] using (scaledProperMem Dpos).mpr hf,
      fun hh => ha ((scaledProperMem Dpos).mp hh)⟩
  have keyGaps : coverGaps (A.sum id-L-L+1) ys = true :=
    coverGaps_scale gaps (by omega)
  have hLH : L ≤ A.sum id-L := by omega
  have first := old.extendList hLH ys ndy (fun x hx => (incoming x hx).2) keyGaps
  change Cover C L (A.sum id-L+ys.sum) at first
  have sub : C ⊆ F := by
    intro x hx
    rcases Finset.mem_union.mp hx with ha | hy
    · have hx := Nat.mem_properDivisors.mp ha
      exact Nat.mem_properDivisors.mpr ⟨hx.1.trans (dvd_mul_left _ _),hx.2.trans_le (Nat.le_mul_of_pos_left _ hp)⟩
    · exact (incoming x (List.mem_toFinset.mp hy)).1
  have disj : Disjoint A ys.toFinset :=
    Finset.disjoint_left.mpr (fun x hx hy => (incoming x (List.mem_toFinset.mp hy)).2 hx)
  have sumC : C.sum id = A.sum id+ys.sum := by
    rw [show C=A∪ys.toFinset from rfl, Finset.sum_union disj]
    congr 1
    simpa using List.sum_toFinset id ndy
  let R := F\C
  have disRest : Disjoint C R := by
    exact Finset.disjoint_left.mpr (fun x hx h => (Finset.mem_sdiff.mp h).2 hx)
  have rangeNew : p*(D*m) ≤ 2*((A.sum id-L+ys.sum)-L+1) := by
    have rr := Nat.mul_le_mul_left D room
    rw [Nat.mul_left_comm D 2, Nat.mul_add D,← ysum] at rr
    rw [Nat.mul_left_comm D p] at rr
    omega
  have final := first.extendFinset (B:=R) (by omega) disRest (fun x hx => by
    have hproper : x∈F := (Finset.mem_sdiff.mp hx).1
    have bound := doubleLeOfProper hproper
    change 2*x≤p*(D*m) at bound
    omega)
  rw [show C∪R=F from Finset.union_sdiff_of_subset sub] at final
  have hsR : R.sum id+C.sum id=F.sum id := Finset.sum_sdiff sub
  change Cover F L (F.sum id-L)
  rw [←hsR,sumC]
  convert final using 1; omega

theorem GrowSeed.raiseMany {m p L k : ℕ} (seed : GrowSeed m p L) (hp : 0<p)
    (hk : 0<k) (hd : m ∣ k) (old : GrowCover k L) (e : ℕ) : GrowCover (p^e*k) L := by
  induction e with
  | zero => simpa using old
  | succ e ih =>
    rw [pow_succ',mul_assoc]
    exact seed.raise hp (Nat.mul_pos (pow_pos hp _) hk) (hd.trans (dvd_mul_left _ _)) ih

end OMA.WeirdSeven

open ArithmeticFunction
open OMA.WeirdSeven
namespace OMA.WeirdSix.H1
private def seedBits : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
      let bits := seedBits ds
      bits ||| (bits <<< d)

private theorem seedBits_sound {ds : List ℕ} (hd : ds.Nodup) {z : ℕ}
    (hz : (seedBits ds).testBit z = true) : ∃ T ⊆ ds.toFinset, T.sum id = z := by
  induction ds generalizing z with
  | nil =>
    have he := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hz
    exact ⟨∅, Finset.empty_subset _, by simp [he]⟩
  | cons d ds ih =>
    rcases List.nodup_cons.mp hd with ⟨hnot, hnd⟩
    simp only [seedBits, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hz
    rcases hz with hold | ⟨hle, hnew⟩
    · obtain ⟨T, hs, hsum⟩ := ih hnd hold
      exact ⟨T, hs.trans (by simp), hsum⟩
    · obtain ⟨T, hs, hsum⟩ := ih hnd hnew
      have hf : d ∉ T := fun h => hnot (List.mem_toFinset.mp (hs h))
      refine ⟨insert d T, by simpa using Finset.insert_subset_insert d hs, ?_⟩
      rw [Finset.sum_insert hf, id_eq, hsum]
      omega

private theorem seedCover_by_bits (ds : List ℕ) (L H : ℕ) (hd : ds.Nodup)
    (hb : ((seedBits ds >>> L) % (2 ^ (H-L+1))) = 2 ^ (H-L+1) - 1) :
    Cover ds.toFinset L H := by
  intro z hL hH
  apply seedBits_sound hd
  have hv := congrArg (fun w : ℕ => w.testBit (z-L)) hb
  have hindex : z-L < H-L+1 := by omega
  simpa [hindex, show L + (z-L) = z by omega] using hv

theorem sixSeedCover (n L H : ℕ) (ds extra : List ℕ) (hd : ds.Nodup)
    (hb : ((seedBits ds >>> L) % (2 ^ (H-L+1))) = 2 ^ (H-L+1) - 1)
    (hLH : L ≤ H) (hex : extra.Nodup)
    (hf : (extra.all fun a => decide (a ∉ ds)) = true)
    (hg : coverGaps (H-L+1) extra = true)
    (hdiv : ((ds ++ extra).all fun d => decide (n % d = 0 ∧ d < n)) = true) :
    Cover n.properDivisors L (H + extra.sum) := by
  apply ((seedCover_by_bits ds L H hd hb).extendList hLH extra hex
    (fun a ha hmem => (of_decide_eq_true <| List.all_eq_true.mp hf a ha) (List.mem_toFinset.mp hmem)) hg).mono
  intro d h
  have hh : d ∈ ds ++ extra := by simpa using h
  obtain ⟨hmod, hlt⟩ := of_decide_eq_true (List.all_eq_true.mp hdiv d hh)
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hmod, hlt⟩

private def seedGrowTest (p e : ℕ) (fs : List (ℕ × ℕ)) (L : ℕ) : Bool :=
  let m := p^e * factValue fs
  let S := geom p e * factSigma fs - m
  let xs := firstFourShellList p e fs
  factValid ((p,e)::fs) && decide (1 ≤ L ∧ 2*L ≤ S) &&
    coverGaps (S - 2*L + 1) xs && decide (p*m ≤ 2*(S - 2*L + 1 + xs.sum))

private theorem seedGrowTest_sound {p e L : ℕ} {fs : List (ℕ × ℕ)}
    (ht : seedGrowTest p e fs L = true) : GrowSeed (p^e * factValue fs) p L := by
  simp only [seedGrowTest, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨⟨hv,hlo⟩,hg⟩,hhi⟩ := ht
  have hsig := sigmaFact ((p,e)::fs) hv
  simp only [factValue, factSigma] at hsig
  have hsum : (p^e*factValue fs).properDivisors.sum id =
      geom p e * factSigma fs - p^e * factValue fs := by
    rw [← hsig, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    simp
  simp only [factValid, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨hprime,hcop⟩,hf⟩ := hv
  have hnot := hprime.coprime_iff_not_dvd.mp hcop
  obtain ⟨hnd,hshell⟩ := firstFourShellList_spec p e hf
  unfold GrowSeed
  rw [hsum]
  refine ⟨hlo.1, hlo.2, firstFourShellList p e fs, hnd, ?_, hg, hhi⟩
  intro x hx
  have hxs : x ∈ raiseShell p e (factValue fs) := hshell ▸ List.mem_toFinset.mpr hx
  exact ⟨raiseShell_union hprime hnot ▸ Finset.mem_union_right _ hxs,
    fun hxold => Finset.disjoint_left.mp (raiseShell_disjoint hprime hnot) hxold hxs⟩


def raiseTests (a b c d r s L : ℕ) : Bool :=
  seedGrowTest 5 b [(3,a),(r,c),(s,d)] L &&
  seedGrowTest r c [(3,a),(5,b),(s,d)] L &&
  seedGrowTest s d [(3,a),(5,b),(r,c)] L

theorem sixGrowFromBase (a b c d r s L j h k : ℕ)
    (hr : 0 < r) (hs : 0 < s)
    (base : GrowCover (3^a*5^b*r^c*s^d) L)
    (cert : raiseTests a b c d r s L = true) :
    GrowCover (3^a*5^(b+j)*r^(c+h)*s^(d+k)) L := by
  let m := 3^a*5^b*r^c*s^d
  simp only [raiseTests, Bool.and_eq_true] at cert
  obtain ⟨⟨t7,tr⟩,ts⟩ := cert
  have mp : 0 < m := by dsimp [m]; positivity
  have g7 : GrowSeed m 5 L := by
    simpa only [m, factValue, mul_one, mul_assoc, mul_comm, mul_left_comm] using seedGrowTest_sound t7
  have gr : GrowSeed m r L := by
    simpa only [m, factValue, mul_one, mul_assoc, mul_comm, mul_left_comm] using seedGrowTest_sound tr
  have gs : GrowSeed m s L := by
    simpa only [m, factValue, mul_one, mul_assoc, mul_comm, mul_left_comm] using seedGrowTest_sound ts
  have H7 := g7.raiseMany (by decide) mp dvd_rfl base j
  have M7 : m ∣ 5^j*m := dvd_mul_left _ _
  have Hr := gr.raiseMany hr (Nat.mul_pos (by positivity) mp) M7 H7 h
  have Mr : m ∣ r^h*(5^j*m) := M7.trans (dvd_mul_left _ _)
  have Hs := gs.raiseMany hs (Nat.mul_pos (pow_pos hr _) (Nat.mul_pos (by positivity) mp)) Mr Hr k
  have val : s^k*(r^h*(5^j*m))=3^a*5^(b+j)*r^(c+h)*s^(d+k) := by
    simp only [m,pow_add]
    ring
  rwa [val] at Hs

theorem sixGrowFromBase_le {a b c d r s L j h k : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hb : b ≤ j) (hc : c ≤ h) (hd : d ≤ k)
    (base : GrowCover (3^a*5^b*r^c*s^d) L)
    (cert : raiseTests a b c d r s L = true) :
    GrowCover (3^a*5^j*r^h*s^k) L := by
  simpa only [Nat.add_sub_of_le hb, Nat.add_sub_of_le hc,
    Nat.add_sub_of_le hd] using sixGrowFromBase a b c d r s L (j-b) (h-c) (k-d) hr hs base cert

end OMA.WeirdSix.H1

open ArithmeticFunction OMA.WeirdSeven
namespace OMA.WeirdSix.H1

private theorem seedFromCover {b r s L C : ℕ}
    (h : Cover (3*5^b*r*s).properDivisors L C)
    (hv : factValid [(3,1),(5,b),(r,1),(s,1)] = true)
    (hvC : factSigma [(3,1),(5,b),(r,1),(s,1)] - 3*5^b*r*s-L = C) :
    GrowCover (3*5^b*r*s) L := by
  have sig := sigmaFact _ hv
  simp only [factValue,pow_one,mul_one] at sig
  have eq : (3*5^b*r*s).properDivisors.sum id = factSigma [(3,1),(5,b),(r,1),(s,1)]-3*5^b*r*s := by
    rw [←sig, show 3*(5^b*(r*s))=3*5^b*r*s by ac_rfl,sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    simp
  unfold GrowCover
  rwa [eq,hvC]

def sixSeedLower : ℕ → ℕ → ℕ → ℕ
  | 1,7,11 => 3
  | 1,7,13 => 3
  | 1,7,17 => 15
  | 1,7,19 => 18
  | 1,7,23 => 18
  | 1,7,29 => 18
  | 1,7,31 => 18
  | 1,7,37 => 108
  | 1,7,41 => 18
  | 1,7,43 => 18
  | 1,7,47 => 18
  | 1,7,53 => 71
  | 1,7,59 => 74
  | 1,7,61 => 18
  | 1,7,67 => 18
  | 1,11,13 => 11
  | 1,11,17 => 14
  | 1,11,19 => 14
  | 1,11,23 => 26
  | 1,11,29 => 29
  | 1,13,17 => 28
  | 1,13,19 => 50
  | 1,13,23 => 65
  | 2,7,11 => 3
  | 2,7,13 => 3
  | 2,7,17 => 15
  | 2,7,19 => 18
  | 2,7,23 => 18
  | 2,7,29 => 18
  | 2,7,31 => 18
  | 2,7,37 => 18
  | 2,7,41 => 18
  | 2,7,43 => 18
  | 2,7,47 => 18
  | 2,7,53 => 18
  | 2,7,59 => 18
  | 2,7,61 => 18
  | 2,7,67 => 18
  | 2,7,71 => 18
  | 2,7,73 => 18
  | 2,7,79 => 18
  | 2,7,83 => 18
  | 2,7,89 => 18
  | 2,7,97 => 18
  | 2,7,101 => 18
  | 2,7,103 => 18
  | 2,11,13 => 11
  | 2,11,17 => 14
  | 2,11,19 => 14
  | 2,11,23 => 23
  | 2,11,29 => 23
  | 2,13,17 => 28
  | 2,13,19 => 13
  | 2,13,23 => 51
  | 2,17,19 => 15
  | _,_,_ => 0

def sixLower (b r s : ℕ) : ℕ := sixSeedLower (min b 2) r s

private def seedPairs1 : List (ℕ × ℕ) :=
  [(7,11), (7,13), (7,17), (7,19), (7,23), (7,29), (7,31), (7,37), (7,41), (7,43), (7,47), (7,53), (7,59), (7,61), (7,67), (11,13), (11,17), (11,19), (11,23), (11,29), (13,17), (13,19), (13,23)]

private theorem seed_1_7_11 :
    GrowCover (3*5^1*7*11) 3 ∧ raiseTests 1 1 1 1 7 11 3 = true := by
  refine ⟨seedFromCover (b:=1) (r:=7) (s:=11) (sixSeedCover 1155 3 13
    [1,3,5,7] [11,15,21,33,35,55,77,105,165,231,385]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_1_7_13 :
    GrowCover (3*5^1*7*13) 3 ∧ raiseTests 1 1 1 1 7 13 3 = true := by
  refine ⟨seedFromCover (b:=1) (r:=7) (s:=13) (sixSeedCover 1365 3 26
    [1,3,5,7,13] [15,21,35,39,65,91,105,195,273,455]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_1_7_17 :
    GrowCover (3*5^1*7*17) 15 ∧ raiseTests 1 1 1 1 7 17 15 = true := by
  refine ⟨seedFromCover (b:=1) (r:=7) (s:=17) (sixSeedCover 1785 15 54
    [1,3,5,7,15,17,21] [35,51,85,105,119,255,357,595]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_1_7_19 :
    GrowCover (3*5^1*7*19) 18 ∧ raiseTests 1 1 1 1 7 19 18 = true := by
  refine ⟨seedFromCover (b:=1) (r:=7) (s:=19) (sixSeedCover 1995 18 53
    [1,3,5,7,15,19,21] [35,57,95,105,133,285,399,665]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_1_7_23 :
    GrowCover (3*5^1*7*23) 18 ∧ raiseTests 1 1 1 1 7 23 18 = true := by
  refine ⟨seedFromCover (b:=1) (r:=7) (s:=23) (sixSeedCover 2415 18 57
    [1,3,5,7,15,21,23] [35,69,105,115,161,345,483,805]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_1_7_29 :
    GrowCover (3*5^1*7*29) 18 ∧ raiseTests 1 1 1 1 7 29 18 = true := by
  refine ⟨seedFromCover (b:=1) (r:=7) (s:=29) (sixSeedCover 3045 18 185
    [1,3,5,7,15,21,29,35,87] [105,145,203,435,609,1015]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_1_7_31 :
    GrowCover (3*5^1*7*31) 18 ∧ raiseTests 1 1 1 1 7 31 18 = true := by
  refine ⟨seedFromCover (b:=1) (r:=7) (s:=31) (sixSeedCover 3255 18 193
    [1,3,5,7,15,21,31,35,93] [105,155,217,465,651,1085]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_1_7_37 :
    GrowCover (3*5^1*7*37) 108 ∧ raiseTests 1 1 1 1 7 37 108 = true := by
  refine ⟨seedFromCover (b:=1) (r:=7) (s:=37) (sixSeedCover 3885 108 417
    [1,3,5,7,15,21,35,37,105,111,185] [259,555,777,1295]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_1_7_41 :
    GrowCover (3*5^1*7*41) 18 ∧ raiseTests 1 1 1 1 7 41 18 = true := by
  refine ⟨seedFromCover (b:=1) (r:=7) (s:=41) (sixSeedCover 4305 18 215
    [1,3,5,7,15,21,35,41,105] [123,205,287,615,861,1435]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_1_7_43 :
    GrowCover (3*5^1*7*43) 18 ∧ raiseTests 1 1 1 1 7 43 18 = true := by
  refine ⟨seedFromCover (b:=1) (r:=7) (s:=43) (sixSeedCover 4515 18 217
    [1,3,5,7,15,21,35,43,105] [129,215,301,645,903,1505]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_1_7_47 :
    GrowCover (3*5^1*7*47) 18 ∧ raiseTests 1 1 1 1 7 47 18 = true := by
  refine ⟨seedFromCover (b:=1) (r:=7) (s:=47) (sixSeedCover 4935 18 221
    [1,3,5,7,15,21,35,47,105] [141,235,329,705,987,1645]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_1_7_53 :
    GrowCover (3*5^1*7*53) 71 ∧ raiseTests 1 1 1 1 7 53 71 = true := by
  refine ⟨seedFromCover (b:=1) (r:=7) (s:=53) (sixSeedCover 5565 71 598
    [1,3,5,7,15,21,35,53,105,159,265] [371,795,1113,1855]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_1_7_59 :
    GrowCover (3*5^1*7*59) 74 ∧ raiseTests 1 1 1 1 7 59 74 = true := by
  refine ⟨seedFromCover (b:=1) (r:=7) (s:=59) (sixSeedCover 6195 74 649
    [1,3,5,7,15,21,35,59,105,177,295] [413,885,1239,2065]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_1_7_61 :
    GrowCover (3*5^1*7*61) 18 ∧ raiseTests 1 1 1 1 7 61 18 = true := by
  refine ⟨seedFromCover (b:=1) (r:=7) (s:=61) (sixSeedCover 6405 18 130
    [1,3,5,7,15,21,35,61] [105,183,305,427,915,1281,2135]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_1_7_67 :
    GrowCover (3*5^1*7*67) 18 ∧ raiseTests 1 1 1 1 7 67 18 = true := by
  refine ⟨seedFromCover (b:=1) (r:=7) (s:=67) (sixSeedCover 7035 18 136
    [1,3,5,7,15,21,35,67] [105,201,335,469,1005,1407,2345]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_1_11_13 :
    GrowCover (3*5^1*11*13) 11 ∧ raiseTests 1 1 1 1 11 13 11 = true := by
  refine ⟨seedFromCover (b:=1) (r:=11) (s:=13) (sixSeedCover 2145 11 70
    [1,3,5,11,13,15,33] [39,55,65,143,165,195,429,715]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_1_11_17 :
    GrowCover (3*5^1*11*17) 14 ∧ raiseTests 1 1 1 1 11 17 14 = true := by
  refine ⟨seedFromCover (b:=1) (r:=11) (s:=17) (sixSeedCover 2805 14 71
    [1,3,5,11,15,17,33] [51,55,85,165,187,255,561,935]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_1_11_19 :
    GrowCover (3*5^1*11*19) 14 ∧ raiseTests 1 1 1 1 11 19 14 = true := by
  refine ⟨seedFromCover (b:=1) (r:=11) (s:=19) (sixSeedCover 3135 14 73
    [1,3,5,11,15,19,33] [55,57,95,165,209,285,627,1045]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_1_11_23 :
    GrowCover (3*5^1*11*23) 26 ∧ raiseTests 1 1 1 1 11 23 26 = true := by
  refine ⟨seedFromCover (b:=1) (r:=11) (s:=23) (sixSeedCover 3795 26 120
    [1,3,5,11,15,23,33,55] [69,115,165,253,345,759,1265]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_1_11_29 :
    GrowCover (3*5^1*11*29) 29 ∧ raiseTests 1 1 1 1 11 29 29 = true := by
  refine ⟨seedFromCover (b:=1) (r:=11) (s:=29) (sixSeedCover 4785 29 123
    [1,3,5,11,15,29,33,55] [87,145,165,319,435,957,1595]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_1_13_17 :
    GrowCover (3*5^1*13*17) 28 ∧ raiseTests 1 1 1 1 13 17 28 = true := by
  refine ⟨seedFromCover (b:=1) (r:=13) (s:=17) (sixSeedCover 3315 28 116
    [1,3,5,13,15,17,39,51] [65,85,195,221,255,663,1105]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_1_13_19 :
    GrowCover (3*5^1*13*19) 50 ∧ raiseTests 1 1 1 1 13 19 50 = true := by
  refine ⟨seedFromCover (b:=1) (r:=13) (s:=19) (sixSeedCover 3705 50 167
    [1,3,5,13,15,19,39,57,65] [95,195,247,285,741,1235]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_1_13_23 :
    GrowCover (3*5^1*13*23) 65 ∧ raiseTests 1 1 1 1 13 23 65 = true := by
  refine ⟨seedFromCover (b:=1) (r:=13) (s:=23) (sixSeedCover 4485 65 283
    [1,3,5,13,15,23,39,65,69,115] [195,299,345,897,1495]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_2_7_11 :
    GrowCover (3*5^2*7*11) 3 ∧ raiseTests 1 2 1 1 7 11 3 = true := by
  refine ⟨seedFromCover (b:=2) (r:=7) (s:=11) (sixSeedCover 5775 3 13
    [1,3,5,7] [11,15,21,25,33,35,55,75,77,105,165,175,231,275,385,525,825,1155,1925]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_2_7_13 :
    GrowCover (3*5^2*7*13) 3 ∧ raiseTests 1 2 1 1 7 13 3 = true := by
  refine ⟨seedFromCover (b:=2) (r:=7) (s:=13) (sixSeedCover 6825 3 26
    [1,3,5,7,13] [15,21,25,35,39,65,75,91,105,175,195,273,325,455,525,975,1365,2275]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_2_7_17 :
    GrowCover (3*5^2*7*17) 15 ∧ raiseTests 1 2 1 1 7 17 15 = true := by
  refine ⟨seedFromCover (b:=2) (r:=7) (s:=17) (sixSeedCover 8925 15 54
    [1,3,5,7,15,17,21] [25,35,51,75,85,105,119,175,255,357,425,525,595,1275,1785,2975]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_2_7_19 :
    GrowCover (3*5^2*7*19) 18 ∧ raiseTests 1 2 1 1 7 19 18 = true := by
  refine ⟨seedFromCover (b:=2) (r:=7) (s:=19) (sixSeedCover 9975 18 53
    [1,3,5,7,15,19,21] [25,35,57,75,95,105,133,175,285,399,475,525,665,1425,1995,3325]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_2_7_23 :
    GrowCover (3*5^2*7*23) 18 ∧ raiseTests 1 2 1 1 7 23 18 = true := by
  refine ⟨seedFromCover (b:=2) (r:=7) (s:=23) (sixSeedCover 12075 18 57
    [1,3,5,7,15,21,23] [25,35,69,75,105,115,161,175,345,483,525,575,805,1725,2415,4025]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_2_7_29 :
    GrowCover (3*5^2*7*29) 18 ∧ raiseTests 1 2 1 1 7 29 18 = true := by
  refine ⟨seedFromCover (b:=2) (r:=7) (s:=29) (sixSeedCover 15225 18 59
    [1,3,5,7,15,21,25] [29,35,75,87,105,145,175,203,435,525,609,725,1015,2175,3045,5075]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_2_7_31 :
    GrowCover (3*5^2*7*31) 18 ∧ raiseTests 1 2 1 1 7 31 18 = true := by
  refine ⟨seedFromCover (b:=2) (r:=7) (s:=31) (sixSeedCover 16275 18 59
    [1,3,5,7,15,21,25] [31,35,75,93,105,155,175,217,465,525,651,775,1085,2325,3255,5425]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_2_7_37 :
    GrowCover (3*5^2*7*37) 18 ∧ raiseTests 1 2 1 1 7 37 18 = true := by
  refine ⟨seedFromCover (b:=2) (r:=7) (s:=37) (sixSeedCover 19425 18 59
    [1,3,5,7,15,21,25] [35,37,75,105,111,175,185,259,525,555,777,925,1295,2775,3885,6475]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_2_7_41 :
    GrowCover (3*5^2*7*41) 18 ∧ raiseTests 1 2 1 1 7 41 18 = true := by
  refine ⟨seedFromCover (b:=2) (r:=7) (s:=41) (sixSeedCover 21525 18 59
    [1,3,5,7,15,21,25] [35,41,75,105,123,175,205,287,525,615,861,1025,1435,3075,4305,7175]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_2_7_43 :
    GrowCover (3*5^2*7*43) 18 ∧ raiseTests 1 2 1 1 7 43 18 = true := by
  refine ⟨seedFromCover (b:=2) (r:=7) (s:=43) (sixSeedCover 22575 18 59
    [1,3,5,7,15,21,25] [35,43,75,105,129,175,215,301,525,645,903,1075,1505,3225,4515,7525]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_2_7_47 :
    GrowCover (3*5^2*7*47) 18 ∧ raiseTests 1 2 1 1 7 47 18 = true := by
  refine ⟨seedFromCover (b:=2) (r:=7) (s:=47) (sixSeedCover 24675 18 59
    [1,3,5,7,15,21,25] [35,47,75,105,141,175,235,329,525,705,987,1175,1645,3525,4935,8225]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_2_7_53 :
    GrowCover (3*5^2*7*53) 18 ∧ raiseTests 1 2 1 1 7 53 18 = true := by
  refine ⟨seedFromCover (b:=2) (r:=7) (s:=53) (sixSeedCover 27825 18 59
    [1,3,5,7,15,21,25] [35,53,75,105,159,175,265,371,525,795,1113,1325,1855,3975,5565,9275]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_2_7_59 :
    GrowCover (3*5^2*7*59) 18 ∧ raiseTests 1 2 1 1 7 59 18 = true := by
  refine ⟨seedFromCover (b:=2) (r:=7) (s:=59) (sixSeedCover 30975 18 59
    [1,3,5,7,15,21,25] [35,59,75,105,175,177,295,413,525,885,1239,1475,2065,4425,6195,10325]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_2_7_61 :
    GrowCover (3*5^2*7*61) 18 ∧ raiseTests 1 2 1 1 7 61 18 = true := by
  refine ⟨seedFromCover (b:=2) (r:=7) (s:=61) (sixSeedCover 32025 18 59
    [1,3,5,7,15,21,25] [35,61,75,105,175,183,305,427,525,915,1281,1525,2135,4575,6405,10675]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_2_7_67 :
    GrowCover (3*5^2*7*67) 18 ∧ raiseTests 1 2 1 1 7 67 18 = true := by
  refine ⟨seedFromCover (b:=2) (r:=7) (s:=67) (sixSeedCover 35175 18 59
    [1,3,5,7,15,21,25] [35,67,75,105,175,201,335,469,525,1005,1407,1675,2345,5025,7035,11725]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_2_7_71 :
    GrowCover (3*5^2*7*71) 18 ∧ raiseTests 1 2 1 1 7 71 18 = true := by
  refine ⟨seedFromCover (b:=2) (r:=7) (s:=71) (sixSeedCover 37275 18 59
    [1,3,5,7,15,21,25] [35,71,75,105,175,213,355,497,525,1065,1491,1775,2485,5325,7455,12425]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_2_7_73 :
    GrowCover (3*5^2*7*73) 18 ∧ raiseTests 1 2 1 1 7 73 18 = true := by
  refine ⟨seedFromCover (b:=2) (r:=7) (s:=73) (sixSeedCover 38325 18 59
    [1,3,5,7,15,21,25] [35,73,75,105,175,219,365,511,525,1095,1533,1825,2555,5475,7665,12775]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_2_7_79 :
    GrowCover (3*5^2*7*79) 18 ∧ raiseTests 1 2 1 1 7 79 18 = true := by
  refine ⟨seedFromCover (b:=2) (r:=7) (s:=79) (sixSeedCover 41475 18 59
    [1,3,5,7,15,21,25] [35,75,79,105,175,237,395,525,553,1185,1659,1975,2765,5925,8295,13825]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_2_7_83 :
    GrowCover (3*5^2*7*83) 18 ∧ raiseTests 1 2 1 1 7 83 18 = true := by
  refine ⟨seedFromCover (b:=2) (r:=7) (s:=83) (sixSeedCover 43575 18 59
    [1,3,5,7,15,21,25] [35,75,83,105,175,249,415,525,581,1245,1743,2075,2905,6225,8715,14525]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_2_7_89 :
    GrowCover (3*5^2*7*89) 18 ∧ raiseTests 1 2 1 1 7 89 18 = true := by
  refine ⟨seedFromCover (b:=2) (r:=7) (s:=89) (sixSeedCover 46725 18 59
    [1,3,5,7,15,21,25] [35,75,89,105,175,267,445,525,623,1335,1869,2225,3115,6675,9345,15575]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_2_7_97 :
    GrowCover (3*5^2*7*97) 18 ∧ raiseTests 1 2 1 1 7 97 18 = true := by
  refine ⟨seedFromCover (b:=2) (r:=7) (s:=97) (sixSeedCover 50925 18 59
    [1,3,5,7,15,21,25] [35,75,97,105,175,291,485,525,679,1455,2037,2425,3395,7275,10185,16975]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_2_7_101 :
    GrowCover (3*5^2*7*101) 18 ∧ raiseTests 1 2 1 1 7 101 18 = true := by
  refine ⟨seedFromCover (b:=2) (r:=7) (s:=101) (sixSeedCover 53025 18 59
    [1,3,5,7,15,21,25] [35,75,101,105,175,303,505,525,707,1515,2121,2525,3535,7575,10605,17675]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_2_7_103 :
    GrowCover (3*5^2*7*103) 18 ∧ raiseTests 1 2 1 1 7 103 18 = true := by
  refine ⟨seedFromCover (b:=2) (r:=7) (s:=103) (sixSeedCover 54075 18 59
    [1,3,5,7,15,21,25] [35,75,103,105,175,309,515,525,721,1545,2163,2575,3605,7725,10815,18025]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_2_11_13 :
    GrowCover (3*5^2*11*13) 11 ∧ raiseTests 1 2 1 1 11 13 11 = true := by
  refine ⟨seedFromCover (b:=2) (r:=11) (s:=13) (sixSeedCover 10725 11 37
    [1,3,5,11,13,15] [25,33,39,55,65,75,143,165,195,275,325,429,715,825,975,2145,3575]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_2_11_17 :
    GrowCover (3*5^2*11*17) 14 ∧ raiseTests 1 2 1 1 11 17 14 = true := by
  refine ⟨seedFromCover (b:=2) (r:=11) (s:=17) (sixSeedCover 14025 14 38
    [1,3,5,11,15,17] [25,33,51,55,75,85,165,187,255,275,425,561,825,935,1275,2805,4675]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_2_11_19 :
    GrowCover (3*5^2*11*19) 14 ∧ raiseTests 1 2 1 1 11 19 14 = true := by
  refine ⟨seedFromCover (b:=2) (r:=11) (s:=19) (sixSeedCover 15675 14 40
    [1,3,5,11,15,19] [25,33,55,57,75,95,165,209,275,285,475,627,825,1045,1425,3135,5225]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_2_11_23 :
    GrowCover (3*5^2*11*23) 23 ∧ raiseTests 1 2 1 1 11 23 23 = true := by
  refine ⟨seedFromCover (b:=2) (r:=11) (s:=23) (sixSeedCover 18975 23 60
    [1,3,5,11,15,23,25] [33,55,69,75,115,165,253,275,345,575,759,825,1265,1725,3795,6325]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_2_11_29 :
    GrowCover (3*5^2*11*29) 23 ∧ raiseTests 1 2 1 1 11 29 23 = true := by
  refine ⟨seedFromCover (b:=2) (r:=11) (s:=29) (sixSeedCover 23925 23 66
    [1,3,5,11,15,25,29] [33,55,75,87,145,165,275,319,435,725,825,957,1595,2175,4785,7975]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_2_13_17 :
    GrowCover (3*5^2*13*17) 28 ∧ raiseTests 1 2 1 1 13 17 28 = true := by
  refine ⟨seedFromCover (b:=2) (r:=13) (s:=17) (sixSeedCover 16575 28 90
    [1,3,5,13,15,17,25,39] [51,65,75,85,195,221,255,325,425,663,975,1105,1275,3315,5525]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_2_13_19 :
    GrowCover (3*5^2*13*19) 13 ∧ raiseTests 1 2 1 1 13 19 13 = true := by
  refine ⟨seedFromCover (b:=2) (r:=13) (s:=19) (sixSeedCover 18525 13 68
    [1,3,5,13,15,19,25] [39,57,65,75,95,195,247,285,325,475,741,975,1235,1425,3705,6175]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_2_13_23 :
    GrowCover (3*5^2*13*23) 51 ∧ raiseTests 1 2 1 1 13 23 51 = true := by
  refine ⟨seedFromCover (b:=2) (r:=13) (s:=23) (sixSeedCover 22425 51 138
    [1,3,5,13,15,23,25,39,65] [69,75,115,195,299,325,345,575,897,975,1495,1725,4485,7475]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

private theorem seed_2_17_19 :
    GrowCover (3*5^2*17*19) 15 ∧ raiseTests 1 2 1 1 17 19 15 = true := by
  refine ⟨seedFromCover (b:=2) (r:=17) (s:=19) (sixSeedCover 24225 15 70
    [1,3,5,15,17,19,25] [51,57,75,85,95,255,285,323,425,475,969,1275,1425,1615,4845,8075]
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide) (by decide)) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1500000 in
theorem sixUniformFirstFour (b c d r s : ℕ) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hpairs : (r,s) ∈ OMA.WeirdSeven.SixOne.sixOnePrefixes)
    (hsmall : b = 1 → ((r=7 ∧ s ≤ 41) ∨ (r=11 ∧ s ≤ 19) ∨ (r=13 ∧ s=17))) :
    let k := 3*5^b*r^c*s^d
    let L := sixLower b r s
    Cover k.properDivisors L (sigma 1 k-k-L) := by
  have supply : 0 < r ∧ 0 < s ∧ GrowCover (3*5^(min b 2)*r*s) (sixLower b r s) ∧
      raiseTests 1 (min b 2) 1 1 r s (sixLower b r s) = true := by
    by_cases h1 : b=1
    · subst b
      have fin : (OMA.WeirdSeven.SixOne.sixOnePrefixes.filter fun z =>
          decide ((z.1=7 ∧ z.2 ≤ 41) ∨ (z.1=11 ∧ z.2 ≤ 19) ∨ (z.1=13 ∧ z.2=17))) ⊆ seedPairs1 := by decide +kernel
      have h := fin (List.mem_filter.mpr ⟨hpairs,decide_eq_true (hsmall rfl)⟩)
      simp only [seedPairs1,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rw [show sixLower 1 7 11=3 by decide +kernel]
        exact ⟨by decide,by decide,seed_1_7_11⟩
      · rw [show sixLower 1 7 13=3 by decide +kernel]
        exact ⟨by decide,by decide,seed_1_7_13⟩
      · rw [show sixLower 1 7 17=15 by decide +kernel]
        exact ⟨by decide,by decide,seed_1_7_17⟩
      · rw [show sixLower 1 7 19=18 by decide +kernel]
        exact ⟨by decide,by decide,seed_1_7_19⟩
      · rw [show sixLower 1 7 23=18 by decide +kernel]
        exact ⟨by decide,by decide,seed_1_7_23⟩
      · rw [show sixLower 1 7 29=18 by decide +kernel]
        exact ⟨by decide,by decide,seed_1_7_29⟩
      · rw [show sixLower 1 7 31=18 by decide +kernel]
        exact ⟨by decide,by decide,seed_1_7_31⟩
      · rw [show sixLower 1 7 37=108 by decide +kernel]
        exact ⟨by decide,by decide,seed_1_7_37⟩
      · rw [show sixLower 1 7 41=18 by decide +kernel]
        exact ⟨by decide,by decide,seed_1_7_41⟩
      · rw [show sixLower 1 7 43=18 by decide +kernel]
        exact ⟨by decide,by decide,seed_1_7_43⟩
      · rw [show sixLower 1 7 47=18 by decide +kernel]
        exact ⟨by decide,by decide,seed_1_7_47⟩
      · rw [show sixLower 1 7 53=71 by decide +kernel]
        exact ⟨by decide,by decide,seed_1_7_53⟩
      · rw [show sixLower 1 7 59=74 by decide +kernel]
        exact ⟨by decide,by decide,seed_1_7_59⟩
      · rw [show sixLower 1 7 61=18 by decide +kernel]
        exact ⟨by decide,by decide,seed_1_7_61⟩
      · rw [show sixLower 1 7 67=18 by decide +kernel]
        exact ⟨by decide,by decide,seed_1_7_67⟩
      · rw [show sixLower 1 11 13=11 by decide +kernel]
        exact ⟨by decide,by decide,seed_1_11_13⟩
      · rw [show sixLower 1 11 17=14 by decide +kernel]
        exact ⟨by decide,by decide,seed_1_11_17⟩
      · rw [show sixLower 1 11 19=14 by decide +kernel]
        exact ⟨by decide,by decide,seed_1_11_19⟩
      · rw [show sixLower 1 11 23=26 by decide +kernel]
        exact ⟨by decide,by decide,seed_1_11_23⟩
      · rw [show sixLower 1 11 29=29 by decide +kernel]
        exact ⟨by decide,by decide,seed_1_11_29⟩
      · rw [show sixLower 1 13 17=28 by decide +kernel]
        exact ⟨by decide,by decide,seed_1_13_17⟩
      · rw [show sixLower 1 13 19=50 by decide +kernel]
        exact ⟨by decide,by decide,seed_1_13_19⟩
      · rw [show sixLower 1 13 23=65 by decide +kernel]
        exact ⟨by decide,by decide,seed_1_13_23⟩
    · have ea : min b 2 = 2 := Nat.min_eq_right (by omega)
      simp only [sixLower,ea]
      have h := hpairs
      simp only [OMA.WeirdSeven.SixOne.sixOnePrefixes,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rw [show sixSeedLower 2 7 11=3 by decide +kernel]
        exact ⟨by decide,by decide,seed_2_7_11⟩
      · rw [show sixSeedLower 2 7 13=3 by decide +kernel]
        exact ⟨by decide,by decide,seed_2_7_13⟩
      · rw [show sixSeedLower 2 7 17=15 by decide +kernel]
        exact ⟨by decide,by decide,seed_2_7_17⟩
      · rw [show sixSeedLower 2 7 19=18 by decide +kernel]
        exact ⟨by decide,by decide,seed_2_7_19⟩
      · rw [show sixSeedLower 2 7 23=18 by decide +kernel]
        exact ⟨by decide,by decide,seed_2_7_23⟩
      · rw [show sixSeedLower 2 7 29=18 by decide +kernel]
        exact ⟨by decide,by decide,seed_2_7_29⟩
      · rw [show sixSeedLower 2 7 31=18 by decide +kernel]
        exact ⟨by decide,by decide,seed_2_7_31⟩
      · rw [show sixSeedLower 2 7 37=18 by decide +kernel]
        exact ⟨by decide,by decide,seed_2_7_37⟩
      · rw [show sixSeedLower 2 7 41=18 by decide +kernel]
        exact ⟨by decide,by decide,seed_2_7_41⟩
      · rw [show sixSeedLower 2 7 43=18 by decide +kernel]
        exact ⟨by decide,by decide,seed_2_7_43⟩
      · rw [show sixSeedLower 2 7 47=18 by decide +kernel]
        exact ⟨by decide,by decide,seed_2_7_47⟩
      · rw [show sixSeedLower 2 7 53=18 by decide +kernel]
        exact ⟨by decide,by decide,seed_2_7_53⟩
      · rw [show sixSeedLower 2 7 59=18 by decide +kernel]
        exact ⟨by decide,by decide,seed_2_7_59⟩
      · rw [show sixSeedLower 2 7 61=18 by decide +kernel]
        exact ⟨by decide,by decide,seed_2_7_61⟩
      · rw [show sixSeedLower 2 7 67=18 by decide +kernel]
        exact ⟨by decide,by decide,seed_2_7_67⟩
      · rw [show sixSeedLower 2 7 71=18 by decide +kernel]
        exact ⟨by decide,by decide,seed_2_7_71⟩
      · rw [show sixSeedLower 2 7 73=18 by decide +kernel]
        exact ⟨by decide,by decide,seed_2_7_73⟩
      · rw [show sixSeedLower 2 7 79=18 by decide +kernel]
        exact ⟨by decide,by decide,seed_2_7_79⟩
      · rw [show sixSeedLower 2 7 83=18 by decide +kernel]
        exact ⟨by decide,by decide,seed_2_7_83⟩
      · rw [show sixSeedLower 2 7 89=18 by decide +kernel]
        exact ⟨by decide,by decide,seed_2_7_89⟩
      · rw [show sixSeedLower 2 7 97=18 by decide +kernel]
        exact ⟨by decide,by decide,seed_2_7_97⟩
      · rw [show sixSeedLower 2 7 101=18 by decide +kernel]
        exact ⟨by decide,by decide,seed_2_7_101⟩
      · rw [show sixSeedLower 2 7 103=18 by decide +kernel]
        exact ⟨by decide,by decide,seed_2_7_103⟩
      · rw [show sixSeedLower 2 11 13=11 by decide +kernel]
        exact ⟨by decide,by decide,seed_2_11_13⟩
      · rw [show sixSeedLower 2 11 17=14 by decide +kernel]
        exact ⟨by decide,by decide,seed_2_11_17⟩
      · rw [show sixSeedLower 2 11 19=14 by decide +kernel]
        exact ⟨by decide,by decide,seed_2_11_19⟩
      · rw [show sixSeedLower 2 11 23=23 by decide +kernel]
        exact ⟨by decide,by decide,seed_2_11_23⟩
      · rw [show sixSeedLower 2 11 29=23 by decide +kernel]
        exact ⟨by decide,by decide,seed_2_11_29⟩
      · rw [show sixSeedLower 2 13 17=28 by decide +kernel]
        exact ⟨by decide,by decide,seed_2_13_17⟩
      · rw [show sixSeedLower 2 13 19=13 by decide +kernel]
        exact ⟨by decide,by decide,seed_2_13_19⟩
      · rw [show sixSeedLower 2 13 23=51 by decide +kernel]
        exact ⟨by decide,by decide,seed_2_13_23⟩
      · rw [show sixSeedLower 2 17 19=15 by decide +kernel]
        exact ⟨by decide,by decide,seed_2_17_19⟩
  obtain ⟨hr,hs,base,check⟩ := supply
  have grow := sixGrowFromBase_le hr hs (Nat.min_le_left b 2) hc hd (by simpa only [pow_one] using base) check
  unfold GrowCover at grow
  have psum (n : ℕ) : n.properDivisors.sum id = sigma 1 n - n := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    simp
  simpa only [psum,pow_one] using grow

end OMA.WeirdSix.H1

open OMA.WeirdSeven.H3
namespace OMA.WeirdSix.H1

private def sixFactorial : ℕ := 12696403353658275925965100847566516959580321051449436762275840000000000000

private theorem sixFactorial_eq : sixFactorial = Nat.factorial 55 := by decide +kernel

/-- Above 55, every composite below 3000 has a common factor with 55!. -/
private def sixPrimeTest (n : ℕ) : Bool :=
  if n ≤ 55 then decide n.Prime else n.gcd sixFactorial == 1

private theorem sixPrimeTest_iff {n : ℕ} (hi : n < 3000) :
    sixPrimeTest n = true ↔ n.Prime := by
  by_cases h : n ≤ 55
  · simp [sixPrimeTest, h]
  simp only [sixPrimeTest, h, if_false, beq_iff_eq, sixFactorial_eq]
  change n.Coprime (Nat.factorial 55) ↔ n.Prime
  constructor
  · intro hc
    by_contra hn
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hn
    have hsmall : n.minFac ≤ 55 := by
      by_contra! hl
      have hb := Nat.pow_le_pow_left hl 2
      norm_num at hb
      omega
    exact hp.coprime_iff_not_dvd.mp (hc.coprime_dvd_left (Nat.minFac_dvd n))
      (hp.dvd_factorial.mpr hsmall)
  · intro hp
    exact hp.coprime_iff_not_dvd.mpr (fun hd => h (hp.dvd_factorial.mp hd))


def sixOneAtlas : List ℕ := [13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem sixOneAtlas_eq : sixOneAtlas =
    (List.range' 12 2988).filter sixPrimeTest := by decide +kernel

private theorem sixOneAtlasFull : Atlas 12 3000 sixOneAtlas := by
  rw [sixOneAtlas_eq]
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro p hp hl hh
    exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨hl, hh⟩, (sixPrimeTest_iff hh).mpr hp⟩
  · exact (List.pairwise_lt_range' 1 (by decide)).filter _
  · intro p hp
    exact List.mem_range'_1.mp (List.mem_filter.mp hp).1

private theorem sixOneAtlasDropThrough {lo sentinel s : ℕ} {ps : List ℕ}
    (hA : Atlas lo sentinel ps) (hlo : lo ≤ s+1) (hhi : s < sentinel) :
    Atlas (s+1) sentinel (ps.dropWhile (· ≤ s)) := by
  induction ps generalizing lo with
  | nil =>
    refine ⟨hhi, ?_, .nil, ?_⟩
    · intro q hp hq hq'
      exact hA.complete q hp (hlo.trans hq) hq'
    · simp
  | cons q qs ih =>
    by_cases hq : q ≤ s
    · simpa [List.dropWhile_cons, hq] using ih hA.tail (by omega)
    · simp only [List.dropWhile_cons, decide_eq_true_eq, hq, ↓reduceIte]
      refine ⟨hhi, fun p hp hl hh => hA.complete p hp (hlo.trans hl) hh, hA.sorted, ?_⟩
      intro p hm
      refine ⟨?_, (hA.bounds p hm).2⟩
      rcases List.mem_cons.mp hm with rfl | hm'
      · omega
      · have := (List.pairwise_cons.mp hA.sorted).1 p hm'
        omega

theorem sixOneAtlasAfter {s : ℕ} (h : 11 ≤ s ∧ s < 3000) :
    Atlas (s+1) 3000 (sixOneAtlas.dropWhile (· ≤ s)) :=
  sixOneAtlasDropThrough sixOneAtlasFull (by omega) h.2

end OMA.WeirdSix.H1

/- Specialize the six-prime adapter to the verified H1 seed covers and prime atlas. -/
open OMA.WeirdSeven.SixOne
namespace OMA.WeirdSix.H1

abbrev SixTable (T : TailTest) : Prop := SixTableFor T sixLower sixOneAtlas

private theorem sixSupportLimits (b r s : ℕ) (hb : 1 ≤ b) (_b23 : b ≤ 23)
    (hm : (r,s) ∈ sixOnePrefixes) (ht : SixLinear b r s) :
    1 ≤ sixLower b r s ∧ s < 3000 := by
  by_cases he : b = 1
  · subst b
    have check : (sixOnePrefixes.all fun z =>
      decide (SixLinear 1 z.1 z.2 → 1 ≤ sixLower 1 z.1 z.2 ∧ z.2 < 3000)) = true := by decide +kernel
    exact (of_decide_eq_true (List.all_eq_true.mp check (r,s) hm)) ht
  · have he2 : 2 ≤ b := by omega
    have check : (sixOnePrefixes.all fun z =>
      decide (1 ≤ sixLower 2 z.1 z.2 ∧ z.2 < 3000)) = true := by decide +kernel
    have hlow : sixLower b r s = sixLower 2 r s := by simp [sixLower,Nat.min_eq_right he2]
    rw [hlow]
    exact of_decide_eq_true (List.all_eq_true.mp check (r,s) hm)


theorem sixLeafFromRows {T : TailTest} (table : SixTable T) (afterSound : SixTailSound T) :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1.H1 :=
  sixFinalFactors table afterSound sixUniformFirstFour sixOneAtlasAfter sixSupportLimits
    (fun ab h v5 => sixOneLinearFive ab h.sorted h.firstPower h.r_le_19 v5)

theorem sixLeafFromStandardRows (table : SixTable afterFourSixOK) :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1.H1 :=
  sixLeafFromRows table afterFourSixSound

end OMA.WeirdSix.H1

open ArithmeticFunction OMA.WeirdSeven OMA.WeirdSeven.H3
namespace OMA.WeirdSix.H3

def terminalSixOK (L k s first : ℕ) : Bool :=
  if 2*k ≤ s then true else
    let d := 2*k-s
    let hi := min ((s-1)/d) ((cap-1)/k)
    let q := s/d+1
    (decide (hi < first) || (scalarRange L k s first hi && decide (hi*d+L ≤ s))) &&
    (decide (q < first ∨ 2*k ≤ q*d ∨ cap ≤ k*q*q) ||
      repeatedOK L k s q 11 q (q+1))

theorem terminalSixOK_sound {k s L first q e : ℕ}
    (ok : terminalSixOK L k s first = true) (hq : 1 < q) (hfirst : first ≤ q)
    (he : 1 ≤ e) (he12 : e ≤ 12) (hfit : k*q^e < cap)
    (hab : 2*(k*q^e) < s*geomExec q e)
    (hprev : ∀ i < e, s*geomExec q i < 2*k*q^i)
    (hsup : 2*k*(q-1)<s*q) :
    scalarRange L k s q q = true ∧ 2*(k*q^e)+L ≤ s*geomExec q e := by
  have hd : s<2*k := by simpa [geomExec] using hprev 0 (by omega)
  unfold terminalSixOK at ok
  simp only [if_neg (not_le_of_gt hd), Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at ok
  rcases ok with ⟨hlinear,hrepeat⟩
  by_cases heq : e=1
  · subst e
    simp only [geomExec, one_mul, pow_one] at hfit hab ⊢
    have ⟨hq1,hq2,hex⟩ := terminalLinearBounds hd (by simpa [Nat.mul_assoc] using hab) hfit
    have hhi := le_min hq1 hq2
    rcases hlinear with h | ⟨good,large⟩
    · omega
    · refine ⟨scalarRange_at good hfirst hhi, ?_⟩
      have h := Nat.mul_le_mul_right (2*k-s) hhi
      rw [Nat.mul_comm (2*k-s)] at hex
      rw [Nat.mul_assoc] at hex
      omega
  · have h1 : s*(q+1)<2*k*q := by simpa [geomExec] using hprev 1 (by omega)
    have ⟨_,hupper,hqeq⟩ := terminalRepeatedBounds hd h1 hsup
    have hsmall := (Nat.mul_le_mul_left k (Nat.pow_le_pow_right (by omega : 0<q)
      (show 2≤e by omega))).trans_lt hfit
    rw [pow_two, ← Nat.mul_assoc] at hsmall
    have hadd : s+(2*k-s)=2*k := by omega
    rw [←hqeq] at hrepeat
    rcases hrepeat with h | check
    · omega
    · apply repeatedOK_sound (j:=1) (fuel:=11) (by omega) hfit hab hprev (by omega) (by omega)
      simpa [geomExec] using check

theorem terminalSixPseudo {k q e s L first : ℕ} (ok : terminalSixOK L k s first = true)
    (hk : 0 < k) (hs : sigma 1 k = s) (hp : q.Prime) (hc : q.Coprime k)
    (hfirst : first ≤ q) (he : 1 ≤ e) (he12 : e ≤ 12) (hfit : k*q^e < cap)
    (hab : 2*(k*q^e) < sigma 1 (k*q^e))
    (hprev : ∀ i < e, sigma 1 (k*q^i) < 2*(k*q^i)) (hL : 1 ≤ L)
    (base : Cover k.properDivisors L (s-k-L)) : (k*q^e).Pseudoperfect := by
  have hsig (i : ℕ) : sigma 1 (k*q^i) = s*geomExec q i := by
    rw [sigma_mul_lastPower hp hc, hs]
  have ha := hab
  rw [hsig] at ha
  have hpre (i : ℕ) (hi : i < e) : s*geomExec q i < 2*k*q^i := by
    simpa only [hsig, Nat.mul_assoc] using hprev i hi
  have ⟨hscalar, hlarge⟩ := terminalSixOK_sound ok hp.one_lt hfirst he he12 hfit ha hpre
    (terminalUpper_of_abundant hp.one_lt ha)
  simp only [scalarRange, Bool.and_eq_true, decide_eq_true_eq] at hscalar
  have hks : k ≤ s := by
    rw [← hs, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hcov := coverPrimePowerScalar (e := e) hp hk hc (hs.trans (Nat.sub_add_cancel hks).symm)
    hL hscalar.1.1 base hscalar.1.2 hscalar.2
  have hkdef : s < 2*k := by simpa [geomExec] using hpre 0 (by omega)
  have hkn : k ≤ k*q^e := Nat.le_mul_of_pos_right k (pow_pos hp.pos _)
  rw [← hsig] at hlarge
  apply pseudoOfExcessCover (E := sigma 1 (k*q^e)-2*(k*q^e))
    (Nat.mul_pos hk (pow_pos hp.pos _)) (fun _ hx => hx) hcov
  all_goals omega

def afterFourSixOK (L k s sentinel : ℕ) (ps : List ℕ) : Bool :=
  decide (2*k ≤ s) || eachPrime L k s 1 sentinel
    (fun u v first _ => terminalSixOK L u v first) ps

theorem afterFourSixSound (pre : List (ℕ×ℕ)) {n L lo sentinel t q et eq : ℕ}
    {ps : List ℕ} (atlas : Atlas lo sentinel ps)
    (value : factValue (pre ++ [(t,et),(q,eq)]) = n)
    (valid : factValid (pre ++ [(t,et),(q,eq)]) = true)
    (small : n < cap) (ab : n.Abundant) (primitive : ∀ d ∈ n.properDivisors, d.Deficient)
    (hL : 1 ≤ L) (hlo : 2 ≤ lo) (order : lo ≤ t ∧ t < q)
    (exp : 1≤et ∧ et≤16 ∧ 1≤eq ∧ eq≤12)
    (cover : Cover (factValue pre).properDivisors L (factSigma pre-factValue pre-L))
    (check : afterFourSixOK L (factValue pre) (factSigma pre) sentinel ps = true) :
    n.Pseudoperfect := by
  obtain ⟨hlt,htq⟩ := order
  obtain ⟨ht0,ht16,hq0,hq12⟩ := exp
  have posExp : ∀ a ∈ [(t,et),(q,eq)], 0 < a.2 := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> assumption
  have hdef := prefixSigmaLt value valid posExp (by simp) primitive
  simp only [afterFourSixOK, Bool.or_eq_true, decide_eq_true_eq] at check
  have htCheck := check.resolve_left (not_le_of_gt hdef)
  have tTail : ∀ a ∈ [(q,eq)], t < a.1 ∧ 1 ≤ a.2 := by
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact ⟨htq,hq0⟩
  let pre2 := pre ++ [(t,et)]
  obtain ⟨post, atlasU, coverU, checkU⟩ := advancePrime pre [(q,eq)]
    (next := fun x y first _ => terminalSixOK L x y first)
    value valid small ab primitive hL hlo hlt ⟨ht0,ht16⟩ tTail (by simp)
    atlas cover htCheck
  have valueU : factValue (pre2 ++ [(q,eq)]) = n := by simpa [pre2] using value
  have validU : factValid (pre2 ++ [(q,eq)]) = true := by simpa [pre2] using valid
  have ⟨hv, h1, hcop⟩ := factValid_append_split validU
  have hp : q.Prime := by simpa [factValid, factValue] using h1
  have hc : q.Coprime (factValue pre2) := (Nat.coprime_pow_left_iff hq0 _ _).mp
    (by simpa [factValue] using hcop.symm)
  have hk := factValue_pos_of_valid hv
  have hs := sigmaFact pre2 hv
  have hn : factValue pre2*q^eq = n := by simpa [factValue_append_factors, factValue] using valueU
  have abundance : 2*n < sigma 1 n := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Abundant at ab
    omega
  rw [← hn]
  apply terminalSixPseudo (s := factSigma pre2) checkU hk hs hp hc (atlasU.head_le hp htq)
    hq0 hq12 (hn ▸ small) (hn ▸ abundance) _ hL coverU
  intro i hi
  rw [sigma_mul_lastPower hp hc, geomExec_eq_geom, hs]
  exact intermediateDef (R:=1) (n:=n) hk hp hc (by decide) (by simpa using hn.symm)
    hs.symm primitive i hi.le (Or.inl hi)

end OMA.WeirdSix.H3

open OMA.WeirdSeven OMA.WeirdSeven.H3
namespace OMA.WeirdSix.H3

def fastFourOK (L k s first : ℕ) : Bool :=
  let S := s-k
  let hi := (4*k-1)/(2*k-s)
  decide (L ≤ Nat.gcd (2*k) s) &&
    scalarRange L k s first hi &&
    decide (cap*L ≤ (k*first)*(first*S+1-2*L))

def afterFourFastOK (L k s sentinel : ℕ) (ps : List ℕ) : Bool :=
  fastFourOK L k s (ps.headD sentinel) || afterFourSixOK L k s sentinel ps

end OMA.WeirdSix.H3

open ArithmeticFunction OMA.WeirdSeven OMA.WeirdSeven.H3
namespace OMA.WeirdSix.H3

private theorem widthScale {a b t L : ℕ} (hL : 0<L) (ht : 0<t)
    (h : a+2*L ≤ b+1) : t*a+2*L ≤ t*b+1 := by
  have hm := Nat.mul_le_mul_left t (show a+(2*L-1) ≤ b by omega)
  have hs := Nat.le_mul_of_pos_left (2*L-1) ht
  rw [Nat.mul_add] at hm
  omega

private theorem leGeom (p i : ℕ) : p^i ≤ geomExec p i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ, geomExec]
    exact (Nat.mul_le_mul_right p ih).trans (Nat.le_succ _)

theorem fastFourPseudo {L k s first p q e f : ℕ}
    (ok : fastFourOK L k s first = true) (hk : 0<k) (hs : sigma 1 k = s)
    (hpp : p.Prime) (hqp : q.Prime) (hpc : p.Coprime k) (hqc : q.Coprime (k*p^e))
    (he : 1≤e) (hf : 1≤f) (hfirst : first≤p) (hpq : p<q)
    (hdef : s<2*k) (hupper : 2*k*(p-1)^2<s*p^2)
    (hfit : k*p^e*q^f<cap) (hab : 2*(k*p^e*q^f) < sigma 1 (k*p^e*q^f))
    (hL : 1≤L) (base : Cover k.properDivisors L (s-k-L)) : (k*p^e*q^f).Pseudoperfect := by
  let S := s-k
  let z := p^e
  let x := k*z
  let y := s*geomExec p e
  let U := y-x
  have hks : k ≤ s := by
    rw [←hs, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hS : S+k=s := Nat.sub_add_cancel hks
  have hpd := prefixPrimeScalar hk hpp.two_le (by decide : 0<2) hupper
  have phi : p ≤ (4*k-1)/(2*k-s) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0<2*k-s)).mpr
    omega
  simp only [fastFourOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  have hgcd := ok.1.1
  have sc := scalarRange_at ok.1.2 hfirst phi
  simp only [scalarRange, Bool.and_eq_true, decide_eq_true_eq] at sc
  have sLo : 2*L ≤ S := sc.1.1
  have cp := coverPrimePowerScalar (e:=e) hpp hk hpc (hs.trans hS.symm) hL sLo base sc.1.2 sc.2
  have sx : sigma 1 x=y := by rw [show x=k*p^e from rfl, sigma_mul_lastPower hpp hpc, hs]
  have sy : z*S+x ≤ y := by
    calc
      z*S+x = (S+k)*z := by dsimp [x]; ring
      _ = s*z := by rw [hS]
      _ ≤ s*geomExec p e := Nat.mul_le_mul_left s (leGeom p e)
  have ubd : z*S ≤ U := by dsimp [U]; omega
  have zp : p ≤ z := by simpa [z] using Nat.pow_le_pow_right hpp.pos he
  have zpos : 0<z := pow_pos hpp.pos _
  have xpos : 0<x := Nat.mul_pos hk zpos
  have fst : first ≤ z := hfirst.trans zp
  have us : S ≤ U := (Nat.le_mul_of_pos_left S zpos).trans ubd
  have uS : U+x=y := Nat.sub_add_cancel (by omega)
  have lo : x+2*L ≤ q*U+1 := by
    have hm := widthScale hL zpos sc.2
    have hmul := Nat.mul_le_mul_left q ubd
    have hcmp := Nat.mul_le_mul_right (z*S) hpq.le
    change x+2*L ≤ q*U+1
    dsimp [x]
    calc
      k*z+2*L = z*k+2*L := by rw [Nat.mul_comm k]
      _ ≤ z*(p*S)+1 := hm
      _ = p*(z*S)+1 := by ring
      _ ≤ _ := by omega
  have xq : x*q < cap := by
    apply lt_of_le_of_lt _ hfit
    exact Nat.mul_le_mul_left x (by simpa using Nat.pow_le_pow_right hqp.pos hf)
  have hi : q*L+2*L ≤ U+1 := by
    have u0 := (Nat.mul_le_mul_right S fst).trans ubd
    have x0 := Nat.mul_le_mul_left k fst
    have hc : cap*L ≤ x*(U+1-2*L) :=
      ok.2.trans (Nat.mul_le_mul x0 (Nat.sub_le_sub_right (Nat.add_le_add_right u0 1) _))
    have hxL : x*(q*L) ≤ x*(U+1-2*L) := by
      rw [←Nat.mul_assoc]
      exact (Nat.mul_le_mul_right L xq.le).trans hc
    have := Nat.le_of_mul_le_mul_left hxL xpos
    omega
  change Cover x.properDivisors L (sigma 1 x - x - L) at cp
  rw [sx] at cp
  have cq := coverPrimePowerScalar (e:=f) hqp xpos hqc (sx.trans uS.symm) hL
    (sLo.trans us) cp hi lo
  let N := x*q^f
  have sigmaN : sigma 1 N = y*geomExec q f := sigma_mul_lastPower hqp hqc f |>.trans (by rw [sx])
  have ngcd : Nat.gcd (2*k) s ∣ 2*N := by
    have h : Nat.gcd (2*k) s ∣ (2*k)*(z*q^f) := dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) _
    simpa [N,x,Nat.mul_assoc] using h
  have sgcd : Nat.gcd (2*k) s ∣ sigma 1 N := by
    rw [sigmaN]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_right ..) _) _
  have hposE : 0<sigma 1 N-2*N := Nat.sub_pos_of_lt hab
  have hEL := hgcd.trans (Nat.le_of_dvd hposE (Nat.dvd_sub sgcd ngcd))
  have kN : k ≤ N := (Nat.le_mul_of_pos_right k zpos).trans
    (Nat.le_mul_of_pos_right x (pow_pos hqp.pos _))
  have hLS : L ≤ k := by dsimp [S] at sLo; omega
  have hnL : L ≤ N := hLS.trans kN
  obtain ⟨A,hA,hsum⟩ := cq N hnL (show N ≤ sigma 1 N - N - L by omega)
  exact ⟨Nat.mul_pos xpos (pow_pos hqp.pos _),A,hA,hsum⟩

end OMA.WeirdSix.H3

open ArithmeticFunction OMA.WeirdSeven OMA.WeirdSeven.H3

namespace OMA.WeirdSix.H3

theorem fastFourSound (pre : List (ℕ×ℕ)) {n L first p q e f : ℕ}
    (value : factValue (pre ++ [(p,e),(q,f)]) = n)
    (valid : factValid (pre ++ [(p,e),(q,f)]) = true)
    (small : n < cap) (ab : n.Abundant) (primitive : ∀ d ∈ n.properDivisors, d.Deficient)
    (hL : 1 ≤ L) (hfirst : first ≤ p) (hpq : p < q) (he : 1 ≤ e) (hf : 1 ≤ f)
    (cover : Cover (factValue pre).properDivisors L (factSigma pre-factValue pre-L))
    (ok : fastFourOK L (factValue pre) (factSigma pre) first = true) :
    n.Pseudoperfect := by
  obtain ⟨hv,htail,hcop⟩ := factValid_append_split valid
  have hpp : p.Prime := h3PrimeIn htail (List.mem_cons_self (a:=(p,e)) (l:=[(q,f)]))
  have hqp : q.Prime := h3PrimeIn htail (List.mem_cons_of_mem _ (List.mem_cons_self (a:=(q,f)) (l:=[])))
  have hpc : p.Coprime (factValue pre) := by
    apply Nat.Coprime.symm
    apply hcop.coprime_dvd_right
    exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega : e≠0)) _
  let last := pre++[(p,e)]
  have hxv : factValid (last++[(q,f)])=true := by simpa [last] using valid
  obtain ⟨_,_,hcop2⟩ := factValid_append_split hxv
  have hqc : q.Coprime (factValue pre*p^e) := by
    simpa [last, factValue_append_factors, factValue] using
      (Nat.coprime_pow_left_iff hf _ _).mp (by simpa [factValue] using hcop2.symm :
        (q^f).Coprime (factValue last))
  have htailprop : ∀ a ∈ [(p,e),(q,f)], p ≤ a.1 ∧ 1 ≤ a.2 := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨le_rfl,he⟩
    · exact ⟨hpq.le,hf⟩
  have hdef := prefixSigmaLt value valid (fun a ha => (htailprop a ha).2) (by simp) primitive
  have hnum : factValue pre * factValue [(p,e),(q,f)] = n := by
    simpa only [factValue_append_factors] using value
  have hsig : factSigma pre * factSigma [(p,e),(q,f)] = sigma 1 n := by
    rw [← h3SigmaAppend, ←value]
    exact (sigmaFact _ valid).symm
  have abundance : 2*n < sigma 1 n := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Abundant at ab
    omega
  have bound := prefixCut hpp.two_le htailprop (hnum ▸ small) (by rw [hnum,hsig]; exact abundance)
  have hN : factValue pre*p^e*q^f = n := by simpa [factValue,Nat.mul_assoc] using hnum
  rw [←hN]
  exact fastFourPseudo ok (factValue_pos_of_valid hv) (sigmaFact pre hv) hpp hqp hpc hqc
    he hf hfirst hpq hdef bound.2 (hN ▸ small) (hN ▸ abundance) hL cover

theorem afterFourFastSound (pre : List (ℕ×ℕ)) {n L lo sentinel t q et eq : ℕ}
    {ps : List ℕ} (atlas : Atlas lo sentinel ps)
    (value : factValue (pre ++ [(t,et),(q,eq)]) = n)
    (valid : factValid (pre ++ [(t,et),(q,eq)]) = true)
    (small : n < cap) (ab : n.Abundant) (primitive : ∀ d ∈ n.properDivisors, d.Deficient)
    (hL : 1 ≤ L) (hlo : 2 ≤ lo) (order : lo ≤ t ∧ t < q)
    (exp : 1≤et ∧ et≤16 ∧ 1≤eq ∧ eq≤12)
    (cover : Cover (factValue pre).properDivisors L (factSigma pre-factValue pre-L))
    (check : afterFourFastOK L (factValue pre) (factSigma pre) sentinel ps = true) :
    n.Pseudoperfect := by
  simp only [afterFourFastOK, Bool.or_eq_true] at check
  rcases check with fast | slow
  · have ht : t.Prime := h3PrimeIn (factValid_append_split valid).2.1
      (List.mem_cons_self (a:=(t,et)) (l:=[(q,eq)]))
    exact fastFourSound pre value valid small ab primitive hL (atlas.head_le ht order.1)
      order.2 exp.1 exp.2.2.1 cover fast
  · exact afterFourSixSound pre atlas value valid small ab primitive hL hlo order exp cover slow

end OMA.WeirdSix.H3

open ArithmeticFunction OMA.WeirdSeven OMA.WeirdSeven.H3
namespace OMA.WeirdSix.H1

abbrev fastFourOK := OMA.WeirdSix.H3.fastFourOK

def afterFourFastOK (L k s sentinel : ℕ) (ps : List ℕ) : Bool :=
  fastFourOK L k s (ps.headD sentinel) || afterFourSixOK L k s sentinel ps

theorem afterFourFastSound (pre : List (ℕ×ℕ)) {n L lo sentinel t q et eq : ℕ}
    {ps : List ℕ} (atlas : Atlas lo sentinel ps)
    (value : factValue (pre ++ [(t,et),(q,eq)]) = n)
    (valid : factValid (pre ++ [(t,et),(q,eq)]) = true)
    (small : n < cap) (ab : n.Abundant) (primitive : ∀ d ∈ n.properDivisors, d.Deficient)
    (hL : 1 ≤ L) (hlo : 2 ≤ lo) (order : lo ≤ t ∧ t < q)
    (exp : 1≤et ∧ et≤16 ∧ 1≤eq ∧ eq≤13)
    (cover : Cover (factValue pre).properDivisors L (factSigma pre-factValue pre-L))
    (check : afterFourFastOK L (factValue pre) (factSigma pre) sentinel ps = true) :
    n.Pseudoperfect := by
  simp only [afterFourFastOK, Bool.or_eq_true] at check
  rcases check with fast | slow
  · have ht : t.Prime := h3PrimeIn (factValid_append_split valid).2.1
      (List.mem_cons_self (a:=(t,et)) (l:=[(q,eq)]))
    exact OMA.WeirdSix.H3.fastFourSound pre value valid small ab primitive hL (atlas.head_le ht order.1)
      order.2 exp.1 exp.2.2.1 cover fast
  · exact afterFourSixSound pre atlas value valid small ab primitive hL hlo order exp cover slow

end OMA.WeirdSix.H1

open OMA.WeirdSeven OMA.WeirdSeven.H3

namespace OMA.WeirdSix.H1

/-- All parts of the two-prime cutoff that do not depend on the next prime. -/
private def cutReady (L k s : ℕ) : Bool :=
  decide (L ≤ Nat.gcd (2*k) s) && decide (2*L ≤ s-k) &&
    decide (((4*k-1)/(2*k-s))*L + 2*L ≤ s-k+1)

/-- These two inequalities can only become easier as the next prime increases. -/
private def cutAtPrime (L k s p : ℕ) : Bool :=
  decide (k+2*L ≤ p*(s-k)+1) && decide (cap*L ≤ k*p*(p*(s-k)+1-2*L))

private theorem cut_parts {L k s p : ℕ} (h : cutReady L k s = true)
    (hp : cutAtPrime L k s p = true) : fastFourOK L k s p = true := by
  simp only [cutReady, cutAtPrime, fastFourOK, OMA.WeirdSix.H3.fastFourOK, scalarRange, Bool.and_eq_true,
    decide_eq_true_eq] at h hp ⊢
  exact ⟨⟨h.1.1, ⟨⟨h.1.2, h.2⟩, hp.1⟩⟩, hp.2⟩

def interiorOK (L k s p : ℕ) : Bool :=
  scalarRange L k s p p || decide (L=3 ∧ k=1155 ∧ 389≤p ∧ p≤761)

private def scanCut (L k s sentinel : ℕ) (ready : Bool) : List ℕ → Bool
  | [] => excluded k s sentinel 2
  | p :: ps =>
    if excluded k s p 2 || (ready && cutAtPrime L k s p) then true else
      let first := ps.headD sentinel
      eachPower k s p first 1 (fun x y => interiorOK L k s p && terminalSixOK L x y first)
        16 1 1 && scanCut L k s sentinel ready ps

/-- Scan candidate interior primes, stopping once the width bound covers the suffix. -/
def afterFourCutOK (L k s sentinel : ℕ) (ps : List ℕ) : Bool :=
  if 2*k ≤ s then true else scanCut L k s sentinel (cutReady L k s) ps

private theorem scanCutAt {L k s sentinel lo p : ℕ} {ps : List ℕ}
    (hA : Atlas lo sentinel ps) (prime : p.Prime) (lp : lo ≤ p)
    {ready : Bool} (hready : ready = true → cutReady L k s = true)
    (live : ∀ a, lo ≤ a → a ≤ p → excluded k s a 2 = false)
    (ok : scanCut L k s sentinel ready ps = true) :
    (∃ first, first ≤ p ∧ fastFourOK L k s first = true) ∨
      ∃ post : List ℕ, Atlas (p+1) sentinel post ∧
        eachPower k s p (post.headD sentinel) 1
          (fun x y => interiorOK L k s p && terminalSixOK L x y (post.headD sentinel))
          16 1 1 = true := by
  induction ps generalizing lo with
  | nil =>
    have hi : sentinel ≤ p := by
      by_contra! h
      exact List.not_mem_nil (hA.complete p prime lp h)
    have hfalse := live sentinel hA.le_sentinel hi
    change excluded k s sentinel 2 = true at ok
    simp_all
  | cons z zs ih =>
    have hz : z ≤ p := hA.head_le prime lp
    have hfalse := live z (hA.bounds z (by simp)).1 hz
    by_cases hcut : (ready && cutAtPrime L k s z) = true
    · simp only [Bool.and_eq_true] at hcut
      exact Or.inl ⟨z, hz, cut_parts (hready hcut.1) hcut.2⟩
    simp only [scanCut, hfalse, Bool.false_or, hcut, Bool.false_eq_true, if_false, Bool.and_eq_true] at ok
    rcases Nat.eq_or_lt_of_le hz with heq | hlt
    · subst z
      exact Or.inr ⟨zs, hA.tail, ok.1⟩
    · exact ih hA.tail hlt (fun a ha hap => live a (by have := (hA.bounds z (by simp)).1; omega) hap) ok.2

theorem afterFourCutAt {L k s sentinel lo p : ℕ} {ps : List ℕ}
    (hA : Atlas lo sentinel ps) (prime : p.Prime) (lp : lo ≤ p)
    (live : ∀ a, lo ≤ a → a ≤ p → excluded k s a 2 = false)
    (hdef : s < 2*k) (ok : afterFourCutOK L k s sentinel ps = true) :
    (∃ first, first ≤ p ∧ fastFourOK L k s first = true) ∨
      ∃ post : List ℕ, Atlas (p+1) sentinel post ∧
        eachPower k s p (post.headD sentinel) 1
          (fun x y => interiorOK L k s p && terminalSixOK L x y (post.headD sentinel))
          16 1 1 = true := by
  rw [afterFourCutOK, if_neg (not_le_of_gt hdef)] at ok
  exact scanCutAt hA prime lp id live ok

end OMA.WeirdSix.H1

open ArithmeticFunction OMA.WeirdSeven OMA.WeirdSeven.H3
namespace OMA.WeirdSix.H1

abbrev ExceptionalCover : Prop :=
  ∀ {p : ℕ}, p.Prime → 389 ≤ p → p ≤ 761 → ∀ e : ℕ,
    Cover (1155*p^e).properDivisors 3 (sigma 1 (1155*p^e) - 1155*p^e - 3)

private theorem twoLive {k s first : ℕ} {rest : List (ℕ×ℕ)} (low : 2 ≤ first)
    (h : ∀ a∈rest, first ≤ a.1 ∧ 1 ≤ a.2) (size : k*factValue rest < cap)
    (ab : 2*(k*factValue rest) < s*factSigma rest) :
    excluded k s first rest.length = false := by
  obtain ⟨u,v⟩ := prefixCut low h size ab
  simp [excluded, Nat.not_le_of_lt u, Nat.not_le_of_lt v]

private theorem advancePicked (fallback : ExceptionalCover) (pre tail : List (ℕ×ℕ)) {L n p e lo sentinel : ℕ}
    {next : ℕ→ℕ→ℕ→List ℕ→Bool}
    (value : factValue (pre ++ (p,e)::tail) = n)
    (valid : factValid (pre ++ (p,e)::tail) = true) (small : n<cap)
    (ab : n.Abundant) (primitive : ∀ d∈n.properDivisors,d.Deficient)
    (hL : 1≤L) (low2 : 2≤lo) (lp : lo≤p) (ex : 1≤e ∧ e≤16)
    (tails : ∀ a∈tail,p<a.1 ∧ 1≤a.2) (nonempty : tail ≠ [])
    (cover : Cover (factValue pre).properDivisors L (factSigma pre-factValue pre-L))
    (picked : ∃ post : List ℕ, Atlas (p+1) sentinel post ∧
      eachPower (factValue pre) (factSigma pre) p (post.headD sentinel) tail.length
      (fun x y => interiorOK L (factValue pre) (factSigma pre) p && next x y (post.headD sentinel) post)
      16 1 1 = true) :
    ∃ post : List ℕ, Atlas (p+1) sentinel post ∧
      let pre' := pre ++ [(p,e)]
      Cover (factValue pre').properDivisors L (factSigma pre'-factValue pre'-L) ∧
      next (factValue pre') (factSigma pre') (post.headD sentinel) post = true := by
  obtain ⟨hv, hrest, cop⟩ := factValid_append_split valid
  have pr := h3PrimeIn hrest (List.mem_cons_self (a := (p,e)) (l := tail))
  change p.Prime at pr
  have cp : p.Coprime (factValue pre) := by
    apply Nat.Coprime.symm
    apply cop.coprime_dvd_right
    exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega : e ≠ 0)) _
  have sn := sigmaFact _ valid
  rw [value] at sn
  have abundance : 2*n < factSigma (pre ++ (p,e)::tail) := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at sn
    unfold Nat.Abundant at ab
    omega
  have val := value
  rw [factValue_append_factors] at val
  have sizeA : factValue pre * factValue ((p,e)::tail) < cap := val ▸ small
  have abA : 2*(factValue pre * factValue ((p,e)::tail)) <
      factSigma pre * factSigma ((p,e)::tail) := by
    rw [val, ← h3SigmaAppend]; exact abundance
  obtain ⟨post, pa, powOk⟩ := picked
  let first := post.headD sentinel
  have first2 : 2 ≤ first := by
    cases post with
    | nil => change 2 ≤ sentinel; have := pa.le_sentinel; omega
    | cons x l => change 2 ≤ x; have := (pa.bounds x (by simp)).1; omega
  have tv := hrest
  simp only [factValid, Bool.and_eq_true, decide_eq_true_eq] at tv
  have ht (b) (mem : b∈tail) : first ≤ b.1 ∧ 1 ≤ b.2 :=
    ⟨pa.head_le (h3PrimeIn tv.2 mem) (tails b mem).1, (tails b mem).2⟩
  have tailBig := factValue_one_lt_of_nonempty tv.2 (fun b mem => (tails b mem).2) nonempty
  have sizeB : (factValue pre * p^e)*factValue tail < cap := by
    simpa [factValue, Nat.mul_assoc] using sizeA
  have abB : 2*((factValue pre*p^e)*factValue tail) <
      (factSigma pre*geom p e)*factSigma tail := by simpa [factValue, factSigma, Nat.mul_assoc] using abA
  have missed := twoLive first2 ht sizeB abB
  obtain ⟨minSize,_⟩ := prefixCut first2 ht sizeB abB
  have eqn : n = factValue pre*p^e*factValue tail := by simpa [factValue, Nat.mul_assoc] using val.symm
  have hk := factValue_pos_of_valid hv
  have hs := sigmaFact pre hv
  have prefixOk (i) (_ : 1 ≤ i) (ie : i ≤ e) :
      factValue pre*p^i*first^tail.length < cap ∧
      factSigma pre*geom p i < 2*(factValue pre*p^i) := by
    refine ⟨?_, intermediateDef hk pr cp (by omega) eqn hs.symm primitive i ie (Or.inr tailBig)⟩
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right pr.pos ie))) minSize
  have hit := eachPower_sound ex.1 ex.2 prefixOk missed powOk
  simp only [Bool.and_eq_true] at hit
  obtain ⟨sc, nx⟩ := hit
  have hks : factValue pre ≤ factSigma pre := hs ▸ sigmaLower _
  have hs' : sigma 1 (factValue pre) = (factSigma pre-factValue pre)+factValue pre := by omega
  have cover' : Cover (factValue pre*p^e).properDivisors L
      (sigma 1 (factValue pre*p^e)-factValue pre*p^e-L) := by
    simp only [interiorOK, Bool.or_eq_true, decide_eq_true_eq] at sc
    rcases sc with h | ⟨hL3,hk1155,hlo, hhi⟩
    · simp only [scalarRange, Bool.and_eq_true, decide_eq_true_eq] at h
      exact coverPrimePowerScalar (e:=e) pr hk cp hs' hL h.1.1 cover h.1.2 h.2
    · rw [hL3,hk1155]
      exact fallback pr hlo hhi e
  have ss := sigma_mul_lastPower pr cp e
  rw [hs, geomExec_eq_geom] at ss
  rw [ss] at cover'
  refine ⟨post, pa, ?_⟩
  simpa [factValue_append_factors, h3SigmaAppend, factValue, factSigma] using And.intro cover' nx

theorem afterFourCutSound (fallback : ExceptionalCover) (pre : List (ℕ×ℕ)) {n L lo sentinel t q et eq : ℕ}
    {ps : List ℕ} (atlas : Atlas lo sentinel ps)
    (value : factValue (pre ++ [(t,et),(q,eq)]) = n)
    (valid : factValid (pre ++ [(t,et),(q,eq)]) = true)
    (small : n < cap) (ab : n.Abundant) (primitive : ∀ d ∈ n.properDivisors, d.Deficient)
    (hL : 1 ≤ L) (hlo : 2 ≤ lo) (order : lo ≤ t ∧ t < q)
    (exp : 1≤et ∧ et≤16 ∧ 1≤eq ∧ eq≤13)
    (cover : Cover (factValue pre).properDivisors L (factSigma pre-factValue pre-L))
    (check : afterFourCutOK L (factValue pre) (factSigma pre) sentinel ps = true) :
    n.Pseudoperfect := by
  obtain ⟨hlt,htq⟩ := order
  obtain ⟨ht0,ht16,hq0,hq13⟩ := exp
  have posExp : ∀ a ∈ [(t,et),(q,eq)], 0 < a.2 := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> assumption
  have hdef := prefixSigmaLt value valid posExp (by simp) primitive
  have tTail : ∀ a ∈ [(q,eq)], t < a.1 ∧ 1 ≤ a.2 := by
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact ⟨htq,hq0⟩
  let pre2 := pre ++ [(t,et)]
  have ht : t.Prime := h3PrimeIn (factValid_append_split valid).2.1
    (List.mem_cons_self (a:=(t,et)) (l:=[(q,eq)]))
  have hn0 : factValue pre * factValue [(t,et),(q,eq)] = n := by
    simpa only [factValue_append_factors] using value
  have hsig0 : factSigma pre * factSigma [(t,et),(q,eq)] = sigma 1 n := by
    rw [←h3SigmaAppend, ←value]
    exact (sigmaFact _ valid).symm
  have ab0 : 2*n < sigma 1 n := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Abundant at ab
    omega
  have live (u) (hu : lo≤u) (hut : u≤t) :
      excluded (factValue pre) (factSigma pre) u 2=false := by
    apply twoLive (rest := [(t,et),(q,eq)]) (hlo.trans hu) _ (hn0 ▸ small)
      (by rw [hn0,hsig0]; exact ab0)
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨hut,ht0⟩
    · exact ⟨hut.trans htq.le,hq0⟩
  obtain fast | picked := afterFourCutAt atlas ht hlt live hdef check
  · obtain ⟨first,hfirst,hfast⟩ := fast
    exact OMA.WeirdSix.H3.fastFourSound pre value valid small ab primitive hL hfirst htq
      ht0 hq0 cover hfast
  obtain ⟨post, atlasU, coverU, checkU⟩ := advancePicked fallback pre [(q,eq)]
    (next := fun x y first _ => terminalSixOK L x y first)
    value valid small ab primitive hL hlo hlt ⟨ht0,ht16⟩ tTail (by simp)
    cover picked
  have valueU : factValue (pre2 ++ [(q,eq)]) = n := by simpa [pre2] using value
  have validU : factValid (pre2 ++ [(q,eq)]) = true := by simpa [pre2] using valid
  have ⟨hv, h1, hcop⟩ := factValid_append_split validU
  have hp : q.Prime := by simpa [factValid, factValue] using h1
  have hc : q.Coprime (factValue pre2) := (Nat.coprime_pow_left_iff hq0 _ _).mp
    (by simpa [factValue] using hcop.symm)
  have hk := factValue_pos_of_valid hv
  have hs := sigmaFact pre2 hv
  have hn : factValue pre2*q^eq = n := by simpa [factValue_append_factors, factValue] using valueU
  have abundance : 2*n < sigma 1 n := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Abundant at ab
    omega
  rw [← hn]
  apply terminalSixPseudo (s := factSigma pre2) checkU hk hs hp hc (atlasU.head_le hp htq)
    hq0 hq13 (hn ▸ small) (hn ▸ abundance) _ hL coverU
  intro i hi
  rw [sigma_mul_lastPower hp hc, geomExec_eq_geom, hs]
  exact intermediateDef (R:=1) (n:=n) hk hp hc (by decide) (by simpa using hn.symm)
    hs.symm primitive i hi.le (Or.inl hi)

end OMA.WeirdSix.H1

open ArithmeticFunction OMA.WeirdSeven

namespace OMA.WeirdSix.H1

private theorem proper1155 : (1155:ℕ).properDivisors.sum id = 1149 := by decide +kernel

private theorem cover1155 : GrowCover 1155 3 := by
  unfold GrowCover
  rw [proper1155]
  exact sixSeedCover 1155 3 1146 [1,3,5,7,11,15,21,33,35,55,77,105,165,231,385] []
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem shell1155 {p : ℕ} (hp : p.Prime) (lo : 389 ≤ p) (hi : p ≤ 761) :
    GrowSeed 1155 p 3 := by
  have hn : ¬p ∣ 1155 := by
    intro hd
    have h : p ∈ (1155:ℕ).primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hd,by decide⟩
    rw [show (1155:ℕ).primeFactors = {3,5,7,11} by decide +kernel] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    omega
  let ds : List ℕ := [3,7,11,21,35,77,105,231,385]
  let xs := p :: 1155 :: ds.map (p * ·)
  have dsok : ∀ d ∈ ds, d ∈ (1155:ℕ).properDivisors := by
    intro d hd
    have hh : ds.all (fun x => decide (x ∈ (1155:ℕ).properDivisors)) = true := by
      dsimp [ds]
      decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hh _ hd)
  have mem (x) (hx : x ∈ xs) : x ∈ raiseShell p 0 1155 := by
    simp only [raiseShell, pow_zero, one_mul, zero_add, pow_one, Finset.mem_insert, Finset.mem_image]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inr ⟨1, by decide, Nat.mul_one _⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inl rfl
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
    exact Or.inr ⟨d, dsok d hd, rfl⟩
  refine ⟨by decide, by rw [proper1155]; decide, xs, ?_, ?_, ?_, ?_⟩
  · simp [xs, ds, List.nodup_cons]
    omega
  · intro x hx
    have hnew := mem x hx
    have hu := raiseShell_union (a:=0) hp hn
    have hd := raiseShell_disjoint (a:=0) hp hn
    simp only [pow_zero, one_mul] at hu hd
    exact ⟨hu ▸ Finset.mem_union_right _ hnew, fun h => Finset.disjoint_left.mp hd h hnew⟩
  · rw [proper1155]
    simp [xs, ds, coverGaps]
    omega
  · rw [proper1155]
    simp [xs, ds]
    omega

theorem exception1155Cover {p : ℕ} (hp : p.Prime) (lo : 389 ≤ p) (hi : p ≤ 761) (e : ℕ) :
    Cover (1155*p^e).properDivisors 3 (sigma 1 (1155*p^e) - 1155*p^e - 3) := by
  have h := (shell1155 hp lo hi).raiseMany hp.pos (by decide : 0<1155) dvd_rfl cover1155 e
  rw [Nat.mul_comm 1155]
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, Nat.add_sub_cancel]
  exact h

end OMA.WeirdSix.H1

open OMA.WeirdSeven.H3
namespace OMA.WeirdSix.H1

abbrev rowSuffix (s : ℕ) : List ℕ := sixOneAtlas.dropWhile (fun p => decide (p ≤ s))
abbrev rowHead (s : ℕ) : ℕ := (rowSuffix s).headD 3000

def oneCaseC (T : TailTest) (L r s b c f : ℕ) (ps : List ℕ) : Bool :=
  let m := 3*5^b*r^c
  let z := 4*geomExec 5 b*geomExec r c
  decide (cap ≤ m*s*f^2 ∨ 2*m ≤ z) || sixRowD T L s m z f ps

theorem sixBViaCs {T : TailTest} {L r s b f : ℕ} {ps : List ℕ}
    (h : (oneCaseC T L r s b 1 f ps && (oneCaseC T L r s b 2 f ps && (oneCaseC T L r s b 3 f ps && (oneCaseC T L r s b 4 f ps && (oneCaseC T L r s b 5 f ps && (oneCaseC T L r s b 6 f ps && (oneCaseC T L r s b 7 f ps && (oneCaseC T L r s b 8 f ps && (oneCaseC T L r s b 9 f ps && (oneCaseC T L r s b 10 f ps && (oneCaseC T L r s b 11 f ps && (oneCaseC T L r s b 12 f ps && (oneCaseC T L r s b 13 f ps && (oneCaseC T L r s b 14 f ps && (oneCaseC T L r s b 15 f ps && (oneCaseC T L r s b 16 f ps && (oneCaseC T L r s b 17 f ps && (oneCaseC T L r s b 18 f ps && (oneCaseC T L r s b 19 f ps && (true)))))))))))))))))))) = true) : sixRowB T L r s b f ps = true := by
  unfold sixRowB
  rw [Bool.or_eq_true]
  exact Or.inr h

end OMA.WeirdSix.H1

open OMA.WeirdSeven.H3
namespace OMA.WeirdSix.H1



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_11_1 : sixRowB afterFourCutOK 3 7 11 1 (rowHead 11) (rowSuffix 11) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_11_2 : sixRowB afterFourCutOK 3 7 11 2 (rowHead 11) (rowSuffix 11) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_11_3 : sixRowB afterFourCutOK 3 7 11 3 (rowHead 11) (rowSuffix 11) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_11_4 : sixRowB afterFourCutOK 3 7 11 4 (rowHead 11) (rowSuffix 11) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_11_5 : sixRowB afterFourCutOK 3 7 11 5 (rowHead 11) (rowSuffix 11) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_11_6 : sixRowB afterFourCutOK 3 7 11 6 (rowHead 11) (rowSuffix 11) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_11_7 : sixRowB afterFourCutOK 3 7 11 7 (rowHead 11) (rowSuffix 11) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_11_8 : sixRowB afterFourCutOK 3 7 11 8 (rowHead 11) (rowSuffix 11) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_11_9 : sixRowB afterFourCutOK 3 7 11 9 (rowHead 11) (rowSuffix 11) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_11_10 : sixRowB afterFourCutOK 3 7 11 10 (rowHead 11) (rowSuffix 11) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_11_11 : sixRowB afterFourCutOK 3 7 11 11 (rowHead 11) (rowSuffix 11) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_11_12 : sixRowB afterFourCutOK 3 7 11 12 (rowHead 11) (rowSuffix 11) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_11_13 : sixRowB afterFourCutOK 3 7 11 13 (rowHead 11) (rowSuffix 11) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_11_14 : sixRowB afterFourCutOK 3 7 11 14 (rowHead 11) (rowSuffix 11) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_11_15 : sixRowB afterFourCutOK 3 7 11 15 (rowHead 11) (rowSuffix 11) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_11_16 : sixRowB afterFourCutOK 3 7 11 16 (rowHead 11) (rowSuffix 11) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_11_17 : sixRowB afterFourCutOK 3 7 11 17 (rowHead 11) (rowSuffix 11) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_11_18 : sixRowB afterFourCutOK 3 7 11 18 (rowHead 11) (rowSuffix 11) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_11_19 : sixRowB afterFourCutOK 3 7 11 19 (rowHead 11) (rowSuffix 11) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_11_20 : sixRowB afterFourCutOK 3 7 11 20 (rowHead 11) (rowSuffix 11) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_11_21 : sixRowB afterFourCutOK 3 7 11 21 (rowHead 11) (rowSuffix 11) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_11_22 : sixRowB afterFourCutOK 3 7 11 22 (rowHead 11) (rowSuffix 11) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_11_23 : sixRowB afterFourCutOK 3 7 11 23 (rowHead 11) (rowSuffix 11) = true := by decide +kernel

theorem for_7_11 (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 23) :
    sixRowB afterFourCutOK (sixLower b 7 11) 7 11 b (rowHead 11) (rowSuffix 11) = true := by
  interval_cases b
  · exact sixB_7_11_1
  · exact sixB_7_11_2
  · exact sixB_7_11_3
  · exact sixB_7_11_4
  · exact sixB_7_11_5
  · exact sixB_7_11_6
  · exact sixB_7_11_7
  · exact sixB_7_11_8
  · exact sixB_7_11_9
  · exact sixB_7_11_10
  · exact sixB_7_11_11
  · exact sixB_7_11_12
  · exact sixB_7_11_13
  · exact sixB_7_11_14
  · exact sixB_7_11_15
  · exact sixB_7_11_16
  · exact sixB_7_11_17
  · exact sixB_7_11_18
  · exact sixB_7_11_19
  · exact sixB_7_11_20
  · exact sixB_7_11_21
  · exact sixB_7_11_22
  · exact sixB_7_11_23


end OMA.WeirdSix.H1

open OMA.WeirdSeven.H3
namespace OMA.WeirdSix.H1



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_13_1 : sixRowB afterFourCutOK 3 7 13 1 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_13_2 : sixRowB afterFourCutOK 3 7 13 2 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_13_3 : sixRowB afterFourCutOK 3 7 13 3 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_13_4 : sixRowB afterFourCutOK 3 7 13 4 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_13_5 : sixRowB afterFourCutOK 3 7 13 5 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_13_6 : sixRowB afterFourCutOK 3 7 13 6 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_13_7 : sixRowB afterFourCutOK 3 7 13 7 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_13_8 : sixRowB afterFourCutOK 3 7 13 8 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_13_9 : sixRowB afterFourCutOK 3 7 13 9 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_13_10 : sixRowB afterFourCutOK 3 7 13 10 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_13_11 : sixRowB afterFourCutOK 3 7 13 11 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_13_12 : sixRowB afterFourCutOK 3 7 13 12 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_13_13 : sixRowB afterFourCutOK 3 7 13 13 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_13_14 : sixRowB afterFourCutOK 3 7 13 14 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_13_15 : sixRowB afterFourCutOK 3 7 13 15 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_13_16 : sixRowB afterFourCutOK 3 7 13 16 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_13_17 : sixRowB afterFourCutOK 3 7 13 17 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_13_18 : sixRowB afterFourCutOK 3 7 13 18 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_13_19 : sixRowB afterFourCutOK 3 7 13 19 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_13_20 : sixRowB afterFourCutOK 3 7 13 20 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_13_21 : sixRowB afterFourCutOK 3 7 13 21 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_13_22 : sixRowB afterFourCutOK 3 7 13 22 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_13_23 : sixRowB afterFourCutOK 3 7 13 23 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

theorem for_7_13 (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 23) :
    sixRowB afterFourCutOK (sixLower b 7 13) 7 13 b (rowHead 13) (rowSuffix 13) = true := by
  interval_cases b
  · exact sixB_7_13_1
  · exact sixB_7_13_2
  · exact sixB_7_13_3
  · exact sixB_7_13_4
  · exact sixB_7_13_5
  · exact sixB_7_13_6
  · exact sixB_7_13_7
  · exact sixB_7_13_8
  · exact sixB_7_13_9
  · exact sixB_7_13_10
  · exact sixB_7_13_11
  · exact sixB_7_13_12
  · exact sixB_7_13_13
  · exact sixB_7_13_14
  · exact sixB_7_13_15
  · exact sixB_7_13_16
  · exact sixB_7_13_17
  · exact sixB_7_13_18
  · exact sixB_7_13_19
  · exact sixB_7_13_20
  · exact sixB_7_13_21
  · exact sixB_7_13_22
  · exact sixB_7_13_23


end OMA.WeirdSix.H1

open OMA.WeirdSeven.H3
namespace OMA.WeirdSix.H1



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_17_1_1 : oneCaseC afterFourCutOK 15 7 17 1 1 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_17_1_2 : oneCaseC afterFourCutOK 15 7 17 1 2 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_17_1_3 : oneCaseC afterFourCutOK 15 7 17 1 3 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_17_1_4 : oneCaseC afterFourCutOK 15 7 17 1 4 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_17_1_5 : oneCaseC afterFourCutOK 15 7 17 1 5 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_17_1_6 : oneCaseC afterFourCutOK 15 7 17 1 6 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_17_1_8 : oneCaseC afterFourCutOK 15 7 17 1 8 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_17_1_9 : oneCaseC afterFourCutOK 15 7 17 1 9 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_17_1_10 : oneCaseC afterFourCutOK 15 7 17 1 10 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_17_1_12 : oneCaseC afterFourCutOK 15 7 17 1 12 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_17_1_13 : oneCaseC afterFourCutOK 15 7 17 1 13 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_17_1_14 : oneCaseC afterFourCutOK 15 7 17 1 14 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_17_1 : sixRowB afterFourCutOK 15 7 17 1 (rowHead 17) (rowSuffix 17) = true := by
  apply sixBViaCs
  simp only [sixC_7_17_1_1, sixC_7_17_1_2, sixC_7_17_1_3, sixC_7_17_1_4, sixC_7_17_1_5, sixC_7_17_1_6, sixC_7_17_1_8, sixC_7_17_1_9, sixC_7_17_1_10, sixC_7_17_1_12, sixC_7_17_1_13, sixC_7_17_1_14, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_17_2 : sixRowB afterFourCutOK 15 7 17 2 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_17_3 : sixRowB afterFourCutOK 15 7 17 3 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_17_4 : sixRowB afterFourCutOK 15 7 17 4 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_17_5 : sixRowB afterFourCutOK 15 7 17 5 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_17_6 : sixRowB afterFourCutOK 15 7 17 6 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_17_7 : sixRowB afterFourCutOK 15 7 17 7 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_17_8 : sixRowB afterFourCutOK 15 7 17 8 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_17_9 : sixRowB afterFourCutOK 15 7 17 9 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_17_10 : sixRowB afterFourCutOK 15 7 17 10 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_17_11 : sixRowB afterFourCutOK 15 7 17 11 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_17_12 : sixRowB afterFourCutOK 15 7 17 12 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_17_13 : sixRowB afterFourCutOK 15 7 17 13 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_17_14 : sixRowB afterFourCutOK 15 7 17 14 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_17_15 : sixRowB afterFourCutOK 15 7 17 15 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_17_16 : sixRowB afterFourCutOK 15 7 17 16 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_17_17 : sixRowB afterFourCutOK 15 7 17 17 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_17_18 : sixRowB afterFourCutOK 15 7 17 18 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_17_19 : sixRowB afterFourCutOK 15 7 17 19 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_17_20 : sixRowB afterFourCutOK 15 7 17 20 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_17_21 : sixRowB afterFourCutOK 15 7 17 21 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_17_22 : sixRowB afterFourCutOK 15 7 17 22 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_17_23 : sixRowB afterFourCutOK 15 7 17 23 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

theorem for_7_17 (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 23) :
    sixRowB afterFourCutOK (sixLower b 7 17) 7 17 b (rowHead 17) (rowSuffix 17) = true := by
  interval_cases b
  · exact sixB_7_17_1
  · exact sixB_7_17_2
  · exact sixB_7_17_3
  · exact sixB_7_17_4
  · exact sixB_7_17_5
  · exact sixB_7_17_6
  · exact sixB_7_17_7
  · exact sixB_7_17_8
  · exact sixB_7_17_9
  · exact sixB_7_17_10
  · exact sixB_7_17_11
  · exact sixB_7_17_12
  · exact sixB_7_17_13
  · exact sixB_7_17_14
  · exact sixB_7_17_15
  · exact sixB_7_17_16
  · exact sixB_7_17_17
  · exact sixB_7_17_18
  · exact sixB_7_17_19
  · exact sixB_7_17_20
  · exact sixB_7_17_21
  · exact sixB_7_17_22
  · exact sixB_7_17_23


end OMA.WeirdSix.H1

open OMA.WeirdSeven.H3
namespace OMA.WeirdSix.H1



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_19_1_1 : oneCaseC afterFourCutOK 18 7 19 1 1 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_19_1_2 : oneCaseC afterFourCutOK 18 7 19 1 2 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_19_1_3 : oneCaseC afterFourCutOK 18 7 19 1 3 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_19_1_4 : oneCaseC afterFourCutOK 18 7 19 1 4 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_19_1_6 : oneCaseC afterFourCutOK 18 7 19 1 6 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_19_1_9 : oneCaseC afterFourCutOK 18 7 19 1 9 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_19_1 : sixRowB afterFourCutOK 18 7 19 1 (rowHead 19) (rowSuffix 19) = true := by
  apply sixBViaCs
  simp only [sixC_7_19_1_1, sixC_7_19_1_2, sixC_7_19_1_3, sixC_7_19_1_4, sixC_7_19_1_6, sixC_7_19_1_9, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_19_2_1 : oneCaseC afterFourCutOK 18 7 19 2 1 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_19_2 : sixRowB afterFourCutOK 18 7 19 2 (rowHead 19) (rowSuffix 19) = true := by
  apply sixBViaCs
  simp only [sixC_7_19_2_1, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_19_3 : sixRowB afterFourCutOK 18 7 19 3 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_19_4 : sixRowB afterFourCutOK 18 7 19 4 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_19_5 : sixRowB afterFourCutOK 18 7 19 5 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_19_6 : sixRowB afterFourCutOK 18 7 19 6 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_19_7 : sixRowB afterFourCutOK 18 7 19 7 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_19_8 : sixRowB afterFourCutOK 18 7 19 8 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_19_9 : sixRowB afterFourCutOK 18 7 19 9 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_19_10 : sixRowB afterFourCutOK 18 7 19 10 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_19_11 : sixRowB afterFourCutOK 18 7 19 11 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_19_12 : sixRowB afterFourCutOK 18 7 19 12 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_19_13 : sixRowB afterFourCutOK 18 7 19 13 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_19_14 : sixRowB afterFourCutOK 18 7 19 14 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_19_15 : sixRowB afterFourCutOK 18 7 19 15 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_19_16 : sixRowB afterFourCutOK 18 7 19 16 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_19_17 : sixRowB afterFourCutOK 18 7 19 17 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_19_18 : sixRowB afterFourCutOK 18 7 19 18 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_19_19 : sixRowB afterFourCutOK 18 7 19 19 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_19_20 : sixRowB afterFourCutOK 18 7 19 20 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_19_21 : sixRowB afterFourCutOK 18 7 19 21 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_19_22 : sixRowB afterFourCutOK 18 7 19 22 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_19_23 : sixRowB afterFourCutOK 18 7 19 23 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

theorem for_7_19 (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 23) :
    sixRowB afterFourCutOK (sixLower b 7 19) 7 19 b (rowHead 19) (rowSuffix 19) = true := by
  interval_cases b
  · exact sixB_7_19_1
  · exact sixB_7_19_2
  · exact sixB_7_19_3
  · exact sixB_7_19_4
  · exact sixB_7_19_5
  · exact sixB_7_19_6
  · exact sixB_7_19_7
  · exact sixB_7_19_8
  · exact sixB_7_19_9
  · exact sixB_7_19_10
  · exact sixB_7_19_11
  · exact sixB_7_19_12
  · exact sixB_7_19_13
  · exact sixB_7_19_14
  · exact sixB_7_19_15
  · exact sixB_7_19_16
  · exact sixB_7_19_17
  · exact sixB_7_19_18
  · exact sixB_7_19_19
  · exact sixB_7_19_20
  · exact sixB_7_19_21
  · exact sixB_7_19_22
  · exact sixB_7_19_23


end OMA.WeirdSix.H1

open OMA.WeirdSeven.H3
namespace OMA.WeirdSix.H1



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_23_1_2 : oneCaseC afterFourCutOK 18 7 23 1 2 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_23_1_4 : oneCaseC afterFourCutOK 18 7 23 1 4 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_23_1_5 : oneCaseC afterFourCutOK 18 7 23 1 5 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_23_1 : sixRowB afterFourCutOK 18 7 23 1 (rowHead 23) (rowSuffix 23) = true := by
  apply sixBViaCs
  simp only [sixC_7_23_1_2, sixC_7_23_1_4, sixC_7_23_1_5, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_23_2 : sixRowB afterFourCutOK 18 7 23 2 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_23_3 : sixRowB afterFourCutOK 18 7 23 3 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_23_4_1 : oneCaseC afterFourCutOK 18 7 23 4 1 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_23_4 : sixRowB afterFourCutOK 18 7 23 4 (rowHead 23) (rowSuffix 23) = true := by
  apply sixBViaCs
  simp only [sixC_7_23_4_1, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_23_5 : sixRowB afterFourCutOK 18 7 23 5 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_23_6 : sixRowB afterFourCutOK 18 7 23 6 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_23_7 : sixRowB afterFourCutOK 18 7 23 7 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_23_8 : sixRowB afterFourCutOK 18 7 23 8 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_23_9 : sixRowB afterFourCutOK 18 7 23 9 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_23_10 : sixRowB afterFourCutOK 18 7 23 10 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_23_11 : sixRowB afterFourCutOK 18 7 23 11 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_23_12 : sixRowB afterFourCutOK 18 7 23 12 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_23_13 : sixRowB afterFourCutOK 18 7 23 13 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_23_14 : sixRowB afterFourCutOK 18 7 23 14 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_23_15 : sixRowB afterFourCutOK 18 7 23 15 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_23_16 : sixRowB afterFourCutOK 18 7 23 16 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_23_17 : sixRowB afterFourCutOK 18 7 23 17 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_23_18 : sixRowB afterFourCutOK 18 7 23 18 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_23_19 : sixRowB afterFourCutOK 18 7 23 19 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_23_20 : sixRowB afterFourCutOK 18 7 23 20 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_23_21 : sixRowB afterFourCutOK 18 7 23 21 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_23_22 : sixRowB afterFourCutOK 18 7 23 22 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_23_23 : sixRowB afterFourCutOK 18 7 23 23 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

theorem for_7_23 (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 23) :
    sixRowB afterFourCutOK (sixLower b 7 23) 7 23 b (rowHead 23) (rowSuffix 23) = true := by
  interval_cases b
  · exact sixB_7_23_1
  · exact sixB_7_23_2
  · exact sixB_7_23_3
  · exact sixB_7_23_4
  · exact sixB_7_23_5
  · exact sixB_7_23_6
  · exact sixB_7_23_7
  · exact sixB_7_23_8
  · exact sixB_7_23_9
  · exact sixB_7_23_10
  · exact sixB_7_23_11
  · exact sixB_7_23_12
  · exact sixB_7_23_13
  · exact sixB_7_23_14
  · exact sixB_7_23_15
  · exact sixB_7_23_16
  · exact sixB_7_23_17
  · exact sixB_7_23_18
  · exact sixB_7_23_19
  · exact sixB_7_23_20
  · exact sixB_7_23_21
  · exact sixB_7_23_22
  · exact sixB_7_23_23


end OMA.WeirdSix.H1

open OMA.WeirdSeven.H3
namespace OMA.WeirdSix.H1



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_29_1 : sixRowB afterFourCutOK 18 7 29 1 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_29_2_1 : oneCaseC afterFourCutOK 18 7 29 2 1 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_29_2_2 : oneCaseC afterFourCutOK 18 7 29 2 2 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_29_2_3 : oneCaseC afterFourCutOK 18 7 29 2 3 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_29_2_4 : oneCaseC afterFourCutOK 18 7 29 2 4 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_29_2_5 : oneCaseC afterFourCutOK 18 7 29 2 5 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_29_2_6 : oneCaseC afterFourCutOK 18 7 29 2 6 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_29_2_8 : oneCaseC afterFourCutOK 18 7 29 2 8 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_29_2_9 : oneCaseC afterFourCutOK 18 7 29 2 9 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_29_2_10 : oneCaseC afterFourCutOK 18 7 29 2 10 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_29_2_12 : oneCaseC afterFourCutOK 18 7 29 2 12 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_29_2 : sixRowB afterFourCutOK 18 7 29 2 (rowHead 29) (rowSuffix 29) = true := by
  apply sixBViaCs
  simp only [sixC_7_29_2_1, sixC_7_29_2_2, sixC_7_29_2_3, sixC_7_29_2_4, sixC_7_29_2_5, sixC_7_29_2_6, sixC_7_29_2_8, sixC_7_29_2_9, sixC_7_29_2_10, sixC_7_29_2_12, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_29_3 : sixRowB afterFourCutOK 18 7 29 3 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_29_4 : sixRowB afterFourCutOK 18 7 29 4 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_29_5 : sixRowB afterFourCutOK 18 7 29 5 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_29_6 : sixRowB afterFourCutOK 18 7 29 6 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_29_7 : sixRowB afterFourCutOK 18 7 29 7 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_29_8 : sixRowB afterFourCutOK 18 7 29 8 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_29_9 : sixRowB afterFourCutOK 18 7 29 9 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_29_10 : sixRowB afterFourCutOK 18 7 29 10 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_29_11 : sixRowB afterFourCutOK 18 7 29 11 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_29_12 : sixRowB afterFourCutOK 18 7 29 12 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_29_13 : sixRowB afterFourCutOK 18 7 29 13 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_29_14 : sixRowB afterFourCutOK 18 7 29 14 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_29_15 : sixRowB afterFourCutOK 18 7 29 15 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_29_16 : sixRowB afterFourCutOK 18 7 29 16 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_29_17 : sixRowB afterFourCutOK 18 7 29 17 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_29_18 : sixRowB afterFourCutOK 18 7 29 18 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_29_19 : sixRowB afterFourCutOK 18 7 29 19 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_29_20 : sixRowB afterFourCutOK 18 7 29 20 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_29_21 : sixRowB afterFourCutOK 18 7 29 21 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_29_22 : sixRowB afterFourCutOK 18 7 29 22 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_29_23 : sixRowB afterFourCutOK 18 7 29 23 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

theorem for_7_29 (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 23) :
    sixRowB afterFourCutOK (sixLower b 7 29) 7 29 b (rowHead 29) (rowSuffix 29) = true := by
  interval_cases b
  · exact sixB_7_29_1
  · exact sixB_7_29_2
  · exact sixB_7_29_3
  · exact sixB_7_29_4
  · exact sixB_7_29_5
  · exact sixB_7_29_6
  · exact sixB_7_29_7
  · exact sixB_7_29_8
  · exact sixB_7_29_9
  · exact sixB_7_29_10
  · exact sixB_7_29_11
  · exact sixB_7_29_12
  · exact sixB_7_29_13
  · exact sixB_7_29_14
  · exact sixB_7_29_15
  · exact sixB_7_29_16
  · exact sixB_7_29_17
  · exact sixB_7_29_18
  · exact sixB_7_29_19
  · exact sixB_7_29_20
  · exact sixB_7_29_21
  · exact sixB_7_29_22
  · exact sixB_7_29_23


end OMA.WeirdSix.H1

open OMA.WeirdSeven.H3
namespace OMA.WeirdSix.H1



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_31_1 : sixRowB afterFourCutOK 18 7 31 1 (rowHead 31) (rowSuffix 31) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_31_2_2 : oneCaseC afterFourCutOK 18 7 31 2 2 (rowHead 31) (rowSuffix 31) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_31_2_3 : oneCaseC afterFourCutOK 18 7 31 2 3 (rowHead 31) (rowSuffix 31) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_31_2_4 : oneCaseC afterFourCutOK 18 7 31 2 4 (rowHead 31) (rowSuffix 31) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_31_2_5 : oneCaseC afterFourCutOK 18 7 31 2 5 (rowHead 31) (rowSuffix 31) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_31_2_6 : oneCaseC afterFourCutOK 18 7 31 2 6 (rowHead 31) (rowSuffix 31) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_31_2 : sixRowB afterFourCutOK 18 7 31 2 (rowHead 31) (rowSuffix 31) = true := by
  apply sixBViaCs
  simp only [sixC_7_31_2_2, sixC_7_31_2_3, sixC_7_31_2_4, sixC_7_31_2_5, sixC_7_31_2_6, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_31_3 : sixRowB afterFourCutOK 18 7 31 3 (rowHead 31) (rowSuffix 31) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_31_4 : sixRowB afterFourCutOK 18 7 31 4 (rowHead 31) (rowSuffix 31) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_31_5 : sixRowB afterFourCutOK 18 7 31 5 (rowHead 31) (rowSuffix 31) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_31_6 : sixRowB afterFourCutOK 18 7 31 6 (rowHead 31) (rowSuffix 31) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_31_7 : sixRowB afterFourCutOK 18 7 31 7 (rowHead 31) (rowSuffix 31) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_31_8 : sixRowB afterFourCutOK 18 7 31 8 (rowHead 31) (rowSuffix 31) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_31_9 : sixRowB afterFourCutOK 18 7 31 9 (rowHead 31) (rowSuffix 31) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_31_10 : sixRowB afterFourCutOK 18 7 31 10 (rowHead 31) (rowSuffix 31) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_31_11 : sixRowB afterFourCutOK 18 7 31 11 (rowHead 31) (rowSuffix 31) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_31_12 : sixRowB afterFourCutOK 18 7 31 12 (rowHead 31) (rowSuffix 31) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_31_13 : sixRowB afterFourCutOK 18 7 31 13 (rowHead 31) (rowSuffix 31) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_31_14 : sixRowB afterFourCutOK 18 7 31 14 (rowHead 31) (rowSuffix 31) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_31_15 : sixRowB afterFourCutOK 18 7 31 15 (rowHead 31) (rowSuffix 31) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_31_16 : sixRowB afterFourCutOK 18 7 31 16 (rowHead 31) (rowSuffix 31) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_31_17 : sixRowB afterFourCutOK 18 7 31 17 (rowHead 31) (rowSuffix 31) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_31_18 : sixRowB afterFourCutOK 18 7 31 18 (rowHead 31) (rowSuffix 31) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_31_19 : sixRowB afterFourCutOK 18 7 31 19 (rowHead 31) (rowSuffix 31) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_31_20 : sixRowB afterFourCutOK 18 7 31 20 (rowHead 31) (rowSuffix 31) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_31_21 : sixRowB afterFourCutOK 18 7 31 21 (rowHead 31) (rowSuffix 31) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_31_22 : sixRowB afterFourCutOK 18 7 31 22 (rowHead 31) (rowSuffix 31) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_31_23 : sixRowB afterFourCutOK 18 7 31 23 (rowHead 31) (rowSuffix 31) = true := by decide +kernel

theorem for_7_31 (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 23) :
    sixRowB afterFourCutOK (sixLower b 7 31) 7 31 b (rowHead 31) (rowSuffix 31) = true := by
  interval_cases b
  · exact sixB_7_31_1
  · exact sixB_7_31_2
  · exact sixB_7_31_3
  · exact sixB_7_31_4
  · exact sixB_7_31_5
  · exact sixB_7_31_6
  · exact sixB_7_31_7
  · exact sixB_7_31_8
  · exact sixB_7_31_9
  · exact sixB_7_31_10
  · exact sixB_7_31_11
  · exact sixB_7_31_12
  · exact sixB_7_31_13
  · exact sixB_7_31_14
  · exact sixB_7_31_15
  · exact sixB_7_31_16
  · exact sixB_7_31_17
  · exact sixB_7_31_18
  · exact sixB_7_31_19
  · exact sixB_7_31_20
  · exact sixB_7_31_21
  · exact sixB_7_31_22
  · exact sixB_7_31_23


end OMA.WeirdSix.H1

open OMA.WeirdSeven.H3
namespace OMA.WeirdSix.H1



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_37_1 : sixRowB afterFourCutOK 108 7 37 1 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_2_2 : oneCaseC afterFourCutOK 18 7 37 2 2 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_2_3 : oneCaseC afterFourCutOK 18 7 37 2 3 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_2_4 : oneCaseC afterFourCutOK 18 7 37 2 4 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_2_5 : oneCaseC afterFourCutOK 18 7 37 2 5 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_2_6 : oneCaseC afterFourCutOK 18 7 37 2 6 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_2_9 : oneCaseC afterFourCutOK 18 7 37 2 9 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_2_10 : oneCaseC afterFourCutOK 18 7 37 2 10 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_37_2 : sixRowB afterFourCutOK 18 7 37 2 (rowHead 37) (rowSuffix 37) = true := by
  apply sixBViaCs
  simp only [sixC_7_37_2_2, sixC_7_37_2_3, sixC_7_37_2_4, sixC_7_37_2_5, sixC_7_37_2_6, sixC_7_37_2_9, sixC_7_37_2_10, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_3_2 : oneCaseC afterFourCutOK 18 7 37 3 2 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_3_3 : oneCaseC afterFourCutOK 18 7 37 3 3 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_3_4 : oneCaseC afterFourCutOK 18 7 37 3 4 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_3_5 : oneCaseC afterFourCutOK 18 7 37 3 5 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_3_6 : oneCaseC afterFourCutOK 18 7 37 3 6 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_3_9 : oneCaseC afterFourCutOK 18 7 37 3 9 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_3_10 : oneCaseC afterFourCutOK 18 7 37 3 10 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_3_12 : oneCaseC afterFourCutOK 18 7 37 3 12 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_3_13 : oneCaseC afterFourCutOK 18 7 37 3 13 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_37_3 : sixRowB afterFourCutOK 18 7 37 3 (rowHead 37) (rowSuffix 37) = true := by
  apply sixBViaCs
  simp only [sixC_7_37_3_2, sixC_7_37_3_3, sixC_7_37_3_4, sixC_7_37_3_5, sixC_7_37_3_6, sixC_7_37_3_9, sixC_7_37_3_10, sixC_7_37_3_12, sixC_7_37_3_13, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_4_1 : oneCaseC afterFourCutOK 18 7 37 4 1 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_4_2 : oneCaseC afterFourCutOK 18 7 37 4 2 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_4_3 : oneCaseC afterFourCutOK 18 7 37 4 3 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_4_4 : oneCaseC afterFourCutOK 18 7 37 4 4 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_4_5 : oneCaseC afterFourCutOK 18 7 37 4 5 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_4_6 : oneCaseC afterFourCutOK 18 7 37 4 6 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_4_9 : oneCaseC afterFourCutOK 18 7 37 4 9 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_4_10 : oneCaseC afterFourCutOK 18 7 37 4 10 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_4_12 : oneCaseC afterFourCutOK 18 7 37 4 12 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_4_13 : oneCaseC afterFourCutOK 18 7 37 4 13 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_37_4 : sixRowB afterFourCutOK 18 7 37 4 (rowHead 37) (rowSuffix 37) = true := by
  apply sixBViaCs
  simp only [sixC_7_37_4_1, sixC_7_37_4_2, sixC_7_37_4_3, sixC_7_37_4_4, sixC_7_37_4_5, sixC_7_37_4_6, sixC_7_37_4_9, sixC_7_37_4_10, sixC_7_37_4_12, sixC_7_37_4_13, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_37_5 : sixRowB afterFourCutOK 18 7 37 5 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_6_1 : oneCaseC afterFourCutOK 18 7 37 6 1 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_6_2 : oneCaseC afterFourCutOK 18 7 37 6 2 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_6_4 : oneCaseC afterFourCutOK 18 7 37 6 4 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_6_5 : oneCaseC afterFourCutOK 18 7 37 6 5 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_6_6 : oneCaseC afterFourCutOK 18 7 37 6 6 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_6_9 : oneCaseC afterFourCutOK 18 7 37 6 9 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_6_10 : oneCaseC afterFourCutOK 18 7 37 6 10 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_37_6 : sixRowB afterFourCutOK 18 7 37 6 (rowHead 37) (rowSuffix 37) = true := by
  apply sixBViaCs
  simp only [sixC_7_37_6_1, sixC_7_37_6_2, sixC_7_37_6_4, sixC_7_37_6_5, sixC_7_37_6_6, sixC_7_37_6_9, sixC_7_37_6_10, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_7_2 : oneCaseC afterFourCutOK 18 7 37 7 2 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_7_4 : oneCaseC afterFourCutOK 18 7 37 7 4 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_7_5 : oneCaseC afterFourCutOK 18 7 37 7 5 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_7_6 : oneCaseC afterFourCutOK 18 7 37 7 6 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_7_9 : oneCaseC afterFourCutOK 18 7 37 7 9 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_7_10 : oneCaseC afterFourCutOK 18 7 37 7 10 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_37_7 : sixRowB afterFourCutOK 18 7 37 7 (rowHead 37) (rowSuffix 37) = true := by
  apply sixBViaCs
  simp only [sixC_7_37_7_2, sixC_7_37_7_4, sixC_7_37_7_5, sixC_7_37_7_6, sixC_7_37_7_9, sixC_7_37_7_10, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_8_2 : oneCaseC afterFourCutOK 18 7 37 8 2 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_8_4 : oneCaseC afterFourCutOK 18 7 37 8 4 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_8_5 : oneCaseC afterFourCutOK 18 7 37 8 5 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_8_6 : oneCaseC afterFourCutOK 18 7 37 8 6 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_8_9 : oneCaseC afterFourCutOK 18 7 37 8 9 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_37_8 : sixRowB afterFourCutOK 18 7 37 8 (rowHead 37) (rowSuffix 37) = true := by
  apply sixBViaCs
  simp only [sixC_7_37_8_2, sixC_7_37_8_4, sixC_7_37_8_5, sixC_7_37_8_6, sixC_7_37_8_9, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_9_2 : oneCaseC afterFourCutOK 18 7 37 9 2 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_9_4 : oneCaseC afterFourCutOK 18 7 37 9 4 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_9_5 : oneCaseC afterFourCutOK 18 7 37 9 5 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_9_6 : oneCaseC afterFourCutOK 18 7 37 9 6 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_37_9 : sixRowB afterFourCutOK 18 7 37 9 (rowHead 37) (rowSuffix 37) = true := by
  apply sixBViaCs
  simp only [sixC_7_37_9_2, sixC_7_37_9_4, sixC_7_37_9_5, sixC_7_37_9_6, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_10_2 : oneCaseC afterFourCutOK 18 7 37 10 2 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_10_4 : oneCaseC afterFourCutOK 18 7 37 10 4 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_10_5 : oneCaseC afterFourCutOK 18 7 37 10 5 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_10_6 : oneCaseC afterFourCutOK 18 7 37 10 6 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_37_10 : sixRowB afterFourCutOK 18 7 37 10 (rowHead 37) (rowSuffix 37) = true := by
  apply sixBViaCs
  simp only [sixC_7_37_10_2, sixC_7_37_10_4, sixC_7_37_10_5, sixC_7_37_10_6, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_37_11 : sixRowB afterFourCutOK 18 7 37 11 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_12_2 : oneCaseC afterFourCutOK 18 7 37 12 2 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_12_4 : oneCaseC afterFourCutOK 18 7 37 12 4 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_12_5 : oneCaseC afterFourCutOK 18 7 37 12 5 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_37_12_6 : oneCaseC afterFourCutOK 18 7 37 12 6 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_37_12 : sixRowB afterFourCutOK 18 7 37 12 (rowHead 37) (rowSuffix 37) = true := by
  apply sixBViaCs
  simp only [sixC_7_37_12_2, sixC_7_37_12_4, sixC_7_37_12_5, sixC_7_37_12_6, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_37_13 : sixRowB afterFourCutOK 18 7 37 13 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_37_14 : sixRowB afterFourCutOK 18 7 37 14 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_37_15 : sixRowB afterFourCutOK 18 7 37 15 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_37_16 : sixRowB afterFourCutOK 18 7 37 16 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_37_17 : sixRowB afterFourCutOK 18 7 37 17 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_37_18 : sixRowB afterFourCutOK 18 7 37 18 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_37_19 : sixRowB afterFourCutOK 18 7 37 19 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_37_20 : sixRowB afterFourCutOK 18 7 37 20 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_37_21 : sixRowB afterFourCutOK 18 7 37 21 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_37_22 : sixRowB afterFourCutOK 18 7 37 22 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_37_23 : sixRowB afterFourCutOK 18 7 37 23 (rowHead 37) (rowSuffix 37) = true := by decide +kernel

theorem for_7_37 (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 23) :
    sixRowB afterFourCutOK (sixLower b 7 37) 7 37 b (rowHead 37) (rowSuffix 37) = true := by
  interval_cases b
  · exact sixB_7_37_1
  · exact sixB_7_37_2
  · exact sixB_7_37_3
  · exact sixB_7_37_4
  · exact sixB_7_37_5
  · exact sixB_7_37_6
  · exact sixB_7_37_7
  · exact sixB_7_37_8
  · exact sixB_7_37_9
  · exact sixB_7_37_10
  · exact sixB_7_37_11
  · exact sixB_7_37_12
  · exact sixB_7_37_13
  · exact sixB_7_37_14
  · exact sixB_7_37_15
  · exact sixB_7_37_16
  · exact sixB_7_37_17
  · exact sixB_7_37_18
  · exact sixB_7_37_19
  · exact sixB_7_37_20
  · exact sixB_7_37_21
  · exact sixB_7_37_22
  · exact sixB_7_37_23


end OMA.WeirdSix.H1

open OMA.WeirdSeven.H3
namespace OMA.WeirdSix.H1



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_41_1 : sixRowB afterFourCutOK 18 7 41 1 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_41_2_2 : oneCaseC afterFourCutOK 18 7 41 2 2 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_41_2_4 : oneCaseC afterFourCutOK 18 7 41 2 4 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_41_2_5 : oneCaseC afterFourCutOK 18 7 41 2 5 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_41_2_6 : oneCaseC afterFourCutOK 18 7 41 2 6 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_41_2 : sixRowB afterFourCutOK 18 7 41 2 (rowHead 41) (rowSuffix 41) = true := by
  apply sixBViaCs
  simp only [sixC_7_41_2_2, sixC_7_41_2_4, sixC_7_41_2_5, sixC_7_41_2_6, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_41_3_2 : oneCaseC afterFourCutOK 18 7 41 3 2 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_41_3_3 : oneCaseC afterFourCutOK 18 7 41 3 3 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_41_3_4 : oneCaseC afterFourCutOK 18 7 41 3 4 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_41_3_5 : oneCaseC afterFourCutOK 18 7 41 3 5 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_41_3_6 : oneCaseC afterFourCutOK 18 7 41 3 6 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_41_3_8 : oneCaseC afterFourCutOK 18 7 41 3 8 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_41_3_9 : oneCaseC afterFourCutOK 18 7 41 3 9 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_41_3_10 : oneCaseC afterFourCutOK 18 7 41 3 10 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_41_3 : sixRowB afterFourCutOK 18 7 41 3 (rowHead 41) (rowSuffix 41) = true := by
  apply sixBViaCs
  simp only [sixC_7_41_3_2, sixC_7_41_3_3, sixC_7_41_3_4, sixC_7_41_3_5, sixC_7_41_3_6, sixC_7_41_3_8, sixC_7_41_3_9, sixC_7_41_3_10, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_41_4_2 : oneCaseC afterFourCutOK 18 7 41 4 2 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_41_4_3 : oneCaseC afterFourCutOK 18 7 41 4 3 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_41_4_4 : oneCaseC afterFourCutOK 18 7 41 4 4 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_41_4_5 : oneCaseC afterFourCutOK 18 7 41 4 5 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_41_4_6 : oneCaseC afterFourCutOK 18 7 41 4 6 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_41_4_8 : oneCaseC afterFourCutOK 18 7 41 4 8 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_41_4_9 : oneCaseC afterFourCutOK 18 7 41 4 9 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_41_4_10 : oneCaseC afterFourCutOK 18 7 41 4 10 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_41_4 : sixRowB afterFourCutOK 18 7 41 4 (rowHead 41) (rowSuffix 41) = true := by
  apply sixBViaCs
  simp only [sixC_7_41_4_2, sixC_7_41_4_3, sixC_7_41_4_4, sixC_7_41_4_5, sixC_7_41_4_6, sixC_7_41_4_8, sixC_7_41_4_9, sixC_7_41_4_10, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_41_5 : sixRowB afterFourCutOK 18 7 41 5 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_41_6_2 : oneCaseC afterFourCutOK 18 7 41 6 2 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_41_6_4 : oneCaseC afterFourCutOK 18 7 41 6 4 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_41_6_5 : oneCaseC afterFourCutOK 18 7 41 6 5 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_41_6_6 : oneCaseC afterFourCutOK 18 7 41 6 6 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_41_6_8 : oneCaseC afterFourCutOK 18 7 41 6 8 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_41_6_9 : oneCaseC afterFourCutOK 18 7 41 6 9 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_41_6 : sixRowB afterFourCutOK 18 7 41 6 (rowHead 41) (rowSuffix 41) = true := by
  apply sixBViaCs
  simp only [sixC_7_41_6_2, sixC_7_41_6_4, sixC_7_41_6_5, sixC_7_41_6_6, sixC_7_41_6_8, sixC_7_41_6_9, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_41_7_2 : oneCaseC afterFourCutOK 18 7 41 7 2 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_41_7_4 : oneCaseC afterFourCutOK 18 7 41 7 4 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_41_7_5 : oneCaseC afterFourCutOK 18 7 41 7 5 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_41_7_6 : oneCaseC afterFourCutOK 18 7 41 7 6 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_41_7_8 : oneCaseC afterFourCutOK 18 7 41 7 8 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_41_7 : sixRowB afterFourCutOK 18 7 41 7 (rowHead 41) (rowSuffix 41) = true := by
  apply sixBViaCs
  simp only [sixC_7_41_7_2, sixC_7_41_7_4, sixC_7_41_7_5, sixC_7_41_7_6, sixC_7_41_7_8, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_41_8_4 : oneCaseC afterFourCutOK 18 7 41 8 4 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_41_8_5 : oneCaseC afterFourCutOK 18 7 41 8 5 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_41_8_6 : oneCaseC afterFourCutOK 18 7 41 8 6 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_41_8 : sixRowB afterFourCutOK 18 7 41 8 (rowHead 41) (rowSuffix 41) = true := by
  apply sixBViaCs
  simp only [sixC_7_41_8_4, sixC_7_41_8_5, sixC_7_41_8_6, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_41_9 : sixRowB afterFourCutOK 18 7 41 9 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_41_10 : sixRowB afterFourCutOK 18 7 41 10 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_41_11 : sixRowB afterFourCutOK 18 7 41 11 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_41_12 : sixRowB afterFourCutOK 18 7 41 12 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_41_13 : sixRowB afterFourCutOK 18 7 41 13 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_41_14 : sixRowB afterFourCutOK 18 7 41 14 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_41_15 : sixRowB afterFourCutOK 18 7 41 15 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_41_16 : sixRowB afterFourCutOK 18 7 41 16 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_41_17 : sixRowB afterFourCutOK 18 7 41 17 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_41_18 : sixRowB afterFourCutOK 18 7 41 18 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_41_19 : sixRowB afterFourCutOK 18 7 41 19 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_41_20 : sixRowB afterFourCutOK 18 7 41 20 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_41_21 : sixRowB afterFourCutOK 18 7 41 21 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_41_22 : sixRowB afterFourCutOK 18 7 41 22 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_41_23 : sixRowB afterFourCutOK 18 7 41 23 (rowHead 41) (rowSuffix 41) = true := by decide +kernel

theorem for_7_41 (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 23) :
    sixRowB afterFourCutOK (sixLower b 7 41) 7 41 b (rowHead 41) (rowSuffix 41) = true := by
  interval_cases b
  · exact sixB_7_41_1
  · exact sixB_7_41_2
  · exact sixB_7_41_3
  · exact sixB_7_41_4
  · exact sixB_7_41_5
  · exact sixB_7_41_6
  · exact sixB_7_41_7
  · exact sixB_7_41_8
  · exact sixB_7_41_9
  · exact sixB_7_41_10
  · exact sixB_7_41_11
  · exact sixB_7_41_12
  · exact sixB_7_41_13
  · exact sixB_7_41_14
  · exact sixB_7_41_15
  · exact sixB_7_41_16
  · exact sixB_7_41_17
  · exact sixB_7_41_18
  · exact sixB_7_41_19
  · exact sixB_7_41_20
  · exact sixB_7_41_21
  · exact sixB_7_41_22
  · exact sixB_7_41_23


end OMA.WeirdSix.H1

open OMA.WeirdSeven.H3
namespace OMA.WeirdSix.H1



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_43_1 : sixRowB afterFourCutOK 18 7 43 1 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_2_2 : oneCaseC afterFourCutOK 18 7 43 2 2 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_2_4 : oneCaseC afterFourCutOK 18 7 43 2 4 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_2_6 : oneCaseC afterFourCutOK 18 7 43 2 6 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_2_8 : oneCaseC afterFourCutOK 18 7 43 2 8 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_2_9 : oneCaseC afterFourCutOK 18 7 43 2 9 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_2_10 : oneCaseC afterFourCutOK 18 7 43 2 10 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_43_2 : sixRowB afterFourCutOK 18 7 43 2 (rowHead 43) (rowSuffix 43) = true := by
  apply sixBViaCs
  simp only [sixC_7_43_2_2, sixC_7_43_2_4, sixC_7_43_2_6, sixC_7_43_2_8, sixC_7_43_2_9, sixC_7_43_2_10, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_3_2 : oneCaseC afterFourCutOK 18 7 43 3 2 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_3_3 : oneCaseC afterFourCutOK 18 7 43 3 3 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_3_4 : oneCaseC afterFourCutOK 18 7 43 3 4 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_3_6 : oneCaseC afterFourCutOK 18 7 43 3 6 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_3_8 : oneCaseC afterFourCutOK 18 7 43 3 8 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_3_9 : oneCaseC afterFourCutOK 18 7 43 3 9 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_3_10 : oneCaseC afterFourCutOK 18 7 43 3 10 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_3_12 : oneCaseC afterFourCutOK 18 7 43 3 12 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_3_13 : oneCaseC afterFourCutOK 18 7 43 3 13 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_43_3 : sixRowB afterFourCutOK 18 7 43 3 (rowHead 43) (rowSuffix 43) = true := by
  apply sixBViaCs
  simp only [sixC_7_43_3_2, sixC_7_43_3_3, sixC_7_43_3_4, sixC_7_43_3_6, sixC_7_43_3_8, sixC_7_43_3_9, sixC_7_43_3_10, sixC_7_43_3_12, sixC_7_43_3_13, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_4_2 : oneCaseC afterFourCutOK 18 7 43 4 2 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_4_3 : oneCaseC afterFourCutOK 18 7 43 4 3 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_4_4 : oneCaseC afterFourCutOK 18 7 43 4 4 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_4_6 : oneCaseC afterFourCutOK 18 7 43 4 6 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_4_8 : oneCaseC afterFourCutOK 18 7 43 4 8 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_4_9 : oneCaseC afterFourCutOK 18 7 43 4 9 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_4_10 : oneCaseC afterFourCutOK 18 7 43 4 10 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_4_12 : oneCaseC afterFourCutOK 18 7 43 4 12 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_43_4 : sixRowB afterFourCutOK 18 7 43 4 (rowHead 43) (rowSuffix 43) = true := by
  apply sixBViaCs
  simp only [sixC_7_43_4_2, sixC_7_43_4_3, sixC_7_43_4_4, sixC_7_43_4_6, sixC_7_43_4_8, sixC_7_43_4_9, sixC_7_43_4_10, sixC_7_43_4_12, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_43_5 : sixRowB afterFourCutOK 18 7 43 5 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_6_2 : oneCaseC afterFourCutOK 18 7 43 6 2 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_6_4 : oneCaseC afterFourCutOK 18 7 43 6 4 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_6_6 : oneCaseC afterFourCutOK 18 7 43 6 6 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_6_8 : oneCaseC afterFourCutOK 18 7 43 6 8 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_6_9 : oneCaseC afterFourCutOK 18 7 43 6 9 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_6_10 : oneCaseC afterFourCutOK 18 7 43 6 10 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_43_6 : sixRowB afterFourCutOK 18 7 43 6 (rowHead 43) (rowSuffix 43) = true := by
  apply sixBViaCs
  simp only [sixC_7_43_6_2, sixC_7_43_6_4, sixC_7_43_6_6, sixC_7_43_6_8, sixC_7_43_6_9, sixC_7_43_6_10, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_7_2 : oneCaseC afterFourCutOK 18 7 43 7 2 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_7_4 : oneCaseC afterFourCutOK 18 7 43 7 4 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_7_6 : oneCaseC afterFourCutOK 18 7 43 7 6 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_7_8 : oneCaseC afterFourCutOK 18 7 43 7 8 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_7_9 : oneCaseC afterFourCutOK 18 7 43 7 9 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_7_10 : oneCaseC afterFourCutOK 18 7 43 7 10 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_43_7 : sixRowB afterFourCutOK 18 7 43 7 (rowHead 43) (rowSuffix 43) = true := by
  apply sixBViaCs
  simp only [sixC_7_43_7_2, sixC_7_43_7_4, sixC_7_43_7_6, sixC_7_43_7_8, sixC_7_43_7_9, sixC_7_43_7_10, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_8_2 : oneCaseC afterFourCutOK 18 7 43 8 2 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_8_4 : oneCaseC afterFourCutOK 18 7 43 8 4 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_8_6 : oneCaseC afterFourCutOK 18 7 43 8 6 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_8_8 : oneCaseC afterFourCutOK 18 7 43 8 8 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_8_9 : oneCaseC afterFourCutOK 18 7 43 8 9 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_43_8 : sixRowB afterFourCutOK 18 7 43 8 (rowHead 43) (rowSuffix 43) = true := by
  apply sixBViaCs
  simp only [sixC_7_43_8_2, sixC_7_43_8_4, sixC_7_43_8_6, sixC_7_43_8_8, sixC_7_43_8_9, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_9_2 : oneCaseC afterFourCutOK 18 7 43 9 2 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_9_4 : oneCaseC afterFourCutOK 18 7 43 9 4 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_9_6 : oneCaseC afterFourCutOK 18 7 43 9 6 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_9_8 : oneCaseC afterFourCutOK 18 7 43 9 8 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_43_9 : sixRowB afterFourCutOK 18 7 43 9 (rowHead 43) (rowSuffix 43) = true := by
  apply sixBViaCs
  simp only [sixC_7_43_9_2, sixC_7_43_9_4, sixC_7_43_9_6, sixC_7_43_9_8, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_10_2 : oneCaseC afterFourCutOK 18 7 43 10 2 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_10_4 : oneCaseC afterFourCutOK 18 7 43 10 4 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_10_6 : oneCaseC afterFourCutOK 18 7 43 10 6 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_43_10_8 : oneCaseC afterFourCutOK 18 7 43 10 8 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_43_10 : sixRowB afterFourCutOK 18 7 43 10 (rowHead 43) (rowSuffix 43) = true := by
  apply sixBViaCs
  simp only [sixC_7_43_10_2, sixC_7_43_10_4, sixC_7_43_10_6, sixC_7_43_10_8, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_43_11 : sixRowB afterFourCutOK 18 7 43 11 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_43_12 : sixRowB afterFourCutOK 18 7 43 12 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_43_13 : sixRowB afterFourCutOK 18 7 43 13 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_43_14 : sixRowB afterFourCutOK 18 7 43 14 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_43_15 : sixRowB afterFourCutOK 18 7 43 15 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_43_16 : sixRowB afterFourCutOK 18 7 43 16 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_43_17 : sixRowB afterFourCutOK 18 7 43 17 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_43_18 : sixRowB afterFourCutOK 18 7 43 18 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_43_19 : sixRowB afterFourCutOK 18 7 43 19 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_43_20 : sixRowB afterFourCutOK 18 7 43 20 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_43_21 : sixRowB afterFourCutOK 18 7 43 21 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_43_22 : sixRowB afterFourCutOK 18 7 43 22 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_43_23 : sixRowB afterFourCutOK 18 7 43 23 (rowHead 43) (rowSuffix 43) = true := by decide +kernel

theorem for_7_43 (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 23) :
    sixRowB afterFourCutOK (sixLower b 7 43) 7 43 b (rowHead 43) (rowSuffix 43) = true := by
  interval_cases b
  · exact sixB_7_43_1
  · exact sixB_7_43_2
  · exact sixB_7_43_3
  · exact sixB_7_43_4
  · exact sixB_7_43_5
  · exact sixB_7_43_6
  · exact sixB_7_43_7
  · exact sixB_7_43_8
  · exact sixB_7_43_9
  · exact sixB_7_43_10
  · exact sixB_7_43_11
  · exact sixB_7_43_12
  · exact sixB_7_43_13
  · exact sixB_7_43_14
  · exact sixB_7_43_15
  · exact sixB_7_43_16
  · exact sixB_7_43_17
  · exact sixB_7_43_18
  · exact sixB_7_43_19
  · exact sixB_7_43_20
  · exact sixB_7_43_21
  · exact sixB_7_43_22
  · exact sixB_7_43_23


end OMA.WeirdSix.H1

open OMA.WeirdSeven.H3
namespace OMA.WeirdSix.H1



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_47_1 : sixRowB afterFourCutOK 18 7 47 1 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_47_2_2 : oneCaseC afterFourCutOK 18 7 47 2 2 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_47_2_4 : oneCaseC afterFourCutOK 18 7 47 2 4 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_47_2_5 : oneCaseC afterFourCutOK 18 7 47 2 5 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_47_2_6 : oneCaseC afterFourCutOK 18 7 47 2 6 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_47_2 : sixRowB afterFourCutOK 18 7 47 2 (rowHead 47) (rowSuffix 47) = true := by
  apply sixBViaCs
  simp only [sixC_7_47_2_2, sixC_7_47_2_4, sixC_7_47_2_5, sixC_7_47_2_6, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_47_3_2 : oneCaseC afterFourCutOK 18 7 47 3 2 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_47_3_3 : oneCaseC afterFourCutOK 18 7 47 3 3 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_47_3_4 : oneCaseC afterFourCutOK 18 7 47 3 4 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_47_3_5 : oneCaseC afterFourCutOK 18 7 47 3 5 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_47_3_6 : oneCaseC afterFourCutOK 18 7 47 3 6 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_47_3_8 : oneCaseC afterFourCutOK 18 7 47 3 8 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_47_3_9 : oneCaseC afterFourCutOK 18 7 47 3 9 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_47_3_10 : oneCaseC afterFourCutOK 18 7 47 3 10 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_47_3_12 : oneCaseC afterFourCutOK 18 7 47 3 12 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_47_3 : sixRowB afterFourCutOK 18 7 47 3 (rowHead 47) (rowSuffix 47) = true := by
  apply sixBViaCs
  simp only [sixC_7_47_3_2, sixC_7_47_3_3, sixC_7_47_3_4, sixC_7_47_3_5, sixC_7_47_3_6, sixC_7_47_3_8, sixC_7_47_3_9, sixC_7_47_3_10, sixC_7_47_3_12, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_47_4_2 : oneCaseC afterFourCutOK 18 7 47 4 2 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_47_4_4 : oneCaseC afterFourCutOK 18 7 47 4 4 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_47_4_5 : oneCaseC afterFourCutOK 18 7 47 4 5 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_47_4_6 : oneCaseC afterFourCutOK 18 7 47 4 6 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_47_4_8 : oneCaseC afterFourCutOK 18 7 47 4 8 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_47_4_9 : oneCaseC afterFourCutOK 18 7 47 4 9 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_47_4_10 : oneCaseC afterFourCutOK 18 7 47 4 10 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_47_4 : sixRowB afterFourCutOK 18 7 47 4 (rowHead 47) (rowSuffix 47) = true := by
  apply sixBViaCs
  simp only [sixC_7_47_4_2, sixC_7_47_4_4, sixC_7_47_4_5, sixC_7_47_4_6, sixC_7_47_4_8, sixC_7_47_4_9, sixC_7_47_4_10, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_47_5 : sixRowB afterFourCutOK 18 7 47 5 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_47_6_2 : oneCaseC afterFourCutOK 18 7 47 6 2 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_47_6_4 : oneCaseC afterFourCutOK 18 7 47 6 4 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_47_6_5 : oneCaseC afterFourCutOK 18 7 47 6 5 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_47_6_6 : oneCaseC afterFourCutOK 18 7 47 6 6 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_47_6_8 : oneCaseC afterFourCutOK 18 7 47 6 8 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_47_6_9 : oneCaseC afterFourCutOK 18 7 47 6 9 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_47_6_10 : oneCaseC afterFourCutOK 18 7 47 6 10 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_47_6 : sixRowB afterFourCutOK 18 7 47 6 (rowHead 47) (rowSuffix 47) = true := by
  apply sixBViaCs
  simp only [sixC_7_47_6_2, sixC_7_47_6_4, sixC_7_47_6_5, sixC_7_47_6_6, sixC_7_47_6_8, sixC_7_47_6_9, sixC_7_47_6_10, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_47_7_2 : oneCaseC afterFourCutOK 18 7 47 7 2 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_47_7_4 : oneCaseC afterFourCutOK 18 7 47 7 4 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_47_7_5 : oneCaseC afterFourCutOK 18 7 47 7 5 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_47_7_6 : oneCaseC afterFourCutOK 18 7 47 7 6 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_47_7_8 : oneCaseC afterFourCutOK 18 7 47 7 8 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_47_7_9 : oneCaseC afterFourCutOK 18 7 47 7 9 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_47_7 : sixRowB afterFourCutOK 18 7 47 7 (rowHead 47) (rowSuffix 47) = true := by
  apply sixBViaCs
  simp only [sixC_7_47_7_2, sixC_7_47_7_4, sixC_7_47_7_5, sixC_7_47_7_6, sixC_7_47_7_8, sixC_7_47_7_9, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_47_8_2 : oneCaseC afterFourCutOK 18 7 47 8 2 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_47_8_4 : oneCaseC afterFourCutOK 18 7 47 8 4 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_47_8_5 : oneCaseC afterFourCutOK 18 7 47 8 5 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_47_8_6 : oneCaseC afterFourCutOK 18 7 47 8 6 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_47_8_8 : oneCaseC afterFourCutOK 18 7 47 8 8 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_47_8 : sixRowB afterFourCutOK 18 7 47 8 (rowHead 47) (rowSuffix 47) = true := by
  apply sixBViaCs
  simp only [sixC_7_47_8_2, sixC_7_47_8_4, sixC_7_47_8_5, sixC_7_47_8_6, sixC_7_47_8_8, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_47_9_2 : oneCaseC afterFourCutOK 18 7 47 9 2 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_47_9_4 : oneCaseC afterFourCutOK 18 7 47 9 4 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_47_9_5 : oneCaseC afterFourCutOK 18 7 47 9 5 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_47_9_6 : oneCaseC afterFourCutOK 18 7 47 9 6 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_47_9_8 : oneCaseC afterFourCutOK 18 7 47 9 8 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_47_9 : sixRowB afterFourCutOK 18 7 47 9 (rowHead 47) (rowSuffix 47) = true := by
  apply sixBViaCs
  simp only [sixC_7_47_9_2, sixC_7_47_9_4, sixC_7_47_9_5, sixC_7_47_9_6, sixC_7_47_9_8, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_47_10 : sixRowB afterFourCutOK 18 7 47 10 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_47_11 : sixRowB afterFourCutOK 18 7 47 11 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_47_12 : sixRowB afterFourCutOK 18 7 47 12 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_47_13 : sixRowB afterFourCutOK 18 7 47 13 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_47_14 : sixRowB afterFourCutOK 18 7 47 14 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_47_15 : sixRowB afterFourCutOK 18 7 47 15 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_47_16 : sixRowB afterFourCutOK 18 7 47 16 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_47_17 : sixRowB afterFourCutOK 18 7 47 17 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_47_18 : sixRowB afterFourCutOK 18 7 47 18 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_47_19 : sixRowB afterFourCutOK 18 7 47 19 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_47_20 : sixRowB afterFourCutOK 18 7 47 20 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_47_21 : sixRowB afterFourCutOK 18 7 47 21 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_47_22 : sixRowB afterFourCutOK 18 7 47 22 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_47_23 : sixRowB afterFourCutOK 18 7 47 23 (rowHead 47) (rowSuffix 47) = true := by decide +kernel

theorem for_7_47 (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 23) :
    sixRowB afterFourCutOK (sixLower b 7 47) 7 47 b (rowHead 47) (rowSuffix 47) = true := by
  interval_cases b
  · exact sixB_7_47_1
  · exact sixB_7_47_2
  · exact sixB_7_47_3
  · exact sixB_7_47_4
  · exact sixB_7_47_5
  · exact sixB_7_47_6
  · exact sixB_7_47_7
  · exact sixB_7_47_8
  · exact sixB_7_47_9
  · exact sixB_7_47_10
  · exact sixB_7_47_11
  · exact sixB_7_47_12
  · exact sixB_7_47_13
  · exact sixB_7_47_14
  · exact sixB_7_47_15
  · exact sixB_7_47_16
  · exact sixB_7_47_17
  · exact sixB_7_47_18
  · exact sixB_7_47_19
  · exact sixB_7_47_20
  · exact sixB_7_47_21
  · exact sixB_7_47_22
  · exact sixB_7_47_23


end OMA.WeirdSix.H1

open OMA.WeirdSeven.H3
namespace OMA.WeirdSix.H1



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_53_1 : sixRowB afterFourCutOK 71 7 53 1 (rowHead 53) (rowSuffix 53) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_53_2 : sixRowB afterFourCutOK 18 7 53 2 (rowHead 53) (rowSuffix 53) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_53_3_2 : oneCaseC afterFourCutOK 18 7 53 3 2 (rowHead 53) (rowSuffix 53) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_53_3_4 : oneCaseC afterFourCutOK 18 7 53 3 4 (rowHead 53) (rowSuffix 53) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_53_3 : sixRowB afterFourCutOK 18 7 53 3 (rowHead 53) (rowSuffix 53) = true := by
  apply sixBViaCs
  simp only [sixC_7_53_3_2, sixC_7_53_3_4, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_53_4_2 : oneCaseC afterFourCutOK 18 7 53 4 2 (rowHead 53) (rowSuffix 53) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_53_4_4 : oneCaseC afterFourCutOK 18 7 53 4 4 (rowHead 53) (rowSuffix 53) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_53_4_5 : oneCaseC afterFourCutOK 18 7 53 4 5 (rowHead 53) (rowSuffix 53) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_53_4_6 : oneCaseC afterFourCutOK 18 7 53 4 6 (rowHead 53) (rowSuffix 53) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_53_4_9 : oneCaseC afterFourCutOK 18 7 53 4 9 (rowHead 53) (rowSuffix 53) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_53_4_10 : oneCaseC afterFourCutOK 18 7 53 4 10 (rowHead 53) (rowSuffix 53) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_53_4 : sixRowB afterFourCutOK 18 7 53 4 (rowHead 53) (rowSuffix 53) = true := by
  apply sixBViaCs
  simp only [sixC_7_53_4_2, sixC_7_53_4_4, sixC_7_53_4_5, sixC_7_53_4_6, sixC_7_53_4_9, sixC_7_53_4_10, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_53_5 : sixRowB afterFourCutOK 18 7 53 5 (rowHead 53) (rowSuffix 53) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_53_6_2 : oneCaseC afterFourCutOK 18 7 53 6 2 (rowHead 53) (rowSuffix 53) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_53_6_4 : oneCaseC afterFourCutOK 18 7 53 6 4 (rowHead 53) (rowSuffix 53) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_53_6_5 : oneCaseC afterFourCutOK 18 7 53 6 5 (rowHead 53) (rowSuffix 53) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_53_6_6 : oneCaseC afterFourCutOK 18 7 53 6 6 (rowHead 53) (rowSuffix 53) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_53_6_9 : oneCaseC afterFourCutOK 18 7 53 6 9 (rowHead 53) (rowSuffix 53) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_53_6 : sixRowB afterFourCutOK 18 7 53 6 (rowHead 53) (rowSuffix 53) = true := by
  apply sixBViaCs
  simp only [sixC_7_53_6_2, sixC_7_53_6_4, sixC_7_53_6_5, sixC_7_53_6_6, sixC_7_53_6_9, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_53_7 : sixRowB afterFourCutOK 18 7 53 7 (rowHead 53) (rowSuffix 53) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_53_8 : sixRowB afterFourCutOK 18 7 53 8 (rowHead 53) (rowSuffix 53) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_53_9 : sixRowB afterFourCutOK 18 7 53 9 (rowHead 53) (rowSuffix 53) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_53_10 : sixRowB afterFourCutOK 18 7 53 10 (rowHead 53) (rowSuffix 53) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_53_11 : sixRowB afterFourCutOK 18 7 53 11 (rowHead 53) (rowSuffix 53) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_53_12 : sixRowB afterFourCutOK 18 7 53 12 (rowHead 53) (rowSuffix 53) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_53_13 : sixRowB afterFourCutOK 18 7 53 13 (rowHead 53) (rowSuffix 53) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_53_14 : sixRowB afterFourCutOK 18 7 53 14 (rowHead 53) (rowSuffix 53) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_53_15 : sixRowB afterFourCutOK 18 7 53 15 (rowHead 53) (rowSuffix 53) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_53_16 : sixRowB afterFourCutOK 18 7 53 16 (rowHead 53) (rowSuffix 53) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_53_17 : sixRowB afterFourCutOK 18 7 53 17 (rowHead 53) (rowSuffix 53) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_53_18 : sixRowB afterFourCutOK 18 7 53 18 (rowHead 53) (rowSuffix 53) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_53_19 : sixRowB afterFourCutOK 18 7 53 19 (rowHead 53) (rowSuffix 53) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_53_20 : sixRowB afterFourCutOK 18 7 53 20 (rowHead 53) (rowSuffix 53) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_53_21 : sixRowB afterFourCutOK 18 7 53 21 (rowHead 53) (rowSuffix 53) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_53_22 : sixRowB afterFourCutOK 18 7 53 22 (rowHead 53) (rowSuffix 53) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_53_23 : sixRowB afterFourCutOK 18 7 53 23 (rowHead 53) (rowSuffix 53) = true := by decide +kernel

theorem for_7_53 (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 23) :
    sixRowB afterFourCutOK (sixLower b 7 53) 7 53 b (rowHead 53) (rowSuffix 53) = true := by
  interval_cases b
  · exact sixB_7_53_1
  · exact sixB_7_53_2
  · exact sixB_7_53_3
  · exact sixB_7_53_4
  · exact sixB_7_53_5
  · exact sixB_7_53_6
  · exact sixB_7_53_7
  · exact sixB_7_53_8
  · exact sixB_7_53_9
  · exact sixB_7_53_10
  · exact sixB_7_53_11
  · exact sixB_7_53_12
  · exact sixB_7_53_13
  · exact sixB_7_53_14
  · exact sixB_7_53_15
  · exact sixB_7_53_16
  · exact sixB_7_53_17
  · exact sixB_7_53_18
  · exact sixB_7_53_19
  · exact sixB_7_53_20
  · exact sixB_7_53_21
  · exact sixB_7_53_22
  · exact sixB_7_53_23


end OMA.WeirdSix.H1

open OMA.WeirdSeven.H3
namespace OMA.WeirdSix.H1



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_59_1 : sixRowB afterFourCutOK 74 7 59 1 (rowHead 59) (rowSuffix 59) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_59_2 : sixRowB afterFourCutOK 18 7 59 2 (rowHead 59) (rowSuffix 59) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_59_3 : sixRowB afterFourCutOK 18 7 59 3 (rowHead 59) (rowSuffix 59) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_59_4 : sixRowB afterFourCutOK 18 7 59 4 (rowHead 59) (rowSuffix 59) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_59_5 : sixRowB afterFourCutOK 18 7 59 5 (rowHead 59) (rowSuffix 59) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_59_6 : sixRowB afterFourCutOK 18 7 59 6 (rowHead 59) (rowSuffix 59) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_59_7 : sixRowB afterFourCutOK 18 7 59 7 (rowHead 59) (rowSuffix 59) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_59_8 : sixRowB afterFourCutOK 18 7 59 8 (rowHead 59) (rowSuffix 59) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_59_9 : sixRowB afterFourCutOK 18 7 59 9 (rowHead 59) (rowSuffix 59) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_59_10 : sixRowB afterFourCutOK 18 7 59 10 (rowHead 59) (rowSuffix 59) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_59_11 : sixRowB afterFourCutOK 18 7 59 11 (rowHead 59) (rowSuffix 59) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_59_12 : sixRowB afterFourCutOK 18 7 59 12 (rowHead 59) (rowSuffix 59) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_59_13 : sixRowB afterFourCutOK 18 7 59 13 (rowHead 59) (rowSuffix 59) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_59_14 : sixRowB afterFourCutOK 18 7 59 14 (rowHead 59) (rowSuffix 59) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_59_15 : sixRowB afterFourCutOK 18 7 59 15 (rowHead 59) (rowSuffix 59) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_59_16 : sixRowB afterFourCutOK 18 7 59 16 (rowHead 59) (rowSuffix 59) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_59_17 : sixRowB afterFourCutOK 18 7 59 17 (rowHead 59) (rowSuffix 59) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_59_18 : sixRowB afterFourCutOK 18 7 59 18 (rowHead 59) (rowSuffix 59) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_59_19 : sixRowB afterFourCutOK 18 7 59 19 (rowHead 59) (rowSuffix 59) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_59_20 : sixRowB afterFourCutOK 18 7 59 20 (rowHead 59) (rowSuffix 59) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_59_21 : sixRowB afterFourCutOK 18 7 59 21 (rowHead 59) (rowSuffix 59) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_59_22 : sixRowB afterFourCutOK 18 7 59 22 (rowHead 59) (rowSuffix 59) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_59_23 : sixRowB afterFourCutOK 18 7 59 23 (rowHead 59) (rowSuffix 59) = true := by decide +kernel

theorem for_7_59 (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 23) :
    sixRowB afterFourCutOK (sixLower b 7 59) 7 59 b (rowHead 59) (rowSuffix 59) = true := by
  interval_cases b
  · exact sixB_7_59_1
  · exact sixB_7_59_2
  · exact sixB_7_59_3
  · exact sixB_7_59_4
  · exact sixB_7_59_5
  · exact sixB_7_59_6
  · exact sixB_7_59_7
  · exact sixB_7_59_8
  · exact sixB_7_59_9
  · exact sixB_7_59_10
  · exact sixB_7_59_11
  · exact sixB_7_59_12
  · exact sixB_7_59_13
  · exact sixB_7_59_14
  · exact sixB_7_59_15
  · exact sixB_7_59_16
  · exact sixB_7_59_17
  · exact sixB_7_59_18
  · exact sixB_7_59_19
  · exact sixB_7_59_20
  · exact sixB_7_59_21
  · exact sixB_7_59_22
  · exact sixB_7_59_23


end OMA.WeirdSix.H1

open OMA.WeirdSeven.H3
namespace OMA.WeirdSix.H1



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_61_1 : sixRowB afterFourCutOK 18 7 61 1 (rowHead 61) (rowSuffix 61) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_61_2 : sixRowB afterFourCutOK 18 7 61 2 (rowHead 61) (rowSuffix 61) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_61_3_2 : oneCaseC afterFourCutOK 18 7 61 3 2 (rowHead 61) (rowSuffix 61) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_61_3_4 : oneCaseC afterFourCutOK 18 7 61 3 4 (rowHead 61) (rowSuffix 61) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_61_3 : sixRowB afterFourCutOK 18 7 61 3 (rowHead 61) (rowSuffix 61) = true := by
  apply sixBViaCs
  simp only [sixC_7_61_3_2, sixC_7_61_3_4, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_61_4_4 : oneCaseC afterFourCutOK 18 7 61 4 4 (rowHead 61) (rowSuffix 61) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_61_4_5 : oneCaseC afterFourCutOK 18 7 61 4 5 (rowHead 61) (rowSuffix 61) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_61_4_6 : oneCaseC afterFourCutOK 18 7 61 4 6 (rowHead 61) (rowSuffix 61) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_61_4_8 : oneCaseC afterFourCutOK 18 7 61 4 8 (rowHead 61) (rowSuffix 61) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_7_61_4_9 : oneCaseC afterFourCutOK 18 7 61 4 9 (rowHead 61) (rowSuffix 61) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_61_4 : sixRowB afterFourCutOK 18 7 61 4 (rowHead 61) (rowSuffix 61) = true := by
  apply sixBViaCs
  simp only [sixC_7_61_4_4, sixC_7_61_4_5, sixC_7_61_4_6, sixC_7_61_4_8, sixC_7_61_4_9, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_61_5 : sixRowB afterFourCutOK 18 7 61 5 (rowHead 61) (rowSuffix 61) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_61_6 : sixRowB afterFourCutOK 18 7 61 6 (rowHead 61) (rowSuffix 61) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_61_7 : sixRowB afterFourCutOK 18 7 61 7 (rowHead 61) (rowSuffix 61) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_61_8 : sixRowB afterFourCutOK 18 7 61 8 (rowHead 61) (rowSuffix 61) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_61_9 : sixRowB afterFourCutOK 18 7 61 9 (rowHead 61) (rowSuffix 61) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_61_10 : sixRowB afterFourCutOK 18 7 61 10 (rowHead 61) (rowSuffix 61) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_61_11 : sixRowB afterFourCutOK 18 7 61 11 (rowHead 61) (rowSuffix 61) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_61_12 : sixRowB afterFourCutOK 18 7 61 12 (rowHead 61) (rowSuffix 61) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_61_13 : sixRowB afterFourCutOK 18 7 61 13 (rowHead 61) (rowSuffix 61) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_61_14 : sixRowB afterFourCutOK 18 7 61 14 (rowHead 61) (rowSuffix 61) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_61_15 : sixRowB afterFourCutOK 18 7 61 15 (rowHead 61) (rowSuffix 61) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_61_16 : sixRowB afterFourCutOK 18 7 61 16 (rowHead 61) (rowSuffix 61) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_61_17 : sixRowB afterFourCutOK 18 7 61 17 (rowHead 61) (rowSuffix 61) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_61_18 : sixRowB afterFourCutOK 18 7 61 18 (rowHead 61) (rowSuffix 61) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_61_19 : sixRowB afterFourCutOK 18 7 61 19 (rowHead 61) (rowSuffix 61) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_61_20 : sixRowB afterFourCutOK 18 7 61 20 (rowHead 61) (rowSuffix 61) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_61_21 : sixRowB afterFourCutOK 18 7 61 21 (rowHead 61) (rowSuffix 61) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_61_22 : sixRowB afterFourCutOK 18 7 61 22 (rowHead 61) (rowSuffix 61) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_61_23 : sixRowB afterFourCutOK 18 7 61 23 (rowHead 61) (rowSuffix 61) = true := by decide +kernel

theorem for_7_61 (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 23) :
    sixRowB afterFourCutOK (sixLower b 7 61) 7 61 b (rowHead 61) (rowSuffix 61) = true := by
  interval_cases b
  · exact sixB_7_61_1
  · exact sixB_7_61_2
  · exact sixB_7_61_3
  · exact sixB_7_61_4
  · exact sixB_7_61_5
  · exact sixB_7_61_6
  · exact sixB_7_61_7
  · exact sixB_7_61_8
  · exact sixB_7_61_9
  · exact sixB_7_61_10
  · exact sixB_7_61_11
  · exact sixB_7_61_12
  · exact sixB_7_61_13
  · exact sixB_7_61_14
  · exact sixB_7_61_15
  · exact sixB_7_61_16
  · exact sixB_7_61_17
  · exact sixB_7_61_18
  · exact sixB_7_61_19
  · exact sixB_7_61_20
  · exact sixB_7_61_21
  · exact sixB_7_61_22
  · exact sixB_7_61_23


end OMA.WeirdSix.H1

open OMA.WeirdSeven.H3
namespace OMA.WeirdSix.H1



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_67_1 : sixRowB afterFourCutOK 18 7 67 1 (rowHead 67) (rowSuffix 67) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_67_2 : sixRowB afterFourCutOK 18 7 67 2 (rowHead 67) (rowSuffix 67) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_67_3 : sixRowB afterFourCutOK 18 7 67 3 (rowHead 67) (rowSuffix 67) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_67_4 : sixRowB afterFourCutOK 18 7 67 4 (rowHead 67) (rowSuffix 67) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_67_5 : sixRowB afterFourCutOK 18 7 67 5 (rowHead 67) (rowSuffix 67) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_67_6 : sixRowB afterFourCutOK 18 7 67 6 (rowHead 67) (rowSuffix 67) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_67_7 : sixRowB afterFourCutOK 18 7 67 7 (rowHead 67) (rowSuffix 67) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_67_8 : sixRowB afterFourCutOK 18 7 67 8 (rowHead 67) (rowSuffix 67) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_67_9 : sixRowB afterFourCutOK 18 7 67 9 (rowHead 67) (rowSuffix 67) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_67_10 : sixRowB afterFourCutOK 18 7 67 10 (rowHead 67) (rowSuffix 67) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_67_11 : sixRowB afterFourCutOK 18 7 67 11 (rowHead 67) (rowSuffix 67) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_67_12 : sixRowB afterFourCutOK 18 7 67 12 (rowHead 67) (rowSuffix 67) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_67_13 : sixRowB afterFourCutOK 18 7 67 13 (rowHead 67) (rowSuffix 67) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_67_14 : sixRowB afterFourCutOK 18 7 67 14 (rowHead 67) (rowSuffix 67) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_67_15 : sixRowB afterFourCutOK 18 7 67 15 (rowHead 67) (rowSuffix 67) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_67_16 : sixRowB afterFourCutOK 18 7 67 16 (rowHead 67) (rowSuffix 67) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_67_17 : sixRowB afterFourCutOK 18 7 67 17 (rowHead 67) (rowSuffix 67) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_67_18 : sixRowB afterFourCutOK 18 7 67 18 (rowHead 67) (rowSuffix 67) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_67_19 : sixRowB afterFourCutOK 18 7 67 19 (rowHead 67) (rowSuffix 67) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_67_20 : sixRowB afterFourCutOK 18 7 67 20 (rowHead 67) (rowSuffix 67) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_67_21 : sixRowB afterFourCutOK 18 7 67 21 (rowHead 67) (rowSuffix 67) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_67_22 : sixRowB afterFourCutOK 18 7 67 22 (rowHead 67) (rowSuffix 67) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_67_23 : sixRowB afterFourCutOK 18 7 67 23 (rowHead 67) (rowSuffix 67) = true := by decide +kernel

theorem for_7_67 (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 23) :
    sixRowB afterFourCutOK (sixLower b 7 67) 7 67 b (rowHead 67) (rowSuffix 67) = true := by
  interval_cases b
  · exact sixB_7_67_1
  · exact sixB_7_67_2
  · exact sixB_7_67_3
  · exact sixB_7_67_4
  · exact sixB_7_67_5
  · exact sixB_7_67_6
  · exact sixB_7_67_7
  · exact sixB_7_67_8
  · exact sixB_7_67_9
  · exact sixB_7_67_10
  · exact sixB_7_67_11
  · exact sixB_7_67_12
  · exact sixB_7_67_13
  · exact sixB_7_67_14
  · exact sixB_7_67_15
  · exact sixB_7_67_16
  · exact sixB_7_67_17
  · exact sixB_7_67_18
  · exact sixB_7_67_19
  · exact sixB_7_67_20
  · exact sixB_7_67_21
  · exact sixB_7_67_22
  · exact sixB_7_67_23


end OMA.WeirdSix.H1

open OMA.WeirdSeven.H3
namespace OMA.WeirdSix.H1



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_71_1 : sixRowB afterFourCutOK 0 7 71 1 (rowHead 71) (rowSuffix 71) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_71_2 : sixRowB afterFourCutOK 18 7 71 2 (rowHead 71) (rowSuffix 71) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_71_3 : sixRowB afterFourCutOK 18 7 71 3 (rowHead 71) (rowSuffix 71) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_71_4 : sixRowB afterFourCutOK 18 7 71 4 (rowHead 71) (rowSuffix 71) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_71_5 : sixRowB afterFourCutOK 18 7 71 5 (rowHead 71) (rowSuffix 71) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_71_6 : sixRowB afterFourCutOK 18 7 71 6 (rowHead 71) (rowSuffix 71) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_71_7 : sixRowB afterFourCutOK 18 7 71 7 (rowHead 71) (rowSuffix 71) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_71_8 : sixRowB afterFourCutOK 18 7 71 8 (rowHead 71) (rowSuffix 71) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_71_9 : sixRowB afterFourCutOK 18 7 71 9 (rowHead 71) (rowSuffix 71) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_71_10 : sixRowB afterFourCutOK 18 7 71 10 (rowHead 71) (rowSuffix 71) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_71_11 : sixRowB afterFourCutOK 18 7 71 11 (rowHead 71) (rowSuffix 71) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_71_12 : sixRowB afterFourCutOK 18 7 71 12 (rowHead 71) (rowSuffix 71) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_71_13 : sixRowB afterFourCutOK 18 7 71 13 (rowHead 71) (rowSuffix 71) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_71_14 : sixRowB afterFourCutOK 18 7 71 14 (rowHead 71) (rowSuffix 71) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_71_15 : sixRowB afterFourCutOK 18 7 71 15 (rowHead 71) (rowSuffix 71) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_71_16 : sixRowB afterFourCutOK 18 7 71 16 (rowHead 71) (rowSuffix 71) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_71_17 : sixRowB afterFourCutOK 18 7 71 17 (rowHead 71) (rowSuffix 71) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_71_18 : sixRowB afterFourCutOK 18 7 71 18 (rowHead 71) (rowSuffix 71) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_71_19 : sixRowB afterFourCutOK 18 7 71 19 (rowHead 71) (rowSuffix 71) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_71_20 : sixRowB afterFourCutOK 18 7 71 20 (rowHead 71) (rowSuffix 71) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_71_21 : sixRowB afterFourCutOK 18 7 71 21 (rowHead 71) (rowSuffix 71) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_71_22 : sixRowB afterFourCutOK 18 7 71 22 (rowHead 71) (rowSuffix 71) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_71_23 : sixRowB afterFourCutOK 18 7 71 23 (rowHead 71) (rowSuffix 71) = true := by decide +kernel

theorem for_7_71 (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 23) :
    sixRowB afterFourCutOK (sixLower b 7 71) 7 71 b (rowHead 71) (rowSuffix 71) = true := by
  interval_cases b
  · exact sixB_7_71_1
  · exact sixB_7_71_2
  · exact sixB_7_71_3
  · exact sixB_7_71_4
  · exact sixB_7_71_5
  · exact sixB_7_71_6
  · exact sixB_7_71_7
  · exact sixB_7_71_8
  · exact sixB_7_71_9
  · exact sixB_7_71_10
  · exact sixB_7_71_11
  · exact sixB_7_71_12
  · exact sixB_7_71_13
  · exact sixB_7_71_14
  · exact sixB_7_71_15
  · exact sixB_7_71_16
  · exact sixB_7_71_17
  · exact sixB_7_71_18
  · exact sixB_7_71_19
  · exact sixB_7_71_20
  · exact sixB_7_71_21
  · exact sixB_7_71_22
  · exact sixB_7_71_23


end OMA.WeirdSix.H1

open OMA.WeirdSeven.H3
namespace OMA.WeirdSix.H1



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_73_1 : sixRowB afterFourCutOK 0 7 73 1 (rowHead 73) (rowSuffix 73) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_73_2 : sixRowB afterFourCutOK 18 7 73 2 (rowHead 73) (rowSuffix 73) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_73_3 : sixRowB afterFourCutOK 18 7 73 3 (rowHead 73) (rowSuffix 73) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_73_4 : sixRowB afterFourCutOK 18 7 73 4 (rowHead 73) (rowSuffix 73) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_73_5 : sixRowB afterFourCutOK 18 7 73 5 (rowHead 73) (rowSuffix 73) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_73_6 : sixRowB afterFourCutOK 18 7 73 6 (rowHead 73) (rowSuffix 73) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_73_7 : sixRowB afterFourCutOK 18 7 73 7 (rowHead 73) (rowSuffix 73) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_73_8 : sixRowB afterFourCutOK 18 7 73 8 (rowHead 73) (rowSuffix 73) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_73_9 : sixRowB afterFourCutOK 18 7 73 9 (rowHead 73) (rowSuffix 73) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_73_10 : sixRowB afterFourCutOK 18 7 73 10 (rowHead 73) (rowSuffix 73) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_73_11 : sixRowB afterFourCutOK 18 7 73 11 (rowHead 73) (rowSuffix 73) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_73_12 : sixRowB afterFourCutOK 18 7 73 12 (rowHead 73) (rowSuffix 73) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_73_13 : sixRowB afterFourCutOK 18 7 73 13 (rowHead 73) (rowSuffix 73) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_73_14 : sixRowB afterFourCutOK 18 7 73 14 (rowHead 73) (rowSuffix 73) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_73_15 : sixRowB afterFourCutOK 18 7 73 15 (rowHead 73) (rowSuffix 73) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_73_16 : sixRowB afterFourCutOK 18 7 73 16 (rowHead 73) (rowSuffix 73) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_73_17 : sixRowB afterFourCutOK 18 7 73 17 (rowHead 73) (rowSuffix 73) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_73_18 : sixRowB afterFourCutOK 18 7 73 18 (rowHead 73) (rowSuffix 73) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_73_19 : sixRowB afterFourCutOK 18 7 73 19 (rowHead 73) (rowSuffix 73) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_73_20 : sixRowB afterFourCutOK 18 7 73 20 (rowHead 73) (rowSuffix 73) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_73_21 : sixRowB afterFourCutOK 18 7 73 21 (rowHead 73) (rowSuffix 73) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_73_22 : sixRowB afterFourCutOK 18 7 73 22 (rowHead 73) (rowSuffix 73) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_73_23 : sixRowB afterFourCutOK 18 7 73 23 (rowHead 73) (rowSuffix 73) = true := by decide +kernel

theorem for_7_73 (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 23) :
    sixRowB afterFourCutOK (sixLower b 7 73) 7 73 b (rowHead 73) (rowSuffix 73) = true := by
  interval_cases b
  · exact sixB_7_73_1
  · exact sixB_7_73_2
  · exact sixB_7_73_3
  · exact sixB_7_73_4
  · exact sixB_7_73_5
  · exact sixB_7_73_6
  · exact sixB_7_73_7
  · exact sixB_7_73_8
  · exact sixB_7_73_9
  · exact sixB_7_73_10
  · exact sixB_7_73_11
  · exact sixB_7_73_12
  · exact sixB_7_73_13
  · exact sixB_7_73_14
  · exact sixB_7_73_15
  · exact sixB_7_73_16
  · exact sixB_7_73_17
  · exact sixB_7_73_18
  · exact sixB_7_73_19
  · exact sixB_7_73_20
  · exact sixB_7_73_21
  · exact sixB_7_73_22
  · exact sixB_7_73_23


end OMA.WeirdSix.H1

open OMA.WeirdSeven.H3
namespace OMA.WeirdSix.H1



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_79_1 : sixRowB afterFourCutOK 0 7 79 1 (rowHead 79) (rowSuffix 79) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_79_2 : sixRowB afterFourCutOK 18 7 79 2 (rowHead 79) (rowSuffix 79) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_79_3 : sixRowB afterFourCutOK 18 7 79 3 (rowHead 79) (rowSuffix 79) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_79_4 : sixRowB afterFourCutOK 18 7 79 4 (rowHead 79) (rowSuffix 79) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_79_5 : sixRowB afterFourCutOK 18 7 79 5 (rowHead 79) (rowSuffix 79) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_79_6 : sixRowB afterFourCutOK 18 7 79 6 (rowHead 79) (rowSuffix 79) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_79_7 : sixRowB afterFourCutOK 18 7 79 7 (rowHead 79) (rowSuffix 79) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_79_8 : sixRowB afterFourCutOK 18 7 79 8 (rowHead 79) (rowSuffix 79) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_79_9 : sixRowB afterFourCutOK 18 7 79 9 (rowHead 79) (rowSuffix 79) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_79_10 : sixRowB afterFourCutOK 18 7 79 10 (rowHead 79) (rowSuffix 79) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_79_11 : sixRowB afterFourCutOK 18 7 79 11 (rowHead 79) (rowSuffix 79) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_79_12 : sixRowB afterFourCutOK 18 7 79 12 (rowHead 79) (rowSuffix 79) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_79_13 : sixRowB afterFourCutOK 18 7 79 13 (rowHead 79) (rowSuffix 79) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_79_14 : sixRowB afterFourCutOK 18 7 79 14 (rowHead 79) (rowSuffix 79) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_79_15 : sixRowB afterFourCutOK 18 7 79 15 (rowHead 79) (rowSuffix 79) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_79_16 : sixRowB afterFourCutOK 18 7 79 16 (rowHead 79) (rowSuffix 79) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_79_17 : sixRowB afterFourCutOK 18 7 79 17 (rowHead 79) (rowSuffix 79) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_79_18 : sixRowB afterFourCutOK 18 7 79 18 (rowHead 79) (rowSuffix 79) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_79_19 : sixRowB afterFourCutOK 18 7 79 19 (rowHead 79) (rowSuffix 79) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_79_20 : sixRowB afterFourCutOK 18 7 79 20 (rowHead 79) (rowSuffix 79) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_79_21 : sixRowB afterFourCutOK 18 7 79 21 (rowHead 79) (rowSuffix 79) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_79_22 : sixRowB afterFourCutOK 18 7 79 22 (rowHead 79) (rowSuffix 79) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_79_23 : sixRowB afterFourCutOK 18 7 79 23 (rowHead 79) (rowSuffix 79) = true := by decide +kernel

theorem for_7_79 (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 23) :
    sixRowB afterFourCutOK (sixLower b 7 79) 7 79 b (rowHead 79) (rowSuffix 79) = true := by
  interval_cases b
  · exact sixB_7_79_1
  · exact sixB_7_79_2
  · exact sixB_7_79_3
  · exact sixB_7_79_4
  · exact sixB_7_79_5
  · exact sixB_7_79_6
  · exact sixB_7_79_7
  · exact sixB_7_79_8
  · exact sixB_7_79_9
  · exact sixB_7_79_10
  · exact sixB_7_79_11
  · exact sixB_7_79_12
  · exact sixB_7_79_13
  · exact sixB_7_79_14
  · exact sixB_7_79_15
  · exact sixB_7_79_16
  · exact sixB_7_79_17
  · exact sixB_7_79_18
  · exact sixB_7_79_19
  · exact sixB_7_79_20
  · exact sixB_7_79_21
  · exact sixB_7_79_22
  · exact sixB_7_79_23


end OMA.WeirdSix.H1

open OMA.WeirdSeven.H3
namespace OMA.WeirdSix.H1



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_83_1 : sixRowB afterFourCutOK 0 7 83 1 (rowHead 83) (rowSuffix 83) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_83_2 : sixRowB afterFourCutOK 18 7 83 2 (rowHead 83) (rowSuffix 83) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_83_3 : sixRowB afterFourCutOK 18 7 83 3 (rowHead 83) (rowSuffix 83) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_83_4 : sixRowB afterFourCutOK 18 7 83 4 (rowHead 83) (rowSuffix 83) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_83_5 : sixRowB afterFourCutOK 18 7 83 5 (rowHead 83) (rowSuffix 83) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_83_6 : sixRowB afterFourCutOK 18 7 83 6 (rowHead 83) (rowSuffix 83) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_83_7 : sixRowB afterFourCutOK 18 7 83 7 (rowHead 83) (rowSuffix 83) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_83_8 : sixRowB afterFourCutOK 18 7 83 8 (rowHead 83) (rowSuffix 83) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_83_9 : sixRowB afterFourCutOK 18 7 83 9 (rowHead 83) (rowSuffix 83) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_83_10 : sixRowB afterFourCutOK 18 7 83 10 (rowHead 83) (rowSuffix 83) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_83_11 : sixRowB afterFourCutOK 18 7 83 11 (rowHead 83) (rowSuffix 83) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_83_12 : sixRowB afterFourCutOK 18 7 83 12 (rowHead 83) (rowSuffix 83) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_83_13 : sixRowB afterFourCutOK 18 7 83 13 (rowHead 83) (rowSuffix 83) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_83_14 : sixRowB afterFourCutOK 18 7 83 14 (rowHead 83) (rowSuffix 83) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_83_15 : sixRowB afterFourCutOK 18 7 83 15 (rowHead 83) (rowSuffix 83) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_83_16 : sixRowB afterFourCutOK 18 7 83 16 (rowHead 83) (rowSuffix 83) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_83_17 : sixRowB afterFourCutOK 18 7 83 17 (rowHead 83) (rowSuffix 83) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_83_18 : sixRowB afterFourCutOK 18 7 83 18 (rowHead 83) (rowSuffix 83) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_83_19 : sixRowB afterFourCutOK 18 7 83 19 (rowHead 83) (rowSuffix 83) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_83_20 : sixRowB afterFourCutOK 18 7 83 20 (rowHead 83) (rowSuffix 83) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_83_21 : sixRowB afterFourCutOK 18 7 83 21 (rowHead 83) (rowSuffix 83) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_83_22 : sixRowB afterFourCutOK 18 7 83 22 (rowHead 83) (rowSuffix 83) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_83_23 : sixRowB afterFourCutOK 18 7 83 23 (rowHead 83) (rowSuffix 83) = true := by decide +kernel

theorem for_7_83 (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 23) :
    sixRowB afterFourCutOK (sixLower b 7 83) 7 83 b (rowHead 83) (rowSuffix 83) = true := by
  interval_cases b
  · exact sixB_7_83_1
  · exact sixB_7_83_2
  · exact sixB_7_83_3
  · exact sixB_7_83_4
  · exact sixB_7_83_5
  · exact sixB_7_83_6
  · exact sixB_7_83_7
  · exact sixB_7_83_8
  · exact sixB_7_83_9
  · exact sixB_7_83_10
  · exact sixB_7_83_11
  · exact sixB_7_83_12
  · exact sixB_7_83_13
  · exact sixB_7_83_14
  · exact sixB_7_83_15
  · exact sixB_7_83_16
  · exact sixB_7_83_17
  · exact sixB_7_83_18
  · exact sixB_7_83_19
  · exact sixB_7_83_20
  · exact sixB_7_83_21
  · exact sixB_7_83_22
  · exact sixB_7_83_23


end OMA.WeirdSix.H1

open OMA.WeirdSeven.H3
namespace OMA.WeirdSix.H1



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_89_1 : sixRowB afterFourCutOK 0 7 89 1 (rowHead 89) (rowSuffix 89) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_89_2 : sixRowB afterFourCutOK 18 7 89 2 (rowHead 89) (rowSuffix 89) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_89_3 : sixRowB afterFourCutOK 18 7 89 3 (rowHead 89) (rowSuffix 89) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_89_4 : sixRowB afterFourCutOK 18 7 89 4 (rowHead 89) (rowSuffix 89) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_89_5 : sixRowB afterFourCutOK 18 7 89 5 (rowHead 89) (rowSuffix 89) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_89_6 : sixRowB afterFourCutOK 18 7 89 6 (rowHead 89) (rowSuffix 89) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_89_7 : sixRowB afterFourCutOK 18 7 89 7 (rowHead 89) (rowSuffix 89) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_89_8 : sixRowB afterFourCutOK 18 7 89 8 (rowHead 89) (rowSuffix 89) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_89_9 : sixRowB afterFourCutOK 18 7 89 9 (rowHead 89) (rowSuffix 89) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_89_10 : sixRowB afterFourCutOK 18 7 89 10 (rowHead 89) (rowSuffix 89) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_89_11 : sixRowB afterFourCutOK 18 7 89 11 (rowHead 89) (rowSuffix 89) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_89_12 : sixRowB afterFourCutOK 18 7 89 12 (rowHead 89) (rowSuffix 89) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_89_13 : sixRowB afterFourCutOK 18 7 89 13 (rowHead 89) (rowSuffix 89) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_89_14 : sixRowB afterFourCutOK 18 7 89 14 (rowHead 89) (rowSuffix 89) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_89_15 : sixRowB afterFourCutOK 18 7 89 15 (rowHead 89) (rowSuffix 89) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_89_16 : sixRowB afterFourCutOK 18 7 89 16 (rowHead 89) (rowSuffix 89) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_89_17 : sixRowB afterFourCutOK 18 7 89 17 (rowHead 89) (rowSuffix 89) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_89_18 : sixRowB afterFourCutOK 18 7 89 18 (rowHead 89) (rowSuffix 89) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_89_19 : sixRowB afterFourCutOK 18 7 89 19 (rowHead 89) (rowSuffix 89) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_89_20 : sixRowB afterFourCutOK 18 7 89 20 (rowHead 89) (rowSuffix 89) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_89_21 : sixRowB afterFourCutOK 18 7 89 21 (rowHead 89) (rowSuffix 89) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_89_22 : sixRowB afterFourCutOK 18 7 89 22 (rowHead 89) (rowSuffix 89) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_89_23 : sixRowB afterFourCutOK 18 7 89 23 (rowHead 89) (rowSuffix 89) = true := by decide +kernel

theorem for_7_89 (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 23) :
    sixRowB afterFourCutOK (sixLower b 7 89) 7 89 b (rowHead 89) (rowSuffix 89) = true := by
  interval_cases b
  · exact sixB_7_89_1
  · exact sixB_7_89_2
  · exact sixB_7_89_3
  · exact sixB_7_89_4
  · exact sixB_7_89_5
  · exact sixB_7_89_6
  · exact sixB_7_89_7
  · exact sixB_7_89_8
  · exact sixB_7_89_9
  · exact sixB_7_89_10
  · exact sixB_7_89_11
  · exact sixB_7_89_12
  · exact sixB_7_89_13
  · exact sixB_7_89_14
  · exact sixB_7_89_15
  · exact sixB_7_89_16
  · exact sixB_7_89_17
  · exact sixB_7_89_18
  · exact sixB_7_89_19
  · exact sixB_7_89_20
  · exact sixB_7_89_21
  · exact sixB_7_89_22
  · exact sixB_7_89_23


end OMA.WeirdSix.H1

open OMA.WeirdSeven.H3
namespace OMA.WeirdSix.H1



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_97_1 : sixRowB afterFourCutOK 0 7 97 1 (rowHead 97) (rowSuffix 97) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_97_2 : sixRowB afterFourCutOK 18 7 97 2 (rowHead 97) (rowSuffix 97) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_97_3 : sixRowB afterFourCutOK 18 7 97 3 (rowHead 97) (rowSuffix 97) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_97_4 : sixRowB afterFourCutOK 18 7 97 4 (rowHead 97) (rowSuffix 97) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_97_5 : sixRowB afterFourCutOK 18 7 97 5 (rowHead 97) (rowSuffix 97) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_97_6 : sixRowB afterFourCutOK 18 7 97 6 (rowHead 97) (rowSuffix 97) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_97_7 : sixRowB afterFourCutOK 18 7 97 7 (rowHead 97) (rowSuffix 97) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_97_8 : sixRowB afterFourCutOK 18 7 97 8 (rowHead 97) (rowSuffix 97) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_97_9 : sixRowB afterFourCutOK 18 7 97 9 (rowHead 97) (rowSuffix 97) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_97_10 : sixRowB afterFourCutOK 18 7 97 10 (rowHead 97) (rowSuffix 97) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_97_11 : sixRowB afterFourCutOK 18 7 97 11 (rowHead 97) (rowSuffix 97) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_97_12 : sixRowB afterFourCutOK 18 7 97 12 (rowHead 97) (rowSuffix 97) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_97_13 : sixRowB afterFourCutOK 18 7 97 13 (rowHead 97) (rowSuffix 97) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_97_14 : sixRowB afterFourCutOK 18 7 97 14 (rowHead 97) (rowSuffix 97) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_97_15 : sixRowB afterFourCutOK 18 7 97 15 (rowHead 97) (rowSuffix 97) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_97_16 : sixRowB afterFourCutOK 18 7 97 16 (rowHead 97) (rowSuffix 97) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_97_17 : sixRowB afterFourCutOK 18 7 97 17 (rowHead 97) (rowSuffix 97) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_97_18 : sixRowB afterFourCutOK 18 7 97 18 (rowHead 97) (rowSuffix 97) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_97_19 : sixRowB afterFourCutOK 18 7 97 19 (rowHead 97) (rowSuffix 97) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_97_20 : sixRowB afterFourCutOK 18 7 97 20 (rowHead 97) (rowSuffix 97) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_97_21 : sixRowB afterFourCutOK 18 7 97 21 (rowHead 97) (rowSuffix 97) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_97_22 : sixRowB afterFourCutOK 18 7 97 22 (rowHead 97) (rowSuffix 97) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_97_23 : sixRowB afterFourCutOK 18 7 97 23 (rowHead 97) (rowSuffix 97) = true := by decide +kernel

theorem for_7_97 (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 23) :
    sixRowB afterFourCutOK (sixLower b 7 97) 7 97 b (rowHead 97) (rowSuffix 97) = true := by
  interval_cases b
  · exact sixB_7_97_1
  · exact sixB_7_97_2
  · exact sixB_7_97_3
  · exact sixB_7_97_4
  · exact sixB_7_97_5
  · exact sixB_7_97_6
  · exact sixB_7_97_7
  · exact sixB_7_97_8
  · exact sixB_7_97_9
  · exact sixB_7_97_10
  · exact sixB_7_97_11
  · exact sixB_7_97_12
  · exact sixB_7_97_13
  · exact sixB_7_97_14
  · exact sixB_7_97_15
  · exact sixB_7_97_16
  · exact sixB_7_97_17
  · exact sixB_7_97_18
  · exact sixB_7_97_19
  · exact sixB_7_97_20
  · exact sixB_7_97_21
  · exact sixB_7_97_22
  · exact sixB_7_97_23


end OMA.WeirdSix.H1

open OMA.WeirdSeven.H3
namespace OMA.WeirdSix.H1



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_101_1 : sixRowB afterFourCutOK 0 7 101 1 (rowHead 101) (rowSuffix 101) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_101_2 : sixRowB afterFourCutOK 18 7 101 2 (rowHead 101) (rowSuffix 101) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_101_3 : sixRowB afterFourCutOK 18 7 101 3 (rowHead 101) (rowSuffix 101) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_101_4 : sixRowB afterFourCutOK 18 7 101 4 (rowHead 101) (rowSuffix 101) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_101_5 : sixRowB afterFourCutOK 18 7 101 5 (rowHead 101) (rowSuffix 101) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_101_6 : sixRowB afterFourCutOK 18 7 101 6 (rowHead 101) (rowSuffix 101) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_101_7 : sixRowB afterFourCutOK 18 7 101 7 (rowHead 101) (rowSuffix 101) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_101_8 : sixRowB afterFourCutOK 18 7 101 8 (rowHead 101) (rowSuffix 101) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_101_9 : sixRowB afterFourCutOK 18 7 101 9 (rowHead 101) (rowSuffix 101) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_101_10 : sixRowB afterFourCutOK 18 7 101 10 (rowHead 101) (rowSuffix 101) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_101_11 : sixRowB afterFourCutOK 18 7 101 11 (rowHead 101) (rowSuffix 101) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_101_12 : sixRowB afterFourCutOK 18 7 101 12 (rowHead 101) (rowSuffix 101) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_101_13 : sixRowB afterFourCutOK 18 7 101 13 (rowHead 101) (rowSuffix 101) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_101_14 : sixRowB afterFourCutOK 18 7 101 14 (rowHead 101) (rowSuffix 101) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_101_15 : sixRowB afterFourCutOK 18 7 101 15 (rowHead 101) (rowSuffix 101) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_101_16 : sixRowB afterFourCutOK 18 7 101 16 (rowHead 101) (rowSuffix 101) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_101_17 : sixRowB afterFourCutOK 18 7 101 17 (rowHead 101) (rowSuffix 101) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_101_18 : sixRowB afterFourCutOK 18 7 101 18 (rowHead 101) (rowSuffix 101) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_101_19 : sixRowB afterFourCutOK 18 7 101 19 (rowHead 101) (rowSuffix 101) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_101_20 : sixRowB afterFourCutOK 18 7 101 20 (rowHead 101) (rowSuffix 101) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_101_21 : sixRowB afterFourCutOK 18 7 101 21 (rowHead 101) (rowSuffix 101) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_101_22 : sixRowB afterFourCutOK 18 7 101 22 (rowHead 101) (rowSuffix 101) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_101_23 : sixRowB afterFourCutOK 18 7 101 23 (rowHead 101) (rowSuffix 101) = true := by decide +kernel

theorem for_7_101 (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 23) :
    sixRowB afterFourCutOK (sixLower b 7 101) 7 101 b (rowHead 101) (rowSuffix 101) = true := by
  interval_cases b
  · exact sixB_7_101_1
  · exact sixB_7_101_2
  · exact sixB_7_101_3
  · exact sixB_7_101_4
  · exact sixB_7_101_5
  · exact sixB_7_101_6
  · exact sixB_7_101_7
  · exact sixB_7_101_8
  · exact sixB_7_101_9
  · exact sixB_7_101_10
  · exact sixB_7_101_11
  · exact sixB_7_101_12
  · exact sixB_7_101_13
  · exact sixB_7_101_14
  · exact sixB_7_101_15
  · exact sixB_7_101_16
  · exact sixB_7_101_17
  · exact sixB_7_101_18
  · exact sixB_7_101_19
  · exact sixB_7_101_20
  · exact sixB_7_101_21
  · exact sixB_7_101_22
  · exact sixB_7_101_23


end OMA.WeirdSix.H1

open OMA.WeirdSeven.H3
namespace OMA.WeirdSix.H1



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_103_1 : sixRowB afterFourCutOK 0 7 103 1 (rowHead 103) (rowSuffix 103) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_103_2 : sixRowB afterFourCutOK 18 7 103 2 (rowHead 103) (rowSuffix 103) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_103_3 : sixRowB afterFourCutOK 18 7 103 3 (rowHead 103) (rowSuffix 103) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_103_4 : sixRowB afterFourCutOK 18 7 103 4 (rowHead 103) (rowSuffix 103) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_103_5 : sixRowB afterFourCutOK 18 7 103 5 (rowHead 103) (rowSuffix 103) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_103_6 : sixRowB afterFourCutOK 18 7 103 6 (rowHead 103) (rowSuffix 103) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_103_7 : sixRowB afterFourCutOK 18 7 103 7 (rowHead 103) (rowSuffix 103) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_103_8 : sixRowB afterFourCutOK 18 7 103 8 (rowHead 103) (rowSuffix 103) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_103_9 : sixRowB afterFourCutOK 18 7 103 9 (rowHead 103) (rowSuffix 103) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_103_10 : sixRowB afterFourCutOK 18 7 103 10 (rowHead 103) (rowSuffix 103) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_103_11 : sixRowB afterFourCutOK 18 7 103 11 (rowHead 103) (rowSuffix 103) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_103_12 : sixRowB afterFourCutOK 18 7 103 12 (rowHead 103) (rowSuffix 103) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_103_13 : sixRowB afterFourCutOK 18 7 103 13 (rowHead 103) (rowSuffix 103) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_103_14 : sixRowB afterFourCutOK 18 7 103 14 (rowHead 103) (rowSuffix 103) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_103_15 : sixRowB afterFourCutOK 18 7 103 15 (rowHead 103) (rowSuffix 103) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_103_16 : sixRowB afterFourCutOK 18 7 103 16 (rowHead 103) (rowSuffix 103) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_103_17 : sixRowB afterFourCutOK 18 7 103 17 (rowHead 103) (rowSuffix 103) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_103_18 : sixRowB afterFourCutOK 18 7 103 18 (rowHead 103) (rowSuffix 103) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_103_19 : sixRowB afterFourCutOK 18 7 103 19 (rowHead 103) (rowSuffix 103) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_103_20 : sixRowB afterFourCutOK 18 7 103 20 (rowHead 103) (rowSuffix 103) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_103_21 : sixRowB afterFourCutOK 18 7 103 21 (rowHead 103) (rowSuffix 103) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_103_22 : sixRowB afterFourCutOK 18 7 103 22 (rowHead 103) (rowSuffix 103) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_7_103_23 : sixRowB afterFourCutOK 18 7 103 23 (rowHead 103) (rowSuffix 103) = true := by decide +kernel

theorem for_7_103 (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 23) :
    sixRowB afterFourCutOK (sixLower b 7 103) 7 103 b (rowHead 103) (rowSuffix 103) = true := by
  interval_cases b
  · exact sixB_7_103_1
  · exact sixB_7_103_2
  · exact sixB_7_103_3
  · exact sixB_7_103_4
  · exact sixB_7_103_5
  · exact sixB_7_103_6
  · exact sixB_7_103_7
  · exact sixB_7_103_8
  · exact sixB_7_103_9
  · exact sixB_7_103_10
  · exact sixB_7_103_11
  · exact sixB_7_103_12
  · exact sixB_7_103_13
  · exact sixB_7_103_14
  · exact sixB_7_103_15
  · exact sixB_7_103_16
  · exact sixB_7_103_17
  · exact sixB_7_103_18
  · exact sixB_7_103_19
  · exact sixB_7_103_20
  · exact sixB_7_103_21
  · exact sixB_7_103_22
  · exact sixB_7_103_23


end OMA.WeirdSix.H1

open OMA.WeirdSeven.H3
namespace OMA.WeirdSix.H1



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_13_1 : sixRowB afterFourCutOK 11 11 13 1 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_13_2_1 : oneCaseC afterFourCutOK 11 11 13 2 1 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_13_2_2 : oneCaseC afterFourCutOK 11 11 13 2 2 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_13_2_3 : oneCaseC afterFourCutOK 11 11 13 2 3 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_13_2_4 : oneCaseC afterFourCutOK 11 11 13 2 4 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_13_2_5 : oneCaseC afterFourCutOK 11 11 13 2 5 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_13_2_6 : oneCaseC afterFourCutOK 11 11 13 2 6 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_13_2_7 : oneCaseC afterFourCutOK 11 11 13 2 7 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_13_2_8 : oneCaseC afterFourCutOK 11 11 13 2 8 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_13_2_10 : oneCaseC afterFourCutOK 11 11 13 2 10 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_13_2 : sixRowB afterFourCutOK 11 11 13 2 (rowHead 13) (rowSuffix 13) = true := by
  apply sixBViaCs
  simp only [sixC_11_13_2_1, sixC_11_13_2_2, sixC_11_13_2_3, sixC_11_13_2_4, sixC_11_13_2_5, sixC_11_13_2_6, sixC_11_13_2_7, sixC_11_13_2_8, sixC_11_13_2_10, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_13_3 : sixRowB afterFourCutOK 11 11 13 3 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_13_4 : sixRowB afterFourCutOK 11 11 13 4 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_13_5_1 : oneCaseC afterFourCutOK 11 11 13 5 1 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_13_5_2 : oneCaseC afterFourCutOK 11 11 13 5 2 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_13_5_3 : oneCaseC afterFourCutOK 11 11 13 5 3 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_13_5_5 : oneCaseC afterFourCutOK 11 11 13 5 5 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_13_5_6 : oneCaseC afterFourCutOK 11 11 13 5 6 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_13_5_7 : oneCaseC afterFourCutOK 11 11 13 5 7 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_13_5_8 : oneCaseC afterFourCutOK 11 11 13 5 8 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_13_5_10 : oneCaseC afterFourCutOK 11 11 13 5 10 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_13_5 : sixRowB afterFourCutOK 11 11 13 5 (rowHead 13) (rowSuffix 13) = true := by
  apply sixBViaCs
  simp only [sixC_11_13_5_1, sixC_11_13_5_2, sixC_11_13_5_3, sixC_11_13_5_5, sixC_11_13_5_6, sixC_11_13_5_7, sixC_11_13_5_8, sixC_11_13_5_10, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_13_6_1 : oneCaseC afterFourCutOK 11 11 13 6 1 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_13_6_2 : oneCaseC afterFourCutOK 11 11 13 6 2 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_13_6_3 : oneCaseC afterFourCutOK 11 11 13 6 3 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_13_6_4 : oneCaseC afterFourCutOK 11 11 13 6 4 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_13_6_5 : oneCaseC afterFourCutOK 11 11 13 6 5 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_13_6_6 : oneCaseC afterFourCutOK 11 11 13 6 6 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_13_6_7 : oneCaseC afterFourCutOK 11 11 13 6 7 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_13_6_8 : oneCaseC afterFourCutOK 11 11 13 6 8 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_13_6 : sixRowB afterFourCutOK 11 11 13 6 (rowHead 13) (rowSuffix 13) = true := by
  apply sixBViaCs
  simp only [sixC_11_13_6_1, sixC_11_13_6_2, sixC_11_13_6_3, sixC_11_13_6_4, sixC_11_13_6_5, sixC_11_13_6_6, sixC_11_13_6_7, sixC_11_13_6_8, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_13_7 : sixRowB afterFourCutOK 11 11 13 7 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_13_8_1 : oneCaseC afterFourCutOK 11 11 13 8 1 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_13_8_2 : oneCaseC afterFourCutOK 11 11 13 8 2 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_13_8_3 : oneCaseC afterFourCutOK 11 11 13 8 3 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_13_8_4 : oneCaseC afterFourCutOK 11 11 13 8 4 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_13_8_5 : oneCaseC afterFourCutOK 11 11 13 8 5 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_13_8_6 : oneCaseC afterFourCutOK 11 11 13 8 6 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_13_8_7 : oneCaseC afterFourCutOK 11 11 13 8 7 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_13_8_8 : oneCaseC afterFourCutOK 11 11 13 8 8 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_13_8 : sixRowB afterFourCutOK 11 11 13 8 (rowHead 13) (rowSuffix 13) = true := by
  apply sixBViaCs
  simp only [sixC_11_13_8_1, sixC_11_13_8_2, sixC_11_13_8_3, sixC_11_13_8_4, sixC_11_13_8_5, sixC_11_13_8_6, sixC_11_13_8_7, sixC_11_13_8_8, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_13_9 : sixRowB afterFourCutOK 11 11 13 9 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_13_10_1 : oneCaseC afterFourCutOK 11 11 13 10 1 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_13_10_2 : oneCaseC afterFourCutOK 11 11 13 10 2 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_13_10_3 : oneCaseC afterFourCutOK 11 11 13 10 3 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_13_10_4 : oneCaseC afterFourCutOK 11 11 13 10 4 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_13_10_5 : oneCaseC afterFourCutOK 11 11 13 10 5 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_13_10_6 : oneCaseC afterFourCutOK 11 11 13 10 6 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_13_10 : sixRowB afterFourCutOK 11 11 13 10 (rowHead 13) (rowSuffix 13) = true := by
  apply sixBViaCs
  simp only [sixC_11_13_10_1, sixC_11_13_10_2, sixC_11_13_10_3, sixC_11_13_10_4, sixC_11_13_10_5, sixC_11_13_10_6, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_13_11 : sixRowB afterFourCutOK 11 11 13 11 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_13_12_1 : oneCaseC afterFourCutOK 11 11 13 12 1 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_13_12_2 : oneCaseC afterFourCutOK 11 11 13 12 2 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_13_12_3 : oneCaseC afterFourCutOK 11 11 13 12 3 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_13_12_5 : oneCaseC afterFourCutOK 11 11 13 12 5 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_13_12 : sixRowB afterFourCutOK 11 11 13 12 (rowHead 13) (rowSuffix 13) = true := by
  apply sixBViaCs
  simp only [sixC_11_13_12_1, sixC_11_13_12_2, sixC_11_13_12_3, sixC_11_13_12_5, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_13_13 : sixRowB afterFourCutOK 11 11 13 13 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_13_14 : sixRowB afterFourCutOK 11 11 13 14 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_13_15 : sixRowB afterFourCutOK 11 11 13 15 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_13_16 : sixRowB afterFourCutOK 11 11 13 16 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_13_17 : sixRowB afterFourCutOK 11 11 13 17 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_13_18 : sixRowB afterFourCutOK 11 11 13 18 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_13_19 : sixRowB afterFourCutOK 11 11 13 19 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_13_20 : sixRowB afterFourCutOK 11 11 13 20 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_13_21 : sixRowB afterFourCutOK 11 11 13 21 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_13_22 : sixRowB afterFourCutOK 11 11 13 22 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_13_23 : sixRowB afterFourCutOK 11 11 13 23 (rowHead 13) (rowSuffix 13) = true := by decide +kernel

theorem for_11_13 (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 23) :
    sixRowB afterFourCutOK (sixLower b 11 13) 11 13 b (rowHead 13) (rowSuffix 13) = true := by
  interval_cases b
  · exact sixB_11_13_1
  · exact sixB_11_13_2
  · exact sixB_11_13_3
  · exact sixB_11_13_4
  · exact sixB_11_13_5
  · exact sixB_11_13_6
  · exact sixB_11_13_7
  · exact sixB_11_13_8
  · exact sixB_11_13_9
  · exact sixB_11_13_10
  · exact sixB_11_13_11
  · exact sixB_11_13_12
  · exact sixB_11_13_13
  · exact sixB_11_13_14
  · exact sixB_11_13_15
  · exact sixB_11_13_16
  · exact sixB_11_13_17
  · exact sixB_11_13_18
  · exact sixB_11_13_19
  · exact sixB_11_13_20
  · exact sixB_11_13_21
  · exact sixB_11_13_22
  · exact sixB_11_13_23


end OMA.WeirdSix.H1

open OMA.WeirdSeven.H3
namespace OMA.WeirdSix.H1



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_17_1 : sixRowB afterFourCutOK 14 11 17 1 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_17_2_1 : oneCaseC afterFourCutOK 14 11 17 2 1 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_17_2_2 : oneCaseC afterFourCutOK 14 11 17 2 2 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_17_2_3 : oneCaseC afterFourCutOK 14 11 17 2 3 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_17_2 : sixRowB afterFourCutOK 14 11 17 2 (rowHead 17) (rowSuffix 17) = true := by
  apply sixBViaCs
  simp only [sixC_11_17_2_1, sixC_11_17_2_2, sixC_11_17_2_3, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_17_3_1 : oneCaseC afterFourCutOK 14 11 17 3 1 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_17_3_2 : oneCaseC afterFourCutOK 14 11 17 3 2 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_17_3_3 : oneCaseC afterFourCutOK 14 11 17 3 3 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_17_3_5 : oneCaseC afterFourCutOK 14 11 17 3 5 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_17_3_6 : oneCaseC afterFourCutOK 14 11 17 3 6 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_17_3_7 : oneCaseC afterFourCutOK 14 11 17 3 7 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_17_3 : sixRowB afterFourCutOK 14 11 17 3 (rowHead 17) (rowSuffix 17) = true := by
  apply sixBViaCs
  simp only [sixC_11_17_3_1, sixC_11_17_3_2, sixC_11_17_3_3, sixC_11_17_3_5, sixC_11_17_3_6, sixC_11_17_3_7, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_17_4 : sixRowB afterFourCutOK 14 11 17 4 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_17_5_1 : oneCaseC afterFourCutOK 14 11 17 5 1 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_17_5_2 : oneCaseC afterFourCutOK 14 11 17 5 2 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_17_5_3 : oneCaseC afterFourCutOK 14 11 17 5 3 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_17_5_5 : oneCaseC afterFourCutOK 14 11 17 5 5 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_17_5_6 : oneCaseC afterFourCutOK 14 11 17 5 6 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_17_5 : sixRowB afterFourCutOK 14 11 17 5 (rowHead 17) (rowSuffix 17) = true := by
  apply sixBViaCs
  simp only [sixC_11_17_5_1, sixC_11_17_5_2, sixC_11_17_5_3, sixC_11_17_5_5, sixC_11_17_5_6, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_17_6_1 : oneCaseC afterFourCutOK 14 11 17 6 1 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_17_6_2 : oneCaseC afterFourCutOK 14 11 17 6 2 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_17_6_3 : oneCaseC afterFourCutOK 14 11 17 6 3 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixC_11_17_6_5 : oneCaseC afterFourCutOK 14 11 17 6 5 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_17_6 : sixRowB afterFourCutOK 14 11 17 6 (rowHead 17) (rowSuffix 17) = true := by
  apply sixBViaCs
  simp only [sixC_11_17_6_1, sixC_11_17_6_2, sixC_11_17_6_3, sixC_11_17_6_5, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_17_7 : sixRowB afterFourCutOK 14 11 17 7 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_17_8 : sixRowB afterFourCutOK 14 11 17 8 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_17_9 : sixRowB afterFourCutOK 14 11 17 9 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_17_10 : sixRowB afterFourCutOK 14 11 17 10 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_17_11 : sixRowB afterFourCutOK 14 11 17 11 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_17_12 : sixRowB afterFourCutOK 14 11 17 12 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_17_13 : sixRowB afterFourCutOK 14 11 17 13 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_17_14 : sixRowB afterFourCutOK 14 11 17 14 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_17_15 : sixRowB afterFourCutOK 14 11 17 15 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_17_16 : sixRowB afterFourCutOK 14 11 17 16 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_17_17 : sixRowB afterFourCutOK 14 11 17 17 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_17_18 : sixRowB afterFourCutOK 14 11 17 18 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_17_19 : sixRowB afterFourCutOK 14 11 17 19 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_17_20 : sixRowB afterFourCutOK 14 11 17 20 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_17_21 : sixRowB afterFourCutOK 14 11 17 21 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_17_22 : sixRowB afterFourCutOK 14 11 17 22 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_17_23 : sixRowB afterFourCutOK 14 11 17 23 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

theorem for_11_17 (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 23) :
    sixRowB afterFourCutOK (sixLower b 11 17) 11 17 b (rowHead 17) (rowSuffix 17) = true := by
  interval_cases b
  · exact sixB_11_17_1
  · exact sixB_11_17_2
  · exact sixB_11_17_3
  · exact sixB_11_17_4
  · exact sixB_11_17_5
  · exact sixB_11_17_6
  · exact sixB_11_17_7
  · exact sixB_11_17_8
  · exact sixB_11_17_9
  · exact sixB_11_17_10
  · exact sixB_11_17_11
  · exact sixB_11_17_12
  · exact sixB_11_17_13
  · exact sixB_11_17_14
  · exact sixB_11_17_15
  · exact sixB_11_17_16
  · exact sixB_11_17_17
  · exact sixB_11_17_18
  · exact sixB_11_17_19
  · exact sixB_11_17_20
  · exact sixB_11_17_21
  · exact sixB_11_17_22
  · exact sixB_11_17_23


end OMA.WeirdSix.H1

open OMA.WeirdSeven.H3
namespace OMA.WeirdSix.H1



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_19_1 : sixRowB afterFourCutOK 14 11 19 1 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_19_2 : sixRowB afterFourCutOK 14 11 19 2 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_19_3 : sixRowB afterFourCutOK 14 11 19 3 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_19_4 : sixRowB afterFourCutOK 14 11 19 4 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_19_5 : sixRowB afterFourCutOK 14 11 19 5 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_19_6 : sixRowB afterFourCutOK 14 11 19 6 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_19_7 : sixRowB afterFourCutOK 14 11 19 7 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_19_8 : sixRowB afterFourCutOK 14 11 19 8 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_19_9 : sixRowB afterFourCutOK 14 11 19 9 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_19_10 : sixRowB afterFourCutOK 14 11 19 10 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_19_11 : sixRowB afterFourCutOK 14 11 19 11 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_19_12 : sixRowB afterFourCutOK 14 11 19 12 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_19_13 : sixRowB afterFourCutOK 14 11 19 13 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_19_14 : sixRowB afterFourCutOK 14 11 19 14 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_19_15 : sixRowB afterFourCutOK 14 11 19 15 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_19_16 : sixRowB afterFourCutOK 14 11 19 16 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_19_17 : sixRowB afterFourCutOK 14 11 19 17 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_19_18 : sixRowB afterFourCutOK 14 11 19 18 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_19_19 : sixRowB afterFourCutOK 14 11 19 19 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_19_20 : sixRowB afterFourCutOK 14 11 19 20 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_19_21 : sixRowB afterFourCutOK 14 11 19 21 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_19_22 : sixRowB afterFourCutOK 14 11 19 22 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_19_23 : sixRowB afterFourCutOK 14 11 19 23 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

theorem for_11_19 (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 23) :
    sixRowB afterFourCutOK (sixLower b 11 19) 11 19 b (rowHead 19) (rowSuffix 19) = true := by
  interval_cases b
  · exact sixB_11_19_1
  · exact sixB_11_19_2
  · exact sixB_11_19_3
  · exact sixB_11_19_4
  · exact sixB_11_19_5
  · exact sixB_11_19_6
  · exact sixB_11_19_7
  · exact sixB_11_19_8
  · exact sixB_11_19_9
  · exact sixB_11_19_10
  · exact sixB_11_19_11
  · exact sixB_11_19_12
  · exact sixB_11_19_13
  · exact sixB_11_19_14
  · exact sixB_11_19_15
  · exact sixB_11_19_16
  · exact sixB_11_19_17
  · exact sixB_11_19_18
  · exact sixB_11_19_19
  · exact sixB_11_19_20
  · exact sixB_11_19_21
  · exact sixB_11_19_22
  · exact sixB_11_19_23


end OMA.WeirdSix.H1

open OMA.WeirdSeven.H3
namespace OMA.WeirdSix.H1



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_23_1 : sixRowB afterFourCutOK 26 11 23 1 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_23_2 : sixRowB afterFourCutOK 23 11 23 2 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_23_3 : sixRowB afterFourCutOK 23 11 23 3 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_23_4 : sixRowB afterFourCutOK 23 11 23 4 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_23_5 : sixRowB afterFourCutOK 23 11 23 5 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_23_6 : sixRowB afterFourCutOK 23 11 23 6 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_23_7 : sixRowB afterFourCutOK 23 11 23 7 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_23_8 : sixRowB afterFourCutOK 23 11 23 8 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_23_9 : sixRowB afterFourCutOK 23 11 23 9 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_23_10 : sixRowB afterFourCutOK 23 11 23 10 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_23_11 : sixRowB afterFourCutOK 23 11 23 11 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_23_12 : sixRowB afterFourCutOK 23 11 23 12 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_23_13 : sixRowB afterFourCutOK 23 11 23 13 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_23_14 : sixRowB afterFourCutOK 23 11 23 14 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_23_15 : sixRowB afterFourCutOK 23 11 23 15 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_23_16 : sixRowB afterFourCutOK 23 11 23 16 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_23_17 : sixRowB afterFourCutOK 23 11 23 17 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_23_18 : sixRowB afterFourCutOK 23 11 23 18 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_23_19 : sixRowB afterFourCutOK 23 11 23 19 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_23_20 : sixRowB afterFourCutOK 23 11 23 20 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_23_21 : sixRowB afterFourCutOK 23 11 23 21 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_23_22 : sixRowB afterFourCutOK 23 11 23 22 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_23_23 : sixRowB afterFourCutOK 23 11 23 23 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

theorem for_11_23 (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 23) :
    sixRowB afterFourCutOK (sixLower b 11 23) 11 23 b (rowHead 23) (rowSuffix 23) = true := by
  interval_cases b
  · exact sixB_11_23_1
  · exact sixB_11_23_2
  · exact sixB_11_23_3
  · exact sixB_11_23_4
  · exact sixB_11_23_5
  · exact sixB_11_23_6
  · exact sixB_11_23_7
  · exact sixB_11_23_8
  · exact sixB_11_23_9
  · exact sixB_11_23_10
  · exact sixB_11_23_11
  · exact sixB_11_23_12
  · exact sixB_11_23_13
  · exact sixB_11_23_14
  · exact sixB_11_23_15
  · exact sixB_11_23_16
  · exact sixB_11_23_17
  · exact sixB_11_23_18
  · exact sixB_11_23_19
  · exact sixB_11_23_20
  · exact sixB_11_23_21
  · exact sixB_11_23_22
  · exact sixB_11_23_23


end OMA.WeirdSix.H1

open OMA.WeirdSeven.H3
namespace OMA.WeirdSix.H1



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_29_1 : sixRowB afterFourCutOK 29 11 29 1 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_29_2 : sixRowB afterFourCutOK 23 11 29 2 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_29_3 : sixRowB afterFourCutOK 23 11 29 3 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_29_4 : sixRowB afterFourCutOK 23 11 29 4 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_29_5 : sixRowB afterFourCutOK 23 11 29 5 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_29_6 : sixRowB afterFourCutOK 23 11 29 6 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_29_7 : sixRowB afterFourCutOK 23 11 29 7 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_29_8 : sixRowB afterFourCutOK 23 11 29 8 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_29_9 : sixRowB afterFourCutOK 23 11 29 9 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_29_10 : sixRowB afterFourCutOK 23 11 29 10 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_29_11 : sixRowB afterFourCutOK 23 11 29 11 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_29_12 : sixRowB afterFourCutOK 23 11 29 12 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_29_13 : sixRowB afterFourCutOK 23 11 29 13 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_29_14 : sixRowB afterFourCutOK 23 11 29 14 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_29_15 : sixRowB afterFourCutOK 23 11 29 15 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_29_16 : sixRowB afterFourCutOK 23 11 29 16 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_29_17 : sixRowB afterFourCutOK 23 11 29 17 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_29_18 : sixRowB afterFourCutOK 23 11 29 18 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_29_19 : sixRowB afterFourCutOK 23 11 29 19 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_29_20 : sixRowB afterFourCutOK 23 11 29 20 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_29_21 : sixRowB afterFourCutOK 23 11 29 21 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_29_22 : sixRowB afterFourCutOK 23 11 29 22 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_11_29_23 : sixRowB afterFourCutOK 23 11 29 23 (rowHead 29) (rowSuffix 29) = true := by decide +kernel

theorem for_11_29 (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 23) :
    sixRowB afterFourCutOK (sixLower b 11 29) 11 29 b (rowHead 29) (rowSuffix 29) = true := by
  interval_cases b
  · exact sixB_11_29_1
  · exact sixB_11_29_2
  · exact sixB_11_29_3
  · exact sixB_11_29_4
  · exact sixB_11_29_5
  · exact sixB_11_29_6
  · exact sixB_11_29_7
  · exact sixB_11_29_8
  · exact sixB_11_29_9
  · exact sixB_11_29_10
  · exact sixB_11_29_11
  · exact sixB_11_29_12
  · exact sixB_11_29_13
  · exact sixB_11_29_14
  · exact sixB_11_29_15
  · exact sixB_11_29_16
  · exact sixB_11_29_17
  · exact sixB_11_29_18
  · exact sixB_11_29_19
  · exact sixB_11_29_20
  · exact sixB_11_29_21
  · exact sixB_11_29_22
  · exact sixB_11_29_23


end OMA.WeirdSix.H1

open OMA.WeirdSeven.H3
namespace OMA.WeirdSix.H1



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_17_1 : sixRowB afterFourCutOK 28 13 17 1 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_17_2 : sixRowB afterFourCutOK 28 13 17 2 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_17_3 : sixRowB afterFourCutOK 28 13 17 3 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_17_4 : sixRowB afterFourCutOK 28 13 17 4 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_17_5 : sixRowB afterFourCutOK 28 13 17 5 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_17_6 : sixRowB afterFourCutOK 28 13 17 6 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_17_7 : sixRowB afterFourCutOK 28 13 17 7 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_17_8 : sixRowB afterFourCutOK 28 13 17 8 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_17_9 : sixRowB afterFourCutOK 28 13 17 9 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_17_10 : sixRowB afterFourCutOK 28 13 17 10 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_17_11 : sixRowB afterFourCutOK 28 13 17 11 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_17_12 : sixRowB afterFourCutOK 28 13 17 12 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_17_13 : sixRowB afterFourCutOK 28 13 17 13 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_17_14 : sixRowB afterFourCutOK 28 13 17 14 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_17_15 : sixRowB afterFourCutOK 28 13 17 15 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_17_16 : sixRowB afterFourCutOK 28 13 17 16 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_17_17 : sixRowB afterFourCutOK 28 13 17 17 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_17_18 : sixRowB afterFourCutOK 28 13 17 18 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_17_19 : sixRowB afterFourCutOK 28 13 17 19 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_17_20 : sixRowB afterFourCutOK 28 13 17 20 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_17_21 : sixRowB afterFourCutOK 28 13 17 21 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_17_22 : sixRowB afterFourCutOK 28 13 17 22 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_17_23 : sixRowB afterFourCutOK 28 13 17 23 (rowHead 17) (rowSuffix 17) = true := by decide +kernel

theorem for_13_17 (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 23) :
    sixRowB afterFourCutOK (sixLower b 13 17) 13 17 b (rowHead 17) (rowSuffix 17) = true := by
  interval_cases b
  · exact sixB_13_17_1
  · exact sixB_13_17_2
  · exact sixB_13_17_3
  · exact sixB_13_17_4
  · exact sixB_13_17_5
  · exact sixB_13_17_6
  · exact sixB_13_17_7
  · exact sixB_13_17_8
  · exact sixB_13_17_9
  · exact sixB_13_17_10
  · exact sixB_13_17_11
  · exact sixB_13_17_12
  · exact sixB_13_17_13
  · exact sixB_13_17_14
  · exact sixB_13_17_15
  · exact sixB_13_17_16
  · exact sixB_13_17_17
  · exact sixB_13_17_18
  · exact sixB_13_17_19
  · exact sixB_13_17_20
  · exact sixB_13_17_21
  · exact sixB_13_17_22
  · exact sixB_13_17_23


end OMA.WeirdSix.H1

open OMA.WeirdSeven.H3
namespace OMA.WeirdSix.H1



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_19_1 : sixRowB afterFourCutOK 50 13 19 1 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_19_2 : sixRowB afterFourCutOK 13 13 19 2 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_19_3 : sixRowB afterFourCutOK 13 13 19 3 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_19_4 : sixRowB afterFourCutOK 13 13 19 4 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_19_5 : sixRowB afterFourCutOK 13 13 19 5 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_19_6 : sixRowB afterFourCutOK 13 13 19 6 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_19_7 : sixRowB afterFourCutOK 13 13 19 7 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_19_8 : sixRowB afterFourCutOK 13 13 19 8 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_19_9 : sixRowB afterFourCutOK 13 13 19 9 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_19_10 : sixRowB afterFourCutOK 13 13 19 10 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_19_11 : sixRowB afterFourCutOK 13 13 19 11 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_19_12 : sixRowB afterFourCutOK 13 13 19 12 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_19_13 : sixRowB afterFourCutOK 13 13 19 13 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_19_14 : sixRowB afterFourCutOK 13 13 19 14 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_19_15 : sixRowB afterFourCutOK 13 13 19 15 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_19_16 : sixRowB afterFourCutOK 13 13 19 16 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_19_17 : sixRowB afterFourCutOK 13 13 19 17 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_19_18 : sixRowB afterFourCutOK 13 13 19 18 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_19_19 : sixRowB afterFourCutOK 13 13 19 19 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_19_20 : sixRowB afterFourCutOK 13 13 19 20 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_19_21 : sixRowB afterFourCutOK 13 13 19 21 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_19_22 : sixRowB afterFourCutOK 13 13 19 22 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_19_23 : sixRowB afterFourCutOK 13 13 19 23 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

theorem for_13_19 (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 23) :
    sixRowB afterFourCutOK (sixLower b 13 19) 13 19 b (rowHead 19) (rowSuffix 19) = true := by
  interval_cases b
  · exact sixB_13_19_1
  · exact sixB_13_19_2
  · exact sixB_13_19_3
  · exact sixB_13_19_4
  · exact sixB_13_19_5
  · exact sixB_13_19_6
  · exact sixB_13_19_7
  · exact sixB_13_19_8
  · exact sixB_13_19_9
  · exact sixB_13_19_10
  · exact sixB_13_19_11
  · exact sixB_13_19_12
  · exact sixB_13_19_13
  · exact sixB_13_19_14
  · exact sixB_13_19_15
  · exact sixB_13_19_16
  · exact sixB_13_19_17
  · exact sixB_13_19_18
  · exact sixB_13_19_19
  · exact sixB_13_19_20
  · exact sixB_13_19_21
  · exact sixB_13_19_22
  · exact sixB_13_19_23


end OMA.WeirdSix.H1

open OMA.WeirdSeven.H3
namespace OMA.WeirdSix.H1



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_23_1 : sixRowB afterFourCutOK 65 13 23 1 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_23_2 : sixRowB afterFourCutOK 51 13 23 2 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_23_3 : sixRowB afterFourCutOK 51 13 23 3 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_23_4 : sixRowB afterFourCutOK 51 13 23 4 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_23_5 : sixRowB afterFourCutOK 51 13 23 5 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_23_6 : sixRowB afterFourCutOK 51 13 23 6 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_23_7 : sixRowB afterFourCutOK 51 13 23 7 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_23_8 : sixRowB afterFourCutOK 51 13 23 8 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_23_9 : sixRowB afterFourCutOK 51 13 23 9 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_23_10 : sixRowB afterFourCutOK 51 13 23 10 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_23_11 : sixRowB afterFourCutOK 51 13 23 11 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_23_12 : sixRowB afterFourCutOK 51 13 23 12 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_23_13 : sixRowB afterFourCutOK 51 13 23 13 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_23_14 : sixRowB afterFourCutOK 51 13 23 14 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_23_15 : sixRowB afterFourCutOK 51 13 23 15 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_23_16 : sixRowB afterFourCutOK 51 13 23 16 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_23_17 : sixRowB afterFourCutOK 51 13 23 17 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_23_18 : sixRowB afterFourCutOK 51 13 23 18 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_23_19 : sixRowB afterFourCutOK 51 13 23 19 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_23_20 : sixRowB afterFourCutOK 51 13 23 20 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_23_21 : sixRowB afterFourCutOK 51 13 23 21 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_23_22 : sixRowB afterFourCutOK 51 13 23 22 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_13_23_23 : sixRowB afterFourCutOK 51 13 23 23 (rowHead 23) (rowSuffix 23) = true := by decide +kernel

theorem for_13_23 (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 23) :
    sixRowB afterFourCutOK (sixLower b 13 23) 13 23 b (rowHead 23) (rowSuffix 23) = true := by
  interval_cases b
  · exact sixB_13_23_1
  · exact sixB_13_23_2
  · exact sixB_13_23_3
  · exact sixB_13_23_4
  · exact sixB_13_23_5
  · exact sixB_13_23_6
  · exact sixB_13_23_7
  · exact sixB_13_23_8
  · exact sixB_13_23_9
  · exact sixB_13_23_10
  · exact sixB_13_23_11
  · exact sixB_13_23_12
  · exact sixB_13_23_13
  · exact sixB_13_23_14
  · exact sixB_13_23_15
  · exact sixB_13_23_16
  · exact sixB_13_23_17
  · exact sixB_13_23_18
  · exact sixB_13_23_19
  · exact sixB_13_23_20
  · exact sixB_13_23_21
  · exact sixB_13_23_22
  · exact sixB_13_23_23


end OMA.WeirdSix.H1

open OMA.WeirdSeven.H3
namespace OMA.WeirdSix.H1



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_17_19_1 : sixRowB afterFourCutOK 0 17 19 1 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_17_19_2 : sixRowB afterFourCutOK 15 17 19 2 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_17_19_3 : sixRowB afterFourCutOK 15 17 19 3 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_17_19_4 : sixRowB afterFourCutOK 15 17 19 4 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_17_19_5 : sixRowB afterFourCutOK 15 17 19 5 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_17_19_6 : sixRowB afterFourCutOK 15 17 19 6 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_17_19_7 : sixRowB afterFourCutOK 15 17 19 7 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_17_19_8 : sixRowB afterFourCutOK 15 17 19 8 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_17_19_9 : sixRowB afterFourCutOK 15 17 19 9 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_17_19_10 : sixRowB afterFourCutOK 15 17 19 10 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_17_19_11 : sixRowB afterFourCutOK 15 17 19 11 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_17_19_12 : sixRowB afterFourCutOK 15 17 19 12 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_17_19_13 : sixRowB afterFourCutOK 15 17 19 13 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_17_19_14 : sixRowB afterFourCutOK 15 17 19 14 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_17_19_15 : sixRowB afterFourCutOK 15 17 19 15 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_17_19_16 : sixRowB afterFourCutOK 15 17 19 16 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_17_19_17 : sixRowB afterFourCutOK 15 17 19 17 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_17_19_18 : sixRowB afterFourCutOK 15 17 19 18 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_17_19_19 : sixRowB afterFourCutOK 15 17 19 19 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_17_19_20 : sixRowB afterFourCutOK 15 17 19 20 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_17_19_21 : sixRowB afterFourCutOK 15 17 19 21 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_17_19_22 : sixRowB afterFourCutOK 15 17 19 22 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixB_17_19_23 : sixRowB afterFourCutOK 15 17 19 23 (rowHead 19) (rowSuffix 19) = true := by decide +kernel

theorem for_17_19 (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 23) :
    sixRowB afterFourCutOK (sixLower b 17 19) 17 19 b (rowHead 19) (rowSuffix 19) = true := by
  interval_cases b
  · exact sixB_17_19_1
  · exact sixB_17_19_2
  · exact sixB_17_19_3
  · exact sixB_17_19_4
  · exact sixB_17_19_5
  · exact sixB_17_19_6
  · exact sixB_17_19_7
  · exact sixB_17_19_8
  · exact sixB_17_19_9
  · exact sixB_17_19_10
  · exact sixB_17_19_11
  · exact sixB_17_19_12
  · exact sixB_17_19_13
  · exact sixB_17_19_14
  · exact sixB_17_19_15
  · exact sixB_17_19_16
  · exact sixB_17_19_17
  · exact sixB_17_19_18
  · exact sixB_17_19_19
  · exact sixB_17_19_20
  · exact sixB_17_19_21
  · exact sixB_17_19_22
  · exact sixB_17_19_23


end OMA.WeirdSix.H1

open OMA.WeirdSeven.H3 OMA.WeirdSeven.SixOne
namespace OMA.WeirdSix.H1

theorem sixCertifiedRows : SixTable afterFourCutOK := by
  intro b r s hb hi hpair _
  rw [show sixOnePrefixes = [(7,11), (7,13), (7,17), (7,19), (7,23), (7,29), (7,31), (7,37), (7,41), (7,43), (7,47), (7,53), (7,59), (7,61), (7,67), (7,71), (7,73), (7,79), (7,83), (7,89), (7,97), (7,101), (7,103), (11,13), (11,17), (11,19), (11,23), (11,29), (13,17), (13,19), (13,23), (17,19)] by decide +kernel] at hpair
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hpair
  rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact for_7_11 b hb hi
  · exact for_7_13 b hb hi
  · exact for_7_17 b hb hi
  · exact for_7_19 b hb hi
  · exact for_7_23 b hb hi
  · exact for_7_29 b hb hi
  · exact for_7_31 b hb hi
  · exact for_7_37 b hb hi
  · exact for_7_41 b hb hi
  · exact for_7_43 b hb hi
  · exact for_7_47 b hb hi
  · exact for_7_53 b hb hi
  · exact for_7_59 b hb hi
  · exact for_7_61 b hb hi
  · exact for_7_67 b hb hi
  · exact for_7_71 b hb hi
  · exact for_7_73 b hb hi
  · exact for_7_79 b hb hi
  · exact for_7_83 b hb hi
  · exact for_7_89 b hb hi
  · exact for_7_97 b hb hi
  · exact for_7_101 b hb hi
  · exact for_7_103 b hb hi
  · exact for_11_13 b hb hi
  · exact for_11_17 b hb hi
  · exact for_11_19 b hb hi
  · exact for_11_23 b hb hi
  · exact for_11_29 b hb hi
  · exact for_13_17 b hb hi
  · exact for_13_19 b hb hi
  · exact for_13_23 b hb hi
  · exact for_17_19 b hb hi

end OMA.WeirdSix.H1

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1.H1 :=
  OMA.WeirdSix.H1.sixLeafFromRows OMA.WeirdSix.H1.sixCertifiedRows
    (OMA.WeirdSix.H1.afterFourCutSound @OMA.WeirdSix.H1.exception1155Cover)



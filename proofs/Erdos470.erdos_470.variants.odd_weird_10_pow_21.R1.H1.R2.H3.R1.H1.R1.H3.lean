import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1
import Mathlib

/-!
For the six-prime branch of the finite odd-weird-number bound, write the
ordered support as 3, 7, r, t, p, q. A table certifies a proper-divisor interval for 38 initial
exponent/support patterns, covering every feasible pattern. The interval
persists under every increase of the first four exponents. A bounded ordered
search proves that the fifth prime preserves the interval, while the largest
prime power always puts the excess inside the last interval. The
complement of a subset with sum equal to the excess witnesses pseudoperfectness.
The gcd of twice a four-prime prefix and its divisor sum allows many entire
two-prime tails to be verified without enumerating the fifth prime. The
size ceiling also bounds the largest prime using a lower bound for its
predecessor. For a small excess the proof uses a checked mask of subset
sums of the divisors of the initial four prime powers. If four divides
the divisor sum of that prefix, the excess must be two modulo four.

The finite odd-weird-number bound is due to Wenjie Fang, arXiv:2207.12906.
The ordered-support reduction is due to qu1r0ra (PR #64749). BulletproofXXII
proved the exponent-one subcase using explicit exponent profiles (PR
#120969). The present proof applies the same interval test to both possible
initial exponents. The interval, exponent-lifting, and last-prime lemmas
are adapted from PieLord757 (PR #127588). The ordered prime/exponent search
and its cutoff proof are adapted from PieLord757 (PR #132374).
-/


/- General divisor-interval lemmas adapted from PieLord757, open-math-agents PR #127588. -/
namespace OMA.SixInterval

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

end OMA.SixInterval

namespace OMA.SixInterval.H3

def cap : ℕ := 10^21

def scalarRange (L k s lo hi : ℕ) : Bool :=
  let S := s-k
  decide (2*L ≤ S) && decide (hi*L+2*L ≤ S+1) && decide (k+2*L ≤ lo*S+1)

def geomExec (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 => geomExec q e*q+1

/-- Tests exponents from 2 through 49; z and g are the preceding power and sum. -/
def repeatedOK (L k s q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel+1, z, g =>
    let n := k*(z*q)
    let y := s*(g*q+1)
    if cap ≤ n ∨ 2*k*z ≤ s*g then true
    else if 2*n < y then scalarRange L k s q q && decide (2*n+L ≤ y)
    else repeatedOK L k s q fuel (z*q) (g*q+1)

/-- Every feasible largest factor q^e, q ≥ first and 1 ≤ e ≤ 49, must satisfy
the scalar block inequalities and its abundance excess must be ≥ L. -/
def terminalOK (L k s first : ℕ) : Bool :=
  if 2*k ≤ s then true else
    let d := 2*k-s
    let hi := min ((s-1)/d) ((cap-1)/k)
    let q := s/d+1
    (decide (hi < first) || (scalarRange L k s first hi && decide (hi*d+L ≤ s))) &&
    (decide (q < first ∨ 2*k ≤ q*d ∨ cap ≤ k*q*q) ||
      repeatedOK L k s q 48 q (q+1))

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

end OMA.SixInterval.H3

namespace OMA.SixInterval.H3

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

end OMA.SixInterval.H3

open ArithmeticFunction
namespace OMA.SixInterval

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

end OMA.SixInterval

open ArithmeticFunction
namespace OMA.SixInterval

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

end OMA.SixInterval

namespace OMA.SixInterval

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

end OMA.SixInterval

namespace OMA.SixInterval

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

end OMA.SixInterval

namespace OMA.SixInterval.H3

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

end OMA.SixInterval.H3

open ArithmeticFunction

namespace OMA.SixInterval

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

end OMA.SixInterval

namespace OMA.SixInterval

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

end OMA.SixInterval

open ArithmeticFunction

namespace OMA.SixInterval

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

end OMA.SixInterval

open ArithmeticFunction
namespace OMA.SixInterval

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

end OMA.SixInterval

open ArithmeticFunction

namespace OMA.SixInterval.H3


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
    (he : 1 ≤ e) (he9 : e ≤ 49) (hfit : k*q^e < cap)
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
    · apply repeatedOK_sound (j:=1) (fuel:=48) (by omega) hfit hab hprev (by omega) (by omega)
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
    (hfirst : first ≤ q) (he : 1 ≤ e) (he9 : e ≤ 49) (hfit : k*q^e < cap)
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

end OMA.SixInterval.H3

open ArithmeticFunction

namespace OMA.SixInterval.H3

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

end OMA.SixInterval.H3

open ArithmeticFunction
namespace OMA.SixInterval.H3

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

end OMA.SixInterval.H3
open ArithmeticFunction

namespace OMA.SixInterval

def seedBits : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
      let bits := seedBits ds
      bits ||| (bits <<< d)

theorem seedBits_sound {ds : List ℕ} (hd : ds.Nodup) {z : ℕ}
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

theorem seedCover_by_bits (ds : List ℕ) (L H : ℕ) (hd : ds.Nodup)
    (hb : ((seedBits ds >>> L) % (2 ^ (H-L+1))) = 2 ^ (H-L+1) - 1) :
    Cover ds.toFinset L H := by
  intro z hL hH
  apply seedBits_sound hd
  have hv := congrArg (fun w : ℕ => w.testBit (z-L)) hb
  have hindex : z-L < H-L+1 := by omega
  simpa [hindex, show L + (z-L) = z by omega] using hv

theorem seed_full_cover (n L H : ℕ) (ds extra : List ℕ) (hd : ds.Nodup)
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

end OMA.SixInterval
open ArithmeticFunction

namespace OMA.SixInterval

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

theorem properSum_eq_sigmaSub (n : ℕ) : n.properDivisors.sum id = sigma 1 n - n := by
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

end OMA.SixInterval

open ArithmeticFunction
open scoped Pointwise

namespace OMA.SixInterval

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

theorem firstFourDivList_eq (fs : List (ℕ × ℕ)) :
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

end OMA.SixInterval
namespace OMA.SixInterval

def GrowSeed (m p L : ℕ) : Prop :=
  1 ≤ L ∧ 2*L ≤ m.properDivisors.sum id ∧ ∃ xs : List ℕ,
    xs.Nodup ∧ (∀ x ∈ xs, x ∈ (p*m).properDivisors ∧ x ∉ m.properDivisors) ∧
    coverGaps (m.properDivisors.sum id-2*L+1) xs = true ∧
    p*m ≤ 2*(m.properDivisors.sum id-2*L+1+xs.sum)

end OMA.SixInterval

namespace OMA.SixInterval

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

end OMA.SixInterval

namespace OMA.SixInterval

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

end OMA.SixInterval

open ArithmeticFunction
namespace OMA.SixInterval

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

end OMA.SixInterval

open ArithmeticFunction

namespace OMA.SixInterval

def seedGrowTest (p e : ℕ) (fs : List (ℕ × ℕ)) (L : ℕ) : Bool :=
  let m := p^e * factValue fs
  let S := geom p e * factSigma fs - m
  let xs := firstFourShellList p e fs
  factValid ((p,e)::fs) && decide (1 ≤ L ∧ 2*L ≤ S) &&
    coverGaps (S - 2*L + 1) xs && decide (p*m ≤ 2*(S - 2*L + 1 + xs.sum))

theorem seedGrowTest_sound {p e L : ℕ} {fs : List (ℕ × ℕ)}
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

end OMA.SixInterval

/- Enumeration and ordered-factor extraction adapted from PieLord757, PR #132374. -/
namespace OMA.SixSearch

abbrev StopTest12 := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool

/-- Products of the first m lower bounds and of their predecessors. -/
def minRest12 (sentinel : ℕ) : ℕ → List ℕ → ℕ × ℕ
  | 0, _ => (1, 1)
  | m+1, [] => (sentinel^(m+1), (sentinel-1)^(m+1))
  | m+1, p::ps =>
    let z := minRest12 sentinel m ps
    (p*z.1, (p-1)*z.2)

def cut12 (k s u v : ℕ) : Bool :=
  decide (10^21 ≤ k*u ∨ s*u ≤ 2*k*v)

/-- Try successive exponents at p while the new proper prefix can still occur. -/
def powers12 (k s p u : ℕ) (step : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | fuel+1, e, z, g =>
    let zz := z*p
    let gg := g*p+1
    let x := k*zz
    let y := s*gg
    if 10^21 ≤ x*u ∨ 2*x ≤ y then true
    else step (e+1) x y && powers12 k s p u step fuel (e+1) zz gg

/-- Enumerate possible next primes. An exhausted atlas still requires a cutoff. -/
def primes12 (sentinel r k s : ℕ)
    (step : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool) : List ℕ → Bool
  | [] =>
    let z := minRest12 sentinel (r+1) []
    cut12 k s z.1 z.2
  | p::ps =>
    let z := minRest12 sentinel r ps
    cut12 k s (p*z.1) ((p-1)*z.2) ||
      (powers12 k s p z.1 (fun e x y => step p e x y ps) 48 0 1 1 &&
       primes12 sentinel r k s step ps)


end OMA.SixSearch
namespace OMA.SixSearch
open OMA.SixInterval ArithmeticFunction

def sortedFactors (n : ℕ) : List (ℕ × ℕ) :=
  n.primeFactors.sort.map fun p => (p,n.factorization p)

structure Actual (n : ℕ) (fs : List (ℕ × ℕ)) : Prop where
  value : factValue fs = n
  valid : factValid fs = true
  sigma_eq : sigma 1 n = factSigma fs
  sorted : fs.Pairwise (fun a b => a.1 < b.1)
  factors : ∀ a ∈ fs, a.1.Prime ∧ Odd a.1 ∧ 0 < a.2
  card : fs.length = n.primeFactors.card
  abundant : n.Abundant
  primitive : ∀ d ∈ n.properDivisors, d.Deficient

theorem sortedFactors_actual {n : ℕ} (ho : Odd n) (ab : n.Abundant)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) : Actual n (sortedFactors n) := by
  obtain ⟨val,valid,pos⟩ := factors_of_primeFactorsList ab.pos.ne' n.primeFactors.sort
    (Finset.sort_nodup ..) (by simp)
  refine ⟨val,valid,?_,?_,?_,by simp [sortedFactors],ab,prim⟩
  · exact (congrArg (sigma 1) val.symm).trans (sigmaFact _ valid)
  · simpa [sortedFactors, List.pairwise_map] using
      List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
  · intro a ha
    obtain ⟨hp,he⟩ := pos a ha
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp ha
    exact ⟨hp, ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors (by simpa using hp')), he⟩

theorem factSigma_append (xs ys : List (ℕ × ℕ)) :
    factSigma (xs++ys) = factSigma xs * factSigma ys := by
  induction xs with
  | nil => simp [factSigma]
  | cons a xs ih => obtain ⟨p,e⟩ := a; simp [factSigma,ih,Nat.mul_assoc]

theorem factorSupport {xs : List (ℕ × ℕ)} (hp : ∀ a ∈ xs, a.1.Prime ∧ 0 < a.2) :
    (factValue xs).primeFactors = (xs.map Prod.fst).toFinset := by
  induction xs with
  | nil => simp [factValue]
  | cons a xs ih =>
    obtain ⟨p,e⟩ := a
    obtain ⟨pr,he⟩ := hp (p,e) (.head _)
    have htail := fun b hb => hp b (List.mem_cons_of_mem (p,e) hb)
    have ht := factValuePos (fun b hb => ⟨(htail b hb).1.two_le,(htail b hb).2⟩)
    rw [factValue, Nat.primeFactors_mul (pow_ne_zero _ pr.ne_zero) ht.ne',
      Nat.primeFactors_pow p (by exact Nat.ne_of_gt he), pr.primeFactors, ih htail]
    simp


theorem Actual.prefixBounds {n cap : ℕ} {pre tail : List (ℕ × ℕ)} (f : Actual n (pre++tail))
    (hc : n<cap) {p : ℕ} (hp : 2 ≤ p) (hfloor : ∀ a ∈ tail, p ≤ a.1) :
    factValue pre*p^tail.length < cap ∧
      2*factValue pre*(p-1)^tail.length < factSigma pre*p^tail.length := by
  have hval := f.value
  rw [factValue_append_factors] at hval
  apply prefixCut hp (fun a ha => ⟨hfloor a ha,(f.factors a (List.mem_append_right _ ha)).2.2⟩) (hval ▸ hc)
  have hs := f.sigma_eq
  rw [factSigma_append] at hs
  rw [hval,← hs, sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have ab := f.abundant
  unfold Nat.Abundant at ab
  omega

/-- The atlas may end before the largest actual factor. -/
theorem atlasLowerMatch {atlas : List ℕ} {tail : List (ℕ × ℕ)}
    (ha : atlas.Pairwise (· < ·)) (ht : tail.Pairwise (fun a b => a.1 < b.1))
    (hlen : tail.length ≤ atlas.length)
    (hcover : ∀ a ∈ tail, a.1 ∈ atlas ∨ ∀ p ∈ atlas, p ≤ a.1) :
    List.Forall₂ (fun p a => p ≤ a.1) (atlas.take tail.length) tail := by
  induction tail generalizing atlas with
  | nil => simp
  | cons a tail ih =>
    cases atlas with
    | nil => simp at hlen
    | cons p ps =>
      have ha' := List.pairwise_cons.mp ha
      have ht' := List.pairwise_cons.mp ht
      have ple : p ≤ a.1 := by
        rcases hcover a (.head _) with h | h
        · rcases List.mem_cons.mp h with e | m
          · exact e.ge
          · exact (ha'.1 _ m).le
        · exact h p (.head _)
      simp only [List.length_cons,List.take_succ_cons]
      refine .cons ple ?_
      apply ih ha'.2 ht'.2 (by simpa using hlen)
      intro b mb
      rcases hcover b (.tail _ mb) with h | h
      · left
        rcases List.mem_cons.mp h with eq | mem
        · have blt := ht'.1 b mb
          omega
        · exact mem
      · exact Or.inr fun q mq => h q (.tail _ mq)

theorem matchedFloors {ls : List ℕ} {t : List (ℕ × ℕ)}
    (match' : ls.Forall₂ (fun p a => p ≤ a.1) t) (hp : ∀ p∈ls, 2 ≤ p) :
    ls.prod ≤ (t.map Prod.fst).prod ∧
    (ls.map (·-1)).prod * (t.map Prod.fst).prod ≤
      ls.prod * (t.map (fun a => a.1-1)).prod := by
  induction match' with
  | nil => simp
  | @cons p a ls t h _ ih =>
    obtain ⟨lo,ratio⟩ := ih (fun q mq => hp q (.tail _ mq))
    have p2 := hp p (.head _)
    have step : (p-1)*a.1 ≤ p*(a.1-1) := by
      have q1 : a.1-1+1=a.1 := by omega
      have p1 : p-1+1=p := by omega
      nlinarith only [h, congrArg (· * a.1) p1, congrArg (p * ·) q1]
    refine ⟨Nat.mul_le_mul h lo, ?_⟩
    simpa only [List.map_cons,List.prod_cons,mul_assoc,mul_comm,mul_left_comm]
      using Nat.mul_le_mul step ratio

theorem Actual.prefixMatched {n cap : ℕ} {pre tail : List (ℕ × ℕ)} (f : Actual n (pre++tail))
    (hc : n < cap) {floors : List ℕ}
    (mt : floors.Forall₂ (fun p a => p ≤ a.1) tail) (hp : ∀ p∈floors, 2 ≤ p) :
    factValue pre * floors.prod < cap ∧
    2 * factValue pre * (floors.map (·-1)).prod < factSigma pre * floors.prod := by
  obtain ⟨low,ratio⟩ := matchedFloors mt hp
  have pos : ∀ a∈tail, 2 ≤ a.1 ∧ 1 ≤ a.2 := by
    intro a ha
    have h := f.factors a (List.mem_append_right _ ha)
    exact ⟨h.1.two_le,h.2.2⟩
  have val := f.value
  rw [factValue_append_factors] at val
  have hs := f.sigma_eq
  rw [factSigma_append] at hs
  have ab : 2*(factValue pre * factValue tail) < factSigma pre * factSigma tail := by
    rw [val,←hs,sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    have a := f.abundant
    unfold Nat.Abundant at a
    omega
  refine ⟨(Nat.mul_le_mul_left _ (low.trans (minProdLe pos))).trans_lt (val.trans_lt hc), ?_⟩
  have cut := upperForTrace pos ab
  have poss : 0 < (floors.map (·-1)).prod := by
    apply List.prod_pos
    intro q hq
    obtain ⟨p,lp,rfl⟩ := List.mem_map.mp hq
    have h := hp p lp
    omega
  have h₁ := Nat.mul_lt_mul_of_pos_right cut poss
  have h₂ := Nat.mul_le_mul_left (factSigma pre) ratio
  apply lt_of_mul_lt_mul_right (a := (tail.map fun a => a.1-1).prod) _ (Nat.zero_le _)
  calc
    _ = (2*factValue pre*(tail.map fun a => a.1-1).prod) * (floors.map (·-1)).prod := by ac_rfl
    _ < _ := h₁
    _ = factSigma pre * ((floors.map (·-1)).prod * (tail.map Prod.fst).prod) := by ac_rfl
    _ ≤ _ := h₂
    _ = _ := by ac_rfl

theorem Actual.prefixAtlas {n cap : ℕ} {pre tail : List (ℕ × ℕ)} (f : Actual n (pre++tail))
    (hc : n < cap) {atlas : List ℕ}
    (sorted : atlas.Pairwise (· < ·)) (hlen : tail.length ≤ atlas.length)
    (hprime : ∀ p ∈ atlas, 2 ≤ p)
    (hcover : ∀ a ∈ tail, a.1 ∈ atlas ∨ ∀ p ∈ atlas, p ≤ a.1) :
    let floors := atlas.take tail.length
    factValue pre * floors.prod < cap ∧
    2 * factValue pre * (floors.map (·-1)).prod < factSigma pre * floors.prod := by
  exact f.prefixMatched hc
    (atlasLowerMatch sorted (List.pairwise_append.mp f.sorted).2.1 hlen hcover)
    (fun p h => hprime p (List.mem_of_mem_take h))

theorem Actual.deficientPrefix {n : ℕ} {pre tail : List (ℕ × ℕ)} (f : Actual n (pre++tail))
    (ht : tail ≠ []) : factSigma pre < 2 * factValue pre :=
  prefixSigmaLt f.value f.valid (fun a ha => (f.factors a (List.mem_append_right _ ha)).2.2) ht f.primitive

theorem Actual.partialDvd {n p e u : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre ++ (p,e)::tail)) (hu : u ≤ e) :
    factValue pre * p^u ∣ n := by
  refine ⟨p^(e-u)*factValue tail, ?_⟩
  have h := f.value.symm
  rw [factValue_append_factors,factValue] at h
  have he : p^e = p^u*p^(e-u) := by rw [←pow_add, Nat.add_sub_of_le hu]
  rw [h,he]
  ac_rfl

theorem Actual.deficientPartial {n p e u : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre ++ (p,e)::tail)) (hu : u < e) :
    sigma 1 (factValue pre*p^u) < 2*(factValue pre*p^u) := by
  obtain ⟨pv,tv,_⟩ := factValid_append_split f.valid
  have kp := factValue_pos_of_valid pv
  have pp := (f.factors (p,e) (List.mem_append_right _ (.head _))).1.one_lt
  have tv' := (factValid_append_split (xs := [(p,e)]) (ys:=tail) tv).2.1
  have tpos := factValue_pos_of_valid tv'
  have hl := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right pp hu) kp
  have hval := f.value
  rw [factValue_append_factors,factValue,←Nat.mul_assoc] at hval
  have hl' : factValue pre*p^u < n :=
    hl.trans_le ((Nat.le_mul_of_pos_right _ tpos).trans_eq hval)
  have pr := f.primitive _ (Nat.mem_properDivisors.mpr ⟨f.partialDvd hu.le,hl'⟩)
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient at pr
  omega

theorem Actual.sigmaPartial {n p e u : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre ++ (p,e)::tail)) (hu : u ≤ e) :
    sigma 1 (factValue pre*p^u) = factSigma pre * geom p u := by
  obtain ⟨pv,_,cp⟩ := factValid_append_split f.valid
  have hp := (f.factors (p,e) (List.mem_append_right _ (.head _))).1
  have dvd : p^u ∣ factValue ((p,e)::tail) :=
    (pow_dvd_pow p hu).trans (dvd_mul_right _ _)
  rw [isMultiplicative_sigma.map_mul_of_coprime (cp.of_dvd_right dvd),
    sigmaFact pre pv,sigma_one_apply_prime_pow hp,geom]

theorem Actual.partialBounds {n cap p e u : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre ++ (p,e)::tail)) (hc : n < cap) (hu : u ≤ e)
    (proper : u < e ∨ tail ≠ []) :
    factValue pre*p^u < cap ∧ factSigma pre * geom p u < 2*(factValue pre*p^u) := by
  refine ⟨(Nat.le_of_dvd f.abundant.pos (f.partialDvd hu)).trans_lt hc, ?_⟩
  rcases lt_or_eq_of_le hu with h | rfl
  · rw [←f.sigmaPartial hu]
    exact f.deficientPartial h
  · have fpre : Actual n ((pre ++ [(p,u)])++tail) := by simpa using f
    have cut := fpre.deficientPrefix (by simpa using proper)
    simpa [factSigma_append,factValue_append_factors,factValue,factSigma] using cut

end OMA.SixSearch
namespace OMA.SixSearch
open OMA.SixInterval OMA.SixInterval.H3

private def floorList (v : ℕ) : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | m+1, [] => List.replicate (m+1) v
  | m+1, p::ps => p::floorList v m ps

private theorem minRest_eq (v m : ℕ) (ps : List ℕ) :
    minRest12 v m ps = ((floorList v m ps).prod, ((floorList v m ps).map (·-1)).prod) := by
  induction m generalizing ps with
  | zero => simp [floorList,minRest12]
  | succ m ih =>
    cases ps with
    | nil => simp [floorList,minRest12]
    | cons p ps => simp [floorList,minRest12,ih]

private theorem floorList_nil (v m : ℕ) : floorList v m [] = List.replicate m v := by
  cases m  <;> rfl

private theorem paddedMatch {lo v : ℕ} {ps : List ℕ} {t : List (ℕ×ℕ)}
    (A : Atlas lo v ps) (hl : 2  ≤  lo) (st : t.Pairwise (fun a b => a.1  <  b.1))
    (pr : ∀ a∈t, a.1.Prime ∧ lo  ≤  a.1) :
    (floorList v t.length ps).Forall₂ (fun p a => p  ≤  a.1) t ∧
      ∀ p ∈ floorList v t.length ps, 2  ≤  p := by
  induction t generalizing lo ps with
  | nil => simp [floorList]
  | cons a t ih =>
    obtain ⟨ap,low⟩ := pr a (.head _)
    have h := A.head_le ap low
    have st' := List.pairwise_cons.mp st
    cases ps with
    | nil =>
      have h' := ih A hl st'.2 (fun b mb => pr b (.tail _ mb))
      rw [floorList_nil] at h' ⊢
      simp only [List.length_cons,List.replicate_succ]
      exact ⟨.cons h h'.1, fun p m => (List.mem_cons.mp m).elim
        (fun eq => eq ▸ hl.trans A.le_sentinel) (h'.2 p)⟩
    | cons q qs =>
      have qlo := (A.bounds q (.head _)).1
      change q  ≤  a.1 at h
      have h' := ih A.tail (by omega) st'.2 (fun b mb =>
        ⟨(pr b (.tail _ mb)).1, by have := st'.1 b mb; omega⟩)
      simp only [List.length_cons,floorList]
      exact ⟨.cons h h'.1, fun p m => (List.mem_cons.mp m).elim
        (fun eq => eq ▸ hl.trans qlo) (h'.2 p)⟩

theorem Actual.minRestBounds {n : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre++tail)) (cap : n < 10^21) {lo v : ℕ} {ps : List ℕ}
    (A : Atlas lo v ps) (low : 2 ≤ lo) (floors : ∀ a∈tail, lo  ≤  a.1) :
    let z := minRest12 v tail.length ps
    factValue pre*z.1  <  10^21 ∧ 2*factValue pre*z.2  <  factSigma pre*z.1 := by
  let st := (List.pairwise_append.mp f.sorted).2.1
  obtain ⟨mt,hp⟩ := paddedMatch A low st (fun a ha =>
    ⟨(f.factors a (List.mem_append_right _ ha)).1, floors a ha⟩)
  simpa only [minRest_eq] using f.prefixMatched cap mt hp

theorem Actual.minRest_le {n : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre++tail)) {lo v : ℕ} {ps : List ℕ}
    (A : Atlas lo v ps) (low : 2 ≤ lo) (floors : ∀ a∈tail, lo ≤ a.1) :
    (minRest12 v tail.length ps).1 ≤ factValue tail := by
  obtain ⟨mt,hp⟩ := paddedMatch A low (List.pairwise_append.mp f.sorted).2.1 (fun a ha =>
    ⟨(f.factors a (List.mem_append_right _ ha)).1, floors a ha⟩)
  rw [minRest_eq]
  apply (matchedFloors mt hp).1.trans
  apply minProdLe
  intro a ha
  have h := f.factors a (List.mem_append_right _ ha)
  exact ⟨h.1.two_le, h.2.2⟩

theorem Actual.cut12_false {n : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre++tail)) (cap : n < 10^21) {lo v : ℕ} {ps : List ℕ}
    (A : Atlas lo v ps) (low : 2 ≤ lo) (floors : ∀ a∈tail, lo  ≤  a.1) :
    cut12 (factValue pre) (factSigma pre) (minRest12 v tail.length ps).1
      (minRest12 v tail.length ps).2 = false := by
  obtain ⟨h₁,h₂⟩ := f.minRestBounds cap A low floors
  simp only [cut12, decide_eq_false_iff_not]
  omega

private theorem geom_succ12 (p k : ℕ) : geom p (k+1) = geom p k * p + 1 := by
  unfold geom
  rw [geom_sum_succ,Nat.mul_comm p]

private theorem powers12_extract {k s p u fuel done target : ℕ} {step : ℕ→ℕ→ℕ→Bool}
    (gt : done < target) (hmax : target ≤ done+fuel)
    (live : ∀ i, done < i → i ≤ target → k*p^i*u < 10^21 ∧ s*geom p i < 2*(k*p^i))
    (ok : powers12 k s p u step fuel done (p^done) (geom p done)=true) :
    step target (k*p^target) (s*geom p target)=true := by
  induction fuel generalizing done with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨cap,defi⟩ := live (done+1) (by omega) (by omega)
    have pass : ¬(10^21 ≤ k*p^(done+1)*u ∨ 2*(k*p^(done+1)) ≤ s*geom p (done+1)) := by omega
    rw [powers12,←pow_succ,←geom_succ12,if_neg pass,Bool.and_eq_true] at ok
    rcases eq_or_lt_of_le (show done+1 ≤ target by omega) with eq | lt
    · exact eq ▸ ok.1
    · exact ih lt (by omega) (fun i h => live i (by omega)) ok.2

theorem exp_lt_49 {n p e : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre ++ (p,e)::tail)) (cap : n < 10^21) : e < 49 := by
  have h := f.factors (p,e) (List.mem_append_right _ (.head _))
  have p2 : 2 ≤ p := h.1.two_le
  have odd : ¬2∣p := h.2.1.not_two_dvd_nat
  have p3 : 3 ≤ p := by omega
  have vp := factValue_pos_of_valid (factValid_append_split f.valid).1
  have vd := Nat.le_of_dvd f.abundant.pos (f.partialDvd (u:=e) le_rfl)
  by_contra! he
  have low : 3^49  ≤  p^e := (Nat.pow_le_pow_left p3 _).trans (Nat.pow_le_pow_right (by omega) he)
  have up := Nat.le_mul_of_pos_left (p^e) vp
  have huge : 10^21  ≤  3^49 := by decide
  omega

theorem Actual.primes12_extract {n p e : ℕ} {pre tail : List (ℕ × ℕ)}
    (f : Actual n (pre ++ (p,e)::tail)) (cap : n < 10^21) (nonempty : tail ≠ [])
    {lo v : ℕ} {ps : List ℕ} (A : Atlas lo v ps) (low : 2 ≤ lo) (lp : lo ≤ p)
    {step : ℕ→ℕ→ℕ→ℕ→List ℕ→Bool}
    (ok : primes12 v tail.length (factValue pre) (factSigma pre) step ps = true) :
    ∃ post, Atlas (p+1) v post ∧
      step p e (factValue pre*p^e) (factSigma pre*geom p e) post = true := by
  have fpd := f.factors (p,e) (List.mem_append_right _ (.head _))
  have sorted := (List.pairwise_append.mp f.sorted).2.1
  have larger := (List.pairwise_cons.mp sorted).1
  have lt49 := exp_lt_49 f cap
  induction ps generalizing lo with
  | nil =>
    have no := f.cut12_false cap A low (fun a ha => by
      rcases List.mem_cons.mp ha with rfl | ht
      · exact lp
      · exact lp.trans (larger a ht).le)
    exact False.elim (Bool.noConfusion (ok.symm.trans no))
  | cons q qs ih =>
    have qlo := (A.bounds q (.head _)).1
    have qp : q ≤ p := A.head_le fpd.1 lp
    have no := f.cut12_false cap A low (fun a ha => by
      rcases List.mem_cons.mp ha with rfl | ht
      · exact lp
      · exact lp.trans (larger a ht).le)
    change cut12 _ _ (q*(minRest12 v tail.length qs).1) ((q-1)*(minRest12 v tail.length qs).2) = false at no
    simp only [primes12,no,Bool.false_or,Bool.and_eq_true] at ok
    rcases eq_or_lt_of_le qp with rfl | lt
    · refine ⟨qs,A.tail,?_⟩
      have fs : Actual n ((pre ++ [(q,e)])++tail) := by simpa using f
      have capq := (fs.minRestBounds cap A.tail (by omega) (fun a ha => larger a ha)).1
      simp only [factValue_append_factors,factValue,mul_one] at capq
      have live (i : ℕ) (_hi : 0 < i) (hie : i ≤ e) :
          factValue pre*q^i*(minRest12 v tail.length qs).1  <  10^21 ∧
          factSigma pre*geom q i  <  2*(factValue pre*q^i) := by
        refine ⟨?_, (f.partialBounds cap hie (Or.inr nonempty)).2⟩
        exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hie))).trans_lt capq
      apply powers12_extract (step:=fun i x y => step q i x y qs) (done:=0) (fuel:=48) fpd.2.2 (by omega) live
      simpa [geom] using ok.1
    · exact ih A.tail (by omega) (by omega) ok.2


end OMA.SixSearch


open ArithmeticFunction
namespace OMA.SixInterval

def shape (u r s : ℕ) : List (ℕ × ℕ) := [(3,u),(7,1),(r,1),(s,1)]

def seedOK (u r s L : ℕ) : Bool :=
  let fs := shape u r s
  let m := factValue fs
  let H := factSigma fs - m - L
  let ds := (firstFourDivList fs).filter (· < m)
  factValid fs && decide ds.Nodup &&
    decide ((seedBits ds >>> L) % (2^(H-L+1)) = 2^(H-L+1)-1) &&
    seedGrowTest 3 u [(7,1),(r,1),(s,1)] L &&
    seedGrowTest 7 1 [(3,u),(r,1),(s,1)] L &&
    seedGrowTest r 1 [(3,u),(7,1),(s,1)] L &&
    seedGrowTest s 1 [(3,u),(7,1),(r,1)] L

theorem seedOK_spec {u r s L} (h : seedOK u r s L = true) :
    let m := 3^u*7*r*s
    GrowCover m L ∧ GrowSeed m 3 L ∧ GrowSeed m 7 L ∧ GrowSeed m r L ∧ GrowSeed m s L := by
  simp only [seedOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨v,nd⟩,bits⟩,t3⟩,t7⟩,tr⟩,ts⟩ := h
  let fs := shape u r s
  let m := factValue fs
  have hm : m = 3^u*7*r*s := by simp [m,fs,shape,factValue,Nat.mul_assoc]
  have cv := seedCover_by_bits _ _ _ nd bits
  have v' : factValid fs = true := v
  have sub : ((firstFourDivList fs).filter (· < m)).toFinset ⊆ m.properDivisors := by
    intro i hi
    obtain ⟨hd,lt⟩ := List.mem_filter.mp (List.mem_toFinset.mp hi)
    have d := List.mem_toFinset.mpr hd
    rw [firstFourDivList_eq, firstFourDivs_eq v'] at d
    exact Nat.mem_properDivisors.mpr ⟨(Nat.mem_divisors.mp d).1,of_decide_eq_true lt⟩
  have base : GrowCover m L := by
    rw [GrowCover,properSum_eq_sigmaSub,sigmaFact _ v']
    exact cv.mono sub
  dsimp only
  refine ⟨hm ▸ base,?_,?_,?_,?_⟩
  all_goals first
    | simpa only [factValue,pow_one,mul_one,mul_assoc,mul_comm,mul_left_comm] using seedGrowTest_sound t3
    | simpa only [factValue,pow_one,mul_one,mul_assoc,mul_comm,mul_left_comm] using seedGrowTest_sound t7
    | simpa only [factValue,pow_one,mul_one,mul_assoc,mul_comm,mul_left_comm] using seedGrowTest_sound tr
    | simpa only [factValue,pow_one,mul_one,mul_assoc,mul_comm,mul_left_comm] using seedGrowTest_sound ts

theorem allExponents {u r s L a b c d : ℕ} (h : seedOK u r s L = true)
    (hr : 0<r) (hs : 0<s) (ha : u≤a) (hb : 1≤b) (hc : 1≤c) (hd : 1≤d) :
    GrowCover (3^a*7^b*r^c*s^d) L := by
  let m := 3^u*7*r*s
  have mpos : 0 < m := Nat.mul_pos (Nat.mul_pos (by positivity) hr) hs
  obtain ⟨base,g3,g7,gr,gs⟩ := seedOK_spec h
  obtain ⟨A,rfl⟩ : ∃ i, a=u+i := ⟨a-u,by omega⟩
  obtain ⟨B,rfl⟩ : ∃ i, b=1+i := ⟨b-1,by omega⟩
  obtain ⟨C,rfl⟩ : ∃ i, c=1+i := ⟨c-1,by omega⟩
  obtain ⟨D,rfl⟩ : ∃ i, d=1+i := ⟨d-1,by omega⟩
  have H3 := g3.raiseMany (by decide) mpos dvd_rfl base A
  have M3 : m ∣ 3^A*m := dvd_mul_left _ _
  have H7 := g7.raiseMany (by decide) (Nat.mul_pos (by positivity) mpos) M3 H3 B
  have M7 : m ∣ 7^B*(3^A*m) := M3.trans (dvd_mul_left _ _)
  have Hr := gr.raiseMany hr (Nat.mul_pos (by positivity) (Nat.mul_pos (by positivity) mpos)) M7 H7 C
  have Mr : m ∣ r^C*(7^B*(3^A*m)) := M7.trans (dvd_mul_left _ _)
  have Hs := gs.raiseMany hs (Nat.mul_pos (pow_pos hr _) (Nat.mul_pos (by positivity)
    (Nat.mul_pos (by positivity) mpos))) Mr Hr D
  convert Hs using 1
  simp only [m,pow_add,pow_one]
  ring

end OMA.SixInterval


namespace OMA.SixInterval

def entries : List (ℕ × ℕ × ℕ × ℕ) := [(1, 11, 13, 31), (1, 11, 17, 68), (1, 11, 19, 50), (1, 11, 23, 248), (2, 11, 13, 7), (2, 11, 17, 7), (2, 11, 19, 7), (2, 11, 23, 7), (2, 11, 29, 27), (2, 11, 31, 27), (2, 11, 37, 27), (2, 11, 41, 27), (2, 11, 43, 27), (2, 11, 47, 27), (2, 11, 53, 60), (2, 11, 59, 27), (2, 11, 61, 60), (2, 11, 67, 60), (2, 11, 71, 60), (2, 11, 73, 60), (2, 13, 17, 16), (2, 13, 19, 19), (2, 13, 23, 19), (2, 13, 29, 28), (2, 13, 31, 37), (2, 13, 37, 37), (2, 13, 41, 37), (2, 13, 43, 37), (2, 13, 47, 37), (2, 17, 19, 16), (2, 17, 23, 16), (2, 17, 29, 45), (2, 17, 31, 24), (2, 17, 37, 44), (2, 19, 23, 19), (2, 19, 29, 19), (2, 19, 31, 47), (2, 23, 29, 19)]

def lower (u r s : ℕ) : ℕ :=
  match entries.find? (fun a => a.1 == u && a.2.1 == r && a.2.2.1 == s) with
  | none => 0
  | some a => a.2.2.2

private theorem entries_checked : (entries.all fun a => seedOK a.1 a.2.1 a.2.2.1 a.2.2.2) = true := by
  decide +kernel

theorem lower_checked {u r s : ℕ} (nonzero : 0 < lower u r s) :
    seedOK u r s (lower u r s) = true := by
  unfold lower at nonzero ⊢
  split at nonzero
  next => omega
  next a eq =>
    have hm := List.mem_of_find?_eq_some eq
    have hs := List.find?_some eq
    simp only [Bool.and_eq_true,beq_iff_eq] at hs
    rcases a with ⟨v,x,y,l⟩
    rcases hs with ⟨⟨rfl,rfl⟩,rfl⟩
    exact List.all_eq_true.mp entries_checked _ hm

end OMA.SixInterval


/- The gcd of a prefix sigma and twice the prefix remains a divisor of every
later deficit or excess. This permits verification of many whole two-prime tails. -/

open ArithmeticFunction
namespace OMA.SixSearch
open OMA.SixInterval OMA.SixInterval.H3

def bulk (L k s : ℕ) : Bool :=
  let g := (2*k).gcd s
  let d := 2*k-s
  let P := s-k
  decide (L ≤ g ∧ 4*k*L+2*L*d ≤ P*d ∧ 2*k*L+2*L*g ≤ P*g ∧ k+2*L ≤ 3*P)

private theorem scalar_bound {L g K P A p : ℕ} (hg : 0<g) (bound : p*g ≤ A*K)
    (room : A*K*L+2*L*g ≤ P*g) : p*L+2*L ≤ P := by
  apply (Nat.mul_le_mul_right_iff hg).mp
  calc
    (p*L+2*L)*g = p*g*L+2*L*g := by ring
    _ ≤ A*K*L+2*L*g := Nat.add_le_add_right (Nat.mul_le_mul_right L bound) _
    _ ≤ P*g := room

private theorem geom_ge_pow (p e : ℕ) : p^e ≤ geom p e :=
  Finset.single_le_sum (fun i _ => Nat.zero_le (p^i)) (Finset.mem_range.mpr (by omega))

private theorem prefix_divisor {n p e : ℕ} {pre tail : List (ℕ×ℕ)}
    (h : Actual n (pre ++ (p,e)::tail)) : p.Prime ∧ p.Coprime (factValue pre) := by
  have pr := h.factors (p,e) (List.mem_append_right _ (.head _))
  have cd := (factValid_append_split h.valid).2.2
  have dv : p ∣ factValue ((p,e)::tail) :=
    dvd_mul_of_dvd_left (dvd_pow_self p (by omega : e≠0)) _
  exact ⟨pr.1,(cd.coprime_dvd_right dv).symm⟩

theorem bulk_two {n p e q f L : ℕ} {pre : List (ℕ×ℕ)}
    (h : Actual n (pre ++ [(p,e),(q,f)])) (hc : n < 10^21)
    (hL : 0<L) (cover : GrowCover (factValue pre) L)
    (ok : bulk L (factValue pre) (factSigma pre) = true) : n.Pseudoperfect := by
  let k := factValue pre
  let s := factSigma pre
  let P := s-k
  let g := (2*k).gcd s
  let d := 2*k-s
  change decide (L≤g ∧ 4*k*L+2*L*d≤P*d ∧ 2*k*L+2*L*g≤P*g ∧ k+2*L≤3*P)=true at ok
  obtain ⟨Lg, roomP,roomQ,roomBig⟩ := of_decide_eq_true ok
  let pre' := pre++[(p,e)]
  have h' : Actual n (pre'++[(q,f)]) := by simpa [pre'] using h
  have hk' : factValue pre'=k*p^e := by simp [pre',factValue_append_factors,factValue,k]
  have hs' : factSigma pre'=s*geom p e := by simp [pre',factSigma_append,factSigma,s]
  have hv : factValid pre=true := (factValid_append_split h.valid).1
  have kp : 0<k := factValue_pos_of_valid hv
  have ky : sigma 1 k=s := sigmaFact pre hv
  have ks : k ≤ s := ky ▸ sigmaLower k
  have kd : s < 2*k := h.deficientPrefix (by simp)
  have dd : 0<d := Nat.sub_pos_of_lt kd
  have gg : 0<g := lt_of_lt_of_le hL Lg
  obtain ⟨pr,cp⟩ := prefix_divisor h
  obtain ⟨qr,cq⟩ := prefix_divisor h'
  have pq := (List.pairwise_cons.mp (List.pairwise_append.mp h.sorted).2.1).1 (q,f) (.head _)
  change p<q at pq
  have firstOdd := (h.factors (p,e) (List.mem_append_right _ (.head _))).2.1.not_two_dvd_nat
  have firstTwo := pr.two_le
  have p3 : 3≤p := by omega
  have pcap := (h.prefixBounds hc pr.two_le (by simp [pq.le])).2
  have psmall : p*d ≤ 4*k := by
    have he := prefixPrimeScalar kp pr.two_le (m:=2) (by decide) pcap
    change p*d < 2*k*2 at he
    omega
  have sp := scalar_bound dd psmall roomP
  have spacer : k+2*L ≤ p*P := roomBig.trans (Nat.mul_le_mul_right P p3)
  change GrowCover k L at cover
  have base : Cover k.properDivisors L (P-L) := by
    simpa only [GrowCover,properSum_eq_sigmaSub,ky,P] using cover
  have cv := coverPrimePowerScalar (e:=e) pr kp cp (ky.trans (Nat.sub_add_cancel ks).symm)
    hL (by omega : 2*L≤P) base (by omega : p*L+2*L≤P+1) (by omega : k+2*L≤p*P+1)
  let k' := factValue pre'
  let s' := factSigma pre'
  let P' := s'-k'
  have sk : sigma 1 k'=s' := sigmaFact _ (factValid_append_split h'.valid).1
  have ks' : k' ≤ s' := sk ▸ sigmaLower k'
  have def' : s'<2*k' := h'.deficientPrefix (by simp)
  have k'p : 0<k' := factValue_pos_of_valid (factValid_append_split h'.valid).1
  have vpos := pow_pos pr.pos e
  have ggK : g∣2*k' := by
    change g∣2*factValue pre'
    rw [hk',←Nat.mul_assoc]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  have ggS : g∣s' := by
    change g∣factSigma pre'
    rw [hs']
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
  have gd : g≤2*k'-s' := Nat.le_of_dvd (Nat.sub_pos_of_lt def') (Nat.dvd_sub ggK ggS)
  have qcap := (h'.prefixBounds hc qr.two_le (by simp)).2
  have qsmall : q*g ≤ 2*k' := by
    have he := prefixPrimeScalar k'p qr.two_le (m:=1) (by decide) qcap
    exact (Nat.mul_le_mul_left q gd).trans (by simpa [k'] using he.le)
  have pscale : P*p^e ≤ P' := by
    have mult := Nat.mul_le_mul_left s (geom_ge_pow p e)
    change (s-k)*p^e ≤ factSigma pre'-factValue pre'
    rw [hs',hk',Nat.sub_mul]
    omega
  have rq : 2*k'*L+2*L*g ≤ P'*g := by
    have mul := Nat.mul_le_mul_right (p^e) roomQ
    have small := Nat.le_mul_of_pos_right (2*L*g) vpos
    have big := Nat.mul_le_mul_right g pscale
    change 2*factValue pre'*L+2*L*g ≤ P'*g
    rw [hk']
    nlinarith only [mul,small,big]
  have sq := scalar_bound gg qsmall rq
  have spLarge : k'+2*L≤q*P' := by
    have mul := Nat.mul_le_mul_right (p^e) roomBig
    have small := Nat.le_mul_of_pos_right (2*L) vpos
    have big := Nat.mul_le_mul_left 3 pscale
    have final := Nat.mul_le_mul_right P' (by omega : 3≤q)
    change factValue pre'+2*L≤q*P'
    rw [hk']
    nlinarith only [mul,small,big,final]
  rw [←hk'] at cv
  have cv' : Cover k'.properDivisors L (P'-L) := by simpa only [P',k',s',sk] using cv
  have cf := coverPrimePowerScalar (e:=f) qr k'p cq (sk.trans (Nat.sub_add_cancel ks').symm)
    hL (by omega : 2*L≤P') cv' (by omega : q*L+2*L≤P'+1) (by omega : k'+2*L≤q*P'+1)
  have value : k'*q^f=n := by
    simpa only [k',factValue_append_factors,factValue,mul_one] using h'.value
  have sumval : s'*geom q f = sigma 1 n := by
    simpa only [s',factSigma_append,factSigma,mul_one] using h'.sigma_eq.symm
  rw [value] at cf
  have gn : g∣2*n := by rw [←value,←Nat.mul_assoc]; exact dvd_mul_of_dvd_left ggK _
  have gy : g∣sigma 1 n := sumval ▸ dvd_mul_of_dvd_left ggS _
  have ab : 2*n < sigma 1 n := by
    have aa := h.abundant
    unfold Nat.Abundant at aa
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self];omega
  have el := Nat.le_of_dvd (Nat.sub_pos_of_lt ab) (Nat.dvd_sub gy gn)
  have kn : k'≤n := value ▸ Nat.le_mul_of_pos_right _ (pow_pos qr.pos _)
  have Lk' : L≤k' := by
    have lr := Lg.trans gd
    omega
  apply pseudoOfExcessCover (E:=sigma 1 n-2*n) h.abundant.pos (fun _ hx => hx) cf
  all_goals omega

end OMA.SixSearch

open ArithmeticFunction

namespace OMA.SixSearch
open OMA.SixInterval OMA.SixInterval.H3

/-- The size limit bounds the last prime even if the persistent gcd is small. -/
theorem upper_last_from_cap {b B k K q f L m H : ℕ} (hb : 0<b) (hm : 0 < m)
    (bm : b*m ≤ k) (Pm : B*m ≤ K) (qpos : 0<q) (fpos : 0<f)
    (limit : k*q^f ≤ H) (room : H*L+2*L*(b*m) ≤ (B*m)*(b*m)) :
    q*L+2*L ≤ K := by
  have qf : q≤q^f := by
    simpa using Nat.pow_le_pow_right qpos (show 1≤f by omega)
  have fit : (b*m)*q ≤ H := (Nat.mul_le_mul bm qf).trans limit
  apply (Nat.mul_le_mul_right_iff (Nat.mul_pos hb hm)).mp
  calc
    (q*L+2*L)*(b*m) = (b*m*q)*L + 2*L*(b*m) := by ring
    _ ≤ H*L+2*L*(b*m) := Nat.add_le_add_right (Nat.mul_le_mul_right L fit) _
    _ ≤ (B*m)*(b*m) := room
    _ ≤ K*(b*m) := Nat.mul_le_mul_right _ Pm

/-- The divisor sum of a prefix divides the divisor sum of the actual number. -/
theorem prefix_sigma_dvd {n : ℕ} {pre tail : List (ℕ×ℕ)} (h : Actual n (pre++tail)) :
    factSigma pre ∣ sigma 1 n := by
  rw [h.sigma_eq,factSigma_append]
  exact dvd_mul_right _ _

theorem odd_value (fs : List (ℕ×ℕ)) (ho : ∀a∈fs, Odd a.1) : Odd (factValue fs) := by
  induction fs with
  | nil => simp [factValue]
  | cons a fs ih =>
    rcases a with ⟨p,e⟩
    exact ((ho (p,e) (.head _)).pow).mul (ih (fun b hb => ho b (.tail _ hb)))

theorem excess_mod_four {n s y E:ℕ} (odd : Odd n) (div : s∣y) (four : 4∣s)
    (excess : 2*n+E=y) : E%4=2 := by
  obtain ⟨j,jh⟩ := four.trans div
  obtain ⟨a,ha⟩ := odd
  omega

def lowBits (u r s L : ℕ) : ℕ :=
  let fs := shape u r s
  (seedBits ((firstFourDivList fs).filter (· < factValue fs)))%2^L

theorem lowBits_sound {u r s L z : ℕ} (h : seedOK u r s L = true)
    (bit : (lowBits u r s L).testBit z = true) :
    ∃ T ⊆ (3^u*7*r*s).properDivisors, T.sum id=z := by
  simp only [seedOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨v,nd⟩, _⟩,_⟩,_⟩,_⟩,_⟩ := h
  simp only [lowBits,Nat.testBit_mod_two_pow,Bool.and_eq_true] at bit
  obtain ⟨T,sub,hs⟩ := seedBits_sound nd bit.2
  refine ⟨T,?_,hs⟩
  intro j hj
  obtain ⟨mem,lt⟩ := List.mem_filter.mp (List.mem_toFinset.mp (sub hj))
  have hd := List.mem_toFinset.mpr mem
  rw [firstFourDivList_eq,firstFourDivs_eq v] at hd
  have m : factValue (shape u r s)=3^u*7*r*s := by simp [shape,factValue,Nat.mul_assoc]
  rw [←m]
  exact Nat.mem_properDivisors.mpr ⟨(Nat.mem_divisors.mp hd).1,of_decide_eq_true lt⟩

def smallOK (M L g s : ℕ) : Bool :=
  (List.range L).all fun E =>
    E==0 || E%g != 0 || (s%4==0 && E%4 != 2) || M.testBit E

theorem smallOK_sound {M L g s E : ℕ} (h : smallOK M L g s = true)
    (pos : 0<E) (lo : E<L) (dvd : g∣E) (mod4 : 4∣s → E%4=2) : M.testBit E = true := by
  have test := List.all_eq_true.mp h E (List.mem_range.mpr lo)
  have n0 : E≠0 := by omega
  have eq := Nat.mod_eq_zero_of_dvd dvd
  by_cases f : 4∣s
  · simpa [n0,eq,Nat.mod_eq_zero_of_dvd f,mod4 f] using test
  · have rem : s%4≠0 := fun hh => f (Nat.dvd_of_mod_eq_zero hh)
    simpa [n0,eq,rem] using test

end OMA.SixSearch

open ArithmeticFunction
namespace OMA.SixSearch
open OMA.SixInterval OMA.SixInterval.H3

theorem pseudo_from_small_seed {n m E : ℕ} (ab : n.Abundant) (dvd : m∣n)
    (eq : 2*n+E=sigma 1 n) (rep : ∃ T⊆m.properDivisors, T.sum id=E) : n.Pseudoperfect := by
  have included : m.properDivisors ⊆ n.properDivisors := by
    intro i hi
    obtain ⟨d,l⟩ := Nat.mem_properDivisors.mp hi
    exact Nat.mem_properDivisors.mpr ⟨d.trans dvd,l.trans_le (Nat.le_of_dvd ab.pos dvd)⟩
  apply pseudoOfExcessCover (D:=m.properDivisors) (L:=E) (H:=E) ab.pos included ?_
    eq.symm le_rfl le_rfl
  intro z lo hi
  have : z=E := by omega
  simpa only [this] using rep

theorem first_remaining_lower {n p e q f t : ℕ} {pre : List (ℕ×ℕ)}
    (h : Actual n (pre ++ [(p,e),(q,f)])) (cap:n<10^21) (tlt:t<p) :
    max (t+1) (factSigma pre/(2*factValue pre-factSigma pre)+1) ≤ p := by
  have ie := (h.factors (p,e) (List.mem_append_right _ (.head _))).2.2
  have inequality := (h.partialBounds cap (u:=1) (show 1≤e by omega) (Or.inr (by simp))).2
  have ds := h.deficientPrefix (by simp)
  have D : 0<2*factValue pre-factSigma pre := Nat.sub_pos_of_lt ds
  have geo : geom p 1=p+1 := by simp [geom,Finset.sum_range_succ,Nat.add_comm]
  rw [pow_one,geo] at inequality
  have ub : factSigma pre / (2*factValue pre-factSigma pre)<p := by
    apply (Nat.div_lt_iff_lt_mul D).mpr
    rw [Nat.mul_sub]
    have ss := Nat.mul_le_mul_left p ds.le
    have direct : p*factSigma pre+factSigma pre < p*(2*factValue pre) := by
      nlinarith only [inequality]
    omega
  exact max_le (by omega) (by omega)

end OMA.SixSearch

namespace OMA.SixSearch
open OMA.SixInterval OMA.SixInterval.H3

def smallSeeds : List (ℕ×ℕ×ℕ×ℕ×ℕ) := [(1, 11, 13, 31, 1006632347), (1, 11, 17, 68, 147573952588527099291), (1, 11, 19, 50, 492581209038235), (1, 11, 23, 248, 226156424291633194186662067672329652713243134068675941595415365488288259483), (2, 11, 13, 7, 27), (2, 11, 17, 7, 27), (2, 11, 19, 7, 27), (2, 11, 23, 7, 27), (2, 11, 29, 27, 67108763), (2, 11, 31, 27, 67108763), (2, 11, 37, 27, 67108763), (2, 11, 41, 27, 67108763), (2, 11, 43, 27, 67108763), (2, 11, 47, 27, 67108763), (2, 11, 53, 60, 576460752236314523), (2, 11, 59, 27, 67108763), (2, 11, 61, 60, 576460752236314523), (2, 11, 67, 60, 576460752236314523), (2, 11, 71, 60, 576460752236314523), (2, 11, 73, 60, 576460752236314523), (2, 13, 17, 16, 32667), (2, 13, 19, 19, 229275), (2, 13, 23, 19, 229275), (2, 13, 29, 28, 133922715), (2, 13, 31, 37, 68584963995), (2, 13, 37, 37, 68584963995), (2, 13, 41, 37, 68584963995), (2, 13, 43, 37, 68584963995), (2, 13, 47, 37, 68584963995), (2, 17, 19, 16, 16283), (2, 17, 23, 16, 16283), (2, 17, 29, 45, 8761724845979), (2, 17, 31, 24, 8339355), (2, 17, 37, 44, 8761724845979), (2, 19, 23, 19, 212891), (2, 19, 29, 19, 212891), (2, 19, 31, 47, 35184371777435), (2, 23, 29, 19, 212891)]

def seedLow (u r t : ℕ) : ℕ :=
  match smallSeeds.find? (fun a => a.1 == u && a.2.1 == r && a.2.2.1 == t) with
  | none => 0
  | some a => a.2.2.2.2

private theorem seeds_low_checked : (smallSeeds.all fun a =>
    a.2.2.2.2 == lowBits a.1 a.2.1 a.2.2.1 (lower a.1 a.2.1 a.2.2.1)) = true := by
  decide +kernel

theorem seedLow_sound {u r t z : ℕ} (hit : (seedLow u r t).testBit z=true) :
    (lowBits u r t (lower u r t)).testBit z=true := by
  unfold seedLow at hit
  split at hit
  next => simp at hit
  next a eq =>
    have hm := List.mem_of_find?_eq_some eq
    have hs := List.find?_some eq
    simp only [Bool.and_eq_true,beq_iff_eq] at hs
    rcases a with ⟨v,x,y,l,b⟩
    rcases hs with ⟨⟨rfl,rfl⟩,rfl⟩
    have e := List.all_eq_true.mp seeds_low_checked _ hm
    change (b == lowBits _ _ _ (lower _ _ _))=true at e
    simpa only [eq_of_beq e] using hit

end OMA.SixSearch

open ArithmeticFunction
namespace OMA.SixSearch
open OMA.SixInterval OMA.SixInterval.H3

def capLarge (L m k s : ℕ) : Bool :=
  let g := (2*k).gcd s
  let d := 2*k-s
  let P := s-k
  decide (4*k*L+2*L*d≤P*d ∧
    (2*k*L+2*L*g≤P*g ∨ 10^21*L+2*L*(k*m)≤(P*m)*(k*m)) ∧ k+2*L≤3*P)

private theorem scalar_bound_cap {L g K P A p : ℕ} (hg : 0<g) (bound : p*g ≤ A*K)
    (room : A*K*L+2*L*g ≤ P*g) : p*L+2*L ≤ P := by
  apply (Nat.mul_le_mul_right_iff hg).mp
  calc
    (p*L+2*L)*g = p*g*L+2*L*g := by ring
    _ ≤ A*K*L+2*L*g := Nat.add_le_add_right (Nat.mul_le_mul_right L bound) _
    _ ≤ P*g := room

private theorem geom_ge_pow_cap (p e : ℕ) : p^e ≤ geom p e :=
  Finset.single_le_sum (fun i _ => Nat.zero_le (p^i)) (Finset.mem_range.mpr (by omega))

private theorem prefix_divisor_cap {n p e : ℕ} {pre tail : List (ℕ×ℕ)}
    (h : Actual n (pre ++ (p,e)::tail)) : p.Prime ∧ p.Coprime (factValue pre) := by
  have pr := h.factors (p,e) (List.mem_append_right _ (.head _))
  have cd := (factValid_append_split h.valid).2.2
  have dv : p ∣ factValue ((p,e)::tail) :=
    dvd_mul_of_dvd_left (dvd_pow_self p (by omega : e≠0)) _
  exact ⟨pr.1,(cd.coprime_dvd_right dv).symm⟩

theorem bulk_cap_two {n p e q f L m : ℕ} {pre : List (ℕ×ℕ)}
    (h : Actual n (pre ++ [(p,e),(q,f)])) (hc : n < 10^21)
    (hL : 0<L) (cover : GrowCover (factValue pre) L)
    (mpos : 0 < m) (mp : m≤p)
    (low : ∀ E, 0<E → E<L → 2*n+E=sigma 1 n → n.Pseudoperfect)
    (ok : capLarge L m (factValue pre) (factSigma pre) = true) : n.Pseudoperfect := by
  let k := factValue pre
  let s := factSigma pre
  let P := s-k
  let g := (2*k).gcd s
  let d := 2*k-s
  change decide (4*k*L+2*L*d≤P*d ∧
    (2*k*L+2*L*g≤P*g ∨ 10^21*L+2*L*(k*m)≤(P*m)*(k*m)) ∧ k+2*L≤3*P)=true at ok
  obtain ⟨roomP,roomQ,roomBig⟩ := of_decide_eq_true ok
  let pre' := pre++[(p,e)]
  have h' : Actual n (pre'++[(q,f)]) := by simpa [pre'] using h
  have hk' : factValue pre'=k*p^e := by simp [pre',factValue_append_factors,factValue,k]
  have hs' : factSigma pre'=s*geom p e := by simp [pre',factSigma_append,factSigma,s]
  have hv : factValid pre=true := (factValid_append_split h.valid).1
  have kp : 0<k := factValue_pos_of_valid hv
  have ky : sigma 1 k=s := sigmaFact pre hv
  have ks : k ≤ s := ky ▸ sigmaLower k
  have kd : s < 2*k := h.deficientPrefix (by simp)
  have dd : 0<d := Nat.sub_pos_of_lt kd
  have gg : 0<g := Nat.gcd_pos_of_pos_left _ (by positivity : 0<2*k)
  obtain ⟨pr,cp⟩ := prefix_divisor_cap h
  obtain ⟨qr,cq⟩ := prefix_divisor_cap h'
  have pq := (List.pairwise_cons.mp (List.pairwise_append.mp h.sorted).2.1).1 (q,f) (.head _)
  change p<q at pq
  have firstOdd := (h.factors (p,e) (List.mem_append_right _ (.head _))).2.1.not_two_dvd_nat
  have firstTwo := pr.two_le
  have p3 : 3≤p := by omega
  have pcap := (h.prefixBounds hc pr.two_le (by simp [pq.le])).2
  have psmall : p*d ≤ 4*k := by
    have he := prefixPrimeScalar kp pr.two_le (m:=2) (by decide) pcap
    change p*d < 2*k*2 at he
    omega
  have sp := scalar_bound_cap dd psmall roomP
  have spacer : k+2*L ≤ p*P := roomBig.trans (Nat.mul_le_mul_right P p3)
  change GrowCover k L at cover
  have base : Cover k.properDivisors L (P-L) := by
    simpa only [GrowCover,properSum_eq_sigmaSub,ky,P] using cover
  have cv := coverPrimePowerScalar (e:=e) pr kp cp (ky.trans (Nat.sub_add_cancel ks).symm)
    hL (by omega : 2*L≤P) base (by omega : p*L+2*L≤P+1) (by omega : k+2*L≤p*P+1)
  let k' := factValue pre'
  let s' := factSigma pre'
  let P' := s'-k'
  have sk : sigma 1 k'=s' := sigmaFact _ (factValid_append_split h'.valid).1
  have ks' : k' ≤ s' := sk ▸ sigmaLower k'
  have def' : s'<2*k' := h'.deficientPrefix (by simp)
  have k'p : 0<k' := factValue_pos_of_valid (factValid_append_split h'.valid).1
  have vpos := pow_pos pr.pos e
  have ggK : g∣2*k' := by
    change g∣2*factValue pre'
    rw [hk',←Nat.mul_assoc]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  have ggS : g∣s' := by
    change g∣factSigma pre'
    rw [hs']
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
  have gd : g≤2*k'-s' := Nat.le_of_dvd (Nat.sub_pos_of_lt def') (Nat.dvd_sub ggK ggS)
  have qcap := (h'.prefixBounds hc qr.two_le (by simp)).2
  have qsmall : q*g ≤ 2*k' := by
    have he := prefixPrimeScalar k'p qr.two_le (m:=1) (by decide) qcap
    exact (Nat.mul_le_mul_left q gd).trans (by simpa [k'] using he.le)
  have pscale : P*p^e ≤ P' := by
    have mult := Nat.mul_le_mul_left s (geom_ge_pow_cap p e)
    change (s-k)*p^e ≤ factSigma pre'-factValue pre'
    rw [hs',hk',Nat.sub_mul]
    omega
  have sq : q*L+2*L≤P' := by
    rcases roomQ with roomQ|roomQ
    · apply scalar_bound_cap gg qsmall
      have mul := Nat.mul_le_mul_right (p^e) roomQ
      have small := Nat.le_mul_of_pos_right (2*L*g) vpos
      have big := Nat.mul_le_mul_right g pscale
      change 2*factValue pre'*L+2*L*g ≤ P'*g
      rw [hk']
      nlinarith only [mul,small,big]
    · have pe := (h.factors (p,e) (List.mem_append_right _ (.head _))).2.2
      have qe := (h'.factors (q,f) (List.mem_append_right _ (.head _))).2.2
      have p_e : p≤p^e := by simpa using (Nat.pow_le_pow_right pr.pos (show 1≤e by omega))
      have bound : m≤p^e := mp.trans p_e
      have lowerK : k*m≤k' := by
        rw [show k'=factValue pre' from rfl,hk']
        exact Nat.mul_le_mul_left _ bound
      have upperK : k'*q^f≤10^21 := by
        simpa only [k',factValue_append_factors,factValue,mul_one] using h'.value.le.trans hc.le
      exact upper_last_from_cap (b:=k) (B:=P) kp mpos lowerK
        ((Nat.mul_le_mul_left _ bound).trans pscale) qr.pos qe upperK roomQ
  have spLarge : k'+2*L≤q*P' := by
    have mul := Nat.mul_le_mul_right (p^e) roomBig
    have small := Nat.le_mul_of_pos_right (2*L) vpos
    have big := Nat.mul_le_mul_left 3 pscale
    have final := Nat.mul_le_mul_right P' (by omega : 3≤q)
    change factValue pre'+2*L≤q*P'
    rw [hk']
    nlinarith only [mul,small,big,final]
  rw [←hk'] at cv
  have cv' : Cover k'.properDivisors L (P'-L) := by simpa only [P',k',s',sk] using cv
  have cf := coverPrimePowerScalar (e:=f) qr k'p cq (sk.trans (Nat.sub_add_cancel ks').symm)
    hL (by omega : 2*L≤P') cv' (by omega : q*L+2*L≤P'+1) (by omega : k'+2*L≤q*P'+1)
  have value : k'*q^f=n := by
    simpa only [k',factValue_append_factors,factValue,mul_one] using h'.value
  have sumval : s'*geom q f = sigma 1 n := by
    simpa only [s',factSigma_append,factSigma,mul_one] using h'.sigma_eq.symm
  rw [value] at cf
  have gn : g∣2*n := by rw [←value,←Nat.mul_assoc]; exact dvd_mul_of_dvd_left ggK _
  have gy : g∣sigma 1 n := sumval ▸ dvd_mul_of_dvd_left ggS _
  have ab : 2*n < sigma 1 n := by
    have aa := h.abundant
    unfold Nat.Abundant at aa
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self];omega
  have el := Nat.le_of_dvd (Nat.sub_pos_of_lt ab) (Nat.dvd_sub gy gn)
  have kn : k'≤n := value ▸ Nat.le_mul_of_pos_right _ (pow_pos qr.pos _)
  by_cases wide : L ≤ sigma 1 n-2*n
  · have lK : L≤k' := by
      have top := factValue_pos_of_valid (factValid_append_split h'.valid).1
      change 0<factValue pre' at top
      have xx : P' < k' := by dsimp [P']; omega
      omega
    apply pseudoOfExcessCover (E:=sigma 1 n-2*n) h.abundant.pos (fun _ hx => hx) cf
    all_goals omega
  · exact low (sigma 1 n-2*n) (Nat.sub_pos_of_lt ab) (Nat.lt_of_not_ge wide) (by omega)
end OMA.SixSearch


namespace OMA.SixSearch
open OMA.SixInterval OMA.SixInterval.H3

def tailCut (v r k s : ℕ) (ps : List ℕ) : Bool :=
  let z := minRest12 v r ps
  cut12 k s z.1 z.2

def afterFive (v L k s p x y : ℕ) (ps : List ℕ) : Bool :=
  tailCut v 1 x y ps ||
    (scalarRange L k s p p && terminalOK L x y (ps.headD v))

namespace Opt

private theorem rest_one (v : ℕ) (ps : List ℕ) :
    minRest12 v 1 ps = (ps.headD v,ps.headD v-1) := by
  cases ps <;> simp [minRest12]

/-- The new k and σ(k) are updated directly, with the fifth-prime interval
test constant along the exponents. The outer cap test already passed. -/
def descend (s p q L : ℕ) (scalar : Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel+1, x, y =>
    let xx := x*p
    let yy := y*p+s
    let twice := 2*xx
    if 10^21 ≤ xx*q ∨ twice ≤ yy then true else
      (decide (yy*q ≤ twice*(q-1)) || (scalar && terminalOK L xx yy q)) &&
      descend s p q L scalar fuel xx yy

private theorem descend_eq (v L k s p e z g fuel : ℕ) (ps : List ℕ) :
    descend s p (ps.headD v) L (scalarRange L k s p p) fuel (k*z) (s*g) =
    powers12 k s p (ps.headD v) (fun _ x y => afterFive v L k s p x y ps) fuel e z g := by
  induction fuel generalizing z g e with
  | zero => rfl
  | succ f ih =>
    simp only [descend,powers12]
    have hmul : k*z*p=k*(z*p) := Nat.mul_assoc ..
    have hsum : s*g*p+s=s*(g*p+1) := by ring
    rw [hmul, hsum]
    split
    · rfl
    · rename_i good
      have cap : ¬10^21≤k*(z*p)*ps.headD v := fun h => good (.inl h)
      rw [ih (e+1) (z*p) (g*p+1)]
      simp only [afterFive,tailCut,rest_one,cut12,cap,false_or]

def fifth (v L k s : ℕ) : List ℕ → Bool
  | [] => cut12 k s (v^2) ((v-1)^2)
  | p :: ps =>
    let q := ps.headD v
    cut12 k s (p*q) ((p-1)*(q-1)) ||
      (descend s p q L (scalarRange L k s p p) 48 k s && fifth v L k s ps)

theorem fifth_eq (v L k s : ℕ) (ps : List ℕ) :
    fifth v L k s ps = primes12 v 1 k s (fun p _ x y ps => afterFive v L k s p x y ps) ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [fifth,primes12,rest_one,ih]
    have h := descend_eq v L k s p 0 1 1 48 ps
    simpa only [mul_one] using congrArg
      (fun z => cut12 k s (p*ps.headD v) ((p-1)*(ps.headD v-1)) ||
        (z && primes12 v 1 k s (fun p _ x y ps => afterFive v L k s p x y ps) ps)) h


end Opt

def capBranch (u r t L k s : ℕ) : Bool :=
  let m := max (t+1) (s/(2*k-s)+1)
  capLarge L m k s &&
     (decide (L ≤ (2*k).gcd s) || smallOK (seedLow u r t) L ((2*k).gcd s) s)

def afterFour (v u r t k s : ℕ) (ps : List ℕ) : Bool :=
  tailCut v 2 k s ps || (let L := lower u r t
    decide (0<L) && (bulk L k s || capBranch u r t L k s || Opt.fifth v L k s ps))

theorem afterFour_spec (v u r t k s : ℕ) (ps : List ℕ) :
    afterFour v u r t k s ps = (
  tailCut v 2 k s ps || (let L := lower u r t
    decide (0<L) && (bulk L k s || capBranch u r t L k s || primes12 v 1 k s (fun p _ x y ps => afterFive v L k s p x y ps) ps))) := by
  simp only [afterFour,Opt.fifth_eq]

def afterThree (v u r k s : ℕ) (ps : List ℕ) : Bool :=
  primes12 v 2 k s (fun t _ x y ps => afterFour v u r t x y ps) ps

def afterTwo (v u k s : ℕ) (ps : List ℕ) : Bool :=
  primes12 v 3 k s (fun r _ x y ps => (u==1 && r != 11) || afterThree v u r x y ps) ps

def root (v e : ℕ) (ps : List ℕ) : Bool :=
  primes12 v 4 (3^e) (geomExec 3 e) (fun p _ x y ps => p != 7 || afterTwo v (min 2 e) x y ps) ps

end OMA.SixSearch


namespace OMA.SixAtlas
open OMA.SixInterval.H3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def factorialBound : ℕ := 92123311177148631446646508850477857445965230056246676824449799119102436486191777107120102718165749578331683514499219637028143436235459949422279721299999342512208868556011858335806411676948651905233131045572427955543406304560890775554108926577511097947061835936990377256252021020213732902517553729474185158732281285860019400398265038636894609948101518542666555738140487271373780036453646943966310833635567915201108044823956479393404027997027048554303603914967766323743610623715805180237881152264476575632822678323003026732076528602548125931929600000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem factorialBound_eq : factorialBound = Nat.factorial 301 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def primeFilter (n : ℕ) : Bool :=
  if n ≤ 301 then decide n.Prime else n.gcd factorialBound == 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem primeFilter_of_prime {p : ℕ} (hp : p.Prime) : primeFilter p = true := by
  by_cases h : p ≤ 301
  · simp [primeFilter, h, hp]
  simp only [primeFilter, h, if_false, beq_iff_eq, factorialBound_eq]
  exact hp.coprime_iff_not_dvd.mpr (fun hd => h (hp.dvd_factorial.mp hd))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem atlasRange (a k : ℕ) : Atlas a (a+k) ((List.range' a k).filter primeFilter) := by
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro p hp hl hh
    exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨hl, hh⟩, primeFilter_of_prime hp⟩
  · exact (List.pairwise_lt_range' 1 (by decide)).filter _
  · intro p hp
    exact List.mem_range'_1.mp (List.mem_filter.mp hp).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem atlasJoin {a b c : ℕ} {xs ys : List ℕ}
    (left : Atlas a b xs) (right : Atlas b c ys) : Atlas a c (xs++ys) := by
  refine ⟨left.le_sentinel.trans right.le_sentinel, ?_, ?_, ?_⟩
  · intro p hp hl hh
    by_cases h : p < b
    · exact List.mem_append_left _ (left.complete p hp hl h)
    · exact List.mem_append_right _ (right.complete p hp (by omega) hh)
  · exact List.pairwise_append.mpr ⟨left.sorted, right.sorted, fun i hi j hj =>
      (left.bounds i hi).2.trans_le (right.bounds j hj).1⟩
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact ⟨(left.bounds p h).1, (left.bounds p h).2.trans_le right.le_sentinel⟩
    · exact ⟨left.le_sentinel.trans (right.bounds p h).1, (right.bounds p h).2⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part0 : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert0 : Atlas 7 311 part0 := by
  have h : part0 = (List.range' 7 304).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 7 304

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part1 : List ℕ := [311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert1 : Atlas 311 683 part1 := by
  have h : part1 = (List.range' 311 372).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 311 372

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part2 : List ℕ := [683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert2 : Atlas 683 1097 part2 := by
  have h : part2 = (List.range' 683 414).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 683 414

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part3 : List ℕ := [1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert3 : Atlas 1097 1549 part3 := by
  have h : part3 = (List.range' 1097 452).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 1097 452

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part4 : List ℕ := [1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert4 : Atlas 1549 2003 part4 := by
  have h : part4 = (List.range' 1549 454).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 1549 454

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part5 : List ℕ := [2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert5 : Atlas 2003 2459 part5 := by
  have h : part5 = (List.range' 2003 456).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 2003 456

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part6 : List ℕ := [2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert6 : Atlas 2459 2939 part6 := by
  have h : part6 = (List.range' 2459 480).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 2459 480

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part7 : List ℕ := [2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert7 : Atlas 2939 3461 part7 := by
  have h : part7 = (List.range' 2939 522).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 2939 522

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part8 : List ℕ := [3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert8 : Atlas 3461 3923 part8 := by
  have h : part8 = (List.range' 3461 462).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 3461 462

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part9 : List ℕ := [3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert9 : Atlas 3923 4447 part9 := by
  have h : part9 = (List.range' 3923 524).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 3923 524

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part10 : List ℕ := [4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert10 : Atlas 4447 4967 part10 := by
  have h : part10 = (List.range' 4447 520).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 4447 520

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part11 : List ℕ := [4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert11 : Atlas 4967 5479 part11 := by
  have h : part11 = (List.range' 4967 512).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 4967 512

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part12 : List ℕ := [5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert12 : Atlas 5479 6007 part12 := by
  have h : part12 = (List.range' 5479 528).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 5479 528

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part13 : List ℕ := [6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert13 : Atlas 6007 6529 part13 := by
  have h : part13 = (List.range' 6007 522).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 6007 522

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part14 : List ℕ := [6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert14 : Atlas 6529 7027 part14 := by
  have h : part14 = (List.range' 6529 498).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 6529 498

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part15 : List ℕ := [7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert15 : Atlas 7027 7589 part15 := by
  have h : part15 = (List.range' 7027 562).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 7027 562

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part16 : List ℕ := [7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert16 : Atlas 7589 8161 part16 := by
  have h : part16 = (List.range' 7589 572).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 7589 572

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part17 : List ℕ := [8161, 8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert17 : Atlas 8161 8699 part17 := by
  have h : part17 = (List.range' 8161 538).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 8161 538

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part18 : List ℕ := [8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert18 : Atlas 8699 9227 part18 := by
  have h : part18 = (List.range' 8699 528).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 8699 528

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part19 : List ℕ := [9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9743, 9749]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert19 : Atlas 9227 9767 part19 := by
  have h : part19 = (List.range' 9227 540).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 9227 540

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part20 : List ℕ := [9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973, 10007, 10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111, 10133, 10139, 10141, 10151, 10159, 10163, 10169, 10177, 10181, 10193, 10211, 10223, 10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert20 : Atlas 9767 10303 part20 := by
  have h : part20 = (List.range' 9767 536).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 9767 536

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part21 : List ℕ := [10303, 10313, 10321, 10331, 10333, 10337, 10343, 10357, 10369, 10391, 10399, 10427, 10429, 10433, 10453, 10457, 10459, 10463, 10477, 10487, 10499, 10501, 10513, 10529, 10531, 10559, 10567, 10589, 10597, 10601, 10607, 10613, 10627, 10631, 10639, 10651, 10657, 10663, 10667, 10687, 10691, 10709, 10711, 10723, 10729, 10733, 10739, 10753, 10771, 10781, 10789, 10799, 10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert21 : Atlas 10303 10889 part21 := by
  have h : part21 = (List.range' 10303 586).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 10303 586

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part22 : List ℕ := [10889, 10891, 10903, 10909, 10937, 10939, 10949, 10957, 10973, 10979, 10987, 10993, 11003, 11027, 11047, 11057, 11059, 11069, 11071, 11083, 11087, 11093, 11113, 11117, 11119, 11131, 11149, 11159, 11161, 11171, 11173, 11177, 11197, 11213, 11239, 11243, 11251, 11257, 11261, 11273, 11279, 11287, 11299, 11311, 11317, 11321, 11329, 11351, 11353, 11369, 11383, 11393, 11399, 11411, 11423, 11437, 11443, 11447, 11467, 11471]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert22 : Atlas 10889 11483 part22 := by
  have h : part22 = (List.range' 10889 594).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 10889 594

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part23 : List ℕ := [11483, 11489, 11491, 11497, 11503, 11519, 11527, 11549, 11551, 11579, 11587, 11593, 11597, 11617, 11621, 11633, 11657, 11677, 11681, 11689, 11699, 11701, 11717, 11719, 11731, 11743, 11777, 11779, 11783, 11789, 11801, 11807, 11813, 11821, 11827, 11831, 11833, 11839, 11863, 11867, 11887, 11897, 11903, 11909, 11923, 11927, 11933, 11939, 11941, 11953, 11959, 11969, 11971, 11981, 11987, 12007, 12011, 12037, 12041, 12043]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert23 : Atlas 11483 12049 part23 := by
  have h : part23 = (List.range' 11483 566).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 11483 566

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part24 : List ℕ := [12049, 12071, 12073, 12097, 12101, 12107, 12109, 12113, 12119, 12143, 12149, 12157, 12161, 12163, 12197, 12203, 12211, 12227, 12239, 12241, 12251, 12253, 12263, 12269, 12277, 12281, 12289, 12301, 12323, 12329, 12343, 12347, 12373, 12377, 12379, 12391, 12401, 12409, 12413, 12421, 12433, 12437, 12451, 12457, 12473, 12479, 12487, 12491, 12497, 12503, 12511, 12517, 12527, 12539, 12541, 12547, 12553, 12569, 12577, 12583]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert24 : Atlas 12049 12589 part24 := by
  have h : part24 = (List.range' 12049 540).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 12049 540

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part25 : List ℕ := [12589, 12601, 12611, 12613, 12619, 12637, 12641, 12647, 12653, 12659, 12671, 12689, 12697, 12703, 12713, 12721, 12739, 12743, 12757, 12763, 12781, 12791, 12799, 12809, 12821, 12823, 12829, 12841, 12853, 12889, 12893, 12899, 12907, 12911, 12917, 12919, 12923, 12941, 12953, 12959, 12967, 12973, 12979, 12983, 13001, 13003, 13007, 13009, 13033, 13037, 13043, 13049, 13063, 13093, 13099, 13103, 13109, 13121, 13127, 13147]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert25 : Atlas 12589 13151 part25 := by
  have h : part25 = (List.range' 12589 562).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 12589 562

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part26 : List ℕ := [13151, 13159, 13163, 13171, 13177, 13183, 13187, 13217, 13219, 13229, 13241, 13249, 13259, 13267, 13291, 13297, 13309, 13313, 13327, 13331, 13337, 13339, 13367, 13381, 13397, 13399, 13411, 13417, 13421, 13441, 13451, 13457, 13463, 13469, 13477, 13487, 13499, 13513, 13523, 13537, 13553, 13567, 13577, 13591, 13597, 13613, 13619, 13627, 13633, 13649, 13669, 13679, 13681, 13687, 13691, 13693, 13697, 13709, 13711, 13721]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert26 : Atlas 13151 13723 part26 := by
  have h : part26 = (List.range' 13151 572).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 13151 572

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part27 : List ℕ := [13723, 13729, 13751, 13757, 13759, 13763, 13781, 13789, 13799, 13807, 13829, 13831, 13841, 13859, 13873, 13877, 13879, 13883, 13901, 13903, 13907, 13913, 13921, 13931, 13933, 13963, 13967, 13997, 13999, 14009, 14011, 14029, 14033, 14051, 14057, 14071, 14081, 14083, 14087, 14107, 14143, 14149, 14153, 14159, 14173, 14177, 14197, 14207, 14221, 14243, 14249, 14251, 14281, 14293, 14303, 14321, 14323, 14327, 14341, 14347]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert27 : Atlas 13723 14369 part27 := by
  have h : part27 = (List.range' 13723 646).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 13723 646

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part28 : List ℕ := [14369, 14387, 14389, 14401, 14407, 14411, 14419, 14423, 14431, 14437, 14447, 14449, 14461, 14479, 14489, 14503, 14519, 14533, 14537, 14543, 14549, 14551, 14557, 14561, 14563, 14591, 14593, 14621, 14627, 14629, 14633, 14639, 14653, 14657, 14669, 14683, 14699, 14713, 14717, 14723, 14731, 14737, 14741, 14747, 14753, 14759, 14767, 14771, 14779, 14783, 14797, 14813, 14821, 14827, 14831, 14843, 14851, 14867, 14869, 14879]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert28 : Atlas 14369 14887 part28 := by
  have h : part28 = (List.range' 14369 518).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 14369 518

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part29 : List ℕ := [14887, 14891, 14897, 14923, 14929, 14939, 14947, 14951, 14957, 14969, 14983, 15013, 15017, 15031, 15053, 15061, 15073, 15077, 15083, 15091, 15101, 15107, 15121, 15131, 15137, 15139, 15149, 15161, 15173, 15187, 15193, 15199, 15217, 15227, 15233, 15241, 15259, 15263, 15269, 15271, 15277, 15287, 15289, 15299, 15307, 15313, 15319, 15329, 15331, 15349, 15359, 15361, 15373, 15377, 15383, 15391, 15401, 15413, 15427, 15439]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert29 : Atlas 14887 15443 part29 := by
  have h : part29 = (List.range' 14887 556).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 14887 556

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part30 : List ℕ := [15443, 15451, 15461, 15467, 15473, 15493, 15497, 15511, 15527, 15541, 15551, 15559, 15569, 15581, 15583, 15601, 15607, 15619, 15629, 15641, 15643, 15647, 15649, 15661, 15667, 15671, 15679, 15683, 15727, 15731, 15733, 15737, 15739, 15749, 15761, 15767, 15773, 15787, 15791, 15797, 15803, 15809, 15817, 15823, 15859, 15877, 15881, 15887, 15889, 15901, 15907, 15913, 15919, 15923, 15937, 15959, 15971, 15973, 15991, 16001]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert30 : Atlas 15443 16007 part30 := by
  have h : part30 = (List.range' 15443 564).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 15443 564

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part31 : List ℕ := [16007, 16033, 16057, 16061, 16063, 16067, 16069, 16073, 16087, 16091, 16097, 16103, 16111, 16127, 16139, 16141, 16183, 16187, 16189, 16193, 16217, 16223, 16229, 16231, 16249, 16253, 16267, 16273, 16301, 16319, 16333, 16339, 16349, 16361, 16363, 16369, 16381, 16411, 16417, 16421, 16427, 16433, 16447, 16451, 16453, 16477, 16481, 16487, 16493, 16519, 16529, 16547, 16553, 16561, 16567, 16573, 16603, 16607, 16619, 16631]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert31 : Atlas 16007 16633 part31 := by
  have h : part31 = (List.range' 16007 626).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 16007 626

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part32 : List ℕ := [16633, 16649, 16651, 16657, 16661, 16673, 16691, 16693, 16699, 16703, 16729, 16741, 16747, 16759, 16763, 16787, 16811, 16823, 16829, 16831, 16843, 16871, 16879, 16883, 16889, 16901, 16903, 16921, 16927, 16931, 16937, 16943, 16963, 16979, 16981, 16987, 16993, 17011, 17021, 17027, 17029, 17033, 17041, 17047, 17053, 17077, 17093, 17099, 17107, 17117, 17123, 17137, 17159, 17167, 17183, 17189, 17191, 17203, 17207, 17209]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert32 : Atlas 16633 17231 part32 := by
  have h : part32 = (List.range' 16633 598).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 16633 598

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part33 : List ℕ := [17231, 17239, 17257, 17291, 17293, 17299, 17317, 17321, 17327, 17333, 17341, 17351, 17359, 17377, 17383, 17387, 17389, 17393, 17401, 17417, 17419, 17431, 17443, 17449, 17467, 17471, 17477, 17483, 17489, 17491, 17497, 17509, 17519, 17539, 17551, 17569, 17573, 17579, 17581, 17597, 17599, 17609, 17623, 17627, 17657, 17659, 17669, 17681, 17683, 17707, 17713, 17729, 17737, 17747, 17749, 17761, 17783, 17789, 17791, 17807]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert33 : Atlas 17231 17827 part33 := by
  have h : part33 = (List.range' 17231 596).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 17231 596

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part34 : List ℕ := [17827, 17837, 17839, 17851, 17863, 17881, 17891, 17903, 17909, 17911, 17921, 17923, 17929, 17939, 17957, 17959, 17971, 17977, 17981, 17987, 17989, 18013, 18041, 18043, 18047, 18049, 18059, 18061, 18077, 18089, 18097, 18119, 18121, 18127, 18131, 18133, 18143, 18149, 18169, 18181, 18191, 18199, 18211, 18217, 18223, 18229, 18233, 18251, 18253, 18257, 18269, 18287, 18289, 18301, 18307, 18311, 18313, 18329, 18341, 18353]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert34 : Atlas 17827 18367 part34 := by
  have h : part34 = (List.range' 17827 540).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 17827 540

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part35 : List ℕ := [18367, 18371, 18379, 18397, 18401, 18413, 18427, 18433, 18439, 18443, 18451, 18457, 18461, 18481, 18493, 18503, 18517, 18521, 18523, 18539, 18541, 18553, 18583, 18587, 18593, 18617, 18637, 18661, 18671, 18679, 18691, 18701, 18713, 18719, 18731, 18743, 18749, 18757, 18773, 18787, 18793, 18797, 18803, 18839, 18859, 18869, 18899, 18911, 18913, 18917, 18919, 18947, 18959, 18973, 18979, 19001, 19009, 19013, 19031, 19037]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert35 : Atlas 18367 19051 part35 := by
  have h : part35 = (List.range' 18367 684).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 18367 684

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part36 : List ℕ := [19051, 19069, 19073, 19079, 19081, 19087, 19121, 19139, 19141, 19157, 19163, 19181, 19183, 19207, 19211, 19213, 19219, 19231, 19237, 19249, 19259, 19267, 19273, 19289, 19301, 19309, 19319, 19333, 19373, 19379, 19381, 19387, 19391, 19403, 19417, 19421, 19423, 19427, 19429, 19433, 19441, 19447, 19457, 19463, 19469, 19471, 19477, 19483, 19489, 19501, 19507, 19531, 19541, 19543, 19553, 19559, 19571, 19577, 19583, 19597]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert36 : Atlas 19051 19603 part36 := by
  have h : part36 = (List.range' 19051 552).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 19051 552

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part37 : List ℕ := [19603, 19609, 19661, 19681, 19687, 19697, 19699, 19709, 19717, 19727, 19739, 19751, 19753, 19759, 19763, 19777, 19793, 19801, 19813, 19819, 19841, 19843, 19853, 19861, 19867, 19889, 19891, 19913, 19919, 19927, 19937, 19949, 19961, 19963, 19973, 19979, 19991, 19993, 19997, 20011, 20021, 20023, 20029, 20047, 20051, 20063, 20071, 20089, 20101, 20107, 20113, 20117, 20123, 20129, 20143, 20147, 20149, 20161, 20173, 20177]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert37 : Atlas 19603 20183 part37 := by
  have h : part37 = (List.range' 19603 580).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 19603 580

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part38 : List ℕ := [20183, 20201, 20219, 20231, 20233, 20249, 20261, 20269, 20287, 20297, 20323, 20327, 20333, 20341, 20347, 20353, 20357, 20359, 20369, 20389, 20393, 20399, 20407, 20411, 20431, 20441, 20443, 20477, 20479, 20483, 20507, 20509, 20521, 20533, 20543, 20549, 20551, 20563, 20593, 20599, 20611, 20627, 20639, 20641, 20663, 20681, 20693, 20707, 20717, 20719, 20731, 20743, 20747, 20749, 20753, 20759, 20771, 20773, 20789, 20807]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert38 : Atlas 20183 20809 part38 := by
  have h : part38 = (List.range' 20183 626).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 20183 626

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part39 : List ℕ := [20809, 20849, 20857, 20873, 20879, 20887, 20897, 20899, 20903, 20921, 20929, 20939, 20947, 20959, 20963, 20981, 20983, 21001, 21011, 21013, 21017, 21019, 21023, 21031, 21059, 21061, 21067, 21089, 21101, 21107, 21121, 21139, 21143, 21149, 21157, 21163, 21169, 21179, 21187, 21191, 21193, 21211, 21221, 21227, 21247, 21269, 21277, 21283, 21313, 21317, 21319, 21323, 21341, 21347, 21377, 21379, 21383, 21391, 21397, 21401]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert39 : Atlas 20809 21407 part39 := by
  have h : part39 = (List.range' 20809 598).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 20809 598

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part40 : List ℕ := [21407, 21419, 21433, 21467, 21481, 21487, 21491, 21493, 21499, 21503, 21517, 21521, 21523, 21529, 21557, 21559, 21563, 21569, 21577, 21587, 21589, 21599, 21601, 21611, 21613, 21617, 21647, 21649, 21661, 21673, 21683, 21701, 21713, 21727, 21737, 21739, 21751, 21757, 21767, 21773, 21787, 21799, 21803, 21817, 21821, 21839, 21841, 21851, 21859, 21863, 21871, 21881, 21893, 21911, 21929, 21937, 21943, 21961, 21977, 21991]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert40 : Atlas 21407 21997 part40 := by
  have h : part40 = (List.range' 21407 590).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 21407 590

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part41 : List ℕ := [21997, 22003, 22013, 22027, 22031, 22037, 22039, 22051, 22063, 22067, 22073, 22079, 22091, 22093, 22109, 22111, 22123, 22129, 22133, 22147, 22153, 22157, 22159, 22171, 22189, 22193, 22229, 22247, 22259, 22271, 22273, 22277, 22279, 22283, 22291, 22303, 22307, 22343, 22349, 22367, 22369, 22381, 22391, 22397, 22409, 22433, 22441, 22447, 22453, 22469, 22481, 22483, 22501, 22511, 22531, 22541, 22543, 22549, 22567, 22571]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert41 : Atlas 21997 22573 part41 := by
  have h : part41 = (List.range' 21997 576).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 21997 576

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part42 : List ℕ := [22573, 22613, 22619, 22621, 22637, 22639, 22643, 22651, 22669, 22679, 22691, 22697, 22699, 22709, 22717, 22721, 22727, 22739, 22741, 22751, 22769, 22777, 22783, 22787, 22807, 22811, 22817, 22853, 22859, 22861, 22871, 22877, 22901, 22907, 22921, 22937, 22943, 22961, 22963, 22973, 22993, 23003, 23011, 23017, 23021, 23027, 23029, 23039, 23041, 23053, 23057, 23059, 23063, 23071, 23081, 23087, 23099, 23117, 23131, 23143]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert42 : Atlas 22573 23159 part42 := by
  have h : part42 = (List.range' 22573 586).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 22573 586

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part43 : List ℕ := [23159, 23167, 23173, 23189, 23197, 23201, 23203, 23209, 23227, 23251, 23269, 23279, 23291, 23293, 23297, 23311, 23321, 23327, 23333, 23339, 23357, 23369, 23371, 23399, 23417, 23431, 23447, 23459, 23473, 23497, 23509, 23531, 23537, 23539, 23549, 23557, 23561, 23563, 23567, 23581, 23593, 23599, 23603, 23609, 23623, 23627, 23629, 23633, 23663, 23669, 23671, 23677, 23687, 23689, 23719, 23741, 23743, 23747, 23753, 23761]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert43 : Atlas 23159 23767 part43 := by
  have h : part43 = (List.range' 23159 608).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 23159 608

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part44 : List ℕ := [23767, 23773, 23789, 23801, 23813, 23819, 23827, 23831, 23833, 23857, 23869, 23873, 23879, 23887, 23893, 23899, 23909, 23911, 23917, 23929, 23957, 23971, 23977, 23981, 23993, 24001, 24007, 24019, 24023, 24029, 24043, 24049, 24061, 24071, 24077, 24083, 24091, 24097, 24103, 24107, 24109, 24113, 24121, 24133, 24137, 24151, 24169, 24179, 24181, 24197, 24203, 24223, 24229, 24239, 24247, 24251, 24281, 24317, 24329, 24337]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert44 : Atlas 23767 24359 part44 := by
  have h : part44 = (List.range' 23767 592).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 23767 592

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part45 : List ℕ := [24359, 24371, 24373, 24379, 24391, 24407, 24413, 24419, 24421, 24439, 24443, 24469, 24473, 24481, 24499, 24509, 24517, 24527, 24533, 24547, 24551, 24571, 24593, 24611, 24623, 24631, 24659, 24671, 24677, 24683, 24691, 24697, 24709, 24733, 24749, 24763, 24767, 24781, 24793, 24799, 24809, 24821, 24841, 24847, 24851, 24859, 24877, 24889, 24907, 24917, 24919, 24923, 24943, 24953, 24967, 24971, 24977, 24979, 24989, 25013]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert45 : Atlas 24359 25031 part45 := by
  have h : part45 = (List.range' 24359 672).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 24359 672

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part46 : List ℕ := [25031, 25033, 25037, 25057, 25073, 25087, 25097, 25111, 25117, 25121, 25127, 25147, 25153, 25163, 25169, 25171, 25183, 25189, 25219, 25229, 25237, 25243, 25247, 25253, 25261, 25301, 25303, 25307, 25309, 25321, 25339, 25343, 25349, 25357, 25367, 25373, 25391, 25409, 25411, 25423, 25439, 25447, 25453, 25457, 25463, 25469, 25471, 25523, 25537, 25541, 25561, 25577, 25579, 25583, 25589, 25601, 25603, 25609, 25621, 25633]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert46 : Atlas 25031 25639 part46 := by
  have h : part46 = (List.range' 25031 608).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 25031 608

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part47 : List ℕ := [25639, 25643, 25657, 25667, 25673, 25679, 25693, 25703, 25717, 25733, 25741, 25747, 25759, 25763, 25771, 25793, 25799, 25801, 25819, 25841, 25847, 25849, 25867, 25873, 25889, 25903, 25913, 25919, 25931, 25933, 25939, 25943, 25951, 25969, 25981, 25997, 25999, 26003, 26017, 26021, 26029, 26041, 26053, 26083, 26099, 26107, 26111, 26113, 26119, 26141, 26153, 26161, 26171, 26177, 26183, 26189, 26203, 26209, 26227, 26237]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert47 : Atlas 25639 26249 part47 := by
  have h : part47 = (List.range' 25639 610).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 25639 610

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part48 : List ℕ := [26249, 26251, 26261, 26263, 26267, 26293, 26297, 26309, 26317, 26321, 26339, 26347, 26357, 26371, 26387, 26393, 26399, 26407, 26417, 26423, 26431, 26437, 26449, 26459, 26479, 26489, 26497, 26501, 26513, 26539, 26557, 26561, 26573, 26591, 26597, 26627, 26633, 26641, 26647, 26669, 26681, 26683, 26687, 26693, 26699, 26701, 26711, 26713, 26717, 26723, 26729, 26731, 26737, 26759, 26777, 26783, 26801, 26813, 26821, 26833]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert48 : Atlas 26249 26839 part48 := by
  have h : part48 = (List.range' 26249 590).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 26249 590

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part49 : List ℕ := [26839, 26849, 26861, 26863, 26879, 26881, 26891, 26893, 26903, 26921, 26927, 26947, 26951, 26953, 26959, 26981, 26987, 26993, 27011, 27017, 27031, 27043, 27059, 27061, 27067, 27073, 27077, 27091, 27103, 27107, 27109, 27127, 27143, 27179, 27191, 27197, 27211, 27239, 27241, 27253, 27259, 27271, 27277, 27281, 27283, 27299, 27329, 27337, 27361, 27367, 27397, 27407, 27409, 27427, 27431, 27437, 27449, 27457, 27479, 27481]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert49 : Atlas 26839 27487 part49 := by
  have h : part49 = (List.range' 26839 648).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 26839 648

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part50 : List ℕ := [27487, 27509, 27527, 27529, 27539, 27541, 27551, 27581, 27583, 27611, 27617, 27631, 27647, 27653, 27673, 27689, 27691, 27697, 27701, 27733, 27737, 27739, 27743, 27749, 27751, 27763, 27767, 27773, 27779, 27791, 27793, 27799, 27803, 27809, 27817, 27823, 27827, 27847, 27851, 27883, 27893, 27901, 27917, 27919, 27941, 27943, 27947, 27953, 27961, 27967, 27983, 27997, 28001, 28019, 28027, 28031, 28051, 28057, 28069, 28081]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert50 : Atlas 27487 28087 part50 := by
  have h : part50 = (List.range' 27487 600).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 27487 600

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part51 : List ℕ := [28087, 28097, 28099, 28109, 28111, 28123, 28151, 28163, 28181, 28183, 28201, 28211, 28219, 28229, 28277, 28279, 28283, 28289, 28297, 28307, 28309, 28319, 28349, 28351, 28387, 28393, 28403, 28409, 28411, 28429, 28433, 28439, 28447, 28463, 28477, 28493, 28499, 28513, 28517, 28537, 28541, 28547, 28549, 28559, 28571, 28573, 28579, 28591, 28597, 28603, 28607, 28619, 28621, 28627, 28631, 28643, 28649, 28657, 28661, 28663]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert51 : Atlas 28087 28669 part51 := by
  have h : part51 = (List.range' 28087 582).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 28087 582

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part52 : List ℕ := [28669, 28687, 28697, 28703, 28711, 28723, 28729, 28751, 28753, 28759, 28771, 28789, 28793, 28807, 28813, 28817, 28837, 28843, 28859, 28867, 28871, 28879, 28901, 28909, 28921, 28927, 28933, 28949, 28961, 28979, 29009, 29017, 29021, 29023, 29027, 29033, 29059, 29063, 29077, 29101, 29123, 29129, 29131, 29137, 29147, 29153, 29167, 29173, 29179, 29191, 29201, 29207, 29209, 29221, 29231, 29243, 29251, 29269, 29287, 29297]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert52 : Atlas 28669 29303 part52 := by
  have h : part52 = (List.range' 28669 634).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 28669 634

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part53 : List ℕ := [29303, 29311, 29327, 29333, 29339, 29347, 29363, 29383, 29387, 29389, 29399, 29401, 29411, 29423, 29429, 29437, 29443, 29453, 29473, 29483, 29501, 29527, 29531, 29537, 29567, 29569, 29573, 29581, 29587, 29599, 29611, 29629, 29633, 29641, 29663, 29669, 29671, 29683, 29717, 29723, 29741, 29753, 29759, 29761, 29789, 29803, 29819, 29833, 29837, 29851, 29863, 29867, 29873, 29879, 29881, 29917, 29921, 29927, 29947, 29959]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert53 : Atlas 29303 29983 part53 := by
  have h : part53 = (List.range' 29303 680).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 29303 680

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part54 : List ℕ := [29983, 29989, 30011, 30013, 30029, 30047, 30059, 30071, 30089, 30091, 30097, 30103, 30109, 30113, 30119, 30133, 30137, 30139, 30161, 30169, 30181, 30187, 30197, 30203, 30211, 30223, 30241, 30253, 30259, 30269, 30271, 30293, 30307, 30313, 30319, 30323, 30341, 30347, 30367, 30389, 30391, 30403, 30427, 30431, 30449, 30467, 30469, 30491, 30493, 30497, 30509, 30517, 30529, 30539, 30553, 30557, 30559, 30577, 30593, 30631]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert54 : Atlas 29983 30637 part54 := by
  have h : part54 = (List.range' 29983 654).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 29983 654

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part55 : List ℕ := [30637, 30643, 30649, 30661, 30671, 30677, 30689, 30697, 30703, 30707, 30713, 30727, 30757, 30763, 30773, 30781, 30803, 30809, 30817, 30829, 30839, 30841, 30851, 30853, 30859, 30869, 30871, 30881, 30893, 30911, 30931, 30937, 30941, 30949, 30971, 30977, 30983, 31013, 31019, 31033, 31039, 31051, 31063, 31069, 31079, 31081, 31091, 31121, 31123, 31139, 31147, 31151, 31153, 31159, 31177, 31181, 31183, 31189, 31193, 31219]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert55 : Atlas 30637 31223 part55 := by
  have h : part55 = (List.range' 30637 586).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 30637 586

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part56 : List ℕ := [31223, 31231, 31237, 31247, 31249, 31253, 31259, 31267, 31271, 31277, 31307, 31319, 31321, 31327, 31333, 31337, 31357, 31379, 31387, 31391, 31393, 31397, 31469, 31477, 31481, 31489, 31511, 31513, 31517, 31531, 31541, 31543, 31547, 31567, 31573, 31583, 31601, 31607, 31627, 31643, 31649, 31657, 31663, 31667, 31687, 31699, 31721, 31723, 31727, 31729, 31741, 31751, 31769, 31771, 31793, 31799, 31817, 31847, 31849, 31859]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert56 : Atlas 31223 31873 part56 := by
  have h : part56 = (List.range' 31223 650).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 31223 650

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part57 : List ℕ := [31873, 31883, 31891, 31907, 31957, 31963, 31973, 31981, 31991, 32003, 32009, 32027, 32029, 32051, 32057, 32059, 32063, 32069, 32077, 32083, 32089, 32099, 32117, 32119, 32141, 32143, 32159, 32173, 32183, 32189, 32191, 32203, 32213, 32233, 32237, 32251, 32257, 32261, 32297, 32299, 32303, 32309, 32321, 32323, 32327, 32341, 32353, 32359, 32363, 32369, 32371, 32377, 32381, 32401, 32411, 32413, 32423, 32429, 32441, 32443]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert57 : Atlas 31873 32467 part57 := by
  have h : part57 = (List.range' 31873 594).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 31873 594

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part58 : List ℕ := [32467, 32479, 32491, 32497, 32503, 32507, 32531, 32533, 32537, 32561, 32563, 32569, 32573, 32579, 32587, 32603, 32609, 32611, 32621, 32633, 32647, 32653, 32687, 32693, 32707, 32713, 32717, 32719, 32749, 32771, 32779, 32783, 32789, 32797, 32801, 32803, 32831, 32833, 32839, 32843, 32869, 32887, 32909, 32911, 32917, 32933, 32939, 32941, 32957, 32969, 32971, 32983, 32987, 32993, 32999, 33013, 33023, 33029, 33037, 33049]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert58 : Atlas 32467 33053 part58 := by
  have h : part58 = (List.range' 32467 586).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 32467 586

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part59 : List ℕ := [33053, 33071, 33073, 33083, 33091, 33107, 33113, 33119, 33149, 33151, 33161, 33179, 33181, 33191, 33199, 33203, 33211, 33223, 33247, 33287, 33289, 33301, 33311, 33317, 33329, 33331, 33343, 33347, 33349, 33353, 33359, 33377, 33391, 33403, 33409, 33413, 33427, 33457, 33461, 33469, 33479, 33487, 33493, 33503, 33521, 33529, 33533, 33547, 33563, 33569, 33577, 33581, 33587, 33589, 33599, 33601, 33613, 33617, 33619, 33623]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert59 : Atlas 33053 33629 part59 := by
  have h : part59 = (List.range' 33053 576).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 33053 576

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part60 : List ℕ := [33629, 33637, 33641, 33647, 33679, 33703, 33713, 33721, 33739, 33749, 33751, 33757, 33767, 33769, 33773, 33791, 33797, 33809, 33811, 33827, 33829, 33851, 33857, 33863, 33871, 33889, 33893, 33911, 33923, 33931, 33937, 33941, 33961, 33967, 33997, 34019, 34031, 34033, 34039, 34057, 34061, 34123, 34127, 34129, 34141, 34147, 34157, 34159, 34171, 34183, 34211, 34213, 34217, 34231, 34253, 34259, 34261, 34267, 34273, 34283]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert60 : Atlas 33629 34297 part60 := by
  have h : part60 = (List.range' 33629 668).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 33629 668

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part61 : List ℕ := [34297, 34301, 34303, 34313, 34319, 34327, 34337, 34351, 34361, 34367, 34369, 34381, 34403, 34421, 34429, 34439, 34457, 34469, 34471, 34483, 34487, 34499, 34501, 34511, 34513, 34519, 34537, 34543, 34549, 34583, 34589, 34591, 34603, 34607, 34613, 34631, 34649, 34651, 34667, 34673, 34679, 34687, 34693, 34703, 34721, 34729, 34739, 34747, 34757, 34759, 34763, 34781, 34807, 34819, 34841, 34843, 34847, 34849, 34871, 34877]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert61 : Atlas 34297 34883 part61 := by
  have h : part61 = (List.range' 34297 586).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 34297 586

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part62 : List ℕ := [34883, 34897, 34913, 34919, 34939, 34949, 34961, 34963, 34981, 35023, 35027, 35051, 35053, 35059, 35069, 35081, 35083, 35089, 35099, 35107, 35111, 35117, 35129, 35141, 35149, 35153, 35159, 35171, 35201, 35221, 35227, 35251, 35257, 35267, 35279, 35281, 35291, 35311, 35317, 35323, 35327, 35339, 35353, 35363, 35381, 35393, 35401, 35407, 35419, 35423, 35437, 35447, 35449, 35461, 35491, 35507, 35509, 35521, 35527, 35531]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert62 : Atlas 34883 35533 part62 := by
  have h : part62 = (List.range' 34883 650).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 34883 650

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part63 : List ℕ := [35533, 35537, 35543, 35569, 35573, 35591, 35593, 35597, 35603, 35617, 35671, 35677, 35729, 35731, 35747, 35753, 35759, 35771, 35797, 35801, 35803, 35809, 35831, 35837, 35839, 35851, 35863, 35869, 35879, 35897, 35899, 35911, 35923, 35933, 35951, 35963, 35969, 35977, 35983, 35993, 35999, 36007, 36011, 36013, 36017, 36037, 36061, 36067, 36073, 36083, 36097, 36107, 36109, 36131, 36137, 36151, 36161, 36187, 36191, 36209]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert63 : Atlas 35533 36217 part63 := by
  have h : part63 = (List.range' 35533 684).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 35533 684

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part64 : List ℕ := [36217, 36229, 36241, 36251, 36263, 36269, 36277, 36293, 36299, 36307, 36313, 36319, 36341, 36343, 36353, 36373, 36383, 36389, 36433, 36451, 36457, 36467, 36469, 36473, 36479, 36493, 36497, 36523, 36527, 36529, 36541, 36551, 36559, 36563, 36571, 36583, 36587, 36599, 36607, 36629, 36637, 36643, 36653, 36671, 36677, 36683, 36691, 36697, 36709, 36713, 36721, 36739, 36749, 36761, 36767, 36779, 36781, 36787, 36791, 36793]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert64 : Atlas 36217 36809 part64 := by
  have h : part64 = (List.range' 36217 592).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 36217 592

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part65 : List ℕ := [36809, 36821, 36833, 36847, 36857, 36871, 36877, 36887, 36899, 36901, 36913, 36919, 36923, 36929, 36931, 36943, 36947, 36973, 36979, 36997, 37003, 37013, 37019, 37021, 37039, 37049, 37057, 37061, 37087, 37097, 37117, 37123, 37139, 37159, 37171, 37181, 37189, 37199, 37201, 37217, 37223, 37243, 37253, 37273, 37277, 37307, 37309, 37313, 37321, 37337, 37339, 37357, 37361, 37363, 37369, 37379, 37397, 37409, 37423, 37441]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert65 : Atlas 36809 37447 part65 := by
  have h : part65 = (List.range' 36809 638).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 36809 638

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part66 : List ℕ := [37447, 37463, 37483, 37489, 37493, 37501, 37507, 37511, 37517, 37529, 37537, 37547, 37549, 37561, 37567, 37571, 37573, 37579, 37589, 37591, 37607, 37619, 37633, 37643, 37649, 37657, 37663, 37691, 37693, 37699, 37717, 37747, 37781, 37783, 37799, 37811, 37813, 37831, 37847, 37853, 37861, 37871, 37879, 37889, 37897, 37907, 37951, 37957, 37963, 37967, 37987, 37991, 37993, 37997, 38011, 38039, 38047, 38053, 38069, 38083]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert66 : Atlas 37447 38113 part66 := by
  have h : part66 = (List.range' 37447 666).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 37447 666

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part67 : List ℕ := [38113, 38119, 38149, 38153, 38167, 38177, 38183, 38189, 38197, 38201, 38219, 38231, 38237, 38239, 38261, 38273, 38281, 38287, 38299, 38303, 38317, 38321, 38327, 38329, 38333, 38351, 38371, 38377, 38393, 38431, 38447, 38449, 38453, 38459, 38461, 38501, 38543, 38557, 38561, 38567, 38569, 38593, 38603, 38609, 38611, 38629, 38639, 38651, 38653, 38669, 38671, 38677, 38693, 38699, 38707, 38711, 38713, 38723, 38729, 38737]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert67 : Atlas 38113 38747 part67 := by
  have h : part67 = (List.range' 38113 634).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 38113 634

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part68 : List ℕ := [38747, 38749, 38767, 38783, 38791, 38803, 38821, 38833, 38839, 38851, 38861, 38867, 38873, 38891, 38903, 38917, 38921, 38923, 38933, 38953, 38959, 38971, 38977, 38993, 39019, 39023, 39041, 39043, 39047, 39079, 39089, 39097, 39103, 39107, 39113, 39119, 39133, 39139, 39157, 39161, 39163, 39181, 39191, 39199, 39209, 39217, 39227, 39229, 39233, 39239, 39241, 39251, 39293, 39301, 39313, 39317, 39323, 39341, 39343, 39359]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert68 : Atlas 38747 39367 part68 := by
  have h : part68 = (List.range' 38747 620).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 38747 620

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part69 : List ℕ := [39367, 39371, 39373, 39383, 39397, 39409, 39419, 39439, 39443, 39451, 39461, 39499, 39503, 39509, 39511, 39521, 39541, 39551, 39563, 39569, 39581, 39607, 39619, 39623, 39631, 39659, 39667, 39671, 39679, 39703, 39709, 39719, 39727, 39733, 39749, 39761, 39769, 39779, 39791, 39799, 39821, 39827, 39829, 39839, 39841, 39847, 39857, 39863, 39869, 39877, 39883, 39887, 39901, 39929, 39937, 39953, 39971, 39979, 39983, 39989]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert69 : Atlas 39367 40009 part69 := by
  have h : part69 = (List.range' 39367 642).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 39367 642

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part70 : List ℕ := [40009, 40013, 40031, 40037, 40039, 40063, 40087, 40093, 40099, 40111, 40123, 40127, 40129, 40151, 40153, 40163, 40169, 40177, 40189, 40193, 40213, 40231, 40237, 40241, 40253, 40277, 40283, 40289, 40343, 40351, 40357, 40361, 40387, 40423, 40427, 40429, 40433, 40459, 40471, 40483, 40487, 40493, 40499, 40507, 40519, 40529, 40531, 40543, 40559, 40577, 40583, 40591, 40597, 40609, 40627, 40637, 40639, 40693, 40697, 40699]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert70 : Atlas 40009 40709 part70 := by
  have h : part70 = (List.range' 40009 700).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 40009 700

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part71 : List ℕ := [40709, 40739, 40751, 40759, 40763, 40771, 40787, 40801, 40813, 40819, 40823, 40829, 40841, 40847, 40849, 40853, 40867, 40879, 40883, 40897, 40903, 40927, 40933, 40939, 40949, 40961, 40973, 40993, 41011, 41017, 41023, 41039, 41047, 41051, 41057, 41077, 41081, 41113, 41117, 41131, 41141, 41143, 41149, 41161, 41177, 41179, 41183, 41189, 41201, 41203, 41213, 41221, 41227, 41231, 41233, 41243, 41257, 41263, 41269, 41281]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert71 : Atlas 40709 41299 part71 := by
  have h : part71 = (List.range' 40709 590).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 40709 590

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part72 : List ℕ := [41299, 41333, 41341, 41351, 41357, 41381, 41387, 41389, 41399, 41411, 41413, 41443, 41453, 41467, 41479, 41491, 41507, 41513, 41519, 41521, 41539, 41543, 41549, 41579, 41593, 41597, 41603, 41609, 41611, 41617, 41621, 41627, 41641, 41647, 41651, 41659, 41669, 41681, 41687, 41719, 41729, 41737, 41759, 41761, 41771, 41777, 41801, 41809, 41813, 41843, 41849, 41851, 41863, 41879, 41887, 41893, 41897, 41903, 41911, 41927]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert72 : Atlas 41299 41941 part72 := by
  have h : part72 = (List.range' 41299 642).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 41299 642

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part73 : List ℕ := [41941, 41947, 41953, 41957, 41959, 41969, 41981, 41983, 41999, 42013, 42017, 42019, 42023, 42043, 42061, 42071, 42073, 42083, 42089, 42101, 42131, 42139, 42157, 42169, 42179, 42181, 42187, 42193, 42197, 42209, 42221, 42223, 42227, 42239, 42257, 42281, 42283, 42293, 42299, 42307, 42323, 42331, 42337, 42349, 42359, 42373, 42379, 42391, 42397, 42403, 42407, 42409, 42433, 42437, 42443, 42451, 42457, 42461, 42463, 42467]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert73 : Atlas 41941 42473 part73 := by
  have h : part73 = (List.range' 41941 532).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 41941 532

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part74 : List ℕ := [42473, 42487, 42491, 42499, 42509, 42533, 42557, 42569, 42571, 42577, 42589, 42611, 42641, 42643, 42649, 42667, 42677, 42683, 42689, 42697, 42701, 42703, 42709, 42719, 42727, 42737, 42743, 42751, 42767, 42773, 42787, 42793, 42797, 42821, 42829, 42839, 42841, 42853, 42859, 42863, 42899, 42901, 42923, 42929, 42937, 42943, 42953, 42961, 42967, 42979, 42989, 43003, 43013, 43019, 43037, 43049, 43051, 43063, 43067, 43093]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert74 : Atlas 42473 43103 part74 := by
  have h : part74 = (List.range' 42473 630).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 42473 630

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part75 : List ℕ := [43103, 43117, 43133, 43151, 43159, 43177, 43189, 43201, 43207, 43223, 43237, 43261, 43271, 43283, 43291, 43313, 43319, 43321, 43331, 43391, 43397, 43399, 43403, 43411, 43427, 43441, 43451, 43457, 43481, 43487, 43499, 43517, 43541, 43543, 43573, 43577, 43579, 43591, 43597, 43607, 43609, 43613, 43627, 43633, 43649, 43651, 43661, 43669, 43691, 43711, 43717, 43721, 43753, 43759, 43777, 43781, 43783, 43787, 43789, 43793]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert75 : Atlas 43103 43801 part75 := by
  have h : part75 = (List.range' 43103 698).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 43103 698

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part76 : List ℕ := [43801, 43853, 43867, 43889, 43891, 43913, 43933, 43943, 43951, 43961, 43963, 43969, 43973, 43987, 43991, 43997, 44017, 44021, 44027, 44029, 44041, 44053, 44059, 44071, 44087, 44089, 44101, 44111, 44119, 44123, 44129, 44131, 44159, 44171, 44179, 44189, 44201, 44203, 44207, 44221, 44249, 44257, 44263, 44267, 44269, 44273, 44279, 44281, 44293, 44351, 44357, 44371, 44381, 44383, 44389, 44417, 44449, 44453, 44483, 44491]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert76 : Atlas 43801 44497 part76 := by
  have h : part76 = (List.range' 43801 696).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 43801 696

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part77 : List ℕ := [44497, 44501, 44507, 44519, 44531, 44533, 44537, 44543, 44549, 44563, 44579, 44587, 44617, 44621, 44623, 44633, 44641, 44647, 44651, 44657, 44683, 44687, 44699, 44701, 44711, 44729, 44741, 44753, 44771, 44773, 44777, 44789, 44797, 44809, 44819, 44839, 44843, 44851, 44867, 44879, 44887, 44893, 44909, 44917, 44927, 44939, 44953, 44959, 44963, 44971, 44983, 44987, 45007, 45013, 45053, 45061, 45077, 45083, 45119, 45121]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert77 : Atlas 44497 45127 part77 := by
  have h : part77 = (List.range' 44497 630).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 44497 630

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part78 : List ℕ := [45127, 45131, 45137, 45139, 45161, 45179, 45181, 45191, 45197, 45233, 45247, 45259, 45263, 45281, 45289, 45293, 45307, 45317, 45319, 45329, 45337, 45341, 45343, 45361, 45377, 45389, 45403, 45413, 45427, 45433, 45439, 45481, 45491, 45497, 45503, 45523, 45533, 45541, 45553, 45557, 45569, 45587, 45589, 45599, 45613, 45631, 45641, 45659, 45667, 45673, 45677, 45691, 45697, 45707, 45737, 45751, 45757, 45763, 45767, 45779]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert78 : Atlas 45127 45817 part78 := by
  have h : part78 = (List.range' 45127 690).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 45127 690

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part79 : List ℕ := [45817, 45821, 45823, 45827, 45833, 45841, 45853, 45863, 45869, 45887, 45893, 45943, 45949, 45953, 45959, 45971, 45979, 45989, 46021, 46027, 46049, 46051, 46061, 46073, 46091, 46093, 46099, 46103, 46133, 46141, 46147, 46153, 46171, 46181, 46183, 46187, 46199, 46219, 46229, 46237, 46261, 46271, 46273, 46279, 46301, 46307, 46309, 46327, 46337, 46349, 46351, 46381, 46399, 46411, 46439, 46441, 46447, 46451, 46457, 46471]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert79 : Atlas 45817 46477 part79 := by
  have h : part79 = (List.range' 45817 660).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 45817 660

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part80 : List ℕ := [46477, 46489, 46499, 46507, 46511, 46523, 46549, 46559, 46567, 46573, 46589, 46591, 46601, 46619, 46633, 46639, 46643, 46649, 46663, 46679, 46681, 46687, 46691, 46703, 46723, 46727, 46747, 46751, 46757, 46769, 46771, 46807, 46811, 46817, 46819, 46829, 46831, 46853, 46861, 46867, 46877, 46889, 46901, 46919, 46933, 46957, 46993, 46997, 47017, 47041, 47051, 47057, 47059, 47087, 47093, 47111, 47119, 47123, 47129, 47137]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert80 : Atlas 46477 47143 part80 := by
  have h : part80 = (List.range' 46477 666).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 46477 666

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part81 : List ℕ := [47143, 47147, 47149, 47161, 47189, 47207, 47221, 47237, 47251, 47269, 47279, 47287, 47293, 47297, 47303, 47309, 47317, 47339, 47351, 47353, 47363, 47381, 47387, 47389, 47407, 47417, 47419, 47431, 47441, 47459, 47491, 47497, 47501, 47507, 47513, 47521, 47527, 47533, 47543, 47563, 47569, 47581, 47591, 47599, 47609, 47623, 47629, 47639, 47653, 47657, 47659, 47681, 47699, 47701, 47711, 47713, 47717, 47737, 47741, 47743]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert81 : Atlas 47143 47777 part81 := by
  have h : part81 = (List.range' 47143 634).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 47143 634

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part82 : List ℕ := [47777, 47779, 47791, 47797, 47807, 47809, 47819, 47837, 47843, 47857, 47869, 47881, 47903, 47911, 47917, 47933, 47939, 47947, 47951, 47963, 47969, 47977, 47981, 48017, 48023, 48029, 48049, 48073, 48079, 48091, 48109, 48119, 48121, 48131, 48157, 48163, 48179, 48187, 48193, 48197, 48221, 48239, 48247, 48259, 48271, 48281, 48299, 48311, 48313, 48337, 48341, 48353, 48371, 48383, 48397, 48407, 48409, 48413, 48437, 48449]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert82 : Atlas 47777 48463 part82 := by
  have h : part82 = (List.range' 47777 686).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 47777 686

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part83 : List ℕ := [48463, 48473, 48479, 48481, 48487, 48491, 48497, 48523, 48527, 48533, 48539, 48541, 48563, 48571, 48589, 48593, 48611, 48619, 48623, 48647, 48649, 48661, 48673, 48677, 48679, 48731, 48733, 48751, 48757, 48761, 48767, 48779, 48781, 48787, 48799, 48809, 48817, 48821, 48823, 48847, 48857, 48859, 48869, 48871, 48883, 48889, 48907, 48947, 48953, 48973, 48989, 48991, 49003, 49009, 49019, 49031, 49033, 49037, 49043, 49057]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert83 : Atlas 48463 49069 part83 := by
  have h : part83 = (List.range' 48463 606).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 48463 606

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part84 : List ℕ := [49069, 49081, 49103, 49109, 49117, 49121, 49123, 49139, 49157, 49169, 49171, 49177, 49193, 49199, 49201, 49207, 49211, 49223, 49253, 49261, 49277, 49279, 49297, 49307, 49331, 49333, 49339, 49363, 49367, 49369, 49391, 49393, 49409, 49411, 49417, 49429, 49433, 49451, 49459, 49463, 49477, 49481, 49499, 49523, 49529, 49531, 49537, 49547, 49549, 49559, 49597, 49603, 49613, 49627, 49633, 49639, 49663, 49667, 49669, 49681]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert84 : Atlas 49069 49697 part84 := by
  have h : part84 = (List.range' 49069 628).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 49069 628

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part85 : List ℕ := [49697, 49711, 49727, 49739, 49741, 49747, 49757, 49783, 49787, 49789, 49801, 49807, 49811, 49823, 49831, 49843, 49853, 49871, 49877, 49891, 49919, 49921, 49927, 49937, 49939, 49943, 49957, 49991, 49993, 49999, 50021, 50023, 50033, 50047, 50051, 50053, 50069, 50077, 50087, 50093, 50101, 50111, 50119, 50123, 50129, 50131, 50147, 50153, 50159, 50177, 50207, 50221, 50227, 50231, 50261, 50263, 50273, 50287, 50291, 50311]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert85 : Atlas 49697 50321 part85 := by
  have h : part85 = (List.range' 49697 624).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 49697 624

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part86 : List ℕ := [50321, 50329, 50333, 50341, 50359, 50363, 50377, 50383, 50387, 50411, 50417, 50423, 50441, 50459, 50461, 50497, 50503, 50513, 50527, 50539, 50543, 50549, 50551, 50581, 50587, 50591, 50593, 50599, 50627, 50647, 50651, 50671, 50683, 50707, 50723, 50741, 50753, 50767, 50773, 50777, 50789, 50821, 50833, 50839, 50849, 50857, 50867, 50873, 50891, 50893, 50909, 50923, 50929, 50951, 50957, 50969, 50971, 50989, 50993, 51001]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert86 : Atlas 50321 51031 part86 := by
  have h : part86 = (List.range' 50321 710).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 50321 710

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part87 : List ℕ := [51031, 51043, 51047, 51059, 51061, 51071, 51109, 51131, 51133, 51137, 51151, 51157, 51169, 51193, 51197, 51199, 51203, 51217, 51229, 51239, 51241, 51257, 51263, 51283, 51287, 51307, 51329, 51341, 51343, 51347, 51349, 51361, 51383, 51407, 51413, 51419, 51421, 51427, 51431, 51437, 51439, 51449, 51461, 51473, 51479, 51481, 51487, 51503, 51511, 51517, 51521, 51539, 51551, 51563, 51577, 51581, 51593, 51599, 51607, 51613]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert87 : Atlas 51031 51631 part87 := by
  have h : part87 = (List.range' 51031 600).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 51031 600

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part88 : List ℕ := [51631, 51637, 51647, 51659, 51673, 51679, 51683, 51691, 51713, 51719, 51721, 51749, 51767, 51769, 51787, 51797, 51803, 51817, 51827, 51829, 51839, 51853, 51859, 51869, 51871, 51893, 51899, 51907, 51913, 51929, 51941, 51949, 51971, 51973, 51977, 51991, 52009, 52021, 52027, 52051, 52057, 52067, 52069, 52081, 52103, 52121, 52127, 52147, 52153, 52163, 52177, 52181, 52183, 52189, 52201, 52223, 52237, 52249, 52253, 52259]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert88 : Atlas 51631 52267 part88 := by
  have h : part88 = (List.range' 51631 636).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 51631 636

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part89 : List ℕ := [52267, 52289, 52291, 52301, 52313, 52321, 52361, 52363, 52369, 52379, 52387, 52391, 52433, 52453, 52457, 52489, 52501, 52511, 52517, 52529, 52541, 52543, 52553, 52561, 52567, 52571, 52579, 52583, 52609, 52627, 52631, 52639, 52667, 52673, 52691, 52697, 52709, 52711, 52721, 52727, 52733, 52747, 52757, 52769, 52783, 52807, 52813, 52817, 52837, 52859, 52861, 52879, 52883, 52889, 52901, 52903, 52919, 52937, 52951, 52957]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert89 : Atlas 52267 52963 part89 := by
  have h : part89 = (List.range' 52267 696).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 52267 696

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part90 : List ℕ := [52963, 52967, 52973, 52981, 52999, 53003, 53017, 53047, 53051, 53069, 53077, 53087, 53089, 53093, 53101, 53113, 53117, 53129, 53147, 53149, 53161, 53171, 53173, 53189, 53197, 53201, 53231, 53233, 53239, 53267, 53269, 53279, 53281, 53299, 53309, 53323, 53327, 53353, 53359, 53377, 53381, 53401, 53407, 53411, 53419, 53437, 53441, 53453, 53479, 53503, 53507, 53527, 53549, 53551, 53569, 53591, 53593, 53597, 53609, 53611]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert90 : Atlas 52963 53617 part90 := by
  have h : part90 = (List.range' 52963 654).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 52963 654

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part91 : List ℕ := [53617, 53623, 53629, 53633, 53639, 53653, 53657, 53681, 53693, 53699, 53717, 53719, 53731, 53759, 53773, 53777, 53783, 53791, 53813, 53819, 53831, 53849, 53857, 53861, 53881, 53887, 53891, 53897, 53899, 53917, 53923, 53927, 53939, 53951, 53959, 53987, 53993, 54001, 54011, 54013, 54037, 54049, 54059, 54083, 54091, 54101, 54121, 54133, 54139, 54151, 54163, 54167, 54181, 54193, 54217, 54251, 54269, 54277, 54287, 54293]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert91 : Atlas 53617 54311 part91 := by
  have h : part91 = (List.range' 53617 694).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 53617 694

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part92 : List ℕ := [54311, 54319, 54323, 54331, 54347, 54361, 54367, 54371, 54377, 54401, 54403, 54409, 54413, 54419, 54421, 54437, 54443, 54449, 54469, 54493, 54497, 54499, 54503, 54517, 54521, 54539, 54541, 54547, 54559, 54563, 54577, 54581, 54583, 54601, 54617, 54623, 54629, 54631, 54647, 54667, 54673, 54679, 54709, 54713, 54721, 54727, 54751, 54767, 54773, 54779, 54787, 54799, 54829, 54833, 54851, 54869, 54877, 54881, 54907, 54917]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert92 : Atlas 54311 54919 part92 := by
  have h : part92 = (List.range' 54311 608).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 54311 608

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part93 : List ℕ := [54919, 54941, 54949, 54959, 54973, 54979, 54983, 55001, 55009, 55021, 55049, 55051, 55057, 55061, 55073, 55079, 55103, 55109, 55117, 55127, 55147, 55163, 55171, 55201, 55207, 55213, 55217, 55219, 55229, 55243, 55249, 55259, 55291, 55313, 55331, 55333, 55337, 55339, 55343, 55351, 55373, 55381, 55399, 55411, 55439, 55441, 55457, 55469, 55487, 55501, 55511, 55529, 55541, 55547, 55579, 55589, 55603, 55609, 55619, 55621]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert93 : Atlas 54919 55631 part93 := by
  have h : part93 = (List.range' 54919 712).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 54919 712

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part94 : List ℕ := [55631, 55633, 55639, 55661, 55663, 55667, 55673, 55681, 55691, 55697, 55711, 55717, 55721, 55733, 55763, 55787, 55793, 55799, 55807, 55813, 55817, 55819, 55823, 55829, 55837, 55843, 55849, 55871, 55889, 55897, 55901, 55903, 55921, 55927, 55931, 55933, 55949, 55967, 55987, 55997, 56003, 56009, 56039, 56041, 56053, 56081, 56087, 56093, 56099, 56101, 56113, 56123, 56131, 56149, 56167, 56171, 56179, 56197, 56207, 56209]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert94 : Atlas 55631 56237 part94 := by
  have h : part94 = (List.range' 55631 606).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 55631 606

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part95 : List ℕ := [56237, 56239, 56249, 56263, 56267, 56269, 56299, 56311, 56333, 56359, 56369, 56377, 56383, 56393, 56401, 56417, 56431, 56437, 56443, 56453, 56467, 56473, 56477, 56479, 56489, 56501, 56503, 56509, 56519, 56527, 56531, 56533, 56543, 56569, 56591, 56597, 56599, 56611, 56629, 56633, 56659, 56663, 56671, 56681, 56687, 56701, 56711, 56713, 56731, 56737, 56747, 56767, 56773, 56779, 56783, 56807, 56809, 56813, 56821, 56827]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert95 : Atlas 56237 56843 part95 := by
  have h : part95 = (List.range' 56237 606).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 56237 606

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part96 : List ℕ := [56843, 56857, 56873, 56891, 56893, 56897, 56909, 56911, 56921, 56923, 56929, 56941, 56951, 56957, 56963, 56983, 56989, 56993, 56999, 57037, 57041, 57047, 57059, 57073, 57077, 57089, 57097, 57107, 57119, 57131, 57139, 57143, 57149, 57163, 57173, 57179, 57191, 57193, 57203, 57221, 57223, 57241, 57251, 57259, 57269, 57271, 57283, 57287, 57301, 57329, 57331, 57347, 57349, 57367, 57373, 57383, 57389, 57397, 57413, 57427]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert96 : Atlas 56843 57457 part96 := by
  have h : part96 = (List.range' 56843 614).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 56843 614

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part97 : List ℕ := [57457, 57467, 57487, 57493, 57503, 57527, 57529, 57557, 57559, 57571, 57587, 57593, 57601, 57637, 57641, 57649, 57653, 57667, 57679, 57689, 57697, 57709, 57713, 57719, 57727, 57731, 57737, 57751, 57773, 57781, 57787, 57791, 57793, 57803, 57809, 57829, 57839, 57847, 57853, 57859, 57881, 57899, 57901, 57917, 57923, 57943, 57947, 57973, 57977, 57991, 58013, 58027, 58031, 58043, 58049, 58057, 58061, 58067, 58073, 58099]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert97 : Atlas 57457 58109 part97 := by
  have h : part97 = (List.range' 57457 652).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 57457 652

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part98 : List ℕ := [58109, 58111, 58129, 58147, 58151, 58153, 58169, 58171, 58189, 58193, 58199, 58207, 58211, 58217, 58229, 58231, 58237, 58243, 58271, 58309, 58313, 58321, 58337, 58363, 58367, 58369, 58379, 58391, 58393, 58403, 58411, 58417, 58427, 58439, 58441, 58451, 58453, 58477, 58481, 58511, 58537, 58543, 58549, 58567, 58573, 58579, 58601, 58603, 58613, 58631, 58657, 58661, 58679, 58687, 58693, 58699, 58711, 58727, 58733, 58741]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert98 : Atlas 58109 58757 part98 := by
  have h : part98 = (List.range' 58109 648).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 58109 648

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part99 : List ℕ := [58757, 58763, 58771, 58787, 58789, 58831, 58889, 58897, 58901, 58907, 58909, 58913, 58921, 58937, 58943, 58963, 58967, 58979, 58991, 58997, 59009, 59011, 59021, 59023, 59029, 59051, 59053, 59063, 59069, 59077, 59083, 59093, 59107, 59113, 59119, 59123, 59141, 59149, 59159, 59167, 59183, 59197, 59207, 59209, 59219, 59221, 59233, 59239, 59243, 59263, 59273, 59281, 59333, 59341, 59351, 59357, 59359, 59369, 59377, 59387]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert99 : Atlas 58757 59393 part99 := by
  have h : part99 = (List.range' 58757 636).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 58757 636

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part100 : List ℕ := [59393, 59399, 59407, 59417, 59419, 59441, 59443, 59447, 59453, 59467, 59471, 59473, 59497, 59509, 59513, 59539, 59557, 59561, 59567, 59581, 59611, 59617, 59621, 59627, 59629, 59651, 59659, 59663, 59669, 59671, 59693, 59699, 59707, 59723, 59729, 59743, 59747, 59753, 59771, 59779, 59791, 59797, 59809, 59833, 59863, 59879, 59887, 59921, 59929, 59951, 59957, 59971, 59981, 59999, 60013, 60017, 60029, 60037, 60041, 60077]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert100 : Atlas 59393 60083 part100 := by
  have h : part100 = (List.range' 59393 690).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 59393 690

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part101 : List ℕ := [60083, 60089, 60091, 60101, 60103, 60107, 60127, 60133, 60139, 60149, 60161, 60167, 60169, 60209, 60217, 60223, 60251, 60257, 60259, 60271, 60289, 60293, 60317, 60331, 60337, 60343, 60353, 60373, 60383, 60397, 60413, 60427, 60443, 60449, 60457, 60493, 60497, 60509, 60521, 60527, 60539, 60589, 60601, 60607, 60611, 60617, 60623, 60631, 60637, 60647, 60649, 60659, 60661, 60679, 60689, 60703, 60719, 60727, 60733, 60737]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert101 : Atlas 60083 60757 part101 := by
  have h : part101 = (List.range' 60083 674).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 60083 674

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part102 : List ℕ := [60757, 60761, 60763, 60773, 60779, 60793, 60811, 60821, 60859, 60869, 60887, 60889, 60899, 60901, 60913, 60917, 60919, 60923, 60937, 60943, 60953, 60961, 61001, 61007, 61027, 61031, 61043, 61051, 61057, 61091, 61099, 61121, 61129, 61141, 61151, 61153, 61169, 61211, 61223, 61231, 61253, 61261, 61283, 61291, 61297, 61331, 61333, 61339, 61343, 61357, 61363, 61379, 61381, 61403, 61409, 61417, 61441, 61463, 61469, 61471]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert102 : Atlas 60757 61483 part102 := by
  have h : part102 = (List.range' 60757 726).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 60757 726

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part103 : List ℕ := [61483, 61487, 61493, 61507, 61511, 61519, 61543, 61547, 61553, 61559, 61561, 61583, 61603, 61609, 61613, 61627, 61631, 61637, 61643, 61651, 61657, 61667, 61673, 61681, 61687, 61703, 61717, 61723, 61729, 61751, 61757, 61781, 61813, 61819, 61837, 61843, 61861, 61871, 61879, 61909, 61927, 61933, 61949, 61961, 61967, 61979, 61981, 61987, 61991, 62003, 62011, 62017, 62039, 62047, 62053, 62057, 62071, 62081, 62099, 62119]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert103 : Atlas 61483 62129 part103 := by
  have h : part103 = (List.range' 61483 646).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 61483 646

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part104 : List ℕ := [62129, 62131, 62137, 62141, 62143, 62171, 62189, 62191, 62201, 62207, 62213, 62219, 62233, 62273, 62297, 62299, 62303, 62311, 62323, 62327, 62347, 62351, 62383, 62401, 62417, 62423, 62459, 62467, 62473, 62477, 62483, 62497, 62501, 62507, 62533, 62539, 62549, 62563, 62581, 62591, 62597, 62603, 62617, 62627, 62633, 62639, 62653, 62659, 62683, 62687, 62701, 62723, 62731, 62743, 62753, 62761, 62773, 62791, 62801, 62819]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert104 : Atlas 62129 62827 part104 := by
  have h : part104 = (List.range' 62129 698).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 62129 698

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part105 : List ℕ := [62827, 62851, 62861, 62869, 62873, 62897, 62903, 62921, 62927, 62929, 62939, 62969, 62971, 62981, 62983, 62987, 62989, 63029, 63031, 63059, 63067, 63073, 63079, 63097, 63103, 63113, 63127, 63131, 63149, 63179, 63197, 63199, 63211, 63241, 63247, 63277, 63281, 63299, 63311, 63313, 63317, 63331, 63337, 63347, 63353, 63361, 63367, 63377, 63389, 63391, 63397, 63409, 63419, 63421, 63439, 63443, 63463, 63467, 63473, 63487]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert105 : Atlas 62827 63493 part105 := by
  have h : part105 = (List.range' 62827 666).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 62827 666

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part106 : List ℕ := [63493, 63499, 63521, 63527, 63533, 63541, 63559, 63577, 63587, 63589, 63599, 63601, 63607, 63611, 63617, 63629, 63647, 63649, 63659, 63667, 63671, 63689, 63691, 63697, 63703, 63709, 63719, 63727, 63737, 63743, 63761, 63773, 63781, 63793, 63799, 63803, 63809, 63823, 63839, 63841, 63853, 63857, 63863, 63901, 63907, 63913, 63929, 63949, 63977, 63997, 64007, 64013, 64019, 64033, 64037, 64063, 64067, 64081, 64091, 64109]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert106 : Atlas 63493 64123 part106 := by
  have h : part106 = (List.range' 63493 630).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 63493 630

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part107 : List ℕ := [64123, 64151, 64153, 64157, 64171, 64187, 64189, 64217, 64223, 64231, 64237, 64271, 64279, 64283, 64301, 64303, 64319, 64327, 64333, 64373, 64381, 64399, 64403, 64433, 64439, 64451, 64453, 64483, 64489, 64499, 64513, 64553, 64567, 64577, 64579, 64591, 64601, 64609, 64613, 64621, 64627, 64633, 64661, 64663, 64667, 64679, 64693, 64709, 64717, 64747, 64763, 64781, 64783, 64793, 64811, 64817, 64849, 64853, 64871, 64877]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert107 : Atlas 64123 64879 part107 := by
  have h : part107 = (List.range' 64123 756).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 64123 756

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part108 : List ℕ := [64879, 64891, 64901, 64919, 64921, 64927, 64937, 64951, 64969, 64997, 65003, 65011, 65027, 65029, 65033, 65053, 65063, 65071, 65089, 65099, 65101, 65111, 65119, 65123, 65129, 65141, 65147, 65167, 65171, 65173, 65179, 65183, 65203, 65213, 65239, 65257, 65267, 65269, 65287, 65293, 65309, 65323, 65327, 65353, 65357, 65371, 65381, 65393, 65407, 65413, 65419, 65423, 65437, 65447, 65449, 65479, 65497, 65519, 65521, 65537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert108 : Atlas 64879 65539 part108 := by
  have h : part108 = (List.range' 64879 660).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 64879 660

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part109 : List ℕ := [65539, 65543, 65551, 65557, 65563, 65579, 65581, 65587, 65599, 65609, 65617, 65629, 65633, 65647, 65651, 65657, 65677, 65687, 65699, 65701, 65707, 65713, 65717, 65719, 65729, 65731, 65761, 65777, 65789, 65809, 65827, 65831, 65837, 65839, 65843, 65851, 65867, 65881, 65899, 65921, 65927, 65929, 65951, 65957, 65963, 65981, 65983, 65993, 66029, 66037, 66041, 66047, 66067, 66071, 66083, 66089, 66103, 66107, 66109, 66137]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert109 : Atlas 65539 66161 part109 := by
  have h : part109 = (List.range' 65539 622).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 65539 622

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part110 : List ℕ := [66161, 66169, 66173, 66179, 66191, 66221, 66239, 66271, 66293, 66301, 66337, 66343, 66347, 66359, 66361, 66373, 66377, 66383, 66403, 66413, 66431, 66449, 66457, 66463, 66467, 66491, 66499, 66509, 66523, 66529, 66533, 66541, 66553, 66569, 66571, 66587, 66593, 66601, 66617, 66629, 66643, 66653, 66683, 66697, 66701, 66713, 66721, 66733, 66739, 66749, 66751, 66763, 66791, 66797, 66809, 66821, 66841, 66851, 66853, 66863]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert110 : Atlas 66161 66877 part110 := by
  have h : part110 = (List.range' 66161 716).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 66161 716

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part111 : List ℕ := [66877, 66883, 66889, 66919, 66923, 66931, 66943, 66947, 66949, 66959, 66973, 66977, 67003, 67021, 67033, 67043, 67049, 67057, 67061, 67073, 67079, 67103, 67121, 67129, 67139, 67141, 67153, 67157, 67169, 67181, 67187, 67189, 67211, 67213, 67217, 67219, 67231, 67247, 67261, 67271, 67273, 67289, 67307, 67339, 67343, 67349, 67369, 67391, 67399, 67409, 67411, 67421, 67427, 67429, 67433, 67447, 67453, 67477, 67481, 67489]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert111 : Atlas 66877 67493 part111 := by
  have h : part111 = (List.range' 66877 616).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 66877 616

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part112 : List ℕ := [67493, 67499, 67511, 67523, 67531, 67537, 67547, 67559, 67567, 67577, 67579, 67589, 67601, 67607, 67619, 67631, 67651, 67679, 67699, 67709, 67723, 67733, 67741, 67751, 67757, 67759, 67763, 67777, 67783, 67789, 67801, 67807, 67819, 67829, 67843, 67853, 67867, 67883, 67891, 67901, 67927, 67931, 67933, 67939, 67943, 67957, 67961, 67967, 67979, 67987, 67993, 68023, 68041, 68053, 68059, 68071, 68087, 68099, 68111, 68113]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert112 : Atlas 67493 68141 part112 := by
  have h : part112 = (List.range' 67493 648).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 67493 648

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part113 : List ℕ := [68141, 68147, 68161, 68171, 68207, 68209, 68213, 68219, 68227, 68239, 68261, 68279, 68281, 68311, 68329, 68351, 68371, 68389, 68399, 68437, 68443, 68447, 68449, 68473, 68477, 68483, 68489, 68491, 68501, 68507, 68521, 68531, 68539, 68543, 68567, 68581, 68597, 68611, 68633, 68639, 68659, 68669, 68683, 68687, 68699, 68711, 68713, 68729, 68737, 68743, 68749, 68767, 68771, 68777, 68791, 68813, 68819, 68821, 68863, 68879]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert113 : Atlas 68141 68881 part113 := by
  have h : part113 = (List.range' 68141 740).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 68141 740

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part114 : List ℕ := [68881, 68891, 68897, 68899, 68903, 68909, 68917, 68927, 68947, 68963, 68993, 69001, 69011, 69019, 69029, 69031, 69061, 69067, 69073, 69109, 69119, 69127, 69143, 69149, 69151, 69163, 69191, 69193, 69197, 69203, 69221, 69233, 69239, 69247, 69257, 69259, 69263, 69313, 69317, 69337, 69341, 69371, 69379, 69383, 69389, 69401, 69403, 69427, 69431, 69439, 69457, 69463, 69467, 69473, 69481, 69491, 69493, 69497, 69499, 69539]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert114 : Atlas 68881 69557 part114 := by
  have h : part114 = (List.range' 68881 676).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 68881 676

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part115 : List ℕ := [69557, 69593, 69623, 69653, 69661, 69677, 69691, 69697, 69709, 69737, 69739, 69761, 69763, 69767, 69779, 69809, 69821, 69827, 69829, 69833, 69847, 69857, 69859, 69877, 69899, 69911, 69929, 69931, 69941, 69959, 69991, 69997, 70001, 70003, 70009, 70019, 70039, 70051, 70061, 70067, 70079, 70099, 70111, 70117, 70121, 70123, 70139, 70141, 70157, 70163, 70177, 70181, 70183, 70199, 70201, 70207, 70223, 70229, 70237, 70241]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert115 : Atlas 69557 70249 part115 := by
  have h : part115 = (List.range' 69557 692).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 69557 692

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part116 : List ℕ := [70249, 70271, 70289, 70297, 70309, 70313, 70321, 70327, 70351, 70373, 70379, 70381, 70393, 70423, 70429, 70439, 70451, 70457, 70459, 70481, 70487, 70489, 70501, 70507, 70529, 70537, 70549, 70571, 70573, 70583, 70589, 70607, 70619, 70621, 70627, 70639, 70657, 70663, 70667, 70687, 70709, 70717, 70729, 70753, 70769, 70783, 70793, 70823, 70841, 70843, 70849, 70853, 70867, 70877, 70879, 70891, 70901, 70913, 70919, 70921]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert116 : Atlas 70249 70937 part116 := by
  have h : part116 = (List.range' 70249 688).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 70249 688

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part117 : List ℕ := [70937, 70949, 70951, 70957, 70969, 70979, 70981, 70991, 70997, 70999, 71011, 71023, 71039, 71059, 71069, 71081, 71089, 71119, 71129, 71143, 71147, 71153, 71161, 71167, 71171, 71191, 71209, 71233, 71237, 71249, 71257, 71261, 71263, 71287, 71293, 71317, 71327, 71329, 71333, 71339, 71341, 71347, 71353, 71359, 71363, 71387, 71389, 71399, 71411, 71413, 71419, 71429, 71437, 71443, 71453, 71471, 71473, 71479, 71483, 71503]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert117 : Atlas 70937 71527 part117 := by
  have h : part117 = (List.range' 70937 590).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 70937 590

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part118 : List ℕ := [71527, 71537, 71549, 71551, 71563, 71569, 71593, 71597, 71633, 71647, 71663, 71671, 71693, 71699, 71707, 71711, 71713, 71719, 71741, 71761, 71777, 71789, 71807, 71809, 71821, 71837, 71843, 71849, 71861, 71867, 71879, 71881, 71887, 71899, 71909, 71917, 71933, 71941, 71947, 71963, 71971, 71983, 71987, 71993, 71999, 72019, 72031, 72043, 72047, 72053, 72073, 72077, 72089, 72091, 72101, 72103, 72109, 72139, 72161, 72167]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert118 : Atlas 71527 72169 part118 := by
  have h : part118 = (List.range' 71527 642).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 71527 642

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part119 : List ℕ := [72169, 72173, 72211, 72221, 72223, 72227, 72229, 72251, 72253, 72269, 72271, 72277, 72287, 72307, 72313, 72337, 72341, 72353, 72367, 72379, 72383, 72421, 72431, 72461, 72467, 72469, 72481, 72493, 72497, 72503, 72533, 72547, 72551, 72559, 72577, 72613, 72617, 72623, 72643, 72647, 72649, 72661, 72671, 72673, 72679, 72689, 72701, 72707, 72719, 72727, 72733, 72739, 72763, 72767, 72797, 72817, 72823, 72859, 72869, 72871]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert119 : Atlas 72169 72883 part119 := by
  have h : part119 = (List.range' 72169 714).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 72169 714

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part120 : List ℕ := [72883, 72889, 72893, 72901, 72907, 72911, 72923, 72931, 72937, 72949, 72953, 72959, 72973, 72977, 72997, 73009, 73013, 73019, 73037, 73039, 73043, 73061, 73063, 73079, 73091, 73121, 73127, 73133, 73141, 73181, 73189, 73237, 73243, 73259, 73277, 73291, 73303, 73309, 73327, 73331, 73351, 73361, 73363, 73369, 73379, 73387, 73417, 73421, 73433, 73453, 73459, 73471, 73477, 73483, 73517, 73523, 73529, 73547, 73553, 73561]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert120 : Atlas 72883 73571 part120 := by
  have h : part120 = (List.range' 72883 688).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 72883 688

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part121 : List ℕ := [73571, 73583, 73589, 73597, 73607, 73609, 73613, 73637, 73643, 73651, 73673, 73679, 73681, 73693, 73699, 73709, 73721, 73727, 73751, 73757, 73771, 73783, 73819, 73823, 73847, 73849, 73859, 73867, 73877, 73883, 73897, 73907, 73939, 73943, 73951, 73961, 73973, 73999, 74017, 74021, 74027, 74047, 74051, 74071, 74077, 74093, 74099, 74101, 74131, 74143, 74149, 74159, 74161, 74167, 74177, 74189, 74197, 74201, 74203, 74209]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert121 : Atlas 73571 74219 part121 := by
  have h : part121 = (List.range' 73571 648).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 73571 648

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part122 : List ℕ := [74219, 74231, 74257, 74279, 74287, 74293, 74297, 74311, 74317, 74323, 74353, 74357, 74363, 74377, 74381, 74383, 74411, 74413, 74419, 74441, 74449, 74453, 74471, 74489, 74507, 74509, 74521, 74527, 74531, 74551, 74561, 74567, 74573, 74587, 74597, 74609, 74611, 74623, 74653, 74687, 74699, 74707, 74713, 74717, 74719, 74729, 74731, 74747, 74759, 74761, 74771, 74779, 74797, 74821, 74827, 74831, 74843, 74857, 74861, 74869]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert122 : Atlas 74219 74873 part122 := by
  have h : part122 = (List.range' 74219 654).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 74219 654

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part123 : List ℕ := [74873, 74887, 74891, 74897, 74903, 74923, 74929, 74933, 74941, 74959, 75011, 75013, 75017, 75029, 75037, 75041, 75079, 75083, 75109, 75133, 75149, 75161, 75167, 75169, 75181, 75193, 75209, 75211, 75217, 75223, 75227, 75239, 75253, 75269, 75277, 75289, 75307, 75323, 75329, 75337, 75347, 75353, 75367, 75377, 75389, 75391, 75401, 75403, 75407, 75431, 75437, 75479, 75503, 75511, 75521, 75527, 75533, 75539, 75541, 75553]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert123 : Atlas 74873 75557 part123 := by
  have h : part123 = (List.range' 74873 684).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 74873 684

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part124 : List ℕ := [75557, 75571, 75577, 75583, 75611, 75617, 75619, 75629, 75641, 75653, 75659, 75679, 75683, 75689, 75703, 75707, 75709, 75721, 75731, 75743, 75767, 75773, 75781, 75787, 75793, 75797, 75821, 75833, 75853, 75869, 75883, 75913, 75931, 75937, 75941, 75967, 75979, 75983, 75989, 75991, 75997, 76001, 76003, 76031, 76039, 76079, 76081, 76091, 76099, 76103, 76123, 76129, 76147, 76157, 76159, 76163, 76207, 76213, 76231, 76243]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert124 : Atlas 75557 76249 part124 := by
  have h : part124 = (List.range' 75557 692).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 75557 692

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part125 : List ℕ := [76249, 76253, 76259, 76261, 76283, 76289, 76303, 76333, 76343, 76367, 76369, 76379, 76387, 76403, 76421, 76423, 76441, 76463, 76471, 76481, 76487, 76493, 76507, 76511, 76519, 76537, 76541, 76543, 76561, 76579, 76597, 76603, 76607, 76631, 76649, 76651, 76667, 76673, 76679, 76697, 76717, 76733, 76753, 76757, 76771, 76777, 76781, 76801, 76819, 76829, 76831, 76837, 76847, 76871, 76873, 76883, 76907, 76913, 76919, 76943]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert125 : Atlas 76249 76949 part125 := by
  have h : part125 = (List.range' 76249 700).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 76249 700

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part126 : List ℕ := [76949, 76961, 76963, 76991, 77003, 77017, 77023, 77029, 77041, 77047, 77069, 77081, 77093, 77101, 77137, 77141, 77153, 77167, 77171, 77191, 77201, 77213, 77237, 77239, 77243, 77249, 77261, 77263, 77267, 77269, 77279, 77291, 77317, 77323, 77339, 77347, 77351, 77359, 77369, 77377, 77383, 77417, 77419, 77431, 77447, 77471, 77477, 77479, 77489, 77491, 77509, 77513, 77521, 77527, 77543, 77549, 77551, 77557, 77563, 77569]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert126 : Atlas 76949 77573 part126 := by
  have h : part126 = (List.range' 76949 624).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 76949 624

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part127 : List ℕ := [77573, 77587, 77591, 77611, 77617, 77621, 77641, 77647, 77659, 77681, 77687, 77689, 77699, 77711, 77713, 77719, 77723, 77731, 77743, 77747, 77761, 77773, 77783, 77797, 77801, 77813, 77839, 77849, 77863, 77867, 77893, 77899, 77929, 77933, 77951, 77969, 77977, 77983, 77999, 78007, 78017, 78031, 78041, 78049, 78059, 78079, 78101, 78121, 78137, 78139, 78157, 78163, 78167, 78173, 78179, 78191, 78193, 78203, 78229, 78233]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert127 : Atlas 77573 78241 part127 := by
  have h : part127 = (List.range' 77573 668).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 77573 668

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part128 : List ℕ := [78241, 78259, 78277, 78283, 78301, 78307, 78311, 78317, 78341, 78347, 78367, 78401, 78427, 78437, 78439, 78467, 78479, 78487, 78497, 78509, 78511, 78517, 78539, 78541, 78553, 78569, 78571, 78577, 78583, 78593, 78607, 78623, 78643, 78649, 78653, 78691, 78697, 78707, 78713, 78721, 78737, 78779, 78781, 78787, 78791, 78797, 78803, 78809, 78823, 78839, 78853, 78857, 78877, 78887, 78889, 78893, 78901, 78919, 78929, 78941]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert128 : Atlas 78241 78977 part128 := by
  have h : part128 = (List.range' 78241 736).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 78241 736

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part129 : List ℕ := [78977, 78979, 78989, 79031, 79039, 79043, 79063, 79087, 79103, 79111, 79133, 79139, 79147, 79151, 79153, 79159, 79181, 79187, 79193, 79201, 79229, 79231, 79241, 79259, 79273, 79279, 79283, 79301, 79309, 79319, 79333, 79337, 79349, 79357, 79367, 79379, 79393, 79397, 79399, 79411, 79423, 79427, 79433, 79451, 79481, 79493, 79531, 79537, 79549, 79559, 79561, 79579, 79589, 79601, 79609, 79613, 79621, 79627, 79631, 79633]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert129 : Atlas 78977 79657 part129 := by
  have h : part129 = (List.range' 78977 680).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 78977 680

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part130 : List ℕ := [79657, 79669, 79687, 79691, 79693, 79697, 79699, 79757, 79769, 79777, 79801, 79811, 79813, 79817, 79823, 79829, 79841, 79843, 79847, 79861, 79867, 79873, 79889, 79901, 79903, 79907, 79939, 79943, 79967, 79973, 79979, 79987, 79997, 79999, 80021, 80039, 80051, 80071, 80077, 80107, 80111, 80141, 80147, 80149, 80153, 80167, 80173, 80177, 80191, 80207, 80209, 80221, 80231, 80233, 80239, 80251, 80263, 80273, 80279, 80287]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert130 : Atlas 79657 80309 part130 := by
  have h : part130 = (List.range' 79657 652).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 79657 652

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part131 : List ℕ := [80309, 80317, 80329, 80341, 80347, 80363, 80369, 80387, 80407, 80429, 80447, 80449, 80471, 80473, 80489, 80491, 80513, 80527, 80537, 80557, 80567, 80599, 80603, 80611, 80621, 80627, 80629, 80651, 80657, 80669, 80671, 80677, 80681, 80683, 80687, 80701, 80713, 80737, 80747, 80749, 80761, 80777, 80779, 80783, 80789, 80803, 80809, 80819, 80831, 80833, 80849, 80863, 80897, 80909, 80911, 80917, 80923, 80929, 80933, 80953]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert131 : Atlas 80309 80963 part131 := by
  have h : part131 = (List.range' 80309 654).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 80309 654

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part132 : List ℕ := [80963, 80989, 81001, 81013, 81017, 81019, 81023, 81031, 81041, 81043, 81047, 81049, 81071, 81077, 81083, 81097, 81101, 81119, 81131, 81157, 81163, 81173, 81181, 81197, 81199, 81203, 81223, 81233, 81239, 81281, 81283, 81293, 81299, 81307, 81331, 81343, 81349, 81353, 81359, 81371, 81373, 81401, 81409, 81421, 81439, 81457, 81463, 81509, 81517, 81527, 81533, 81547, 81551, 81553, 81559, 81563, 81569, 81611, 81619, 81629]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert132 : Atlas 80963 81637 part132 := by
  have h : part132 = (List.range' 80963 674).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 80963 674

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part133 : List ℕ := [81637, 81647, 81649, 81667, 81671, 81677, 81689, 81701, 81703, 81707, 81727, 81737, 81749, 81761, 81769, 81773, 81799, 81817, 81839, 81847, 81853, 81869, 81883, 81899, 81901, 81919, 81929, 81931, 81937, 81943, 81953, 81967, 81971, 81973, 82003, 82007, 82009, 82013, 82021, 82031, 82037, 82039, 82051, 82067, 82073, 82129, 82139, 82141, 82153, 82163, 82171, 82183, 82189, 82193, 82207, 82217, 82219, 82223, 82231, 82237]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert133 : Atlas 81637 82241 part133 := by
  have h : part133 = (List.range' 81637 604).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 81637 604

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part134 : List ℕ := [82241, 82261, 82267, 82279, 82301, 82307, 82339, 82349, 82351, 82361, 82373, 82387, 82393, 82421, 82457, 82463, 82469, 82471, 82483, 82487, 82493, 82499, 82507, 82529, 82531, 82549, 82559, 82561, 82567, 82571, 82591, 82601, 82609, 82613, 82619, 82633, 82651, 82657, 82699, 82721, 82723, 82727, 82729, 82757, 82759, 82763, 82781, 82787, 82793, 82799, 82811, 82813, 82837, 82847, 82883, 82889, 82891, 82903, 82913, 82939]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert134 : Atlas 82241 82963 part134 := by
  have h : part134 = (List.range' 82241 722).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 82241 722

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part135 : List ℕ := [82963, 82981, 82997, 83003, 83009, 83023, 83047, 83059, 83063, 83071, 83077, 83089, 83093, 83101, 83117, 83137, 83177, 83203, 83207, 83219, 83221, 83227, 83231, 83233, 83243, 83257, 83267, 83269, 83273, 83299, 83311, 83339, 83341, 83357, 83383, 83389, 83399, 83401, 83407, 83417, 83423, 83431, 83437, 83443, 83449, 83459, 83471, 83477, 83497, 83537, 83557, 83561, 83563, 83579, 83591, 83597, 83609, 83617, 83621, 83639]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert135 : Atlas 82963 83641 part135 := by
  have h : part135 = (List.range' 82963 678).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 82963 678

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part136 : List ℕ := [83641, 83653, 83663, 83689, 83701, 83717, 83719, 83737, 83761, 83773, 83777, 83791, 83813, 83833, 83843, 83857, 83869, 83873, 83891, 83903, 83911, 83921, 83933, 83939, 83969, 83983, 83987, 84011, 84017, 84047, 84053, 84059, 84061, 84067, 84089, 84121, 84127, 84131, 84137, 84143, 84163, 84179, 84181, 84191, 84199, 84211, 84221, 84223, 84229, 84239, 84247, 84263, 84299, 84307, 84313, 84317, 84319, 84347, 84349, 84377]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert136 : Atlas 83641 84389 part136 := by
  have h : part136 = (List.range' 83641 748).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 83641 748

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part137 : List ℕ := [84389, 84391, 84401, 84407, 84421, 84431, 84437, 84443, 84449, 84457, 84463, 84467, 84481, 84499, 84503, 84509, 84521, 84523, 84533, 84551, 84559, 84589, 84629, 84631, 84649, 84653, 84659, 84673, 84691, 84697, 84701, 84713, 84719, 84731, 84737, 84751, 84761, 84787, 84793, 84809, 84811, 84827, 84857, 84859, 84869, 84871, 84913, 84919, 84947, 84961, 84967, 84977, 84979, 84991, 85009, 85021, 85027, 85037, 85049, 85061]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert137 : Atlas 84389 85081 part137 := by
  have h : part137 = (List.range' 84389 692).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 84389 692

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part138 : List ℕ := [85081, 85087, 85091, 85093, 85103, 85109, 85121, 85133, 85147, 85159, 85193, 85199, 85201, 85213, 85223, 85229, 85237, 85243, 85247, 85259, 85297, 85303, 85313, 85331, 85333, 85361, 85363, 85369, 85381, 85411, 85427, 85429, 85439, 85447, 85451, 85453, 85469, 85487, 85513, 85517, 85523, 85531, 85549, 85571, 85577, 85597, 85601, 85607, 85619, 85621, 85627, 85639, 85643, 85661, 85667, 85669, 85691, 85703, 85711, 85717]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert138 : Atlas 85081 85733 part138 := by
  have h : part138 = (List.range' 85081 652).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 85081 652

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part139 : List ℕ := [85733, 85751, 85781, 85793, 85817, 85819, 85829, 85831, 85837, 85843, 85847, 85853, 85889, 85903, 85909, 85931, 85933, 85991, 85999, 86011, 86017, 86027, 86029, 86069, 86077, 86083, 86111, 86113, 86117, 86131, 86137, 86143, 86161, 86171, 86179, 86183, 86197, 86201, 86209, 86239, 86243, 86249, 86257, 86263, 86269, 86287, 86291, 86293, 86297, 86311, 86323, 86341, 86351, 86353, 86357, 86369, 86371, 86381, 86389, 86399]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert139 : Atlas 85733 86413 part139 := by
  have h : part139 = (List.range' 85733 680).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 85733 680

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part140 : List ℕ := [86413, 86423, 86441, 86453, 86461, 86467, 86477, 86491, 86501, 86509, 86531, 86533, 86539, 86561, 86573, 86579, 86587, 86599, 86627, 86629, 86677, 86689, 86693, 86711, 86719, 86729, 86743, 86753, 86767, 86771, 86783, 86813, 86837, 86843, 86851, 86857, 86861, 86869, 86923, 86927, 86929, 86939, 86951, 86959, 86969, 86981, 86993, 87011, 87013, 87037, 87041, 87049, 87071, 87083, 87103, 87107, 87119, 87121, 87133, 87149]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert140 : Atlas 86413 87151 part140 := by
  have h : part140 = (List.range' 86413 738).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 86413 738

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part141 : List ℕ := [87151, 87179, 87181, 87187, 87211, 87221, 87223, 87251, 87253, 87257, 87277, 87281, 87293, 87299, 87313, 87317, 87323, 87337, 87359, 87383, 87403, 87407, 87421, 87427, 87433, 87443, 87473, 87481, 87491, 87509, 87511, 87517, 87523, 87539, 87541, 87547, 87553, 87557, 87559, 87583, 87587, 87589, 87613, 87623, 87629, 87631, 87641, 87643, 87649, 87671, 87679, 87683, 87691, 87697, 87701, 87719, 87721, 87739, 87743, 87751]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert141 : Atlas 87151 87767 part141 := by
  have h : part141 = (List.range' 87151 616).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 87151 616

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part142 : List ℕ := [87767, 87793, 87797, 87803, 87811, 87833, 87853, 87869, 87877, 87881, 87887, 87911, 87917, 87931, 87943, 87959, 87961, 87973, 87977, 87991, 88001, 88003, 88007, 88019, 88037, 88069, 88079, 88093, 88117, 88129, 88169, 88177, 88211, 88223, 88237, 88241, 88259, 88261, 88289, 88301, 88321, 88327, 88337, 88339, 88379, 88397, 88411, 88423, 88427, 88463, 88469, 88471, 88493, 88499, 88513, 88523, 88547, 88589, 88591, 88607]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert142 : Atlas 87767 88609 part142 := by
  have h : part142 = (List.range' 87767 842).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 87767 842

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part143 : List ℕ := [88609, 88643, 88651, 88657, 88661, 88663, 88667, 88681, 88721, 88729, 88741, 88747, 88771, 88789, 88793, 88799, 88801, 88807, 88811, 88813, 88817, 88819, 88843, 88853, 88861, 88867, 88873, 88883, 88897, 88903, 88919, 88937, 88951, 88969, 88993, 88997, 89003, 89009, 89017, 89021, 89041, 89051, 89057, 89069, 89071, 89083, 89087, 89101, 89107, 89113, 89119, 89123, 89137, 89153, 89189, 89203, 89209, 89213, 89227, 89231]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert143 : Atlas 88609 89237 part143 := by
  have h : part143 = (List.range' 88609 628).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 88609 628

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part144 : List ℕ := [89237, 89261, 89269, 89273, 89293, 89303, 89317, 89329, 89363, 89371, 89381, 89387, 89393, 89399, 89413, 89417, 89431, 89443, 89449, 89459, 89477, 89491, 89501, 89513, 89519, 89521, 89527, 89533, 89561, 89563, 89567, 89591, 89597, 89599, 89603, 89611, 89627, 89633, 89653, 89657, 89659, 89669, 89671, 89681, 89689, 89753, 89759, 89767, 89779, 89783, 89797, 89809, 89819, 89821, 89833, 89839, 89849, 89867, 89891, 89897]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert144 : Atlas 89237 89899 part144 := by
  have h : part144 = (List.range' 89237 662).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 89237 662

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def part145 : List ℕ := [89899, 89909, 89917, 89923, 89939, 89959, 89963, 89977, 89983, 89989]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert145 : Atlas 89899 90000 part145 := by
  have h : part145 = (List.range' 89899 101).filter primeFilter := by decide +kernel
  rw [h]
  exact atlasRange 89899 101

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def wide : List ℕ := (part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15 ++ (part16 ++ (part17 ++ (part18 ++ (part19 ++ (part20 ++ (part21 ++ (part22 ++ (part23 ++ (part24 ++ (part25 ++ (part26 ++ (part27 ++ (part28 ++ (part29 ++ (part30 ++ (part31 ++ (part32 ++ (part33 ++ (part34 ++ (part35 ++ (part36 ++ (part37 ++ (part38 ++ (part39 ++ (part40 ++ (part41 ++ (part42 ++ (part43 ++ (part44 ++ (part45 ++ (part46 ++ (part47 ++ (part48 ++ (part49 ++ (part50 ++ (part51 ++ (part52 ++ (part53 ++ (part54 ++ (part55 ++ (part56 ++ (part57 ++ (part58 ++ (part59 ++ (part60 ++ (part61 ++ (part62 ++ (part63 ++ (part64 ++ (part65 ++ (part66 ++ (part67 ++ (part68 ++ (part69 ++ (part70 ++ (part71 ++ (part72 ++ (part73 ++ (part74 ++ (part75 ++ (part76 ++ (part77 ++ (part78 ++ (part79 ++ (part80 ++ (part81 ++ (part82 ++ (part83 ++ (part84 ++ (part85 ++ (part86 ++ (part87 ++ (part88 ++ (part89 ++ (part90 ++ (part91 ++ (part92 ++ (part93 ++ (part94 ++ (part95 ++ (part96 ++ (part97 ++ (part98 ++ (part99 ++ (part100 ++ (part101 ++ (part102 ++ (part103 ++ (part104 ++ (part105 ++ (part106 ++ (part107 ++ (part108 ++ (part109 ++ (part110 ++ (part111 ++ (part112 ++ (part113 ++ (part114 ++ (part115 ++ (part116 ++ (part117 ++ (part118 ++ (part119 ++ (part120 ++ (part121 ++ (part122 ++ (part123 ++ (part124 ++ (part125 ++ (part126 ++ (part127 ++ (part128 ++ (part129 ++ (part130 ++ (part131 ++ (part132 ++ (part133 ++ (part134 ++ (part135 ++ (part136 ++ (part137 ++ (part138 ++ (part139 ++ (part140 ++ (part141 ++ (part142 ++ (part143 ++ (part144 ++ part145)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wideAtlas : Atlas 7 90000 wide := (atlasJoin cert0 (atlasJoin cert1 (atlasJoin cert2 (atlasJoin cert3 (atlasJoin cert4 (atlasJoin cert5 (atlasJoin cert6 (atlasJoin cert7 (atlasJoin cert8 (atlasJoin cert9 (atlasJoin cert10 (atlasJoin cert11 (atlasJoin cert12 (atlasJoin cert13 (atlasJoin cert14 (atlasJoin cert15 (atlasJoin cert16 (atlasJoin cert17 (atlasJoin cert18 (atlasJoin cert19 (atlasJoin cert20 (atlasJoin cert21 (atlasJoin cert22 (atlasJoin cert23 (atlasJoin cert24 (atlasJoin cert25 (atlasJoin cert26 (atlasJoin cert27 (atlasJoin cert28 (atlasJoin cert29 (atlasJoin cert30 (atlasJoin cert31 (atlasJoin cert32 (atlasJoin cert33 (atlasJoin cert34 (atlasJoin cert35 (atlasJoin cert36 (atlasJoin cert37 (atlasJoin cert38 (atlasJoin cert39 (atlasJoin cert40 (atlasJoin cert41 (atlasJoin cert42 (atlasJoin cert43 (atlasJoin cert44 (atlasJoin cert45 (atlasJoin cert46 (atlasJoin cert47 (atlasJoin cert48 (atlasJoin cert49 (atlasJoin cert50 (atlasJoin cert51 (atlasJoin cert52 (atlasJoin cert53 (atlasJoin cert54 (atlasJoin cert55 (atlasJoin cert56 (atlasJoin cert57 (atlasJoin cert58 (atlasJoin cert59 (atlasJoin cert60 (atlasJoin cert61 (atlasJoin cert62 (atlasJoin cert63 (atlasJoin cert64 (atlasJoin cert65 (atlasJoin cert66 (atlasJoin cert67 (atlasJoin cert68 (atlasJoin cert69 (atlasJoin cert70 (atlasJoin cert71 (atlasJoin cert72 (atlasJoin cert73 (atlasJoin cert74 (atlasJoin cert75 (atlasJoin cert76 (atlasJoin cert77 (atlasJoin cert78 (atlasJoin cert79 (atlasJoin cert80 (atlasJoin cert81 (atlasJoin cert82 (atlasJoin cert83 (atlasJoin cert84 (atlasJoin cert85 (atlasJoin cert86 (atlasJoin cert87 (atlasJoin cert88 (atlasJoin cert89 (atlasJoin cert90 (atlasJoin cert91 (atlasJoin cert92 (atlasJoin cert93 (atlasJoin cert94 (atlasJoin cert95 (atlasJoin cert96 (atlasJoin cert97 (atlasJoin cert98 (atlasJoin cert99 (atlasJoin cert100 (atlasJoin cert101 (atlasJoin cert102 (atlasJoin cert103 (atlasJoin cert104 (atlasJoin cert105 (atlasJoin cert106 (atlasJoin cert107 (atlasJoin cert108 (atlasJoin cert109 (atlasJoin cert110 (atlasJoin cert111 (atlasJoin cert112 (atlasJoin cert113 (atlasJoin cert114 (atlasJoin cert115 (atlasJoin cert116 (atlasJoin cert117 (atlasJoin cert118 (atlasJoin cert119 (atlasJoin cert120 (atlasJoin cert121 (atlasJoin cert122 (atlasJoin cert123 (atlasJoin cert124 (atlasJoin cert125 (atlasJoin cert126 (atlasJoin cert127 (atlasJoin cert128 (atlasJoin cert129 (atlasJoin cert130 (atlasJoin cert131 (atlasJoin cert132 (atlasJoin cert133 (atlasJoin cert134 (atlasJoin cert135 (atlasJoin cert136 (atlasJoin cert137 (atlasJoin cert138 (atlasJoin cert139 (atlasJoin cert140 (atlasJoin cert141 (atlasJoin cert142 (atlasJoin cert143 (atlasJoin cert144 cert145)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end OMA.SixAtlas


open ArithmeticFunction
namespace OMA.SixSearch
open OMA.SixInterval OMA.SixInterval.H3

private theorem after_prime_lower {n p e : ℕ} {pre tail : List (ℕ×ℕ)}
    (h : Actual n (pre ++ (p,e)::tail)) (a) (hm : a ∈ tail) : p < a.1 :=
  (List.pairwise_cons.mp (List.pairwise_append.mp h.sorted).2.1).1 a hm

private theorem prime_coprime_prefix {n p e : ℕ} {pre tail : List (ℕ×ℕ)}
    (h : Actual n (pre ++ (p,e)::tail)) : p.Prime ∧ p.Coprime (factValue pre) := by
  have pr := h.factors (p,e) (List.mem_append_right _ (.head _))
  have cd := (factValid_append_split h.valid).2.2
  have dv : p ∣ factValue ((p,e)::tail) :=
    dvd_mul_of_dvd_left (dvd_pow_self p (by omega : e≠0)) _
  exact ⟨pr.1,(cd.coprime_dvd_right dv).symm⟩

private theorem finish_two {n p e q f v lo L : ℕ} {pre : List (ℕ×ℕ)} {ps : List ℕ}
    (h : Actual n (pre ++ [(p,e),(q,f)])) (hc : n<10^21)
    (pa : Atlas lo v ps) (low : 2≤lo) (lp : lo≤p) (hL : 0<L)
    (cover : GrowCover (factValue pre) L)
    (check : primes12 v 1 (factValue pre) (factSigma pre)
      (fun p _ x y ps => afterFive v L (factValue pre) (factSigma pre) p x y ps) ps = true) :
    n.Pseudoperfect := by
  let pre' := pre ++ [(p,e)]
  have h' : Actual n (pre' ++ [(q,f)]) := by simpa [pre'] using h
  obtain ⟨rest, ar, ch⟩ := h.primes12_extract hc (by simp) pa low lp check
  let k := factValue pre
  let s := factSigma pre
  have kv : factValue pre' = k * p^e := by simp [pre',k,factValue_append_factors,factValue]
  have sv : factSigma pre' = s * geom p e := by simp [pre',s,factSigma_append,factSigma]
  have pq : p < q := after_prime_lower h (q,f) (by simp)
  have no := h'.cut12_false hc ar (by omega) (by simp [pq])
  change tailCut v 1 (factValue pre') (factSigma pre') rest = false at no
  change afterFive v L k s p (k*p^e) (s*geom p e) rest = true at ch
  rw [afterFive,←kv,←sv,no,Bool.false_or,Bool.and_eq_true] at ch
  obtain ⟨scp,fin⟩ := ch
  simp only [scalarRange, Bool.and_eq_true, decide_eq_true_eq] at scp
  obtain ⟨pr,cp⟩ := prime_coprime_prefix h
  obtain ⟨prq,cpq⟩ := prime_coprime_prefix h'
  have valid := (factValid_append_split h.valid).1
  have valid' := (factValid_append_split h'.valid).1
  have ky : sigma 1 k = s := sigmaFact _ valid
  have ks : k ≤ s := ky ▸ sigmaLower k
  have kp : 0<k := factValue_pos_of_valid valid
  have base : Cover k.properDivisors L (s-k-L) := by
    change GrowCover k L at cover
    simpa only [GrowCover,properSum_eq_sigmaSub,ky] using cover
  have cov := coverPrimePowerScalar (e:=e) pr kp cp
    (ky.trans (Nat.sub_add_cancel ks).symm) hL scp.1.1 base scp.1.2 scp.2
  rw [←kv] at cov
  have ky' := sigmaFact pre' valid'
  rw [ky'] at cov
  have value : factValue pre' * q^f = n := by
    simpa only [factValue_append_factors,factValue,mul_one] using h'.value
  rw [←value] at hc ⊢
  have ab : 2*n < sigma 1 n := by
    have hab := h.abundant
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Abundant at hab
    omega
  rw [←value] at ab
  exact terminalPseudo fin (factValue_pos_of_valid valid') ky' prq cpq
    (ar.head_le prq pq) (h'.factors (q,f) (List.mem_append_right _ (.head _))).2.2
    (by have ht := exp_lt_49 h' (value ▸ hc); omega) hc ab
    (fun i hi => h'.deficientPartial hi) hL cov

end OMA.SixSearch

namespace OMA.SixSearch
open OMA.SixInterval OMA.SixInterval.H3

private theorem extract_step {n p e v lo : ℕ} {pre tail : List (ℕ×ℕ)} {ps : List ℕ}
    (h : Actual n (pre ++ (p,e)::tail)) (hc : n < 10^21) (ht : tail ≠ [])
    (pa : Atlas lo v ps) (low : 2≤lo) (lp : lo≤p)
    {step : ℕ→ℕ→ℕ→ℕ→List ℕ→Bool}
    (check : primes12 v tail.length (factValue pre) (factSigma pre) step ps=true) :
    ∃ rest, Atlas (p+1) v rest ∧ step p e (factValue (pre++[(p,e)]))
      (factSigma (pre++[(p,e)])) rest=true := by
  obtain ⟨rest,ar,hc⟩ := h.primes12_extract hc ht pa low lp check
  exact ⟨rest,ar,by simpa only [factValue_append_factors,factSigma_append,factValue,
    factSigma,mul_one] using hc⟩

theorem six_of_table {n a b r c t d p e q f v : ℕ} {ps : List ℕ}
    (h : Actual n [(3,a),(7,b),(r,c),(t,d),(p,e),(q,f)]) (hc : n<10^21)
    (ha : 0<a) (hr11 : a=1 → r=11) (ar : Atlas 7 v ps) (check : root v a ps=true) : n.Pseudoperfect := by
  let pre1 : List (ℕ×ℕ) := [(3,a)]
  let pre2 := pre1++[(7,b)]
  let pre3 := pre2++[(r,c)]
  let pre4 := pre3++[(t,d)]
  have h1 : Actual n (pre1++[(7,b),(r,c),(t,d),(p,e),(q,f)]) := h
  have h2 : Actual n (pre2++[(r,c),(t,d),(p,e),(q,f)]) := h
  have h3 : Actual n (pre3++[(t,d),(p,e),(q,f)]) := h
  have h4 : Actual n (pre4++[(p,e),(q,f)]) := h
  have rb := h.factors (7,b) (by simp)
  have rc := h.factors (r,c) (by simp)
  have rd := h.factors (t,d) (by simp)
  have hr : 7<r := after_prime_lower h1 (r,c) (by simp)
  have ht : r<t := after_prime_lower h2 (t,d) (by simp)
  have hp : t<p := after_prime_lower h3 (p,e) (by simp)
  have hq : t<q := after_prime_lower h3 (q,f) (by simp)
  have chk : primes12 v 4 (factValue pre1) (factSigma pre1)
      (fun p _ x y qs => p != 7 || afterTwo v (min 2 a) x y qs) ps=true := by
    simpa only [root,pre1,factValue,factSigma,mul_one,geomExec_eq_geom] using check
  obtain ⟨l2,ar2,ok2⟩ := extract_step h1 hc (by simp) ar (by decide) le_rfl chk
  change afterTwo v (min 2 a) (factValue pre2) (factSigma pre2) l2=true at ok2
  obtain ⟨l3,ar3,ok3⟩ := extract_step h2 hc (by simp) ar2 (by decide) hr ok2
  have pass : ((min 2 a == 1) && (r != 11)) = false := by
    by_cases h : a=1
    · simp [h, hr11 h]
    · have : 2≤a := by omega
      simp [Nat.min_eq_left this]
  change (((min 2 a == 1) && (r != 11)) || afterThree v (min 2 a) r (factValue pre3) (factSigma pre3) l3)=true at ok3
  rw [pass,Bool.false_or] at ok3
  obtain ⟨l4,ar4,ok4⟩ := extract_step h3 hc (by simp) ar3 (by omega) ht ok3
  change afterFour v (min 2 a) r t (factValue pre4) (factSigma pre4) l4=true at ok4
  have no := h4.cut12_false hc ar4 (by omega) (by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | tail
    · exact hp
    · have eq := List.mem_singleton.mp tail
      subst z
      exact hq)
  change tailCut v 2 (factValue pre4) (factSigma pre4) l4=false at no
  rw [afterFour_spec,no,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at ok4
  have cover := allExponents (lower_checked ok4.1) rc.1.pos rd.1.pos (Nat.min_le_right 2 a) rb.2.2 rc.2.2 rd.2.2
  have cov : GrowCover (factValue pre4) (lower (min 2 a) r t) := by
    simpa only [pre4,pre3,pre2,pre1,List.cons_append,List.nil_append,
      factValue,mul_one,mul_assoc] using cover
  have alternatives := ok4.2
  simp only [Bool.or_eq_true] at alternatives
  rcases alternatives with (gcd|capcase)|checked
  · exact bulk_two h4 hc ok4.1 cov gcd
  · let k := factValue pre4
    let s' := factSigma pre4
    let g := (2*k).gcd s'
    let u := min 2 a
    have divn : factValue pre4 ∣ n := by
      refine ⟨factValue [(p,e),(q,f)],?_⟩
      exact h4.value.symm.trans (factValue_append_factors ..)
    have sd : factSigma pre4 ∣ sigma 1 n := prefix_sigma_dvd h4
    have fd : 2*k∣2*n := Nat.mul_dvd_mul_left _ divn
    have oddn : Odd n := by
      rw [←h4.value]
      exact odd_value _ (fun x mem => (h4.factors x mem).2.1)
    have baseD : 3^u*7*r*t ∣ k := by
      have hbase : 3^u*7*r*t ∣ 3^a*7^b*r^c*t^d :=
        Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow _ (Nat.min_le_right ..))
          (dvd_pow_self 7 (by omega))) (dvd_pow_self r (by omega))) (dvd_pow_self t (by omega))
      simpa only [k,pre4,pre3,pre2,pre1,factValue_append_factors,factValue,mul_one,Nat.mul_assoc] using hbase
    simp only [capBranch,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at capcase
    apply bulk_cap_two h4 hc ok4.1 cov (show 0 < max (t+1) (s'/(2*k-s')+1) by omega)
      (first_remaining_lower h4 hc hp) _ capcase.1
    intro E positive lo eq
    have gn : g∣2*n := (Nat.gcd_dvd_left (2*k) s').trans fd
    have gs : g∣sigma 1 n := (Nat.gcd_dvd_right (2*k) s').trans sd
    have ed : g ∣ E := (Nat.dvd_add_right gn).mp (eq.symm ▸ gs)
    have ck : smallOK (seedLow u r t) (lower u r t) g s'=true := by
      rcases capcase.2 with big|ok
      · change lower u r t≤g at big
        change E<lower u r t at lo
        exact (lo.not_ge (big.trans (Nat.le_of_dvd positive ed))).elim
      · exact ok
    have bit := smallOK_sound ck positive lo ed (fun hfour => excess_mod_four oddn sd hfour eq)
    exact pseudo_from_small_seed h.abundant (baseD.trans divn) eq
      (lowBits_sound (lower_checked ok4.1) (seedLow_sound bit))
  · exact finish_two h4 hc ar4 (by omega) hp ok4.1 cov checked

end OMA.SixSearch


/- Extract the six ordered prime factors from the registered target. -/
namespace OMA.SixSearch
open OMA.SixInterval OMA.SixInterval.H3

theorem solve_if_checked {v : ℕ} {ps : List ℕ} (ar : Atlas 7 v ps)
    (checked : ∀ a, 0<a → a<49 → root v a ps=true) :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1.H3 := by
  intro n hc ho ab prim card dvd3 no5 dvd7 once
  have h := sortedFactors_actual ho ab prim
  have sz := h.card.trans card
  obtain ⟨⟨x,a⟩,t1,ey1,l1⟩ := List.length_eq_succ_iff.mp sz
  obtain ⟨⟨y,b⟩,t2,ey2,l2⟩ := List.length_eq_succ_iff.mp l1
  obtain ⟨⟨r,c⟩,t3,ey3,l3⟩ := List.length_eq_succ_iff.mp l2
  obtain ⟨⟨t,d⟩,t4,ey4,l4⟩ := List.length_eq_succ_iff.mp l3
  obtain ⟨⟨p,e⟩,t5,ey5,l5⟩ := List.length_eq_succ_iff.mp l4
  obtain ⟨⟨q,f⟩,t6,ey6,l6⟩ := List.length_eq_succ_iff.mp l5
  have ef : sortedFactors n = [(x,a),(y,b),(r,c),(t,d),(p,e),(q,f)] := by
    simp only [←ey1,←ey2,←ey3,←ey4,←ey5,←ey6,List.length_eq_zero_iff.mp l6]
  rw [ef] at h
  have mem (j : ℕ) (pr : j.Prime) (dj : j∣n) :
      (j,n.factorization j) ∈ [(x,a),(y,b),(r,c),(t,d),(p,e),(q,f)] := by
    rw [←ef]
    exact List.mem_map.mpr ⟨j, by simpa using Nat.mem_primeFactors.mpr ⟨pr,dj,ab.pos.ne'⟩,rfl⟩
  have m3 := mem 3 (by decide) dvd3
  have hx := h.factors (x,a) (.head _)
  have hx2 := hx.1.two_le
  have hxodd := hx.2.1.not_two_dvd_nat
  obtain ⟨rfl,rfl⟩ : x=3 ∧ a=n.factorization 3 := by
    rcases List.mem_cons.mp m3 with eq|hm
    · exact ⟨(congrArg Prod.fst eq).symm,(congrArg Prod.snd eq).symm⟩
    · have hlt := (List.pairwise_cons.mp h.sorted).1 _ hm
      change x<3 at hlt
      omega
  have m7 := mem 7 (by decide) dvd7
  have hy := h.factors (y,b) (by simp)
  have xy := (List.pairwise_cons.mp h.sorted).1 (y,b) (.head _)
  change 3<y at xy
  have yne : y≠5 := by
    intro h5
    subst y
    apply no5
    have supp := factorSupport (xs:=[(3,n.factorization 3),(5,b),(r,c),(t,d),(p,e),(q,f)])
      (fun a ha => ⟨(h.factors a ha).1,(h.factors a ha).2.2⟩)
    rw [h.value] at supp
    exact Nat.dvd_of_mem_primeFactors (supp ▸ by simp)
  have y7 : y=7 := by
    rcases List.mem_cons.mp m7 with hh | hm
    · have := congrArg Prod.fst hh
      omega
    rcases List.mem_cons.mp hm with hh | hm
    · exact (congrArg Prod.fst hh).symm
    have ylt := (List.pairwise_cons.mp (List.pairwise_cons.mp h.sorted).2).1 _ hm
    change y<7 at ylt
    have yo := hy.2.1.not_two_dvd_nat
    omega
  subst y
  have ha : 0 < n.factorization 3 := hx.2.2
  have hr11 (one : n.factorization 3=1) : r=11 := by
    have hm := mem 11 (by decide) (once one)
    rcases List.mem_cons.mp hm with eq|hm
    · have hh : 11=3 := congrArg Prod.fst eq
      omega
    rcases List.mem_cons.mp hm with eq|hm
    · have hh : 11=7 := congrArg Prod.fst eq
      omega
    rcases List.mem_cons.mp hm with eq|hm
    · exact (congrArg Prod.fst eq).symm
    have sort' := (List.pairwise_cons.mp (List.pairwise_cons.mp h.sorted).2).2
    have rlt := (List.pairwise_cons.mp sort').1 _ hm
    change r<11 at rlt
    have ylt := (List.pairwise_cons.mp (List.pairwise_cons.mp h.sorted).2).1 (r,c) (.head _)
    change 7<r at ylt
    have pr := (h.factors (r,c) (by simp)).1
    interval_cases r <;> norm_num at pr
  have hf : Actual n ([] ++ (3,n.factorization 3)::[(7,b),(r,c),(t,d),(p,e),(q,f)]) := h
  have bound := exp_lt_49 hf hc
  exact six_of_table h hc ha hr11 ar (checked _ ha bound)

end OMA.SixSearch


namespace OMA.SixSearch
open OMA.SixAtlas

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_1 : root 90000 1 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_2 : root 90000 2 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_3 : root 90000 3 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_4 : root 90000 4 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_5 : root 90000 5 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_6 : root 90000 6 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_7 : root 90000 7 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_8 : root 90000 8 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_9 : root 90000 9 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_10 : root 90000 10 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_11 : root 90000 11 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_12 : root 90000 12 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_13 : root 90000 13 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_14 : root 90000 14 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_15 : root 90000 15 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_16 : root 90000 16 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_17 : root 90000 17 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_18 : root 90000 18 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_19 : root 90000 19 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_20 : root 90000 20 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_21 : root 90000 21 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_22 : root 90000 22 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_23 : root 90000 23 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_24 : root 90000 24 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_25 : root 90000 25 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_26 : root 90000 26 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_27 : root 90000 27 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_28 : root 90000 28 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_29 : root 90000 29 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_30 : root 90000 30 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_31 : root 90000 31 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_32 : root 90000 32 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_33 : root 90000 33 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_34 : root 90000 34 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_35 : root 90000 35 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_36 : root 90000 36 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_37 : root 90000 37 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_38 : root 90000 38 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_39 : root 90000 39 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_40 : root 90000 40 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_41 : root 90000 41 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_42 : root 90000 42 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_43 : root 90000 43 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_44 : root 90000 44 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_45 : root 90000 45 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_46 : root 90000 46 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_47 : root 90000 47 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_48 : root 90000 48 wide = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedRoot (e : ℕ) (he : 0 < e) (hb : e < 49) : root 90000 e wide = true := by
  interval_cases e
  · exact case_1
  · exact case_2
  · exact case_3
  · exact case_4
  · exact case_5
  · exact case_6
  · exact case_7
  · exact case_8
  · exact case_9
  · exact case_10
  · exact case_11
  · exact case_12
  · exact case_13
  · exact case_14
  · exact case_15
  · exact case_16
  · exact case_17
  · exact case_18
  · exact case_19
  · exact case_20
  · exact case_21
  · exact case_22
  · exact case_23
  · exact case_24
  · exact case_25
  · exact case_26
  · exact case_27
  · exact case_28
  · exact case_29
  · exact case_30
  · exact case_31
  · exact case_32
  · exact case_33
  · exact case_34
  · exact case_35
  · exact case_36
  · exact case_37
  · exact case_38
  · exact case_39
  · exact case_40
  · exact case_41
  · exact case_42
  · exact case_43
  · exact case_44
  · exact case_45
  · exact case_46
  · exact case_47
  · exact case_48

end OMA.SixSearch

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1.H3 :=
  OMA.SixSearch.solve_if_checked OMA.SixAtlas.wideAtlas OMA.SixSearch.checkedRoot

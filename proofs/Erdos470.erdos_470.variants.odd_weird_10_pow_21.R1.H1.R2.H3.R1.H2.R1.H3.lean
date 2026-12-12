import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1

/-!
Every candidate has seven distinct prime factors. Sorted by size, their first
four primes have one of seven possible supports. Divisor subset sums of seven
explicit starting integers fill an interval. Raising an existing exponent and
adjoining powers of a new prime both preserve interval coverage under the
arithmetic checks below. These checks treat the largest possible prime as a
whole interval. The resulting interval of proper-divisor sums contains n.
-/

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

namespace OMA.WeirdSeven.H3

def atlasChunk0 : List ℕ := [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587]

def atlasChunk1 : List ℕ := [593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279]

def atlasChunk2 : List ℕ := [1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027]

def atlasChunk3 : List ℕ := [2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797]

def atlasChunk4 : List ℕ := [2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623]

def atlasChunk5 : List ℕ := [3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463]

def atlasChunk6 : List ℕ := [4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347]

def atlasChunk7 : List ℕ := [5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203]

def atlasChunk8 : List ℕ := [6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057]

def atlasChunk9 : List ℕ := [7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993]

def atlasChunk10 : List ℕ := [8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863, 8867, 8887]

def atlasChunk11 : List ℕ := [8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9743, 9749, 9767, 9769, 9781, 9787]

def atlasChunk12 : List ℕ := [9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973, 10007, 10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111, 10133, 10139, 10141, 10151, 10159, 10163, 10169, 10177, 10181, 10193, 10211, 10223, 10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303, 10313, 10321, 10331, 10333, 10337, 10343, 10357, 10369, 10391, 10399, 10427, 10429, 10433, 10453, 10457, 10459, 10463, 10477, 10487, 10499, 10501, 10513, 10529, 10531, 10559, 10567, 10589, 10597, 10601, 10607, 10613, 10627, 10631, 10639, 10651, 10657, 10663, 10667, 10687, 10691, 10709, 10711, 10723]

def atlasChunk13 : List ℕ := [10729, 10733, 10739, 10753, 10771, 10781, 10789, 10799, 10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883, 10889, 10891, 10903, 10909, 10937, 10939, 10949, 10957, 10973, 10979, 10987, 10993, 11003, 11027, 11047, 11057, 11059, 11069, 11071, 11083, 11087, 11093, 11113, 11117, 11119, 11131, 11149, 11159, 11161, 11171, 11173, 11177, 11197, 11213, 11239, 11243, 11251, 11257, 11261, 11273, 11279, 11287, 11299, 11311, 11317, 11321, 11329, 11351, 11353, 11369, 11383, 11393, 11399, 11411, 11423, 11437, 11443, 11447, 11467, 11471, 11483, 11489, 11491, 11497, 11503, 11519, 11527, 11549, 11551, 11579, 11587, 11593, 11597, 11617, 11621, 11633, 11657, 11677, 11681, 11689, 11699, 11701, 11717, 11719]

def atlasChunk14 : List ℕ := [11731, 11743, 11777, 11779, 11783, 11789, 11801, 11807, 11813, 11821, 11827, 11831, 11833, 11839, 11863, 11867, 11887, 11897, 11903, 11909, 11923, 11927, 11933, 11939, 11941, 11953, 11959, 11969, 11971, 11981, 11987, 12007, 12011, 12037, 12041, 12043, 12049, 12071, 12073, 12097, 12101, 12107, 12109, 12113, 12119, 12143, 12149, 12157, 12161, 12163, 12197, 12203, 12211, 12227, 12239, 12241, 12251, 12253, 12263, 12269, 12277, 12281, 12289, 12301, 12323, 12329, 12343, 12347, 12373, 12377, 12379, 12391, 12401, 12409, 12413, 12421, 12433, 12437, 12451, 12457, 12473, 12479, 12487, 12491, 12497, 12503, 12511, 12517, 12527, 12539, 12541, 12547, 12553, 12569, 12577, 12583, 12589, 12601, 12611, 12613]

def atlasChunk15 : List ℕ := [12619, 12637, 12641, 12647, 12653, 12659, 12671, 12689, 12697, 12703, 12713, 12721, 12739, 12743, 12757, 12763, 12781, 12791, 12799, 12809, 12821, 12823, 12829, 12841, 12853, 12889, 12893, 12899, 12907, 12911, 12917, 12919, 12923, 12941, 12953, 12959, 12967, 12973, 12979, 12983]

def atlas : List ℕ := atlasChunk0 ++ atlasChunk1 ++ atlasChunk2 ++ atlasChunk3 ++ atlasChunk4 ++ atlasChunk5 ++ atlasChunk6 ++ atlasChunk7 ++ atlasChunk8 ++ atlasChunk9 ++ atlasChunk10 ++ atlasChunk11 ++ atlasChunk12 ++ atlasChunk13 ++ atlasChunk14 ++ atlasChunk15

end OMA.WeirdSeven.H3

namespace OMA.WeirdSeven.H3

private def atlasCandidate (n : ℕ) : Bool :=
  (List.range' 2 113).all (fun d => d == n || n % d != 0)

private theorem atlasCandidate_iff {n : ℕ} (lo : 18 ≤ n) (hi : n < 13000) :
    atlasCandidate n = true ↔ n.Prime := by
  rw [atlasCandidate, List.all_eq_true]
  constructor
  · intro h
    by_contra hn
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hn
    have hsmall : n.minFac < 115 := by
      by_contra! hh
      have hh' := Nat.pow_le_pow_left hh 2
      norm_num at hh'
      omega
    have hh := h n.minFac (List.mem_range'_1.mpr ⟨(Nat.minFac_prime (by omega : n ≠ 1)).two_le, hsmall⟩)
    have hlt := (Nat.not_prime_iff_minFac_lt (by omega : 2 ≤ n)).mp hn
    simp [Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n), hlt.ne] at hh
  · intro hp d hd
    have htwo := (List.mem_range'_1.mp hd).1
    by_cases h : n % d = 0
    · have he := ((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)).resolve_left (by omega)
      simp [he]
    · simp [h]

private def atlasPart (lo count : ℕ) : List ℕ :=
  (List.range' lo count).filter atlasCandidate

private theorem atlasPart_join (a b c : ℕ) :
    atlasPart a b ++ atlasPart (a+b) c = atlasPart a (b+c) := by
  simp only [atlasPart, ← List.filter_append, List.range'_append_1]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem atlasPart0 : atlasChunk0 = atlasPart 18 575 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem atlasPart1 : atlasChunk1 = atlasPart 593 690 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem atlasPart2 : atlasChunk2 = atlasPart 1283 746 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem atlasPart3 : atlasChunk3 = atlasPart 2029 772 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem atlasPart4 : atlasChunk4 = atlasPart 2801 830 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem atlasPart5 : atlasChunk5 = atlasPart 3631 850 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem atlasPart6 : atlasChunk6 = atlasPart 4481 870 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem atlasPart7 : atlasChunk7 = atlasPart 5351 860 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem atlasPart8 : atlasChunk8 = atlasPart 6211 858 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem atlasPart9 : atlasChunk9 = atlasPart 7069 940 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem atlasPart10 : atlasChunk10 = atlasPart 8009 884 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem atlasPart11 : atlasChunk11 = atlasPart 8893 898 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem atlasPart12 : atlasChunk12 = atlasPart 9791 938 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem atlasPart13 : atlasChunk13 = atlasPart 10729 1002 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem atlasPart14 : atlasChunk14 = atlasPart 11731 888 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem atlasPart15 : atlasChunk15 = atlasPart 12619 381 := by decide +kernel

private theorem atlas_range_filter : atlas = atlasPart 18 12982 := by
  unfold atlas
  rw [atlasPart0, atlasPart1, atlasPart2, atlasPart3, atlasPart4, atlasPart5, atlasPart6, atlasPart7, atlasPart8, atlasPart9, atlasPart10, atlasPart11, atlasPart12, atlasPart13, atlasPart14, atlasPart15]
  repeat rw [atlasPart_join]

private theorem atlasFull : Atlas 18 13000 atlas := by
  rw [atlas_range_filter]
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro p hp hl hh
    exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨hl, hh⟩, (atlasCandidate_iff hl hh).mpr hp⟩
  · exact (List.pairwise_lt_range' 1 (by decide)).filter _
  · intro p hp
    exact List.mem_range'_1.mp (List.mem_filter.mp hp).1

private theorem atlasDropThrough {lo sentinel s : ℕ} {ps : List ℕ}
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

theorem atlasAfter {s : ℕ} (h : 17 ≤ s ∧ s < 13000) :
    Atlas (s+1) 13000 (atlas.dropWhile (· ≤ s)) :=
  atlasDropThrough atlasFull (by omega) h.2

end OMA.WeirdSeven.H3

open ArithmeticFunction

namespace OMA.WeirdSeven.H3

theorem afterFourSound (pre : List (ℕ×ℕ)) {n L s t u q et eu eq : ℕ}
    (value : factValue (pre ++ [(t,et),(u,eu),(q,eq)]) = n)
    (valid : factValid (pre ++ [(t,et),(u,eu),(q,eq)]) = true)
    (small : n < cap) (ab : n.Abundant) (primitive : ∀ d ∈ n.properDivisors, d.Deficient)
    (hL : 1 ≤ L) (atlasLo : 17 ≤ s ∧ s < 13000) (order : s<t ∧ t<u ∧ u<q)
    (exp : 1≤et ∧ et≤16 ∧ 1≤eu ∧ eu≤16 ∧ 1≤eq ∧ eq≤9)
    (cover : Cover (factValue pre).properDivisors L (factSigma pre-factValue pre-L))
    (check : afterFourOK L (factValue pre) (factSigma pre) 13000 (atlas.dropWhile (· ≤ s)) = true) :
    n.Pseudoperfect := by
  obtain ⟨hst,htu,huq⟩ := order
  obtain ⟨ht0, ht16, hu0, hu16, hq0, hq9⟩ := exp
  have posExp : ∀ a ∈ [(t,et),(u,eu),(q,eq)], 0 < a.2 := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> assumption
  have hdef := prefixSigmaLt value valid posExp (by simp) primitive
  simp only [afterFourOK, Bool.or_eq_true, decide_eq_true_eq] at check
  have htCheck := check.resolve_left (not_le_of_gt hdef)
  let last (x y first : ℕ) (_ : List ℕ) := terminalOK L x y first
  let middle (x y _ : ℕ) (rest : List ℕ) := eachPrime L x y 1 13000 last rest
  have tTail : ∀ a ∈ [(u,eu),(q,eq)], t < a.1 ∧ 1 ≤ a.2 := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨htu, hu0⟩
    · exact ⟨htu.trans huq, hq0⟩
  let pre1 := pre ++ [(t,et)]
  obtain ⟨postT, atlasT, coverT, checkT⟩ := advancePrime pre [(u,eu),(q,eq)] (next := middle)
    value valid small ab primitive hL (by omega : 2 ≤ s+1) hst ⟨ht0,ht16⟩ tTail (by simp)
    (atlasAfter atlasLo) cover htCheck
  have valueT : factValue (pre1 ++ [(u,eu),(q,eq)]) = n := by simpa [pre1] using value
  have validT : factValid (pre1 ++ [(u,eu),(q,eq)]) = true := by simpa [pre1] using valid
  have uTail : ∀ a ∈ [(q,eq)], u < a.1 ∧ 1 ≤ a.2 := by
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact ⟨huq, hq0⟩
  let pre2 := pre1 ++ [(u,eu)]
  obtain ⟨postU, atlasU, coverU, checkU⟩ := advancePrime pre1 [(q,eq)] (next := last)
    valueT validT small ab primitive hL (by omega : 2 ≤ t+1) htu ⟨hu0,hu16⟩ uTail (by simp)
    atlasT coverT checkT
  have valueU : factValue (pre2 ++ [(q,eq)]) = n := by simpa [pre2] using valueT
  have validU : factValid (pre2 ++ [(q,eq)]) = true := by simpa [pre2] using validT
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
  apply terminalPseudo (s := factSigma pre2) checkU hk hs hp hc (atlasU.head_le hp huq)
    hq0 hq9 (hn ▸ small) (hn ▸ abundance) _ hL coverU
  intro i hi
  rw [sigma_mul_lastPower hp hc, geomExec_eq_geom, hs]
  exact intermediateDef (R:=1) (n:=n) hk hp hc (by decide) (by simpa using hn.symm)
    hs.symm primitive i hi.le (Or.inl hi)

end OMA.WeirdSeven.H3

namespace E470Support3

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

private theorem oddGap {p q : ℕ} (hp : Odd p) (hq : Odd q) (hlt : p < q) :
    p + 2 ≤ q := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  omega

private theorem prime_ge_17 {p : ℕ} (hp : p.Prime) (h : 15 ≤ p) : 17 ≤ p := by
  by_contra! h'
  interval_cases p <;> norm_num at hp

private theorem prime_ge_23 {p : ℕ} (hp : p.Prime) (h : 21 ≤ p) : 23 ≤ p := by
  by_contra! h'
  interval_cases p <;> norm_num at hp

private theorem prime_ge_29 {p : ℕ} (hp : p.Prime) (h : 25 ≤ p) : 29 ≤ p := by
  by_contra! h'
  interval_cases p <;> norm_num at hp

private theorem sixBounds {a b c d e f q r s t u v : ℕ}
    (hq : 2 ≤ a ∧ a ≤ q) (hr : 2 ≤ b ∧ b ≤ r) (hs : 2 ≤ c ∧ c ≤ s)
    (ht : 2 ≤ d ∧ d ≤ t) (hu : 2 ≤ e ∧ e ≤ u) (hv : 2 ≤ f ∧ f ≤ v) :
    List.Forall₂ (fun lower p => 2 ≤ lower ∧ lower ≤ p) [a, b, c, d, e, f] [q, r, s, t, u, v] :=
  .cons hq (.cons hr (.cons hs (.cons ht (.cons hu (.cons hv .nil)))))



def prefixes : List (ℕ × ℕ) := [(13,17),(13,19),(13,23),(13,29),(17,19),(17,23),(19,23)]

private theorem prime_ge_37 {p : ℕ} (hp : p.Prime) (h : 33 ≤ p) : 37 ≤ p := by
  by_contra! h'
  interval_cases p <;> norm_num at hp

private theorem prime_ge_41 {p : ℕ} (hp : p.Prime) (h : 39 ≤ p) : 41 ≤ p := by
  by_contra! h'
  interval_cases p <;> norm_num at hp

set_option maxHeartbeats 1000000 in
theorem supportVector {n : ℕ} (ho : Odd n) (ha : n.Abundant) (hc : n.primeFactors.card = 7)
    (he : 2 ≤ n.factorization 3) (hn5 : ¬ 5 ∣ n) (hn7 : ¬ 7 ∣ n) (hd11 : 11 ∣ n)
    (hsmall : ∃ p ∈ ({13,17,19} : Finset ℕ), p ∣ n) (heq : n.factorization 3 = 2 → 13 ∣ n) :
    ∃ r s t u v : ℕ, n.primeFactors.sort = [3,11,r,s,t,u,v] ∧
      r.Prime ∧ s.Prime ∧ t.Prime ∧ u.Prime ∧ v.Prime ∧
      11 < r ∧ r < s ∧ s < t ∧ t < u ∧ u < v ∧
      (r,s) ∈ prefixes ∧ (n.factorization 3 = 2 → r = 13) := by
  have h3 : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have mem {p : ℕ} (hp : p ∈ n.primeFactors.sort) : p.Prime ∧ p ∣ n ∧ Odd p := by
    have hmem : p ∈ n.primeFactors := by simpa using hp
    have hd := Nat.dvd_of_mem_primeFactors hmem
    exact ⟨Nat.prime_of_mem_primeFactors hmem, hd, ho.of_dvd_nat hd⟩
  have inSort {p : ℕ} (hp : p.Prime) (hd : p ∣ n) : p ∈ n.primeFactors.sort := by
    simpa using (Nat.mem_primeFactors.mpr ⟨hp, hd, ha.pos.ne'⟩)
  have hlen : n.primeFactors.sort.length = 7 := by simpa using hc
  obtain ⟨p, ps, hpList, hpLen⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨q, qs, hqList, hqLen⟩ := List.length_eq_succ_iff.mp hpLen
  obtain ⟨r, rs, hrList, hrLen⟩ := List.length_eq_succ_iff.mp hqLen
  obtain ⟨s, ss, hsList, hsLen⟩ := List.length_eq_succ_iff.mp hrLen
  obtain ⟨t, ts, htList, htLen⟩ := List.length_eq_succ_iff.mp hsLen
  obtain ⟨u, us, huList, huLen⟩ := List.length_eq_succ_iff.mp htLen
  obtain ⟨v, vs, hvList, hvLen⟩ := List.length_eq_succ_iff.mp huLen
  have hs : n.primeFactors.sort = [p, q, r, s, t, u, v] := by
    rw [← hpList, ← hqList, ← hrList, ← hsList, ← htList, ← huList, ← hvList,
      List.length_eq_zero_iff.mp hvLen]
  have hp := mem (p := p) (by simp [hs])
  have hq := mem (p := q) (by simp [hs])
  have hr := mem (p := r) (by simp [hs])
  have hsp := mem (p := s) (by simp [hs])
  have ht := mem (p := t) (by simp [hs])
  have hu := mem (p := u) (by simp [hs])
  have hv := mem (p := v) (by simp [hs])
  have hsort := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
  rw [hs] at hsort
  have pmin : 3 ≤ p := by
    have := hp.1.two_le
    obtain ⟨a, ha⟩ := hp.2.2
    omega
  have hhead : p = 3 := by
    have hmem := inSort Nat.prime_three h3
    by_contra hne
    have htail : 3 ∈ [q, r, s, t, u, v] := by simpa [hs, Ne.symm hne] using hmem
    exact (not_lt_of_ge pmin) ((List.pairwise_cons.mp hsort).1 3 htail)
  subst p
  have hq5 := oddGap (by decide : Odd 3) hq.2.2 ((List.pairwise_cons.mp hsort).1 q (by simp))
  have hsort := (List.pairwise_cons.mp hsort).2
  have hqr := oddGap hq.2.2 hr.2.2 ((List.pairwise_cons.mp hsort).1 r (by simp))
  have hsort := (List.pairwise_cons.mp hsort).2
  have hrs := oddGap hr.2.2 hsp.2.2 ((List.pairwise_cons.mp hsort).1 s (by simp))
  have hsort := (List.pairwise_cons.mp hsort).2
  have hst := oddGap hsp.2.2 ht.2.2 ((List.pairwise_cons.mp hsort).1 t (by simp))
  have hsort := (List.pairwise_cons.mp hsort).2
  have htu := oddGap ht.2.2 hu.2.2 ((List.pairwise_cons.mp hsort).1 u (by simp))
  have hsort := (List.pairwise_cons.mp hsort).2
  have huv := oddGap hu.2.2 hv.2.2 ((List.pairwise_cons.mp hsort).1 v (by simp))

  have forces {x : ℕ} (hx : x.Prime) (hd : x ∣ n) : x = 3 ∨ x = q ∨ x = r ∨ x = s ∨
      x = t ∨ x = u ∨ x = v := by simpa [hs] using inSort hx hd

  have h11 := forces (by decide : Nat.Prime 11) hd11
  have q11 : q = 11 := by
    have hle : q ≤ 11 := by
      clear * - h11 hqr hrs hst htu huv
      omega
    have hp := hq.1
    have hne5 : q ≠ 5 := fun e => hn5 (e ▸ hq.2.1)
    have hne7 : q ≠ 7 := fun e => hn7 (e ▸ hq.2.1)
    clear * - hle hq5 hp hne5 hne7
    interval_cases q <;> first | rfl | contradiction
  clear h11
  subst q
  have hr13 : 13 ≤ r := by omega
  have hr19 : r ≤ 19 := by
    obtain ⟨a,hm,hd⟩ := hsmall
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · have := forces (by decide : Nat.Prime 13) hd
      clear * - this hrs hst htu huv
      omega
    · have := forces (by decide : Nat.Prime 17) hd
      clear * - this hrs hst htu huv
      omega
    · have := forces (by decide : Nat.Prime 19) hd
      clear * - this hrs hst htu huv
      omega
  have hExp (hh : n.factorization 3 = 2) : r = 13 := by
    have := forces (by decide : Nat.Prime 13) (heq hh)
    clear * - this hr13 hrs hst htu huv
    omega
  have fullIndex : powerIndex 3 (n.factorization 3) ≤ 3 / 2 := by
    have h := powerIndex_le_ceiling (show 2 ≤ 3 by decide) (n.factorization 3)
    norm_num [ceiling] at h
    exact h
  have forbidden (a b c d e : ℕ) (ha2 : 2 ≤ a) (hb2 : 2 ≤ b) (hc2 : 2 ≤ c)
      (hd2 : 2 ≤ d) (he2 : 2 ≤ e)
      (har : a ≤ r) (hbs : b ≤ s) (hct : c ≤ t) (hdu : d ≤ u) (hev : e ≤ v)
      (hcut : (3 / 2 : ℚ) * ([11,a,b,c,d,e].map ceiling).prod ≤ 2) : False := by
    exact (not_lt_of_ge hcut) (exceedsTailBound ha hs (bs := [11,a,b,c,d,e])
      (sixBounds ⟨by decide, le_rfl⟩ ⟨ha2, har⟩ ⟨hb2, hbs⟩ ⟨hc2, hct⟩
        ⟨hd2, hdu⟩ ⟨he2, hev⟩) fullIndex)
  refine ⟨r,s,t,u,v,hs,hr.1,hsp.1,ht.1,hu.1,hv.1,by omega,by omega,by omega,
    by omega,by omega,?_,hExp⟩
  have rp := hr.1
  have sp := hsp.1
  have tp := ht.1
  have up := hu.1
  have vp := hv.1
  clear * - rp sp tp up vp hr13 hr19 hrs hst htu huv forbidden
  have rCases : r = 13 ∨ r = 17 ∨ r = 19 := by
    interval_cases r <;> first | decide | (norm_num at rp)
  have s31 : s < 31 := by
    by_contra! h
    have t37 := prime_ge_37 tp (by omega)
    have u41 := prime_ge_41 up (by omega)
    exact forbidden 13 31 37 41 43 (by decide) (by decide) (by decide) (by decide)
      (by decide) hr13 h t37 u41 (by omega) (by norm_num [ceiling])
  have s29 (h : 17 ≤ r) : s < 29 := by
    by_contra! hs
    have u37 := prime_ge_37 up (by omega)
    have v41 := prime_ge_41 vp (by omega)
    exact forbidden 17 29 31 37 41 (by decide) (by decide) (by decide) (by decide)
      (by decide) h hs (by omega) u37 v41 (by norm_num [ceiling])
  rcases rCases with rfl | rfl | rfl
  · have h17 := prime_ge_17 sp (by omega)
    interval_cases s <;> first | decide | (norm_num at sp)
  · have h29 := s29 (by decide)
    have h19 : 19 ≤ s := by omega
    interval_cases s <;> first | decide | (norm_num at sp)
  · have h29 := s29 (by decide)
    have h23 := prime_ge_23 sp (by omega)
    interval_cases s <;> first | decide | (norm_num at sp)

end E470Support3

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

namespace OMA.WeirdSeven.H3

abbrev FourTest := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool

def fourD (test : FourTest) (r t L a b c k s first : ℕ) (ps : List ℕ) : Bool :=
  (List.range 16).all fun i =>
    let d := i+1
    let n := k*t^d
    let y := s*geomExec t d
    decide (2*n ≤ y) || excluded n y first 3 ||
      (test r t a b c d && afterFourOK L n y 13000 ps)

def fourC (test : FourTest) (r t L a b k s first : ℕ) (ps : List ℕ) : Bool :=
  (List.range 19).all fun i =>
    let c := i+1
    let n := k*r^c
    let y := s*geomExec r c
    decide (cap ≤ n*t*first^3 ∨ 2*n ≤ y) || fourD test r t L a b c n y first ps

/-- One small kernel-verification shard, for specified first and second exponents. -/
def fourAB (test : FourTest) (r t L a b : ℕ) : Bool :=
  let ps := atlas.dropWhile (fun p => decide (p ≤ t))
  let first := ps.headD 13000
  let k := 3^a * 11^b
  let s := geomExec 3 a * geomExec 11 b
  decide (cap ≤ k*r*t*first^3 ∨ 2*k ≤ s) || fourC test r t L a b k s first ps

def firstFourAll (test : FourTest) (r t L a : ℕ) : Bool :=
  (List.range 20).all fun i => fourAB test r t L a (i+1)

end OMA.WeirdSeven.H3

namespace OMA.WeirdSeven.H3

abbrev firstFourK2 (a b : ℕ) := 3^a*11^b
abbrev firstFourK3 (r a b c : ℕ) := firstFourK2 a b * r^c
abbrev firstFourK4 (r s a b c d : ℕ) := firstFourK3 r a b c * s^d
abbrev firstFourY2 (a b : ℕ) := geomExec 3 a * geomExec 11 b
abbrev firstFourY3 (r a b c : ℕ) := firstFourY2 a b * geomExec r c
abbrev firstFourY4 (r s a b c d : ℕ) := firstFourY3 r a b c * geomExec s d
abbrev firstFourPS (s : ℕ) := atlas.dropWhile (fun p => decide (p ≤ s))
abbrev firstFourHead (s : ℕ) := (firstFourPS s).headD 13000

theorem firstFourAll_extract {r s L a b c d : ℕ}
    (hall : firstFourAll firstFourCheck r s L a = true)
    (hb : 1 ≤ b ∧ b ≤ 20) (hc : 1 ≤ c ∧ c ≤ 19) (hd : 1 ≤ d ∧ d ≤ 16)
    (hr : 0 < r) (hs : 0 < s)
    (hbdef : firstFourY2 a b < 2*firstFourK2 a b)
    (hcdef : firstFourY3 r a b c < 2*firstFourK3 r a b c)
    (hddef : firstFourY4 r s a b c d < 2*firstFourK4 r s a b c d)
    (hsize : firstFourK4 r s a b c d * firstFourHead s ^ 3 < cap)
    (hcut : 2*firstFourK4 r s a b c d * (firstFourHead s-1)^3 <
      firstFourY4 r s a b c d * firstFourHead s ^ 3) :
    firstFourCheck r s a b c d = true ∧
    afterFourOK L (firstFourK4 r s a b c d) (firstFourY4 r s a b c d) 13000 (firstFourPS s) = true := by
  have hpowr : r ≤ r^c := by simpa using Nat.pow_le_pow_right hr hc.1
  have hpows : s ≤ s^d := by simpa using Nat.pow_le_pow_right hs hd.1
  have hcsize : firstFourK3 r a b c * s * firstFourHead s ^ 3 < cap :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpows)) hsize
  have hbsize : firstFourK2 a b * r * s * firstFourHead s ^ 3 < cap :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpowr))) hcsize
  have hAB := List.all_eq_true.mp hall (b-1) (List.mem_range.mpr (by omega))
  rw [show b-1+1=b by omega] at hAB
  change (decide (_ ∨ _) || fourC _ _ _ _ _ _ _ _ _ _) = true at hAB
  rw [Bool.or_eq_true, decide_eq_true_eq] at hAB
  have hC := hAB.resolve_left (not_or.mpr ⟨not_le_of_gt hbsize, not_le_of_gt hbdef⟩)
  have hCD := List.all_eq_true.mp hC (c-1) (List.mem_range.mpr (by omega))
  rw [show c-1+1=c by omega] at hCD
  rw [Bool.or_eq_true, decide_eq_true_eq] at hCD
  have hD := hCD.resolve_left (not_or.mpr ⟨not_le_of_gt hcsize, not_le_of_gt hcdef⟩)
  have hDE := List.all_eq_true.mp hD (d-1) (List.mem_range.mpr (by omega))
  rw [show d-1+1=d by omega] at hDE
  simp only [excluded, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hDE
  exact hDE.resolve_left (not_or.mpr ⟨not_le_of_gt hddef, not_or.mpr ⟨not_le_of_gt hsize, not_le_of_gt hcut⟩⟩)

end OMA.WeirdSeven.H3

namespace OMA.WeirdSeven.H3

theorem firstFourAny_extract {r s L a b c d : ℕ} {test : FourTest}
    (hall : firstFourAll test r s L a = true)
    (hb : 1 ≤ b ∧ b ≤ 20) (hc : 1 ≤ c ∧ c ≤ 19) (hd : 1 ≤ d ∧ d ≤ 16)
    (hr : 0 < r) (hs : 0 < s)
    (hbdef : firstFourY2 a b < 2*firstFourK2 a b)
    (hcdef : firstFourY3 r a b c < 2*firstFourK3 r a b c)
    (hddef : firstFourY4 r s a b c d < 2*firstFourK4 r s a b c d)
    (hsize : firstFourK4 r s a b c d * firstFourHead s ^ 3 < cap)
    (hcut : 2*firstFourK4 r s a b c d * (firstFourHead s-1)^3 <
      firstFourY4 r s a b c d * firstFourHead s ^ 3) :
    test r s a b c d = true ∧
    afterFourOK L (firstFourK4 r s a b c d) (firstFourY4 r s a b c d) 13000 (firstFourPS s) = true := by
  have hpowr : r ≤ r^c := by simpa using Nat.pow_le_pow_right hr hc.1
  have hpows : s ≤ s^d := by simpa using Nat.pow_le_pow_right hs hd.1
  have hcsize : firstFourK3 r a b c * s * firstFourHead s ^ 3 < cap :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpows)) hsize
  have hbsize : firstFourK2 a b * r * s * firstFourHead s ^ 3 < cap :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpowr))) hcsize
  have hAB := List.all_eq_true.mp hall (b-1) (List.mem_range.mpr (by omega))
  rw [show b-1+1=b by omega] at hAB
  change (decide (_ ∨ _) || fourC _ _ _ _ _ _ _ _ _ _) = true at hAB
  rw [Bool.or_eq_true, decide_eq_true_eq] at hAB
  have hC := hAB.resolve_left (not_or.mpr ⟨not_le_of_gt hbsize, not_le_of_gt hbdef⟩)
  have hCD := List.all_eq_true.mp hC (c-1) (List.mem_range.mpr (by omega))
  rw [show c-1+1=c by omega] at hCD
  rw [Bool.or_eq_true, decide_eq_true_eq] at hCD
  have hD := hCD.resolve_left (not_or.mpr ⟨not_le_of_gt hcsize, not_le_of_gt hcdef⟩)
  have hDE := List.all_eq_true.mp hD (d-1) (List.mem_range.mpr (by omega))
  rw [show d-1+1=d by omega] at hDE
  simp only [excluded, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hDE
  exact hDE.resolve_left (not_or.mpr ⟨not_le_of_gt hddef, not_or.mpr ⟨not_le_of_gt hsize, not_le_of_gt hcut⟩⟩)

end OMA.WeirdSeven.H3

open ArithmeticFunction
namespace OMA.WeirdSeven.H3

private abbrev headAfter (s : ℕ) : ℕ := (atlas.dropWhile (fun p => decide (p ≤ s))).headD 13000

private theorem prefixInfo {r s : ℕ} (h : (r,s) ∈ E470Support3.prefixes) :
    13 ≤ r ∧ 17 ≤ s ∧ s < 13000 ∧ 1 ≤ firstFourLower r s ∧ 2 ≤ headAfter s ∧
    (∀ t : ℕ, t.Prime → s < t → headAfter s ≤ t) := by
  have cases : FirstFourSeed r s := by
    simpa only [E470Support3.prefixes, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
      FirstFourSeed] using h
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [show headAfter 17 = 19 by decide +kernel]
    refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
    intro t ht hl
    by_contra! hh
    interval_cases t ; norm_num at ht
  · rw [show headAfter 19 = 23 by decide +kernel]
    refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
    intro t ht hl
    by_contra! hh
    interval_cases t <;> norm_num at ht
  · rw [show headAfter 23 = 29 by decide +kernel]
    refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
    intro t ht hl
    by_contra! hh
    interval_cases t <;> norm_num at ht
  · rw [show headAfter 29 = 31 by decide +kernel]
    refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
    intro t ht hl
    by_contra! hh
    interval_cases t ; norm_num at ht
  · rw [show headAfter 19 = 23 by decide +kernel]
    refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
    intro t ht hl
    by_contra! hh
    interval_cases t <;> norm_num at ht
  · rw [show headAfter 23 = 29 by decide +kernel]
    refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
    intro t ht hl
    by_contra! hh
    interval_cases t <;> norm_num at ht
  · rw [show headAfter 23 = 29 by decide +kernel]
    refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
    intro t ht hl
    by_contra! hh
    interval_cases t <;> norm_num at ht

private theorem pow_lower {p l e i : ℕ} (hp : 0 < p) (hl : l ≤ p) (hi : i ≤ e) :
    l^i ≤ p^e := (Nat.pow_le_pow_left hl i).trans (Nat.pow_le_pow_right hp hi)

private theorem exponentBounds {r s t u q a b c d e f g : ℕ}
    (hr : 13 ≤ r) (hs : 17 ≤ s) (ht : 19 ≤ t) (hu : 23 ≤ u) (hq : 29 ≤ q)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e)
    (hf : 1 ≤ f) (hg : 1 ≤ g)
    (hsize : 3^a*11^b*r^c*s^d*t^e*u^f*q^g < cap) :
    a ≤ 28 ∧ b ≤ 20 ∧ c ≤ 19 ∧ d ≤ 16 ∧ e ≤ 16 ∧ f ≤ 16 ∧ g ≤ 9 := by
  have bound (A B C D E F G : ℕ) (hA : A ≤ a) (hB : B ≤ b) (hC : C ≤ c)
      (hD : D ≤ d) (hE : E ≤ e) (hF : F ≤ f) (hG : G ≤ g) :
      3^A*11^B*13^C*17^D*19^E*23^F*29^G < cap := by
    apply lt_of_le_of_lt _ hsize
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hA) (Nat.pow_le_pow_right (by decide) hB))
      (pow_lower (by omega) hr hC)) (pow_lower (by omega) hs hD)) (pow_lower (by omega) ht hE))
      (pow_lower (by omega) hu hF)) (pow_lower (by omega) hq hG)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · by_contra! h
    have bad := bound 29 1 1 1 1 1 1 h hb hc hd he hf hg
    exact (by decide : ¬ (3^29*11^1*13^1*17^1*19^1*23^1*29^1 < cap)) bad
  · by_contra! h
    have bad := bound 2 21 1 1 1 1 1 ha h hc hd he hf hg
    exact (by decide : ¬ (3^2*11^21*13^1*17^1*19^1*23^1*29^1 < cap)) bad
  · by_contra! h
    have bad := bound 2 1 20 1 1 1 1 ha hb h hd he hf hg
    exact (by decide : ¬ (3^2*11^1*13^20*17^1*19^1*23^1*29^1 < cap)) bad
  · by_contra! h
    have bad := bound 2 1 1 17 1 1 1 ha hb hc h he hf hg
    exact (by decide : ¬ (3^2*11^1*13^1*17^17*19^1*23^1*29^1 < cap)) bad
  · by_contra! h
    have bad := bound 2 1 1 1 17 1 1 ha hb hc hd h hf hg
    exact (by decide : ¬ (3^2*11^1*13^1*17^1*19^17*23^1*29^1 < cap)) bad
  · by_contra! h
    have bad := bound 2 1 1 1 1 17 1 ha hb hc hd he h hg
    exact (by decide : ¬ (3^2*11^1*13^1*17^1*19^1*23^17*29^1 < cap)) bad
  · by_contra! h
    have bad := bound 2 1 1 1 1 1 10 ha hb hc hd he hf h
    exact (by decide : ¬ (3^2*11^1*13^1*17^1*19^1*23^1*29^10 < cap)) bad

private theorem sigma_append (xs ys : List (ℕ×ℕ)) :
    factSigma (xs++ys)=factSigma xs*factSigma ys := by
  induction xs with
  | nil => simp [factSigma]
  | cons x xs ih => rcases x with ⟨p,e⟩; simp [factSigma,ih,mul_assoc]

abbrev FinalTable3 : Prop := ∀ r s a, (r,s) ∈ E470Support3.prefixes → 2 ≤ a → a ≤ 28 →
    (a = 2 → r = 13) → firstFourAll (fun _ _ _ _ _ _ => true) r s (firstFourLower r s) a = true

abbrev FinalAfter3 : Prop :=
  ∀ (pre : List (ℕ×ℕ)) {n L s t u q et eu eq : ℕ}
    (_ : factValue (pre ++ [(t,et),(u,eu),(q,eq)]) = n)
    (_ : factValid (pre ++ [(t,et),(u,eu),(q,eq)]) = true)
    (_ : n<cap) (_ : n.Abundant) (_ : ∀ d∈n.properDivisors,d.Deficient)
    (_ : 1≤L) (_ : 17 ≤ s ∧ s < 13000) (_ : s < t ∧ t < u ∧ u < q)
    (_ : 1≤et ∧ et≤16 ∧ 1≤eu ∧ eu≤16 ∧ 1≤eq ∧ eq≤9)
    (_ : Cover (factValue pre).properDivisors L (factSigma pre-factValue pre-L))
    (_ : afterFourOK L (factValue pre) (factSigma pre) 13000 (atlas.dropWhile (fun p => decide (p ≤ s)))=true),
    n.Pseudoperfect

theorem finalLeaf3 (cert : FinalTable3) (after : FinalAfter3)
    (initial : ∀ r s a b c d : ℕ, (r,s) ∈ E470Support3.prefixes → 2 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d →
      let k := 3^a*11^b*r^c*s^d
      let L := firstFourLower r s
      Cover k.properDivisors L (sigma 1 k-k-L)) :
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.card = 7 → 2 ≤ n.factorization 3 → ¬ 5 ∣ n → ¬ 7 ∣ n → 11 ∣ n →
    (∃ p ∈ ({13,17,19} : Finset ℕ), p ∣ n) → (n.factorization 3 = 2 → 13 ∣ n) → n.Pseudoperfect := by
  intro n size ho ab prim card ea hn5 hn7 hd11 small heq
  obtain ⟨r,s,t,u,q,sort,hr,hs,ht,hu,hq,hr11,hrs,hst,htu,huq,pair,e13⟩ :=
    E470Support3.supportVector ho ab card ea hn5 hn7 hd11 small heq
  obtain ⟨r13,s17,smax,Lpos,first2,firstLe⟩ := prefixInfo pair
  have t19 : 19≤t := by
    by_contra! h
    have : 17<t := by omega
    clear * - h this ht
    interval_cases t; norm_num at ht
  have u23 : 23≤u := by
    by_contra! h
    have : 19<u := by omega
    clear * - h this hu
    interval_cases u <;> norm_num at hu
  have q29 : 29≤q := by
    by_contra! h
    have : 23<q := by omega
    clear * - h this hq
    interval_cases q <;> norm_num at hq
  let E := n.factorization
  let ps : List ℕ := [3,11,r,s,t,u,q]
  let pre := [(3,E 3),(11,E 11),(r,E r),(s,E s)]
  let tail := [(t,E t),(u,E u),(q,E q)]
  have hd : ps.Nodup := by
    rw [show ps = n.primeFactors.sort from sort.symm]
    exact Finset.sort_nodup _ _
  have mem : ps.toFinset=n.primeFactors := by
    rw [show ps = n.primeFactors.sort from sort.symm]
    exact Finset.sort_toFinset _ _
  obtain ⟨vall,valid,entries⟩ := factors_of_primeFactorsList ab.pos.ne' ps hd mem
  change factValue (pre++tail)=n at vall
  change factValid (pre++tail)=true at valid
  change ∀ pe ∈ pre++tail, pe.1.Prime ∧ 0<pe.2 at entries
  have expPos (p : ℕ) (h : p∈ps) : 1≤E p := by
    have hmem := mem ▸ List.mem_toFinset.mpr h
    exact (Nat.prime_of_mem_primeFactors hmem).factorization_pos_of_dvd ab.pos.ne'
      (Nat.dvd_of_mem_primeFactors hmem)
  have eb := expPos 11 (by simp [ps])
  have ec := expPos r (by simp [ps])
  have ed := expPos s (by simp [ps])
  have et := expPos t (by simp [ps])
  have eu := expPos u (by simp [ps])
  have eq := expPos q (by simp [ps])
  have size' : 3^(E 3)*11^(E 11)*r^(E r)*s^(E s)*t^(E t)*u^(E u)*q^(E q) < cap := by
    have h : factValue (pre++tail)<cap := vall ▸ size
    simpa only [pre,tail,List.cons_append,List.nil_append,factValue,mul_one,mul_assoc] using h
  obtain ⟨ah,bh,ch,dh,th,uh,qh⟩ := exponentBounds r13 s17 t19 u23 q29 ea eb ec ed et eu eq size'
  have sig : sigma 1 n = factSigma (pre++tail) := vall ▸ sigmaFact _ valid
  have hab : 2*n < sigma 1 n := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Abundant at ab
    omega
  have valSplit := (factValue_append_factors pre tail).symm.trans vall
  have abSplit : 2*(factValue pre * factValue tail) < factSigma pre * factSigma tail := by
    rw [valSplit,← sigma_append,← sig]
    exact hab
  have leFirst := firstLe t ht hst
  have cut := prefixCut (t:=tail) first2 (k:=factValue pre) (s:=factSigma pre)
    (fun pe hpe => by
      have hpos := (entries pe (List.mem_append_right pre hpe)).2
      simp only [tail,List.mem_cons,List.not_mem_nil,or_false] at hpe
      rcases hpe with rfl | rfl | rfl <;> exact ⟨by dsimp; omega,hpos⟩)
    (valSplit ▸ size : factValue pre*factValue tail < cap) abSplit
  have defPrefix (xs ys : List (ℕ×ℕ)) (split : xs++ys = pre++tail) (hy : ys ≠ []) :
      factSigma xs < 2*factValue xs := by
    apply prefixSigmaLt (split ▸ vall) (split ▸ valid) _ hy prim
    intro pe hp
    exact (entries pe (split ▸ List.mem_append_right xs hp)).2
  have def2 := defPrefix [(3,E 3),(11,E 11)] ([(r,E r),(s,E s)]++tail) rfl (by simp)
  have def3 := defPrefix [(3,E 3),(11,E 11),(r,E r)] ((s,E s)::tail) rfl (by simp)
  have def4 := defPrefix pre tail rfl (by simp [tail])
  have checks := @firstFourAny_extract r s (firstFourLower r s) (E 3) (E 11) (E r) (E s) (fun _ _ _ _ _ _ => true)
    (cert r s _ pair ea ah e13) ⟨eb,bh⟩ ⟨ec,ch⟩ ⟨ed,dh⟩ hr.pos hs.pos
    (by simpa only [firstFourK2,firstFourK3,firstFourK4,firstFourY2,firstFourY3,firstFourY4,factValue,factSigma,mul_one,mul_assoc,geomExec_eq_geom] using def2)
    (by simpa only [firstFourK2,firstFourK3,firstFourK4,firstFourY2,firstFourY3,firstFourY4,factValue,factSigma,mul_one,mul_assoc,geomExec_eq_geom] using def3)
    (by simpa only [pre,firstFourK2,firstFourK3,firstFourK4,firstFourY2,firstFourY3,firstFourY4,factValue,factSigma,mul_one,mul_assoc,geomExec_eq_geom] using def4)
    (by simpa only [firstFourK2,firstFourK3,firstFourK4,firstFourY2,firstFourY3,firstFourY4,pre,tail,factValue,List.length_cons,List.length_nil,mul_one,mul_assoc] using cut.1)
    (by simpa only [firstFourK2,firstFourK3,firstFourK4,firstFourY2,firstFourY3,firstFourY4,pre,tail,factValue,factSigma,List.length_cons,List.length_nil,mul_one,mul_assoc,
          geomExec_eq_geom] using cut.2)
  have validPre := (factValid_append_split valid).1
  apply after pre vall valid size ab prim Lpos ⟨s17,smax⟩ ⟨hst,htu,huq⟩ ⟨et,th,eu,uh,eq,qh⟩
  · rw [← sigmaFact pre validPre]
    simpa only [pre,factValue,mul_one,mul_assoc] using initial r s (E 3) (E 11) (E r) (E s) pair ea eb ec ed
  · simpa only [pre,firstFourK2,firstFourK3,firstFourK4,firstFourY2,firstFourY3,firstFourY4,factValue,factSigma,mul_one,mul_assoc,geomExec_eq_geom] using checks.2

end OMA.WeirdSeven.H3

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

namespace OMA.WeirdSeven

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

private def seedGrowAll (r s L : ℕ) : Bool :=
  seedGrowTest 3 2 [(11,1),(r,1),(s,1)] L &&
  seedGrowTest 11 1 [(3,2),(r,1),(s,1)] L &&
  seedGrowTest r 1 [(3,2),(11,1),(s,1)] L &&
  seedGrowTest s 1 [(3,2),(11,1),(r,1)] L

private theorem seedGrowAll_checked {r s : ℕ} (hs : FirstFourSeed r s) :
    seedGrowAll r s (firstFourLower r s) = true := by
  rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals decide +kernel

theorem fourSeedRaiseCases {r s : ℕ} (hs : FirstFourSeed r s) :
    let m := 3^2*11*r*s
    let L := firstFourLower r s
    GrowSeed m 3 L ∧ GrowSeed m 11 L ∧ GrowSeed m r L ∧ GrowSeed m s L := by
  have hall := seedGrowAll_checked hs
  simp only [seedGrowAll, Bool.and_eq_true] at hall
  obtain ⟨⟨⟨h3,h11⟩,hr⟩,hs'⟩ := hall
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [factValue, pow_one, mul_one, mul_assoc, mul_comm, mul_left_comm] using seedGrowTest_sound h3
  · simpa only [factValue, pow_one, mul_one, mul_assoc, mul_comm, mul_left_comm] using seedGrowTest_sound h11
  · simpa only [factValue, pow_one, mul_one, mul_assoc, mul_comm, mul_left_comm] using seedGrowTest_sound hr
  · simpa only [factValue, pow_one, mul_one, mul_assoc, mul_comm, mul_left_comm] using seedGrowTest_sound hs'

end OMA.WeirdSeven

open ArithmeticFunction
namespace OMA.WeirdSeven

private theorem sumProperGrow (n : ℕ) : n.properDivisors.sum id = sigma 1 n - n := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  simp

theorem uniformFirstFour (r s a b c d : ℕ) (pairs : (r,s) ∈ E470Support3.prefixes)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    let k := 3^a*11^b*r^c*s^d
    let L := firstFourLower r s
    Cover k.properDivisors L (sigma 1 k-k-L) := by
  have hs : FirstFourSeed r s := by
    simpa only [E470Support3.prefixes,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,
      FirstFourSeed] using pairs
  have seedCheck : firstFourCheck r s 2 1 1 1 = true := by
    rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel
  have pos : 0 < r ∧ 0 < s := by
    rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  let m := 3^2*11*r*s
  let L := firstFourLower r s
  have base : GrowCover m L := by
    simpa only [GrowCover,sumProperGrow,m,L,pow_one] using firstFourCheck_sound seedCheck
  have mpos : 0 < m := Nat.mul_pos (Nat.mul_pos (by decide) pos.1) pos.2
  obtain ⟨g3,g11,gr,gs⟩ := fourSeedRaiseCases hs
  obtain ⟨A,rfl⟩ : ∃ i, a=2+i := ⟨a-2,by omega⟩
  obtain ⟨B,rfl⟩ : ∃ i, b=1+i := ⟨b-1,by omega⟩
  obtain ⟨C,rfl⟩ : ∃ i, c=1+i := ⟨c-1,by omega⟩
  obtain ⟨D,rfl⟩ : ∃ i, d=1+i := ⟨d-1,by omega⟩
  have H3 := g3.raiseMany (by decide) mpos dvd_rfl base A
  have M3 : m ∣ 3^A*m := dvd_mul_left _ _
  have H11 := g11.raiseMany (by decide) (Nat.mul_pos (by positivity) mpos) M3 H3 B
  have M11 : m ∣ 11^B*(3^A*m) := M3.trans (dvd_mul_left _ _)
  have Hr := gr.raiseMany pos.1 (Nat.mul_pos (by positivity) (Nat.mul_pos (by positivity) mpos)) M11 H11 C
  have Mr : m ∣ r^C*(11^B*(3^A*m)) := M11.trans (dvd_mul_left _ _)
  have Hs := gs.raiseMany pos.2 (Nat.mul_pos (pow_pos pos.1 _) (Nat.mul_pos (by positivity)
    (Nat.mul_pos (by positivity) mpos))) Mr Hr D
  have val : s^D*(r^C*(11^B*(3^A*m)))=3^(2+A)*11^(1+B)*r^(1+C)*s^(1+D) := by
    simp only [m,pow_add,pow_one]
    ring
  rw [val] at Hs
  simpa only [GrowCover,sumProperGrow] using Hs

end OMA.WeirdSeven

namespace OMA.WeirdSeven.H3
theorem firstFourAll_from_cases (tst : FourTest) (r t L a : ℕ)
    (h : (fourAB tst r t L a 1 && (fourAB tst r t L a 2 && (fourAB tst r t L a 3 && (fourAB tst r t L a 4 && (fourAB tst r t L a 5 && (fourAB tst r t L a 6 && (fourAB tst r t L a 7 && (fourAB tst r t L a 8 && (fourAB tst r t L a 9 && (fourAB tst r t L a 10 && (fourAB tst r t L a 11 && (fourAB tst r t L a 12 && (fourAB tst r t L a 13 && (fourAB tst r t L a 14 && (fourAB tst r t L a 15 && (fourAB tst r t L a 16 && (fourAB tst r t L a 17 && (fourAB tst r t L a 18 && (fourAB tst r t L a 19 && (fourAB tst r t L a 20 && (true))))))))))))))))))))) = true) :
    firstFourAll tst r t L a = true := h


end OMA.WeirdSeven.H3

namespace OMA.WeirdSeven.H3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_2_1 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 2 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_2_2 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 2 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_2_3 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 2 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_2_4 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 2 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_2_5 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 2 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_2_6 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 2 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_17_2 : firstFourAll (fun _ _ _ _ _ _ => true) 13 17 36 2 = true := by
  apply firstFourAll_from_cases
  simp only [tailAB_13_17_2_1, tailAB_13_17_2_2, tailAB_13_17_2_3, tailAB_13_17_2_4, tailAB_13_17_2_5, tailAB_13_17_2_6, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_3_1 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 3 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_3_2 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 3 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_3_3 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 3 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_3_4 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 3 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_3_5 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 3 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_3_6 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 3 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_3_7 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 3 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_17_3 : firstFourAll (fun _ _ _ _ _ _ => true) 13 17 36 3 = true := by
  apply firstFourAll_from_cases
  simp only [tailAB_13_17_3_1, tailAB_13_17_3_2, tailAB_13_17_3_3, tailAB_13_17_3_4, tailAB_13_17_3_5, tailAB_13_17_3_6, tailAB_13_17_3_7, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_4_1 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 4 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_4_2 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 4 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_4_3 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 4 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_4_4 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 4 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_4_5 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 4 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_4_6 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 4 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_4_7 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 4 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_17_4 : firstFourAll (fun _ _ _ _ _ _ => true) 13 17 36 4 = true := by
  apply firstFourAll_from_cases
  simp only [tailAB_13_17_4_1, tailAB_13_17_4_2, tailAB_13_17_4_3, tailAB_13_17_4_4, tailAB_13_17_4_5, tailAB_13_17_4_6, tailAB_13_17_4_7, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_5_1 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 5 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_5_2 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 5 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_5_3 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 5 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_5_4 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 5 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_5_5 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 5 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_5_6 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 5 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_5_7 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 5 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_17_5 : firstFourAll (fun _ _ _ _ _ _ => true) 13 17 36 5 = true := by
  apply firstFourAll_from_cases
  simp only [tailAB_13_17_5_1, tailAB_13_17_5_2, tailAB_13_17_5_3, tailAB_13_17_5_4, tailAB_13_17_5_5, tailAB_13_17_5_6, tailAB_13_17_5_7, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_6_1 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 6 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_6_2 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 6 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_6_3 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 6 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_6_4 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 6 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_6_5 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 6 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_6_6 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 6 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_17_6 : firstFourAll (fun _ _ _ _ _ _ => true) 13 17 36 6 = true := by
  apply firstFourAll_from_cases
  simp only [tailAB_13_17_6_1, tailAB_13_17_6_2, tailAB_13_17_6_3, tailAB_13_17_6_4, tailAB_13_17_6_5, tailAB_13_17_6_6, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_7_1 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 7 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_7_2 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 7 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_7_3 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 7 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_7_4 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 7 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_7_5 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 7 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_7_6 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 7 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_17_7 : firstFourAll (fun _ _ _ _ _ _ => true) 13 17 36 7 = true := by
  apply firstFourAll_from_cases
  simp only [tailAB_13_17_7_1, tailAB_13_17_7_2, tailAB_13_17_7_3, tailAB_13_17_7_4, tailAB_13_17_7_5, tailAB_13_17_7_6, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_8_1 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 8 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_8_2 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 8 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_8_3 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 8 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_8_4 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 8 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_8_5 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 8 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_17_8 : firstFourAll (fun _ _ _ _ _ _ => true) 13 17 36 8 = true := by
  apply firstFourAll_from_cases
  simp only [tailAB_13_17_8_1, tailAB_13_17_8_2, tailAB_13_17_8_3, tailAB_13_17_8_4, tailAB_13_17_8_5, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_9_1 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 9 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_9_2 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 9 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_9_3 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 9 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_9_4 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 9 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_9_5 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 9 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_17_9 : firstFourAll (fun _ _ _ _ _ _ => true) 13 17 36 9 = true := by
  apply firstFourAll_from_cases
  simp only [tailAB_13_17_9_1, tailAB_13_17_9_2, tailAB_13_17_9_3, tailAB_13_17_9_4, tailAB_13_17_9_5, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_10_1 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 10 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_10_2 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 10 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_10_3 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 10 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_10_4 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 10 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_17_10 : firstFourAll (fun _ _ _ _ _ _ => true) 13 17 36 10 = true := by
  apply firstFourAll_from_cases
  simp only [tailAB_13_17_10_1, tailAB_13_17_10_2, tailAB_13_17_10_3, tailAB_13_17_10_4, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_11_1 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 11 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_11_2 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 11 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_11_3 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 11 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_11_4 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 11 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_17_11 : firstFourAll (fun _ _ _ _ _ _ => true) 13 17 36 11 = true := by
  apply firstFourAll_from_cases
  simp only [tailAB_13_17_11_1, tailAB_13_17_11_2, tailAB_13_17_11_3, tailAB_13_17_11_4, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_12_1 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 12 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_12_2 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 12 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_12_3 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 12 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_17_12 : firstFourAll (fun _ _ _ _ _ _ => true) 13 17 36 12 = true := by
  apply firstFourAll_from_cases
  simp only [tailAB_13_17_12_1, tailAB_13_17_12_2, tailAB_13_17_12_3, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_13_1 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 13 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_13_2 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 13 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_13_3 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 13 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_17_13 : firstFourAll (fun _ _ _ _ _ _ => true) 13 17 36 13 = true := by
  apply firstFourAll_from_cases
  simp only [tailAB_13_17_13_1, tailAB_13_17_13_2, tailAB_13_17_13_3, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_14_1 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 14 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_14_2 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 14 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_17_14 : firstFourAll (fun _ _ _ _ _ _ => true) 13 17 36 14 = true := by
  apply firstFourAll_from_cases
  simp only [tailAB_13_17_14_1, tailAB_13_17_14_2, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_15_1 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 15 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_15_2 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 15 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_17_15 : firstFourAll (fun _ _ _ _ _ _ => true) 13 17 36 15 = true := by
  apply firstFourAll_from_cases
  simp only [tailAB_13_17_15_1, tailAB_13_17_15_2, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_16_1 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 16 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_16_2 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 16 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_17_16 : firstFourAll (fun _ _ _ _ _ _ => true) 13 17 36 16 = true := by
  apply firstFourAll_from_cases
  simp only [tailAB_13_17_16_1, tailAB_13_17_16_2, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_17_17_1 : fourAB (fun _ _ _ _ _ _ => true) 13 17 36 17 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_17_17 : firstFourAll (fun _ _ _ _ _ _ => true) 13 17 36 17 = true := by
  apply firstFourAll_from_cases
  simp only [tailAB_13_17_17_1, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_17_18 : firstFourAll (fun _ _ _ _ _ _ => true) 13 17 36 18 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_17_19 : firstFourAll (fun _ _ _ _ _ _ => true) 13 17 36 19 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_17_20 : firstFourAll (fun _ _ _ _ _ _ => true) 13 17 36 20 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_17_21 : firstFourAll (fun _ _ _ _ _ _ => true) 13 17 36 21 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_17_22 : firstFourAll (fun _ _ _ _ _ _ => true) 13 17 36 22 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_17_23 : firstFourAll (fun _ _ _ _ _ _ => true) 13 17 36 23 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_17_24 : firstFourAll (fun _ _ _ _ _ _ => true) 13 17 36 24 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_17_25 : firstFourAll (fun _ _ _ _ _ _ => true) 13 17 36 25 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_17_26 : firstFourAll (fun _ _ _ _ _ _ => true) 13 17 36 26 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_17_27 : firstFourAll (fun _ _ _ _ _ _ => true) 13 17 36 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_17_28 : firstFourAll (fun _ _ _ _ _ _ => true) 13 17 36 28 = true := by decide +kernel

end OMA.WeirdSeven.H3

namespace OMA.WeirdSeven.H3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_2_1 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 2 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_2_2 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 2 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_2_3 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 2 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_19_2 : firstFourAll (fun _ _ _ _ _ _ => true) 13 19 39 2 = true := by
  apply firstFourAll_from_cases
  simp only [tailAB_13_19_2_1, tailAB_13_19_2_2, tailAB_13_19_2_3, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_3_1 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 3 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_3_2 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 3 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_3_3 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 3 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_3_4 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 3 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_3_5 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 3 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_3_6 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 3 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_19_3 : firstFourAll (fun _ _ _ _ _ _ => true) 13 19 39 3 = true := by
  apply firstFourAll_from_cases
  simp only [tailAB_13_19_3_1, tailAB_13_19_3_2, tailAB_13_19_3_3, tailAB_13_19_3_4, tailAB_13_19_3_5, tailAB_13_19_3_6, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_4_1 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 4 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_4_2 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 4 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_4_3 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 4 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_4_4 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 4 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_4_5 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 4 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_4_6 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 4 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_19_4 : firstFourAll (fun _ _ _ _ _ _ => true) 13 19 39 4 = true := by
  apply firstFourAll_from_cases
  simp only [tailAB_13_19_4_1, tailAB_13_19_4_2, tailAB_13_19_4_3, tailAB_13_19_4_4, tailAB_13_19_4_5, tailAB_13_19_4_6, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_5_1 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 5 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_5_2 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 5 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_5_3 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 5 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_5_4 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 5 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_5_5 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 5 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_5_6 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 5 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_19_5 : firstFourAll (fun _ _ _ _ _ _ => true) 13 19 39 5 = true := by
  apply firstFourAll_from_cases
  simp only [tailAB_13_19_5_1, tailAB_13_19_5_2, tailAB_13_19_5_3, tailAB_13_19_5_4, tailAB_13_19_5_5, tailAB_13_19_5_6, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_6_1 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 6 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_6_2 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 6 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_6_3 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 6 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_6_4 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 6 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_6_5 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 6 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_19_6 : firstFourAll (fun _ _ _ _ _ _ => true) 13 19 39 6 = true := by
  apply firstFourAll_from_cases
  simp only [tailAB_13_19_6_1, tailAB_13_19_6_2, tailAB_13_19_6_3, tailAB_13_19_6_4, tailAB_13_19_6_5, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_7_1 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 7 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_7_2 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 7 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_7_3 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 7 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_7_4 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 7 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_7_5 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 7 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_19_7 : firstFourAll (fun _ _ _ _ _ _ => true) 13 19 39 7 = true := by
  apply firstFourAll_from_cases
  simp only [tailAB_13_19_7_1, tailAB_13_19_7_2, tailAB_13_19_7_3, tailAB_13_19_7_4, tailAB_13_19_7_5, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_8_1 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 8 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_8_2 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 8 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_8_3 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 8 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_8_4 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 8 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_8_5 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 8 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_19_8 : firstFourAll (fun _ _ _ _ _ _ => true) 13 19 39 8 = true := by
  apply firstFourAll_from_cases
  simp only [tailAB_13_19_8_1, tailAB_13_19_8_2, tailAB_13_19_8_3, tailAB_13_19_8_4, tailAB_13_19_8_5, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_9_1 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 9 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_9_2 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 9 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_9_3 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 9 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_9_4 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 9 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_19_9 : firstFourAll (fun _ _ _ _ _ _ => true) 13 19 39 9 = true := by
  apply firstFourAll_from_cases
  simp only [tailAB_13_19_9_1, tailAB_13_19_9_2, tailAB_13_19_9_3, tailAB_13_19_9_4, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_10_1 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 10 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_10_2 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 10 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_10_3 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 10 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_10_4 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 10 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_19_10 : firstFourAll (fun _ _ _ _ _ _ => true) 13 19 39 10 = true := by
  apply firstFourAll_from_cases
  simp only [tailAB_13_19_10_1, tailAB_13_19_10_2, tailAB_13_19_10_3, tailAB_13_19_10_4, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_11_1 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 11 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_11_2 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 11 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_11_3 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 11 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_19_11 : firstFourAll (fun _ _ _ _ _ _ => true) 13 19 39 11 = true := by
  apply firstFourAll_from_cases
  simp only [tailAB_13_19_11_1, tailAB_13_19_11_2, tailAB_13_19_11_3, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_12_1 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 12 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_12_2 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 12 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_12_3 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 12 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_19_12 : firstFourAll (fun _ _ _ _ _ _ => true) 13 19 39 12 = true := by
  apply firstFourAll_from_cases
  simp only [tailAB_13_19_12_1, tailAB_13_19_12_2, tailAB_13_19_12_3, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_13_1 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 13 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_13_2 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 13 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_19_13 : firstFourAll (fun _ _ _ _ _ _ => true) 13 19 39 13 = true := by
  apply firstFourAll_from_cases
  simp only [tailAB_13_19_13_1, tailAB_13_19_13_2, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_14_1 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 14 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_14_2 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 14 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_19_14 : firstFourAll (fun _ _ _ _ _ _ => true) 13 19 39 14 = true := by
  apply firstFourAll_from_cases
  simp only [tailAB_13_19_14_1, tailAB_13_19_14_2, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_19_15_1 : fourAB (fun _ _ _ _ _ _ => true) 13 19 39 15 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_19_15 : firstFourAll (fun _ _ _ _ _ _ => true) 13 19 39 15 = true := by
  apply firstFourAll_from_cases
  simp only [tailAB_13_19_15_1, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_19_16 : firstFourAll (fun _ _ _ _ _ _ => true) 13 19 39 16 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_19_17 : firstFourAll (fun _ _ _ _ _ _ => true) 13 19 39 17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_19_18 : firstFourAll (fun _ _ _ _ _ _ => true) 13 19 39 18 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_19_19 : firstFourAll (fun _ _ _ _ _ _ => true) 13 19 39 19 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_19_20 : firstFourAll (fun _ _ _ _ _ _ => true) 13 19 39 20 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_19_21 : firstFourAll (fun _ _ _ _ _ _ => true) 13 19 39 21 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_19_22 : firstFourAll (fun _ _ _ _ _ _ => true) 13 19 39 22 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_19_23 : firstFourAll (fun _ _ _ _ _ _ => true) 13 19 39 23 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_19_24 : firstFourAll (fun _ _ _ _ _ _ => true) 13 19 39 24 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_19_25 : firstFourAll (fun _ _ _ _ _ _ => true) 13 19 39 25 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_19_26 : firstFourAll (fun _ _ _ _ _ _ => true) 13 19 39 26 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_19_27 : firstFourAll (fun _ _ _ _ _ _ => true) 13 19 39 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_19_28 : firstFourAll (fun _ _ _ _ _ _ => true) 13 19 39 28 = true := by decide +kernel

end OMA.WeirdSeven.H3

namespace OMA.WeirdSeven.H3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_23_2 : firstFourAll (fun _ _ _ _ _ _ => true) 13 23 42 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_23_3_2 : fourAB (fun _ _ _ _ _ _ => true) 13 23 42 3 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_23_3 : firstFourAll (fun _ _ _ _ _ _ => true) 13 23 42 3 = true := by
  apply firstFourAll_from_cases
  simp only [tailAB_13_23_3_2, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_23_4_1 : fourAB (fun _ _ _ _ _ _ => true) 13 23 42 4 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_23_4_2 : fourAB (fun _ _ _ _ _ _ => true) 13 23 42 4 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_23_4_3 : fourAB (fun _ _ _ _ _ _ => true) 13 23 42 4 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_23_4_4 : fourAB (fun _ _ _ _ _ _ => true) 13 23 42 4 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_23_4 : firstFourAll (fun _ _ _ _ _ _ => true) 13 23 42 4 = true := by
  apply firstFourAll_from_cases
  simp only [tailAB_13_23_4_1, tailAB_13_23_4_2, tailAB_13_23_4_3, tailAB_13_23_4_4, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_23_5_1 : fourAB (fun _ _ _ _ _ _ => true) 13 23 42 5 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_23_5_2 : fourAB (fun _ _ _ _ _ _ => true) 13 23 42 5 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_23_5_3 : fourAB (fun _ _ _ _ _ _ => true) 13 23 42 5 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_23_5_4 : fourAB (fun _ _ _ _ _ _ => true) 13 23 42 5 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_23_5 : firstFourAll (fun _ _ _ _ _ _ => true) 13 23 42 5 = true := by
  apply firstFourAll_from_cases
  simp only [tailAB_13_23_5_1, tailAB_13_23_5_2, tailAB_13_23_5_3, tailAB_13_23_5_4, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_23_6_1 : fourAB (fun _ _ _ _ _ _ => true) 13 23 42 6 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_23_6_2 : fourAB (fun _ _ _ _ _ _ => true) 13 23 42 6 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_23_6_3 : fourAB (fun _ _ _ _ _ _ => true) 13 23 42 6 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_23_6_4 : fourAB (fun _ _ _ _ _ _ => true) 13 23 42 6 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_23_6 : firstFourAll (fun _ _ _ _ _ _ => true) 13 23 42 6 = true := by
  apply firstFourAll_from_cases
  simp only [tailAB_13_23_6_1, tailAB_13_23_6_2, tailAB_13_23_6_3, tailAB_13_23_6_4, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_23_7_1 : fourAB (fun _ _ _ _ _ _ => true) 13 23 42 7 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_23_7_2 : fourAB (fun _ _ _ _ _ _ => true) 13 23 42 7 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_23_7_3 : fourAB (fun _ _ _ _ _ _ => true) 13 23 42 7 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_23_7 : firstFourAll (fun _ _ _ _ _ _ => true) 13 23 42 7 = true := by
  apply firstFourAll_from_cases
  simp only [tailAB_13_23_7_1, tailAB_13_23_7_2, tailAB_13_23_7_3, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_23_8_1 : fourAB (fun _ _ _ _ _ _ => true) 13 23 42 8 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_23_8_2 : fourAB (fun _ _ _ _ _ _ => true) 13 23 42 8 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_23_8_3 : fourAB (fun _ _ _ _ _ _ => true) 13 23 42 8 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_23_8 : firstFourAll (fun _ _ _ _ _ _ => true) 13 23 42 8 = true := by
  apply firstFourAll_from_cases
  simp only [tailAB_13_23_8_1, tailAB_13_23_8_2, tailAB_13_23_8_3, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_23_9_1 : fourAB (fun _ _ _ _ _ _ => true) 13 23 42 9 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_23_9_2 : fourAB (fun _ _ _ _ _ _ => true) 13 23 42 9 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_23_9 : firstFourAll (fun _ _ _ _ _ _ => true) 13 23 42 9 = true := by
  apply firstFourAll_from_cases
  simp only [tailAB_13_23_9_1, tailAB_13_23_9_2, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_13_23_10_2 : fourAB (fun _ _ _ _ _ _ => true) 13 23 42 10 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_23_10 : firstFourAll (fun _ _ _ _ _ _ => true) 13 23 42 10 = true := by
  apply firstFourAll_from_cases
  simp only [tailAB_13_23_10_2, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_23_11 : firstFourAll (fun _ _ _ _ _ _ => true) 13 23 42 11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_23_12 : firstFourAll (fun _ _ _ _ _ _ => true) 13 23 42 12 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_23_13 : firstFourAll (fun _ _ _ _ _ _ => true) 13 23 42 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_23_14 : firstFourAll (fun _ _ _ _ _ _ => true) 13 23 42 14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_23_15 : firstFourAll (fun _ _ _ _ _ _ => true) 13 23 42 15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_23_16 : firstFourAll (fun _ _ _ _ _ _ => true) 13 23 42 16 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_23_17 : firstFourAll (fun _ _ _ _ _ _ => true) 13 23 42 17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_23_18 : firstFourAll (fun _ _ _ _ _ _ => true) 13 23 42 18 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_23_19 : firstFourAll (fun _ _ _ _ _ _ => true) 13 23 42 19 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_23_20 : firstFourAll (fun _ _ _ _ _ _ => true) 13 23 42 20 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_23_21 : firstFourAll (fun _ _ _ _ _ _ => true) 13 23 42 21 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_23_22 : firstFourAll (fun _ _ _ _ _ _ => true) 13 23 42 22 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_23_23 : firstFourAll (fun _ _ _ _ _ _ => true) 13 23 42 23 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_23_24 : firstFourAll (fun _ _ _ _ _ _ => true) 13 23 42 24 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_23_25 : firstFourAll (fun _ _ _ _ _ _ => true) 13 23 42 25 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_23_26 : firstFourAll (fun _ _ _ _ _ _ => true) 13 23 42 26 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_23_27 : firstFourAll (fun _ _ _ _ _ _ => true) 13 23 42 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_23_28 : firstFourAll (fun _ _ _ _ _ _ => true) 13 23 42 28 = true := by decide +kernel

end OMA.WeirdSeven.H3

namespace OMA.WeirdSeven.H3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_29_2 : firstFourAll (fun _ _ _ _ _ _ => true) 13 29 36 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_29_3 : firstFourAll (fun _ _ _ _ _ _ => true) 13 29 36 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_29_4 : firstFourAll (fun _ _ _ _ _ _ => true) 13 29 36 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_29_5 : firstFourAll (fun _ _ _ _ _ _ => true) 13 29 36 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_29_6 : firstFourAll (fun _ _ _ _ _ _ => true) 13 29 36 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_29_7 : firstFourAll (fun _ _ _ _ _ _ => true) 13 29 36 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_29_8 : firstFourAll (fun _ _ _ _ _ _ => true) 13 29 36 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_29_9 : firstFourAll (fun _ _ _ _ _ _ => true) 13 29 36 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_29_10 : firstFourAll (fun _ _ _ _ _ _ => true) 13 29 36 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_29_11 : firstFourAll (fun _ _ _ _ _ _ => true) 13 29 36 11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_29_12 : firstFourAll (fun _ _ _ _ _ _ => true) 13 29 36 12 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_29_13 : firstFourAll (fun _ _ _ _ _ _ => true) 13 29 36 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_29_14 : firstFourAll (fun _ _ _ _ _ _ => true) 13 29 36 14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_29_15 : firstFourAll (fun _ _ _ _ _ _ => true) 13 29 36 15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_29_16 : firstFourAll (fun _ _ _ _ _ _ => true) 13 29 36 16 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_29_17 : firstFourAll (fun _ _ _ _ _ _ => true) 13 29 36 17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_29_18 : firstFourAll (fun _ _ _ _ _ _ => true) 13 29 36 18 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_29_19 : firstFourAll (fun _ _ _ _ _ _ => true) 13 29 36 19 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_29_20 : firstFourAll (fun _ _ _ _ _ _ => true) 13 29 36 20 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_29_21 : firstFourAll (fun _ _ _ _ _ _ => true) 13 29 36 21 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_29_22 : firstFourAll (fun _ _ _ _ _ _ => true) 13 29 36 22 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_29_23 : firstFourAll (fun _ _ _ _ _ _ => true) 13 29 36 23 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_29_24 : firstFourAll (fun _ _ _ _ _ _ => true) 13 29 36 24 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_29_25 : firstFourAll (fun _ _ _ _ _ _ => true) 13 29 36 25 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_29_26 : firstFourAll (fun _ _ _ _ _ _ => true) 13 29 36 26 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_29_27 : firstFourAll (fun _ _ _ _ _ _ => true) 13 29 36 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_13_29_28 : firstFourAll (fun _ _ _ _ _ _ => true) 13 29 36 28 = true := by decide +kernel

end OMA.WeirdSeven.H3

namespace OMA.WeirdSeven.H3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_19_2 : firstFourAll (fun _ _ _ _ _ _ => true) 17 19 36 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_17_19_3_1 : fourAB (fun _ _ _ _ _ _ => true) 17 19 36 3 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_17_19_3_2 : fourAB (fun _ _ _ _ _ _ => true) 17 19 36 3 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_17_19_3_3 : fourAB (fun _ _ _ _ _ _ => true) 17 19 36 3 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_19_3 : firstFourAll (fun _ _ _ _ _ _ => true) 17 19 36 3 = true := by
  apply firstFourAll_from_cases
  simp only [tailAB_17_19_3_1, tailAB_17_19_3_2, tailAB_17_19_3_3, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_17_19_4_1 : fourAB (fun _ _ _ _ _ _ => true) 17 19 36 4 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_17_19_4_2 : fourAB (fun _ _ _ _ _ _ => true) 17 19 36 4 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_17_19_4_3 : fourAB (fun _ _ _ _ _ _ => true) 17 19 36 4 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_17_19_4_4 : fourAB (fun _ _ _ _ _ _ => true) 17 19 36 4 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_19_4 : firstFourAll (fun _ _ _ _ _ _ => true) 17 19 36 4 = true := by
  apply firstFourAll_from_cases
  simp only [tailAB_17_19_4_1, tailAB_17_19_4_2, tailAB_17_19_4_3, tailAB_17_19_4_4, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_17_19_5_1 : fourAB (fun _ _ _ _ _ _ => true) 17 19 36 5 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_17_19_5_2 : fourAB (fun _ _ _ _ _ _ => true) 17 19 36 5 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_17_19_5_3 : fourAB (fun _ _ _ _ _ _ => true) 17 19 36 5 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_17_19_5_4 : fourAB (fun _ _ _ _ _ _ => true) 17 19 36 5 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_19_5 : firstFourAll (fun _ _ _ _ _ _ => true) 17 19 36 5 = true := by
  apply firstFourAll_from_cases
  simp only [tailAB_17_19_5_1, tailAB_17_19_5_2, tailAB_17_19_5_3, tailAB_17_19_5_4, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_17_19_6_1 : fourAB (fun _ _ _ _ _ _ => true) 17 19 36 6 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_17_19_6_2 : fourAB (fun _ _ _ _ _ _ => true) 17 19 36 6 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_17_19_6_3 : fourAB (fun _ _ _ _ _ _ => true) 17 19 36 6 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_17_19_6_4 : fourAB (fun _ _ _ _ _ _ => true) 17 19 36 6 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_19_6 : firstFourAll (fun _ _ _ _ _ _ => true) 17 19 36 6 = true := by
  apply firstFourAll_from_cases
  simp only [tailAB_17_19_6_1, tailAB_17_19_6_2, tailAB_17_19_6_3, tailAB_17_19_6_4, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_17_19_7_1 : fourAB (fun _ _ _ _ _ _ => true) 17 19 36 7 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_17_19_7_2 : fourAB (fun _ _ _ _ _ _ => true) 17 19 36 7 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_17_19_7_3 : fourAB (fun _ _ _ _ _ _ => true) 17 19 36 7 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_19_7 : firstFourAll (fun _ _ _ _ _ _ => true) 17 19 36 7 = true := by
  apply firstFourAll_from_cases
  simp only [tailAB_17_19_7_1, tailAB_17_19_7_2, tailAB_17_19_7_3, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_17_19_8_1 : fourAB (fun _ _ _ _ _ _ => true) 17 19 36 8 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_17_19_8_2 : fourAB (fun _ _ _ _ _ _ => true) 17 19 36 8 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_17_19_8_3 : fourAB (fun _ _ _ _ _ _ => true) 17 19 36 8 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_19_8 : firstFourAll (fun _ _ _ _ _ _ => true) 17 19 36 8 = true := by
  apply firstFourAll_from_cases
  simp only [tailAB_17_19_8_1, tailAB_17_19_8_2, tailAB_17_19_8_3, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_17_19_9_1 : fourAB (fun _ _ _ _ _ _ => true) 17 19 36 9 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_17_19_9_2 : fourAB (fun _ _ _ _ _ _ => true) 17 19 36 9 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_19_9 : firstFourAll (fun _ _ _ _ _ _ => true) 17 19 36 9 = true := by
  apply firstFourAll_from_cases
  simp only [tailAB_17_19_9_1, tailAB_17_19_9_2, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_17_19_10_1 : fourAB (fun _ _ _ _ _ _ => true) 17 19 36 10 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAB_17_19_10_2 : fourAB (fun _ _ _ _ _ _ => true) 17 19 36 10 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_19_10 : firstFourAll (fun _ _ _ _ _ _ => true) 17 19 36 10 = true := by
  apply firstFourAll_from_cases
  simp only [tailAB_17_19_10_1, tailAB_17_19_10_2, Bool.true_and, Bool.and_true]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_19_11 : firstFourAll (fun _ _ _ _ _ _ => true) 17 19 36 11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_19_12 : firstFourAll (fun _ _ _ _ _ _ => true) 17 19 36 12 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_19_13 : firstFourAll (fun _ _ _ _ _ _ => true) 17 19 36 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_19_14 : firstFourAll (fun _ _ _ _ _ _ => true) 17 19 36 14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_19_15 : firstFourAll (fun _ _ _ _ _ _ => true) 17 19 36 15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_19_16 : firstFourAll (fun _ _ _ _ _ _ => true) 17 19 36 16 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_19_17 : firstFourAll (fun _ _ _ _ _ _ => true) 17 19 36 17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_19_18 : firstFourAll (fun _ _ _ _ _ _ => true) 17 19 36 18 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_19_19 : firstFourAll (fun _ _ _ _ _ _ => true) 17 19 36 19 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_19_20 : firstFourAll (fun _ _ _ _ _ _ => true) 17 19 36 20 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_19_21 : firstFourAll (fun _ _ _ _ _ _ => true) 17 19 36 21 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_19_22 : firstFourAll (fun _ _ _ _ _ _ => true) 17 19 36 22 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_19_23 : firstFourAll (fun _ _ _ _ _ _ => true) 17 19 36 23 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_19_24 : firstFourAll (fun _ _ _ _ _ _ => true) 17 19 36 24 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_19_25 : firstFourAll (fun _ _ _ _ _ _ => true) 17 19 36 25 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_19_26 : firstFourAll (fun _ _ _ _ _ _ => true) 17 19 36 26 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_19_27 : firstFourAll (fun _ _ _ _ _ _ => true) 17 19 36 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_19_28 : firstFourAll (fun _ _ _ _ _ _ => true) 17 19 36 28 = true := by decide +kernel

end OMA.WeirdSeven.H3

namespace OMA.WeirdSeven.H3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_23_2 : firstFourAll (fun _ _ _ _ _ _ => true) 17 23 59 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_23_3 : firstFourAll (fun _ _ _ _ _ _ => true) 17 23 59 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_23_4 : firstFourAll (fun _ _ _ _ _ _ => true) 17 23 59 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_23_5 : firstFourAll (fun _ _ _ _ _ _ => true) 17 23 59 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_23_6 : firstFourAll (fun _ _ _ _ _ _ => true) 17 23 59 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_23_7 : firstFourAll (fun _ _ _ _ _ _ => true) 17 23 59 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_23_8 : firstFourAll (fun _ _ _ _ _ _ => true) 17 23 59 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_23_9 : firstFourAll (fun _ _ _ _ _ _ => true) 17 23 59 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_23_10 : firstFourAll (fun _ _ _ _ _ _ => true) 17 23 59 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_23_11 : firstFourAll (fun _ _ _ _ _ _ => true) 17 23 59 11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_23_12 : firstFourAll (fun _ _ _ _ _ _ => true) 17 23 59 12 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_23_13 : firstFourAll (fun _ _ _ _ _ _ => true) 17 23 59 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_23_14 : firstFourAll (fun _ _ _ _ _ _ => true) 17 23 59 14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_23_15 : firstFourAll (fun _ _ _ _ _ _ => true) 17 23 59 15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_23_16 : firstFourAll (fun _ _ _ _ _ _ => true) 17 23 59 16 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_23_17 : firstFourAll (fun _ _ _ _ _ _ => true) 17 23 59 17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_23_18 : firstFourAll (fun _ _ _ _ _ _ => true) 17 23 59 18 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_23_19 : firstFourAll (fun _ _ _ _ _ _ => true) 17 23 59 19 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_23_20 : firstFourAll (fun _ _ _ _ _ _ => true) 17 23 59 20 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_23_21 : firstFourAll (fun _ _ _ _ _ _ => true) 17 23 59 21 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_23_22 : firstFourAll (fun _ _ _ _ _ _ => true) 17 23 59 22 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_23_23 : firstFourAll (fun _ _ _ _ _ _ => true) 17 23 59 23 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_23_24 : firstFourAll (fun _ _ _ _ _ _ => true) 17 23 59 24 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_23_25 : firstFourAll (fun _ _ _ _ _ _ => true) 17 23 59 25 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_23_26 : firstFourAll (fun _ _ _ _ _ _ => true) 17 23 59 26 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_23_27 : firstFourAll (fun _ _ _ _ _ _ => true) 17 23 59 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_17_23_28 : firstFourAll (fun _ _ _ _ _ _ => true) 17 23 59 28 = true := by decide +kernel

end OMA.WeirdSeven.H3

namespace OMA.WeirdSeven.H3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_19_23_2 : firstFourAll (fun _ _ _ _ _ _ => true) 19 23 75 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_19_23_3 : firstFourAll (fun _ _ _ _ _ _ => true) 19 23 75 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_19_23_4 : firstFourAll (fun _ _ _ _ _ _ => true) 19 23 75 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_19_23_5 : firstFourAll (fun _ _ _ _ _ _ => true) 19 23 75 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_19_23_6 : firstFourAll (fun _ _ _ _ _ _ => true) 19 23 75 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_19_23_7 : firstFourAll (fun _ _ _ _ _ _ => true) 19 23 75 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_19_23_8 : firstFourAll (fun _ _ _ _ _ _ => true) 19 23 75 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_19_23_9 : firstFourAll (fun _ _ _ _ _ _ => true) 19 23 75 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_19_23_10 : firstFourAll (fun _ _ _ _ _ _ => true) 19 23 75 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_19_23_11 : firstFourAll (fun _ _ _ _ _ _ => true) 19 23 75 11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_19_23_12 : firstFourAll (fun _ _ _ _ _ _ => true) 19 23 75 12 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_19_23_13 : firstFourAll (fun _ _ _ _ _ _ => true) 19 23 75 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_19_23_14 : firstFourAll (fun _ _ _ _ _ _ => true) 19 23 75 14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_19_23_15 : firstFourAll (fun _ _ _ _ _ _ => true) 19 23 75 15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_19_23_16 : firstFourAll (fun _ _ _ _ _ _ => true) 19 23 75 16 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_19_23_17 : firstFourAll (fun _ _ _ _ _ _ => true) 19 23 75 17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_19_23_18 : firstFourAll (fun _ _ _ _ _ _ => true) 19 23 75 18 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_19_23_19 : firstFourAll (fun _ _ _ _ _ _ => true) 19 23 75 19 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_19_23_20 : firstFourAll (fun _ _ _ _ _ _ => true) 19 23 75 20 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_19_23_21 : firstFourAll (fun _ _ _ _ _ _ => true) 19 23 75 21 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_19_23_22 : firstFourAll (fun _ _ _ _ _ _ => true) 19 23 75 22 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_19_23_23 : firstFourAll (fun _ _ _ _ _ _ => true) 19 23 75 23 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_19_23_24 : firstFourAll (fun _ _ _ _ _ _ => true) 19 23 75 24 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_19_23_25 : firstFourAll (fun _ _ _ _ _ _ => true) 19 23 75 25 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_19_23_26 : firstFourAll (fun _ _ _ _ _ _ => true) 19 23 75 26 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_19_23_27 : firstFourAll (fun _ _ _ _ _ _ => true) 19 23 75 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tailAll_19_23_28 : firstFourAll (fun _ _ _ _ _ _ => true) 19 23 75 28 = true := by decide +kernel

end OMA.WeirdSeven.H3

namespace OMA.WeirdSeven.H3

private theorem completeFirstFourTable : FinalTable3 := by
  intro r s a pair ha hb _
  have cases : FirstFourSeed r s := by
    simpa only [E470Support3.prefixes, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq, FirstFourSeed] using pair
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · interval_cases a
    · exact tailAll_13_17_2
    · exact tailAll_13_17_3
    · exact tailAll_13_17_4
    · exact tailAll_13_17_5
    · exact tailAll_13_17_6
    · exact tailAll_13_17_7
    · exact tailAll_13_17_8
    · exact tailAll_13_17_9
    · exact tailAll_13_17_10
    · exact tailAll_13_17_11
    · exact tailAll_13_17_12
    · exact tailAll_13_17_13
    · exact tailAll_13_17_14
    · exact tailAll_13_17_15
    · exact tailAll_13_17_16
    · exact tailAll_13_17_17
    · exact tailAll_13_17_18
    · exact tailAll_13_17_19
    · exact tailAll_13_17_20
    · exact tailAll_13_17_21
    · exact tailAll_13_17_22
    · exact tailAll_13_17_23
    · exact tailAll_13_17_24
    · exact tailAll_13_17_25
    · exact tailAll_13_17_26
    · exact tailAll_13_17_27
    · exact tailAll_13_17_28
  · interval_cases a
    · exact tailAll_13_19_2
    · exact tailAll_13_19_3
    · exact tailAll_13_19_4
    · exact tailAll_13_19_5
    · exact tailAll_13_19_6
    · exact tailAll_13_19_7
    · exact tailAll_13_19_8
    · exact tailAll_13_19_9
    · exact tailAll_13_19_10
    · exact tailAll_13_19_11
    · exact tailAll_13_19_12
    · exact tailAll_13_19_13
    · exact tailAll_13_19_14
    · exact tailAll_13_19_15
    · exact tailAll_13_19_16
    · exact tailAll_13_19_17
    · exact tailAll_13_19_18
    · exact tailAll_13_19_19
    · exact tailAll_13_19_20
    · exact tailAll_13_19_21
    · exact tailAll_13_19_22
    · exact tailAll_13_19_23
    · exact tailAll_13_19_24
    · exact tailAll_13_19_25
    · exact tailAll_13_19_26
    · exact tailAll_13_19_27
    · exact tailAll_13_19_28
  · interval_cases a
    · exact tailAll_13_23_2
    · exact tailAll_13_23_3
    · exact tailAll_13_23_4
    · exact tailAll_13_23_5
    · exact tailAll_13_23_6
    · exact tailAll_13_23_7
    · exact tailAll_13_23_8
    · exact tailAll_13_23_9
    · exact tailAll_13_23_10
    · exact tailAll_13_23_11
    · exact tailAll_13_23_12
    · exact tailAll_13_23_13
    · exact tailAll_13_23_14
    · exact tailAll_13_23_15
    · exact tailAll_13_23_16
    · exact tailAll_13_23_17
    · exact tailAll_13_23_18
    · exact tailAll_13_23_19
    · exact tailAll_13_23_20
    · exact tailAll_13_23_21
    · exact tailAll_13_23_22
    · exact tailAll_13_23_23
    · exact tailAll_13_23_24
    · exact tailAll_13_23_25
    · exact tailAll_13_23_26
    · exact tailAll_13_23_27
    · exact tailAll_13_23_28
  · interval_cases a
    · exact tailAll_13_29_2
    · exact tailAll_13_29_3
    · exact tailAll_13_29_4
    · exact tailAll_13_29_5
    · exact tailAll_13_29_6
    · exact tailAll_13_29_7
    · exact tailAll_13_29_8
    · exact tailAll_13_29_9
    · exact tailAll_13_29_10
    · exact tailAll_13_29_11
    · exact tailAll_13_29_12
    · exact tailAll_13_29_13
    · exact tailAll_13_29_14
    · exact tailAll_13_29_15
    · exact tailAll_13_29_16
    · exact tailAll_13_29_17
    · exact tailAll_13_29_18
    · exact tailAll_13_29_19
    · exact tailAll_13_29_20
    · exact tailAll_13_29_21
    · exact tailAll_13_29_22
    · exact tailAll_13_29_23
    · exact tailAll_13_29_24
    · exact tailAll_13_29_25
    · exact tailAll_13_29_26
    · exact tailAll_13_29_27
    · exact tailAll_13_29_28
  · interval_cases a
    · exact tailAll_17_19_2
    · exact tailAll_17_19_3
    · exact tailAll_17_19_4
    · exact tailAll_17_19_5
    · exact tailAll_17_19_6
    · exact tailAll_17_19_7
    · exact tailAll_17_19_8
    · exact tailAll_17_19_9
    · exact tailAll_17_19_10
    · exact tailAll_17_19_11
    · exact tailAll_17_19_12
    · exact tailAll_17_19_13
    · exact tailAll_17_19_14
    · exact tailAll_17_19_15
    · exact tailAll_17_19_16
    · exact tailAll_17_19_17
    · exact tailAll_17_19_18
    · exact tailAll_17_19_19
    · exact tailAll_17_19_20
    · exact tailAll_17_19_21
    · exact tailAll_17_19_22
    · exact tailAll_17_19_23
    · exact tailAll_17_19_24
    · exact tailAll_17_19_25
    · exact tailAll_17_19_26
    · exact tailAll_17_19_27
    · exact tailAll_17_19_28
  · interval_cases a
    · exact tailAll_17_23_2
    · exact tailAll_17_23_3
    · exact tailAll_17_23_4
    · exact tailAll_17_23_5
    · exact tailAll_17_23_6
    · exact tailAll_17_23_7
    · exact tailAll_17_23_8
    · exact tailAll_17_23_9
    · exact tailAll_17_23_10
    · exact tailAll_17_23_11
    · exact tailAll_17_23_12
    · exact tailAll_17_23_13
    · exact tailAll_17_23_14
    · exact tailAll_17_23_15
    · exact tailAll_17_23_16
    · exact tailAll_17_23_17
    · exact tailAll_17_23_18
    · exact tailAll_17_23_19
    · exact tailAll_17_23_20
    · exact tailAll_17_23_21
    · exact tailAll_17_23_22
    · exact tailAll_17_23_23
    · exact tailAll_17_23_24
    · exact tailAll_17_23_25
    · exact tailAll_17_23_26
    · exact tailAll_17_23_27
    · exact tailAll_17_23_28
  · interval_cases a
    · exact tailAll_19_23_2
    · exact tailAll_19_23_3
    · exact tailAll_19_23_4
    · exact tailAll_19_23_5
    · exact tailAll_19_23_6
    · exact tailAll_19_23_7
    · exact tailAll_19_23_8
    · exact tailAll_19_23_9
    · exact tailAll_19_23_10
    · exact tailAll_19_23_11
    · exact tailAll_19_23_12
    · exact tailAll_19_23_13
    · exact tailAll_19_23_14
    · exact tailAll_19_23_15
    · exact tailAll_19_23_16
    · exact tailAll_19_23_17
    · exact tailAll_19_23_18
    · exact tailAll_19_23_19
    · exact tailAll_19_23_20
    · exact tailAll_19_23_21
    · exact tailAll_19_23_22
    · exact tailAll_19_23_23
    · exact tailAll_19_23_24
    · exact tailAll_19_23_25
    · exact tailAll_19_23_26
    · exact tailAll_19_23_27
    · exact tailAll_19_23_28

end OMA.WeirdSeven.H3

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1.H3 :=
  OMA.WeirdSeven.H3.finalLeaf3 OMA.WeirdSeven.H3.completeFirstFourTable OMA.WeirdSeven.H3.afterFourSound OMA.WeirdSeven.uniformFirstFour

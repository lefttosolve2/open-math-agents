import OMAStatements.S_oeis_a385812

/-!
# Lai–Reinfeld numbers and changes of the minimum semiperimeter

For a positive area n, let P(n) be the minimum a+b of a rectangle ab=n.
The registered sequence consists of n with P(n)>P(n+1).

* Every square has P(t²)=2t and is followed by a rise. This proves the
  nonsquare conjunct for all terms of the actual infinite enumeration.
  Every t(t+1)-1 with t at least 2 belongs to the sequence.
* Equal adjacent values occur exactly before squares. There are precisely
  floor(sqrt(N+1))-1 ties through N. Consequently the density conjecture
  is equivalent to the difference between the counts of rises and drops
  being o(N).
* There are twelve consecutive LR numbers beginning at 7286144156.
  For each area the certificate factors it into primes, checks every
  subproduct, and exhibits the minimizing rectangle. Larger primes are
  certified by Lucas's theorem using binary modular exponentiation.
* Let Q=(L+1)!. If the L+1 distinct forms 1+(Q/i)t are simultaneously
  prime at t at least L+2, the rectangles with sides i and 1+(Q/i)t
  give L strict drops. All these families are admissible, since at t=0
  all forms equal 1. Dickson's prime-tuples conjecture thus implies
  the full arbitrary-runs conjunct.

The two remaining hypotheses are the asymptotic balance and this sufficient
special case of Dickson's conjecture for lengths exceeding the witness.

Helena Lai and Margot Reinfeld, An Introduction to LR Numbers, Girls' Angle
Bulletin 18(5), 11–15 (2025). Their Proposition 3 treats the predecessors
of squares, and they pose the density and run questions. OEIS A385812 also
records square exclusion, which is the registry's third conjunct.
OEIS A063655 records equality before a square. The A386525 table by
Richard S. Chang and Sean A. Irvine records runs through ten strict drops.
The statement was formalized by @stoyanov-x in #65519.
https://www.girlsangle.org/page/bulletin-archive/GABv18n05E.pdf
https://oeis.org/A385812 and https://oeis.org/A386525 .
-/

namespace ParallelA385812

open OMA.S_oeis_a385812 Finset Filter
open scoped Topology

theorem rect_le (x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
    squarestSemiperimeter (x*y) ≤ x+y := by
  apply csInf_le (OrderBot.bddBelow _)
  exact ⟨x,Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,by positivity⟩,by simp [Nat.mul_div_cancel_left _ hx]⟩

theorem rect_min (n : ℕ) (hn : 0 < n) : ∃ a b : ℕ,
    0 < a ∧ a ≤ b ∧ a*b=n ∧ a+b=squarestSemiperimeter n := by
  let s := {v : ℕ | ∃ d ∈ n.divisors, v=d+n/d}
  have hs : s.Nonempty := ⟨1+n/1,1,Nat.one_mem_divisors.mpr (by omega),rfl⟩
  obtain ⟨d,hd,he⟩ := (csInf_mem hs : sInf s ∈ s)
  have hdn := (Nat.mem_divisors.mp hd).1
  have hprod := Nat.mul_div_cancel' hdn
  change squarestSemiperimeter n=d+n/d at he
  rcases le_total d (n/d) with h|h
  · exact ⟨d,n/d,Nat.pos_of_dvd_of_pos hdn hn,h,hprod,he.symm⟩
  · refine ⟨n/d,d,?_,h,?_,?_⟩
    · exact Nat.div_pos (Nat.le_of_dvd hn hdn) (Nat.pos_of_dvd_of_pos hdn hn)
    · simpa [Nat.mul_comm] using hprod
    · simpa [Nat.add_comm] using he.symm

theorem four_area (x y : ℕ) : 4*(x*y) ≤ (x+y)^2 := by
  have h : 4*((x:ℤ)*y) ≤ ((x:ℤ)+y)^2 := by nlinarith [sq_nonneg ((x:ℤ)-y)]
  exact_mod_cast h

theorem perim_bound {n m : ℕ} (hn : 0 < n) (h : m^2 < 4*n) :
    m < squarestSemiperimeter n := by
  obtain ⟨a,b,_,_, hab, hsum⟩ := rect_min n hn
  have bound := four_area a b
  rw [hab,hsum] at bound
  by_contra! bad
  have hsq := Nat.pow_le_pow_left bad 2
  omega

theorem perim_square (t : ℕ) (ht : 0 < t) : squarestSemiperimeter (t*t) = 2*t := by
  have hi := rect_le t t ht ht
  have lo : 2*t-1 < squarestSemiperimeter (t*t) := by
    apply perim_bound (by positivity)
    have hs : 2*t-1+1=2*t := by omega
    nlinarith
  omega

theorem square_rises (t : ℕ) (ht : 0 < t) :
    squarestSemiperimeter (t*t) < squarestSemiperimeter (t*t+1) := by
  rw [perim_square t ht]
  apply perim_bound (by omega)
  nlinarith

theorem perim_pronic (t : ℕ) (ht : 0 < t) :
    squarestSemiperimeter (t*(t+1)) = 2*t+1 := by
  have hi := rect_le t (t+1) ht (by omega)
  have lo : 2*t < squarestSemiperimeter (t*(t+1)) := by
    apply perim_bound (by positivity)
    nlinarith
  omega

theorem before_square (t : ℕ) (ht : 1 < t) :
    squarestSemiperimeter (t*t-1) = 2*t := by
  have eq1 : t-1+1=t := by omega
  have eq3 : t*t-1+1=t*t := Nat.sub_add_cancel (by nlinarith)
  have he : (t-1)*(t+1)=t*t-1 := by nlinarith [congrArg (fun z : ℕ => z*(t+1)) eq1]
  have hi := rect_le (t-1) (t+1) (by omega) (by omega)
  rw [he] at hi
  have lo : 2*t-1 < squarestSemiperimeter (t*t-1) := by
    apply perim_bound (by nlinarith)
    have eq2 : 2*t-1+1=2*t := by omega
    nlinarith
  omega

theorem tie_square {a b c d : ℕ} (h1 : a ≤ b) (h2 : c ≤ d)
    (hp : a*b+1=c*d) (hs : a+b=c+d) : c=d := by
  zify at *
  have he : ((c:ℤ)-a)*((d:ℤ)-a)=1 := by nlinarith [congrArg (fun z : ℤ => z*a) hs]
  have hc : (a:ℤ) < c := by
    by_contra! h
    have hda : (a:ℤ) ≤ d := by omega
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hda)]
  by_contra! hn
  have hca : 1 ≤ (c:ℤ)-a := by omega
  have hda : 2 ≤ (d:ℤ)-a := by omega
  nlinarith [mul_nonneg (sub_nonneg.mpr hca) (sub_nonneg.mpr hda)]

theorem equal_iff (n : ℕ) (hn : 0 < n) :
    squarestSemiperimeter n=squarestSemiperimeter (n+1) ↔ IsSquare (n+1) := by
  constructor
  · intro h
    obtain ⟨a,b,_,hab,ha,has⟩ := rect_min n hn
    obtain ⟨c,d,_,hcd,hc,hcs⟩ := rect_min (n+1) (by omega)
    have hd := tie_square hab hcd (by omega) (by omega)
    exact ⟨c,by simpa [←hd] using hc.symm⟩
  · rintro ⟨t,ht⟩
    have hp : 1<t := by by_contra! h;interval_cases t <;> omega
    have hm : n=t*t-1 := by omega
    rw [hm,before_square t hp,show t*t-1+1=t*t by omega,perim_square t (by omega)]

theorem nonsquare_pronic (t : ℕ) (ht : 0 < t) : ¬IsSquare (t*(t+1)) := by
  rintro ⟨k,hk⟩
  rcases le_or_gt k t with h|h
  · nlinarith [Nat.mul_le_mul h h]
  · have h' : t+1 ≤ k := by omega
    nlinarith [Nat.mul_le_mul h' h']

theorem pronic_predecessor (t : ℕ) (ht : 2 ≤ t) : isTerm (t*(t+1)-1) := by
  have hp : 1<t*(t+1) := by nlinarith
  have he : t*(t+1)-1+1=t*(t+1) := by omega
  have hn : 0<t*(t+1)-1 := by omega
  have lo : 2*t < squarestSemiperimeter (t*(t+1)-1) := by
    apply perim_bound hn
    nlinarith
  have neq := (equal_iff _ hn).not.mpr (he.symm ▸ nonsquare_pronic t (by omega))
  refine ⟨hn,?_⟩
  rw [he,perim_pronic t (by omega)] at *
  omega

theorem enumerable : (Set.ofPred isTerm).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  refine ⟨(n+2)*(n+2+1)-1,pronic_predecessor (n+2) (by omega),?_⟩
  have he : 0<(n+2)*(n+2+1) := by positivity
  have : n+1<(n+2)*(n+2+1) := by nlinarith
  omega

theorem term_nonsquare (i : ℕ) : ¬IsSquare (a i) := by
  have hm : isTerm (a i) := Nat.nth_mem_of_infinite enumerable i
  rintro ⟨t,ht⟩
  rw [ht] at hm
  have htpos : 0<t := by
    by_contra! bad
    have hz : t=0 := by omega
    simp [hz,isTerm] at hm
  exact (not_lt_of_ge (square_rises t htpos).le) hm.2

theorem prime_rectangle (i p : ℕ) (hi : 0 < i) (hip : i < p) (hp : p.Prime) :
    squarestSemiperimeter (i*p)=i+p := by
  obtain ⟨a,b,ha,hab,he,hs⟩ := rect_min (i*p) (Nat.mul_pos hi hp.pos)
  have hmul : p ∣ a*b := he ▸ dvd_mul_left p i
  have hpb : p ∣ b := by
    rcases hp.dvd_mul.mp hmul with h | h
    · have hpa := Nat.le_of_dvd ha h
      nlinarith [Nat.mul_le_mul hpa (hpa.trans hab)]
    · exact h
  obtain ⟨j,hj⟩ := hpb
  have hfact : a*j=i := by
    apply Nat.eq_of_mul_eq_mul_right hp.pos
    simpa [hj,mul_comm,mul_assoc,mul_left_comm] using he
  have hjp : 0<j := by by_contra! hz;simp_all
  have hai := Nat.le_of_dvd hi (show a ∣ i from ⟨j,hfact.symm⟩)
  have hhi := rect_le i p hi hp.pos
  apply le_antisymm hhi
  rw [←hs,←hfact,hj]
  zify at *
  nlinarith [mul_nonneg (show 0 ≤ (p:ℤ)-a by omega) (show 0 ≤ (j:ℤ)-1 by omega)]

theorem admissible_forms (L q : ℕ) (hq : q.Prime) :
    ∃ t : ℕ, ∀ i : ℕ, 1  ≤  i → i  ≤  L+1 → ¬q ∣ 1+((L+1).factorial/i)*t := by
  exact ⟨0,fun _ _ _ => by simpa using hq.not_dvd_one⟩

theorem prime_run (L t : ℕ) (ht : L+2  ≤  t)
    (hall : ∀ i : ℕ, 1  ≤  i → i  ≤  L+1 → (1+((L+1).factorial/i)*t).Prime) :
    ∀ j : ℕ, j < L → isTerm ((L+1).factorial*t+1+j) := by
  let Q := (L+1).factorial
  have formula : ∀ i : ℕ, 1 ≤ i → i ≤ L+1 →
      squarestSemiperimeter (Q*t+i)=i+(1+(Q/i)*t) := by
    intro i hi hu
    have hd : i ∣ Q := Nat.dvd_factorial (by omega) hu
    have he := Nat.mul_div_cancel' hd
    have hq : 0 < Q/i := Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) hd) hi
    have hip : i < 1+(Q/i)*t := by nlinarith [Nat.mul_le_mul_right t hq]
    have equal : Q*t+i=i*(1+(Q/i)*t) := by nlinarith [congrArg (fun z : ℕ => z*t) he]
    rw [equal,prime_rectangle i _ hi hip (hall i hi hu)]
  intro j hj
  have h0 : j+1 ≤ L+1 := by omega
  have h1 : j+2 ≤ L+1 := by omega
  have d0 : j+1 ∣ Q := Nat.dvd_factorial (by omega) h0
  have d1 : j+2 ∣ Q := Nat.dvd_factorial (by omega) h1
  have e0 := Nat.mul_div_cancel' d0
  have e1 := Nat.mul_div_cancel' d1
  have q1 : 0<Q/(j+2) := Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) d1) (by omega)
  have down : Q/(j+2) < Q/(j+1) := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left (j+1) h]
  refine ⟨by omega,?_⟩
  change squarestSemiperimeter (Q*t+1+j+1) < squarestSemiperimeter (Q*t+1+j)
  rw [show Q*t+1+j+1=Q*t+(j+2) by omega,show Q*t+1+j=Q*t+(j+1) by omega,
    formula (j+2) (by omega) h1, formula (j+1) (by omega) h0]
  nlinarith [Nat.mul_le_mul_right t down]

theorem count_statistics :
    (∀ n : ℕ, (((Icc 1 n).filter (fun k => squarestSemiperimeter k=squarestSemiperimeter (k+1))).card)=(n+1).sqrt-1) ∧
    (Tendsto (fun n : ℕ => ((((Icc 1 n).filter (fun k => squarestSemiperimeter k=squarestSemiperimeter (k+1))).card) : ℝ)/n) atTop (nhds 0)) ∧
    (Tendsto (fun n : ℕ => (({k : ℕ | 1≤k ∧ k≤n ∧ isTerm k}.ncard : ℝ)/n)) atTop (nhds (1/2)) ↔
    Tendsto (fun n : ℕ => (((((Icc 1 n).filter (fun k => squarestSemiperimeter (k+1)<squarestSemiperimeter k)).card):ℝ)-(((Icc 1 n).filter (fun k => squarestSemiperimeter k<squarestSemiperimeter (k+1))).card))/n) atTop (nhds 0)) := by
  let downs (n : ℕ) : ℕ :=
    ((Icc 1 n).filter (fun k => squarestSemiperimeter (k+1)<squarestSemiperimeter k)).card

  let ups (n : ℕ) : ℕ :=
    ((Icc 1 n).filter (fun k => squarestSemiperimeter k<squarestSemiperimeter (k+1))).card

  let ties (n : ℕ) : ℕ :=
    ((Icc 1 n).filter (fun k => squarestSemiperimeter k=squarestSemiperimeter (k+1))).card

  have exact_ties (n : ℕ) : ties n=(n+1).sqrt-1 := by
    classical
    have card : ties n = (Icc 2 (n+1).sqrt).card := by
      refine Finset.card_bij' (fun k _ => (k+1).sqrt) (fun t _ => t*t-1) ?_ ?_ ?_ ?_
      · intro k hk
        obtain ⟨⟨hk1,hkn⟩,he⟩ := (show (1≤k ∧ k≤n) ∧ _ from by simpa using hk)
        obtain ⟨t,ht⟩ := (equal_iff k hk1).mp he
        rw [ht,Nat.sqrt_eq,mem_Icc]
        refine ⟨?_,Nat.le_sqrt.mpr (by omega)⟩
        by_contra! h
        interval_cases t <;> omega
      · intro t ht
        obtain ⟨ht1,htn⟩ := mem_Icc.mp ht
        have hprod := Nat.le_sqrt.mp htn
        have hgt : 1<t*t := by nlinarith
        have he : t*t-1+1=t*t := by omega
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,(equal_iff _ (by omega)).mpr ⟨t,he⟩⟩
      · intro k hk
        obtain ⟨hmem,he⟩ := mem_filter.mp hk
        have hk1 := (mem_Icc.mp hmem).1
        obtain ⟨t,ht⟩ := (equal_iff k hk1).mp he
        change (k+1).sqrt*(k+1).sqrt-1=k
        rw [ht,Nat.sqrt_eq]
        omega
      · intro t ht
        have h2 := (mem_Icc.mp ht).1
        change (t*t-1+1).sqrt=t
        rw [show t*t-1+1=t*t by have := Nat.mul_le_mul h2 h2;omega,Nat.sqrt_eq]
    rw [card,Nat.card_Icc]
    omega

  have mass (n : ℕ) : downs n+ups n+ties n=n := by
    classical
    let s : Finset ℕ := Icc 1 n
    let d := fun k : ℕ => squarestSemiperimeter (k+1)<squarestSemiperimeter k
    let u := fun k : ℕ => squarestSemiperimeter k<squarestSemiperimeter (k+1)
    let e := fun k : ℕ => squarestSemiperimeter k=squarestSemiperimeter (k+1)
    have union : s.filter (fun k => ¬ d k) = s.filter u ∪ s.filter e := by
      ext k
      by_cases hk : k ∈ s
      · simp only [mem_filter,mem_union,hk,true_and,d,u,e]
        omega
      · simp [hk]
    have hd : Disjoint (s.filter u) (s.filter e) := by
      apply Finset.disjoint_left.mpr
      intro k hu he
      have h1 := (mem_filter.mp hu).2
      have h2 := (mem_filter.mp he).2
      dsimp only [u,e] at h1 h2
      omega
    have h := Finset.card_filter_add_card_filter_not (s:=s) d
    rw [union,Finset.card_union_of_disjoint hd] at h
    change (s.filter d).card+(s.filter u).card+(s.filter e).card=n
    simpa [s,Nat.card_Icc,add_assoc] using h

  have term_count (n : ℕ) : {k : ℕ | 1≤k ∧ k≤n ∧ isTerm k}.ncard=downs n := by
    classical
    have h : {k : ℕ | 1≤k ∧ k≤n ∧ isTerm k} =
        (↑((Icc 1 n).filter (fun k => squarestSemiperimeter (k+1)<squarestSemiperimeter k)):Set ℕ) := by
      ext x
      simp only [Set.mem_ofPred_eq,Finset.mem_coe,mem_filter,mem_Icc,isTerm]
      omega
    rw [h,Set.ncard_coe_finset]

  have ties_negligible : Tendsto (fun n : ℕ => (ties n : ℝ)/n) atTop (nhds 0) := by
    have grows : Tendsto ties atTop atTop := by
      apply tendsto_atTop.mpr
      intro b
      filter_upwards [eventually_ge_atTop ((b+1)*(b+1))] with n hn
      rw [exact_ties]
      have h : b+1 ≤ (n+1).sqrt := Nat.le_sqrt.mpr (by omega)
      omega
    apply squeeze_zero' (Eventually.of_forall (fun n => by positivity)) ?_
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp grows)
    filter_upwards [eventually_ge_atTop 4] with n hn
    have hh : 2 ≤ (n+1).sqrt := Nat.le_sqrt.mpr (by omega)
    have ht : 0<ties n := by rw [exact_ties];omega
    have he : ties n+1=(n+1).sqrt := by rw [exact_ties];omega
    have hs := Nat.sqrt_le (n+1)
    rw [←he] at hs
    have hb : ties n*ties n ≤ n := by nlinarith
    change (ties n : ℝ)/n ≤ 1/(ties n : ℝ)
    apply (div_le_div_iff₀ (by exact_mod_cast (show 0<n by omega)) (by exact_mod_cast ht)).mpr
    simpa using (show (ties n:ℝ)*ties n ≤ n by exact_mod_cast hb)

  have density_iff :
      Tendsto (fun n : ℕ => (({k : ℕ | 1≤k ∧ k≤n ∧ isTerm k}.ncard : ℝ)/n)) atTop (nhds (1/2)) ↔
      Tendsto (fun n : ℕ => ((downs n:ℝ)-ups n)/n) atTop (nhds 0) := by
    simp_rw [term_count]
    have identity : ∀ᶠ n : ℕ in atTop,
        ((downs n:ℝ)-ups n)/n = 2*((downs n:ℝ)/n)+(ties n:ℝ)/n-1 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have h : (downs n:ℝ)+ups n+ties n=n := by exact_mod_cast mass n
      field_simp
      linarith
    constructor
    · intro h
      have limit := (((tendsto_const_nhds (x:=2)).mul h).add ties_negligible).sub_const 1
      exact (by convert limit.congr' (identity.mono fun _ hj => hj.symm) using 1; norm_num)
    · intro h
      have limit := ((h.sub ties_negligible).add_const 1).div_const 2
      have equal : ∀ᶠ n : ℕ in atTop,
          ((((downs n:ℝ)-ups n)/n-(ties n:ℝ)/n)+1)/2=(downs n:ℝ)/n := by
        filter_upwards [identity] with n hn
        linarith
      exact (by convert limit.congr' equal using 1; norm_num)
  exact ⟨exact_ties,ties_negligible,density_iff⟩

theorem tie_count : ∀ n : ℕ, (((Icc 1 n).filter (fun k => squarestSemiperimeter k=squarestSemiperimeter (k+1))).card)=(n+1).sqrt-1 :=
  count_statistics.1

theorem ties_density_zero : Tendsto (fun n : ℕ => ((((Icc 1 n).filter (fun k => squarestSemiperimeter k=squarestSemiperimeter (k+1))).card) : ℝ)/n) atTop (nhds 0) :=
  count_statistics.2.1

theorem density_imbalance : Tendsto (fun n : ℕ => (({k : ℕ | 1≤k ∧ k≤n ∧ isTerm k}.ncard : ℝ)/n)) atTop (nhds (1/2)) ↔
    Tendsto (fun n : ℕ => (((((Icc 1 n).filter (fun k => squarestSemiperimeter (k+1)<squarestSemiperimeter k)).card):ℝ)-(((Icc 1 n).filter (fun k => squarestSemiperimeter k<squarestSemiperimeter (k+1))).card))/n) atTop (nhds 0) :=
  count_statistics.2.2

theorem explicit_run : ∀ j : ℕ, j < 12 → isTerm (7286144156+j) := by
  let fastpow {p : ℕ} (a : ZMod p) (e : ℕ) : ZMod p :=
    (Nat.digits 2 e).foldr (fun d v => a^d*(v*v)) 1

  have fastpow_eq {p : ℕ} (a : ZMod p) (e : ℕ) : fastpow a e=a^e := by
    have h : ∀ l : List ℕ, l.foldr (fun d v => a^d*(v*v)) 1 = a^(Nat.ofDigits 2 l) := by
      intro l
      induction l with
      | nil => simp
      | cons d l ih =>
        simp only [List.foldr_cons,ih,Nat.ofDigits_cons,pow_add,two_mul]
    simpa [fastpow,Nat.ofDigits_digits] using h (Nat.digits 2 e)

  have lucas_cert (p g : ℕ) (f : List ℕ) (hp : 1<p) (hf : f.prod=p-1)
      (hprime : ∀ q ∈ f, q.Prime) (hone : fastpow (g : ZMod p) (p-1)=1)
      (hm : ∀ q ∈ f, fastpow (g : ZMod p) ((p-1)/q) ≠ 1) : p.Prime := by
    apply lucas_primality p (g : ZMod p) (by simpa only [fastpow_eq] using hone)
    intro q hq hd
    have hin := (Nat.mem_primeFactorsList_iff_dvd (by omega : p-1≠0) hq).mpr hd
    have hmem := (Nat.primeFactorsList_unique hf hprime).mem_iff.mpr hin
    simpa only [fastpow_eq] using hm q hmem

  have factor_cert (n x y : ℕ) (f : List ℕ) (hp : 0<x) (hy : 0<y) (hxy : x*y=n)
      (hprod : f.prod=n) (hprime : ∀ p ∈ f, p.Prime) (hord : f.Pairwise (·≤·))
      (hmin : ∀ l ∈ f.sublists, x+y ≤ l.prod+n/l.prod) : squarestSemiperimeter n=x+y := by
    have hn : 0<n := hxy ▸ Nat.mul_pos hp hy
    have fs : f=n.primeFactorsList := (Nat.primeFactorsList_unique hprod hprime).eq_of_pairwise'
      hord (Nat.primeFactorsList_sorted _).pairwise
    obtain ⟨a,b,ha,_,hab,hs⟩ := rect_min n hn
    have hab' : a ∣ n := ⟨b,hab.symm⟩
    have hsub := Nat.primeFactorsList_sublist_of_dvd hab' hn.ne'
    rw [←fs] at hsub
    have bound := hmin a.primeFactorsList (List.mem_sublists.mpr hsub)
    rw [Nat.prod_primeFactorsList ha.ne',←hab,Nat.mul_div_cancel_left _ ha] at bound
    exact le_antisymm (hxy ▸ rect_le x y hp hy) (hs ▸ bound)
  have p2 : Nat.Prime 2 := by norm_num1
  have p3 : Nat.Prime 3 := by norm_num1
  have p5 : Nat.Prime 5 := by norm_num1
  have p7 : Nat.Prime 7 := by norm_num1
  have p11 : Nat.Prime 11 := by norm_num1
  have p13 : Nat.Prime 13 := by norm_num1
  have p17 : Nat.Prime 17 := by norm_num1
  have p19 : Nat.Prime 19 := by norm_num1
  have p23 : Nat.Prime 23 := by norm_num1
  have p29 : Nat.Prime 29 := by norm_num1
  have p31 : Nat.Prime 31 := by norm_num1
  have p43 : Nat.Prime 43 := by norm_num1
  have p47 : Nat.Prime 47 := by norm_num1
  have p59 : Nat.Prime 59 := by norm_num1
  have p73 : Nat.Prime 73 := by norm_num1
  have p79 : Nat.Prime 79 := by norm_num1
  have p89 : Nat.Prime 89 := by norm_num1
  have p103 : Nat.Prime 103 := by norm_num1
  have p137 : Nat.Prime 137 := by norm_num1
  have p179 : Nat.Prime 179 := by norm_num1
  have p233 : Nat.Prime 233 := by norm_num1
  have p269 : Nat.Prime 269 := by norm_num1
  have p311 : Nat.Prime 311 := by norm_num1
  have p523 : Nat.Prime 523 := by norm_num1
  have p541 : Nat.Prime 541 := by norm_num1
  have p599 : Nat.Prime 599 := by norm_num1
  have p601 : Nat.Prime 601 := by norm_num1
  have p631 : Nat.Prime 631 := by norm_num1
  have p863 : Nat.Prime 863 := by norm_num1
  have p937 : Nat.Prime 937 := by norm_num1
  have p947 : Nat.Prime 947 := by norm_num1
  have p971 : Nat.Prime 971 := by norm_num1
  have p991 : Nat.Prime 991 := by norm_num1
  have p1123 : Nat.Prime 1123 := by norm_num1
  have p1697 : Nat.Prime 1697 := by norm_num1
  have p2287 : Nat.Prime 2287 := by norm_num1
  have p3229 : Nat.Prime 3229 := by
    apply lucas_cert 3229 6 [2,2,3,269] (by decide) (by decide) ?_ (by dsimp only [fastpow]; decide +kernel) (by dsimp only [fastpow]; decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> assumption
  have p5689 : Nat.Prime 5689 := by
    apply lucas_cert 5689 11 [2,2,2,3,3,79] (by decide) (by decide) ?_ (by dsimp only [fastpow]; decide +kernel) (by dsimp only [fastpow]; decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have p6311 : Nat.Prime 6311 := by
    apply lucas_cert 6311 7 [2,5,631] (by decide) (by decide) ?_ (by dsimp only [fastpow]; decide +kernel) (by dsimp only [fastpow]; decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have p8161 : Nat.Prime 8161 := by
    apply lucas_cert 8161 7 [2,2,2,2,2,3,5,17] (by decide) (by decide) ?_ (by dsimp only [fastpow]; decide +kernel) (by dsimp only [fastpow]; decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have p10687 : Nat.Prime 10687 := by
    apply lucas_cert 10687 5 [2,3,13,137] (by decide) (by decide) ?_ (by dsimp only [fastpow]; decide +kernel) (by dsimp only [fastpow]; decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> assumption
  have p12917 : Nat.Prime 12917 := by
    apply lucas_cert 12917 2 [2,2,3229] (by decide) (by decide) ?_ (by dsimp only [fastpow]; decide +kernel) (by dsimp only [fastpow]; decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have p24103 : Nat.Prime 24103 := by
    apply lucas_cert 24103 5 [2,3,3,13,103] (by decide) (by decide) ?_ (by dsimp only [fastpow]; decide +kernel) (by dsimp only [fastpow]; decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> assumption
  have p56891 : Nat.Prime 56891 := by
    apply lucas_cert 56891 2 [2,5,5689] (by decide) (by decide) ?_ (by dsimp only [fastpow]; decide +kernel) (by dsimp only [fastpow]; decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have p106871 : Nat.Prime 106871 := by
    apply lucas_cert 106871 7 [2,5,10687] (by decide) (by decide) ?_ (by dsimp only [fastpow]; decide +kernel) (by dsimp only [fastpow]; decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have p110567 : Nat.Prime 110567 := by
    apply lucas_cert 110567 5 [2,59,937] (by decide) (by decide) ?_ (by dsimp only [fastpow]; decide +kernel) (by dsimp only [fastpow]; decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have p782783 : Nat.Prime 782783 := by
    apply lucas_cert 782783 7 [2,7,11,13,17,23] (by decide) (by decide) ?_ (by dsimp only [fastpow]; decide +kernel) (by dsimp only [fastpow]; decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have p1081351 : Nat.Prime 1081351 := by
    apply lucas_cert 1081351 6 [2,3,3,3,3,3,5,5,89] (by decide) (by decide) ?_ (by dsimp only [fastpow]; decide +kernel) (by dsimp only [fastpow]; decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have p2501251 : Nat.Prime 2501251 := by
    apply lucas_cert 2501251 11 [2,3,5,5,5,5,23,29] (by decide) (by decide) ?_ (by dsimp only [fastpow]; decide +kernel) (by dsimp only [fastpow]; decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have p2529911 : Nat.Prime 2529911 := by
    apply lucas_cert 2529911 17 [2,5,31,8161] (by decide) (by decide) ?_ (by dsimp only [fastpow]; decide +kernel) (by dsimp only [fastpow]; decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> assumption
  have p4431961 : Nat.Prime 4431961 := by
    apply lucas_cert 4431961 17 [2,2,2,3,3,5,13,947] (by decide) (by decide) ?_ (by dsimp only [fastpow]; decide +kernel) (by dsimp only [fastpow]; decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have p4536827 : Nat.Prime 4536827 := by
    apply lucas_cert 4536827 2 [2,7,541,599] (by decide) (by decide) ?_ (by dsimp only [fastpow]; decide +kernel) (by dsimp only [fastpow]; decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> assumption
  have p6488107 : Nat.Prime 6488107 := by
    apply lucas_cert 6488107 2 [2,3,1081351] (by decide) (by decide) ?_ (by dsimp only [fastpow]; decide +kernel) (by dsimp only [fastpow]; decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have p15179467 : Nat.Prime 15179467 := by
    apply lucas_cert 15179467 2 [2,3,2529911] (by decide) (by decide) ?_ (by dsimp only [fastpow]; decide +kernel) (by dsimp only [fastpow]; decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have p24206459 : Nat.Prime 24206459 := by
    apply lucas_cert 24206459 2 [2,937,12917] (by decide) (by decide) ?_ (by dsimp only [fastpow]; decide +kernel) (by dsimp only [fastpow]; decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have p26591767 : Nat.Prime 26591767 := by
    apply lucas_cert 26591767 5 [2,3,4431961] (by decide) (by decide) ?_ (by dsimp only [fastpow]; decide +kernel) (by dsimp only [fastpow]; decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have p89952397 : Nat.Prime 89952397 := by
    apply lucas_cert 89952397 5 [2,2,3,311,24103] (by decide) (by decide) ?_ (by dsimp only [fastpow]; decide +kernel) (by dsimp only [fastpow]; decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> assumption
  have p1821536039 : Nat.Prime 1821536039 := by
    apply lucas_cert 1821536039 7 [2,7,2287,56891] (by decide) (by decide) ?_ (by dsimp only [fastpow]; decide +kernel) (by dsimp only [fastpow]; decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> assumption
  have s0 : squarestSemiperimeter 7286144156=1821536043 := by
    apply factor_cert 7286144156 4 1821536039 [2,2,1821536039] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have s1 : squarestSemiperimeter 7286144157=89952478 := by
    apply factor_cert 7286144157 81 89952397 [3,3,3,3,89952397] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> assumption
  have s2 : squarestSemiperimeter 7286144158=26592041 := by
    apply factor_cert 7286144158 274 26591767 [2,137,26591767] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have s3 : squarestSemiperimeter 7286144159=24206760 := by
    apply factor_cert 7286144159 301 24206459 [7,43,24206459] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have s4 : squarestSemiperimeter 7286144160=15179947 := by
    apply factor_cert 7286144160 480 15179467 [2,2,2,2,2,3,5,15179467] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have s5 : squarestSemiperimeter 7286144161=6489230 := by
    apply factor_cert 7286144161 1123 6488107 [1123,6488107] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> assumption
  have s6 : squarestSemiperimeter 7286144162=4538433 := by
    apply factor_cert 7286144162 1606 4536827 [2,11,73,4536827] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> assumption
  have s7 : squarestSemiperimeter 7286144163=2504164 := by
    apply factor_cert 7286144163 2913 2501251 [3,971,2501251] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have s8 : squarestSemiperimeter 7286144164=792091 := by
    apply factor_cert 7286144164 9308 782783 [2,2,13,179,782783] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> assumption
  have s9 : squarestSemiperimeter 7286144165=262458 := by
    apply factor_cert 7286144165 31555 230903 [5,233,991,6311] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> assumption
  have s10 : squarestSemiperimeter 7286144166=176465 := by
    apply factor_cert 7286144166 65898 110567 [2,3,3,7,523,110567] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have s11 : squarestSemiperimeter 7286144167=175048 := by
    apply factor_cert 7286144167 68177 106871 [79,863,106871] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have s12 : squarestSemiperimeter 7286144168=171111 := by
    apply factor_cert 7286144168 79759 91352 [2,2,2,19,47,601,1697] (by decide) (by decide) (by decide) (by decide) ?_ (by decide) (by decide +kernel)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  intro j hj
  interval_cases j <;> constructor
  all_goals first | decide | (simp only [Nat.reduceAdd,s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12]; decide)


end ParallelA385812

namespace OMA.R_oeis_a385812_R1

open OMA.S_oeis_a385812 ParallelA385812 Finset Filter
open scoped Topology

/-- The signed excess of drops over rises, divided by the interval length, tends to zero. -/
def H1 : Prop :=
  Tendsto (fun n : ℕ => (((((Icc 1 n).filter (fun k => squarestSemiperimeter (k+1)<squarestSemiperimeter k)).card):ℝ)-(((Icc 1 n).filter (fun k => squarestSemiperimeter k<squarestSemiperimeter (k+1))).card))/n) atTop (nhds 0)

/-- The indicated admissible prime tuples exist for lengths beyond the certified run. -/
def H2 : Prop :=
  ∀ L : ℕ, 12 < L → ∃ t : ℕ, L+2 ≤ t ∧
    ∀ i : ℕ, 1 ≤ i → i ≤ L+1 → (1+((L+1).factorial/i)*t).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a385812.main := by
  intro h1 h2
  refine ⟨density_imbalance.mpr h1,?_,term_nonsquare⟩
  intro L hL
  by_cases h : L ≤ 12
  · exact ⟨7286144156,fun j hj => explicit_run j (lt_of_lt_of_le hj h)⟩
  · obtain ⟨t,ht,hp⟩ := h2 L (by omega)
    exact ⟨(L+1).factorial*t+1,prime_run L t ht hp⟩

end OMA.R_oeis_a385812_R1

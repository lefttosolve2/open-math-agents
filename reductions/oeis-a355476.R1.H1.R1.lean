import OMAReductions.R_oeis_a355476_R1

/-!
# Recurrence via large visit counts at smaller bases

The first hypothesis isolates the exact factorial bound from multiplying the transition
ratios. The second asks for the quantitative transfer obtained by applying the divisor-count
rule to two families of prime multiples. The assembly uses the recurrence dichotomy of
@jh005479-sudo, adapted from their public proof at commit
1eb04f90bc656d2cf6d5167d058c406143988d52, with their local first-visit and padding lemmas.
-/

namespace OMA.R_oeis_a355476_R1_H1_R1
open OMA.S_oeis_a355476 Nat Finset

private theorem propagate_recurrence :
    (∃ m : ℕ, ∀ B, ∃ i ≥ B, a (i+1) = m) → OMA.R_oeis_a355476_R1.H1 := by
  let past : ℕ → List ℕ := fun
    | 0 => []
    | n+1 => terms n

  let val (n:ℕ) : ℕ := a (n+1)
  let cnt (n x:ℕ) := (past n).count x

  have past_step (n:ℕ) : past (n+1)=val n::past n := by cases n <;> rfl

  have rule (n:ℕ) : val (n+1)=if cnt n (val n)=0 then (val n).divisors.card else (cnt n (val n)+1)*val n := by
    change OMA.S_oeis_a355476.next (past (n+1))=_
    rw [past_step]
    by_cases e:(past n).count (val n)=0 <;> simp [OMA.S_oeis_a355476.next,cnt,e]

  have positive (n:ℕ) : 0< val n := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [rule];split_ifs
      · exact card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr ih.ne'⟩
      · positivity

  have count_step (n x:ℕ) : cnt (n+1) x=cnt n x+(if val n=x then 1 else 0) := by
    dsimp [cnt];rw [past_step];by_cases e:val n=x
    · simp [e]
    · simp [e]

  have mem_past (n x:ℕ) : x∈past n ↔ ∃i< n,val i=x := by
    induction n with
    | zero => simp [past]
    | succ n ih =>
      rw [past_step,List.mem_cons,ih]
      constructor
      · rintro (e|⟨i,hi,e⟩)
        · exact ⟨n,by omega,e.symm⟩
        · exact ⟨i,by omega,e⟩
      · rintro ⟨i,hi,e⟩
        by_cases eqn:i=n
        · subst i;exact Or.inl e.symm
        · exact Or.inr ⟨i,by omega,e⟩

  have count_pos (n x:ℕ) : 0< cnt n x ↔ ∃i< n,val i=x := List.count_pos_iff.trans (mem_past ..)

  have count_monotone (x:ℕ) : Monotone (fun n => cnt n x) := by
    apply monotone_nat_of_le_succ;intro n;rw [count_step];omega

  have first_div (x:ℕ) (seen:∃i,val i=x) : ∃n,val n=x ∧ val (n+1)=x.divisors.card := by
    classical
    let n := Nat.find seen
    have e : val n=x := Nat.find_spec seen
    have fresh : cnt n x=0 := by
      by_contra! h
      obtain ⟨i,ib,eqn⟩ := (count_pos n x).mp (by omega)
      exact Nat.find_min seen ib eqn
    exact ⟨n,e,by rw [rule,e,fresh,if_pos rfl]⟩

  have counts_grow {x:ℕ} (often:∀B,∃i≥ B,val i=x) (k:ℕ) : ∃n,k≤ cnt n x := by
    induction k with
    | zero => exact ⟨0,by omega⟩
    | succ k ih =>
      obtain ⟨n,b⟩ := ih
      obtain ⟨j,jn,e⟩ := often n
      have c : cnt n x≤ cnt j x := count_monotone x jn
      exact ⟨j+1,by rw [count_step,e,if_pos rfl];omega⟩

  have finite_multiple {x k:ℕ} (h:∃n,k≤ cnt n x) (kb:2≤ k) : ∃j,val j=k*x := by
    classical
    let i := Nat.find h
    have ip : 0< i := by
      by_contra! notpos
      have iz : i=0 := by omega
      have lo : k≤ cnt i x := Nat.find_spec h
      rw [iz] at lo
      change k≤0 at lo
      omega
    obtain ⟨t,et⟩ := Nat.exists_eq_succ_of_ne_zero ip.ne'
    have below : cnt t x< k := Nat.lt_of_not_ge (Nat.find_min h (show t< i by omega))
    have top : k≤ cnt (t+1) x := by have a : k≤ cnt i x := Nat.find_spec h;rw [et] at a;exact a
    rw [count_step] at top
    split_ifs at top with e
    · exact ⟨t+1,by rw [rule,e,if_neg (by omega : cnt t x≠0),show cnt t x+1=k by omega]⟩
    · omega

  have multiply_seen {x:ℕ} (often:∀B,∃i≥ B,val i=x) {k:ℕ} (kb:2≤ k) : ∃j,val j=k*x :=
    finite_multiple (counts_grow often k) kb

  have tau_power {p:ℕ} (pp:p.Prime) (k:ℕ) : (p^k).divisors.card=k+1 := by
    simp [Nat.divisors_prime_pow pp]

  have tau_prime {p:ℕ} (pp:p.Prime) : p.divisors.card=2 := by
    simpa using tau_power pp 1

  have padded (m:ℕ) (mp:0< m) : ∃u s:ℕ,0< u ∧ m∣u ∧ u.divisors.card=2^s := by
    let r := primorial m
    let E := 2^m-1
    have epos : 0< E := by have := m.lt_two_pow_self;dsimp [E];omega
    have zero : r≠0 := primorial_ne_zero _
    have md : m∣r^m := (Nat.dvd_pow_self_iff mp.ne' zero).mpr (by
      intro p hp
      obtain ⟨pp,div,_⟩ := Nat.mem_primeFactors.mp hp
      exact Nat.mem_primeFactors.mpr ⟨pp,pp.dvd_primorial_iff.mpr (Nat.le_of_dvd mp div),zero⟩)
    have eplus : E+1=2^m := by dsimp [E];have := Nat.one_le_two_pow (n:=m);omega
    have cnt : (r^E).divisors.card=(2^m)^r.primeFactors.card := by
      rw [Nat.card_divisors (pow_ne_zero _ zero),Nat.primeFactors_pow r epos.ne']
      calc
        _ = ∏p∈r.primeFactors,2^m := by
          apply prod_congr rfl
          intro p hp
          obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp hp
          have one := Nat.factorization_eq_one_of_squarefree (squarefree_primorial m) pp pd
          rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,one,mul_one,eplus]
        _ = _ := by simp
    exact ⟨r^E,m*r.primeFactors.card,Nat.pos_of_ne_zero (pow_ne_zero _ zero),
      md.trans (pow_dvd_pow _ (show m≤ E by dsimp [E];have := m.lt_two_pow_self;omega)),
      cnt.trans (pow_mul ..).symm⟩

  have seen_multiple {x v:ℕ} (_xp:0< x) (often:∀B,∃i≥ B,val i=x) (vp:0< v) (dv:x∣v) :
      ∃i,val i=v := by
    obtain ⟨k,e⟩ := dv
    by_cases k1:k=1
    · obtain ⟨i,_,eqn⟩ := often 0;exact ⟨i,by simpa only [e,k1,mul_one] using eqn⟩
    · have kn:k≠0 := by intro z;rw [e,z,mul_zero] at vp;omega
      simpa only [e,Nat.mul_comm x k] using multiply_seen often (show 2≤ k by omega)

  have image_often {m:ℕ} (inputs:∀B,∃x> B,(∃j,val j=x) ∧ x.divisors.card=m) :
      ∀B,∃j≥ B,val j=m := by
    intro B
    let bound := ∑i∈range B,val i
    obtain ⟨x,lb,seen,num⟩ := inputs bound
    obtain ⟨n,e,after⟩ := first_div _ seen
    have large : B≤ n := by
      by_contra! small
      have := Finset.single_le_sum (f:=val) (fun i _ => Nat.zero_le _) (mem_range.mpr small)
      change val n≤ bound at this
      omega
    exact ⟨n+1,by omega,after.trans num⟩

  have recover_two {m:ℕ} (mp:0< m) (often:∀B,∃i≥ B,val i=m) : ∀B,∃i≥ B,val i=2 := by
    obtain ⟨u,s,up,mu,du⟩ := padded m mp
    have twopow : ∀B,∃i≥ B,val i=2^(s+1) := by
      apply image_often
      intro B
      obtain ⟨q,lb,pq⟩ := Nat.exists_infinite_primes (B+u+1)
      have high : B< u*q := by have := Nat.le_mul_of_pos_left q up;omega
      have cop := pq.coprime_iff_not_dvd.mpr (fun h => (by have := Nat.le_of_dvd up h;omega : False))
      exact ⟨u*q,high,seen_multiple mp often (Nat.mul_pos up pq.pos) (mu.trans (dvd_mul_right ..)),by
        rw [cop.symm.card_divisors_mul,du,tau_prime pq,pow_succ]⟩
    apply image_often
    intro B
    obtain ⟨p,lb,pp⟩ := Nat.exists_infinite_primes (B+s+4)
    have ep : s+1≤ p-1 := by omega
    have power := seen_multiple (by positivity : 0<2^(s+1)) twopow (by positivity : 0<2^(p-1)) (pow_dvd_pow 2 ep)
    obtain ⟨n,_,later⟩ := first_div _ power
    refine ⟨p,by omega,⟨n+1,?_⟩,tau_prime pp⟩
    rw [later,tau_power Nat.prime_two];omega

  have propagate {m:ℕ} (mp:0< m) (often:∀B,∃i≥ B,val i=m) :
      ∀v:ℕ,2≤ v → ∀B,∃i≥ B,val i=v := by
    have twos := recover_two mp often
    have all (v:ℕ) (hv:2≤ v) : ∃i,val i=v := by
      have seen := seen_multiple (by decide : 0<2) twos (by positivity : 0<2^(v-1))
        (dvd_pow_self 2 (by omega : v-1≠0))
      obtain ⟨n,_,after⟩ := first_div _ seen
      exact ⟨n+1,by rw [after,tau_power Nat.prime_two];omega⟩
    intro v hv
    apply image_often
    intro B
    obtain ⟨p,lb,pp⟩ := Nat.exists_infinite_primes (B+2)
    have grow := Nat.le_self_pow (by omega : v-1≠0) p
    exact ⟨p^(v-1),by omega,all _ (by omega),by rw [tau_power pp];omega⟩

  have visits_iff (x:ℕ) :
      (∀B,∃i≥ B,val i=x) ↔ Set.Infinite {n:ℕ | 1≤ n ∧ a n=x} := by
    constructor
    · intro inf
      apply Set.infinite_of_forall_exists_gt
      intro b
      obtain ⟨i,ib,e⟩ := inf b
      exact ⟨i+1,⟨by omega,e⟩,by omega⟩
    · intro h b
      obtain ⟨i,⟨ip,e⟩,ib⟩ := h.exists_gt b
      exact ⟨i-1,by omega,by change a (i-1+1)=x;simpa only [Nat.sub_add_cancel ip] using e⟩

  rintro ⟨m,oft⟩ v hv
  obtain ⟨i,_,e⟩ := oft 0
  exact (visits_iff _).mp (propagate (e ▸ positive _) oft _ hv)

/-- At arbitrarily large bases, a realized visit count offsets the first-visit drop. -/
def H1 : Prop :=
  let pastTerms : ℕ → List ℕ := fun | 0 => [] | n+1 => terms n
  ∀ f : ℕ → ℕ, (∀ n x, (pastTerms n).count x ≤ f x) →
  ∀ B : ℕ, ∃ n x : ℕ, B < x ∧ x < x.divisors.card * ((pastTerms n).count x).factorial

/-- Transfer a realized factorial bound to a strictly smaller base with at least the same score. -/
def H2 : Prop :=
  let pastTerms : ℕ → List ℕ := fun | 0 => [] | n+1 => terms n
  let height (x : ℕ) := max 1 x.log2.log2
  let score (x k : ℕ) := max (height x / 4) (k.log2^2 / height x)
  ∃ B : ℕ, ∀ x k : ℕ, B < x → x < x.divisors.card * k.factorial →
  (∃ n, k ≤ (pastTerms n).count x) → ∃ y l : ℕ, y < x ∧ y < y.divisors.card * l.factorial ∧
    (∃ n, l ≤ (pastTerms n).count y) ∧ score x k ≤ score y l

theorem main : H1 → H2 → OMA.R_oeis_a355476_R1.H1 := by
  intro seed step
  let pastTerms : ℕ → List ℕ := fun | 0 => [] | n+1 => terms n
  let height (x : ℕ) := max 1 x.log2.log2
  let score (x k : ℕ) := max (height x / 4) (k.log2^2 / height x)
  apply propagate_recurrence
  by_contra! stop
  choose last ended using stop
  have count_le (n x : ℕ) : (pastTerms n).count x ≤ last x := by
    induction n with
    | zero => simp [pastTerms]
    | succ n ih =>
      have step' : pastTerms (n+1) = a (n+1) :: pastTerms n := by cases n <;> rfl
      by_cases h : n < last x
      · have len : ∀ t, (pastTerms t).length = t := by
          intro t
          induction t with
          | zero => rfl
          | succ t ih =>
            have e : pastTerms (t+1) = a (t+1) :: pastTerms t := by cases t <;> rfl
            simp [e, ih]
        calc
          (pastTerms (n+1)).count x ≤ (pastTerms (n+1)).length := List.count_le_length ..
          _ = n+1 := len (n+1)
          _ ≤ last x := h
      · simpa [step', ended x n (by omega)] using ih
  obtain ⟨B,down⟩ := step
  let cap := ∑ i ∈ range (B+1), (height i + (last i)^2)
  have bound (x : ℕ) : ∀ k, x < x.divisors.card * k.factorial →
      (∃ n, k ≤ (pastTerms n).count x) → score x k ≤ cap := by
    induction x using Nat.strong_induction_on with
    | h x ih =>
      intro k good seen
      by_cases small : x ≤ B
      · obtain ⟨n,hk⟩ := seen
        have kl : k ≤ last x := hk.trans (count_le n x)
        have sq : k.log2^2 ≤ (last x)^2 := Nat.pow_le_pow_left ((Nat.log2_le_self k).trans kl) 2
        apply le_trans _ (Finset.single_le_sum (f := fun i => height i + (last i)^2)
          (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le small)))
        unfold score
        exact max_le (by have := Nat.div_le_self (height x) 4; omega)
          (by have := Nat.div_le_self (k.log2^2) (height x); omega)
      · obtain ⟨y,l,hy,hg,hs,hscore⟩ := down x k (by omega) good seen
        exact hscore.trans (ih y hy l hg hs)
  obtain ⟨n,x,hx,good⟩ := seed last count_le (2^(2^(4*(cap+1))))
  have lg {u v : ℕ} (h : u ≤ v) : u.log2 ≤ v.log2 := by
    simpa only [Nat.log2_eq_log_two] using (Nat.log_mono_right (b:=2) h)
  have big := lg (lg hx.le)
  simp only [Nat.log2_two_pow] at big
  have hs := bound x ((pastTerms n).count x) good ⟨n,le_rfl⟩
  have hh := le_max_right 1 x.log2.log2
  have bottom := le_max_left (height x / 4) (((pastTerms n).count x).log2^2 / height x)
  change height x / 4 ≤ score x ((pastTerms n).count x) at bottom
  change x.log2.log2 ≤ height x at hh
  omega

end OMA.R_oeis_a355476_R1_H1_R1

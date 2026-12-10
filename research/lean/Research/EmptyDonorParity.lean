import Research.FermatBinarySimpleChains

namespace FibonacciPairReservations.MaxPairFamily

open FibonacciQuarticDirections FibonacciResidueRecipients

variable {n x y l : ℕ} {I J S : Finset ℕ} (C : MaxPairFamily n x y I J S)
include C

private theorem pair_positive (covers : CoversReducedIndices I J)
    (empty : negativeIndexPrimes (J.lcm id)=∅) {b : ℕ} (mem : b∈pairPool I) : b%3=1 := by
  have indices := (C.empty_negative_pair_residues covers empty).1
  rcases Finset.mem_union.mp mem with left|right
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp left
    have := (indices i hi).1
    rw [fibonacci_mod_three,show i%8=7 by omega]; decide
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp right
    have := (indices i hi).2.1
    rw [fibonacci_mod_three,show (i+2)%8=1 by omega]; decide

/-- With no negative Fibonacci index, the only prime divisors of twice the
candidate congruent to two modulo three are 2, 5 and the exceptional base. -/
theorem empty_negative_support (covers : CoversReducedIndices I J)
    (empty : negativeIndexPrimes (J.lcm id)=∅) (active : l∈activeIndexPrimes (J.lcm id))
    (large : 63472<l) (four : 4≤(J.lcm id).factorization l) {p : ℕ}
    (hp : p.Prime) (div : p∣2*n) (neg : p%3=2) : p=2 ∨ p=5 ∨ p=l := by
  by_cases t : p=2
  · exact Or.inl t
  by_cases f : p=5
  · exact Or.inr (Or.inl f)
  right; right
  have pn := (hp.dvd_mul.mp div).resolve_left (fun h => t ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  have mem := Nat.mem_primeFactors.mpr ⟨hp,pn,C.positive.ne'⟩
  have pos := hp.factorization_pos_of_dvd C.positive.ne' pn
  have even : Even (n.factorization p) := by
    by_contra le
    have d : p+1∣p^(n.factorization p)+1 := by
      simpa only [one_pow] using (Nat.not_even_iff_odd.mp le).nat_add_dvd_pow_add_pow p 1
    have five : 5∈n.primeFactors := Nat.mem_primeFactors.mpr
      ⟨by decide,Nat.dvd_of_factorization_pos (by rw [C.five]; decide),C.positive.ne'⟩
    exact f (simple_row_unique C.positive (by decide : Nat.Prime 3) (by decide) C.three C.balance mem five
      ((by omega : 3∣p+1).trans d) (by rw [C.five]; decide))
  have repeated := C.repeated p hp (lt_of_le_of_ne hp.two_le (Ne.symm t)) (by obtain ⟨k,hk⟩ := even; omega)
  have dx := C.donorX.residue
  have dy := C.donorY.residue
  have out : p∉pairPool I := fun h => by have := C.pair_positive covers empty h; omega
  have rest : p∈S \ insert x (insert y (pairPool I)) := Finset.mem_sdiff.mpr
    ⟨repeated,by simp [show p≠x by omega,show p≠y by omega,out]⟩
  simpa only [C.unique_unreserved active large four,Finset.mem_singleton] using rest

omit C in
/-- If all prime factors have residue one modulo three except for two given primes,
the parity of their valuations determines the residue of the integer. -/
theorem nat_mod_three_of_factor_support {m l : ℕ} (nonzero : m≠0) (neg : l%3=2) (ltwo : l≠2)
    (factors : ∀ p∈m.primeFactors, p=2 ∨ p=l ∨ p%3=1) :
    (m : ZMod 3) = (-1)^(m.factorization 2 + m.factorization l) := by
  classical
  let F := fun p : ℕ => (p : ZMod 3)^(m.factorization p)
  let T := insert 2 (insert l m.primeFactors)
  have prod : (m : ZMod 3)=∏ p∈T,F p := calc
    _ = ∏ p∈m.primeFactors,F p := by
      dsimp [F]
      exact_mod_cast (congrArg (Nat.castRingHom (ZMod 3)) (Nat.prod_primeFactors_pow_factorization nonzero))
    _ = _ := Finset.prod_subset (fun p hp => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp))
      (fun p _ absent => by
        have zero : m.factorization p=0 := by
          by_contra! h
          exact absent ((Finsupp.mem_support_iff).mpr (by omega))
        simp [F,zero])
  have sub : ({2,l} : Finset ℕ)⊆T := Finset.insert_subset (Finset.mem_insert_self ..) (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self ..)))
  have cut : ∏ p∈({2,l}:Finset ℕ),F p = ∏ p∈T,F p := by
    apply Finset.prod_subset sub
    intro p hp absent
    have a : p≠2 ∧ p≠l := by simpa using absent
    have h : p∈m.primeFactors := by simpa [T,a.1,a.2] using hp
    have res := ((factors p h).resolve_left a.1).resolve_left a.2
    have one : (p:ZMod 3)=1 := by rw [←ZMod.natCast_mod p 3,res,Nat.cast_one]
    simp [F,one]
  rw [prod,←cut,Finset.prod_insert (by simpa using ltwo.symm),Finset.prod_singleton,pow_add]
  have lneg : (l:ZMod 3) = -1 := by rw [←ZMod.natCast_mod l 3,neg]; decide
  simp [F,lneg,show (2:ZMod 3) = -1 by decide]

/-- For every divisor coprime to fifteen, its residue character is exactly
the parity of the multiplicities at 2 and the exceptional prime. -/
theorem empty_divisor_character (covers : CoversReducedIndices I J)
    (empty : negativeIndexPrimes (J.lcm id)=∅) (active : l∈activeIndexPrimes (J.lcm id))
    (large : 63472<l) (four : 4≤(J.lcm id).factorization l) (neg : l%3=2)
    {d : ℕ} (div : d∣2*n) (n3 : ¬3∣d) (n5 : ¬5∣d) :
    (d : ZMod 3) = (-1)^(d.factorization 2 + d.factorization l) := by
  apply nat_mod_three_of_factor_support (by intro h; exact n3 (h ▸ dvd_zero _)) neg (by omega)
  intro p mem
  have pp := Nat.prime_of_mem_primeFactors mem
  have pd := Nat.dvd_of_mem_primeFactors mem
  have not0 : p%3≠0 := fun h => n3 ((Nat.dvd_of_mod_eq_zero h).trans pd)
  by_cases z : p%3=2
  · rcases C.empty_negative_support covers empty active large four pp (pd.trans div) z with h|h|h
    · exact Or.inl h
    · exact False.elim (n5 (h ▸ pd))
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (by omega))


omit C in
private theorem odd_quotient {b e : ℕ} (base : Odd b) (exp : Odd e) :
    ∃ t : ℕ, Odd t ∧ b^e+1=(b+1)*t := by
  obtain ⟨k,rfl⟩ := exp
  induction k with
  | zero => exact ⟨1,by decide,by simp⟩
  | succ k ih =>
    obtain ⟨t,odd,id⟩ := ih
    obtain ⟨d,hd⟩ := base
    refine ⟨b^(2*k+1)*(2*d)+t,?_,?_⟩
    · exact (show Even (b^(2*k+1)*(2*d)) by exact (even_two_mul d).mul_left _).add_odd odd
    · rw [show 2*(k+1)+1=(2*k+1)+2 by omega,pow_add]
      have h : (b+1)*(b^(2*k+1)*(2*d))=b^(2*k+1)*(b^2-1) := by
        have eq : b^2-1=(b+1)*(2*d) := by rw [hd]; rw [show (2*d+1)^2=(2*d+1+1)*(2*d)+1 by ring]; omega
        rw [eq]; ring
      rw [Nat.mul_add,h,←id,Nat.mul_sub, Nat.mul_one]
      have bound : b^(2*k+1) ≤ b^(2*k+1)*b^2 := Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
      omega

omit C in
private theorem cast_one {b : ℕ} (mod : b%3=1) : (b:ZMod 3)=1 := by
  rw [←ZMod.natCast_mod b 3,mod,Nat.cast_one]

private theorem no_extra_five {b : ℕ} (mem : b∈n.primeFactors) (diff : b≠19) :
    ¬5∣b^(n.factorization b)+1 := by
  intro d
  have hm : 19∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide,Nat.dvd_of_factorization_pos (by rw [C.nineteen]; decide),C.positive.ne'⟩
  exact diff (simple_row_unique C.positive (by decide : Nat.Prime 5) (by decide) C.five C.balance
    mem hm d (by rw [C.nineteen]; decide))

/-- An odd corrective payment to the exceptional prime must be made by a
simple prime, at least 4ℓ−1, outside the Fibonacci divisors of the index family. -/
theorem empty_odd_payer {b : ℕ} (covers : CoversReducedIndices I J)
    (empty : negativeIndexPrimes (J.lcm id)=∅) (active : l∈activeIndexPrimes (J.lcm id))
    (large : 63472<l) (four : 4≤(J.lcm id).factorization l) (neg : l%3=2)
    (mem : b∈n.primeFactors) (notTwo : b≠2) (notL : b≠l)
    (paid : Odd ((b^(n.factorization b)+1).factorization l)) :
    n.factorization b=1 ∧ b%4=3 ∧ Odd ((b+1).factorization l) ∧
      Even ((b+1).factorization 2) ∧ 4*l∣b+1 ∧ 4*l≤b+1 ∧ ∀ u∈J, ¬b∣u.fib := by
  let e := n.factorization b
  let R := b^e+1
  have bp := Nat.prime_of_mem_primeFactors mem
  have bo := bp.odd_of_ne_two notTwo
  have row : R∣2*n := C.balance ▸ Finset.dvd_prod_of_mem (fun z => z^(n.factorization z)+1) mem
  have impossible (eq : R<l) : False := by
    change Odd (R.factorization l) at paid
    rw [Nat.factorization_eq_zero_of_lt eq] at paid; simp at paid
  have n3b : b≠3 := by rintro rfl; exact impossible (by dsimp [R,e]; rw [C.three]; omega)
  have n5b : b≠5 := by rintro rfl; exact impossible (by dsimp [R,e]; rw [C.five]; omega)
  have n19b : b≠19 := by rintro rfl; exact impossible (by dsimp [R,e]; rw [C.nineteen]; omega)
  have bpos : b%3=1 := by
    have n0 : b%3≠0 := fun h => n3b ((Nat.prime_dvd_prime_iff_eq Nat.prime_three bp).mp (Nat.dvd_of_mod_eq_zero h)).symm
    have n2 : b%3≠2 := fun h => by
      rcases C.empty_negative_support covers empty active large four bp
        ((Nat.dvd_of_mem_primeFactors mem).trans (dvd_mul_left n 2)) h with h|h|h <;> contradiction
    omega
  have rchar : (R:ZMod 3) = -1 := by
    dsimp [R]; push_cast; rw [cast_one bpos,one_pow]; decide
  have n3 : ¬3∣R := by
    intro d
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr d] at rchar
    exact (by decide : (0:ZMod 3)≠ -1) rchar
  have n5 := C.no_extra_five mem n19b
  have ch := C.empty_divisor_character covers empty active large four neg row n3 n5
  have par := (neg_one_pow_eq_neg_one_iff_odd (by decide : (-1:ZMod 3)≠1)).mp (ch.symm.trans rchar)
  have even : Even (R.factorization 2) := by
    change Odd (R.factorization l) at paid
    rw [Nat.even_iff]
    rw [Nat.odd_iff] at paid par
    omega
  have re : 2∣R := by
    exact even_iff_two_dvd.mp (bo.pow.add_odd (by decide : Odd 1))
  have v := Nat.prime_two.factorization_pos_of_dvd (by dsimp [R]; positivity) re
  have fourR : 4∣R := (Nat.prime_two.pow_dvd_iff_le_factorization (by dsimp [R]; positivity)).mpr
    (by obtain ⟨k,hk⟩ := even; omega : 2≤R.factorization 2)
  have mod4 : ((b:ZMod 4)^e+1)=0 := by exact_mod_cast (ZMod.natCast_eq_zero_iff R 4).mpr fourR
  have b4 : b%4=3 := by
    by_contra bad
    have p : b%4=1 := by have := Nat.odd_iff.mp bo; omega
    have eq : (b:ZMod 4)=1 := by rw [←ZMod.natCast_mod b 4,p,Nat.cast_one]
    rw [eq,one_pow] at mod4
    exact (by decide : (1+1:ZMod 4)≠0) mod4
  have odde : Odd e := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨k,hk⟩
    have eq : (b:ZMod 4) = -1 := by rw [←ZMod.natCast_mod b 4,b4]; decide
    rw [eq,show e=2*k by omega,pow_mul,neg_one_sq,one_pow] at mod4
    exact (by decide : (1+1:ZMod 4)≠0) mod4
  obtain ⟨t,ot,eq⟩ := odd_quotient bo odde
  change R=(b+1)*t at eq
  have dt : t∣R := eq ▸ dvd_mul_left t (b+1)
  have tch := C.empty_divisor_character covers empty active large four neg (dt.trans row)
    (fun h => n3 (h.trans dt)) (fun h => n5 (h.trans dt))
  have tc : (t:ZMod 3)=1 := by
    have c := congrArg (Nat.castRingHom (ZMod 3)) eq
    change (R:ZMod 3)=(((b+1)*t:ℕ):ZMod 3) at c
    push_cast at c
    rw [rchar,cast_one bpos,show (1+1:ZMod 3) = -1 by decide] at c
    linear_combination c
  rw [Nat.factorization_eq_zero_of_not_dvd ot.not_two_dvd_nat,zero_add,tc] at tch
  have te := (neg_one_pow_eq_one_iff_even (by decide : (-1:ZMod 3)≠1)).mp tch.symm
  have added : R.factorization l=(b+1).factorization l + t.factorization l := by
    rw [eq,Nat.factorization_mul (by omega) ot.pos.ne',Finsupp.add_apply]
  have lo : Odd ((b+1).factorization l) := by
    change Odd (R.factorization l) at paid
    rw [Nat.odd_iff] at paid ⊢
    rw [Nat.even_iff] at te
    omega
  have lp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp active).1
  have ldiv := Nat.dvd_of_factorization_pos (p:=l) (n:=b+1) (by have := Nat.odd_iff.mp lo; omega)
  have cop : l.Coprime 4 := lp.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd (by decide : 0<4) d; omega)
  have d4 : 4*l∣b+1 := cop.symm.mul_dvd_of_dvd_of_dvd (by omega) ldiv
  have bound := Nat.le_of_dvd (by omega : 0<b+1) d4
  have fresh : ∀ u∈J, ¬ b∣u.fib := fun u hu dv => by
    have := C.squares b bp (by have := bp.two_le; omega) ⟨u,hu,dv⟩
    omega
  have simple : e=1 := by
    have pos := bp.factorization_pos_of_dvd C.positive.ne' (Nat.dvd_of_mem_primeFactors mem)
    by_contra bad
    have twoe : 2≤e := by change 0<e at pos; omega
    have repeated := C.repeated b bp (by have := bp.two_le; omega) twoe
    have out : b∉pairPool I := fun h => by have := C.exactTwo b h; change e=2 at this; rw [this] at odde; exact (by decide : ¬Odd 2) odde
    have bx := C.donorX.high
    have bY := C.donorY.high
    have inside : b∈S \ insert x (insert y (pairPool I)) := Finset.mem_sdiff.mpr
      ⟨repeated,by simp [show b≠x by omega,show b≠y by omega,out]⟩
    exact notL (by simpa only [C.unique_unreserved active large four,Finset.mem_singleton] using inside)
  have Rb : R=b+1 := by simp [R,simple]
  exact ⟨simple,b4,lo,Rb ▸ even,d4,bound,fresh⟩

/-- At least one corrective payer has the properties above and is not a
divisor of the binary row. -/
theorem empty_exists_exterior_payer (covers : CoversReducedIndices I J)
    (empty : negativeIndexPrimes (J.lcm id)=∅) (two : 2∈n.primeFactors)
    (sixteen : 16∣n.factorization 2) (binary : BinaryWitness S (n.factorization 2))
    (active : l∈activeIndexPrimes (J.lcm id)) (large : 63472<l) (four : 4≤(J.lcm id).factorization l) :
    ∃ b∈n.primeFactors, n.factorization b=1 ∧ b%4=3 ∧ 4*l∣b+1 ∧
      Even ((b+1).factorization 2) ∧ Odd ((b+1).factorization l) ∧
      (¬b∣2^(n.factorization 2)+1) ∧ ∀ u∈J, ¬b∣u.fib := by
  obtain ⟨b,mem,notTwo,notL,odd⟩ := (C.actual_binary_parity two sixteen binary active large four).2
  have neg := (C.actual_binary_exception sixteen binary active large four).2.2.2.1
  obtain ⟨e,m,pay,even,div,_,off⟩ := C.empty_odd_payer covers empty active large four neg mem notTwo notL odd
  refine ⟨b,mem,e,m,div,even,pay,?_,off⟩
  intro dv
  have prime := Nat.prime_of_mem_primeFactors mem
  have := FermatRowRecipients.sixty_four_dvd prime (by have := prime.two_le; omega) sixteen dv
  omega

/-- All Fibonacci divisors in the covered family make an even payment to the
exceptional prime. In particular an odd required lower bound on such a simple
row's valuation rounds up by one. -/
theorem empty_fibonacci_payer_even (covers : CoversReducedIndices I J)
    (empty : negativeIndexPrimes (J.lcm id)=∅) (active : l∈activeIndexPrimes (J.lcm id))
    (large : 63472<l) (four : 4≤(J.lcm id).factorization l) (neg : l%3=2)
    {b u : ℕ} (bp : b.Prime) (big : 2<b) (hu : u∈J) (bd : b∣u.fib) :
    Even ((b^(n.factorization b)+1).factorization l) := by
  have mem := C.rows b bp ⟨u,hu,bd⟩
  by_cases eq : b=l
  · subst b
    have ep := bp.factorization_pos_of_dvd C.positive.ne' (Nat.dvd_of_mem_primeFactors mem)
    have no : ¬l∣l^(n.factorization l)+1 := by
      intro h
      have d := dvd_pow_self l ep.ne'
      have := (Nat.dvd_add_right d).mp h
      exact bp.not_dvd_one this
    simp [Nat.factorization_eq_zero_of_not_dvd no]
  · by_contra odd
    have h := C.empty_odd_payer covers empty active large four neg mem (by omega) eq (Nat.not_even_iff_odd.mp odd)
    have := C.squares b bp big ⟨u,hu,bd⟩
    omega

end FibonacciPairReservations.MaxPairFamily

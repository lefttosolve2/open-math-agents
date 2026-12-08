import OMAReductions.R_CarmichaelTotient_charmichaelTotient_R2

-- Reduction CarmichaelTotient.charmichaelTotient.R2.H1.R1 of step CarmichaelTotient.charmichaelTotient.R2.H1
-- Credit: @ordinarybob

/-!
# Exact finite certificates for the 3-adic valuation two case

Every candidate certificate is a positive integer and a subset of its prime
divisors. The lift and closure conditions are finite searches in each row.
The local condition at 13 always passes the forced valuations. Its only
relevant mixed preimage under the exhibited flags is 36.
-/
namespace OMA.R_CarmichaelTotient_charmichaelTotient_R2_H1_R1
open Finset Nat

private def piece (T : Finset ℕ) (c r : ℕ) :=
  if r∈T then r^c.factorization r else r^(c.factorization r-1)*(r-1)
private def mixed (T : Finset ℕ) (c : ℕ) := ∏ r∈c.primeFactors,piece T c r

private def pool (a : ℕ) := a.primeFactors ∪ (a.divisors.image (·+1)).filter Nat.Prime
private def ceiling (a : ℕ) := a*∏ r∈pool a,r

private theorem in_pool {a c : ℕ} (az : a≠0) (T : Finset ℕ) (eq : mixed T c=a) :
    c.primeFactors⊆pool a := by
  intro r hr
  have pr := Nat.prime_of_mem_primeFactors hr
  have powpos : 0 < c.factorization r := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (show r∈c.factorization.support from hr))
  have fac : piece T c r∣a := eq ▸ dvd_prod_of_mem (piece T c) hr
  by_cases rt : r∈T
  · have dv : r∣a := (dvd_pow_self _ (by omega : c.factorization r ≠ 0)).trans (by simpa [piece,rt] using fac)
    exact mem_union_left _ (Nat.mem_primeFactors.mpr ⟨pr,dv,az⟩)
  · have dv : r-1∣a := (dvd_mul_left (r-1) (r^(c.factorization r-1))).trans (by simpa [piece,rt] using fac)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_image.mpr ⟨r-1,Nat.mem_divisors.mpr ⟨dv,az⟩,by
      have := pr.two_le;omega⟩,pr⟩)

/-- Every possible mixed preimage divides one explicit integer determined
by the target, independently of which primes were marked. -/
theorem bounded_preimage {a c : ℕ} (az : a≠0) (cp : 0 < c) (T : Finset ℕ) (eq : mixed T c=a) :
    c∣ceiling a := by
  have sub := in_pool az T eq
  have full : (∏ r∈c.primeFactors,r^c.factorization r)=c := Nat.prod_factorization_pow_eq_self cp.ne'
  have small : c ∣ a*∏ r∈c.primeFactors,r := by
    rw [←eq]
    change c ∣ (∏ r∈c.primeFactors,piece T c r)*∏ r∈c.primeFactors,r
    rw [←Finset.prod_mul_distrib]
    conv_lhs => rw [←full]
    apply Finset.prod_dvd_prod_of_dvd
    intro r hr
    by_cases inT : r∈T
    · simp [piece,inT]
    · have pos : 0<c.factorization r := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (show r∈c.factorization.support from hr))
      obtain ⟨e,he⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c.factorization r≠0)
      simp only [piece,if_neg inT,he,Nat.succ_sub_one,pow_succ]
      exact ⟨r-1,by ring⟩
  exact small.trans (Nat.mul_dvd_mul_left a (Finset.prod_dvd_prod_of_subset _ _ (fun r : ℕ => r) sub))

private def differs (T : Finset ℕ) (v : ℕ→ℕ) (c q : ℕ) :=
  (q∈T ∧ v q ≤ c.factorization q) ∨ (q∉T ∧ c.factorization q≠v q)
private def exclusion (v : ℕ→ℕ) (p : ℕ) : Prop :=
  ¬∀ T : Finset ℕ, ∃ c : ℕ, 0 < c ∧ mixed T c=p-1 ∧
    ∃ q : ℕ, q.Prime ∧ q≠p ∧ differs T v c q

private def localBlock (v : ℕ→ℕ) (p : ℕ) : Prop :=
  ∃ U ∈ (pool (p-1)).powerset, ∀ c∈(ceiling (p-1)).divisors, mixed U c=p-1 →
    ∀ q∈pool (p-1), q.Prime → q≠p → ¬differs U v c q

private theorem mixed_agrees {U T : Finset ℕ} {c : ℕ} (h : ∀ r∈c.primeFactors, r∈U ↔ r∈T) :
    mixed U c=mixed T c := by
  apply prod_congr rfl
  intro r hr
  simp only [piece,h r hr]

/-- The p=2 exclusion alone forces finite prime support of the valuation. -/
theorem support_of_two (v : ℕ→ℕ) (h : exclusion v 2) :
    ∃ F : Finset ℕ, ∀ q, q.Prime → (q∈F ↔ 0 < v q) := by
  classical
  unfold exclusion at h
  push Not at h
  obtain ⟨T,ht⟩ := h
  refine ⟨(insert 2 T).filter (fun q => 0 < v q),?_⟩
  intro q pr
  constructor
  · exact fun m => (mem_filter.mp m).2
  · intro vq
    by_cases q2 : q=2
    · exact mem_filter.mpr ⟨q2 ▸ mem_insert_self _ _,vq⟩
    by_contra nm
    have out : q∉T := fun qt => nm (mem_filter.mpr ⟨mem_insert_of_mem qt,vq⟩)
    have blocked := ht 1 (by decide) (by simp [mixed]) q pr q2
    exact blocked (Or.inr ⟨out,by simpa using (Nat.ne_of_gt vq).symm⟩)

/-- The lift exclusion is a finite Boolean search once the finite support
is known. Prime flags outside the candidate pool have a canonical choice. -/
theorem local_equiv {F : Finset ℕ} {v : ℕ→ℕ} (support : ∀ q, q.Prime → (q∈F ↔ 0 < v q))
    {p : ℕ} (pr : p.Prime) : exclusion v p ↔ localBlock v p := by
  classical
  let W := pool (p-1)
  have az : p-1≠0 := by have := pr.two_le;omega
  have cz : ceiling (p-1)≠0 := by
    unfold ceiling
    apply Nat.mul_ne_zero az
    apply Finset.prod_ne_zero_iff.mpr
    intro r hr
    rcases mem_union.mp hr with h|h
    · exact (Nat.prime_of_mem_primeFactors h).ne_zero
    · exact (mem_filter.mp h).2.ne_zero
  constructor
  · intro h
    unfold exclusion at h
    push Not at h
    obtain ⟨T,ht⟩ := h
    let U := T∩W
    have eqU (r : ℕ) (rW : r∈W) : r∈U ↔ r∈T := by simp [U,rW]
    refine ⟨U,mem_powerset.mpr inter_subset_right,?_⟩
    intro c hc eq q qW qp qne
    have sub := in_pool az U eq
    have e := mixed_agrees (fun r hr => eqU r (sub hr))
    have cpos := Nat.pos_of_mem_divisors hc
    have blocked := ht c cpos (e.symm.trans eq) q qp qne
    simpa only [differs,eqU q qW] using blocked
  · rintro ⟨U,hU,stop⟩
    let T := U∪(F \ W)
    have subU : U⊆W := mem_powerset.mp hU
    have agrees (r : ℕ) (rW : r∈W) : r∈T ↔ r∈U := by simp [T,rW]
    intro all
    obtain ⟨c,cp,eq,q,qp,qne,bad⟩ := all T
    have sub := in_pool az T eq
    have e := mixed_agrees (fun r hr => agrees r (sub hr))
    have cd := bounded_preimage az cp T eq
    have member := Nat.mem_divisors.mpr ⟨cd,cz⟩
    by_cases qW : q∈W
    · have block := stop c member (e.symm.trans eq) q qW qp qne
      exact block (by simpa only [differs,agrees q qW] using bad)
    · have q0 : c.factorization q=0 := by
        have hn : q∉c.primeFactors := fun h => qW (sub h)
        exact Finsupp.notMem_support_iff.mp (show q∉c.factorization.support from hn)
      have nu : q∉U := fun h => qW (subU h)
      have flag : q∈T ↔ 0<v q := by simp [T,nu,qW,support q qp]
      rcases bad with ⟨tq,lo⟩|⟨tq,ne⟩
      · have := flag.mp tq;omega
      · have := mt flag.mpr tq;omega

private def rhs (S U : Finset ℕ) (v a : ℕ→ℕ) : ℕ :=
  (∏ p∈U,p^(v p-1)*(p-1))*∏ r∈S\U,r^a r
private def weight (Q : Finset ℕ) := ∏ q∈Q,(q-1)
private def candidates (R : ℕ) (S : Finset ℕ) := ((R.divisors.image (·+1)).filter Nat.Prime)\S
private def liftExp {D : Finset ℕ} {v : ℕ→ℕ} (e : (r : ↥D) → Fin (v r)) (r : ℕ) :=
  if h : r∈D then (e ⟨r,h⟩).val else 0

private def closure (S : Finset ℕ) (v : ℕ→ℕ) : Prop :=
  ∀ (U Q : Finset ℕ) (a : ℕ→ℕ) (f : ℕ), U⊆S →
    (∀ p∈U, ∀ r : ℕ,r.Prime → r∣p-1 → r∈S) →
    (∀ r∈S\U,a r<v r) → (∀ r : ℕ,r.Prime → r∣f → r∈S\U) →
    Q.Nonempty → (∀ q∈Q,q.Prime) → f*weight Q=rhs S U v a → ∃q∈Q,q∈S

private def finiteClosure (S : Finset ℕ) (v : ℕ→ℕ) : Prop :=
  ∀ U∈S.powerset, (∀ p∈U,(p-1).primeFactors⊆S) →
    ∀ e : (r : ↥(S\U))→Fin (v r),
      let R := rhs S U v (liftExp e)
      ¬ ∃ Q∈(candidates R S).powerset, Q.Nonempty ∧ weight Q∣R ∧
        (R/weight Q).primeFactors⊆S\U

private theorem rhs_pos {S U : Finset ℕ} (pr : ∀ r∈S,Nat.Prime r) (us : U⊆S)
    (v a : ℕ→ℕ) : 0<rhs S U v a := by
  apply Nat.mul_pos
  · exact Finset.prod_pos fun p hp => Nat.mul_pos (pow_pos (pr p (us hp)).pos _)
      (Nat.sub_pos_of_lt (pr p (us hp)).one_lt)
  · exact Finset.prod_pos fun r hr => pow_pos (pr r (mem_sdiff.mp hr).1).pos _

/-- For a fixed row of exponents the multiplier is determined and every
outside prime in a violating set is one greater than a divisor of that row. -/
theorem closure_equiv {S : Finset ℕ} {v : ℕ→ℕ} (pr : ∀ r∈S,Nat.Prime r) :
    closure S v ↔ finiteClosure S v := by
  classical
  constructor
  · intro cl U hU hsup e
    let R := rhs S U v (liftExp e)
    change ¬ ∃ Q∈(candidates R S).powerset, Q.Nonempty ∧ weight Q∣R ∧ (R/weight Q).primeFactors⊆S\U
    rintro ⟨Q,hQ,ne,dv,sup⟩
    have us := mem_powerset.mp hU
    have rp : 0<R := rhs_pos pr us v _
    have qs := mem_powerset.mp hQ
    have qp (q : ℕ) (m : q∈Q) : q.Prime := (mem_filter.mp (mem_sdiff.mp (qs m)).1).2
    have wp : 0<weight Q := Finset.prod_pos fun q m => Nat.sub_pos_of_lt (qp q m).one_lt
    have fp : 0<R/weight Q := Nat.div_pos (Nat.le_of_dvd rp dv) wp
    obtain ⟨q,hq,ins⟩ := cl U Q (liftExp e) (R/weight Q) us
      (fun p m r rr d => hsup p m (Nat.mem_primeFactors.mpr ⟨rr,d,by have := (pr p (us m)).two_le;omega⟩))
      (fun r hr => by simp [liftExp,hr])
      (fun r rr d => sup (Nat.mem_primeFactors.mpr ⟨rr,d,fp.ne'⟩)) ne qp (Nat.div_mul_cancel dv)
    exact (mem_sdiff.mp (qs hq)).2 ins
  · intro fin U Q a f us pred ex cancell ne qp eq
    by_contra h
    have outside (q : ℕ) (hq : q∈Q) : q∉S := fun hs => h ⟨q,hq,hs⟩
    let e (r : ↥(S\U)) : Fin (v r) := ⟨a r,ex r r.2⟩
    let R := rhs S U v (liftExp e)
    have same : R=rhs S U v a := by
      unfold R rhs
      congr 1
      apply prod_congr rfl
      intro r hr
      simp [liftExp,e,hr]
    have eq' : f*weight Q=R := eq.trans same.symm
    have rp : 0<R := rhs_pos pr us v _
    have wp : 0<weight Q := Finset.prod_pos fun q m => Nat.sub_pos_of_lt (qp q m).one_lt
    have fq : R/weight Q=f := by rw [←eq',Nat.mul_div_cancel _ wp]
    have dz : weight Q∣R := by rw [←eq'];exact dvd_mul_left _ _
    apply fin U (mem_powerset.mpr us) (fun p hp r hr => pred p hp r
      (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr)) e
    refine ⟨Q,mem_powerset.mpr ?_,ne,dz,?_⟩
    · intro q hq
      have d : q-1∣R := (dvd_prod_of_mem (fun r : ℕ => r-1) hq).trans dz
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_image.mpr ⟨q-1,Nat.mem_divisors.mpr ⟨d,rp.ne'⟩,
        by have := (qp q hq).two_le;omega⟩,qp q hq⟩,outside q hq⟩
    · change (R/weight Q).primeFactors⊆S\U
      rw [fq]
      exact fun r m => cancell r (Nat.prime_of_mem_primeFactors m) (Nat.dvd_of_mem_primeFactors m)

/-- A uniform quadratic bound for the same preimages, independently of the
number of prime factors of the target. Only the prime two costs a factor. -/
theorem quadratic_preimage (T : Finset ℕ) {c : ℕ} (cp : 0<c) : c ≤ 2*(mixed T c)^2 := by
  classical
  let D := c.primeFactors
  have single (r : ℕ) (hr : r∈D) :
      r^c.factorization r ≤ (piece T c r)^2*(if r=2 then 2 else 1) := by
    have pr := Nat.prime_of_mem_primeFactors hr
    have ep : c.factorization r≠0 := Finsupp.mem_support_iff.mp (show r∈c.factorization.support from hr)
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero ep
    by_cases rt : r∈T
    · simp only [piece,if_pos rt,pow_two]
      have pos := pow_pos pr.pos (c.factorization r)
      have ss : r^c.factorization r ≤ r^c.factorization r * r^c.factorization r := Nat.le_mul_of_pos_right _ pos
      exact ss.trans (Nat.le_mul_of_pos_right _ (by split <;> decide))
    · simp only [piece,if_neg rt,hk,Nat.succ_sub_one,pow_succ r k]
      have pos := pow_pos pr.pos k
      by_cases two : r=2
      · subst r
        simp only [Nat.reduceSub,mul_one,if_true,pow_two]
        exact Nat.mul_le_mul_right 2 (Nat.le_mul_of_pos_right _ pos)
      · have rz : 3≤r := by have := pr.two_le;omega
        have sq : r ≤ (r-1)^2 := by
          have hh : r-1+1=r := by omega
          have hh' := Nat.mul_le_mul_left (r-1) (show 2≤r-1 by omega)
          rw [pow_two]
          omega
        simp only [if_neg two,mul_one,mul_pow]
        calc r^k*r ≤ r^k*(r-1)^2 := Nat.mul_le_mul_left _ sq
             _ ≤ (r^k)^2*(r-1)^2 := Nat.mul_le_mul_right _ (by rw [pow_two];exact Nat.le_mul_of_pos_right _ pos)
  have extra : (∏ r∈D,(if r=2 then 2 else (1:ℕ))) ≤ 2 := by
    rw [Finset.prod_ite_eq'];split <;> decide
  have full : (∏ r∈D,r^c.factorization r)=c := Nat.prod_factorization_pow_eq_self cp.ne'
  calc c = (∏ r∈D,r^c.factorization r) := full.symm
       _ ≤ ∏ r∈D,((piece T c r)^2*(if r=2 then 2 else 1)) :=
         Finset.prod_le_prod' single
       _ = (mixed T c)^2*(∏ r∈D,(if r=2 then 2 else 1)) := by rw [prod_mul_distrib,prod_pow];rfl
       _ ≤ 2*(mixed T c)^2 := by rw [mul_comm 2];exact Nat.mul_le_mul_left _ extra

/-- A cheap sufficient local test. Flagging the whole candidate pool
makes the only possible mixed preimage equal to the target itself. -/
theorem all_marked {p : ℕ} (pr : p.Prime) (v : ℕ→ℕ)
    (h : ∀ q∈pool (p-1),q≠p → (p-1).factorization q<v q) : localBlock v p := by
  classical
  let U := pool (p-1)
  refine ⟨U,mem_powerset.mpr (Finset.Subset.refl _),?_⟩
  intro c hc eq q hq _ qne
  have sub := in_pool (by have := pr.two_le;omega : p-1≠0) U eq
  have self : mixed U c=c := by
    calc mixed U c = ∏r∈c.primeFactors,r^c.factorization r := by
           exact prod_congr rfl fun r hr => if_pos (sub hr)
         _ = c := Nat.prod_factorization_pow_eq_self (Nat.pos_of_mem_divisors hc).ne'
  have ce := self.symm.trans eq
  subst c
  simp [differs,U,hq,not_le_of_gt (h q hq qne)]

private theorem only36 (c : ℕ) (cp : 0<c) (e : mixed {7,13} c=12 ∨ mixed {5,7,13} c=12) : c=36 := by
  have small : c≤288 := by
    rcases e with h|h
    · simpa only [h,show 2*(12:ℕ)^2=288 by decide] using quadratic_preimage {7,13} cp
    · simpa only [h,show 2*(12:ℕ)^2=288 by decide] using quadratic_preimage {5,7,13} cp
  have tab : ∀ i∈Icc 1 288, mixed {7,13} i=12 ∨ mixed {5,7,13} i=12 → i=36 := by decide +kernel
  exact tab c (mem_Icc.mpr ⟨cp,small⟩) e

/-- The local condition at 13 is automatically satisfied when the stated
valuations at 2 and 3 are two and the valuation at 7 is positive. -/
theorem thirteen_passes (v : ℕ→ℕ) (v2 : v 2=2) (v3 : v 3=2) (v7 : 0<v 7) : localBlock v 13 := by
  have P : pool 12={2,3,5,7,13} := by decide +kernel
  have f2 : (36:ℕ).factorization 2=2 := by decide +kernel
  have f3 : (36:ℕ).factorization 3=2 := by decide +kernel
  have f5 : (36:ℕ).factorization 5=0 := by decide +kernel
  have f7 : (36:ℕ).factorization 7=0 := by decide +kernel
  change ∃ U∈(pool 12).powerset, ∀ c∈(ceiling 12).divisors, mixed U c=12 →
    ∀ q∈pool 12, q.Prime → q≠13 → ¬differs U v c q
  rw [P]
  by_cases v5 : v 5=0
  · refine ⟨{7,13},by decide +kernel,?_⟩
    intro c hc e q hq _ ne
    have ce := only36 c (Nat.pos_of_mem_divisors hc) (Or.inl e)
    subst c
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact (ne rfl).elim | (simp [differs,v2,v3,v5,f2,f3,f5,f7] <;> omega)
  · refine ⟨{5,7,13},by decide +kernel,?_⟩
    intro c hc e q hq _ ne
    have ce := only36 c (Nat.pos_of_mem_divisors hc) (Or.inr e)
    subst c
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact (ne rfl).elim | (simp [differs,v2,v3,v5,f2,f3,f5,f7] <;> omega)

private theorem force7 {S : Finset ℕ} {v : ℕ→ℕ} (h2 : 2∈S) (h3 : 3∈S) (v2 : v 2=2) (v3 : v 3=2)
    (vs : ∀ r∈S,2≤v r) (cl : closure S v) : 7∈S := by
  let a (r : ℕ) := if r=2 ∨ r=3 then 1 else 0
  have e (r : ℕ) (hr : r∈S\∅) : a r<v r := by
    have := vs r (mem_sdiff.mp hr).1
    unfold a;split <;> omega
  have f (r : ℕ) (pr : r.Prime) (d : r∣1) : r∈S\∅ := False.elim (pr.not_dvd_one d)
  have eq : 1*weight {7}=rhs S ∅ v a := by
    have iv (r : ℕ) : r^(a r)=(if r=2 then 2 else 1)*(if r=3 then 3 else 1) := by
      by_cases h : r=2
      · subst r;decide +kernel
      by_cases k : r=3
      · subst r;decide +kernel
      simp [a,h,k]
    simp only [rhs,prod_empty,sdiff_empty,one_mul,iv,prod_mul_distrib,prod_ite_eq',h2,h3,if_true]
    decide +kernel
  obtain ⟨q,m,ins⟩ := cl ∅ {7} a 1 (empty_subset _) (by simp) e f (singleton_nonempty _) (by decide +kernel) eq
  exact (mem_singleton.mp m) ▸ ins

private theorem force13 {S : Finset ℕ} {v : ℕ→ℕ} (h2 : 2∈S) (h3 : 3∈S) (v3 : v 3=2)
    (vs : ∀ r∈S,2≤v r) (cl : closure S v) : 13∈S := by
  let a (r : ℕ) := if r=2 then 1 else 0
  have e (r : ℕ) (hr : r∈S\{3}) : a r<v r := by
    have := vs r (mem_sdiff.mp hr).1
    unfold a;split <;> omega
  have f (r : ℕ) (pr : r.Prime) (d : r∣1) : r∈S\{3} := False.elim (pr.not_dvd_one d)
  have pred (p : ℕ) (hp : p∈({3}:Finset ℕ)) (r : ℕ) (pr : r.Prime) (d : r∣p-1) : r∈S := by
    have pp := mem_singleton.mp hp
    subst p
    have rr := (Nat.dvd_prime Nat.prime_two).mp (show r∣2 from d)
    exact (rr.resolve_left pr.ne_one) ▸ h2
  have m2 : 2∈S\({3}:Finset ℕ) := mem_sdiff.mpr ⟨h2,by decide⟩
  have eq : 1*weight {13}=rhs S {3} v a := by
    have iv (r : ℕ) : r^(a r)=(if r=2 then 2 else 1) := by
      by_cases h : r=2
      · subst r;decide +kernel
      simp [a,h]
    simp only [rhs,prod_singleton,v3,iv,prod_ite_eq',m2,if_true,one_mul]
    decide +kernel
  obtain ⟨q,m,ins⟩ := cl {3} {13} a 1 (singleton_subset_iff.mpr h3) pred e f (singleton_nonempty _) (by decide +kernel) eq
  exact (mem_singleton.mp m) ▸ ins

private theorem encode {F : Finset ℕ} {v : ℕ→ℕ} (sup : ∀q,q.Prime → (q∈F ↔ 0<v q)) :
    ∃ N : ℕ, 0<N ∧ ∀q,q.Prime → N.factorization q=v q := by
  classical
  let D := F.filter Nat.Prime
  let N := ∏r∈D,r^(v r)
  have nz (r : ℕ) (hr : r∈D) : 0<r^(v r) := pow_pos (mem_filter.mp hr).2.pos _
  refine ⟨N,Finset.prod_pos nz,?_⟩
  intro q pq
  rw [show N.factorization q= D.sum (fun r => (r^(v r)).factorization q) from
    Nat.factorization_prod_apply (fun r hr => (nz r hr).ne')]
  have eq : D.sum (fun r => (r^(v r)).factorization q)=D.sum (fun r => if r=q then v q else 0) := by
    apply sum_congr rfl
    intro r hr
    rw [(mem_filter.mp hr).2.factorization_pow,Finsupp.single_apply]
    split <;> rename_i h
    · simp [h]
    · simp [h]
  rw [eq,Finset.sum_ite_eq']
  by_cases inside : q∈F
  · simp [D,inside,pq]
  · have vz := mt (sup q pq).mpr inside
    simp [D,inside,show v q=0 by omega]

private theorem closure_congr {S : Finset ℕ} {v w : ℕ→ℕ} (same : ∀r∈S,v r=w r) (cl : closure S v) : closure S w := by
  intro U Q a f us pred ex can n qp eq
  apply cl U Q a f us pred (fun r hr => by rw [same r (mem_sdiff.mp hr).1];exact ex r hr) can n qp
  rw [eq]
  unfold rhs
  congr 1
  exact prod_congr rfl fun r hr => by rw [same r (us hr)]

private theorem local_congr {v w : ℕ→ℕ} {p : ℕ} (same : ∀q,q.Prime→v q=w q) (h : localBlock v p) : localBlock w p := by
  obtain ⟨U,m,stop⟩ := h
  exact ⟨U,m,fun c hc eq q hq pr ne => by simpa [differs,←same q pr] using stop c hc eq q hq pr ne⟩

private theorem five_absent {v : ℕ→ℕ} (v2 : v 2=2) (exc : ∀p,p.Prime→1≤v p→exclusion v p) : v 5=0 := by
  by_contra nz
  apply exc 5 (by decide) (by omega)
  intro T
  by_cases m : 2∈T
  · refine ⟨4,by decide,?_,2,Nat.prime_two,by decide,Or.inl ⟨m,?_⟩⟩
    · simp [mixed,piece,show (4:ℕ).primeFactors={2} by decide +kernel,m,show (4:ℕ).factorization 2=2 by decide +kernel]
    · rw [v2];decide +kernel
  · refine ⟨8,by decide,?_,2,Nat.prime_two,by decide,Or.inr ⟨m,?_⟩⟩
    · simp [mixed,piece,show (8:ℕ).primeFactors={2} by decide +kernel,m,show (8:ℕ).factorization 2=3 by decide +kernel]
    · rw [v2];decide +kernel

/-- All tests on a fixed integer and subset of its prime divisors are finite.
The lift at 13 is redundant and the valuation at 5 must vanish. -/
private def candidate (N : ℕ) (S : Finset ℕ) : Prop :=
  0<N ∧ S⊆N.primeFactors ∧ (∀r∈S,2≤N.factorization r) ∧
  2∈S ∧ N.factorization 2=2 ∧ 3∈S ∧ N.factorization 3=2 ∧ 7∈S ∧ 13∈S ∧ N.factorization 5=0 ∧
  finiteClosure S N.factorization ∧ ∀p∈N.primeFactors,p≠13→localBlock N.factorization p

private theorem produce {S : Finset ℕ} {v : ℕ→ℕ} (vs : ∀p∈S,p.Prime∧2≤v p)
    (s2 : 2∈S) (v2 : v 2=2) (s3 : 3∈S) (v3 : v 3=2)
    (cl : closure S v) (exc : ∀p,p.Prime→1≤v p→exclusion v p) : ∃N,candidate N S := by
  obtain ⟨F,sup⟩ := support_of_two v (exc 2 Nat.prime_two (by omega))
  obtain ⟨N,np,same⟩ := encode sup
  have ss (r : ℕ) (hr : r∈S) := same r (vs r hr).1
  have inc : S⊆N.primeFactors := by
    intro r hr
    change r∈N.factorization.support
    apply Finsupp.mem_support_iff.mpr
    rw [ss r hr];have := (vs r hr).2;omega
  have s7 := force7 s2 s3 v2 v3 (fun r hr => (vs r hr).2) cl
  have s13 := force13 s2 s3 v3 (fun r hr => (vs r hr).2) cl
  refine ⟨N,np,inc,fun r hr => (ss r hr).symm ▸ (vs r hr).2,s2,(ss 2 s2).trans v2,s3,
    (ss 3 s3).trans v3,s7,s13,(same 5 (by decide)).trans (five_absent v2 exc),
    (closure_equiv (fun r hr => (vs r hr).1)).mp (closure_congr (fun r hr => (ss r hr).symm) cl),?_⟩
  intro p hp _
  have pp := Nat.prime_of_mem_primeFactors hp
  have nz : N.factorization p≠0 := Finsupp.mem_support_iff.mp (show p∈N.factorization.support from hp)
  have h := (local_equiv sup pp).mp (exc p pp (by rw [←same p pp];omega))
  exact local_congr (fun q pq => (same q pq).symm) h

private theorem recover {N : ℕ} {S : Finset ℕ} (h : candidate N S) :
    (∀r∈S,r.Prime∧2≤N.factorization r) ∧ 2∈S ∧ N.factorization 2=2 ∧ 3∈S ∧ N.factorization 3=2 ∧
    closure S N.factorization ∧ ∀p,p.Prime→1≤N.factorization p→exclusion N.factorization p := by
  obtain ⟨_,inc,vs,s2,v2,s3,v3,s7,_,_,cl,loc⟩ := h
  have pr (r : ℕ) (hr : r∈S) := Nat.prime_of_mem_primeFactors (inc hr)
  have support (q : ℕ) (_ : q.Prime) : q∈N.primeFactors ↔ 0<N.factorization q := by
    change q∈N.factorization.support ↔ _
    rw [Finsupp.mem_support_iff,Nat.pos_iff_ne_zero]
  refine ⟨fun r hr => ⟨pr r hr,vs r hr⟩,s2,v2,s3,v3,(closure_equiv pr).mpr cl,?_⟩
  intro p pp vp
  apply (local_equiv support pp).mpr
  by_cases h13 : p=13
  · subst p;exact thirteen_passes _ v2 v3 (by have := vs 7 s7;omega)
  · exact loc p ((support p pp).mpr vp) h13

/-- The case in which all prime divisors lie in the closure set. -/
def H1 : Prop := ∀ N : ℕ, ¬candidate N N.primeFactors

/-- The case in which the closure set omits at least one prime divisor. -/
def H2 : Prop := ∀ N : ℕ, ∀ S∈N.primeFactors.powerset, S≠N.primeFactors → ¬candidate N S

theorem exact_converse (orig : OMA.R_CarmichaelTotient_charmichaelTotient_R2.H1) : H1 ∧ H2 := by
  have no (N : ℕ) (S : Finset ℕ) (h : candidate N S) : False := by
    obtain ⟨vs,s2,v2,s3,v3,cl,ex⟩ := recover h
    exact orig ⟨S,N.factorization,vs,s2,v2,s3,v3,cl,ex⟩
  exact ⟨fun N => no N _,fun N S _ _ => no N S⟩

theorem main : H1 → H2 → OMA.R_CarmichaelTotient_charmichaelTotient_R2.H1 := by
  rintro full proper ⟨S,v,vs,s2,v2,s3,v3,cl,ex⟩
  obtain ⟨N,h⟩ := produce vs s2 v2 s3 v3 cl ex
  by_cases eq : S=N.primeFactors
  · subst S;exact full N h
  · exact proper N S (mem_powerset.mpr h.2.1) eq h

end OMA.R_CarmichaelTotient_charmichaelTotient_R2_H1_R1

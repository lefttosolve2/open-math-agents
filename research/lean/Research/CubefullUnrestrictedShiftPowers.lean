import Research.CubefullShiftedCounts
import Research.CubefullShiftedExponents
import Research.CubefullDyadicOrders

/-! For an odd shift, a cubefull successor forces the exponent to be odd.
This removes the bound on the power of the shifted base. For even shifts a
bounded dyadic part still suffices, allowing all other exponents to vary. -/

open Finset
namespace CubeCheck.Density

def varyingShiftPowers (c : ℕ) : Set ℕ := {a | ∃ r, a ∈ shiftedDivisorExponentBases c r}

def boundedShiftDyadic (c D : ℕ) : Set ℕ := {a | 2 ≤ a ∧ ∃ r m : ℕ,
  0 < m ∧ m ∣ (a+c)^r ∧ (Cubefull (a^m-1) ∨ (2^(m.factorization 2) ≤ D ∧ Cubefull (a^m+1)))}

private theorem mono_zero {F G : Set ℕ} (h : F ⊆ G) (zero : UniformBlockDensity.ZeroDensity G) :
    UniformBlockDensity.ZeroDensity F := by
  intro ε hp
  obtain ⟨cut,good⟩ := zero ε hp
  exact ⟨cut,fun b N hN => (Nat.cast_le.mpr (UniformBlockDensity.count_mono_set h b N)).trans (good b N hN)⟩

/-- An even power of an odd base is one modulo eight. Its successor cannot be cubefull. -/
theorem odd_exponent_of_odd_base_successor {a m : ℕ} (ha : Odd a) (hfull : Cubefull (a^m+1)) :
    Odd m := by
  apply Nat.odd_iff.mpr
  by_contra! h
  obtain ⟨k,hk⟩ : 2∣m := by omega
  have eq : a^m=(a^k)^2 := by rw [hk,Nat.mul_comm 2 k,pow_mul]
  have op := Nat.eight_dvd_sq_sub_one_of_odd (ha.pow : Odd (a^k))
  have pos : 0 < (a^k)^2 := pow_pos (pow_pos ha.pos _) _
  have two : 2∣a^m+1 := by omega
  have eight : 8∣a^m+1 := hfull 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two,by omega⟩)
  omega

private def lowPool (c : ℕ) := insert 2 (c+1).primeFactors
private def upperPool (c d : ℕ) := (c^(2*d)-1).primeFactors

/-- Only the 2-part of the successor exponent needs to be bounded. The power
of `a+c`, the entire predecessor exponent and the odd part of the successor
exponent can all be chosen separately for each base. This includes shift zero. -/
theorem bounded_shift_dyadic_zero_density {c : ℕ} (hc : c ≠ 1) (D : ℕ) :
    UniformBlockDensity.ZeroDensity (boundedShiftDyadic c D) := by
  let low : Set ℕ := {a | 2 ≤ a ∧ (a-1∈FewSimple (lowPool c).card ∨ a+1∈FewSimple (lowPool c).card)}
  let high : Set ℕ := {a | ∃ d∈Icc 1 D, a∈powerSuccessorCandidates d (upperPool c d).card}
  have loZero : UniformBlockDensity.ZeroDensity low :=
    UniformBlockDensity.zeroDensity_neighbors (few_simple_zero_density _)
  have hiZero : UniformBlockDensity.ZeroDensity high := UniformBlockDensity.zero_finite_union _ _
    (fun d hd => power_successor_zero_density (mem_Icc.mp hd).1 _)
  apply mono_zero (G:=low ∪ high) _ (UniformBlockDensity.zero_union loZero hiZero)
  rintro a ⟨lo,r,m,mp,dm,side⟩
  have support {q : ℕ} (h : q ∈ m.primeFactors) : q ∣ a+c :=
    (Nat.prime_of_mem_primeFactors h).dvd_of_dvd_pow ((Nat.dvd_of_mem_primeFactors h).trans dm)
  have squares (q : ℕ) (prime : q.Prime) (sq : q^2 ∣ m) : q ∈ m.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨prime,(dvd_pow_self _ (by decide : 2≠0)).trans sq,mp.ne'⟩
  rcases side with below | ⟨size,above⟩
  · left
    refine ⟨lo,Or.inl ⟨lowPool c,le_rfl,?_⟩⟩
    have full := squarefull_away_below_of_positive (insert 2 m.primeFactors) lo mp
      (Or.inl (mem_insert_self _ _)) (fun p hp sq => mem_insert_of_mem (squares p hp sq)) below
    intro q hq away
    apply full q hq
    intro bad
    rcases mem_insert.mp bad with eq | hm
    · exact away (mem_insert.mpr (Or.inl eq))
    · have diff : a+c-(a-1)=c+1 := by omega
      have dvd : q ∣ c+1 := diff ▸ Nat.dvd_sub (support hm) (Nat.dvd_of_mem_primeFactors hq)
      exact away (mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,dvd,by omega⟩))
  · right
    let d := 2^(m.factorization 2)
    let h := m/d
    have dp : 0 < d := pow_pos (by decide) _
    have fac : d*h=m := Nat.ordProj_mul_ordCompl_eq_self m 2
    have odd : Odd h := by
      have no : ¬2∣h := Nat.not_dvd_ordCompl Nat.prime_two mp.ne'
      exact Nat.odd_iff.mpr (by omega)
    refine ⟨d,mem_Icc.mpr ⟨dp,size⟩,upperPool c d,le_rfl,?_⟩
    have hi : Cubefull ((a^d)^h+1) := by simpa only [←pow_mul,fac] using above
    have full := squarefull_away_above m.primeFactors (one_lt_pow₀ lo dp.ne') odd
      (fun q hq sq => squares q hq (fac ▸ dvd_mul_of_dvd_right sq d)) hi
    intro q hq away
    apply full q hq
    intro hm
    have prime := Nat.prime_of_mem_primeFactors hq
    have add := Nat.dvd_of_mem_primeFactors hq
    by_cases z : c=0
    · have div : q ∣ a := by simpa [z] using support hm
      exact prime.not_dvd_one ((Nat.dvd_add_iff_right (div.trans (dvd_pow_self _ dp.ne'))).mpr add)
    · have hc2 : 2 ≤ c := by omega
      have big : 1 < c^(2*d) := one_lt_pow₀ hc2 (by omega)
      exact away (Nat.mem_primeFactors.mpr ⟨prime,common_dvd_shifted_power hc2 dp (support hm) add,by omega⟩)

private theorem odd_successor_exponent_of_parity {a c r m : ℕ} (dv : m ∣ (a+c)^r)
    (high : Cubefull (a^m+1)) (parity : Odd a ∨ Odd (a+c)) : Odd m := by
  rcases parity with ao | co
  · exact odd_exponent_of_odd_base_successor ao high
  · apply Nat.odd_iff.mpr
    by_contra! h
    have two : 2∣a+c := Nat.prime_two.dvd_of_dvd_pow ((by omega : 2∣m).trans dv)
    have mod := Nat.odd_iff.mp co
    omega

private theorem bounded_of_odd_either {a c : ℕ} (member : a ∈ varyingShiftPowers c)
    (parity : Odd a ∨ Odd (a+c)) : a ∈ boundedShiftDyadic c 1 := by
  obtain ⟨r,lo,m,mp,dv,side⟩ := member
  refine ⟨lo,r,m,mp,dv,side.imp id ?_⟩
  intro high
  have odd := odd_successor_exponent_of_parity dv high parity
  have v := Nat.factorization_eq_zero_of_not_dvd (show ¬2∣m by have := Nat.odd_iff.mp odd; omega)
  exact ⟨by simp [v],high⟩

/-- All powers of `a+c` are allowed on odd bases for every fixed shift other than one. -/
theorem odd_bases_varying_shift_zero_density {c : ℕ} (hc : c ≠ 1) :
    UniformBlockDensity.ZeroDensity {a | a∈varyingShiftPowers c ∧ Odd a} :=
  mono_zero (fun _ h => bounded_of_odd_either h.1 (Or.inl h.2)) (bounded_shift_dyadic_zero_density hc 1)

/-- For each odd shift at least three, the exponent can divide *any* power of
the shifted base. Both cubefull neighbors have uniform upper density zero. -/
theorem odd_shift_varying_power_zero_density {c : ℕ} (hc : c ≠ 1) (co : Odd c) :
    UniformBlockDensity.ZeroDensity (varyingShiftPowers c) := by
  apply mono_zero (G:=boundedShiftDyadic c 1) _ (bounded_shift_dyadic_zero_density hc 1)
  intro a ha
  apply bounded_of_odd_either ha
  have h := Nat.odd_iff.mp co
  simp only [Nat.odd_iff]
  omega

/-- A cube-root count for both signs together, with neither the power of the
shifted base nor its divisor bounded. -/
theorem odd_shift_varying_count {c : ℕ} (hc : 2 ≤ c) (co : Odd c) (T : ℕ) (S : Finset ℕ)
    (valid : ∀ a ∈ S, a+1 ≤ T^3 ∧ a ∈ varyingShiftPowers c) :
    S.card ≤ 10*(3^(c+1).primeFactors.card + 3^(c-1).primeFactors.card)*T := by
  classical
  let below (a : ℕ) := ∃ r m : ℕ, 0 < m ∧ m ∣ (a+c)^r ∧ Cubefull (a^m-1)
  have lower := shifted_predecessor_count c T (S.filter below) (by
    intro a ha
    obtain ⟨mem,yes⟩ := mem_filter.mp ha
    obtain ⟨bound,r,lo,_⟩ := valid a mem
    exact ⟨lo,by omega,yes⟩)
  have upper := shifted_odd_successor_count hc T (S.filter (fun a => ¬below a)) (by
    intro a ha
    obtain ⟨mem,no⟩ := mem_filter.mp ha
    obtain ⟨bound,r,lo,m,mp,dv,side⟩ := valid a mem
    refine ⟨lo,bound,r,m,?_,dv,?_⟩
    · apply odd_successor_exponent_of_parity dv (side.resolve_left (fun h => no ⟨r,m,mp,dv,h⟩))
      have h := Nat.odd_iff.mp co
      simp only [Nat.odd_iff]
      omega
    · exact side.resolve_left (fun h => no ⟨r,m,mp,dv,h⟩))
  have total := Finset.card_filter_add_card_filter_not (s:=S) below
  calc
    S.card = _ := total.symm
    _ ≤ _ := Nat.add_le_add lower upper
    _ = _ := by ring

/-- At shift zero, the residual successor problem is exactly the union of the
first neighbor and generalized Fermat values on even bases. -/
theorem varying_unshifted_successor_iff {a : ℕ} (ha : 1 < a) :
    (∃ r m : ℕ, 0 < m ∧ m ∣ a^r ∧ Cubefull (a^m+1)) ↔
      Cubefull (a+1) ∨ 2 ∣ a ∧ ∃ t : ℕ, 0 < t ∧ Cubefull (a^(2^t)+1) := by
  constructor
  · rintro ⟨r,m,mp,dv,full⟩
    obtain ⟨t,dt,high⟩ := (successor_divisor_iff ha r).mp ⟨m,mp,dv,full⟩
    by_cases z : t=0
    · left; simpa [z] using high
    · right
      have even := Nat.prime_two.dvd_of_dvd_pow ((dvd_pow_self 2 z).trans dt)
      exact ⟨even,t,by omega,high⟩
  · rintro (first|⟨even,t,_,high⟩)
    · exact ⟨0,1,by decide,one_dvd _,by simpa using first⟩
    · exact ⟨t,2^t,pow_pos (by decide) _,pow_dvd_pow_of_dvd even t,high⟩

/-- For every even shift and even base, arbitrarily high dyadic exponents are
admissible and their successors avoid all primes up to an increasing threshold. -/
theorem admissible_dyadic_avoids_small_primes {a c : ℕ} (ha : 2 ∣ a) (hc : 2 ∣ c) (t : ℕ) :
    2^t ∣ (a+c)^t ∧ ∀ p ≤ 2^(t+1), p.Prime → ¬ p ∣ a^(2^t)+1 := by
  refine ⟨pow_dvd_pow_of_dvd (dvd_add ha hc) _,?_⟩
  intro p small prime div
  exact (not_lt_of_ge small) (dyadic_prime_gt prime (dyadic_prime_mod (even_iff_two_dvd.mpr ha) prime div))

end CubeCheck.Density

#print axioms CubeCheck.Density.odd_exponent_of_odd_base_successor
#print axioms CubeCheck.Density.bounded_shift_dyadic_zero_density
#print axioms CubeCheck.Density.odd_bases_varying_shift_zero_density
#print axioms CubeCheck.Density.odd_shift_varying_power_zero_density
#print axioms CubeCheck.Density.varying_unshifted_successor_iff
#print axioms CubeCheck.Density.admissible_dyadic_avoids_small_primes
#print axioms CubeCheck.Density.odd_shift_varying_count

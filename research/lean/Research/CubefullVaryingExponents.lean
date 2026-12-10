import Research.CubefullDoubleRoots

/-! A single bound counts bases admitting a cubefull neighbor for some odd exponent.
The exponent may vary independently with the base, provided any primes whose
squares divide it lie in a fixed finite set. The empty set gives the squarefree case. -/

open Finset
namespace CubeCheck

private theorem odd_power_mod_four {a m : ℕ} (oa : a%2=1) (om : Odd m) :
    a^m % 4 = a%4 := by
  have sq : a^2 ≡ 1 [MOD 4] := by
    change a^2%4=1
    rw [Nat.pow_mod]
    have b := Nat.mod_lt a (by decide : 0<4)
    have h : a%4=1 ∨ a%4=3 := by omega
    rcases h with e|e <;> rw [e]
  obtain ⟨k,eq⟩ := om
  have exp : m=2*k+1 := by omega
  have h := (sq.pow k).mul_right a
  change a^m ≡ a [MOD 4]
  simpa [exp,pow_succ,pow_mul] using h

/-- Outside P every prime factor of n occurs at least twice. -/
def SquarefullAway (P : Finset ℕ) (n : ℕ) := ∀ q∈n.primeFactors, q∉P → q^2 ∣ n

private noncomputable def squareCandidates (P : Finset ℕ) (K : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 K).filter (SquarefullAway P)

private theorem allow_one_prime {p : ℕ} (prime : p.Prime) (P : Finset ℕ) (K : ℕ) :
    (squareCandidates (insert p P) K).card ≤ 2*(squareCandidates P K).card := by
  classical
  let V := squareCandidates P K
  have sub : squareCandidates (insert p P) K ⊆ V ∪ V.image (fun n => p*n) := by
    intro n hn
    obtain ⟨box,all⟩ := mem_filter.mp hn
    obtain ⟨pos,hi⟩ := mem_Icc.mp box
    change 0<n at pos
    by_cases good : p ∣ n → p^2 ∣ n
    · apply mem_union_left
      refine mem_filter.mpr ⟨box,fun q hq away => ?_⟩
      by_cases e : q=p
      · subst q; exact good (Nat.mem_primeFactors.mp hq).2.1
      exact all q hq (by simp [e,away])
    push Not at good
    obtain ⟨v,eq⟩ := good.1
    have vp : 0<v := Nat.pos_of_ne_zero (fun h => pos.ne' (by simpa only [h,mul_zero] using eq))
    apply mem_union_right
    apply mem_image.mpr
    refine ⟨v,mem_filter.mpr ⟨mem_Icc.mpr ⟨vp,(Nat.le_mul_of_pos_left v prime.pos).trans (eq ▸ hi)⟩,
      fun q hq away => ?_⟩,eq.symm⟩
    obtain ⟨qp,dvd,-⟩ := Nat.mem_primeFactors.mp hq
    have diff : q ≠ p := by
      rintro rfl
      apply good.2
      obtain ⟨w,rfl⟩ := dvd
      exact ⟨w,by rw [eq]; ring⟩
    have qn : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨qp,eq ▸ dvd_mul_of_dvd_right dvd _,pos.ne'⟩
    have high := all q qn (by simp [diff,away])
    exact (((Nat.coprime_primes qp prime).mpr diff).pow_left 2).dvd_of_dvd_mul_left (eq ▸ high)
  have h := card_le_card sub
  have u := card_union_le V (V.image (fun n => p*n))
  have v : (V.image (fun n => p*n)).card ≤ V.card := card_image_le
  change _ ≤ 2*V.card
  omega

private theorem squareCandidates_count (P : Finset ℕ) (primes : ∀ q∈P, q.Prime) (T : ℕ) :
    (squareCandidates P (T^2)).card ≤ 3*2^P.card*T := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    simp only [card_empty,pow_zero,mul_one]
    have h := squarefull_count T (squareCandidates ∅ (T^2)) (by
      intro n hn; obtain ⟨box,all⟩ := mem_filter.mp hn
      exact ⟨(mem_Icc.mp box).1,(mem_Icc.mp box).2, fun q hq => all q hq (by simp)⟩)
    have series := pseries_integral_bound (show -(3/2:ℝ)< -1 by norm_num)
    norm_num at series
    exact_mod_cast (h.trans (mul_le_mul_of_nonneg_left series (Nat.cast_nonneg T))).trans_eq (mul_comm _ _)
  | @insert p P fresh ih =>
    have h := ih (fun q hq => primes q (mem_insert_of_mem hq))
    have step := allow_one_prime (primes p (mem_insert_self _ _)) P (T^2)
    rw [card_insert_of_notMem fresh,pow_succ]
    exact step.trans ((Nat.mul_le_mul_left 2 h).trans_eq (by ring))

private theorem high_at_odd {q u z m : ℕ} (qp : q.Prime) (simple : ¬q^2 ∣ m) (mp : m≠0)
    (up : 0<u) (zp : 0<z) (full : Cubefull z) (dvd : q ∣ z)
    (lift : padicValNat q z = padicValNat q u + padicValNat q m) : q^2 ∣ u := by
  have : Fact q.Prime := ⟨qp⟩
  have low : m.factorization q ≤ 1 := by
    by_contra! h; exact simple ((qp.pow_dvd_iff_le_factorization mp).mpr h)
  rw [Nat.factorization_def m qp] at low
  have high := (padicValNat_dvd_iff_le zp.ne').mp (full q (Nat.mem_primeFactors.mpr ⟨qp,dvd,zp.ne'⟩))
  exact (padicValNat_dvd_iff_le up.ne').mpr (by omega)

/-- The predecessor of the base is squarefull outside primes that occur twice in the exponent. -/
theorem squarefull_away_below_of_positive (P : Finset ℕ) {a m : ℕ} (ha : 1<a) (mp : 0 < m) (atTwo : 2∈P ∨ Odd m)
    (support : ∀ q, q.Prime → q^2 ∣ m → q∈P) (full : Cubefull (a^m-1)) : SquarefullAway P (a-1) := by
  have greater : 1<a^m := one_lt_pow₀ ha mp.ne'
  intro q hq away
  obtain ⟨qp,du,-⟩ := Nat.mem_primeFactors.mp hq
  have dvd := du.trans (Nat.sub_one_dvd_pow_sub_one a m)
  by_cases eq : q=2
  · subst q
    obtain incl | om := atTwo
    · exact (away incl).elim
    have high := full 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dvd,by omega⟩)
    have rem := odd_power_mod_four (a:=a) (by omega) om
    norm_num at high ⊢
    omega
  have : Fact q.Prime := ⟨qp⟩
  have nc : ¬ q ∣ a := by
    intro bad
    have one : a-(a-1)=1 := by omega
    exact qp.not_dvd_one (one ▸ Nat.dvd_sub bad du)
  have lift := padicValNat.pow_sub_pow (qp.odd_of_ne_two eq) (y:=1) ha du nc (n:=m) mp.ne'
  exact high_at_odd qp (fun d => away (support q qp d)) mp.ne' (by omega) (by omega) full dvd (by simpa using lift)

/-- The original odd-exponent predecessor test. -/
theorem squarefull_away_below (P : Finset ℕ) {a m : ℕ} (ha : 1<a) (om : Odd m)
    (support : ∀ q, q.Prime → q^2 ∣ m → q∈P) (full : Cubefull (a^m-1)) : SquarefullAway P (a-1) :=
  squarefull_away_below_of_positive P ha om.pos (Or.inr om) support full

/-- The analogous squarefull condition holds above the power. -/
theorem squarefull_away_above (P : Finset ℕ) {a m : ℕ} (ha : 1<a) (om : Odd m)
    (support : ∀ q, q.Prime → q^2 ∣ m → q∈P) (full : Cubefull (a^m+1)) : SquarefullAway P (a+1) := by
  intro q hq away
  obtain ⟨qp,du,-⟩ := Nat.mem_primeFactors.mp hq
  have dvd : q ∣ a^m+1 := du.trans (by simpa using om.nat_add_dvd_pow_add_pow a 1)
  by_cases eq : q=2
  · subst q
    have high := full 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dvd,by positivity⟩)
    have rem := odd_power_mod_four (a:=a) (by omega) om
    norm_num at high ⊢
    omega
  have : Fact q.Prime := ⟨qp⟩
  have nc : ¬q ∣ a := fun bad => qp.not_dvd_one ((Nat.dvd_add_iff_right bad).mpr du)
  have lift := padicValNat.pow_add_pow (qp.odd_of_ne_two eq) (x:=a) (y:=1) du nc om
  exact high_at_odd qp (fun d => away (support q qp d)) om.pos.ne' (by omega) (by omega) full dvd (by simpa using lift)

/-- The odd exponent can vary with the base. The number of bases depends only on the
number of allowed primes whose squares divide those exponents, uniformly in their sizes. -/
theorem varying_exponent_support_count (P : Finset ℕ) (primes : ∀ q∈P, q.Prime) (T : ℕ) (S : Finset ℕ) (valid : ∀ a∈S,
    2≤a ∧ a≤T^2 ∧ ∃ m : ℕ, Odd m ∧ (∀ q, q.Prime → q^2 ∣ m → q∈P) ∧ (Cubefull (a^m-1) ∨ Cubefull (a^m+1))) :
    S.card ≤ 6*2^P.card*T := by
  classical
  by_cases zero : T=0
  · have empty : S=∅ := eq_empty_iff_forall_notMem.mpr (fun a ha => by
      obtain ⟨lo,hi,-⟩ := valid a ha; simp [zero] at hi; omega)
    simp [zero,empty]
  let V := squareCandidates P (T^2)
  have one : 1 ∈ V := mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,Nat.one_le_pow _ _ (Nat.pos_of_ne_zero zero)⟩,
    fun p hp _ => by simp at hp⟩
  have contained : S ⊆ (V.image (·+1) ∪ (V.erase 1).image (·-1)) ∪ {T^2} := by
    intro a ha
    obtain ⟨lo,hi,m,om,sm,side⟩ := valid a ha
    by_cases edge : a=T^2
    · exact mem_union_right _ (by simp [edge])
    apply mem_union_left
    rcases side with below|above
    · exact mem_union_left _ (mem_image.mpr ⟨a-1, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
        squarefull_away_below P lo om sm below⟩,by omega⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨a+1, mem_erase.mpr ⟨by omega,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
        squarefull_away_above P lo om sm above⟩⟩,by omega⟩)
  have le : V.card ≤ 3*2^P.card*T := squareCandidates_count P primes T
  rw [Nat.mul_assoc] at le ⊢
  have bound := card_le_card contained
  have c := card_union_le (V.image (·+1) ∪ (V.erase 1).image (·-1)) {T^2}
  have u := card_union_le (V.image (·+1)) ((V.erase 1).image (·-1))
  have l : (V.image (·+1)).card ≤ V.card := card_image_le
  have r : ((V.erase 1).image (·-1)).card ≤ (V.erase 1).card := card_image_le
  have erased := card_erase_add_one one
  rw [card_singleton] at c
  omega

private theorem simple_prime_square {m q : ℕ} (sm : Squarefree m) (qp : q.Prime) (bad : q^2∣m) : False := by
  have high := (qp.pow_dvd_iff_le_factorization sm.ne_zero).mp bad
  have low := sm.natFactorization_le_one q
  omega

theorem squarefull_base_below {a m : ℕ} (ha : 1<a) (om : Odd m) (sm : Squarefree m)
    (h : Cubefull (a^m-1)) : Squarefull (a-1) := fun q hq =>
  squarefull_away_below ∅ ha om (fun _ qp d => (simple_prime_square sm qp d).elim) h q hq (by simp)

theorem squarefull_base_above {a m : ℕ} (ha : 1<a) (om : Odd m) (sm : Squarefree m)
    (h : Cubefull (a^m+1)) : Squarefull (a+1) := fun q hq =>
  squarefull_away_above ∅ ha om (fun _ qp d => (simple_prime_square sm qp d).elim) h q hq (by simp)

theorem varying_squarefree_exponent_count (T : ℕ) (S : Finset ℕ) (valid : ∀ a∈S,
    2≤a ∧ a≤T^2 ∧ ∃ m : ℕ, Odd m ∧ Squarefree m ∧ (Cubefull (a^m-1) ∨ Cubefull (a^m+1))) :
    S.card ≤ 6*T := by
  have bound := varying_exponent_support_count ∅ (by simp) T S (by
    intro a ha
    obtain ⟨lo,hi,m,om,sm,side⟩ := valid a ha
    exact ⟨lo,hi,m,om,fun _ qp d => (simple_prime_square sm qp d).elim,side⟩)
  simpa using bound

end CubeCheck
#print axioms CubeCheck.varying_exponent_support_count
#print axioms CubeCheck.varying_squarefree_exponent_count

#print axioms CubeCheck.squarefull_base_below
#print axioms CubeCheck.squarefull_base_above

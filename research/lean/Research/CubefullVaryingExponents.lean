import Research.CubefullDoubleRoots

/-! A single bound counts bases admitting a cubefull neighbor for *some* odd
squarefree exponent. The exponent can vary independently with the base. -/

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

private theorem high_at_odd {q u z m : ℕ} (qp : q.Prime) (sm : Squarefree m)
    (up : 0<u) (zp : 0<z) (full : Cubefull z) (dvd : q ∣ z)
    (lift : padicValNat q z = padicValNat q u + padicValNat q m) : q^2 ∣ u := by
  have : Fact q.Prime := ⟨qp⟩
  have low := sm.natFactorization_le_one q
  rw [Nat.factorization_def m qp] at low
  have high := (padicValNat_dvd_iff_le zp.ne').mp (full q (Nat.mem_primeFactors.mpr ⟨qp,dvd,zp.ne'⟩))
  exact (padicValNat_dvd_iff_le up.ne').mpr (by omega)

/-- Below an odd squarefree power, a cubefull value forces a squarefull predecessor of the base. -/
theorem squarefull_base_below {a m : ℕ} (ha : 1<a) (om : Odd m) (sm : Squarefree m)
    (full : Cubefull (a^m-1)) : Squarefull (a-1) := by
  have greater : 1<a^m := one_lt_pow₀ ha om.pos.ne'
  intro q hq
  obtain ⟨qp,du,-⟩ := Nat.mem_primeFactors.mp hq
  have dvd := du.trans (Nat.sub_one_dvd_pow_sub_one a m)
  by_cases eq : q=2
  · subst q
    have high := full 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dvd,by omega⟩)
    have rem := odd_power_mod_four (a:=a) (by omega) om
    norm_num at high ⊢
    omega
  have : Fact q.Prime := ⟨qp⟩
  have nc : ¬ q ∣ a := by
    intro bad
    have one : a-(a-1)=1 := by omega
    exact qp.not_dvd_one (one ▸ Nat.dvd_sub bad du)
  have lift := padicValNat.pow_sub_pow (qp.odd_of_ne_two eq) (y:=1) ha du nc (n:=m) om.pos.ne'
  exact high_at_odd qp sm (by omega) (by omega) full dvd (by simpa using lift)

/-- The successor of the base is squarefull when the successor of the power is cubefull. -/
theorem squarefull_base_above {a m : ℕ} (ha : 1<a) (om : Odd m) (sm : Squarefree m)
    (full : Cubefull (a^m+1)) : Squarefull (a+1) := by
  intro q hq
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
  exact high_at_odd qp sm (by omega) (by omega) full dvd (by simpa using lift)

/-- The exponent may vary with the base, over every odd squarefree integer.
At most 6T bases through T² produce a power with a cubefull neighbor. -/
theorem varying_squarefree_exponent_count (T : ℕ) (S : Finset ℕ) (valid : ∀ a∈S,
    2≤a ∧ a≤T^2 ∧ ∃ m : ℕ, Odd m ∧ Squarefree m ∧ (Cubefull (a^m-1) ∨ Cubefull (a^m+1))) :
    S.card ≤ 6*T := by
  classical
  by_cases zero : T=0
  · have empty : S=∅ := eq_empty_iff_forall_notMem.mpr (fun a ha => by
      obtain ⟨lo,hi,-⟩ := valid a ha; simp [zero] at hi; omega)
    simp [zero,empty]
  let V := (Icc 1 (T^2)).filter Squarefull
  have one : 1 ∈ V := mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,Nat.one_le_pow _ _ (Nat.pos_of_ne_zero zero)⟩,
    fun p hp => by simp at hp⟩
  have contained : S ⊆ (V.image (·+1) ∪ (V.erase 1).image (·-1)) ∪ {T^2} := by
    intro a ha
    obtain ⟨lo,hi,m,om,sm,side⟩ := valid a ha
    by_cases edge : a=T^2
    · exact mem_union_right _ (by simp [edge])
    apply mem_union_left
    rcases side with below|above
    · exact mem_union_left _ (mem_image.mpr ⟨a-1, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
        squarefull_base_below lo om sm below⟩,by omega⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨a+1, mem_erase.mpr ⟨by omega,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
        squarefull_base_above lo om sm above⟩⟩,by omega⟩)
  have v := squarefull_count T V (by
    intro n hn; obtain ⟨box,full⟩ := mem_filter.mp hn; exact ⟨(mem_Icc.mp box).1,(mem_Icc.mp box).2,full⟩)
  have series := pseries_integral_bound (show -(3/2:ℝ)< -1 by norm_num)
  norm_num at series
  have le : V.card≤3*T := by exact_mod_cast (v.trans (mul_le_mul_of_nonneg_left series (Nat.cast_nonneg T))).trans_eq (mul_comm _ _)
  have bound := card_le_card contained
  have c := card_union_le (V.image (·+1) ∪ (V.erase 1).image (·-1)) {T^2}
  have u := card_union_le (V.image (·+1)) ((V.erase 1).image (·-1))
  have l : (V.image (·+1)).card ≤ V.card := card_image_le
  have r : ((V.erase 1).image (·-1)).card ≤ (V.erase 1).card := card_image_le
  have erased := card_erase_add_one one
  rw [card_singleton] at c
  omega

end CubeCheck
#print axioms CubeCheck.varying_squarefree_exponent_count

#print axioms CubeCheck.squarefull_base_below
#print axioms CubeCheck.squarefull_base_above

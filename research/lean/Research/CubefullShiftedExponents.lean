import Research.CubefullBaseDependentExponents

/-!
# Exponents dividing powers of a shifted base

For a fixed shift at least two, common prime divisors of `a+c` and a lower
or upper base factor belong to a finite set. When the exponent has large
2-part, `a+c` lies in a sparse residue class.
-/

open Finset
namespace CubeCheck.Density

/-- Bases admitting either cubefull neighbor for some positive divisor of `(a+c)^r`. -/
def shiftedDivisorExponentBases (c r : ℕ) : Set ℕ := {a | 2 ≤ a ∧ ∃ m : ℕ,
  0 < m ∧ m ∣ (a+c)^r ∧ (Cubefull (a^m-1) ∨ Cubefull (a^m+1))}

/-- A common divisor of `a+c` and `a^d+1` divides a positive constant depending
only on the shift and the reduced exponent. Squaring removes the parity case split. -/
theorem common_dvd_shifted_power {c d a q : ℕ} (hc : 2 ≤ c) (hd : 0 < d)
    (hx : q ∣ a+c) (hy : q ∣ a^d+1) : q ∣ c^(2*d)-1 := by
  have hx' := (ZMod.natCast_eq_zero_iff ..).mpr hx
  have hy' := (ZMod.natCast_eq_zero_iff ..).mpr hy
  push_cast at hx' hy'
  have hneg : (c : ZMod q) = -a := eq_neg_of_add_eq_zero_left ((add_comm ..).trans hx')
  have hone : (a : ZMod q)^d = -1 := eq_neg_of_add_eq_zero_left hy'
  have e : (c : ZMod q)^(2*d) = 1 := calc
    _ = ((c : ZMod q)^2)^d := pow_mul ..
    _ = ((a : ZMod q)^2)^d := by rw [hneg,neg_sq]
    _ = ((a : ZMod q)^d)^2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ = 1 := by rw [hone]; norm_num
  have big : 1 < c^(2*d) := one_lt_pow₀ hc (by omega)
  apply (ZMod.natCast_eq_zero_iff ..).mp
  rw [Nat.cast_sub big.le,Nat.cast_pow,Nat.cast_one,e,sub_self]

private def lowExceptions (c : ℕ) := insert 2 (c+1).primeFactors
private def highExceptions (c d : ℕ) := (c^(2*d)-1).primeFactors
private def belowSet (c : ℕ) : Set ℕ :=
  {a | 2 ≤ a ∧ (a-1∈FewSimple (lowExceptions c).card ∨ a+1∈FewSimple (lowExceptions c).card)}

private theorem shifted_split {c : ℕ} (hc : 2 ≤ c) (r t : ℕ) {a : ℕ}
    (ha : a∈shiftedDivisorExponentBases c r) (small : ¬ 2^t ∣ a+c) :
    a∈belowSet c ∨ ∃ d ∈ Icc 1 (2^(r*t)), a ∈ powerSuccessorCandidates d (highExceptions c d).card := by
  classical
  obtain ⟨lo,m,mp,dm,side⟩ := ha
  have ap : 0 < a+c := by omega
  have support {q : ℕ} (h : q ∈ m.primeFactors) : q ∣ a+c :=
    (Nat.prime_of_mem_primeFactors h).dvd_of_dvd_pow ((Nat.dvd_of_mem_primeFactors h).trans dm)
  have squares (q : ℕ) (prime : q.Prime) (sq : q^2 ∣ m) : q ∈ m.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨prime,(dvd_pow_self _ (by decide : 2≠0)).trans sq,mp.ne'⟩
  rcases side with below | above
  · left
    refine ⟨lo,Or.inl ⟨lowExceptions c,le_rfl,?_⟩⟩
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
      have no := Nat.not_dvd_ordCompl Nat.prime_two mp.ne'
      apply Nat.odd_iff.mpr
      change m/(2^m.factorization 2) % 2 = 1
      change ¬ 2 ∣ m/(2^m.factorization 2) at no
      omega
    have v : m.factorization 2 ≤ r*(a+c).factorization 2 := by
      have less := (Nat.factorization_le_iff_dvd mp.ne' (pow_ne_zero r ap.ne')).mpr dm 2
      simpa [Nat.factorization_pow] using less
    have atwo : (a+c).factorization 2 ≤ t := by
      by_contra! big
      exact small ((Nat.prime_two.pow_dvd_iff_le_factorization ap.ne').mpr big.le)
    refine ⟨d,mem_Icc.mpr ⟨dp,Nat.pow_le_pow_right (by decide) (v.trans (Nat.mul_le_mul_left _ atwo))⟩,
      highExceptions c d, le_rfl,?_⟩
    have high : Cubefull ((a^d)^h+1) := by simpa only [←pow_mul,fac] using above
    have full := squarefull_away_above m.primeFactors (one_lt_pow₀ lo dp.ne') odd
      (fun q hq sq => squares q hq (fac ▸ dvd_mul_of_dvd_right sq d)) high
    intro q hq away
    apply full q hq
    intro hm
    have big : 1 < c^(2*d) := one_lt_pow₀ hc (by omega)
    exact away (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
      common_dvd_shifted_power hc dp (support hm) (Nat.dvd_of_mem_primeFactors hq),by omega⟩)

private theorem shifted_multiples_in_block (D c b : ℕ) :
    UniformBlockDensity.count {a : ℕ | D ∣ a+c} b D ≤ 1 := by
  classical
  unfold UniformBlockDensity.count
  apply card_le_one.mpr
  intro i hi j hj
  simp only [mem_filter,Set.mem_ofPred_eq] at hi hj
  obtain ⟨il,di⟩ := hi
  obtain ⟨jl,dj⟩ := hj
  have both : b+i+c ≡ b+j+c [MOD D] := (Nat.modEq_zero_iff_dvd.mpr di).trans (Nat.modEq_zero_iff_dvd.mpr dj).symm
  have eq := Nat.ModEq.add_left_cancel' b (both.add_right_cancel' c)
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp il),Nat.mod_eq_of_lt (mem_range.mp jl)] using eq

/-- For each fixed shift `c ≥ 2` and each fixed power `r`, the bases with a
cubefull neighbor of `a^m` for some positive `m ∣ (a+c)^r` form a set of
uniform upper density zero. The exponent and its 2-part may vary with `a`. -/
theorem shifted_divisor_exponent_zero_density {c : ℕ} (hc : 2 ≤ c) (r : ℕ) :
    UniformBlockDensity.ZeroDensity (shiftedDivisorExponentBases c r) := by
  intro ε pos
  obtain ⟨t,large⟩ := exists_nat_gt (4/ε)
  have Dp : 0 < 2^t := pow_pos (by decide) _
  have largeD : (4:ℝ)/ε < ((2^t:ℕ):ℝ) := large.trans_le (by exact_mod_cast t.lt_two_pow_self.le)
  have rate : (2:ℝ)*(1/((2^t:ℕ):ℝ)) ≤ ε/2 := by
    have realpos : (0:ℝ)< (2^t:ℕ) := by exact_mod_cast Dp
    have h := (div_lt_iff₀ pos).mp largeD
    rw [mul_one_div,div_le_iff₀ realpos]
    linarith
  let upper : Set ℕ := {a | ∃ d∈Icc 1 (2^(r*t)), a∈powerSuccessorCandidates d (highExceptions c d).card}
  let good := belowSet c ∪ upper
  let mult : Set ℕ := {a | 2^t ∣ a+c}
  have upperZero : UniformBlockDensity.ZeroDensity upper :=
    UniformBlockDensity.zero_finite_union _ _ (fun d hd => power_successor_zero_density (mem_Icc.mp hd).1 _)
  have lowZero : UniformBlockDensity.ZeroDensity (belowSet c) :=
    UniformBlockDensity.zeroDensity_neighbors (few_simple_zero_density (lowExceptions c).card)
  have density := UniformBlockDensity.zero_union lowZero upperZero
  obtain ⟨cut,bound⟩ := density (ε/2) (half_pos pos)
  have incl : shiftedDivisorExponentBases c r ⊆ good ∪ mult := by
    intro a ha
    by_cases dv : 2^t ∣ a+c
    · exact Or.inr dv
    · exact Or.inl (shifted_split hc r t ha dv)
  refine ⟨max cut (2^t),fun b N size => ?_⟩
  have first := bound b N ((le_max_left _ _).trans size)
  have second := (UniformBlockDensity.from_one_block Dp (shifted_multiples_in_block (2^t) c) b N
    ((le_max_right _ _).trans size)).trans (by
      simpa only [Nat.cast_one] using mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg N))
  have cover := (UniformBlockDensity.count_mono_set incl b N).trans (UniformBlockDensity.count_union_le good mult b N)
  have realCover : (UniformBlockDensity.count (shiftedDivisorExponentBases c r) b N:ℝ) ≤
      (UniformBlockDensity.count good b N:ℝ)+UniformBlockDensity.count mult b N := by exact_mod_cast cover
  change (UniformBlockDensity.count good b N:ℝ) ≤ ε/2*N at first
  change (UniformBlockDensity.count mult b N:ℝ) ≤ ε/2*N at second
  linarith only [first,second,realCover]

end CubeCheck.Density

#print axioms CubeCheck.Density.common_dvd_shifted_power
#print axioms CubeCheck.Density.shifted_divisor_exponent_zero_density

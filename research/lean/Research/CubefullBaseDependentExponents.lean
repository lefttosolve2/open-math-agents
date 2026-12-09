import Research.CubefullPowerSuccessors

/-! When the exponent divides a fixed power of the base, its prime factors
cannot divide either adjacent base value. Its 2-part can grow unboundedly,
but a large 2-part forces the base into a sparse dyadic residue class. -/

open Finset
namespace CubeCheck.Density

def divisorExponentBases (r : ℕ) : Set ℕ :=
  {a | 2 ≤ a ∧ ∃ m : ℕ, 0 < m ∧ m ∣ a^r ∧ (Cubefull (a^m-1) ∨ Cubefull (a^m+1))}

private def belowSet : Set ℕ := {a | 2 ≤ a ∧ (a-1∈FewSimple 1 ∨ a+1∈FewSimple 1)}

private theorem below_sparse : UniformBlockDensity.ZeroDensity belowSet :=
  UniformBlockDensity.zeroDensity_neighbors (few_simple_zero_density 1)

private theorem divisor_split (r t : ℕ) {a : ℕ} (ha : a∈divisorExponentBases r)
    (small : ¬ 2^t ∣ a) : a∈belowSet ∨
      ∃ d ∈ Icc 1 (2^(r*t)), a ∈ powerSuccessorCandidates d 0 := by
  classical
  obtain ⟨lo,m,mp,dm,side⟩ := ha
  have ap : 0 < a := by omega
  have support {q : ℕ} (h : q ∈ m.primeFactors) : q ∣ a :=
    (Nat.prime_of_mem_primeFactors h).dvd_of_dvd_pow ((Nat.dvd_of_mem_primeFactors h).trans dm)
  have squares (q : ℕ) (prime : q.Prime) (sq : q^2 ∣ m) : q ∈ m.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨prime,(dvd_pow_self _ (by decide : 2≠0)).trans sq,mp.ne'⟩
  rcases side with below | above
  · left
    refine ⟨lo,Or.inl ⟨{2},by simp,?_⟩⟩
    intro q hq away
    have full := squarefull_away_below_of_positive (insert 2 m.primeFactors) lo mp
      (Or.inl (mem_insert_self _ _)) (fun p hp sq => mem_insert_of_mem (squares p hp sq)) below
    apply full q hq
    intro bad
    rcases mem_insert.mp bad with eq | hm
    · exact away (mem_singleton.mpr eq)
    · have div := Nat.dvd_of_mem_primeFactors hq
      have diff : a-(a-1)=1 := by omega
      exact (Nat.prime_of_mem_primeFactors hq).not_dvd_one (diff ▸ Nat.dvd_sub (support hm) div)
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
    have v : m.factorization 2 ≤ r*a.factorization 2 := by
      have less := (Nat.factorization_le_iff_dvd mp.ne' (pow_ne_zero r ap.ne')).mpr dm 2
      simpa [Nat.factorization_pow] using less
    have atwo : a.factorization 2 ≤ t := by
      by_contra! big
      exact small ((Nat.prime_two.pow_dvd_iff_le_factorization ap.ne').mpr big.le)
    refine ⟨d,mem_Icc.mpr ⟨dp,Nat.pow_le_pow_right (by decide) (v.trans (Nat.mul_le_mul_left _ atwo))⟩,
      ∅,by simp,?_⟩
    have high : Cubefull ((a^d)^h+1) := by simpa only [←pow_mul,fac] using above
    have full := squarefull_away_above m.primeFactors (one_lt_pow₀ lo dp.ne') odd
      (fun q hq sq => squares q hq (fac ▸ dvd_mul_of_dvd_right sq d)) high
    intro q hq _
    apply full q hq
    intro hm
    have dv : q ∣ a^d := (support hm).trans (dvd_pow_self _ dp.ne')
    exact (Nat.prime_of_mem_primeFactors hq).not_dvd_one
      ((Nat.dvd_add_iff_right dv).mpr (Nat.dvd_of_mem_primeFactors hq))

private theorem multiples_in_block (D b : ℕ) :
    UniformBlockDensity.count {a : ℕ | D ∣ a} b D ≤ 1 := by
  classical
  unfold UniformBlockDensity.count
  apply card_le_one.mpr
  intro i hi j hj
  simp only [mem_filter,Set.mem_ofPred_eq] at hi hj
  obtain ⟨il,di⟩ := hi
  obtain ⟨jl,dj⟩ := hj
  have both : b+i ≡ b+j [MOD D] := (Nat.modEq_zero_iff_dvd.mpr di).trans (Nat.modEq_zero_iff_dvd.mpr dj).symm
  have eq := Nat.ModEq.add_left_cancel' b both
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp il),Nat.mod_eq_of_lt (mem_range.mp jl)] using eq

/-- For each fixed r the exponent may be *any* positive divisor of the r-th
power of the base. The eligible bases have uniform upper density zero for
either cubefull neighbor, with no bound on the exponent's 2-part or repeated
prime support. -/
theorem divisor_exponent_zero_density (r : ℕ) :
    UniformBlockDensity.ZeroDensity (divisorExponentBases r) := by
  intro ε pos
  obtain ⟨t,large⟩ := exists_nat_gt (4/ε)
  have Dp : 0 < 2^t := pow_pos (by decide) _
  have largeD : (4:ℝ)/ε < ((2^t:ℕ):ℝ) := large.trans_le (by exact_mod_cast t.lt_two_pow_self.le)
  have rate : (2:ℝ)*(1/((2^t:ℕ):ℝ)) ≤ ε/2 := by
    have realpos : (0:ℝ)< (2^t:ℕ) := by exact_mod_cast Dp
    have h := (div_lt_iff₀ pos).mp largeD
    rw [mul_one_div,div_le_iff₀ realpos]
    linarith
  let upper : Set ℕ := {a | ∃ d∈Icc 1 (2^(r*t)), a∈powerSuccessorCandidates d 0}
  let good := belowSet ∪ upper
  let mult : Set ℕ := {a | 2^t ∣ a}
  have upperZero : UniformBlockDensity.ZeroDensity upper :=
    UniformBlockDensity.zero_finite_union _ _ (fun d hd => power_successor_zero_density (mem_Icc.mp hd).1 0)
  have density := UniformBlockDensity.zero_union below_sparse upperZero
  obtain ⟨cut,bound⟩ := density (ε/2) (half_pos pos)
  have incl : divisorExponentBases r ⊆ good ∪ mult := by
    intro a ha
    by_cases dv : 2^t ∣ a
    · exact Or.inr dv
    · exact Or.inl (divisor_split r t ha dv)
  refine ⟨max cut (2^t),fun b N size => ?_⟩
  have first := bound b N ((le_max_left _ _).trans size)
  have second := (UniformBlockDensity.from_one_block Dp (multiples_in_block (2^t)) b N
    ((le_max_right _ _).trans size)).trans (by
      simpa only [Nat.cast_one] using mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg N))
  have cover := (UniformBlockDensity.count_mono_set incl b N).trans (UniformBlockDensity.count_union_le good mult b N)
  have realCover : (UniformBlockDensity.count (divisorExponentBases r) b N:ℝ) ≤
      (UniformBlockDensity.count good b N:ℝ)+UniformBlockDensity.count mult b N := by exact_mod_cast cover
  change (UniformBlockDensity.count good b N:ℝ) ≤ ε/2*N at first
  change (UniformBlockDensity.count mult b N:ℝ) ≤ ε/2*N at second
  linarith only [first,second,realCover]

/-- In particular the unrestricted self-powers a^a have cubefull neighbors
on a set of bases of uniform upper density zero. -/
theorem self_power_zero_density : UniformBlockDensity.ZeroDensity
    {a : ℕ | 2 ≤ a ∧ (Cubefull (a^a-1) ∨ Cubefull (a^a+1))} := by
  have sub : {a : ℕ | 2 ≤ a ∧ (Cubefull (a^a-1) ∨ Cubefull (a^a+1))} ⊆ divisorExponentBases 1 := by
    rintro a ⟨lo,h⟩
    exact ⟨lo,a,by omega,by simp,h⟩
  intro ε ep
  obtain ⟨cut,bound⟩ := divisor_exponent_zero_density 1 ε ep
  exact ⟨cut,fun b N long => (Nat.cast_le.mpr (UniformBlockDensity.count_mono_set sub b N)).trans (bound b N long)⟩

end CubeCheck.Density
#print axioms CubeCheck.Density.divisor_exponent_zero_density
#print axioms CubeCheck.Density.self_power_zero_density

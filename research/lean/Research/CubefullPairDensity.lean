import Research.CubefullPowerSuccessors

/-! Average over all positive exponents. Both the number of repeated prime
divisors and the size of the 2-part can be unbounded. -/

open Finset
namespace CubeCheck.Density

private noncomputable def mass : ℝ := ∑' q : ℕ, 1 / (q:ℝ)^2

theorem sum_repeated_primes_le (M : ℕ) :
    (↑(∑ m ∈ Ioc 0 M, (repeatedPrimes m).card) : ℝ) ≤ (M:ℝ)*(∑' q : ℕ, 1/(q:ℝ)^2) := by
  classical
  let Q := range (M+1)
  have natural : (∑ m ∈ Ioc 0 M, (repeatedPrimes m).card) ≤ ∑ q ∈ Q, M/q^2 := calc
    _ ≤ ∑ m ∈ Ioc 0 M, (Q.filter fun q => q^2 ∣ m).card := by
      apply sum_le_sum
      intro m hm
      apply card_le_card
      intro q hq
      obtain ⟨inM,square⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨mem_range.mpr (by have := Nat.le_of_mem_primeFactors inM; have := (mem_Ioc.mp hm).2; omega),square⟩
    _ = _ := by
      simp only [card_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro q _
      rw [← card_filter, Nat.Ioc_filter_dvd_card_eq_div]
  have ser := Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
  calc
    _ ≤ (↑(∑ q ∈ Q, M/q^2):ℝ) := by exact_mod_cast natural
    _ ≤ ∑ q ∈ Q, (M:ℝ)*(1/(q:ℝ)^2) := by
      rw [Nat.cast_sum]
      apply sum_le_sum
      intro q h
      calc
        _ ≤ (M:ℝ) / ((q^2:ℕ):ℝ) := Nat.cast_div_le
        _ = _ := by push_cast; ring
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (ser.sum_le_tsum Q (fun q _ => by positivity)) (Nat.cast_nonneg M)

private def manyRepeated (k M : ℕ) := (Ioc 0 M).filter fun m => k < (repeatedPrimes m).card

private theorem bad_count (k M : ℕ) :
    (manyRepeated k M).card * (k+1) ≤ ∑ m ∈ Ioc 0 M, (repeatedPrimes m).card := by
  calc
    _ = ∑ _ ∈ manyRepeated k M, (k+1) := by simp
    _ ≤ ∑ m ∈ manyRepeated k M, (repeatedPrimes m).card :=
      sum_le_sum (fun m h => (mem_filter.mp h).2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by simp)

def neighborsAt (m : ℕ) : Set ℕ :=
  {a | 2 ≤ a ∧ (Cubefull (a^m-1) ∨ Cubefull (a^m+1))}

/-- Count base/exponent pairs in a translated base interval and an initial
interval of positive exponents. A base contributes once for each exponent. -/
noncomputable def pairCount (b N M : ℕ) : ℕ :=
  ∑ m ∈ Ioc 0 M, UniformBlockDensity.count (neighborsAt m) b N

private theorem count_le_two {F G H : Set ℕ} (h : F ⊆ G ∪ H) (b N : ℕ) :
    UniformBlockDensity.count F b N ≤ UniformBlockDensity.count G b N +
    UniformBlockDensity.count H b N := by
  classical
  unfold UniformBlockDensity.count
  calc
    _ ≤ ((range N).filter (fun j => b+j∈G) ∪ (range N).filter (fun j => b+j∈H)).card := by
      apply card_le_card
      intro j hj
      obtain ⟨inside,hit⟩ := mem_filter.mp hj
      exact (h hit).elim (fun g => mem_union_left _ (mem_filter.mpr ⟨inside,g⟩))
        (fun z => mem_union_right _ (mem_filter.mpr ⟨inside,z⟩))
    _ ≤ _ := card_union_le _ _

private theorem split_count (k t b N M : ℕ) :
    pairCount b N M ≤ M*(UniformBlockDensity.count (admissibleBases k) b N +
      UniformBlockDensity.count (boundedTwoPartBases (2^t) k) b N) +
      ((manyRepeated k M).card + M / 2^t)*N := by
  classical
  let G := UniformBlockDensity.count (admissibleBases k) b N +
    UniformBlockDensity.count (boundedTwoPartBases (2^t) k) b N
  let I := Ioc 0 M
  let B := manyRepeated k M ∪ I.filter (fun m => 2^t ∣ m)
  have card : B.card ≤ (manyRepeated k M).card + M/2^t := by
    have sz : (I.filter (fun m => 2^t ∣ m)).card = M/2^t := Nat.Ioc_filter_dvd_card_eq_div M (2^t)
    rw [← sz]
    apply card_union_le
  have sub : B ⊆ I := union_subset (filter_subset _ _) (filter_subset _ _)
  have each (m : ℕ) (hm : m∈I) :
      UniformBlockDensity.count (neighborsAt m) b N ≤ G + (if m∈B then N else 0) := by
    by_cases hb : m∈B
    · rw [if_pos hb]
      have small : UniformBlockDensity.count (neighborsAt m) b N ≤ N := by
        unfold UniformBlockDensity.count; simpa using (card_filter_le (s := range N) _)
      omega
    · rw [if_neg hb,add_zero]
      have good : (repeatedPrimes m).card ≤ k := by
        by_contra! e
        exact hb (mem_union_left _ (mem_filter.mpr ⟨hm,e⟩))
      have notD : ¬ 2^t ∣ m := fun dv => hb (mem_union_right _ (mem_filter.mpr ⟨hm,dv⟩))
      have two : 2 ^ (m.factorization 2) ≤ 2^t := by
        apply Nat.pow_le_pow_right (by decide)
        by_contra! big
        exact notD ((pow_dvd_pow 2 big.le).trans (Nat.ordProj_dvd m 2))
      have mp := (mem_Ioc.mp hm).1
      apply count_le_two
      rintro a ⟨lo, left | right⟩
      · exact Or.inl ⟨lo,m,mp,good,Or.inl left⟩
      · exact Or.inr ⟨lo,m,mp,two,good,right⟩
  calc
    _ ≤ ∑ m ∈ I, (G + if m∈B then N else 0) := sum_le_sum each
    _ = M*G + B.card*N := by
      rw [sum_add_distrib, sum_ite_mem, inter_eq_right.mpr sub]
      simp [I]
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right N card) _

/-- Base/exponent pairs with a cubefull neighbor have density zero over
translated base intervals, uniformly over *every* initial exponent interval
1,…,M. Neither the exponents nor their factorizations are restricted. -/
theorem pair_zero_density (ε : ℝ) (ep : 0 < ε) :
    ∃ N₀ : ℕ, ∀ b N M : ℕ, N₀ ≤ N →
      (pairCount b N M : ℝ) ≤ ε * N * M := by
  obtain ⟨k, hk⟩ := exists_nat_gt (4*mass/ε)
  obtain ⟨t, ht⟩ := exists_nat_gt (4/ε)
  have quarter : 0 < ε/4 := by positivity
  have hk' : mass ≤ (ε/4)*((k:ℝ)+1) := by
    have h := (div_lt_iff₀ ep).mp hk
    nlinarith only [h,ep]
  have ht' : 1 / ((2^t:ℕ):ℝ) ≤ ε/4 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have high : (t:ℝ) ≤ ((2^t:ℕ):ℝ) := by exact_mod_cast t.lt_two_pow_self.le
    have h := (div_lt_iff₀ ep).mp ht
    nlinarith only [h, mul_le_mul_of_nonneg_left high ep.le]
  obtain ⟨N₁, hg⟩ := admissible_bases_zero_density k (ε/4) quarter
  obtain ⟨N₂, hh⟩ := bounded_two_part_zero_density (2^t) k (ε/4) quarter
  refine ⟨max N₁ N₂,fun b N M hN => ?_⟩
  have bad : ((manyRepeated k M).card:ℝ)*((k:ℝ)+1) ≤ (M:ℝ)*mass := by
    apply le_trans _ (sum_repeated_primes_le M)
    exact_mod_cast bad_count k M
  have one : ((manyRepeated k M).card:ℝ) ≤ (ε/4)*M := by
    apply le_of_mul_le_mul_right (a := (k:ℝ)+1) _ (by positivity)
    exact bad.trans ((mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg M)).trans_eq (by ring))
  have two : ((M/2^t:ℕ):ℝ) ≤ (ε/4)*M := calc
    _ ≤ (M:ℝ)/((2^t:ℕ):ℝ) := Nat.cast_div_le
    _ = (M:ℝ)*(1/((2^t:ℕ):ℝ)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg M)).trans_eq (mul_comm _ _)
  have base := add_le_add (hg b N ((le_max_left _ _).trans hN)) (hh b N ((le_max_right _ _).trans hN))
  have eb := mul_le_mul_of_nonneg_right (add_le_add one two) (Nat.cast_nonneg N)
  have ab := mul_le_mul_of_nonneg_left base (Nat.cast_nonneg M)
  have all := (Nat.cast_le (α := ℝ)).mpr (split_count k t b N M)
  push_cast only [Nat.cast_add, Nat.cast_mul] at all
  nlinarith only [all,ab,eb]

/-- Exponents may also range over a translated interval when its starting
point is at most a fixed multiple of its length. -/
theorem translated_exponent_pairs (H : ℕ) (ε : ℝ) (ep : 0 < ε) :
    ∃ N₀ : ℕ, ∀ b N e M : ℕ, N₀ ≤ N → e ≤ H*M →
      (↑(∑ m ∈ Ioc e (e+M), UniformBlockDensity.count (neighborsAt m) b N) : ℝ) ≤ ε*N*M := by
  obtain ⟨cut,bound⟩ := pair_zero_density (ε/((H:ℝ)+1)) (by positivity)
  refine ⟨cut,fun b N e M hN he => ?_⟩
  have sub : Ioc e (e+M) ⊆ Ioc 0 (e+M) := Ioc_subset_Ioc_left (Nat.zero_le _)
  have small := sum_le_sum_of_subset_of_nonneg (f := fun m => UniformBlockDensity.count (neighborsAt m) b N)
    sub (by simp)
  have hi : ((e+M:ℕ):ℝ) ≤ ((H:ℝ)+1)*M := by
    have z : e+M ≤ (H+1)*M := by rw [Nat.add_mul,one_mul]; omega
    exact_mod_cast z
  calc
    _ ≤ (pairCount b N (e+M):ℝ) := Nat.cast_le.mpr small
    _ ≤ _ := bound b N (e+M) hN
    _ ≤ ε*N*M := (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ ε/((H:ℝ)+1)*N)).trans_eq (by
      field_simp)

end CubeCheck.Density
#print axioms CubeCheck.Density.sum_repeated_primes_le
#print axioms CubeCheck.Density.pair_zero_density
#print axioms CubeCheck.Density.translated_exponent_pairs

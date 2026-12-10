import Research.PrimorialShiftCutoffs
import Research.SophieGermainPrimeShifts
import Research.UniformBlockDensity

/-!
# Primes among finitely many shifts on arbitrary intervals

The starting points at which any prescribed shift is prime have zero upper
Banach density. An explicit interval bound uses the totient of any modulus.
-/

namespace PrimeShiftCover
open Finset

private theorem prime_count_interval (b N d : ℕ) (hd : 0 < d) :
    ((Ico b (b+N)).filter Nat.Prime).card ≤ d + d.totient*(N/d+1) := by
  let U := (Ico b (b+N)).filter d.Coprime
  have sub : (Ico b (b+N)).filter Nat.Prime ⊆ Icc 1 d ∪ U := by
    intro p hp
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    by_cases small : p ≤ d
    · exact mem_union_left _ (mem_Icc.mpr ⟨hp.pos,small⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,(hp.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt hd (by omega))).symm⟩)
  have hU := Nat.Ico_filter_coprime_le b N hd.ne'
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  exact Nat.add_le_add (by simp) hU

/-- A uniform sieve for any finite collection of offsets and every interval origin. -/
theorem prime_shift_interval_bound (S : Finset ℕ) (b N d : ℕ) (hd : 0 < d) :
    ((range N).filter fun i => ∃ t ∈ S, (b+i+t).Prime).card ≤
      S.card * (d + d.totient*(N/d+1)) := by
  classical
  let W := fun t => (range N).filter fun i => (b+i+t).Prime
  have h (t : ℕ) : (W t).card ≤ d + d.totient*(N/d+1) := by
    have e : (W t).card = ((Ico (b+t) (b+t+N)).filter Nat.Prime).card := by
      simp only [W,card_filter,Finset.sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
      apply sum_congr rfl
      intro i _
      rw [show b+i+t=b+t+i by omega]
    exact e.le.trans (prime_count_interval _ _ _ hd)
  have sub : (range N).filter (fun i => ∃ t ∈ S, (b+i+t).Prime) ⊆ S.biUnion W := by
    intro i hi
    obtain ⟨hN,t,ht,hp⟩ := mem_filter.mp hi
    exact mem_biUnion.mpr ⟨t,ht,mem_filter.mpr ⟨hN,hp⟩⟩
  calc
    _ ≤ (S.biUnion W).card := card_le_card sub
    _ ≤ ∑ t ∈ S, (W t).card := card_biUnion_le
    _ ≤ ∑ _t ∈ S, (d+d.totient*(N/d+1)) := sum_le_sum fun t _ => h t
    _ = _ := by simp

/-- The fraction of successful starts tends uniformly to zero as the interval
length tends to infinity, even when its starting point varies arbitrarily. -/
theorem finite_shifts_uniform_density_zero (S : Finset ℕ) (L : ℕ) : ∃ N₀ : ℕ,
    ∀ b N : ℕ, N₀ ≤ N →
      L * ((range N).filter fun i => ∃ t ∈ S, (b+i+t).Prime).card ≤ N := by
  let W := L*S.card
  obtain ⟨m,hm⟩ := exists_primorial_small_totient (2*W)
  let d := ∏ p ∈ m.primesBelow, p
  obtain ⟨hd,hφ⟩ := (show 0 < d ∧ 2*W*d.totient < d from hm)
  refine ⟨2*W*(d+d.totient),?_⟩
  intro b N hN
  have bound := Nat.mul_le_mul_left L (prime_shift_interval_bound S b N d hd)
  rw [← mul_assoc] at bound
  have sieve : 2 * (W * (d + d.totient*(N/d+1))) ≤ N+N := calc
    _ = 2*W*(d+d.totient) + (2*W*d.totient)*(N/d) := by ring
    _ ≤ N + d*(N/d) := Nat.add_le_add hN (Nat.mul_le_mul_right _ hφ.le)
    _ ≤ N + N := Nat.add_le_add_left (Nat.mul_div_le N d) _
  change _ ≤ W*_ at bound
  omega

end PrimeShiftCover

namespace A066818

/-- For every fixed prefix limit, successful starting values have zero upper
Banach density. The interval may start anywhere. -/
theorem bounded_witnesses_zero_upper_banach_density (K : ℕ) :
    UniformBlockDensity.ZeroDensity
      {n : ℕ | ∃ j, 0 < j ∧ j ≤ K ∧ (n+partialSum j).Prime} := by
  classical
  intro ε hε
  obtain ⟨L,hL⟩ := exists_nat_gt (1/ε)
  have scale : 1 < (L:ℝ)*ε := (div_lt_iff₀ hε).mp hL
  have pos : 0 < (L:ℝ) := lt_trans (by positivity) hL
  let S := (Finset.Icc 1 K).image partialSum
  obtain ⟨N₀,hN₀⟩ := PrimeShiftCover.finite_shifts_uniform_density_zero S L
  refine ⟨N₀,?_⟩
  intro b N hn
  let c := UniformBlockDensity.count
    {n : ℕ | ∃ j, 0 < j ∧ j ≤ K ∧ (n+partialSum j).Prime} b N
  have bound : L*c ≤ N := by
    refine le_trans (Nat.mul_le_mul_left L (Finset.card_le_card ?_)) (hN₀ b N hn)
    intro i hi
    obtain ⟨hi,j,hj,hjk,hp⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hi,partialSum j,
      Finset.mem_image.mpr ⟨j,Finset.mem_Icc.mpr ⟨hj,hjk⟩,rfl⟩,hp⟩
  change (c:ℝ) ≤ ε*N
  apply (le_of_mul_le_mul_left ?_ pos)
  calc
    (L:ℝ)*c ≤ N := by exact_mod_cast bound
    _ ≤ ((L:ℝ)*ε)*N := by nlinarith [mul_le_mul_of_nonneg_right scale.le (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
    _ = _ := by ring

end A066818

#print axioms PrimeShiftCover.prime_shift_interval_bound
#print axioms PrimeShiftCover.finite_shifts_uniform_density_zero
#print axioms A066818.bounded_witnesses_zero_upper_banach_density

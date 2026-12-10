import Research.CubefullDyadicDescent

/-! For a variable exponent supported on primes dividing a shifted base, all
low multiplicities in the adjacent base value occur at primes dividing a
fixed difference. Counting after translation preserves the cube-root bound. -/

open Finset
namespace CubeCheck.Density

private theorem count_shift_image {D T : ℕ} {S : Finset ℕ} {f : ℕ → ℕ}
    (inj : Set.InjOn f (↑S : Set ℕ))
    (good : ∀ a ∈ S, f a ∈ fullOutside D.primeFactors (T^3)) :
    S.card ≤ 10 * 3^D.primeFactors.card * T := by
  classical
  have sub : S.image f ⊆ fullOutside D.primeFactors (T^3) := by
    intro u hu
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    exact good a ha
  have h := card_le_card sub
  rw [card_image_of_injOn inj] at h
  exact h.trans (fullOutside_count _ (fun _ hp => Nat.prime_of_mem_primeFactors hp) _)

private theorem mem_outside_shift {u D m T : ℕ} (up : 0 < u) (bound : u ≤ T^3)
    (dp : 0 < D) (mp : 0 < m) (high : Cubefull (m^3*u))
    (common : ∀ q : ℕ, q.Prime → q ∣ u → q ∣ m → q ∣ D) :
    u ∈ fullOutside D.primeFactors (T^3) := by
  apply mem_filter.mpr
  refine ⟨mem_Icc.mpr ⟨up,bound⟩,fun q hq away => cube_dvd_away_from_scale mp up high hq ?_⟩
  obtain ⟨prime,du,_⟩ := Nat.mem_primeFactors.mp hq
  exact fun dm => away (Nat.mem_primeFactors.mpr ⟨prime,common q prime du dm,dp.ne'⟩)

/-- Among bases through T³+1, allowing the power r to vary with the base
costs at most three choices per distinct prime dividing c+1. -/
theorem shifted_predecessor_count (c T : ℕ) (S : Finset ℕ)
    (valid : ∀ a ∈ S, 2 ≤ a ∧ a ≤ T^3+1 ∧ ∃ r m : ℕ,
      0 < m ∧ m ∣ (a+c)^r ∧ Cubefull (a^m-1)) :
    S.card ≤ 10 * 3^(c+1).primeFactors.card * T := by
  apply count_shift_image (f := fun a => a-1)
  · intro a ha b hb eq
    have al := (valid a ha).1
    have bl := (valid b hb).1
    change a-1=b-1 at eq
    omega
  · intro a ha
    obtain ⟨lo,hi,r,m,mp,divides,full⟩ := valid a ha
    apply mem_outside_shift (by omega) (by omega) (by omega) mp (scaled_predecessor lo mp full)
    intro q prime base exp
    have left := prime.dvd_of_dvd_pow (exp.trans divides)
    have diff : a+c-(a-1)=c+1 := by omega
    exact diff ▸ Nat.dvd_sub left base

/-- For c≥2 on the successor side, odd exponents supported on primes of a+c
have the same cube-root bound, now with exceptions among the primes of c−1. -/
theorem shifted_odd_successor_count {c : ℕ} (hc : 2 ≤ c) (T : ℕ) (S : Finset ℕ)
    (valid : ∀ a ∈ S, 2 ≤ a ∧ a+1 ≤ T^3 ∧ ∃ r m : ℕ,
      Odd m ∧ m ∣ (a+c)^r ∧ Cubefull (a^m+1)) :
    S.card ≤ 10 * 3^(c-1).primeFactors.card * T := by
  apply count_shift_image (f := fun a => a+1)
  · intro a _ b _ eq
    exact Nat.add_right_cancel eq
  · intro a ha
    obtain ⟨lo,hi,r,m,odd,divides,full⟩ := valid a ha
    apply mem_outside_shift (by omega) hi (by omega) odd.pos (scaled_odd_successor lo odd full)
    intro q prime base exp
    have left := prime.dvd_of_dvd_pow (exp.trans divides)
    have diff : a+c-(a+1)=c-1 := by omega
    exact diff ▸ Nat.dvd_sub left base

/-- The repeated primes of an exponent that also divide the relevant neighbor
of its base. All other repeated primes may vary without a bound. -/
def sharedRepeated (m n : ℕ) := n.primeFactors ∩ repeatedPrimes m

/-- Only repeated primes shared with the adjacent base value count toward k. -/
theorem shared_repeated_zero_density (k : ℕ) :
    UniformBlockDensity.ZeroDensity {a : ℕ | 2 ≤ a ∧ ∃ m : ℕ, 0 < m ∧
      ((sharedRepeated m (a-1)).card ≤ k ∧ Cubefull (a^m-1) ∨
       (sharedRepeated m (a+1)).card ≤ k ∧ Odd m ∧ Cubefull (a^m+1))} := by
  classical
  have neigh := UniformBlockDensity.zeroDensity_neighbors (few_simple_zero_density (k+1))
  intro ε ep
  obtain ⟨N,hn⟩ := neigh ε ep
  refine ⟨N,fun b n long => le_trans ?_ (hn b n long)⟩
  apply Nat.cast_le.mpr
  apply UniformBlockDensity.count_mono_set
  rintro a ⟨lo,m,mp,side⟩
  have known (q : ℕ) (prime : q.Prime) (sq : q^2 ∣ m) : q ∈ repeatedPrimes m :=
    mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨prime,(dvd_pow_self _ (by decide : 2 ≠ 0)).trans sq,mp.ne'⟩,sq⟩
  refine ⟨lo,?_⟩
  rcases side with ⟨size,below⟩ | ⟨size,odd,above⟩
  · refine Or.inl ⟨insert 2 (sharedRepeated m (a-1)),(card_insert_le ..).trans (by omega),?_⟩
    have all := squarefull_away_below_of_positive (insert 2 (repeatedPrimes m)) lo mp
      (Or.inl (mem_insert_self ..)) (fun q hp sq => mem_insert_of_mem (known q hp sq)) below
    intro q hq away
    apply all q hq
    intro bad
    apply away
    rcases mem_insert.mp bad with eq | repeated
    · exact mem_insert.mpr (Or.inl eq)
    · exact mem_insert_of_mem (mem_inter.mpr ⟨hq,repeated⟩)
  · refine Or.inr ⟨sharedRepeated m (a+1),by omega,?_⟩
    have all := squarefull_away_above (repeatedPrimes m) lo odd known above
    exact fun q hq away => all q hq (fun repeated => away (mem_inter.mpr ⟨hq,repeated⟩))

end CubeCheck.Density
#print axioms CubeCheck.Density.shifted_predecessor_count
#print axioms CubeCheck.Density.shifted_odd_successor_count
#print axioms CubeCheck.Density.shared_repeated_zero_density

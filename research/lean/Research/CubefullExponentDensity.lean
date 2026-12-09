import Research.CubefullVaryingExponents
import Research.UniformDensityNeighbors

/-!
# Sparse cubefull neighbors with varying prime support

Allow each base to choose any exponent having at most k distinct repeated
prime divisors. For a cubefull predecessor of a positive power, or a cubefull
successor of an odd power, the adjacent base has at most k+1 prime factors of
multiplicity one. Their identities can vary. A weighted sieve modulo prime
squares proves uniform upper density zero and gives arbitrarily long gaps.

The local weight is one half on the p−1 residue classes divisible by p exactly
once, and one on all other classes. The Chinese remainder theorem factors the
average over a complete block. Divergence of the sum of prime reciprocals
makes the product of local averages arbitrarily small.
-/

open Finset
open scoped BigOperators Function
namespace PrimeProductDecay

/-- An exponential bound in terms of the reciprocal mass of any finite prime set. -/
theorem weighted_product_le_exp (B : Finset Nat.Primes) :
    (∏ q ∈ B, (1 - ((q:ℝ)-1)/(2*(q:ℝ)^2))) ≤
      Real.exp (-(∑ q ∈ B, (1:ℝ)/q)/4) := by
  have term (q : Nat.Primes) :
      0 ≤ 1 - ((q:ℝ)-1)/(2*(q:ℝ)^2) ∧
      1 - ((q:ℝ)-1)/(2*(q:ℝ)^2) ≤ Real.exp (-(1/(q:ℝ))/4) := by
    have hq : (2:ℝ) ≤ q := by exact_mod_cast q.property.two_le
    have hp : 0 < (q:ℝ) := by linarith
    constructor
    · apply sub_nonneg.mpr
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [sq_nonneg ((q:ℝ)-1)]
    · apply le_trans _ (Real.add_one_le_exp (-(1/(q:ℝ))/4))
      field_simp
      nlinarith only [hq]
  calc
    _ ≤ ∏ q ∈ B, Real.exp (-(1/(q:ℝ))/4) :=
      Finset.prod_le_prod (fun q _ => (term q).1) fun q _ => (term q).2
    _ = _ := by rw [← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib]

/-- The finite weighted product can be made smaller than any prescribed positive real. -/
theorem exists_weighted_product_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Finset Nat.Primes, (∏ q ∈ B, (1 - ((q:ℝ)-1)/(2*(q:ℝ)^2))) < ε := by
  have big : ∃ B : Finset Nat.Primes, -4*Real.log ε < ∑ q ∈ B, (1:ℝ)/q := by
    by_contra! bound
    exact Nat.Primes.not_summable_one_div (summable_of_sum_le (fun _ => by positivity) bound)
  obtain ⟨B,hB⟩ := big
  refine ⟨B, (weighted_product_le_exp B).trans_lt ?_⟩
  rw [← Real.exp_log hε]
  apply Real.exp_lt_exp.mpr
  linarith

end PrimeProductDecay

namespace CubeCheck.Density

private def hits (p : ℕ) : Finset (ZMod (p^2)) :=
  (Ico 1 p).image fun j => (↑(p*j) : ZMod (p^2))

private theorem hits_card {p : ℕ} (prime : p.Prime) : (hits p).card=p-1 := by
  unfold hits
  rw [card_image_of_injOn]
  · simp
  intro a ha b hb eq
  have ab : p*a < p^2 := by simpa [pow_two] using Nat.mul_lt_mul_of_pos_left (mem_Ico.mp ha).2 prime.pos
  have bb : p*b < p^2 := by simpa [pow_two] using Nat.mul_lt_mul_of_pos_left (mem_Ico.mp hb).2 prime.pos
  rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt ab,Nat.mod_eq_of_lt bb] at eq
  exact Nat.eq_of_mul_eq_mul_left prime.pos eq

private theorem simple_of_hit {p n : ℕ} (prime : p.Prime) (hit : (n : ZMod (p^2))∈hits p) :
    p ∣ n ∧ ¬p^2 ∣ n := by
  obtain ⟨j,hj,eq⟩ := mem_image.mp hit
  obtain ⟨pos,small⟩ := mem_Ico.mp hj
  have pm := (ZMod.natCast_eq_natCast_iff _ _ _).mp eq
  have modp := pm.of_dvd (dvd_pow_self _ (by decide : 2≠0))
  have pj : p ∣ p*j := dvd_mul_right _ _
  refine ⟨Nat.modEq_zero_iff_dvd.mp (modp.symm.trans (Nat.modEq_zero_iff_dvd.mpr pj)),?_⟩
  intro d
  have hd := Nat.modEq_zero_iff_dvd.mp (pm.trans (Nat.modEq_zero_iff_dvd.mpr d))
  have high : p^2 ≤ p*j := Nat.le_of_dvd (Nat.mul_pos prime.pos pos) hd
  have low := Nat.mul_lt_mul_of_pos_left small prime.pos
  exact (not_le_of_gt low) (by simpa only [pow_two] using high)

private noncomputable def weight (p : ℕ) (x : ZMod (p^2)) : ℝ :=
  if x∈hits p then 1/2 else 1

private theorem weight_nonneg (p : ℕ) (x : ZMod (p^2)) : 0 ≤ weight p x := by
  unfold weight; split <;> norm_num

private theorem weight_total {p : ℕ} (prime : p.Prime) [NeZero (p^2)] :
    (∑ x : ZMod (p^2), weight p x) = (p^2:ℕ) - ((p-1:ℕ):ℝ)/2 := by
  classical
  have w (x : ZMod (p^2)) : weight p x = 1-(if x∈hits p then (1/2:ℝ) else 0) := by
    unfold weight; split <;> norm_num
  simp_rw [w]
  rw [sum_sub_distrib, sum_ite_mem]
  simp [hits_card prime, div_eq_mul_inv]

private theorem few_weight (B : Finset Nat.Primes) (P : Finset ℕ) {n : ℕ}
    (away : SquarefullAway P n) :
    (1/2:ℝ)^P.card ≤ ∏ i : ↥B, weight i.val.val (n:ZMod (i.val.val^2)) := by
  classical
  let H := univ.filter (fun i : ↥B => (n:ZMod (i.val.val^2)) ∈ hits i.val.val)
  have into (i : ↥H) : i.val.val.val ∈ P := by
    have h := (mem_filter.mp i.property).2
    obtain ⟨d,nd⟩ := simple_of_hit i.val.val.property h
    by_contra absent
    have nz : n≠0 := by rintro rfl; exact nd (dvd_zero _)
    exact nd (away _ (Nat.mem_primeFactors.mpr ⟨i.val.val.property,d,nz⟩) absent)
  have scale : H.card ≤ P.card := by
    let f (i : ↥H) : ↥P := ⟨i.val.val.val,into i⟩
    have inj : Function.Injective f := by
      intro a b eq
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun v : ↥P => v.val) eq
    simpa using Fintype.card_le_of_injective f inj
  have product : (∏ i : ↥B, weight i.val.val (n:ZMod (i.val.val^2))) = (1/2:ℝ)^H.card := by
    simp [weight,prod_ite,H]
  rw [product]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) scale


/-- Integers whose prime divisors all occur at least twice, apart from at most
k exceptions. The exceptional primes may vary with the integer. -/
def FewSimple (k : ℕ) : Set ℕ := {n | ∃ P : Finset ℕ, P.card ≤ k ∧ SquarefullAway P n}

private theorem block (B : Finset Nat.Primes) (k b : ℕ) :
    (1/2:ℝ)^k * UniformBlockDensity.count (FewSimple k) b (∏ p ∈ B, p.val^2) ≤
      ∏ p ∈ B, (((p.val^2:ℕ):ℝ) - ((p.val-1:ℕ):ℝ)/2) := by
  classical
  let q := fun i : ↥B => i.val.val^2
  have qi (i : ↥B) : 0<q i := pow_pos i.val.property.pos _
  let (i : ↥B) : NeZero (q i) := ⟨(qi i).ne'⟩
  have cop : Pairwise (Nat.Coprime on q) := by
    intro i j diff
    have distinct : i.val.val≠j.val.val := fun h => diff (Subtype.ext (Subtype.ext h))
    exact (((Nat.coprime_primes i.val.property j.val.property).mpr distinct).pow_left 2).pow_right 2
  let L := ∏ i, q i
  have product : L=∏ p ∈ B, p.val^2 := prod_coe_sort B (fun p : Nat.Primes => p.val^2)
  rw [←product]
  let A := (range L).filter fun j => b+j∈FewSimple k
  let f := fun (a : ↥A) (i : ↥B) => ((b+a.val:ℕ):ZMod (q i))
  have inj : Function.Injective f := by
    intro a v h
    have hL : ((b+a.val:ℕ):ZMod L)=((b+v.val:ℕ):ZMod L) := by
      apply (ZMod.prodEquivPi q cop).injective
      funext i
      simpa only [ZMod.prodEquivPi_apply,map_natCast] using congrFun h i
    simp only [Nat.cast_add,add_right_inj] at hL
    apply Subtype.ext
    simpa only [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp a.property).1),
      Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp v.property).1)] using hL
  let W := fun x : (∀ i, ZMod (q i)) => ∏ i, weight i.val.val (x i)
  have bound (a : ↥A) : (1/2:ℝ)^k ≤ W (f a) := by
    obtain ⟨P,size,away⟩ := (mem_filter.mp a.property).2
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) size).trans (few_weight B P away)
  have proj : ∑ a : ↥A, W (f a) ≤ ∑ x, W x := calc
    _ = ∑ x ∈ univ.image f, W x := (sum_image (fun a _ b _ h => inj h)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => prod_nonneg (fun i _ => weight_nonneg _ _))
  have all : ∑ x, W x = ∏ i : ↥B, ∑ t : ZMod (q i), weight i.val.val t := by
    simpa only [W,Fintype.piFinset_univ] using (prod_univ_sum (fun i : ↥B => (univ : Finset (ZMod (q i))))
      (fun i t => weight i.val.val t)).symm
  change (1/2:ℝ)^k * (A.card:ℝ) ≤ _
  calc
    _ = ∑ _ : ↥A, (1/2:ℝ)^k := by simp [mul_comm]
    _ ≤ ∑ a : ↥A, W (f a) := sum_le_sum (fun a _ => bound a)
    _ ≤ ∑ x, W x := proj
    _ = _ := by
      rw [all, ← prod_coe_sort B]
      exact prod_congr rfl (fun i _ => weight_total i.val.property)


/-- A bounded number of exceptional primes gives uniform zero density, even
when the exceptional set changes at every integer. -/
theorem few_simple_zero_density (k : ℕ) : UniformBlockDensity.ZeroDensity (FewSimple k) := by
  intro ε ep
  let u := (1/2:ℝ)^k
  have up : 0<u := by dsimp [u]; positivity
  obtain ⟨B,small⟩ := PrimeProductDecay.exists_weighted_product_lt
    (show 0 < ε/2*u by positivity)
  let L := ∏ p ∈ B, p.val^2
  have lp : 0<L := prod_pos (fun p _ => pow_pos p.property.pos _)
  have realpos : (0:ℝ)<L := by exact_mod_cast lp
  have normal : ((L:ℕ):ℝ)*(∏ p ∈ B, (1-((p:ℝ)-1)/(2*(p:ℝ)^2))) =
      ∏ p ∈ B, (((p.val^2:ℕ):ℝ) - ((p.val-1:ℕ):ℝ)/2) := by
    dsimp [L]; push_cast
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    rw [Nat.cast_sub p.property.one_lt.le,Nat.cast_one]
    have nz : (p:ℝ) ≠ 0 := by exact_mod_cast p.property.ne_zero
    change (p:ℝ)^2*(1-((p:ℝ)-1)/(2*(p:ℝ)^2)) = (p:ℝ)^2 - ((p:ℝ)-1)/2
    field_simp
  have bound (b : ℕ) : (UniformBlockDensity.count (FewSimple k) b L : ℝ) ≤ ε/2*L := by
    have h := block B k b
    rw [←normal] at h
    change u*_≤_ at h
    by_contra! bad
    have a := mul_lt_mul_of_pos_left bad up
    have c := mul_lt_mul_of_pos_left small realpos
    nlinarith only [a,c,h]
  let C := ⌊ε/2*(L:ℝ)⌋₊
  have cb (b : ℕ) : UniformBlockDensity.count (FewSimple k) b L ≤ C := Nat.le_floor (bound b)
  refine ⟨L,fun b N long => (UniformBlockDensity.from_one_block lp cb b N long).trans ?_⟩
  have ratio : (C:ℝ)/L ≤ ε/2 := (div_le_iff₀ realpos).mpr (Nat.floor_le (by positivity))
  have z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ratio (zero_le_two)) (Nat.cast_nonneg N)
  linarith only [z]

/-- The exceptional primes here are precisely the prime squares dividing the exponent. -/
def repeatedPrimes (m : ℕ) : Finset ℕ := m.primeFactors.filter fun p => p^2∣m

/-- The exponent can be chosen independently for each base and is unrestricted
in size. Only the number of distinct prime squares dividing it is bounded. -/
def admissibleBases (k : ℕ) : Set ℕ := {a | 2≤a ∧ ∃ m : ℕ, 0 < m ∧
  (repeatedPrimes m).card≤k ∧ (Cubefull (a^m-1) ∨ (Odd m ∧ Cubefull (a^m+1)))}

private theorem subset_shifts (k : ℕ) : admissibleBases k ⊆
    {a : ℕ | 2≤a ∧ (a-1∈FewSimple (k+1) ∨ a+1∈FewSimple (k+1))} := by
  rintro a ⟨lo,m,mp,size,side⟩
  have support : ∀ q, q.Prime → q^2 ∣ m → q∈repeatedPrimes m := by
    intro q qp sq
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨qp,(dvd_pow_self q (by decide : 2≠0)).trans sq,mp.ne'⟩,sq⟩
  refine ⟨lo,?_⟩
  rcases side with below | above
  · have card := card_insert_le 2 (repeatedPrimes m)
    exact Or.inl ⟨insert 2 (repeatedPrimes m),by omega,squarefull_away_below_of_positive (insert 2 (repeatedPrimes m)) lo mp
      (Or.inl (mem_insert_self _ _)) (fun q hq d => mem_insert_of_mem (support q hq d)) below⟩
  · exact Or.inr ⟨repeatedPrimes m,by omega,squarefull_away_above _ lo above.1 support above.2⟩

/-- For each fixed k the bases have uniform upper density zero, even when
both the exponent and all of its repeated prime factors change with the base. -/
theorem admissible_bases_zero_density (k : ℕ) :
    UniformBlockDensity.ZeroDensity (admissibleBases k) := by
  have neigh := UniformBlockDensity.zeroDensity_neighbors (few_simple_zero_density (k+1))
  intro ε pos
  obtain ⟨N,hn⟩ := neigh ε pos
  refine ⟨N,fun b n long => ?_⟩
  apply le_trans _ (hn b n long)
  exact_mod_cast UniformBlockDensity.count_mono_set (subset_shifts k) b n

/-- Arbitrarily long intervals, arbitrarily far out, exclude every admissible
power simultaneously. -/
theorem arbitrarily_long_gaps (k L lower : ℕ) :
    ∃ b ≥ lower, ∀ j<L, b+j∉admissibleBases k :=
  UniformBlockDensity.gaps_of_zero_density (admissible_bases_zero_density k) L lower

end CubeCheck.Density

#print axioms CubeCheck.Density.few_simple_zero_density
#print axioms CubeCheck.Density.admissible_bases_zero_density
#print axioms CubeCheck.Density.arbitrarily_long_gaps

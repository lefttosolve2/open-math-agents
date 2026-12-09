import Research.UniformBlockDensity

/-! A weighted sieve on prime-square moduli. Each exceptional local residue
receives weight one half. The Chinese remainder theorem factors the average
over a complete period even when the exceptional primes vary with the input. -/

open Finset
open scoped Function BigOperators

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

namespace WeightedPrimeSieve

private noncomputable def weight {p : ℕ} (H : Finset (ZMod (p^2))) (x : ZMod (p^2)) : ℝ :=
  if x∈H then 1/2 else 1

private theorem weight_nonneg {p : ℕ} (H : Finset (ZMod (p^2))) (x : ZMod (p^2)) : 0 ≤ weight H x := by
  unfold weight; split <;> norm_num

private theorem weight_total {p : ℕ} (H : Finset (ZMod (p^2))) [NeZero (p^2)] :
    (∑ x : ZMod (p^2), weight H x) = (p^2:ℕ) - (H.card:ℝ)/2 := by
  classical
  have w (x : ZMod (p^2)) : weight H x = 1-(if x∈H then (1/2:ℝ) else 0) := by
    unfold weight; split <;> norm_num
  simp_rw [w]
  rw [sum_sub_distrib, sum_ite_mem]
  simp [div_eq_mul_inv]

private theorem few_weight (hits : ∀ p : Nat.Primes, Finset (ZMod (p.val^2))) (B : Finset Nat.Primes) (P : Finset ℕ) {n : ℕ}
    (pass : ∀ p∈B, (n:ZMod (p.val^2))∈hits p → p.val∈P) :
    (1/2:ℝ)^P.card ≤ ∏ i : ↥B, weight (hits i.val) (n:ZMod (i.val.val^2)) := by
  classical
  let H := univ.filter (fun i : ↥B => (n:ZMod (i.val.val^2)) ∈ hits i.val)
  have into (i : ↥H) : i.val.val.val ∈ P := by
    exact pass i.val.val i.val.property (mem_filter.mp i.property).2
  have scale : H.card ≤ P.card := by
    let f (i : ↥H) : ↥P := ⟨i.val.val.val,into i⟩
    have inj : Function.Injective f := by
      intro a b eq
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun v : ↥P => v.val) eq
    simpa using Fintype.card_le_of_injective f inj
  have product : (∏ i : ↥B, weight (hits i.val) (n:ZMod (i.val.val^2))) = (1/2:ℝ)^H.card := by
    simp [weight,prod_ite,H]
  rw [product]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) scale


theorem block (F : Set ℕ) (hits : ∀ p : Nat.Primes, Finset (ZMod (p.val^2)))
    (B : Finset Nat.Primes) (k b : ℕ)
    (localSize : ∀ p ∈ B, p.val-1 ≤ (hits p).card)
    (qualifies : ∀ n∈F, ∃ P : Finset ℕ, P.card≤k ∧ ∀ p∈B, (n:ZMod (p.val^2))∈hits p → p.val∈P) :
    (1/2:ℝ)^k * UniformBlockDensity.count F b (∏ p ∈ B, p.val^2) ≤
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
  let A := (range L).filter fun j => b+j∈F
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
  let W := fun x : (∀ i, ZMod (q i)) => ∏ i, weight (hits i.val) (x i)
  have bound (a : ↥A) : (1/2:ℝ)^k ≤ W (f a) := by
    obtain ⟨P,size,away⟩ := qualifies _ (mem_filter.mp a.property).2
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) size).trans (few_weight hits B P away)
  have proj : ∑ a : ↥A, W (f a) ≤ ∑ x, W x := calc
    _ = ∑ x ∈ univ.image f, W x := (sum_image (fun a _ b _ h => inj h)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => prod_nonneg (fun i _ => weight_nonneg _ _))
  have all : ∑ x, W x = ∏ i : ↥B, ∑ t : ZMod (q i), weight (hits i.val) t := by
    simpa only [W,Fintype.piFinset_univ] using (prod_univ_sum (fun i : ↥B => (univ : Finset (ZMod (q i))))
      (fun i t => weight (hits i.val) t)).symm
  change (1/2:ℝ)^k * (A.card:ℝ) ≤ _
  calc
    _ = ∑ _ : ↥A, (1/2:ℝ)^k := by simp [mul_comm]
    _ ≤ ∑ a : ↥A, W (f a) := sum_le_sum (fun a _ => bound a)
    _ ≤ ∑ x, W x := proj
    _ ≤ _ := by
      rw [all, ← prod_coe_sort B]
      apply prod_le_prod (fun i _ => sum_nonneg (fun x _ => weight_nonneg _ _))
      intro i _
      rw [weight_total]
      have size : ((i.val.val-1:ℕ):ℝ) ≤ (hits i.val).card := by exact_mod_cast localSize i.val i.property
      linarith


/-- A weighted prime-square sieve for a set whose elements can each encounter
at most k exceptional primes. It suffices to exhibit arbitrarily small finite
products over primes having at least p−1 obstructed classes modulo p². -/
theorem zero_density (F : Set ℕ) (hits : ∀ p : Nat.Primes, Finset (ZMod (p.val^2))) (k : ℕ)
    (decay : ∀ δ : ℝ, 0<δ → ∃ B : Finset Nat.Primes, (∀ p∈B, p.val-1≤(hits p).card) ∧
      (∏ p∈B, (1-((p:ℝ)-1)/(2*(p:ℝ)^2))) < δ)
    (qualifies : ∀ n∈F, ∃ P : Finset ℕ, P.card≤k ∧ ∀ p : Nat.Primes, (n:ZMod (p.val^2))∈hits p → p.val∈P) :
    UniformBlockDensity.ZeroDensity F := by
  intro ε ep
  let u := (1/2:ℝ)^k
  have up : 0<u := by dsimp [u]; positivity
  obtain ⟨B,size,small⟩ := decay _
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
  have bound (b : ℕ) : (UniformBlockDensity.count F b L : ℝ) ≤ ε/2*L := by
    have h := block F hits B k b size (by
      intro n hn
      obtain ⟨P,small,cover⟩ := qualifies n hn
      exact ⟨P,small,fun p _ => cover p⟩)
    rw [←normal] at h
    change u*_≤_ at h
    by_contra! bad
    have a := mul_lt_mul_of_pos_left bad up
    have c := mul_lt_mul_of_pos_left small realpos
    nlinarith only [a,c,h]
  let C := ⌊ε/2*(L:ℝ)⌋₊
  have cb (b : ℕ) : UniformBlockDensity.count F b L ≤ C := Nat.le_floor (bound b)
  refine ⟨L,fun b N long => (UniformBlockDensity.from_one_block lp cb b N long).trans ?_⟩
  have ratio : (C:ℝ)/L ≤ ε/2 := (div_le_iff₀ realpos).mpr (Nat.floor_le (by positivity))
  have z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ratio (zero_le_two)) (Nat.cast_nonneg N)
  linarith only [z]

end WeightedPrimeSieve

#print axioms WeightedPrimeSieve.zero_density

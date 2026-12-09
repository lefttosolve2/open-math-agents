import InertPrimeReciprocals
import TranslatedSieveBlocks
import Mathlib.NumberTheory.SumTwoSquares

/-!
# Bounded third coordinates have uniform density zero

For an inert prime `p ≡ 3 (mod 4)`, a sum of two squares cannot be a nonzero
multiple of `p` modulo `p²`. Its allowed fraction modulo `p²` is at most
`1 − (p−1)/p²`. The reciprocal sum over these primes diverges. Complete CRT
periods therefore have arbitrarily small allowed fractions, uniformly in the
interval start. Fixed finite unions of translates inherit the same property.
-/

open Finset
open scoped Function BigOperators Topology
namespace TernaryObstructions.BoundedCoordinate

private def forbidden (p : ℕ) : Finset (ZMod (p^2)) :=
  ((range (p-1)).image fun i => ((p*(i+1):ℕ) : ZMod (p^2)))

private theorem local_test {p : ℕ} (hp : p.Prime) (inert : p%4=3) :
    (forbidden p).card=p-1 ∧
    ∀ n : ℕ, (∃ x y : ℕ, n=x^2+y^2) → (n : ZMod (p^2)) ∉ forbidden p := by
  have small {i : ℕ} (hi : i∈range (p-1)) : p*(i+1)<p^2 := by
    have h := mem_range.mp hi
    rw [pow_two]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hp.pos
  constructor
  · rw [forbidden, card_image_iff.mpr, card_range]
    intro i hi j hj eq
    have h := (ZMod.natCast_eq_natCast_iff' (p*(i+1)) (p*(j+1)) (p^2)).mp eq
    rw [Nat.mod_eq_of_lt (small hi),Nat.mod_eq_of_lt (small hj)] at h
    exact Nat.add_right_cancel (Nat.mul_left_cancel hp.pos h)
  · intro n repr hit
    obtain ⟨i,hi,eq⟩ := mem_image.mp hit
    have congr := (ZMod.natCast_eq_natCast_iff (p*(i+1)) n (p^2)).mp eq
    have pdiv : p∣n := (congr.dvd_iff (dvd_pow_self p (by decide : 2≠0))).mp (dvd_mul_right ..)
    have low : ¬p^2∣n := fun h => (Nat.not_dvd_of_pos_of_lt (Nat.mul_pos hp.pos (by omega))
      (small hi)) ((congr.dvd_iff (dvd_refl _)).mpr h)
    have nz : n≠0 := fun h => low (h ▸ dvd_zero _)
    obtain ⟨k,hk⟩ := Nat.eq_sq_add_sq_iff.mp repr p (Nat.mem_primeFactors.mpr ⟨hp,pdiv,nz⟩) inert
    have first : 1 ≤ padicValNat p n :=
      (Nat.pow_dvd_iff_le_padicValNat hp.ne_one nz).mp (by simpa using pdiv)
    have last : ¬ 2 ≤ padicValNat p n := fun le =>
      low ((Nat.pow_dvd_iff_le_padicValNat hp.ne_one nz).mpr le)
    omega

/-- The set of sums of two squares has zero upper Banach density. -/
theorem two_squares_uniform_zero_density :
    ZeroDensity {n | ∃ x y : ℕ, n = x^2+y^2} := by
  classical
  intro ε pos
  obtain ⟨B,inert,mass⟩ := inert_mass (-2 * Real.log (ε/2))
  let q (i : B) := i.val.val ^ 2
  let instNe (i : B) : NeZero (q i) := ⟨(pow_pos i.val.property.pos 2).ne'⟩
  let allowed (i : B) : Finset (ZMod (q i)) := (forbidden i.val.val)ᶜ
  let L := ∏ i, q i
  let C := ∏ i, (allowed i).card
  have qi (i : B) : 0 < q i := pow_pos i.val.property.pos _
  have lp : 0<L := prod_pos fun i _ => qi i
  have cop : Pairwise (Nat.Coprime on q) := by
    intro i j hij
    have ne : i.val.val ≠ j.val.val := fun e => hij (Subtype.ext (Subtype.ext e))
    exact (((Nat.coprime_primes i.val.property j.val.property).mpr ne).pow_left 2).pow_right 2
  have block (b : ℕ) : count {n | ∃ x y : ℕ, n=x^2+y^2} b L ≤ C := by
    apply crt_block_bound q cop allowed
    intro n hn _ i
    exact mem_compl.mpr ((local_test i.val.property (inert i.val i.property)).2 n hn)
  have each (i : B) : ((allowed i).card : ℝ)/(q i) ≤ Real.exp (-(1/(i.val.val:ℝ))/2) := by
    let p := i.val.val
    have h : 2≤p := i.val.property.two_le
    have realH : (2:ℝ) ≤ p := by exact_mod_cast h
    have card : (allowed i).card = p^2-(p-1) := by
      simp only [allowed,card_compl,ZMod.card,q,(local_test i.val.property (inert i.val i.property)).1,p]
    have sub : p-1 ≤ p^2 := by nlinarith [Nat.sub_le p 1]
    change ((allowed i).card:ℝ)/(p^2:ℕ) ≤ _
    rw [card,Nat.cast_sub sub,Nat.cast_sub (show 1≤p by omega),Nat.cast_one,Nat.cast_pow]
    apply le_trans _ (Real.add_one_le_exp _)
    change ((p:ℝ)^2-((p:ℝ)-1))/(p:ℝ)^2 ≤ -(1/(p:ℝ))/2 + 1
    have pp : (0:ℝ)<p := by linarith
    field_simp
    nlinarith only [realH]
  have shrink : (C:ℝ)/L ≤ Real.exp (-(∑ i ∈ B, (1:ℝ)/i)/2) := calc
    _ = ∏ i : B, ((allowed i).card:ℝ)/(q i) := by
      simp [C,L,prod_div_distrib]
    _ ≤ ∏ i : B, Real.exp (-(1/(i.val.val:ℝ))/2) :=
      prod_le_prod (fun _ _ => by positivity) (fun i _ => each i)
    _ = _ := by rw [←Real.exp_sum,←sum_div,sum_neg_distrib,←sum_coe_sort B (fun q : Nat.Primes => (1:ℝ)/q)]
  have small : (C:ℝ)/L ≤ ε/2 := shrink.trans (by
    rw [← Real.exp_log (half_pos pos)]
    apply Real.exp_le_exp.mpr
    linarith only [mass])
  refine ⟨L,fun b N hN => (from_one_block lp block b N hN).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith only [small]) (Nat.cast_nonneg _)

/-- Any finite collection of fixed translates of the sums of two squares has
zero upper Banach density. -/
theorem finite_shifted_two_squares (S : Finset ℕ) :
    ZeroDensity {n | ∃ s ∈ S, ∃ x y : ℕ, n=x^2+y^2+s} := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro ε h
    exact ⟨0,fun b N _ => by simp [count]; positivity⟩
  | @insert s S _ ih =>
    have eq : {n | ∃ u ∈ insert s S, ∃ x y : ℕ, n=x^2+y^2+u} =
        {n | ∃ m ∈ ({n | ∃ x y : ℕ, n=x^2+y^2}:Set ℕ), n=m+s} ∪
        {n | ∃ u ∈ S, ∃ x y : ℕ, n=x^2+y^2+u} := by
      ext n
      simp only [Set.mem_ofPred_eq,mem_insert,Set.mem_union]
      constructor
      · rintro ⟨u, rfl|hs, x,y,e⟩
        · exact Or.inl ⟨x^2+y^2,⟨x,y,rfl⟩,e⟩
        · exact Or.inr ⟨u,hs,x,y,e⟩
      · rintro (⟨m,⟨x,y,rfl⟩,e⟩|⟨u,hs,x,y,e⟩)
        · exact ⟨s,Or.inl rfl,x,y,e⟩
        · exact ⟨u,Or.inr hs,x,y,e⟩
    rw [eq]
    exact (two_squares_uniform_zero_density.translate s).union ih

/-- For every fixed bound on the third coordinate, the ternary inputs it can
represent have zero upper Banach density. The coefficient may be arbitrary. -/
theorem bounded_coordinate_uniform_zero_density (c B : ℕ) :
    ZeroDensity {n | ∃ x y z : ℕ, z≤B ∧ n=x^2+y^2+c*z^2} := by
  classical
  convert finite_shifted_two_squares ((range (B+1)).image fun z => c*z^2) using 1
  ext n
  simp only [Set.mem_ofPred_eq,mem_image,mem_range]
  constructor
  · rintro ⟨x,y,z,h,e⟩
    exact ⟨c*z^2,⟨z,by omega,rfl⟩,x,y,e⟩
  · rintro ⟨s,⟨z,h,rfl⟩,x,y,e⟩
    exact ⟨x,y,z,by omega,e⟩

/-- The fraction of represented inputs tends to zero even when the interval
start is chosen as a function of its length. Setting `a := fun _ => 0` gives
the natural density at the coefficient `125`. -/
theorem bounded_coordinate_density_limit (c B : ℕ) (a : ℕ → ℕ) :
    Filter.Tendsto (fun N : ℕ =>
      (count {n | ∃ x y z : ℕ, z≤B ∧ n=x^2+y^2+c*z^2} (a N) N : ℝ) / N)
      Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε pos
  obtain ⟨L, bound⟩ := bounded_coordinate_uniform_zero_density c B _ (half_pos pos)
  refine ⟨max L 1,fun N hN => ?_⟩
  have posN : 0 < N := by omega
  have realN : (0:ℝ)<N := by exact_mod_cast posN
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  exact (div_lt_iff₀ realN).mpr <| (bound (a N) N ((le_max_left ..).trans hN)).trans_lt
    (mul_lt_mul_of_pos_right (half_lt_self pos) realN)

end TernaryObstructions.BoundedCoordinate

-- Credit: @sunidhiashtekar
import OMAStatements.S_arxiv_2209_09843

/-!
A quantitative obstruction for Letac's conjecture. The sum-of-squares identity and
difference-support argument are due to twinheterodox, Hexagon 2612.00827, Theorem 3.
The earlier MathOverflow 339137 reduction by @altock in PR 192960 uses the reflected product
to handle totally real factor coefficients. Here the integer gap in the two support
sizes gives a lower bound of one on the sum of the mean squared imaginary parts in any
counterexample, even when the conjugates are nonreal.
-/

namespace OMA.R_arxiv_2209_09843_R3
open Polynomial Finset OMA.S_arxiv_2209_09843

private theorem energy (p q : ℝ[X]) (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q.mirror).sum (fun _ c => c ^ 2) = (p * q).sum (fun _ c => c ^ 2) := by
  have hm : q.mirror ≠ 0 := mt mirror_eq_zero.mp hq
  rw [← coeff_mul_mirror, ← coeff_mul_mirror,
    natDegree_mul hp hm, natDegree_mul hp hq, natTrailingDegree_mul hp hm,
    natTrailingDegree_mul hp hq, mirror_natDegree, mirror_natTrailingDegree,
    mirror_mul_of_domain, mirror_mul_of_domain, mirror_mirror]
  congr 1
  ring

private theorem weightSum (p : ℝ[X]) : ∑ i ∈ p.support, p.coeff i = p.eval 1 := by
  rw [eval_eq_sum]
  simp [Polynomial.sum]

private theorem sum_one_coeff (p : ℝ[X]) (h : ZeroOne p) {n : ℕ} (hn : n ∈ p.support) :
    p.coeff n = 1 := (h n).resolve_left (mem_support_iff.mp hn)

theorem difference_variance (p q : ℝ[X]) (hp : p ≠ 0) (hq : q ≠ 0) (hc : ZeroOne (p*q)) :
    ∑ i ∈ (p*q.mirror).support, ((p*q.mirror).coeff i - 1)^2 =
      ((p*q.mirror).support.card : ℝ) - (p*q).support.card := by
  let d := p*q.mirror
  let c := p*q
  have mass : ∑ i ∈ d.support, d.coeff i = (c.support.card : ℝ) := by
    calc
      _ = d.eval 1 := weightSum _
      _ = c.eval 1 := by simp [d,c,eval_mul,mirror_eval_one]
      _ = ∑ i ∈ c.support, c.coeff i := (weightSum _).symm
      _ = _ := by simp [Finset.sum_congr rfl (fun i hi => sum_one_coeff c hc hi)]
  have sqmass : ∑ i ∈ d.support, (d.coeff i)^2 = (c.support.card : ℝ) := by
    calc
      _ = ∑ i ∈ c.support, (c.coeff i)^2 := energy p q hp hq
      _ = ∑ _i ∈ c.support, (1:ℝ) := Finset.sum_congr rfl fun i hi => by rw [sum_one_coeff c hc hi, one_pow]
      _ = _ := by simp
  change ∑ i ∈ d.support, (d.coeff i-1)^2 = (d.support.card:ℝ) - c.support.card
  simp_rw [show ∀ x:ℝ, (x-1)^2=x^2-2*x+1 by intro x;ring]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, mass, sqmass]
  simp
  ring

private theorem binary_disjoint (p q : ℝ[X]) (p0 : p.coeff 0=1) (q0 : q.coeff 0=1)
    (pp : ∀ i, 0 ≤ p.coeff i) (qp : ∀ i, 0 ≤ q.coeff i) (h : ZeroOne (p*q))
    (dis : ∀ i, i ≠ 0 → p.coeff i = 0 ∨ q.coeff i = 0) : ZeroOne p ∧ ZeroOne q := by
  suffices both : ∀ i, (p.coeff i=0 ∨ p.coeff i=1) ∧ (q.coeff i=0 ∨ q.coeff i=1) from
    ⟨fun i => (both i).1, fun i => (both i).2⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact ⟨Or.inr p0,Or.inr q0⟩
    | succ m =>
      let w (i : ℕ) : ℕ := if p.coeff (i+1) = 1 ∧ q.coeff (m-i) = 1 then 1 else 0
      have interior : ∀ i ∈ range m, p.coeff (i+1)*q.coeff (m-i) = (w i : ℝ) := by
        intro i hi
        have lt := mem_range.mp hi
        rcases (ih (i+1) (by omega)).1 with ha|ha <;>
          rcases (ih (m-i) (by omega)).2 with hb|hb <;> simp [w,ha,hb]
      have eqn : (p*q).coeff (m+1) =
          p.coeff (m+1) + q.coeff (m+1) + ((∑ i ∈ range m, w i : ℕ) : ℝ) := by
        rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.sum_range_succ, Finset.sum_range_succ']
        simp only [Nat.sub_self, q0, mul_one, Nat.sub_zero, p0, one_mul,
          Nat.succ_sub_succ_eq_sub, Nat.cast_sum]
        rw [Finset.sum_congr rfl interior]
        ring
      rcases dis (m+1) (by omega) with z|z <;> rcases h (m+1) with hz|hz <;>
        rw [z,hz] at eqn <;> have hp := pp (m+1) <;> have hq := qp (m+1) <;>
        cases hv : ∑ i ∈ range m, w i with
        | zero => rw [hv] at eqn; push_cast at eqn; constructor <;> first | (left; linarith) | (right; linarith)
        | succ a => rw [hv] at eqn; push_cast at eqn; have ha : (0:ℝ) ≤ a := by positivity
                    constructor <;> left <;> linarith

private theorem fair_of_central_bound (p q : ℝ[X]) (mp : p.Monic) (mq : q.Monic)
    (pp : ∀ i, 0 ≤ p.coeff i) (qp : ∀ i, 0 ≤ q.coeff i) (bc : ZeroOne (p*q))
    (cap : (p*q.mirror).coeff (p.natDegree+q.natTrailingDegree) ≤ 1) :
    ZeroOne p ∧ ZeroOne q := by
  classical
  have revpos (f : ℝ[X]) (hf : ∀ i, 0 ≤ f.coeff i) (i : ℕ) :
      0 ≤ f.reverse.coeff i := by rw [coeff_reverse]; apply hf
  have dis (i : ℕ) (hi : i ≠ 0) : p.reverse.coeff i = 0 ∨ q.reverse.coeff i = 0 := by
    by_contra! bad
    have bound (f : ℝ[X]) (h : f.reverse.coeff i ≠ 0) : i ≤ f.natDegree :=
      (le_natDegree_of_mem_supp _ (mem_support_iff.mpr h)).trans f.reverse_natDegree_le
    have ip := bound p bad.1
    have iq := bound q bad.2
    let a := p.natDegree
    let b := q.natTrailingDegree
    let s := Finset.HasAntidiagonal.antidiagonal (a+b)
    let cell (u : ℕ × ℕ) := p.coeff u.1 * q.mirror.coeff u.2
    have inn : (a,b) ∈ s := Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
    have pos (u : ℕ × ℕ) : 0 ≤ cell u :=
      mul_nonneg (pp _) (by rw [coeff_mirror]; apply qp)
    have top : cell (a,b) = 1 := by
      dsimp [cell,a,b]
      rw [coeff_mirror,revAt_le (by omega),Nat.add_sub_cancel,mp.leadingCoeff,mq.coeff_natDegree,mul_one]
    have near : (a-i,b+i) ∈ s.erase (a,b) := by
      apply Finset.mem_erase.mpr
      constructor
      · intro eqn
        have := congrArg Prod.snd eqn
        dsimp at this
        omega
      · apply Finset.HasAntidiagonal.mem_antidiagonal.mpr
        dsimp [a,b]
        omega
    have posnear : 0 < cell (a-i,b+i) := by
      dsimp [cell,a,b]
      rw [coeff_mirror,revAt_le (by omega),show q.natDegree+q.natTrailingDegree-(q.natTrailingDegree+i)=q.natDegree-i by omega]
      have hpp := bad.1
      rw [coeff_reverse,revAt_le ip] at hpp
      apply mul_pos
      · exact lt_of_le_of_ne (pp _) (Ne.symm hpp)
      · have hq := bad.2
        rw [coeff_reverse,revAt_le iq] at hq
        exact lt_of_le_of_ne (qp _) (Ne.symm hq)
    have lower := Finset.single_le_sum (f := cell) (fun u _ => pos u) near
    have split := Finset.sum_erase_add s cell inn
    rw [coeff_mul] at cap
    change (∑ u ∈ s, cell u) ≤ 1 at cap
    linarith
  have br : ZeroOne (p.reverse*q.reverse) := by
    intro i
    rw [← reverse_mul_of_domain,coeff_reverse]
    apply bc
  have h := binary_disjoint _ _ (by rw [coeff_zero_reverse]; exact mp)
    (by rw [coeff_zero_reverse]; exact mq) (revpos p pp) (revpos q qp) br dis
  have undo (f : ℝ[X]) (hf : ZeroOne f.reverse) : ZeroOne f := by
    intro i
    simpa only [coeff_reverse,revAt_invol] using hf (revAt f.natDegree i)
  exact ⟨undo _ h.1, undo _ h.2⟩

/-- The norm of a nonzero algebraic integer bounds the mean squared absolute
value of its conjugates, allowing nonreal embeddings. -/
def H1 : Prop :=
  let K := algebraicClosure ℚ ℝ
  letI : Algebra.IsIntegral ℚ K := ⟨fun x =>
    (isIntegral_algebraMap_iff (algebraMap K ℝ).injective).mp
      (mem_algebraicClosure_iff'.1 x.property)⟩
  let imaginaryMean (x : K) : ℝ :=
    let E := IntermediateField.adjoin ℚ ({x} : Set K)
    letI : FiniteDimensional ℚ E := IntermediateField.adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral (R := ℚ) x)
    (∑ σ : E →ₐ[ℚ] ℂ, (σ (IntermediateField.AdjoinSimple.gen ℚ x)).im ^ 2) /
      (Module.finrank ℚ E : ℝ)
  ∀ x : K, x ≠ 0 → IsIntegral ℤ x →
    1 ≤ (Algebra.normalizedTrace ℚ K (x^2) : ℝ) + 2 * imaginaryMean x

/-- Bound the total mean squared imaginary part of the centered nonunit
difference weights. Each mean is taken in the simple field of that weight. -/
def H2 : Prop :=
  let K := algebraicClosure ℚ ℝ
  letI : Algebra.IsIntegral ℚ K := ⟨fun x =>
    (isIntegral_algebraMap_iff (algebraMap K ℝ).injective).mp
      (mem_algebraicClosure_iff'.1 x.property)⟩
  let imaginaryMean (x : K) : ℝ :=
    let E := IntermediateField.adjoin ℚ ({x} : Set K)
    letI : FiniteDimensional ℚ E := IntermediateField.adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral (R := ℚ) x)
    (∑ σ : E →ₐ[ℚ] ℂ, (σ (IntermediateField.AdjoinSimple.gen ℚ x)).im ^ 2) /
      (Module.finrank ℚ E : ℝ)
  ∀ p q : ℝ[X], p.Monic → q.Monic →
    (∀ i, 0 ≤ p.coeff i) → (∀ i, 0 ≤ q.coeff i) → ZeroOne (p*q) →
    ∀ w : ℕ → K, (∀ i, (w i : ℝ) = (p*q.mirror).coeff i - 1) →
      let d := p*q.mirror
      ∑ i ∈ d.support \ d.support.filter (fun j => d.coeff j = 1), imaginaryMean (w i) < 1

-- Monic-divisor integrality, as in the existing arxiv-2209.09843.R1 reduction.
private theorem integral_factor (p q : ℝ[X]) (mp : p.Monic) (mq : q.Monic)
    (bc : ZeroOne (p*q)) (i : ℕ) : IsIntegral ℤ (p.coeff i) := by
  have liftable : p*q ∈ lifts (algebraMap ℤ ℝ) := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro j
    rcases bc j with h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
  obtain ⟨f,hf⟩ := (mem_lifts _).mp liftable
  have monic : f.Monic := monic_of_injective (FaithfulSMul.algebraMap_injective ℤ ℝ)
    (hf.symm ▸ mp.mul mq)
  exact isIntegral_coeff_of_dvd f p monic mp (hf.symm ▸ dvd_mul_right p q) i

private theorem reflected_integral (p q : ℝ[X]) (mp : p.Monic) (mq : q.Monic)
    (bc : ZeroOne (p*q)) (i : ℕ) : IsIntegral ℤ ((p*q.mirror).coeff i) := by
  rw [coeff_mul]
  apply IsIntegral.sum
  intro a _
  rw [coeff_mirror]
  exact (integral_factor p q mp mq bc _).mul
    (integral_factor q p mq mp (mul_comm p q ▸ bc) _)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2209_09843.main := by
  classical
  intro arithmetic bound p q mp mq pp qp bc
  apply fair_of_central_bound p q mp mq pp qp bc
  let d := p*q.mirror
  let c := p*q
  let k := p.natDegree + q.natTrailingDegree
  change d.coeff k ≤ 1
  by_contra! large
  let ones := d.support.filter (fun j => d.coeff j = 1)
  let rest := d.support \ ones
  have os : ones ⊆ d.support := Finset.filter_subset _ _
  have one_at (i) (hi : i ∈ ones) : d.coeff i = 1 := (Finset.mem_filter.mp hi).2
  have other (i) (hi : i ∈ rest) : d.coeff i ≠ 1 := by
    obtain ⟨hs,ho⟩ := Finset.mem_sdiff.mp hi
    exact fun h => ho (Finset.mem_filter.mpr ⟨hs,h⟩)
  have size : rest.card + ones.card = d.support.card := Finset.card_sdiff_add_card_eq_card os
  have at_k : k ∈ rest := Finset.mem_sdiff.mpr
    ⟨mem_support_iff.mpr (by linarith),fun h => large.ne' (one_at k h)⟩
  have pos (i) : 0 ≤ d.coeff i := by
    rw [show d = p*q.mirror from rfl, coeff_mul]
    exact Finset.sum_nonneg fun u _ => mul_nonneg (pp _) (by rw [coeff_mirror]; apply qp)
  have mass : ∑ i ∈ d.support, d.coeff i = (c.support.card : ℝ) := by
    calc
      _ = d.eval 1 := weightSum _
      _ = c.eval 1 := by simp [d,c,eval_mul,mirror_eval_one]
      _ = ∑ i ∈ c.support, c.coeff i := (weightSum _).symm
      _ = _ := by simp [Finset.sum_congr rfl (fun i hi => sum_one_coeff c bc hi)]
  have unit_mass : ∑ i ∈ ones, d.coeff i = (ones.card : ℝ) := by
    simp [Finset.sum_congr rfl one_at]
  have split := Finset.sum_sdiff (f := d.coeff) os
  rw [mass,unit_mass] at split
  have lower_mass := Finset.single_le_sum (f := d.coeff) (fun i _ => pos i) at_k
  change d.coeff k ≤ ∑ i ∈ d.support \ ones, d.coeff i at lower_mass
  have surplus : ones.card + 1 < c.support.card := by
    exact_mod_cast (show (ones.card:ℝ)+1 < c.support.card by linarith)
  let K := algebraicClosure ℚ ℝ
  letI : Algebra.IsIntegral ℚ K := ⟨fun x =>
    (isIntegral_algebraMap_iff (algebraMap K ℝ).injective).mp
      (mem_algebraicClosure_iff'.1 x.property)⟩
  let imaginaryMean (x : K) : ℝ :=
    let E := IntermediateField.adjoin ℚ ({x} : Set K)
    letI : FiniteDimensional ℚ E := IntermediateField.adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral (R := ℚ) x)
    (∑ σ : E →ₐ[ℚ] ℂ, (σ (IntermediateField.AdjoinSimple.gen ℚ x)).im ^ 2) /
      (Module.finrank ℚ E : ℝ)
  let x (i : ℕ) : K := ⟨d.coeff i - 1, mem_algebraicClosure_iff'.mpr
    (((reflected_integral p q mp mq bc i).sub isIntegral_one).tower_top (A := ℚ))⟩
  have sq' := difference_variance p q mp.ne_zero mq.ne_zero bc
  have unit_sq : ∑ i ∈ ones, (d.coeff i - 1)^2 = 0 := Finset.sum_eq_zero fun i hi => by simp [one_at i hi]
  have split_sq := Finset.sum_sdiff (f := fun i => (d.coeff i-1)^2) os
  rw [unit_sq,add_zero] at split_sq
  have energy' : ∑ i ∈ rest, x i ^ 2 = (d.support.card : K) - c.support.card := by
    apply (algebraMap K ℝ).injective
    simp only [map_sum, _root_.map_pow, map_sub, map_natCast]
    exact split_sq.trans sq'
  let L := Algebra.normalizedTrace ℚ K
  have natTrace (n : ℕ) : L (n : K) = (n:ℚ) := by
    rw [show (n:K) = algebraMap ℚ K (n:ℚ) by simp]
    exact Algebra.normalizedTrace_algebraMap_apply_eq_self _ _ _
  have tr := congrArg L energy'
  rw [map_sum,map_sub,natTrace,natTrace] at tr
  have tr' : ∑ i ∈ rest, (L (x i ^ 2) : ℝ) =
      (d.support.card : ℝ) - c.support.card := by exact_mod_cast tr
  have lower (i) (hi : i ∈ rest) : 1 ≤ (L (x i ^ 2) : ℝ) + 2 * imaginaryMean (x i) := by
    apply arithmetic
    · intro z
      have zz := congrArg Subtype.val z
      exact other i hi (sub_eq_zero.mp zz)
    · apply (isIntegral_algebraMap_iff (algebraMap K ℝ).injective).mp
      exact (reflected_integral p q mp mq bc i).sub isIntegral_one
  have agg := Finset.sum_le_sum lower
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, tr'] at agg
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at agg
  have small := bound p q mp mq pp qp bc x (fun _ => rfl)
  change ∑ i ∈ rest, imaginaryMean (x i) < 1 at small
  have counts : (rest.card:ℝ) + ones.card = d.support.card := by exact_mod_cast size
  have jump : (ones.card:ℝ) + 2 ≤ c.support.card := by
    exact_mod_cast (show ones.card + 2 ≤ c.support.card by omega)
  linarith

end OMA.R_arxiv_2209_09843_R3

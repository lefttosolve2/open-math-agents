import OMAStatements.S_mo_379228
import Mathlib

/-- Shift of a bounded continuous function on the integers. -/
def OMA.sh379228 (e : BoundedContinuousFunction ℤ ℝ) (k : ℤ) : BoundedContinuousFunction ℤ ℝ :=
  e.compContinuous ⟨fun x => x + k, continuous_of_discreteTopology⟩

theorem OMA.sh379228_apply (e : BoundedContinuousFunction ℤ ℝ) (k x : ℤ) :
    OMA.sh379228 e k x = e (x + k) := rfl

theorem OMA.bcf_sum_apply379228 {ι : Type} (s : Finset ι)
    (f : ι → BoundedContinuousFunction ℤ ℝ) (x : ℤ) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_379228.main := by
  intro L hpos hshift hone
  have hmono : ∀ f g : BoundedContinuousFunction ℤ ℝ, (∀ x, f x ≤ g x) → L f ≤ L g := by
    intro f g h
    have h1 : 0 ≤ L (g - f) := hpos (g - f) (fun x => by
      rw [BoundedContinuousFunction.sub_apply]
      exact sub_nonneg.mpr (h x))
    rw [map_sub] at h1
    linarith
  have hsh : ∀ (e : BoundedContinuousFunction ℤ ℝ) (k : ℤ), L (OMA.sh379228 e k) = L e := by
    intro e k
    exact hshift e (OMA.sh379228 e k) k (fun x => rfl)
  refine ⟨?_, ?_⟩
  · intro e he
    have h1 : e + OMA.sh379228 e 1 = 1 := by
      ext x
      simp only [BoundedContinuousFunction.coe_add, Pi.add_apply,
        BoundedContinuousFunction.coe_one, Pi.one_apply, OMA.sh379228_apply]
      rw [he, he]
      by_cases hx : Even x
      · have hx1 : ¬ Even (x + 1) := by
          rw [Int.even_add_one]
          exact not_not.mpr hx
        simp [hx, hx1]
      · have hx1 : Even (x + 1) := by
          rw [Int.even_add_one]
          exact hx
        simp [hx, hx1]
    have h2 : L e + L (OMA.sh379228 e 1) = 1 := by
      rw [← map_add, h1, hone]
    rw [hsh] at h2
    linarith
  · intro S e he
    have h0 : 0 ≤ L e := hpos e (fun x => by
      rw [he]
      split_ifs <;> norm_num)
    obtain ⟨K, hKpos, hK⟩ : ∃ K : ℤ, 0 < K ∧ ∀ x ∈ S, ∀ y ∈ S, |x - y| < K := by
      refine ⟨2 * (∑ x ∈ S, |x|) + 1, ?_, ?_⟩
      · have hs : 0 ≤ ∑ x ∈ S, |x| := Finset.sum_nonneg (fun x _ => abs_nonneg x)
        linarith
      · intro x hx y hy
        have hx' : |x| ≤ ∑ z ∈ S, |z| :=
          Finset.single_le_sum (f := fun z => |z|) (fun z _ => abs_nonneg z) hx
        have hy' : |y| ≤ ∑ z ∈ S, |z| :=
          Finset.single_le_sum (f := fun z => |z|) (fun z _ => abs_nonneg z) hy
        have hx1 := le_abs_self x
        have hx2 := neg_abs_le x
        have hy1 := le_abs_self y
        have hy2 := neg_abs_le y
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hN : ∀ N : ℕ, (N : ℝ) * L e ≤ 1 := by
      intro N
      have hg : L (∑ i ∈ Finset.range N, OMA.sh379228 e ((i : ℤ) * K)) = (N : ℝ) * L e := by
        rw [map_sum]
        simp [hsh]
      rw [← hg, ← hone]
      apply hmono
      intro x
      rw [OMA.bcf_sum_apply379228, BoundedContinuousFunction.coe_one, Pi.one_apply]
      simp only [OMA.sh379228_apply, he]
      rw [Finset.sum_boole]
      have hcard : ((Finset.range N).filter (fun i : ℕ => x + (i : ℤ) * K ∈ S)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro i hi j hj
        rw [Finset.mem_filter] at hi hj
        by_contra hij
        have h := hK _ hi.2 _ hj.2
        have h' : x + (i : ℤ) * K - (x + (j : ℤ) * K) = ((i : ℤ) - j) * K := by ring
        rw [h', abs_mul, abs_of_pos hKpos] at h
        have h1 : (1 : ℤ) ≤ |(i : ℤ) - j| := by
          apply Int.one_le_abs
          intro h0
          apply hij
          omega
        nlinarith
      exact_mod_cast hcard
    by_contra hne
    have hpos' : 0 < L e := lt_of_le_of_ne h0 (Ne.symm hne)
    obtain ⟨N, hN'⟩ := exists_nat_gt (1 / L e)
    have hN2 := hN N
    rw [div_lt_iff₀ hpos'] at hN'
    linarith

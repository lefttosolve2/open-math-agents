import OMAStatements.S_mo_182674
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_182674
open scoped Matrix
namespace PeriodCoefficients
variable {K : Type} [Field K] [Algebra ℚ K] {d : ℕ} (x : ℕ → K)
  (σ : Mask d → K →ₐ[ℚ] K)

def evaluation : Matrix (Mask d) (Mask d) K :=
  Matrix.of fun q S => ∏ i ∈ S, σ q (x (i.val+1))

def weights : Matrix (Mask d) (Mask d) K :=
  Matrix.of fun S p => weight x S (σ p)

/-- At the first disagreement two conjugates solve the same quadratic. -/
lemma split (h0 : x 0 = -1)
    (hprod : ∀ i < d, constantTerm x i ∈ Algebra.adjoin ℚ (x '' Set.Iic i))
    (p q : Mask d) (hd : ∃ i : Fin d, σ p (x (i.val+1)) ≠ σ q (x (i.val+1))) :
    ∃ i : Fin d, σ q (x (i.val+1)) = σ p (sibling x i.val) := by
  classical
  let T := Finset.univ.filter (fun j : Fin d =>
    σ p (x (j.val+1)) ≠ σ q (x (j.val+1)))
  have ht : T.Nonempty := by simpa [T, Finset.Nonempty] using hd
  let i := T.min' ht
  have hi : σ p (x (i.val+1)) ≠ σ q (x (i.val+1)) :=
    (Finset.mem_filter.mp (Finset.min'_mem T ht)).2
  have hprev (j : ℕ) (hj : j ≤ i.val) : σ p (x j) = σ q (x j) := by
    cases j with
    | zero => simp [h0]
    | succ j =>
      by_contra h
      have hle : i ≤ (⟨j, lt_of_lt_of_le hj (le_of_lt i.isLt)⟩ : Fin d) := by
        exact Finset.min'_le T (⟨j, Nat.lt_trans hj i.isLt⟩ : Fin d)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact (not_le.mpr (show j < i.val from hj)) hle
  have hs : Set.EqOn (σ p) (σ q) (x '' Set.Iic i.val) := by
    rintro _ ⟨j, hj, rfl⟩
    exact hprev j hj
  have he := AlgHom.eqOn_adjoin_iff.mpr hs (hprod i.val i.isLt)
  simp only [constantTerm, sibling, map_mul, map_sub, ← hprev i.val le_rfl] at he
  refine ⟨i, ?_⟩
  rw [sibling, map_sub]
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hi)
  linear_combination -he
/-- Expanding the product of linear factors gives a delta function on branches. -/
lemma interpolation (h0 : x 0 = -1)
    (hsep : ∀ i < d, x (i+1) ≠ sibling x i)
    (hprod : ∀ i < d, constantTerm x i ∈ Algebra.adjoin ℚ (x '' Set.Iic i))
    (hd : ∀ p q, p ≠ q → ∃ i : Fin d, σ p (x (i.val+1)) ≠ σ q (x (i.val+1))) :
    evaluation x σ * weights x σ = 1 := by
  ext q p
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [evaluation, weights, Matrix.of_apply, weight, div_eq_mul_inv]
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, ← div_eq_mul_inv]
  rw [← Fintype.prod_add (fun i : Fin d => σ q (x (i.val + 1)))
    (fun i => -σ p (sibling x i.val))]
  simp only [← sub_eq_add_neg]
  by_cases h : q = p
  · subst q
    rw [if_pos rfl]
    apply div_self
    apply Finset.prod_ne_zero_iff.mpr
    exact fun i _ => sub_ne_zero.mpr ((σ p).injective.ne (hsep i.val i.isLt))
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := split x σ h0 hprod p q (hd p q (Ne.symm h))
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hi), zero_div]

lemma evaluate (c : Mask d → ℚ) (p : Mask d) :
    (evaluation x σ *ᵥ fun S => algebraMap ℚ K (c S)) p = σ p (expansion x c) := by
  simp [Matrix.mulVec, dotProduct, evaluation, expansion, map_sum, map_prod]

end PeriodCoefficients
open PeriodCoefficients

lemma PeriodCoefficients.coefficients {K : Type} [Field K] [Algebra ℚ K] {d : ℕ} (x : ℕ → K)
    (σ : Mask d → K →ₐ[ℚ] K) (h0 : x 0 = -1) (hsep : ∀ i < d, x (i+1) ≠ sibling x i)
    (hprod : ∀ i < d, constantTerm x i ∈ Algebra.adjoin ℚ (x '' Set.Iic i))
    (hd : ∀ p q, p ≠ q → ∃ i : Fin d, σ p (x (i.val+1)) ≠ σ q (x (i.val+1)))
    (c : Mask d → ℚ) : expansion x c = constantTerm x d ↔
      ∀ S, algebraMap ℚ K (c S) = formula x σ S := by
  have hM := interpolation x σ h0 hsep hprod hd
  let v : Mask d → K := fun S => algebraMap ℚ K (c S)
  let w : Mask d → K := fun p => σ p (constantTerm x d)
  change expansion x c = constantTerm x d ↔ ∀ S, v S = (weights x σ *ᵥ w) S
  constructor
  · intro he
    have h : evaluation x σ *ᵥ v = w := by
      ext p
      exact (evaluate x σ c p).trans (congrArg (σ p) he)
    rw [← h, Matrix.mulVec_mulVec, mul_eq_one_comm.mp hM, Matrix.one_mulVec]
    exact fun _ => rfl
  · intro h
    have hv : v = weights x σ *ᵥ w := funext h
    apply (σ ∅).injective
    change σ ∅ (expansion x c) = σ ∅ (constantTerm x d)
    rw [← evaluate x σ c ∅]
    change (evaluation x σ *ᵥ v) ∅ = w ∅
    rw [hv, Matrix.mulVec_mulVec, hM, Matrix.one_mulVec]


namespace PeriodCoefficients
variable {K : Type} [Field K] [Algebra ℚ K] (x : ℕ → K) (d : ℕ)

def represent (y : K) : Prop := ∃ c : Mask d → ℚ, expansion x c = y

lemma oneTerm (S : Mask d) (r : ℚ) :
    represent x d ((∏ i ∈ S, x (i.val+1)) * algebraMap ℚ K r) := by
  refine ⟨fun T => if T = S then r else 0, ?_⟩
  simp [expansion, apply_ite (algebraMap ℚ K), mul_ite]

lemma plus {u v : K} (hu : represent x d u) (hv : represent x d v) :
    represent x d (u+v) := by
  obtain ⟨c, rfl⟩ := hu
  obtain ⟨e, rfl⟩ := hv
  refine ⟨fun S => c S + e S, ?_⟩
  simp only [expansion, map_add, mul_add, Finset.sum_add_distrib]

lemma many {α : Type} (t : Finset α) (f : α → K) (h : ∀ i, represent x d (f i)) :
    represent x d (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using oneTerm x d ∅ 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact plus x d (h a) ih

lemma lift {u v : K} (hu : represent x d u) (hv : represent x d v) :
    represent x (d+1) (u + v * x (d+1)) := by
  obtain ⟨c, rfl⟩ := hu
  obtain ⟨e, rfl⟩ := hv
  unfold expansion
  rw [Finset.sum_mul]
  apply plus
  · apply many
    intro S
    have h := oneTerm x (d+1) (S.map Fin.castSuccEmb) (c S)
    rw [Finset.prod_map] at h
    exact h
  · apply many
    intro S
    have hn : Fin.last d ∉ S.map Fin.castSuccEmb := by
      intro hm
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hm
      exact (Fin.castSucc_lt_last j).ne hj
    have h := oneTerm x (d+1) (insert (Fin.last d) (S.map Fin.castSuccEmb)) (e S)
    rw [Finset.prod_insert hn, Finset.prod_map, mul_assoc, mul_comm (x _)] at h
    exact h

/-- Reduce a polynomial to degree at most one in the last generator. -/
lemma reduceStep (hc : constantTerm x d ∈ Algebra.adjoin ℚ (x '' Set.Iic d))
    {z : K} (hz : z ∈ Algebra.adjoin ℚ (x '' Set.Iic (d+1))) :
    ∃ u ∈ Algebra.adjoin ℚ (x '' Set.Iic d), ∃ v ∈ Algebra.adjoin ℚ (x '' Set.Iic d),
      z = u + v * x (d+1) := by
  let A := Algebra.adjoin ℚ (x '' Set.Iic d)
  have hs : x d ∈ A := Algebra.subset_adjoin ⟨d, Set.mem_Iic.mpr le_rfl, rfl⟩
  induction hz using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨i, hi, rfl⟩ := ha
    rcases (show i ≤ d+1 from hi).eq_or_lt with h | h
    · exact ⟨0, A.zero_mem, 1, A.one_mem, by simp [h]⟩
    · have hm : x i ∈ A := Algebra.subset_adjoin ⟨i, Set.mem_Iic.mpr (Nat.le_of_lt_succ h), rfl⟩
      exact ⟨_, hm, 0, A.zero_mem, by simp⟩
  | algebraMap r => exact ⟨_, A.algebraMap_mem r, 0, A.zero_mem, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨u, hu, v, hv, rfl⟩ := ha
    obtain ⟨r, hr, s, hs', rfl⟩ := hb
    exact ⟨_, A.add_mem hu hr, _, A.add_mem hv hs', by ring⟩
  | mul a b _ _ ha hb =>
    obtain ⟨u, hu, v, hv, rfl⟩ := ha
    obtain ⟨r, hr, s, hs', rfl⟩ := hb
    refine ⟨_, A.sub_mem (A.mul_mem hu hr) (A.mul_mem (A.mul_mem hv hs') hc), _,
      A.add_mem (A.add_mem (A.mul_mem hu hs') (A.mul_mem hv hr)) (A.mul_mem (A.mul_mem hv hs') hs), ?_⟩
    unfold constantTerm sibling
    ring

/-- Iteration yields a rational expansion in squarefree monomials. -/
lemma existsCoeff (h0 : x 0 = -1)
    (hc : ∀ i < d, constantTerm x i ∈ Algebra.adjoin ℚ (x '' Set.Iic i))
    {z : K} (hz : z ∈ Algebra.adjoin ℚ (x '' Set.Iic d)) : represent x d z := by
  induction d generalizing z with
  | zero =>
    have he : ∃ q : ℚ, z = algebraMap ℚ K q := by
      induction hz using Algebra.adjoin_induction with
      | mem a ha =>
        obtain ⟨i, hi, rfl⟩ := ha
        have he : i = 0 := Nat.eq_zero_of_le_zero hi
        exact ⟨-1, by simp [he, h0]⟩
      | algebraMap r => exact ⟨r, rfl⟩
      | add a b _ _ ha hb =>
        obtain ⟨u, rfl⟩ := ha
        obtain ⟨v, rfl⟩ := hb
        exact ⟨u+v, (map_add _ u v).symm⟩
      | mul a b _ _ ha hb =>
        obtain ⟨u, rfl⟩ := ha
        obtain ⟨v, rfl⟩ := hb
        exact ⟨u*v, (map_mul _ u v).symm⟩
    obtain ⟨q, rfl⟩ := he
    simpa using oneTerm x 0 ∅ q
  | succ d ih =>
    obtain ⟨u, hu, v, hv, rfl⟩ := reduceStep x d (hc d (Nat.lt_succ_self d)) hz
    have hc' : ∀ i < d, constantTerm x i ∈ Algebra.adjoin ℚ (x '' Set.Iic i) :=
      fun i hi => hc i (Nat.lt_succ_of_lt hi)
    exact lift x d (ih hc' hu) (ih hc' hv)

end PeriodCoefficients

theorem OMA.solution : type_of% @OMA.S_mo_182674.main := by
  intro K _ _ d x σ h0 hsep hc hd
  have hprod : ∀ i < d, constantTerm x i ∈ Algebra.adjoin ℚ (x '' Set.Iic i) :=
    fun i hi => hc i hi.le
  have hh := coefficients x σ h0 hsep hprod hd
  refine ⟨?_, hh⟩
  obtain ⟨c, h⟩ := existsCoeff x d h0 hprod (hc d le_rfl)
  refine ⟨c, h, ?_⟩
  intro b hb
  funext S
  exact (algebraMap ℚ K).injective (((hh b).mp hb S).trans ((hh c).mp h S).symm)

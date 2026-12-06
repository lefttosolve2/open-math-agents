import OMAStatements.S_mo_291273
import Mathlib

open scoped BigOperators Matrix
open OMA.S_mo_291273
theorem OMA.sqle {ι : Type*} [Fintype ι] (w f : ι → ℝ) (hw : ∀ j, 0 ≤ w j) (h1 : ∑ j, w j = 1) :
    (∑ j, w j * f j) ^ 2 ≤ ∑ j, w j * f j ^ 2 := by
  have := (even_two.convexOn_pow (𝕜 := ℝ)).map_sum_le (t := Finset.univ) (w := w) (p := f)
    (fun j _ => hw j) h1 (fun j _ => Set.mem_univ _)
  simpa [smul_eq_mul] using this

theorem OMA.contr {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ) (π : ι → ℝ)
    (hP : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1) (hπ : ∀ i, 0 ≤ π i)
    (hst : ∀ j, ∑ i, π i * P i j = π j) (f : ι → ℝ) :
    energy π (P *ᵥ f) ≤ energy π f := by
  unfold energy
  calc ∑ i, π i * (P *ᵥ f) i ^ 2 ≤ ∑ i, π i * ∑ j, P i j * f j ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (hπ i)
        simp only [Matrix.mulVec, dotProduct]
        exact OMA.sqle (P i) f (hP i) (hrow i)
    _ = ∑ j, (∑ i, π i * P i j) * f j ^ 2 := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ j, π j * f j ^ 2 := by simp only [hst]

theorem OMA.contrk {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ) (π : ι → ℝ)
    (hP : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1) (hπ : ∀ i, 0 ≤ π i)
    (hst : ∀ j, ∑ i, π i * P i j = π j) (k : ℕ) (f : ι → ℝ) :
    energy π ((P ^ k) *ᵥ f) ≤ energy π f := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact (OMA.contr P π hP hrow hπ hst _).trans ih

theorem OMA.sup_bounds {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ) (π : ι → ℝ)
    (hP : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1) (hπ : ∀ i, 0 ≤ π i)
    (hst : ∀ j, ∑ i, π i * P i j = π j) (k : ℕ) :
    0 ≤ sSup (rayleighValues P π k) ∧ sSup (rayleighValues P π k) ≤ 1 := by
  have hb : ∀ a ∈ rayleighValues P π k, a ≤ 1 := by
    rintro a (rfl | ⟨f, _, hf, rfl⟩)
    · norm_num
    · rw [← hf]; exact OMA.contrk P π hP hrow hπ hst k f
  have h0 : (0:ℝ) ∈ rayleighValues P π k := Or.inl rfl
  exact ⟨le_csSup ⟨1, hb⟩ h0, csSup_le ⟨0, h0⟩ hb⟩

theorem OMA.gap_bounds {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ) (π : ι → ℝ)
    (hP : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1) (hπ : ∀ i, 0 ≤ π i)
    (hst : ∀ j, ∑ i, π i * P i j = π j) (k : ℕ) :
    0 ≤ gapRatio P π k ∧ gapRatio P π k ≤ 1 / ((k:ℝ) + 1) := by
  obtain ⟨h1, h2⟩ := OMA.sup_bounds P π hP hrow hπ hst (k+1)
  unfold gapRatio
  have hk : (0:ℝ) < (k:ℝ) + 1 := by positivity
  constructor
  · apply div_nonneg <;> linarith
  · apply div_le_div_of_nonneg_right _ hk.le; linarith

theorem OMA.solution : type_of% @OMA.S_mo_291273.main := by
  intro ι _ _ P π hP hrow hπ _ hst K
  have hπ' : ∀ i, 0 ≤ π i := fun i => (hπ i).le
  have gb := OMA.gap_bounds P π hP hrow hπ' hst
  have rb : BddAbove (Set.range (gapRatio P π)) := ⟨1, by
    rintro _ ⟨k, rfl⟩
    refine (gb k).2.trans ?_
    rw [div_le_one (by positivity)]; have : (0:ℝ) ≤ k := k.cast_nonneg; linarith⟩
  set T := {a | a = 0 ∨ ∃ k < K, a = gapRatio P π k} with hT
  have Tfin : T.Finite := by
    have : T ⊆ insert 0 ((fun k => gapRatio P π k) '' (Set.Iio K)) := by
      rintro a (rfl | ⟨k, hk, rfl⟩)
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨k, hk, rfl⟩
    exact ((Set.finite_Iio K).image _).insert 0 |>.subset this
  have T0 : (0:ℝ) ∈ T := Or.inl rfl
  have Tge : 0 ≤ truncatedGap P π K := le_csSup Tfin.bddAbove T0
  have pge : 0 ≤ pseudoGap P π := (gb 0).1.trans (le_csSup rb ⟨0, rfl⟩)
  constructor
  · apply csSup_le ⟨0, T0⟩
    rintro a (rfl | ⟨k, _, rfl⟩)
    · exact pge
    · exact le_csSup rb ⟨k, rfl⟩
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨k, rfl⟩
    by_cases hk : k < K
    · have : gapRatio P π k ≤ truncatedGap P π K := le_csSup Tfin.bddAbove (Or.inr ⟨k, hk, rfl⟩)
      have : (0:ℝ) ≤ 1 / ((K:ℝ)+1) := by positivity
      linarith
    · push_neg at hk
      have : 1 / ((k:ℝ)+1) ≤ 1 / ((K:ℝ)+1) := by
        apply one_div_le_one_div_of_le (by positivity)
        have : (K:ℝ) ≤ k := by exact_mod_cast hk
        linarith
      linarith [(gb k).2]

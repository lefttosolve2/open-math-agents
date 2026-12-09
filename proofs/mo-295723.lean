import OMAStatements.S_mo_295723
import Mathlib

namespace OMA.S_mo_295723

open MvPolynomial
open scoped BigOperators

abbrev EntryPolynomials (m n : ℕ) := MvPolynomial (Fin m × Fin n) ℂ
abbrev FactorPolynomials (m n : ℕ) := MvPolynomial (Fin m ⊕ Fin n) ℂ

noncomputable def cutVariable {m n : ℕ} (r s : ℕ) : Fin m ⊕ Fin n → FactorPolynomials m n
  | .inl i => if (i : ℕ) < r then X (.inl i) else 0
  | .inr j => if (j : ℕ) < s then X (.inr j) else 0

/-- Send each entry variable to the product of its row and column variables,
with all entries outside the given rectangle sent to zero. -/
noncomputable def rectangleSubstitution (m n r s : ℕ) :
    EntryPolynomials m n →ₐ[ℂ] FactorPolynomials m n :=
  aeval fun p => cutVariable r s (.inl p.1) * cutVariable r s (.inr p.2)

noncomputable def rectangleIdeal (m n r s : ℕ) : Ideal (EntryPolynomials m n) :=
  RingHom.ker (rectangleSubstitution m n r s).toRingHom

theorem rectangleIdeal_isPrime (m n r s : ℕ) : (rectangleIdeal m n r s).IsPrime :=
  RingHom.ker_isPrime (rectangleSubstitution m n r s).toRingHom

theorem aeval_cutVariable {m n r s r' s' : ℕ} (hr : r' ≤ r) (hs : s' ≤ s)
    (v : Fin m ⊕ Fin n) :
    aeval (cutVariable r' s') (cutVariable r s v) = cutVariable r' s' v := by
  cases v with
  | inl i =>
      by_cases hi : (i : ℕ) < r
      · simp only [cutVariable, if_pos hi, aeval_X]
      · have hi' : ¬ (i : ℕ) < r' := fun h => hi (h.trans_le hr)
        simp [cutVariable, hi, hi']
  | inr j =>
      by_cases hj : (j : ℕ) < s
      · simp only [cutVariable, if_pos hj, aeval_X]
      · have hj' : ¬ (j : ℕ) < s' := fun h => hj (h.trans_le hs)
        simp [cutVariable, hj, hj']

theorem rectangleSubstitution_comp {m n r s r' s' : ℕ} (hr : r' ≤ r) (hs : s' ≤ s) :
    (aeval (cutVariable r' s')).comp (rectangleSubstitution m n r s) =
      rectangleSubstitution m n r' s' := by
  ext p
  simp only [AlgHom.comp_apply, rectangleSubstitution, aeval_X, map_mul,
    aeval_cutVariable hr hs]

theorem rectangleIdeal_le {m n r s r' s' : ℕ} (hr : r' ≤ r) (hs : s' ≤ s) :
    rectangleIdeal m n r s ≤ rectangleIdeal m n r' s' := by
  intro p hp
  change rectangleSubstitution m n r s p = 0 at hp
  change rectangleSubstitution m n r' s' p = 0
  rw [← rectangleSubstitution_comp hr hs, AlgHom.comp_apply, hp, map_zero]

theorem entry_mem_rectangleIdeal {m n r s : ℕ} (i : Fin m) (j : Fin n) :
    X (i, j) ∈ rectangleIdeal m n r s ↔ ¬ ((i : ℕ) < r ∧ (j : ℕ) < s) := by
  change rectangleSubstitution m n r s (X (i, j)) = 0 ↔ _
  by_cases hi : (i : ℕ) < r <;> by_cases hj : (j : ℕ) < s <;>
    simp [rectangleSubstitution, cutVariable, hi, hj, X_ne_zero, mul_eq_zero]

theorem rectangleIdeal_lt {m n r s r' s' : ℕ} (hr : r' ≤ r) (hs : s' ≤ s)
    (i : Fin m) (j : Fin n) (hi : (i : ℕ) < r) (hj : (j : ℕ) < s)
    (hcut : ¬ ((i : ℕ) < r' ∧ (j : ℕ) < s')) :
    rectangleIdeal m n r s < rectangleIdeal m n r' s' := by
  refine lt_of_le_not_ge (rectangleIdeal_le hr hs) fun h => ?_
  exact (entry_mem_rectangleIdeal i j).mp (h ((entry_mem_rectangleIdeal i j).mpr hcut)) ⟨hi, hj⟩

abbrev RankOneRing (m n : ℕ) := EntryPolynomials m n ⧸ rectangleIdeal m n m n

noncomputable def quotientRectangle (m n r s : ℕ) : Ideal (RankOneRing m n) :=
  (rectangleIdeal m n r s).map (Ideal.Quotient.mk (rectangleIdeal m n m n))

theorem quotientRectangle_isPrime {m n r s : ℕ} (hr : r ≤ m) (hs : s ≤ n) :
    (quotientRectangle m n r s).IsPrime := by
  have := rectangleIdeal_isPrime m n r s
  exact Ideal.isPrime_map_quotientMk_of_isPrime (rectangleIdeal_le hr hs)

theorem quotientRectangle_lt {m n r s r' s' : ℕ}
    (hr : r ≤ m) (hs : s ≤ n) (hr' : r' ≤ m) (hs' : s' ≤ n)
    (h : rectangleIdeal m n r s < rectangleIdeal m n r' s') :
    quotientRectangle m n r s < quotientRectangle m n r' s' := by
  refine lt_of_le_not_ge (Ideal.map_mono h.le) fun hback => ?_
  have hcomap := Ideal.comap_mono (f := Ideal.Quotient.mk (rectangleIdeal m n m n)) hback
  change (quotientRectangle m n r' s').comap _ ≤ (quotientRectangle m n r s).comap _ at hcomap
  unfold quotientRectangle at hcomap
  rw [Ideal.comap_map_mk (rectangleIdeal_le hr' hs'),
    Ideal.comap_map_mk (rectangleIdeal_le hr hs)] at hcomap
  exact h.not_ge hcomap

theorem height_le_along_chain {R : Type*} [CommRing R]
    (p : ℕ → Ideal R) (prime : ∀ i, (p i).IsPrime) (t : ℕ)
    (step : ∀ i < t, p i < p (i + 1)) :
    (p 0).height + (t : ℕ∞) ≤ (p t).height := by
  induction t with
  | zero => simp
  | succ t ih =>
      have bound := ih fun i hi => step i (Nat.lt_succ_of_lt hi)
      have := prime t
      have := prime (t + 1)
      calc
        (p 0).height + ((t + 1 : ℕ) : ℕ∞) = ((p 0).height + (t : ℕ∞)) + 1 := by
          push_cast
          rw [add_assoc]
        _ ≤ (p t).height + 1 := add_le_add bound le_rfl
        _ ≤ (p (t + 1)).height :=
          Ideal.height_add_one_le_of_lt_of_isPrime (step t (Nat.lt_succ_self t))

/-- Removing rows, then columns, then the last entry gives a chain through the origin
ideal in the coordinate ring of the rank-at-most-one cone. -/
theorem height_origin {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ((m + n - 1 : ℕ) : ℕ∞) ≤ (quotientRectangle m n 0 1).height := by
  have hrows :
      (quotientRectangle m n m n).height + ((m - 1 : ℕ) : ℕ∞) ≤
        (quotientRectangle m n 1 n).height := by
    have h := height_le_along_chain (fun a => quotientRectangle m n (m - a) n)
      (fun a => quotientRectangle_isPrime (Nat.sub_le m a) le_rfl) (m - 1) (by
        intro a ha
        apply quotientRectangle_lt (by omega) le_rfl (by omega) le_rfl
        exact rectangleIdeal_lt (by omega) le_rfl
          (⟨m - (a + 1), by omega⟩ : Fin m) (⟨0, hn⟩ : Fin n) (by dsimp; omega) hn
          (fun hh => (Nat.lt_irrefl _) hh.1))
    have hend : m - (m - 1) = 1 := by omega
    simpa only [Nat.sub_zero, hend] using h
  have hcols :
      (quotientRectangle m n 1 n).height + ((n - 1 : ℕ) : ℕ∞) ≤
        (quotientRectangle m n 1 1).height := by
    have h := height_le_along_chain (fun a => quotientRectangle m n 1 (n - a))
      (fun a => quotientRectangle_isPrime hm (Nat.sub_le n a)) (n - 1) (by
        intro a ha
        apply quotientRectangle_lt hm (by omega) hm (by omega)
        exact rectangleIdeal_lt le_rfl (by omega)
          (⟨0, hm⟩ : Fin m) (⟨n - (a + 1), by omega⟩ : Fin n) (by change 0 < 1; omega)
          (by dsimp; omega) (fun hh => (Nat.lt_irrefl _) hh.2))
    have hend : n - (n - 1) = 1 := by omega
    simpa only [Nat.sub_zero, hend] using h
  have hlast : (quotientRectangle m n 1 1).height + 1 ≤ (quotientRectangle m n 0 1).height := by
    have := quotientRectangle_isPrime hm hn
    have := quotientRectangle_isPrime (Nat.zero_le m) hn
    apply Ideal.height_add_one_le_of_lt_of_isPrime
    apply quotientRectangle_lt hm hn (Nat.zero_le m) hn
    exact rectangleIdeal_lt (Nat.zero_le 1) le_rfl (⟨0, hm⟩ : Fin m) (⟨0, hn⟩ : Fin n)
      (by change 0 < 1; omega) (by change 0 < 1; omega) (fun hh => (Nat.lt_irrefl _) hh.1)
  have hrowCount : ((m - 1 : ℕ) : ℕ∞) ≤ (quotientRectangle m n 1 n).height := by
    calc
      ((m - 1 : ℕ) : ℕ∞) = 0 + ((m - 1 : ℕ) : ℕ∞) := (zero_add _).symm
      _ ≤ (quotientRectangle m n m n).height + ((m - 1 : ℕ) : ℕ∞) :=
        add_le_add zero_le le_rfl
      _ ≤ _ := hrows
  have hlength : m + n - 1 = (m - 1) + (n - 1) + 1 := by omega
  calc
    ((m + n - 1 : ℕ) : ℕ∞) = ((m - 1 : ℕ) : ℕ∞) + ((n - 1 : ℕ) : ℕ∞) + 1 := by
      rw [hlength]
      simp only [Nat.cast_add, Nat.cast_one]
    _ ≤ (quotientRectangle m n 1 n).height + ((n - 1 : ℕ) : ℕ∞) + 1 :=
      add_le_add (add_le_add hrowCount le_rfl) le_rfl
    _ ≤ (quotientRectangle m n 1 1).height + 1 := add_le_add hcols le_rfl
    _ ≤ _ := hlast

theorem rectangleSubstitution_zero_rows (m n s : ℕ) :
    rectangleSubstitution m n 0 s =
      (Algebra.ofId ℂ (FactorPolynomials m n)).comp (aeval (0 : Fin m × Fin n → ℂ)) := by
  ext p
  simp [rectangleSubstitution, cutVariable]

theorem mem_origin_iff {m n : ℕ} {p : EntryPolynomials m n} :
    p ∈ rectangleIdeal m n 0 1 ↔ aeval (0 : Fin m × Fin n → ℂ) p = 0 := by
  change rectangleSubstitution m n 0 1 p = 0 ↔ _
  rw [rectangleSubstitution_zero_rows, AlgHom.comp_apply]
  change C (aeval (0 : Fin m × Fin n → ℂ) p) = 0 ↔ _
  exact C_eq_zero

noncomputable def coefficientForm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    EntryPolynomials m n :=
  ∑ i, ∑ j, C (A i j) * X (i, j)

theorem eval_coefficientForm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (b : Fin m × Fin n → ℂ) :
    aeval b (coefficientForm A) = ∑ i, ∑ j, A i j * b (i, j) := by
  simp only [coefficientForm, map_sum, map_mul, aeval_C, Algebra.algebraMap_self_apply, aeval_X]

noncomputable def sourceRelations {m n K : ℕ} (A : Fin K → Matrix (Fin m) (Fin n) ℂ) :
    Ideal (EntryPolynomials m n) :=
  rectangleIdeal m n m n ⊔ Ideal.span (Set.range fun k => coefficientForm (A k))

theorem coefficientForm_mem_sourceRelations {m n K : ℕ}
    (A : Fin K → Matrix (Fin m) (Fin n) ℂ) (k : Fin K) :
    coefficientForm (A k) ∈ sourceRelations A := by
  have hle : Ideal.span (Set.range fun k => coefficientForm (A k)) ≤ sourceRelations A :=
    le_sup_right
  exact hle (Ideal.subset_span (Set.mem_range_self k))

theorem sourceRelations_le_origin {m n K : ℕ} (hn : 0 < n)
    (A : Fin K → Matrix (Fin m) (Fin n) ℂ) :
    sourceRelations A ≤ rectangleIdeal m n 0 1 := by
  apply sup_le (rectangleIdeal_le (Nat.zero_le _) hn)
  apply Ideal.span_le.mpr
  rintro _ ⟨k, rfl⟩
  apply mem_origin_iff.mpr
  rw [eval_coefficientForm]
  simp

theorem minor_mem_rectangleIdeal {m n : ℕ} (i i₀ : Fin m) (j j₀ : Fin n) :
    X (i, j) * X (i₀, j₀) - X (i, j₀) * X (i₀, j) ∈ rectangleIdeal m n m n := by
  change rectangleSubstitution m n m n
    (X (i, j) * X (i₀, j₀) - X (i, j₀) * X (i₀, j)) = 0
  simp only [map_sub, map_mul, rectangleSubstitution, aeval_X, cutVariable, if_pos, Fin.is_lt]
  ring

theorem factors_of_nonzero_point {m n K : ℕ} (A : Fin K → Matrix (Fin m) (Fin n) ℂ)
    {b : Fin m × Fin n → ℂ} (hb : b ∈ zeroLocus ℂ (sourceRelations A)) (hb₀ : b ≠ 0) :
    ∃ (x : Fin n → ℂ) (y : Fin m → ℂ),
      x ≠ 0 ∧ y ≠ 0 ∧ ∀ k, dotProduct y ((A k).mulVec x) = 0 := by
  have hp : ∃ p, b p ≠ 0 := by
    by_contra! hz
    exact hb₀ (funext hz)
  obtain ⟨⟨i₀, j₀⟩, hpivot⟩ := hp
  let x : Fin n → ℂ := fun j => b (i₀, j) / b (i₀, j₀)
  let y : Fin m → ℂ := fun i => b (i, j₀)
  -- The minor through the pivot determines each entry from its pivot column and row.
  have hfactor (i : Fin m) (j : Fin n) : y i * x j = b (i, j) := by
    have hle : rectangleIdeal m n m n ≤ sourceRelations A := le_sup_left
    have hminor := hb _ (hle (minor_mem_rectangleIdeal i i₀ j j₀))
    have hprod : b (i, j) * b (i₀, j₀) = b (i, j₀) * b (i₀, j) := by
      apply sub_eq_zero.mp
      simpa only [map_sub, map_mul, aeval_X] using hminor
    change b (i, j₀) * (b (i₀, j) / b (i₀, j₀)) = b (i, j)
    rw [← mul_div_assoc, ← hprod, mul_div_cancel_right₀ _ hpivot]
  refine ⟨x, y, ?_, ?_, fun k => ?_⟩
  · intro hx
    have h := congrFun hx j₀
    change b (i₀, j₀) / b (i₀, j₀) = 0 at h
    rw [div_self hpivot] at h
    exact one_ne_zero h
  · intro hy
    exact hpivot (congrFun hy i₀)
  · have hlin := hb _ (coefficientForm_mem_sourceRelations A k)
    rw [eval_coefficientForm] at hlin
    calc
      dotProduct y ((A k).mulVec x) = ∑ i, ∑ j, A k i j * b (i, j) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [← hfactor i j]
        ring
      _ = 0 := hlin

theorem radical_eq_origin_of_no_factors {m n K : ℕ} (hn : 0 < n)
    (A : Fin K → Matrix (Fin m) (Fin n) ℂ)
    (hno : ¬ ∃ (x : Fin n → ℂ) (y : Fin m → ℂ),
      x ≠ 0 ∧ y ≠ 0 ∧ ∀ k, dotProduct y ((A k).mulVec x) = 0) :
    (sourceRelations A).radical = rectangleIdeal m n 0 1 := by
  have hz : zeroLocus ℂ (sourceRelations A) = {0} := by
    ext b
    constructor
    · intro hb
      apply Set.mem_singleton_iff.mpr
      by_contra hne
      exact hno (factors_of_nonzero_point A hb hne)
    · intro hb
      rw [Set.mem_singleton_iff.mp hb]
      intro p hp
      exact mem_origin_iff.mp (sourceRelations_le_origin hn A hp)
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), hz]
  ext p
  exact (mem_vanishingIdeal_singleton_iff _ _).trans mem_origin_iff.symm

theorem exists_annihilating_vectors {m n K : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hK : K + 2 = m + n) (A : Fin K → Matrix (Fin m) (Fin n) ℂ) :
    ∃ (x : Fin n → ℂ) (y : Fin m → ℂ),
      x ≠ 0 ∧ y ≠ 0 ∧ ∀ k, dotProduct y ((A k).mulVec x) = 0 := by
  classical
  by_contra hno
  have hradical := radical_eq_origin_of_no_factors hn A hno
  let q : EntryPolynomials m n →+* RankOneRing m n :=
    Ideal.Quotient.mk (rectangleIdeal m n m n)
  let generators := Finset.univ.image (fun k : Fin K => q (coefficientForm (A k)))
  have hmem (k : Fin K) : q (coefficientForm (A k)) ∈ generators :=
    Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
  -- Every prime containing the generators pulls back to a prime containing the radical.
  have hmin : quotientRectangle m n 0 1 ∈
      (Ideal.span (generators : Set (RankOneRing m n))).minimalPrimes := by
    refine ⟨⟨quotientRectangle_isPrime (Nat.zero_le _) hn, Ideal.span_le.mpr ?_⟩, ?_⟩
    · intro p hp
      change p ∈ generators at hp
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp
      exact Ideal.mem_map_of_mem q (sourceRelations_le_origin hn A
        (coefficientForm_mem_sourceRelations A k))
    · intro J hJ _
      have : J.IsPrime := hJ.1
      change Ideal.map q _ ≤ J
      apply Ideal.map_le_iff_le_comap.mpr
      rw [← hradical]
      apply (Ideal.comap_isPrime q (K := J)).radical_le_iff.mpr
      apply sup_le
      · intro f hf
        change q f ∈ J
        have hqf : q f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hf
        rw [hqf]
        exact J.zero_mem
      · apply Ideal.span_le.mpr
        rintro _ ⟨k, rfl⟩
        exact hJ.2 (Ideal.subset_span (hmem k))
  have hupper := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
  have hcard : generators.card ≤ K := Finset.card_image_le.trans (by simp)
  have hbound := (height_origin hm hn).trans hupper
  have hnat : m + n - 1 ≤ generators.card := by exact_mod_cast hbound
  omega

end OMA.S_mo_295723

theorem OMA.solution : type_of% @OMA.S_mo_295723.main := by
  intro m n K hm hn hK A _ _ _ _
  exact OMA.S_mo_295723.exists_annihilating_vectors hm hn hK A

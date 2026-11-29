import OMAStatements.S_arxiv_2607_19283

open Filter
open scoped BigOperators

namespace OMA.S_arxiv_2607_19283_Proof

open OMA.S_arxiv_2607_19283

/-! ### Section 1: Forward differences, finite support, and maxAbs -/

lemma forwardDifference_zero_fn (m : ℕ) (i : ℤ) :
    forwardDifference (0 : ℤ → ℝ) m i = 0 := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih => simp [forwardDifference, ih]

lemma forwardDifference_add (u v : ℤ → ℝ) (m : ℕ) (i : ℤ) :
    forwardDifference (fun j => u j + v j) m i =
      forwardDifference u m i + forwardDifference v m i := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    simp only [forwardDifference, ih]
    ring

lemma forwardDifference_sub (u v : ℤ → ℝ) (m : ℕ) (i : ℤ) :
    forwardDifference (fun j => u j - v j) m i =
      forwardDifference u m i - forwardDifference v m i := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    simp only [forwardDifference, ih]
    ring

lemma forwardDifference_smul (c : ℝ) (u : ℤ → ℝ) (m : ℕ) (i : ℤ) :
    forwardDifference (fun j => c * u j) m i = c * forwardDifference u m i := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    simp only [forwardDifference, ih]
    ring

lemma forwardDifference_shift (u : ℤ → ℝ) (c : ℤ) (m : ℕ) (i : ℤ) :
    forwardDifference (fun j => u (j + c)) m i = forwardDifference u m (i + c) := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    simp only [forwardDifference]
    rw [ih (i + 1), ih i]
    congr 1
    ring_nf

lemma forwardDifference_add_order (u : ℤ → ℝ) (a b : ℕ) (i : ℤ) :
    forwardDifference u (a + b) i = forwardDifference (forwardDifference u a) b i := by
  induction b generalizing i with
  | zero => rfl
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [forwardDifference, ih]

lemma forwardDifference_congr {u v : ℤ → ℝ} {m : ℕ} {i : ℤ}
    (h : ∀ s : ℕ, s ≤ m → u (i + (s : ℤ)) = v (i + (s : ℤ))) :
    forwardDifference u m i = forwardDifference v m i := by
  induction m generalizing i with
  | zero =>
    simpa [forwardDifference] using h 0 (le_refl 0)
  | succ m ih =>
    simp only [forwardDifference]
    have h1 : forwardDifference u m (i + 1) = forwardDifference v m (i + 1) := by
      apply ih
      intro s hs
      have := h (s + 1) (Nat.succ_le_succ hs)
      push_cast at this
      simpa [add_assoc, add_comm, add_left_comm] using this
    have h0 : forwardDifference u m i = forwardDifference v m i :=
      ih fun s hs => h s (Nat.le_succ_of_le hs)
    rw [h1, h0]

lemma forwardDifference_eq_sum_choose (u : ℤ → ℝ) (m : ℕ) (i : ℤ) :
    forwardDifference u m i =
      ∑ j ∈ Finset.range (m + 1),
        ((-1 : ℝ) ^ (m - j) * (Nat.choose m j : ℝ)) * u (i + (j : ℤ)) := by
  induction m generalizing i with
  | zero =>
    simp [forwardDifference]
  | succ m ih =>
    simp only [forwardDifference]
    rw [ih (i + 1), ih i]
    have h1 :
        ∑ j ∈ Finset.range (m + 1),
            ((-1 : ℝ) ^ (m - j) * (Nat.choose m j : ℝ)) * u (i + 1 + (j : ℤ)) =
          ∑ j ∈ Finset.range (m + 1),
            ((-1 : ℝ) ^ (m + 1 - (j + 1)) * (Nat.choose m j : ℝ)) * u (i + ((j + 1 : ℕ) : ℤ)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsub : m + 1 - (j + 1) = m - j := Nat.succ_sub_succ m j
      rw [hsub]
      push_cast
      ring_nf
    rw [h1]
    have hsplit :
        ∑ j ∈ Finset.range (m + 1),
            ((-1 : ℝ) ^ (m + 1 - (j + 1)) * (Nat.choose m j : ℝ)) * u (i + ((j + 1 : ℕ) : ℤ)) =
          (∑ j ∈ Finset.range m,
            ((-1 : ℝ) ^ (m + 1 - (j + 1)) * (Nat.choose m j : ℝ)) * u (i + ((j + 1 : ℕ) : ℤ))) +
          ((-1 : ℝ) ^ (m + 1 - (m + 1)) * (Nat.choose m m : ℝ)) * u (i + ((m + 1 : ℕ) : ℤ)) :=
      Finset.sum_range_succ _ m
    have hsplit2 :
        ∑ j ∈ Finset.range (m + 1),
            ((-1 : ℝ) ^ (m - j) * (Nat.choose m j : ℝ)) * u (i + (j : ℤ)) =
          (∑ j ∈ Finset.range m,
            ((-1 : ℝ) ^ (m - (j + 1)) * (Nat.choose m (j + 1) : ℝ)) * u (i + ((j + 1 : ℕ) : ℤ))) +
          ((-1 : ℝ) ^ (m - 0) * (Nat.choose m 0 : ℝ)) * u (i + ((0 : ℕ) : ℤ)) :=
      Finset.sum_range_succ' _ m
    have hrhs1 :
        ∑ j ∈ Finset.range (m + 1 + 1),
            ((-1 : ℝ) ^ (m + 1 - j) * (Nat.choose (m + 1) j : ℝ)) * u (i + (j : ℤ)) =
          (∑ j ∈ Finset.range (m + 1),
            ((-1 : ℝ) ^ (m + 1 - (j + 1)) * (Nat.choose (m + 1) (j + 1) : ℝ)) *
              u (i + ((j + 1 : ℕ) : ℤ))) +
          ((-1 : ℝ) ^ (m + 1 - 0) * (Nat.choose (m + 1) 0 : ℝ)) * u (i + ((0 : ℕ) : ℤ)) :=
      Finset.sum_range_succ' _ (m + 1)
    have hsplit3 :
        ∑ j ∈ Finset.range (m + 1),
            ((-1 : ℝ) ^ (m + 1 - (j + 1)) * (Nat.choose (m + 1) (j + 1) : ℝ)) *
              u (i + ((j + 1 : ℕ) : ℤ)) =
          (∑ j ∈ Finset.range m,
            ((-1 : ℝ) ^ (m + 1 - (j + 1)) * (Nat.choose (m + 1) (j + 1) : ℝ)) *
              u (i + ((j + 1 : ℕ) : ℤ))) +
          ((-1 : ℝ) ^ (m + 1 - (m + 1)) * (Nat.choose (m + 1) (m + 1) : ℝ)) *
            u (i + ((m + 1 : ℕ) : ℤ)) :=
      Finset.sum_range_succ _ m
    rw [hsplit, hsplit2, hrhs1, hsplit3]
    have hmid :
        (∑ j ∈ Finset.range m,
            ((-1 : ℝ) ^ (m + 1 - (j + 1)) * (Nat.choose m j : ℝ)) * u (i + ((j + 1 : ℕ) : ℤ))) -
          (∑ j ∈ Finset.range m,
            ((-1 : ℝ) ^ (m - (j + 1)) * (Nat.choose m (j + 1) : ℝ)) * u (i + ((j + 1 : ℕ) : ℤ))) =
          ∑ j ∈ Finset.range m,
            ((-1 : ℝ) ^ (m + 1 - (j + 1)) * (Nat.choose (m + 1) (j + 1) : ℝ)) *
              u (i + ((j + 1 : ℕ) : ℤ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j < m := Finset.mem_range.mp hj
      have hpow : (-1 : ℝ) ^ (m - j) = -((-1 : ℝ) ^ (m - (j + 1))) := by
        have : m - j = (m - (j + 1)) + 1 := by omega
        rw [this, pow_succ]
        ring
      have hsub1 : m + 1 - (j + 1) = m - j := Nat.succ_sub_succ m j
      rw [hsub1, Nat.choose_succ_succ, hpow]
      push_cast
      ring
    have hzero :
        -((-1 : ℝ) ^ (m - 0) * (Nat.choose m 0 : ℝ)) * u (i + ((0 : ℕ) : ℤ)) =
          ((-1 : ℝ) ^ (m + 1 - 0) * (Nat.choose (m + 1) 0 : ℝ)) * u (i + ((0 : ℕ) : ℤ)) := by
      simp [pow_succ]
    simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
    linarith [hmid, hzero]

lemma abs_forwardDifference_le (u : ℤ → ℝ) (m : ℕ) (i : ℤ) (B : ℝ)
    (hB : ∀ s : ℕ, s ≤ m → |u (i + (s : ℤ))| ≤ B) :
    |forwardDifference u m i| ≤ (2 : ℝ) ^ m * B := by
  induction m generalizing i with
  | zero =>
    simpa [forwardDifference] using hB 0 (le_refl 0)
  | succ m ih =>
    simp only [forwardDifference]
    have h1 : |forwardDifference u m (i + 1)| ≤ (2 : ℝ) ^ m * B := by
      apply ih
      intro s hs
      have := hB (s + 1) (Nat.succ_le_succ hs)
      push_cast at this
      simpa [add_assoc, add_comm, add_left_comm] using this
    have h0 : |forwardDifference u m i| ≤ (2 : ℝ) ^ m * B :=
      ih i fun s hs => hB s (Nat.le_succ_of_le hs)
    calc |forwardDifference u m (i + 1) - forwardDifference u m i|
        ≤ |forwardDifference u m (i + 1)| + |forwardDifference u m i| := abs_sub _ _
      _ ≤ (2 : ℝ) ^ m * B + (2 : ℝ) ^ m * B := add_le_add h1 h0
      _ = (2 : ℝ) ^ (m + 1) * B := by rw [pow_succ]; ring

lemma natDegree_comp_X_add_one_sub_lt (P : Polynomial ℝ) (m : ℕ) (hP : P.natDegree ≤ m) :
    (P.comp (Polynomial.X + 1) - P).natDegree < m ∨ P.comp (Polynomial.X + 1) - P = 0 := by
  by_cases h0 : P.comp (Polynomial.X + 1) - P = 0
  · exact Or.inr h0
  · left
    have hdeg_comp : (P.comp (Polynomial.X + 1)).natDegree = P.natDegree := by
      rw [Polynomial.natDegree_comp]
      have : (Polynomial.X + (1 : Polynomial ℝ)).natDegree = 1 := by
        simpa using Polynomial.natDegree_X_add_C (1 : ℝ)
      rw [this, mul_one]
    have hle : (P.comp (Polynomial.X + 1) - P).natDegree ≤ m := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
      rw [hdeg_comp]
      exact max_le hP hP
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hcoeff : (P.comp (Polynomial.X + 1) - P).coeff m = 0 := by
      rw [Polynomial.coeff_sub]
      have hlc : (P.comp (Polynomial.X + 1)).coeff m = P.coeff m := by
        by_cases hlt : P.natDegree < m
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt,
              Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg_comp]; exact hlt)]
        · have hmeq : P.natDegree = m := le_antisymm hP (not_lt.mp hlt)
          rw [← hmeq, ← Polynomial.leadingCoeff]
          have hdeg1 : (Polynomial.X + (1 : Polynomial ℝ)).natDegree = 1 := by
            simpa using Polynomial.natDegree_X_add_C (1 : ℝ)
          have hmon : (Polynomial.X + (1 : Polynomial ℝ)).Monic := Polynomial.monic_X_add_C 1
          have hlc_comp : (P.comp (Polynomial.X + 1)).leadingCoeff = P.leadingCoeff := by
            rw [Polynomial.leadingCoeff_comp (by omega)]
            rw [hmon.leadingCoeff, one_pow, mul_one]
          rw [← hlc_comp, Polynomial.leadingCoeff, hdeg_comp]
      linarith
    have hne : (P.comp (Polynomial.X + 1) - P).coeff m ≠ 0 := by
      rw [← heq]
      exact Polynomial.leadingCoeff_ne_zero.mpr h0
    exact hne hcoeff

lemma forwardDifference_poly_eq_zero (P : Polynomial ℝ) (m : ℕ) (u : ℤ → ℝ) (i : ℤ)
    (hdeg : P.natDegree < m)
    (heq : ∀ s : ℕ, s ≤ m → u (i + (s : ℤ)) = P.eval ((i : ℝ) + (s : ℝ))) :
    forwardDifference u m i = 0 := by
  induction m generalizing P u i with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · have hPdeg : P.natDegree = 0 := by omega
      have hPconst : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hPdeg
      simp only [forwardDifference]
      have h0 := heq 0 (by omega)
      have h1 := heq 1 (by omega)
      rw [hPconst] at h0 h1
      simp only [Nat.cast_zero, add_zero, Polynomial.eval_C, Nat.cast_one] at h0 h1
      linarith
    · have hQ := natDegree_comp_X_add_one_sub_lt P (m + 1) (by omega)
      set Q : Polynomial ℝ := P.comp (Polynomial.X + 1) - P
      have hstep : forwardDifference u (m + 2) i =
          forwardDifference (forwardDifference u 1) (m + 1) i := by
        have h12 : m + 2 = 1 + (m + 1) := by omega
        rw [h12, forwardDifference_add_order]
      rw [hstep]
      have hval : ∀ s : ℕ, s ≤ m + 1 →
          forwardDifference u 1 (i + (s : ℤ)) = Q.eval ((i : ℝ) + (s : ℝ)) := by
        intro s hs
        change u (i + (s : ℤ) + 1) - u (i + (s : ℤ)) = Q.eval ((i : ℝ) + (s : ℝ))
        have h1 := heq (s + 1) (by omega)
        have h0 := heq s (by omega)
        have h1' : u (i + (s : ℤ) + 1) = P.eval ((i : ℝ) + (s : ℝ) + 1) := by
          push_cast at h1
          simpa [add_assoc, add_comm, add_left_comm] using h1
        rw [h1', h0]
        simp [Q, Polynomial.eval_comp, add_assoc]
      rcases hQ with hQdeg | hQzero
      · exact ih Q (forwardDifference u 1) i hQdeg hval
      · have hzero : ∀ s : ℕ, s ≤ m + 1 → forwardDifference u 1 (i + (s : ℤ)) = 0 := by
          intro s hs
          rw [hval s hs, hQzero, Polynomial.eval_zero]
        rw [forwardDifference_congr (v := 0) hzero, forwardDifference_zero_fn]

lemma forwardDifference_support_subset (u : ℤ → ℝ) (N : ℕ) (m : ℕ)
    (h : ∀ i : ℤ, ¬ (-(N : ℤ) ≤ i ∧ i ≤ (N : ℤ)) → u i = 0) :
    ∀ i : ℤ, ¬ (-((N + m : ℕ) : ℤ) ≤ i ∧ i ≤ ((N + m : ℕ) : ℤ)) →
      forwardDifference u m i = 0 := by
  induction m with
  | zero => simpa [forwardDifference] using h
  | succ m ih =>
    intro i hi
    simp only [forwardDifference]
    have h1 : forwardDifference u m (i + 1) = 0 := by
      apply ih
      intro hmem
      apply hi
      omega
    have h0 : forwardDifference u m i = 0 := by
      apply ih
      intro hmem
      apply hi
      omega
    rw [h1, h0, sub_self]

lemma exists_bound_support (u : ℤ →₀ ℝ) :
    ∃ N : ℕ, ∀ i : ℤ, ¬ (-(N : ℤ) ≤ i ∧ i ≤ (N : ℤ)) → u i = 0 := by
  refine ⟨u.support.sup (fun i => i.natAbs), ?_⟩
  intro i hi
  by_contra hne
  have hmem : i ∈ u.support := Finsupp.mem_support_iff.mpr hne
  have hle : i.natAbs ≤ u.support.sup (fun j => j.natAbs) := Finset.le_sup (f := fun j : ℤ => j.natAbs) hmem
  apply hi
  omega

lemma finite_support_of_bound {f : ℤ → ℝ} {N : ℕ}
    (h : ∀ i : ℤ, ¬ (-(N : ℤ) ≤ i ∧ i ≤ (N : ℤ)) → f i = 0) :
    (Function.support f).Finite := by
  refine (Finset.Icc (-(N : ℤ)) (N : ℤ)).finite_toSet.subset ?_
  intro i hi
  simp only [Finset.coe_Icc, Set.mem_Icc]
  by_contra hnot
  exact hi (h i hnot)

lemma finite_support_forwardDifference (u : ℤ →₀ ℝ) (m : ℕ) :
    (Function.support (forwardDifference u m)).Finite := by
  obtain ⟨N, hN⟩ := exists_bound_support u
  exact finite_support_of_bound (forwardDifference_support_subset u N m hN)

lemma summable_forwardDifference (u : ℤ →₀ ℝ) (m : ℕ) :
    Summable (forwardDifference u m) :=
  summable_of_hasFiniteSupport (finite_support_forwardDifference u m)

lemma tsum_shift_int (f : ℤ → ℝ) (c : ℤ) :
    ∑' i : ℤ, f (i + c) = ∑' i : ℤ, f i :=
  (Equiv.addRight c).tsum_eq f

lemma tsum_summation_by_parts (f g : ℤ → ℝ)
    (hf : (Function.support f).Finite) (hg : (Function.support g).Finite) :
    ∑' i : ℤ, f i * (g (i + 1) - g i) = - ∑' i : ℤ, (f (i + 1) - f i) * g (i + 1) := by
  have hfg1 : Summable (fun i : ℤ => f i * g (i + 1)) := by
    apply summable_of_hasFiniteSupport
    exact hf.subset fun i hi => by
      simp only [Function.mem_support] at hi ⊢
      exact left_ne_zero_of_mul hi
  have hfg0 : Summable (fun i : ℤ => f i * g i) := by
    apply summable_of_hasFiniteSupport
    exact hf.subset fun i hi => by
      simp only [Function.mem_support] at hi ⊢
      exact left_ne_zero_of_mul hi
  have hfg11 : Summable (fun i : ℤ => f (i + 1) * g (i + 1)) := by
    apply summable_of_hasFiniteSupport
    have hshift : (Function.support (fun i : ℤ => g (i + 1))).Finite := by
      have : Function.support (fun i : ℤ => g (i + 1)) = (fun j => j - 1) '' Function.support g := by
        ext i
        simp only [Function.mem_support, Set.mem_image]
        constructor
        · intro h; exact ⟨i + 1, h, by ring⟩
        · rintro ⟨j, hj, rfl⟩; simpa using hj
      rw [this]
      exact hg.image _
    exact hshift.subset fun i hi => by
      simp only [Function.mem_support] at hi ⊢
      exact right_ne_zero_of_mul hi
  have hsub1 : (fun i : ℤ => f i * (g (i + 1) - g i)) =
      (fun i : ℤ => f i * g (i + 1) - f i * g i) := by
    ext i; ring
  have hsub2 : (fun i : ℤ => (f (i + 1) - f i) * g (i + 1)) =
      (fun i : ℤ => f (i + 1) * g (i + 1) - f i * g (i + 1)) := by
    ext i; ring
  rw [hsub1, hsub2, hfg1.tsum_sub hfg0, hfg11.tsum_sub hfg1]
  have hshift : ∑' i : ℤ, f (i + 1) * g (i + 1) = ∑' i : ℤ, f i * g i :=
    tsum_shift_int (fun i => f i * g i) 1
  rw [hshift]
  ring

noncomputable def maxAbs (u : ℤ →₀ ℝ) : ℝ :=
  sSup (Set.range fun i : ℤ => |u i|)

lemma range_abs_bddAbove (u : ℤ →₀ ℝ) :
    BddAbove (Set.range fun i : ℤ => |u i|) := by
  obtain ⟨N, hN⟩ := exists_bound_support u
  have hne : (Finset.Icc (-(N : ℤ)) (N : ℤ)).Nonempty :=
    ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  refine ⟨(Finset.Icc (-(N : ℤ)) (N : ℤ)).sup' hne (fun i => |u i|), ?_⟩
  rintro _ ⟨i, rfl⟩
  dsimp only
  by_cases hi : -(N : ℤ) ≤ i ∧ i ≤ (N : ℤ)
  · exact Finset.le_sup' (f := fun j : ℤ => |u j|) (Finset.mem_Icc.mpr hi)
  · rw [hN i hi, abs_zero]
    exact le_trans (abs_nonneg (u 0))
      (Finset.le_sup' (f := fun j : ℤ => |u j|) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))

lemma abs_le_maxAbs (u : ℤ →₀ ℝ) (i : ℤ) : |u i| ≤ maxAbs u :=
  le_csSup (range_abs_bddAbove u) ⟨i, rfl⟩

lemma maxAbs_nonneg (u : ℤ →₀ ℝ) : 0 ≤ maxAbs u :=
  le_trans (abs_nonneg (u 0)) (abs_le_maxAbs u 0)

lemma maxAbs_le (u : ℤ →₀ ℝ) {B : ℝ} (hB : ∀ i : ℤ, |u i| ≤ B) : maxAbs u ≤ B := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨i, rfl⟩
  exact hB i

lemma maxAbs_pos_of_ne_zero {u : ℤ →₀ ℝ} (hu : u ≠ 0) : 0 < maxAbs u := by
  have hne : ∃ i : ℤ, u i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hu (Finsupp.ext hall)
  obtain ⟨i, hi⟩ := hne
  exact lt_of_lt_of_le (abs_pos.mpr hi) (abs_le_maxAbs u i)

/-! ### Section 2: Adjacent-stencil identity, dual walk, and localized source identity -/

noncomputable def stencilPrim (k : ℕ) (u : ℤ → ℝ) (left : ℤ) : Polynomial ℝ :=
  let nodes := Finset.range (k + 1)
  ∑ j ∈ nodes,
    Polynomial.C (∑ s ∈ Finset.range j, u (left + (s : ℤ))) *
      ∏ m ∈ nodes.erase j,
        Polynomial.C (1 / ((j : ℝ) - (m : ℝ))) *
          (Polynomial.X - Polynomial.C ((left : ℝ) + (m : ℝ)))

noncomputable def stencilPoly (k : ℕ) (u : ℤ → ℝ) (left : ℤ) : Polynomial ℝ :=
  (stencilPrim k u left).derivative

lemma reconstruction_eq_stencilPoly (k : ℕ) (u : ℤ → ℝ) (i : ℤ) :
    reconstruction k u i = stencilPoly k u (stencilLeft u i (k - 1)) := rfl

lemma prod_range_succ_eq_factorial (n : ℕ) :
    ∏ r ∈ Finset.range n, ((r + 1 : ℕ) : ℝ) = (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    push_cast
    ring

lemma prod_range_neg_succ_eq_factorial (n : ℕ) :
    ∏ r ∈ Finset.range n, (-((r + 1 : ℕ) : ℝ)) = (-1 : ℝ) ^ n * (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ, pow_succ]
    push_cast
    ring

lemma prod_erase_sub_eq (k j : ℕ) (hj : j ≤ k) :
    ∏ m ∈ (Finset.range (k + 1)).erase j, ((j : ℝ) - (m : ℝ)) =
      (-1 : ℝ) ^ (k - j) * ((j.factorial : ℝ) * ((k - j).factorial : ℝ)) := by
  have hsplit : (Finset.range (k + 1)).erase j =
      Finset.range j ∪ Finset.Ico (j + 1) (k + 1) := by
    ext m
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range j) (Finset.Ico (j + 1) (k + 1)) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_range, Finset.mem_Ico] at hm1 hm2
    omega
  rw [hsplit, Finset.prod_union hdisj]
  have hleft : ∏ m ∈ Finset.range j, ((j : ℝ) - (m : ℝ)) = (j.factorial : ℝ) := by
    rw [← prod_range_succ_eq_factorial j]
    refine Finset.prod_nbij (fun m => j - 1 - m) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_range] at hm ⊢; omega
    · intro m1 hm1 m2 hm2 heq
      simp only [Finset.mem_coe, Finset.mem_range] at hm1 hm2
      dsimp only at heq
      omega
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_range] at hr
      refine ⟨j - 1 - r, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_range]; omega
      · dsimp only; omega
    · intro m hm
      simp only [Finset.mem_range] at hm
      have hsub : j - 1 - m + 1 = j - m := by omega
      rw [hsub, Nat.cast_sub (by omega)]
  have hright : ∏ m ∈ Finset.Ico (j + 1) (k + 1), ((j : ℝ) - (m : ℝ)) =
      (-1 : ℝ) ^ (k - j) * ((k - j).factorial : ℝ) := by
    rw [← prod_range_neg_succ_eq_factorial (k - j)]
    refine Finset.prod_nbij (fun m => m - (j + 1)) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_Ico, Finset.mem_range] at hm ⊢; omega
    · intro m1 hm1 m2 hm2 heq
      simp only [Finset.mem_coe, Finset.mem_Ico] at hm1 hm2
      dsimp only at heq
      omega
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_range] at hr
      refine ⟨r + j + 1, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_Ico]; omega
      · dsimp only; omega
    · intro m hm
      simp only [Finset.mem_Ico] at hm
      have hsub : m - (j + 1) + 1 = m - j := by omega
      rw [hsub, Nat.cast_sub (by omega)]
      ring
  rw [hleft, hright]
  ring

lemma prod_erase_sub_ne_zero (k j : ℕ) (hj : j ≤ k) :
    ∏ m ∈ (Finset.range (k + 1)).erase j, ((j : ℝ) - (m : ℝ)) ≠ 0 := by
  rw [prod_erase_sub_eq k j hj]
  apply mul_ne_zero
  · exact pow_ne_zero _ (by norm_num)
  · positivity

lemma natDegree_stencilPrim_le (k : ℕ) (u : ℤ → ℝ) (left : ℤ) :
    (stencilPrim k u left).natDegree ≤ k := by
  unfold stencilPrim
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le k, fun j hj => ?_⟩
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  calc ∑ m ∈ (Finset.range (k + 1)).erase j,
        (Polynomial.C (1 / ((j : ℝ) - (m : ℝ))) *
          (Polynomial.X - Polynomial.C ((left : ℝ) + (m : ℝ)))).natDegree
      ≤ ∑ _m ∈ (Finset.range (k + 1)).erase j, 1 := by
        refine Finset.sum_le_sum fun m _ => ?_
        refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
        rw [Polynomial.natDegree_X_sub_C]
    _ = ((Finset.range (k + 1)).erase j).card := by simp
    _ = k := by
        rw [Finset.card_erase_of_mem hj, Finset.card_range]
        omega

lemma eval_stencilPrim (k : ℕ) (u : ℤ → ℝ) (left : ℤ) {j : ℕ} (hj : j ≤ k) :
    (stencilPrim k u left).eval ((left : ℝ) + (j : ℝ)) =
      ∑ s ∈ Finset.range j, u (left + (s : ℤ)) := by
  unfold stencilPrim
  rw [Polynomial.eval_finsetSum]
  have hjmem : j ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single j]
  · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X]
    have hprod : ∏ m ∈ (Finset.range (k + 1)).erase j,
        (1 / ((j : ℝ) - (m : ℝ)) * (((left : ℝ) + (j : ℝ)) - ((left : ℝ) + (m : ℝ)))) = 1 := by
      refine Finset.prod_eq_one fun m hm => ?_
      have hne : m ≠ j := (Finset.mem_erase.mp hm).1
      have hsub : (j : ℝ) - (m : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne.symm)
      have heq : ((left : ℝ) + (j : ℝ)) - ((left : ℝ) + (m : ℝ)) = (j : ℝ) - (m : ℝ) := by ring
      rw [heq, one_div, inv_mul_cancel₀ hsub]
    rw [hprod, mul_one]
  · intro b hb hne
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X]
    have hzero : ∏ m ∈ (Finset.range (k + 1)).erase b,
        (1 / ((b : ℝ) - (m : ℝ)) * (((left : ℝ) + (j : ℝ)) - ((left : ℝ) + (m : ℝ)))) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, hjmem⟩) ?_
      ring
    rw [hzero, mul_zero]
  · intro hnot; exact absurd hjmem hnot

lemma coeff_k_stencilPrim (k : ℕ) (hk : 1 ≤ k) (u : ℤ → ℝ) (left : ℤ) :
    (stencilPrim k u left).coeff k =
      forwardDifference u (k - 1) left / (k.factorial : ℝ) := by
  unfold stencilPrim
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      (Polynomial.C (∑ s ∈ Finset.range j, u (left + (s : ℤ))) *
        ∏ m ∈ (Finset.range (k + 1)).erase j,
          Polynomial.C (1 / ((j : ℝ) - (m : ℝ))) *
            (Polynomial.X - Polynomial.C ((left : ℝ) + (m : ℝ)))).coeff k =
      ((-1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ) / (k.factorial : ℝ)) *
        (∑ s ∈ Finset.range j, u (left + (s : ℤ))) := by
    intro j hj
    have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Polynomial.coeff_C_mul]
    rw [Finset.prod_mul_distrib, ← map_prod Polynomial.C, Polynomial.coeff_C_mul]
    set P := ∏ m ∈ (Finset.range (k + 1)).erase j,
        (Polynomial.X - Polynomial.C ((left : ℝ) + (m : ℝ)))
    have hmon : P.Monic := Polynomial.monic_prod_of_monic _ _ fun m _ => Polynomial.monic_X_sub_C _
    have hdeg : P.natDegree = k := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun m _ => Polynomial.monic_X_sub_C _]
      calc ∑ m ∈ (Finset.range (k + 1)).erase j,
            (Polynomial.X - Polynomial.C ((left : ℝ) + (m : ℝ))).natDegree
          = ∑ _m ∈ (Finset.range (k + 1)).erase j, 1 :=
            Finset.sum_congr rfl fun m _ => Polynomial.natDegree_X_sub_C _
        _ = k := by simp [Finset.card_erase_of_mem hj]
    have hcoeffP : P.coeff k = 1 := by
      rw [← hdeg]
      exact hmon.leadingCoeff
    rw [hcoeffP, mul_one]
    have hprod_inv : ∏ m ∈ (Finset.range (k + 1)).erase j, (1 / ((j : ℝ) - (m : ℝ))) =
        (∏ m ∈ (Finset.range (k + 1)).erase j, ((j : ℝ) - (m : ℝ)))⁻¹ := by
      simp [one_div, Finset.prod_inv_distrib]
    rw [hprod_inv, prod_erase_sub_eq k j hjle]
    have hch : (Nat.choose k j : ℝ) * (j.factorial : ℝ) * ((k - j).factorial : ℝ) =
        (k.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjle
    have hfac_ne : (j.factorial : ℝ) * ((k - j).factorial : ℝ) ≠ 0 := by positivity
    have hkfac_ne : (k.factorial : ℝ) ≠ 0 := by positivity
    have hpow_inv : ((-1 : ℝ) ^ (k - j))⁻¹ = (-1 : ℝ) ^ (k - j) := by
      rw [← inv_pow, inv_neg, inv_one]
    rw [mul_inv, hpow_inv, ← hch]
    have hch_ne : (Nat.choose k j : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hjle).ne'
    field_simp [hfac_ne, hch_ne]
  rw [Finset.sum_congr rfl hterm]
  have hsum_eq :
      ∑ j ∈ Finset.range (k + 1),
        ((-1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ) / (k.factorial : ℝ)) *
          (∑ s ∈ Finset.range j, u (left + (s : ℤ))) =
      (∑ j ∈ Finset.range (k + 1),
        ((-1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ)) *
          (∑ s ∈ Finset.range j, u (left + (s : ℤ)))) / (k.factorial : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum_eq]
  congr 1
  let G : ℤ → ℝ := fun n =>
    if left ≤ n then ∑ s ∈ Finset.range (n - left).toNat, u (left + (s : ℤ)) else 0
  have hGval : ∀ j : ℕ, G (left + (j : ℤ)) = ∑ s ∈ Finset.range j, u (left + (s : ℤ)) := by
    intro j
    simp only [G, le_add_iff_nonneg_right, Nat.cast_nonneg, ↓reduceIte, add_sub_cancel_left,
      Int.toNat_natCast]
  have hGdiff1 : ∀ j : ℕ, forwardDifference G 1 (left + (j : ℤ)) = u (left + (j : ℤ)) := by
    intro j
    simp only [forwardDifference]
    have h1 : G (left + (j : ℤ) + 1) = ∑ s ∈ Finset.range (j + 1), u (left + (s : ℤ)) := by
      have := hGval (j + 1)
      push_cast at this
      simpa [add_assoc] using this
    rw [h1, hGval j, Finset.sum_range_succ, add_sub_cancel_left]
  have hGdiffk : forwardDifference G k left = forwardDifference u (k - 1) left := by
    have hk1 : k = 1 + (k - 1) := by omega
    conv_lhs => rw [hk1, forwardDifference_add_order]
    exact forwardDifference_congr fun s _ => hGdiff1 s
  rw [← hGdiffk, forwardDifference_eq_sum_choose]
  refine Finset.sum_congr rfl fun j _ => by rw [hGval j]

lemma stencilPrim_shift_sub (k : ℕ) (hk : 1 ≤ k) (u : ℤ → ℝ) (left : ℤ) :
    stencilPrim k u (left + 1) + Polynomial.C (u left) - stencilPrim k u left =
      Polynomial.C (forwardDifference u k left / (k.factorial : ℝ)) *
        ∏ m ∈ Finset.range k, (Polynomial.X - Polynomial.C ((left : ℝ) + ((m + 1 : ℕ) : ℝ))) := by
  set H := stencilPrim k u (left + 1) + Polynomial.C (u left) - stencilPrim k u left
  set W := ∏ m ∈ Finset.range k, (Polynomial.X - Polynomial.C ((left : ℝ) + ((m + 1 : ℕ) : ℝ)))
  set c := forwardDifference u k left / (k.factorial : ℝ)
  set D := H - Polynomial.C c * W
  suffices hD : D = 0 from sub_eq_zero.mp hD
  have hW_mon : W.Monic := Polynomial.monic_prod_of_monic _ _ fun m _ => Polynomial.monic_X_sub_C _
  have hW_deg : W.natDegree = k := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun m _ => Polynomial.monic_X_sub_C _]
    calc ∑ m ∈ Finset.range k,
          (Polynomial.X - Polynomial.C ((left : ℝ) + ((m + 1 : ℕ) : ℝ))).natDegree
        = ∑ _m ∈ Finset.range k, 1 :=
          Finset.sum_congr rfl fun m _ => Polynomial.natDegree_X_sub_C _
      _ = k := by simp
  have hH_deg : H.natDegree ≤ k := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (natDegree_stencilPrim_le k u left))
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (natDegree_stencilPrim_le k u (left + 1)) ?_)
    simp
  have hD_deg_le : D.natDegree ≤ k := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le hH_deg ?_)
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (le_of_eq hW_deg)
  have hD_coeff : D.coeff k = 0 := by
    simp only [D, H, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    have hCk : (Polynomial.C (u left)).coeff k = 0 := by
      rw [Polynomial.coeff_C]
      simp [show k ≠ 0 by omega]
    have hWk : W.coeff k = 1 := by
      rw [← hW_deg]
      exact hW_mon.leadingCoeff
    rw [hCk, hWk, mul_one, coeff_k_stencilPrim k hk u (left + 1), coeff_k_stencilPrim k hk u left]
    have hdk : forwardDifference u k left =
        forwardDifference u (k - 1) (left + 1) - forwardDifference u (k - 1) left := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1]
      rfl
    rw [show c = forwardDifference u k left / (k.factorial : ℝ) from rfl, hdk]
    ring
  by_contra hDne
  have hD_lt : D.natDegree < k := by
    refine lt_of_le_of_ne hD_deg_le ?_
    intro heq
    exact (Polynomial.leadingCoeff_ne_zero.mpr hDne) (by rw [Polynomial.leadingCoeff, heq]; exact hD_coeff)
  have hroots : ∀ m ∈ Finset.range k, D.eval ((left : ℝ) + ((m + 1 : ℕ) : ℝ)) = 0 := by
    intro m hm
    have hm_lt : m < k := Finset.mem_range.mp hm
    have hW_zero : W.eval ((left : ℝ) + ((m + 1 : ℕ) : ℝ)) = 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero hm (by simp)
    have h1 : (stencilPrim k u (left + 1)).eval ((left : ℝ) + ((m + 1 : ℕ) : ℝ)) =
        ∑ s ∈ Finset.range m, u (left + 1 + (s : ℤ)) := by
      have := eval_stencilPrim k u (left + 1) (j := m) (by omega)
      push_cast at this ⊢
      simpa [add_assoc, add_comm, add_left_comm] using this
    have h2 : (stencilPrim k u left).eval ((left : ℝ) + ((m + 1 : ℕ) : ℝ)) =
        ∑ s ∈ Finset.range (m + 1), u (left + (s : ℤ)) :=
      eval_stencilPrim k u left (j := m + 1) (by omega)
    have hsum : (∑ s ∈ Finset.range m, u (left + 1 + (s : ℤ))) + u left =
        ∑ s ∈ Finset.range (m + 1), u (left + (s : ℤ)) := by
      rw [Finset.sum_range_succ']
      congr 1
      · refine Finset.sum_congr rfl fun s _ => ?_
        congr 1
        push_cast
        ring
      · simp
    simp only [D, H, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      hW_zero, mul_zero, sub_zero, h1, h2]
    linarith [hsum]
  let pts : Finset ℝ := (Finset.range k).image (fun m : ℕ => (left : ℝ) + ((m + 1 : ℕ) : ℝ))
  have hcard : pts.card = k := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range k
    · intro a b hab
      have : ((a + 1 : ℕ) : ℝ) = ((b + 1 : ℕ) : ℝ) := add_left_cancel hab
      exact Nat.succ.inj (by exact_mod_cast this)
  have hsub : pts.val ⊆ D.roots := by
    intro x hx
    rw [Polynomial.mem_roots hDne]
    simp only [pts, Finset.mem_val, Finset.mem_image] at hx
    obtain ⟨m, hm, rfl⟩ := hx
    exact hroots m hm
  have hle_roots : pts.card ≤ D.roots.card := by
    have := Multiset.card_le_card (Multiset.le_iff_subset pts.nodup |>.mpr hsub)
    simpa using this
  have hroots_le : D.roots.card ≤ D.natDegree := Polynomial.card_roots' D
  omega

lemma derivative_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → Polynomial ℝ) :
    (∏ m ∈ s, f m).derivative = ∑ m ∈ s, (f m).derivative * ∏ q ∈ s.erase m, f q := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    have hne : a ≠ m := fun h => ha (h ▸ hm)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]
    ring

lemma stencilPoly_shift_sub_eval (k : ℕ) (hk : 1 ≤ k) (u : ℤ → ℝ) (left : ℤ)
    {r : ℕ} (hr : r < k) :
    (stencilPoly k u (left + 1)).eval ((left : ℝ) + ((r + 1 : ℕ) : ℝ)) -
      (stencilPoly k u left).eval ((left : ℝ) + ((r + 1 : ℕ) : ℝ)) =
      ((-1 : ℝ) ^ (k - 1 - r) / ((k : ℝ) * (Nat.choose (k - 1) r : ℝ))) *
        forwardDifference u k left := by
  have hsub := congrArg Polynomial.derivative (stencilPrim_shift_sub k hk u left)
  simp only [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_C,
    add_zero, Polynomial.derivative_C_mul] at hsub
  have heval := congrArg (fun p : Polynomial ℝ => p.eval ((left : ℝ) + ((r + 1 : ℕ) : ℝ))) hsub
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at heval
  change (stencilPoly k u (left + 1)).eval ((left : ℝ) + ((r + 1 : ℕ) : ℝ)) -
      (stencilPoly k u left).eval ((left : ℝ) + ((r + 1 : ℕ) : ℝ)) = _ at heval
  rw [heval]
  rw [derivative_finset_prod, Polynomial.eval_finsetSum]
  have hrmem : r ∈ Finset.range k := Finset.mem_range.mpr hr
  rw [Finset.sum_eq_single r]
  · simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
      sub_zero, one_mul, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    have hprod_eq : ∏ m ∈ (Finset.range k).erase r,
        (((left : ℝ) + ((r + 1 : ℕ) : ℝ)) - ((left : ℝ) + ((m + 1 : ℕ) : ℝ))) =
        ∏ m ∈ (Finset.range ((k - 1) + 1)).erase r, ((r : ℝ) - (m : ℝ)) := by
      have hk1 : (k - 1) + 1 = k := by omega
      rw [hk1]
      refine Finset.prod_congr rfl fun m _ => ?_
      push_cast
      ring
    rw [hprod_eq, prod_erase_sub_eq (k - 1) r (by omega)]
    have hkfac : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
      have hN : k.factorial = k * (k - 1).factorial := by
        cases k with
        | zero => omega
        | succ k' => simp [Nat.factorial_succ]
      exact_mod_cast hN
    have hch : (Nat.choose (k - 1) r : ℝ) * (r.factorial : ℝ) * ((k - 1 - r).factorial : ℝ) =
        ((k - 1).factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show r ≤ k - 1 by omega)
    have hch_ne : (Nat.choose (k - 1) r : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (show r ≤ k - 1 by omega)).ne'
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have hfac_ne : (r.factorial : ℝ) * ((k - 1 - r).factorial : ℝ) ≠ 0 := by positivity
    rw [hkfac, ← hch]
    field_simp [hch_ne, hk_ne, hfac_ne]
  · intro m hm hne
    simp only [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    have hz : ∏ q ∈ (Finset.range k).erase m,
        (((left : ℝ) + ((r + 1 : ℕ) : ℝ)) - ((left : ℝ) + ((q + 1 : ℕ) : ℝ))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, hrmem⟩) (by ring)
    rw [hz, mul_zero]
  · intro hnot; exact absurd hrmem hnot

lemma stencilLeft_mono (u : ℤ → ℝ) (m : ℕ) {i j : ℤ} (hij : i ≤ j) :
    stencilLeft u i m ≤ stencilLeft u j m := by
  induction m with
  | zero => exact hij
  | succ m ih =>
    simp only [stencilLeft]
    by_cases heq : stencilLeft u i m = stencilLeft u j m
    · rw [heq]
    · have hlt : stencilLeft u i m < stencilLeft u j m := lt_of_le_of_ne ih heq
      split_ifs <;> omega

lemma stencilLeft_bounds (u : ℤ → ℝ) (i : ℤ) (m : ℕ) :
    i - (m : ℤ) ≤ stencilLeft u i m ∧ stencilLeft u i m ≤ i := by
  induction m with
  | zero => simp [stencilLeft]
  | succ m ih =>
    simp only [stencilLeft]
    split_ifs <;> omega

noncomputable def dualWalk (u : ℤ → ℝ) : ℤ → ℕ → ℤ
  | p, 0 => p
  | p, m + 1 =>
      let next := if |forwardDifference u (m + 1) p| < |forwardDifference u (m + 1) (p + 1)|
                  then p + 1 else p
      dualWalk u next m

lemma stencilLeft_le_iff_le_dualWalk (u : ℤ → ℝ) (m : ℕ) (p r : ℤ) :
    stencilLeft u r m ≤ p ↔ r ≤ dualWalk u p m := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    simp only [dualWalk]
    rw [← ih]
    set L := stencilLeft u r m
    set next := if |forwardDifference u (m + 1) p| < |forwardDifference u (m + 1) (p + 1)|
                then p + 1 else p
    have hstep : stencilLeft u r (m + 1) =
        if |forwardDifference u (m + 1) (L - 1)| < |forwardDifference u (m + 1) L|
        then L - 1 else L := rfl
    rw [hstep]
    by_cases h1 : L ≤ p
    · have hLnext : L ≤ next := by
        dsimp only [next]; split_ifs <;> omega
      have hlhs : (if |forwardDifference u (m + 1) (L - 1)| < |forwardDifference u (m + 1) L|
          then L - 1 else L) ≤ p := by split_ifs <;> omega
      simp [hlhs, hLnext]
    · by_cases h2 : L = p + 1
      · rw [h2]
        have hsub : p + 1 - 1 = p := by ring
        rw [hsub]
        dsimp only [next]
        split_ifs <;> omega
      · have hgt : p + 2 ≤ L := by omega
        have hLnext : ¬ (L ≤ next) := by
          dsimp only [next]; split_ifs <;> omega
        have hlhs : ¬ ((if |forwardDifference u (m + 1) (L - 1)| < |forwardDifference u (m + 1) L|
            then L - 1 else L) ≤ p) := by split_ifs <;> omega
        simp [hlhs, hLnext]

lemma mem_Ico_stencilLeft_iff (u : ℤ → ℝ) (m : ℕ) (i j : ℤ) :
    (stencilLeft u i m ≤ j ∧ j < stencilLeft u (i + 1) m) ↔ i = dualWalk u j m := by
  rw [stencilLeft_le_iff_le_dualWalk]
  have h2 : j < stencilLeft u (i + 1) m ↔ dualWalk u j m ≤ i := by
    rw [← not_le, stencilLeft_le_iff_le_dualWalk]
    omega
  rw [h2]
  omega

lemma dualWalk_bounds (u : ℤ → ℝ) (p : ℤ) (m : ℕ) :
    p ≤ dualWalk u p m ∧ dualWalk u p m ≤ p + (m : ℤ) := by
  induction m generalizing p with
  | zero => simp [dualWalk]
  | succ m ih =>
    simp only [dualWalk]
    set next := if |forwardDifference u (m + 1) p| < |forwardDifference u (m + 1) (p + 1)|
                then p + 1 else p
    have hnext := ih next
    have hnb : p ≤ next ∧ next ≤ p + 1 := by
      dsimp only [next]; split_ifs <;> omega
    omega

lemma dualWalk_sign_and_growth (u : ℤ → ℝ) (m : ℕ) (p : ℤ) :
    0 ≤ (-1 : ℝ) ^ (m - (dualWalk u p m - p).toNat) *
          forwardDifference u (m + 1) p * forwardDifference u 1 (dualWalk u p m) ∧
    |forwardDifference u (m + 1) p| ≤
      (2 : ℝ) ^ m * |forwardDifference u 1 (dualWalk u p m)| := by
  induction m generalizing p with
  | zero =>
    simp only [dualWalk, sub_self, Int.toNat_zero, Nat.sub_zero, pow_zero, one_mul]
    exact ⟨mul_self_nonneg _, le_refl _⟩
  | succ m ih =>
    simp only [dualWalk]
    set a := forwardDifference u (m + 1) p
    set b := forwardDifference u (m + 1) (p + 1)
    have hdiff : forwardDifference u (m + 2) p = b - a := rfl
    by_cases hlt : |a| < |b|
    · simp only [hlt, ↓reduceIte]
      obtain ⟨hsign, hgrow⟩ := ih (p + 1)
      have hbnd := dualWalk_bounds u (p + 1) m
      have hexp : m + 1 - (dualWalk u (p + 1) m - p).toNat =
          m - (dualWalk u (p + 1) m - (p + 1)).toNat := by omega
      rw [hexp, hdiff]
      have hba_pos : 0 ≤ (b - a) * b := by
        have hab : a * b ≤ |a| * |b| := by
          rw [← abs_mul]; exact le_abs_self _
        have hbb : |a| * |b| ≤ b * b := by
          rw [← sq, ← sq_abs]
          nlinarith [abs_nonneg b]
        linarith
      have hba_abs : |b - a| ≤ 2 * |b| := by
        calc |b - a| ≤ |b| + |a| := abs_sub _ _
          _ ≤ |b| + |b| := by linarith
          _ = 2 * |b| := by ring
      constructor
      · by_cases hb0 : b = 0
        · exfalso; rw [hb0, abs_zero] at hlt; linarith [abs_nonneg a]
        · have hmul : 0 ≤ ((b - a) * b) *
              ((-1 : ℝ) ^ (m - (dualWalk u (p + 1) m - (p + 1)).toNat) * b *
                forwardDifference u 1 (dualWalk u (p + 1) m)) :=
            mul_nonneg hba_pos hsign
          have hfact : ((b - a) * b) *
              ((-1 : ℝ) ^ (m - (dualWalk u (p + 1) m - (p + 1)).toNat) * b *
                forwardDifference u 1 (dualWalk u (p + 1) m)) =
              (b * b) * ((-1 : ℝ) ^ (m - (dualWalk u (p + 1) m - (p + 1)).toNat) *
                (b - a) * forwardDifference u 1 (dualWalk u (p + 1) m)) := by ring
          rw [hfact] at hmul
          exact nonneg_of_mul_nonneg_right hmul (mul_self_pos.mpr hb0)
      · calc |b - a| ≤ 2 * |b| := hba_abs
          _ ≤ 2 * ((2 : ℝ) ^ m * |forwardDifference u 1 (dualWalk u (p + 1) m)|) := by
              nlinarith
          _ = (2 : ℝ) ^ (m + 1) * |forwardDifference u 1 (dualWalk u (p + 1) m)| := by
              rw [pow_succ]; ring
    · simp only [hlt, ↓reduceIte]
      have hle : |b| ≤ |a| := not_lt.mp hlt
      obtain ⟨hsign, hgrow⟩ := ih p
      have hbnd := dualWalk_bounds u p m
      have hexp : m + 1 - (dualWalk u p m - p).toNat =
          (m - (dualWalk u p m - p).toNat) + 1 := by omega
      rw [hexp, pow_succ, hdiff]
      have hba_neg : 0 ≤ -(b - a) * a := by
        have hab : b * a ≤ |b| * |a| := by
          rw [← abs_mul]; exact le_abs_self _
        have haa : |b| * |a| ≤ a * a := by
          rw [← sq, ← sq_abs]
          nlinarith [abs_nonneg a]
        linarith
      have hba_abs : |b - a| ≤ 2 * |a| := by
        calc |b - a| ≤ |b| + |a| := abs_sub _ _
          _ ≤ |a| + |a| := by linarith
          _ = 2 * |a| := by ring
      constructor
      · by_cases ha0 : a = 0
        · have hb0 : b = 0 := abs_eq_zero.mp (le_antisymm (by simpa [ha0] using hle) (abs_nonneg b))
          simp [ha0, hb0]
        · have hmul : 0 ≤ (-(b - a) * a) *
              ((-1 : ℝ) ^ (m - (dualWalk u p m - p).toNat) * a *
                forwardDifference u 1 (dualWalk u p m)) :=
            mul_nonneg hba_neg hsign
          have hfact : (-(b - a) * a) *
              ((-1 : ℝ) ^ (m - (dualWalk u p m - p).toNat) * a *
                forwardDifference u 1 (dualWalk u p m)) =
              (a * a) * (((-1 : ℝ) ^ (m - (dualWalk u p m - p).toNat) * (-1 : ℝ)) *
                (b - a) * forwardDifference u 1 (dualWalk u p m)) := by ring
          rw [hfact] at hmul
          exact nonneg_of_mul_nonneg_right hmul (mul_self_pos.mpr ha0)
      · calc |b - a| ≤ 2 * |a| := hba_abs
          _ ≤ 2 * ((2 : ℝ) ^ m * |forwardDifference u 1 (dualWalk u p m)|) := by
              nlinarith
          _ = (2 : ℝ) ^ (m + 1) * |forwardDifference u 1 (dualWalk u p m)| := by
              rw [pow_succ]; ring

noncomputable def dualConst : ℕ → ℝ
  | 0 => 1
  | m + 1 => (2 : ℝ) ^ (m + 1) * dualConst m

lemma dualConst_pos (m : ℕ) : 0 < dualConst m := by
  induction m with
  | zero => norm_num [dualConst]
  | succ m ih =>
    unfold dualConst
    positivity

lemma dualWalk_max_bound (u : ℤ → ℝ) (m : ℕ) (p : ℤ) :
    ∀ s : ℕ, s ≤ m →
      |forwardDifference u 1 (p + (s : ℤ))| ≤
        dualConst m * |forwardDifference u 1 (dualWalk u p m)| := by
  induction m generalizing p with
  | zero =>
    intro s hs
    have hs0 : s = 0 := by omega
    subst hs0
    simp [dualWalk, dualConst]
  | succ m ih =>
    intro s hs
    simp only [dualWalk, dualConst]
    set v : ℤ → ℝ := forwardDifference u 1
    have hfd : ∀ q : ℤ, forwardDifference u (m + 1) q = forwardDifference v m q := fun q => by
      have : m + 1 = 1 + m := by omega
      rw [this, forwardDifference_add_order]
    by_cases hlt : |forwardDifference u (m + 1) p| < |forwardDifference u (m + 1) (p + 1)|
    · simp only [hlt, ↓reduceIte]
      set M : ℝ := dualConst m * |v (dualWalk u (p + 1) m)|
      have hM : ∀ t : ℕ, t ≤ m → |v (p + 1 + (t : ℤ))| ≤ M := fun t ht => ih (p + 1) t ht
      by_cases hs0 : s = 0
      · subst hs0
        simp only [Nat.cast_zero, add_zero]
        have hstep1 : |forwardDifference v m p| ≤ (2 : ℝ) ^ m * M := by
          calc |forwardDifference v m p|
              = |forwardDifference u (m + 1) p| := by rw [hfd]
            _ ≤ |forwardDifference u (m + 1) (p + 1)| := le_of_lt hlt
            _ = |forwardDifference v m (p + 1)| := by rw [hfd]
            _ ≤ (2 : ℝ) ^ m * M := abs_forwardDifference_le v m (p + 1) M hM
        have hexp := forwardDifference_eq_sum_choose v m p
        rw [Finset.sum_range_succ'] at hexp
        have hterm0 : ((-1 : ℝ) ^ (m - 0) * (Nat.choose m 0 : ℝ)) * v (p + ((0 : ℕ) : ℤ)) =
            (-1 : ℝ) ^ m * v p := by simp
        rw [hterm0] at hexp
        have hv0 : |v p| = |(-1 : ℝ) ^ m * v p| := by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        have hrest : |∑ j ∈ Finset.range m,
            ((-1 : ℝ) ^ (m - (j + 1)) * (Nat.choose m (j + 1) : ℝ)) *
              v (p + ((j + 1 : ℕ) : ℤ))| ≤ (2 : ℝ) ^ m * M := by
          calc |∑ j ∈ Finset.range m,
                ((-1 : ℝ) ^ (m - (j + 1)) * (Nat.choose m (j + 1) : ℝ)) *
                  v (p + ((j + 1 : ℕ) : ℤ))|
              ≤ ∑ j ∈ Finset.range m,
                |((-1 : ℝ) ^ (m - (j + 1)) * (Nat.choose m (j + 1) : ℝ)) *
                  v (p + ((j + 1 : ℕ) : ℤ))| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j ∈ Finset.range m, (Nat.choose m (j + 1) : ℝ) * M := by
                refine Finset.sum_le_sum fun j hj => ?_
                have hjm : j < m := Finset.mem_range.mp hj
                rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                  abs_of_nonneg (Nat.cast_nonneg _)]
                have hvt : |v (p + ((j + 1 : ℕ) : ℤ))| ≤ M := by
                  have := hM j (by omega)
                  push_cast
                  simpa [add_assoc, add_comm, add_left_comm] using this
                exact mul_le_mul_of_nonneg_left hvt (Nat.cast_nonneg _)
            _ = (∑ j ∈ Finset.range m, (Nat.choose m (j + 1) : ℝ)) * M := by
                rw [Finset.sum_mul]
            _ ≤ (∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ)) * M := by
                refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (dualConst_pos m).le (abs_nonneg _))
                rw [Finset.sum_range_succ']
                simp only [Nat.choose_zero_right, Nat.cast_one]
                linarith
            _ = (2 : ℝ) ^ m * M := by
                have h2 : ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) = (2 : ℝ) ^ m := by
                  exact_mod_cast Nat.sum_range_choose m
                rw [h2]
        have hvp : (-1 : ℝ) ^ m * v p = forwardDifference v m p -
            ∑ j ∈ Finset.range m,
              ((-1 : ℝ) ^ (m - (j + 1)) * (Nat.choose m (j + 1) : ℝ)) *
                v (p + ((j + 1 : ℕ) : ℤ)) := by linarith
        calc |v p| = |(-1 : ℝ) ^ m * v p| := hv0
          _ ≤ |forwardDifference v m p| +
              |∑ j ∈ Finset.range m,
                ((-1 : ℝ) ^ (m - (j + 1)) * (Nat.choose m (j + 1) : ℝ)) *
                  v (p + ((j + 1 : ℕ) : ℤ))| := by rw [hvp]; exact abs_sub _ _
          _ ≤ (2 : ℝ) ^ m * M + (2 : ℝ) ^ m * M := add_le_add hstep1 hrest
          _ = (2 : ℝ) ^ (m + 1) * dualConst m * |v (dualWalk u (p + 1) m)| := by
              dsimp only [M]; rw [pow_succ]; ring
      · have hs1 : s - 1 ≤ m := by omega
        have hts : p + (s : ℤ) = p + 1 + ((s - 1 : ℕ) : ℤ) := by omega
        rw [hts]
        calc |v (p + 1 + ((s - 1 : ℕ) : ℤ))|
            ≤ M := hM (s - 1) hs1
          _ ≤ (2 : ℝ) ^ (m + 1) * M := by
              have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
              have hM0 : 0 ≤ M := mul_nonneg (dualConst_pos m).le (abs_nonneg _)
              nlinarith
          _ = (2 : ℝ) ^ (m + 1) * dualConst m * |v (dualWalk u (p + 1) m)| := by
              dsimp only [M]; ring
    · simp only [hlt, ↓reduceIte]
      have hle : |forwardDifference u (m + 1) (p + 1)| ≤ |forwardDifference u (m + 1) p| :=
        not_lt.mp hlt
      set M : ℝ := dualConst m * |v (dualWalk u p m)|
      have hM : ∀ t : ℕ, t ≤ m → |v (p + (t : ℤ))| ≤ M := fun t ht => ih p t ht
      by_cases hsm : s = m + 1
      · subst hsm
        have hstep1 : |forwardDifference v m (p + 1)| ≤ (2 : ℝ) ^ m * M := by
          calc |forwardDifference v m (p + 1)|
              = |forwardDifference u (m + 1) (p + 1)| := by rw [hfd]
            _ ≤ |forwardDifference u (m + 1) p| := hle
            _ = |forwardDifference v m p| := by rw [hfd]
            _ ≤ (2 : ℝ) ^ m * M := abs_forwardDifference_le v m p M hM
        have hexp := forwardDifference_eq_sum_choose v m (p + 1)
        rw [Finset.sum_range_succ] at hexp
        have hlast : ((-1 : ℝ) ^ (m - m) * (Nat.choose m m : ℝ)) * v (p + 1 + (m : ℤ)) =
            v (p + ((m + 1 : ℕ) : ℤ)) := by
          simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
          congr 1; push_cast; ring
        rw [hlast] at hexp
        have hrest : |∑ j ∈ Finset.range m,
            ((-1 : ℝ) ^ (m - j) * (Nat.choose m j : ℝ)) *
              v (p + 1 + (j : ℤ))| ≤ (2 : ℝ) ^ m * M := by
          calc |∑ j ∈ Finset.range m,
                ((-1 : ℝ) ^ (m - j) * (Nat.choose m j : ℝ)) *
                  v (p + 1 + (j : ℤ))|
              ≤ ∑ j ∈ Finset.range m,
                |((-1 : ℝ) ^ (m - j) * (Nat.choose m j : ℝ)) *
                  v (p + 1 + (j : ℤ))| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j ∈ Finset.range m, (Nat.choose m j : ℝ) * M := by
                refine Finset.sum_le_sum fun j hj => ?_
                have hjm : j < m := Finset.mem_range.mp hj
                rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                  abs_of_nonneg (Nat.cast_nonneg _)]
                have hvt : |v (p + 1 + (j : ℤ))| ≤ M := by
                  have := hM (j + 1) (by omega)
                  push_cast at this
                  simpa [add_assoc, add_comm, add_left_comm] using this
                exact mul_le_mul_of_nonneg_left hvt (Nat.cast_nonneg _)
            _ = (∑ j ∈ Finset.range m, (Nat.choose m j : ℝ)) * M := by rw [Finset.sum_mul]
            _ ≤ (∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ)) * M := by
                refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (dualConst_pos m).le (abs_nonneg _))
                rw [Finset.sum_range_succ]
                simp only [Nat.choose_self, Nat.cast_one]
                linarith
            _ = (2 : ℝ) ^ m * M := by
                have h2 : ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) = (2 : ℝ) ^ m := by
                  exact_mod_cast Nat.sum_range_choose m
                rw [h2]
        have hvm : v (p + ((m + 1 : ℕ) : ℤ)) = forwardDifference v m (p + 1) -
            ∑ j ∈ Finset.range m,
              ((-1 : ℝ) ^ (m - j) * (Nat.choose m j : ℝ)) * v (p + 1 + (j : ℤ)) := by linarith
        calc |v (p + ((m + 1 : ℕ) : ℤ))|
            ≤ |forwardDifference v m (p + 1)| +
              |∑ j ∈ Finset.range m,
                ((-1 : ℝ) ^ (m - j) * (Nat.choose m j : ℝ)) * v (p + 1 + (j : ℤ))| := by
                rw [hvm]; exact abs_sub _ _
          _ ≤ (2 : ℝ) ^ m * M + (2 : ℝ) ^ m * M := add_le_add hstep1 hrest
          _ = (2 : ℝ) ^ (m + 1) * dualConst m * |v (dualWalk u p m)| := by
              dsimp only [M]; rw [pow_succ]; ring
      · calc |v (p + (s : ℤ))|
            ≤ M := hM s (by omega)
          _ ≤ (2 : ℝ) ^ (m + 1) * M := by
              have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
              have hM0 : 0 ≤ M := mul_nonneg (dualConst_pos m).le (abs_nonneg _)
              nlinarith
          _ = (2 : ℝ) ^ (m + 1) * dualConst m * |v (dualWalk u p m)| := by
              dsimp only [M]; ring

lemma sum_Ico_sub_eq (F : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Ico a b, (F (j + 1) - F j) = F b - F a := by
  have hnat : ∀ n : ℕ, ∑ j ∈ Finset.Ico a (a + (n : ℤ)), (F (j + 1) - F j) =
      F (a + (n : ℤ)) - F a := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hIco : Finset.Ico a (a + ((n + 1 : ℕ) : ℤ)) =
          insert (a + (n : ℤ)) (Finset.Ico a (a + (n : ℤ))) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hnotmem : a + (n : ℤ) ∉ Finset.Ico a (a + (n : ℤ)) := by simp
      rw [hIco, Finset.sum_insert hnotmem, ih]
      have hcast : a + ((n + 1 : ℕ) : ℤ) = a + (n : ℤ) + 1 := by omega
      rw [hcast]
      ring
  have hbn : a + ((b - a).toNat : ℤ) = b := by omega
  have h := hnat (b - a).toNat
  rw [hbn] at h
  exact h

lemma reconstructedJump_eq_sum_Ico (k : ℕ) (hk : 2 ≤ k) (u : ℤ → ℝ) (i : ℤ) :
    reconstructedJump k u i =
      ∑ j ∈ Finset.Ico (stencilLeft u i (k - 1)) (stencilLeft u (i + 1) (k - 1)),
        ((-1 : ℝ) ^ (k - 1 - (i - j).toNat) /
          ((k : ℝ) * (Nat.choose (k - 1) (i - j).toNat : ℝ))) *
          forwardDifference u k j := by
  unfold reconstructedJump
  rw [reconstruction_eq_stencilPoly, reconstruction_eq_stencilPoly]
  set a := stencilLeft u i (k - 1)
  set b := stencilLeft u (i + 1) (k - 1)
  have hab : a ≤ b := stencilLeft_mono u (k - 1) (by omega)
  have ha_bnd := stencilLeft_bounds u i (k - 1)
  have hb_bnd := stencilLeft_bounds u (i + 1) (k - 1)
  rw [← sum_Ico_sub_eq (fun l => (stencilPoly k u l).eval ((i : ℝ) + 1)) hab]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_Ico] at hj
  have hj_le : j ≤ i := by omega
  have hi_lt : i - j < (k : ℤ) := by omega
  have hr : (i - j).toNat < k := by omega
  have hx : ((i : ℝ) + 1) = (j : ℝ) + (((i - j).toNat + 1 : ℕ) : ℝ) := by
    have hZ : ((i - j).toNat : ℤ) = i - j := Int.toNat_of_nonneg (by omega)
    have hR : (((i - j).toNat : ℕ) : ℝ) = (i : ℝ) - (j : ℝ) := by
      calc (((i - j).toNat : ℕ) : ℝ) = (((i - j).toNat : ℤ) : ℝ) := by norm_cast
        _ = ((i - j : ℤ) : ℝ) := by rw [hZ]
        _ = (i : ℝ) - (j : ℝ) := by push_cast; ring
    push_cast
    linarith
  rw [hx]
  exact stencilPoly_shift_sub_eval k (by omega) u j hr

lemma dissipation_eq_tsum_dualWalk (k : ℕ) (hk : 2 ≤ k) (u : ℤ →₀ ℝ) :
    ∑' i : ℤ, (u (i + 1) - u i) * reconstructedJump k u i =
      ∑' j : ℤ,
        |forwardDifference u 1 (dualWalk u j (k - 1))| * |forwardDifference u k j| /
          ((k : ℝ) * (Nat.choose (k - 1) (dualWalk u j (k - 1) - j).toNat : ℝ)) := by
  obtain ⟨N, hN⟩ := exists_bound_support u
  set M : ℕ := N + 2 * k + 2
  have hL_supp : ∀ i : ℤ, ¬ (-(M : ℤ) ≤ i ∧ i ≤ (M : ℤ)) →
      (u (i + 1) - u i) * reconstructedJump k u i = 0 := by
    intro i hi
    have h1 : u (i + 1) = 0 := hN (i + 1) (by omega)
    have h0 : u i = 0 := hN i (by omega)
    rw [h1, h0, sub_self, zero_mul]
  have hR_supp : ∀ j : ℤ, ¬ (-(M : ℤ) ≤ j ∧ j ≤ (M : ℤ)) →
      |forwardDifference u 1 (dualWalk u j (k - 1))| * |forwardDifference u k j| /
        ((k : ℝ) * (Nat.choose (k - 1) (dualWalk u j (k - 1) - j).toNat : ℝ)) = 0 := by
    intro j hj
    have hdk : forwardDifference u k j = 0 :=
      forwardDifference_support_subset u N k hN j (by omega)
    rw [hdk, abs_zero, mul_zero, zero_div]
  have hL_tsum : ∑' i : ℤ, (u (i + 1) - u i) * reconstructedJump k u i =
      ∑ i ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (u (i + 1) - u i) * reconstructedJump k u i := by
    rw [tsum_eq_sum]
    intro i hi
    exact hL_supp i (by simpa [Finset.mem_Icc] using hi)
  have hR_tsum : ∑' j : ℤ,
      |forwardDifference u 1 (dualWalk u j (k - 1))| * |forwardDifference u k j| /
        ((k : ℝ) * (Nat.choose (k - 1) (dualWalk u j (k - 1) - j).toNat : ℝ)) =
      ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        |forwardDifference u 1 (dualWalk u j (k - 1))| * |forwardDifference u k j| /
          ((k : ℝ) * (Nat.choose (k - 1) (dualWalk u j (k - 1) - j).toNat : ℝ)) := by
    rw [tsum_eq_sum]
    intro j hj
    exact hR_supp j (by simpa [Finset.mem_Icc] using hj)
  rw [hL_tsum, hR_tsum]
  set M' : ℕ := M + k
  have hL_ext : ∑ i ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (u (i + 1) - u i) * reconstructedJump k u i =
      ∑ i ∈ Finset.Icc (-(M' : ℤ)) (M' : ℤ), (u (i + 1) - u i) * reconstructedJump k u i := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) ?_
    intro i _ hi
    exact hL_supp i (by simpa [Finset.mem_Icc] using hi)
  rw [hL_ext]
  have hstep1 :
      ∑ i ∈ Finset.Icc (-(M' : ℤ)) (M' : ℤ), (u (i + 1) - u i) * reconstructedJump k u i =
      ∑ i ∈ Finset.Icc (-(M' : ℤ)) (M' : ℤ),
        ∑ j ∈ Finset.Ico (stencilLeft u i (k - 1)) (stencilLeft u (i + 1) (k - 1)),
          (u (i + 1) - u i) *
            (((-1 : ℝ) ^ (k - 1 - (i - j).toNat) /
              ((k : ℝ) * (Nat.choose (k - 1) (i - j).toNat : ℝ))) *
              forwardDifference u k j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [reconstructedJump_eq_sum_Ico k hk u i, Finset.mul_sum]
  rw [hstep1]
  let f : ℤ → ℤ → ℝ := fun i j =>
    (u (i + 1) - u i) *
      (((-1 : ℝ) ^ (k - 1 - (i - j).toNat) /
        ((k : ℝ) * (Nat.choose (k - 1) (i - j).toNat : ℝ))) *
        forwardDifference u k j)
  change ∑ i ∈ Finset.Icc (-(M' : ℤ)) (M' : ℤ),
      ∑ j ∈ Finset.Ico (stencilLeft u i (k - 1)) (stencilLeft u (i + 1) (k - 1)), f i j = _
  set M'' : ℕ := M' + k
  have hinner : ∀ i ∈ Finset.Icc (-(M' : ℤ)) (M' : ℤ),
      ∑ j ∈ Finset.Ico (stencilLeft u i (k - 1)) (stencilLeft u (i + 1) (k - 1)), f i j =
      ∑ j ∈ Finset.Icc (-(M'' : ℤ)) (M'' : ℤ),
        if i = dualWalk u j (k - 1) then f i j else 0 := by
    intro i hi
    simp only [Finset.mem_Icc] at hi
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_Icc]
    rw [mem_Ico_stencilLeft_iff]
    constructor
    · intro h
      have hb := dualWalk_bounds u j (k - 1)
      exact ⟨⟨by omega, by omega⟩, h⟩
    · exact And.right
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  have houter : ∀ j ∈ Finset.Icc (-(M'' : ℤ)) (M'' : ℤ),
      (∑ i ∈ Finset.Icc (-(M' : ℤ)) (M' : ℤ), if i = dualWalk u j (k - 1) then f i j else 0) =
      if -(M : ℤ) ≤ j ∧ j ≤ (M : ℤ) then f (dualWalk u j (k - 1)) j else 0 := by
    intro j hj
    by_cases hjM : -(M : ℤ) ≤ j ∧ j ≤ (M : ℤ)
    · rw [if_pos hjM]
      have hmem : dualWalk u j (k - 1) ∈ Finset.Icc (-(M' : ℤ)) (M' : ℤ) := by
        have hb := dualWalk_bounds u j (k - 1)
        simp only [Finset.mem_Icc]
        omega
      rw [Finset.sum_ite_eq']
      simp [hmem]
    · rw [if_neg hjM]
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs
      · have hdk : forwardDifference u k j = 0 :=
          forwardDifference_support_subset u N k hN j (by omega)
        simp [f, hdk]
      · rfl
  rw [Finset.sum_congr rfl houter]
  have hfilt : ∑ j ∈ Finset.Icc (-(M'' : ℤ)) (M'' : ℤ),
      (if -(M : ℤ) ≤ j ∧ j ≤ (M : ℤ) then f (dualWalk u j (k - 1)) j else 0) =
      ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f (dualWalk u j (k - 1)) j := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hfilt]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [f]
  have hdu : u (dualWalk u j (k - 1) + 1) - u (dualWalk u j (k - 1)) =
      forwardDifference u 1 (dualWalk u j (k - 1)) := rfl
  rw [hdu]
  have hsign := (dualWalk_sign_and_growth u (k - 1) j).1
  have hk1 : (k - 1) + 1 = k := by omega
  rw [hk1] at hsign
  have heq_mul :
      forwardDifference u 1 (dualWalk u j (k - 1)) *
        (((-1 : ℝ) ^ (k - 1 - (dualWalk u j (k - 1) - j).toNat) /
          ((k : ℝ) * (Nat.choose (k - 1) (dualWalk u j (k - 1) - j).toNat : ℝ))) *
          forwardDifference u k j) =
      ((-1 : ℝ) ^ (k - 1 - (dualWalk u j (k - 1) - j).toNat) *
        forwardDifference u k j * forwardDifference u 1 (dualWalk u j (k - 1))) /
        ((k : ℝ) * (Nat.choose (k - 1) (dualWalk u j (k - 1) - j).toNat : ℝ)) := by ring
  rw [heq_mul]
  congr 1
  have habs_eq :
      |(-1 : ℝ) ^ (k - 1 - (dualWalk u j (k - 1) - j).toNat) *
        forwardDifference u k j * forwardDifference u 1 (dualWalk u j (k - 1))| =
      |forwardDifference u 1 (dualWalk u j (k - 1))| * |forwardDifference u k j| := by
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, mul_comm]
  rw [← abs_of_nonneg hsign, habs_eq]

lemma range_nonempty_of_pos {k : ℕ} (hk : 1 ≤ k) : (Finset.range k).Nonempty :=
  ⟨0, Finset.mem_range.mpr (by omega)⟩

noncomputable def blockMaxDiff (k : ℕ) (hk : 1 ≤ k) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  (Finset.range k).sup' (range_nonempty_of_pos hk)
    (fun s => |forwardDifference u 1 (j + (s : ℤ))|)

lemma abs_diff_le_blockMaxDiff (k : ℕ) (hk : 1 ≤ k) (u : ℤ → ℝ) (j : ℤ) {s : ℕ} (hs : s < k) :
    |forwardDifference u 1 (j + (s : ℤ))| ≤ blockMaxDiff k hk u j := by
  unfold blockMaxDiff
  exact Finset.le_sup' (f := fun t : ℕ => |forwardDifference u 1 (j + (t : ℤ))|)
    (Finset.mem_range.mpr hs)

lemma blockMaxDiff_nonneg (k : ℕ) (hk : 1 ≤ k) (u : ℤ → ℝ) (j : ℤ) :
    0 ≤ blockMaxDiff k hk u j :=
  le_trans (abs_nonneg _) (abs_diff_le_blockMaxDiff k hk u j (s := 0) (by omega))

lemma blockMaxDiff_le (k : ℕ) (hk : 1 ≤ k) (u : ℤ → ℝ) (j : ℤ) {B : ℝ}
    (hB : ∀ s : ℕ, s < k → |forwardDifference u 1 (j + (s : ℤ))| ≤ B) :
    blockMaxDiff k hk u j ≤ B := by
  unfold blockMaxDiff
  rw [Finset.sup'_le_iff]
  intro s hs
  exact hB s (Finset.mem_range.mp hs)

lemma blockMaxDiff_le_dualConst_mul (k : ℕ) (hk : 2 ≤ k) (u : ℤ → ℝ) (j : ℤ) :
    blockMaxDiff k (by omega) u j ≤
      dualConst (k - 1) * |forwardDifference u 1 (dualWalk u j (k - 1))| := by
  apply blockMaxDiff_le
  intro s hs
  exact dualWalk_max_bound u (k - 1) j s (by omega)

lemma abs_dualWalk_le_blockMaxDiff (k : ℕ) (hk : 2 ≤ k) (u : ℤ → ℝ) (j : ℤ) :
    |forwardDifference u 1 (dualWalk u j (k - 1))| ≤ blockMaxDiff k (by omega) u j := by
  have hb := dualWalk_bounds u j (k - 1)
  have hs : (dualWalk u j (k - 1) - j).toNat < k := by omega
  have heq : j + ((dualWalk u j (k - 1) - j).toNat : ℤ) = dualWalk u j (k - 1) := by omega
  have h1 := abs_diff_le_blockMaxDiff k (by omega) u j hs
  rwa [heq] at h1

lemma summable_canonicalTerm (k : ℕ) (hk : 2 ≤ k) (u : ℤ →₀ ℝ) :
    Summable (fun j : ℤ => blockMaxDiff k (by omega) u j * |forwardDifference u k j|) := by
  apply summable_of_hasFiniteSupport
  refine (finite_support_forwardDifference u k).subset fun j hj => ?_
  simp only [Function.mem_support] at hj ⊢
  intro h0
  exact hj (by rw [h0, abs_zero, mul_zero])

lemma summable_dualWalkTerm (k : ℕ) (_hk : 2 ≤ k) (u : ℤ →₀ ℝ) :
    Summable (fun j : ℤ =>
      |forwardDifference u 1 (dualWalk u j (k - 1))| * |forwardDifference u k j| /
        ((k : ℝ) * (Nat.choose (k - 1) (dualWalk u j (k - 1) - j).toNat : ℝ))) := by
  apply summable_of_hasFiniteSupport
  refine (finite_support_forwardDifference u k).subset fun j hj => ?_
  simp only [Function.mem_support] at hj ⊢
  intro h0
  exact hj (by rw [h0, abs_zero, mul_zero, zero_div])

lemma dissipation_ge_canonical (k : ℕ) (hk : 2 ≤ k) (u : ℤ →₀ ℝ) :
    (1 / ((k : ℝ) * (2 : ℝ) ^ (k - 1) * dualConst (k - 1))) *
      (∑' j : ℤ, blockMaxDiff k (by omega) u j * |forwardDifference u k j|) ≤
      ∑' i : ℤ, (u (i + 1) - u i) * reconstructedJump k u i := by
  rw [dissipation_eq_tsum_dualWalk k hk u, ← tsum_mul_left]
  refine Summable.tsum_le_tsum ?_ ((summable_canonicalTerm k hk u).mul_left _)
    (summable_dualWalkTerm k hk u)
  intro j
  have hb := dualWalk_bounds u j (k - 1)
  have hch_pos : (0 : ℝ) < (Nat.choose (k - 1) (dualWalk u j (k - 1) - j).toNat : ℝ) := by
    exact_mod_cast Nat.choose_pos (show (dualWalk u j (k - 1) - j).toNat ≤ k - 1 by omega)
  have hch_le : (Nat.choose (k - 1) (dualWalk u j (k - 1) - j).toNat : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by
    have hnat : Nat.choose (k - 1) (dualWalk u j (k - 1) - j).toNat ≤ 2 ^ (k - 1) := by
      calc Nat.choose (k - 1) (dualWalk u j (k - 1) - j).toNat
          ≤ ∑ r ∈ Finset.range (k - 1 + 1), Nat.choose (k - 1) r :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _)
              (Finset.mem_range.mpr (by omega))
        _ = 2 ^ (k - 1) := Nat.sum_range_choose (k - 1)
    exact_mod_cast hnat
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hd_pos : 0 < dualConst (k - 1) := dualConst_pos (k - 1)
  have hbm := blockMaxDiff_le_dualConst_mul k hk u j
  have h1 : blockMaxDiff k (by omega) u j / dualConst (k - 1) ≤
      |forwardDifference u 1 (dualWalk u j (k - 1))| := by
    rw [div_le_iff₀ hd_pos]; linarith
  have h2 : (1 : ℝ) / ((k : ℝ) * (2 : ℝ) ^ (k - 1)) ≤
      1 / ((k : ℝ) * (Nat.choose (k - 1) (dualWalk u j (k - 1) - j).toNat : ℝ)) := by
    rw [one_div_le_one_div (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_left hch_le hk_pos.le
  have hbm0 := blockMaxDiff_nonneg k (by omega) u j
  calc (1 / ((k : ℝ) * (2 : ℝ) ^ (k - 1) * dualConst (k - 1))) *
        (blockMaxDiff k (by omega) u j * |forwardDifference u k j|)
      = (1 / ((k : ℝ) * (2 : ℝ) ^ (k - 1))) *
        ((blockMaxDiff k (by omega) u j / dualConst (k - 1)) * |forwardDifference u k j|) := by
          ring
    _ ≤ (1 / ((k : ℝ) * (Nat.choose (k - 1) (dualWalk u j (k - 1) - j).toNat : ℝ))) *
        (|forwardDifference u 1 (dualWalk u j (k - 1))| * |forwardDifference u k j|) := by
          refine mul_le_mul h2 ?_ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = |forwardDifference u 1 (dualWalk u j (k - 1))| * |forwardDifference u k j| /
        ((k : ℝ) * (Nat.choose (k - 1) (dualWalk u j (k - 1) - j).toNat : ℝ)) := by ring

lemma dissipation_le_canonical (k : ℕ) (hk : 2 ≤ k) (u : ℤ →₀ ℝ) :
    ∑' i : ℤ, (u (i + 1) - u i) * reconstructedJump k u i ≤
      (1 / (k : ℝ)) * (∑' j : ℤ, blockMaxDiff k (by omega) u j * |forwardDifference u k j|) := by
  rw [dissipation_eq_tsum_dualWalk k hk u, ← tsum_mul_left]
  refine Summable.tsum_le_tsum ?_ (summable_dualWalkTerm k hk u)
    ((summable_canonicalTerm k hk u).mul_left _)
  intro j
  have hb := dualWalk_bounds u j (k - 1)
  have hch_ge : (1 : ℝ) ≤ (Nat.choose (k - 1) (dualWalk u j (k - 1) - j).toNat : ℝ) := by
    exact_mod_cast Nat.choose_pos (show (dualWalk u j (k - 1) - j).toNat ≤ k - 1 by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have h1 : |forwardDifference u 1 (dualWalk u j (k - 1))| ≤ blockMaxDiff k (by omega) u j :=
    abs_dualWalk_le_blockMaxDiff k hk u j
  have h2 : (1 : ℝ) / ((k : ℝ) * (Nat.choose (k - 1) (dualWalk u j (k - 1) - j).toNat : ℝ)) ≤
      1 / (k : ℝ) := by
    rw [one_div_le_one_div (by positivity) hk_pos]
    nlinarith
  calc |forwardDifference u 1 (dualWalk u j (k - 1))| * |forwardDifference u k j| /
        ((k : ℝ) * (Nat.choose (k - 1) (dualWalk u j (k - 1) - j).toNat : ℝ))
      = (1 / ((k : ℝ) * (Nat.choose (k - 1) (dualWalk u j (k - 1) - j).toNat : ℝ))) *
        (|forwardDifference u 1 (dualWalk u j (k - 1))| * |forwardDifference u k j|) := by ring
    _ ≤ (1 / (k : ℝ)) * (blockMaxDiff k (by omega) u j * |forwardDifference u k j|) := by
        refine mul_le_mul h2 (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) (by positivity)
          (by positivity)

lemma scaledDissipation_pos_of_ne_zero (k : ℕ) (hk : 2 ≤ k) {u : ℤ →₀ ℝ} (hu : u ≠ 0) :
    0 < scaledDissipation k u := by
  unfold scaledDissipation
  change 0 < (maxAbs u) ^ (k - 1) * ∑' i : ℤ, (u (i + 1) - u i) * reconstructedJump k u i
  apply mul_pos (pow_pos (maxAbs_pos_of_ne_zero hu) _)
  have hge := dissipation_ge_canonical k hk u
  have hsupp_ne : u.support.Nonempty := Finsupp.support_nonempty_iff.mpr hu
  set i0 := u.support.min' hsupp_ne
  have hi0_ne : u i0 ≠ 0 := Finsupp.mem_support_iff.mp (Finset.min'_mem _ hsupp_ne)
  have hlt_zero : ∀ j : ℤ, j < i0 → u j = 0 := by
    intro j hj
    by_contra hne
    have hmem : j ∈ u.support := Finsupp.mem_support_iff.mpr hne
    have hle : i0 ≤ j := Finset.min'_le _ _ hmem
    omega
  set j0 : ℤ := i0 - (k : ℤ)
  have hdk : forwardDifference u k j0 = u i0 := by
    rw [forwardDifference_eq_sum_choose, Finset.sum_range_succ]
    have hzero : ∑ r ∈ Finset.range k,
        ((-1 : ℝ) ^ (k - r) * (Nat.choose k r : ℝ)) * u (j0 + (r : ℤ)) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have hrk : r < k := Finset.mem_range.mp hr
      rw [hlt_zero (j0 + (r : ℤ)) (by omega), mul_zero]
    rw [hzero, zero_add]
    simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul]
    congr 1; omega
  have hbm : |u i0| ≤ blockMaxDiff k (by omega) u j0 := by
    have h1 := abs_diff_le_blockMaxDiff k (by omega) u j0 (s := k - 1) (by omega)
    have heq1 : j0 + ((k - 1 : ℕ) : ℤ) = i0 - 1 := by omega
    rw [heq1] at h1
    have hfd1 : forwardDifference u 1 (i0 - 1) = u i0 := by
      change u (i0 - 1 + 1) - u (i0 - 1) = u i0
      rw [show i0 - 1 + 1 = i0 by ring, hlt_zero (i0 - 1) (by omega), sub_zero]
    rwa [hfd1] at h1
  have hterm_pos : 0 < blockMaxDiff k (by omega) u j0 * |forwardDifference u k j0| := by
    rw [hdk]
    exact mul_pos (lt_of_lt_of_le (abs_pos.mpr hi0_ne) hbm) (abs_pos.mpr hi0_ne)
  have hsum_pos : 0 < ∑' j : ℤ, blockMaxDiff k (by omega) u j * |forwardDifference u k j| := by
    calc 0 < blockMaxDiff k (by omega) u j0 * |forwardDifference u k j0| := hterm_pos
      _ ≤ ∑' j : ℤ, blockMaxDiff k (by omega) u j * |forwardDifference u k j| :=
          (summable_canonicalTerm k hk u).le_tsum j0 fun j _ =>
            mul_nonneg (blockMaxDiff_nonneg k (by omega) u j) (abs_nonneg _)
  have hc_pos : 0 < 1 / ((k : ℝ) * (2 : ℝ) ^ (k - 1) * dualConst (k - 1)) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hd_pos : 0 < dualConst (k - 1) := dualConst_pos (k - 1)
    positivity
  exact lt_of_lt_of_le (mul_pos hc_pos hsum_pos) hge

/-! ### Section 3: Coercivity for k = 2 -/

lemma abs_signed_sq_sub_le (x y : ℝ) :
    |(|y| * y - |x| * x)| ≤ 2 * max |x| |y| * |y - x| := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy]
    have h1 : |y * y - x * x| = (y + x) * |y - x| := by
      have : y * y - x * x = (y + x) * (y - x) := by ring
      rw [this, abs_mul, abs_of_nonneg (by linarith)]
    rw [h1]
    have h2 : y + x ≤ 2 * max x y := by
      have := le_max_left x y; have := le_max_right x y; linarith
    nlinarith [abs_nonneg (y - x)]
  · rw [abs_of_nonneg hx, abs_of_nonpos hy]
    have h1 : |(-y) * y - x * x| = y * y + x * x := by
      rw [show (-y) * y - x * x = -(y * y + x * x) by ring, abs_neg,
        abs_of_nonneg (add_nonneg (mul_self_nonneg y) (mul_self_nonneg x))]
    have h2 : |y - x| = x - y := by
      rw [show y - x = -(x - y) by ring, abs_neg, abs_of_nonneg (by linarith)]
    rw [h1, h2]
    have hm1 : x ≤ max x (-y) := le_max_left x (-y)
    have hm2 : -y ≤ max x (-y) := le_max_right x (-y)
    nlinarith
  · rw [abs_of_nonpos hx, abs_of_nonneg hy]
    have h1 : |y * y - (-x) * x| = y * y + x * x := by
      rw [show y * y - (-x) * x = y * y + x * x by ring,
        abs_of_nonneg (add_nonneg (mul_self_nonneg y) (mul_self_nonneg x))]
    have h2 : |y - x| = y - x := abs_of_nonneg (by linarith)
    rw [h1, h2]
    have hm1 : -x ≤ max (-x) y := le_max_left (-x) y
    have hm2 : y ≤ max (-x) y := le_max_right (-x) y
    nlinarith
  · rw [abs_of_nonpos hx, abs_of_nonpos hy]
    have h1 : |(-y) * y - (-x) * x| = (-x - y) * |y - x| := by
      have : (-y) * y - (-x) * x = (-x - y) * (y - x) := by ring
      rw [this, abs_mul, abs_of_nonneg (by linarith)]
    rw [h1]
    have h2 : -x - y ≤ 2 * max (-x) (-y) := by
      have := le_max_left (-x) (-y); have := le_max_right (-x) (-y); linarith
    nlinarith [abs_nonneg (y - x)]

lemma coercivity_k2 (u : ℤ →₀ ℝ) :
    jumpPowerSum 2 u ≤ 4 * scaledDissipation 2 u := by
  unfold jumpPowerSum scaledDissipation
  change ∑' i : ℤ, |u (i + 1) - u i| ^ 3 ≤
      4 * ((maxAbs u) ^ 1 * ∑' i : ℤ, (u (i + 1) - u i) * reconstructedJump 2 u i)
  rw [pow_one]
  set a : ℤ → ℝ := forwardDifference u 1
  have ha_eq : ∀ i : ℤ, u (i + 1) - u i = a i := fun _ => rfl
  have h1 : ∑' i : ℤ, |a i| ^ 3 = ∑' i : ℤ, (u (i + 1) - u i) * (|a i| * a i) := by
    refine tsum_congr fun i => ?_
    rw [ha_eq]
    have : a i * (|a i| * a i) = |a i| * (a i) ^ 2 := by ring
    rw [this, ← sq_abs]
    ring
  have hsupp_u : (Function.support (fun i : ℤ => u i)).Finite := by
    obtain ⟨N, hN⟩ := exists_bound_support u
    exact finite_support_of_bound hN
  have hsupp_phi : (Function.support (fun i : ℤ => |a i| * a i)).Finite := by
    refine (finite_support_forwardDifference u 1).subset fun i hi => ?_
    simp only [Function.mem_support] at hi ⊢
    intro h0
    change a i = 0 at h0
    exact hi (by rw [h0, abs_zero, zero_mul])
  have hsbp : ∑' i : ℤ, (u (i + 1) - u i) * (|a i| * a i) =
      - ∑' i : ℤ, u (i + 1) * (|a (i + 1)| * a (i + 1) - |a i| * a i) := by
    have hcomm : (fun i : ℤ => (u (i + 1) - u i) * (|a i| * a i)) =
        (fun i : ℤ => (|a i| * a i) * (u (i + 1) - u i)) := by ext i; ring
    rw [hcomm, tsum_summation_by_parts _ _ hsupp_phi hsupp_u]
    congr 1
    refine tsum_congr fun i => by ring
  have hD2 : ∑' i : ℤ, (u (i + 1) - u i) * reconstructedJump 2 u i =
      (1 / 2 : ℝ) * ∑' j : ℤ, max |a j| |a (j + 1)| * |a (j + 1) - a j| := by
    rw [dissipation_eq_tsum_dualWalk 2 (le_refl 2) u, ← tsum_mul_left]
    refine tsum_congr fun j => ?_
    have hb := dualWalk_bounds u j 1
    have hch : (Nat.choose 1 (dualWalk u j 1 - j).toNat : ℝ) = 1 := by
      have hle : (dualWalk u j 1 - j).toNat ≤ 1 := by omega
      interval_cases (dualWalk u j 1 - j).toNat <;> simp
    rw [hch]
    have hdw : |a (dualWalk u j 1)| = max |a j| |a (j + 1)| := by
      simp only [dualWalk]
      change |a (if |a j| < |a (j + 1)| then j + 1 else j)| = max |a j| |a (j + 1)|
      split_ifs with hlt
      · rw [max_eq_right (le_of_lt hlt)]
      · rw [max_eq_left (not_lt.mp hlt)]
    have hd2 : forwardDifference u 2 j = a (j + 1) - a j := rfl
    change |a (dualWalk u j 1)| * |forwardDifference u 2 j| / ((2 : ℝ) * 1) = _
    rw [hdw, hd2]
    ring
  rw [hD2]
  have hsum_term : Summable (fun i : ℤ => u (i + 1) * (|a (i + 1)| * a (i + 1) - |a i| * a i)) := by
    apply summable_of_hasFiniteSupport
    exact hsupp_u.image (fun j => j - 1) |>.subset fun i hi => by
      simp only [Function.mem_support, Set.mem_image] at hi ⊢
      exact ⟨i + 1, left_ne_zero_of_mul hi, by ring⟩
  have hsum_rhs : Summable (fun j : ℤ => max |a j| |a (j + 1)| * |a (j + 1) - a j|) := by
    apply summable_of_hasFiniteSupport
    refine (finite_support_forwardDifference u 2).subset fun j hj => ?_
    simp only [Function.mem_support] at hj ⊢
    intro h0
    have : a (j + 1) - a j = 0 := h0
    exact hj (by rw [this, abs_zero, mul_zero])
  have hle_abs :
      - ∑' i : ℤ, u (i + 1) * (|a (i + 1)| * a (i + 1) - |a i| * a i) ≤
      ∑' i : ℤ, (2 * maxAbs u) * (max |a i| |a (i + 1)| * |a (i + 1) - a i|) := by
    calc - ∑' i : ℤ, u (i + 1) * (|a (i + 1)| * a (i + 1) - |a i| * a i)
        = ∑' i : ℤ, -(u (i + 1) * (|a (i + 1)| * a (i + 1) - |a i| * a i)) := by rw [tsum_neg]
      _ ≤ ∑' i : ℤ, (2 * maxAbs u) * (max |a i| |a (i + 1)| * |a (i + 1) - a i|) := by
          refine Summable.tsum_le_tsum ?_ hsum_term.neg (hsum_rhs.mul_left _)
          intro i
          calc -(u (i + 1) * (|a (i + 1)| * a (i + 1) - |a i| * a i))
              ≤ |u (i + 1) * (|a (i + 1)| * a (i + 1) - |a i| * a i)| := neg_le_abs _
            _ = |u (i + 1)| * |(|a (i + 1)| * a (i + 1) - |a i| * a i)| := abs_mul _ _
            _ ≤ maxAbs u * (2 * max |a i| |a (i + 1)| * |a (i + 1) - a i|) :=
                mul_le_mul (abs_le_maxAbs u (i + 1)) (abs_signed_sq_sub_le (a i) (a (i + 1)))
                  (abs_nonneg _) (maxAbs_nonneg u)
            _ = (2 * maxAbs u) * (max |a i| |a (i + 1)| * |a (i + 1) - a i|) := by ring
  calc ∑' i : ℤ, |u (i + 1) - u i| ^ 3
      = ∑' i : ℤ, |a i| ^ 3 := rfl
    _ = - ∑' i : ℤ, u (i + 1) * (|a (i + 1)| * a (i + 1) - |a i| * a i) := by rw [h1, hsbp]
    _ ≤ ∑' i : ℤ, (2 * maxAbs u) * (max |a i| |a (i + 1)| * |a (i + 1) - a i|) := hle_abs
    _ = (2 * maxAbs u) * ∑' i : ℤ, max |a i| |a (i + 1)| * |a (i + 1) - a i| := tsum_mul_left
    _ = 4 * (maxAbs u * ((1 / 2 : ℝ) * ∑' j : ℤ, max |a j| |a (j + 1)| * |a (j + 1) - a j|)) := by
        ring

/-! ### Section 4: Coercivity for odd k ≥ 3 (Hidden Square + Discrete Gagliardo-Nirenberg) -/

lemma tsum_sq_forwardDifference_eq (u : ℤ →₀ ℝ) (m : ℕ) :
    ∑' j : ℤ, (forwardDifference u (m + 1) j) ^ 2 =
      (-1 : ℝ) ^ m *
        ∑' j : ℤ, forwardDifference u 1 (j + (m : ℤ)) * forwardDifference u (2 * m + 1) j := by
  have hstep : ∀ r : ℕ, r ≤ m →
      ∑' j : ℤ, forwardDifference u (r + 1) (j + ((m - r : ℕ) : ℤ)) *
          forwardDifference u (2 * m + 1 - r) j =
      (-1 : ℝ) ^ r *
        ∑' j : ℤ, forwardDifference u 1 (j + (m : ℤ)) * forwardDifference u (2 * m + 1) j := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      have hr' : r ≤ m := by omega
      have hih := ih hr'
      set f : ℤ → ℝ := fun j => forwardDifference u (r + 1) (j + ((m - (r + 1) : ℕ) : ℤ))
      set g : ℤ → ℝ := forwardDifference u (2 * m + 1 - (r + 1))
      have hf_fin : (Function.support f).Finite := by
        have : Function.support f =
            (fun j => j - ((m - (r + 1) : ℕ) : ℤ)) '' Function.support (forwardDifference u (r + 1)) := by
          ext j
          simp only [f, Function.mem_support, Set.mem_image]
          constructor
          · intro h; exact ⟨j + ((m - (r + 1) : ℕ) : ℤ), h, by ring⟩
          · rintro ⟨x, hx, rfl⟩; simpa [sub_add_cancel] using hx
        rw [this]
        exact (finite_support_forwardDifference u (r + 1)).image _
      have hg_fin : (Function.support g).Finite :=
        finite_support_forwardDifference u (2 * m + 1 - (r + 1))
      have hshift_sbp :
          ∑' j : ℤ, forwardDifference u (r + 1) (j + ((m - r : ℕ) : ℤ)) *
              forwardDifference u (2 * m + 1 - r) j =
          - ∑' j : ℤ, forwardDifference u (r + 2) (j + ((m - (r + 1) : ℕ) : ℤ)) *
              forwardDifference u (2 * m + 1 - (r + 1)) j := by
        have heq1 : (fun j : ℤ =>
            forwardDifference u (r + 1) (j + ((m - r : ℕ) : ℤ)) *
              forwardDifference u (2 * m + 1 - r) j) =
          (fun j : ℤ => f (j + 1) * (g (j + 1) - g j)) := by
          ext j
          have hidx : j + ((m - r : ℕ) : ℤ) = (j + 1) + ((m - (r + 1) : ℕ) : ℤ) := by omega
          have hord : 2 * m + 1 - r = (2 * m + 1 - (r + 1)) + 1 := by omega
          rw [hidx, hord]
          rfl
        have hfg : ∑' j : ℤ, f (j + 1) * (g (j + 1) - g j) =
            - ∑' j : ℤ, (f (j + 1) - f j) * g j := by
          have h1 := tsum_summation_by_parts (fun j => f (j + 1)) g
            (by
              have : Function.support (fun j : ℤ => f (j + 1)) =
                  (fun j => j - 1) '' Function.support f := by
                ext j; simp only [Function.mem_support, Set.mem_image]
                constructor
                · intro h; exact ⟨j + 1, h, by ring⟩
                · rintro ⟨x, hx, rfl⟩; simpa using hx
              rw [this]; exact hf_fin.image _) hg_fin
          rw [h1]
          congr 1
          exact tsum_shift_int (fun j => (f (j + 1) - f j) * g j) 1
        rw [heq1, hfg]
        congr 1
        refine tsum_congr fun j => ?_
        have hfd : f (j + 1) - f j = forwardDifference u (r + 2) (j + ((m - (r + 1) : ℕ) : ℤ)) := by
          simp only [f]
          have : j + 1 + ((m - (r + 1) : ℕ) : ℤ) = j + ((m - (r + 1) : ℕ) : ℤ) + 1 := by ring
          rw [this]
          rfl
        rw [hfd]
      rw [hshift_sbp] at hih
      rw [pow_succ]
      linarith
  have hm := hstep m (le_refl m)
  simp only [Nat.sub_self, Nat.cast_zero, add_zero,
    show 2 * m + 1 - m = m + 1 by omega] at hm
  have hsq : ∑' j : ℤ, (forwardDifference u (m + 1) j) ^ 2 =
      ∑' j : ℤ, forwardDifference u (m + 1) j * forwardDifference u (m + 1) j := by
    refine tsum_congr fun j => sq _
  rw [hsq, hm]

lemma hidden_square_bound (m : ℕ) (hm : 1 ≤ m) (u : ℤ →₀ ℝ) :
    ∑' j : ℤ, (forwardDifference u (m + 1) j) ^ 2 ≤
      ((2 * m + 1 : ℝ) * (2 : ℝ) ^ (2 * m) * dualConst (2 * m)) *
        ∑' i : ℤ, (u (i + 1) - u i) * reconstructedJump (2 * m + 1) u i := by
  have hk : 2 ≤ 2 * m + 1 := by omega
  have hge := dissipation_ge_canonical (2 * m + 1) hk u
  have hsub : 2 * m + 1 - 1 = 2 * m := by omega
  rw [hsub] at hge
  have hc_pos : 0 < ((2 * m + 1 : ℝ) * (2 : ℝ) ^ (2 * m) * dualConst (2 * m)) := by
    have hd := dualConst_pos (2 * m)
    positivity
  have hcan : ∑' j : ℤ, blockMaxDiff (2 * m + 1) (by omega) u j *
        |forwardDifference u (2 * m + 1) j| ≤
      ((2 * m + 1 : ℝ) * (2 : ℝ) ^ (2 * m) * dualConst (2 * m)) *
        ∑' i : ℤ, (u (i + 1) - u i) * reconstructedJump (2 * m + 1) u i := by
    have hmul := mul_le_mul_of_nonneg_left hge hc_pos.le
    have hcancel : ((2 * m + 1 : ℝ) * (2 : ℝ) ^ (2 * m) * dualConst (2 * m)) *
        (1 / ((2 * m + 1 : ℝ) * (2 : ℝ) ^ (2 * m) * dualConst (2 * m)) *
          ∑' j : ℤ, blockMaxDiff (2 * m + 1) (by omega) u j *
            |forwardDifference u (2 * m + 1) j|) =
        ∑' j : ℤ, blockMaxDiff (2 * m + 1) (by omega) u j *
          |forwardDifference u (2 * m + 1) j| := by
      have hd_ne : dualConst (2 * m) ≠ 0 := (dualConst_pos (2 * m)).ne'
      have h2m1_ne : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hc_pos.ne', hd_ne, h2m1_ne]
    have hcast : ((2 * m + 1 : ℕ) : ℝ) = (2 * m + 1 : ℝ) := by push_cast; ring
    rw [hcast] at hmul
    linarith [hmul, hcancel]
  refine le_trans ?_ hcan
  rw [tsum_sq_forwardDifference_eq u m]
  have hsumm : Summable (fun j : ℤ =>
      forwardDifference u 1 (j + (m : ℤ)) * forwardDifference u (2 * m + 1) j) := by
    apply summable_of_hasFiniteSupport
    refine (finite_support_forwardDifference u (2 * m + 1)).subset fun j hj => ?_
    simp only [Function.mem_support] at hj ⊢
    exact right_ne_zero_of_mul hj
  calc (-1 : ℝ) ^ m * ∑' j : ℤ,
        forwardDifference u 1 (j + (m : ℤ)) * forwardDifference u (2 * m + 1) j
      ≤ |(-1 : ℝ) ^ m * ∑' j : ℤ,
        forwardDifference u 1 (j + (m : ℤ)) * forwardDifference u (2 * m + 1) j| := le_abs_self _
    _ = |∑' j : ℤ, forwardDifference u 1 (j + (m : ℤ)) * forwardDifference u (2 * m + 1) j| := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    _ ≤ ∑' j : ℤ, |forwardDifference u 1 (j + (m : ℤ)) * forwardDifference u (2 * m + 1) j| := by
        obtain ⟨N, hN⟩ := exists_bound_support u
        set M : ℕ := N + 2 * m + 2
        have hfin1 : ∑' j : ℤ, forwardDifference u 1 (j + (m : ℤ)) * forwardDifference u (2 * m + 1) j =
            ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
              forwardDifference u 1 (j + (m : ℤ)) * forwardDifference u (2 * m + 1) j := by
          rw [tsum_eq_sum]
          intro j hj
          have h0 : forwardDifference u (2 * m + 1) j = 0 :=
            forwardDifference_support_subset u N (2 * m + 1) hN j (by
              simp only [Finset.mem_Icc] at hj; omega)
          rw [h0, mul_zero]
        have hfin2 : ∑' j : ℤ, |forwardDifference u 1 (j + (m : ℤ)) * forwardDifference u (2 * m + 1) j| =
            ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
              |forwardDifference u 1 (j + (m : ℤ)) * forwardDifference u (2 * m + 1) j| := by
          rw [tsum_eq_sum]
          intro j hj
          have h0 : forwardDifference u (2 * m + 1) j = 0 :=
            forwardDifference_support_subset u N (2 * m + 1) hN j (by
              simp only [Finset.mem_Icc] at hj; omega)
          rw [h0, mul_zero, abs_zero]
        rw [hfin1, hfin2]
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑' j : ℤ, blockMaxDiff (2 * m + 1) (by omega) u j * |forwardDifference u (2 * m + 1) j| := by
        refine Summable.tsum_le_tsum ?_ hsumm.abs (summable_canonicalTerm (2 * m + 1) hk u)
        intro j
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right
          (abs_diff_le_blockMaxDiff (2 * m + 1) (by omega) u j (s := m) (by omega))
          (abs_nonneg _)

lemma hasDerivAt_signed_rpow (α : ℝ) (hα : 0 < α) (x : ℝ) :
    HasDerivAt (fun t : ℝ => |t| ^ α * t) ((α + 1) * |x| ^ α) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun t : ℝ => |t| ^ α * t) =ᶠ[nhds x] (fun t : ℝ => -((-t) ^ (α + 1))) := by
      filter_upwards [gt_mem_nhds hx] with t ht
      rw [abs_of_neg ht, Real.rpow_add (neg_pos.mpr ht), Real.rpow_one]
      ring
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have h1 : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id x).neg
    have h2 := h1.rpow_const (p := α + 1) (Or.inl (neg_pos.mpr hx).ne')
    have h3 : HasDerivAt (fun t : ℝ => -((-t) ^ (α + 1)))
        (-(-1 * (α + 1) * (-x) ^ (α + 1 - 1))) x := h2.neg
    refine h3.congr_deriv ?_
    rw [abs_of_neg hx, add_sub_cancel_right]
    ring
  · rw [abs_zero, Real.zero_rpow hα.ne', mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Tendsto (fun t : ℝ => |t| ^ α) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
      have hc : ContinuousAt (fun t : ℝ => |t| ^ α) 0 :=
        (continuous_abs.rpow_const fun _ => Or.inr hα.le).continuousAt
      simpa [abs_zero, Real.zero_rpow hα.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    simp only [zero_add, abs_zero, Real.zero_rpow hα.ne', mul_zero, sub_zero, smul_eq_mul]
    field_simp [ht']
  · have hev : (fun t : ℝ => |t| ^ α * t) =ᶠ[nhds x] (fun t : ℝ => t ^ (α + 1)) := by
      filter_upwards [lt_mem_nhds hx] with t ht
      rw [abs_of_pos ht, Real.rpow_add ht, Real.rpow_one]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have h1 : HasDerivAt (fun t : ℝ => t ^ (α + 1)) (1 * (α + 1) * x ^ (α + 1 - 1)) x :=
      (hasDerivAt_id x).rpow_const (p := α + 1) (Or.inl hx.ne')
    refine h1.congr_deriv ?_
    rw [abs_of_pos hx, add_sub_cancel_right]
    ring

lemma abs_signed_rpow_sub_le (α : ℝ) (hα : 0 < α) (x y : ℝ) :
    |(|y| ^ α * y - |x| ^ α * x)| ≤ (α + 1) * (|x| ^ α + |y| ^ α) * |y - x| := by
  have hlt : ∀ a b : ℝ, a < b →
      |(|b| ^ α * b - |a| ^ α * a)| ≤ (α + 1) * (|a| ^ α + |b| ^ α) * |b - a| := by
    intro a b hab
    have hd : ∀ t ∈ Set.Ioo a b, HasDerivAt (fun s : ℝ => |s| ^ α * s) ((α + 1) * |t| ^ α) t :=
      fun t _ => hasDerivAt_signed_rpow α hα t
    have hcont : ContinuousOn (fun s : ℝ => |s| ^ α * s) (Set.Icc a b) :=
      ((continuous_abs.rpow_const fun _ => Or.inr hα.le).mul continuous_id).continuousOn
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => |s| ^ α * s)
      (fun t => (α + 1) * |t| ^ α) hab hcont hd
    have heq : |b| ^ α * b - |a| ^ α * a = ((α + 1) * |c| ^ α) * (b - a) := by
      have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
      field_simp [hne] at hslope
      linarith
    rw [heq, abs_mul, abs_of_nonneg (by positivity)]
    have hc_le : |c| ≤ max |a| |b| := by
      rw [abs_le]
      constructor
      · have := le_max_left |a| |b|; have := neg_abs_le a; linarith [hc.1]
      · have := le_max_right |a| |b|; have := le_abs_self b; linarith [hc.2]
    have hcpow : |c| ^ α ≤ |a| ^ α + |b| ^ α := by
      calc |c| ^ α ≤ (max |a| |b|) ^ α := Real.rpow_le_rpow (abs_nonneg c) hc_le hα.le
        _ ≤ max (|a| ^ α) (|b| ^ α) := by
            rcases le_total |a| |b| with h | h
            · rw [max_eq_right h]; exact le_max_right _ _
            · rw [max_eq_left h]; exact le_max_left _ _
        _ ≤ |a| ^ α + |b| ^ α := by
            have ha0 : 0 ≤ |a| ^ α := Real.rpow_nonneg (abs_nonneg a) α
            have hb0 : 0 ≤ |b| ^ α := Real.rpow_nonneg (abs_nonneg b) α
            exact max_le (by linarith) (by linarith)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcpow (by linarith)) (abs_nonneg _)
  rcases lt_trichotomy x y with h | rfl | h
  · exact hlt x y h
  · simp
  · rw [abs_sub_comm, abs_sub_comm y x, add_comm (|x| ^ α)]
    exact hlt y x h

lemma finset_holder_two {ι : Type*} (S : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) (hg : ∀ i ∈ S, 0 ≤ g i)
    {p q : ℝ} (hp : 1 < p) (hsum : 1 / p + 1 / q = 1) :
    ∑ i ∈ S, f i * g i ≤
      (∑ i ∈ S, (f i) ^ p) ^ (1 / p) * (∑ i ∈ S, (g i) ^ q) ^ (1 / q) := by
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    exact ⟨hp, by simpa [one_div] using hsum⟩
  have h1 := Real.inner_le_Lp_mul_Lq S f g hpq
  have hL : ∑ i ∈ S, f i * g i = ∑ i ∈ S, f i * g i := rfl
  have hf_abs : ∑ i ∈ S, |f i| ^ p = ∑ i ∈ S, (f i) ^ p :=
    Finset.sum_congr rfl fun i hi => by rw [abs_of_nonneg (hf i hi)]
  have hg_abs : ∑ i ∈ S, |g i| ^ q = ∑ i ∈ S, (g i) ^ q :=
    Finset.sum_congr rfl fun i hi => by rw [abs_of_nonneg (hg i hi)]
  rw [hf_abs, hg_abs] at h1
  exact h1

lemma finset_holder_three {ι : Type*} (S : Finset ι) (f g h : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) (hg : ∀ i ∈ S, 0 ≤ g i) (hh : ∀ i ∈ S, 0 ≤ h i)
    {p q r : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hsum : 1 / p + 1 / q + 1 / r = 1) :
    ∑ i ∈ S, f i * g i * h i ≤
      (∑ i ∈ S, (f i) ^ p) ^ (1 / p) *
      (∑ i ∈ S, (g i) ^ q) ^ (1 / q) *
      (∑ i ∈ S, (h i) ^ r) ^ (1 / r) := by
  have h1r : 0 < 1 - 1 / r := by
    have : 1 / r < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  set u : ℝ := (1 - 1 / r)⁻¹
  have hu_pos : 0 < u := inv_pos.mpr h1r
  have hu_gt1 : 1 < u := by
    rw [one_lt_inv₀ h1r]
    have : 0 < 1 / r := by positivity
    linarith
  have hur : 1 / u + 1 / r = 1 := by
    simp only [u, one_div, inv_inv]
    ring
  have hstep1 := finset_holder_two S (fun i => f i * g i) h
    (fun i hi => mul_nonneg (hf i hi) (hg i hi)) hh hu_gt1 hur
  have h1u : 1 / u = 1 / p + 1 / q := by linarith
  have hpu_gt1 : 1 < p / u := by
    rw [one_lt_div hu_pos]
    have h1p : 1 / p < 1 / u := by
      have : 0 < 1 / q := by positivity
      linarith
    rw [one_div_lt_one_div (by linarith) hu_pos] at h1p
    exact h1p
  have hqu_sum : 1 / (p / u) + 1 / (q / u) = 1 := by
    have hu_ne : u ≠ 0 := hu_pos.ne'
    have hp_ne : p ≠ 0 := by linarith
    have hq_ne : q ≠ 0 := by linarith
    have : 1 / (p / u) + 1 / (q / u) = u * (1 / p + 1 / q) := by field_simp
    rw [this, ← h1u, one_div, mul_inv_cancel₀ hu_ne]
  have hstep2 := finset_holder_two S (fun i => (f i) ^ u) (fun i => (g i) ^ u)
    (fun i hi => Real.rpow_nonneg (hf i hi) u)
    (fun i hi => Real.rpow_nonneg (hg i hi) u)
    hpu_gt1 hqu_sum
  have hfg_pow : ∑ i ∈ S, (f i * g i) ^ u = ∑ i ∈ S, (f i) ^ u * (g i) ^ u :=
    Finset.sum_congr rfl fun i hi => Real.mul_rpow (hf i hi) (hg i hi)
  have hf_pow : ∑ i ∈ S, ((f i) ^ u) ^ (p / u) = ∑ i ∈ S, (f i) ^ p :=
    Finset.sum_congr rfl fun i hi => by
      rw [← Real.rpow_mul (hf i hi), mul_div_cancel₀ p hu_pos.ne']
  have hg_pow : ∑ i ∈ S, ((g i) ^ u) ^ (q / u) = ∑ i ∈ S, (g i) ^ q :=
    Finset.sum_congr rfl fun i hi => by
      rw [← Real.rpow_mul (hg i hi), mul_div_cancel₀ q hu_pos.ne']
  rw [hf_pow, hg_pow] at hstep2
  have hsum_f_nn : 0 ≤ ∑ i ∈ S, (f i) ^ p :=
    Finset.sum_nonneg fun i hi => Real.rpow_nonneg (hf i hi) p
  have hsum_g_nn : 0 ≤ ∑ i ∈ S, (g i) ^ q :=
    Finset.sum_nonneg fun i hi => Real.rpow_nonneg (hg i hi) q
  have hsum_h_nn : 0 ≤ ∑ i ∈ S, (h i) ^ r :=
    Finset.sum_nonneg fun i hi => Real.rpow_nonneg (hh i hi) r
  have hfg_nn : 0 ≤ ∑ i ∈ S, (f i * g i) ^ u :=
    Finset.sum_nonneg fun i hi => Real.rpow_nonneg (mul_nonneg (hf i hi) (hg i hi)) u
  have hfg_le : ∑ i ∈ S, (f i * g i) ^ u ≤
      (∑ i ∈ S, (f i) ^ p) ^ (1 / (p / u)) * (∑ i ∈ S, (g i) ^ q) ^ (1 / (q / u)) := by
    rw [hfg_pow]; exact hstep2
  have hrpow := Real.rpow_le_rpow hfg_nn hfg_le (by positivity : (0 : ℝ) ≤ 1 / u)
  rw [Real.mul_rpow (Real.rpow_nonneg hsum_f_nn _) (Real.rpow_nonneg hsum_g_nn _),
    ← Real.rpow_mul hsum_f_nn, ← Real.rpow_mul hsum_g_nn] at hrpow
  have hexp_p : (1 / (p / u)) * (1 / u) = 1 / p := by
    field_simp [hu_pos.ne', show p ≠ 0 by linarith]
  have hexp_q : (1 / (q / u)) * (1 / u) = 1 / q := by
    field_simp [hu_pos.ne', show q ≠ 0 by linarith]
  rw [hexp_p, hexp_q] at hrpow
  calc ∑ i ∈ S, f i * g i * h i
      ≤ (∑ i ∈ S, (f i * g i) ^ u) ^ (1 / u) * (∑ i ∈ S, (h i) ^ r) ^ (1 / r) := hstep1
    _ ≤ ((∑ i ∈ S, (f i) ^ p) ^ (1 / p) * (∑ i ∈ S, (g i) ^ q) ^ (1 / q)) *
        (∑ i ∈ S, (h i) ^ r) ^ (1 / r) :=
        mul_le_mul_of_nonneg_right hrpow (Real.rpow_nonneg hsum_h_nn _)

noncomputable def lpNormDiff (u : ℤ →₀ ℝ) (j : ℕ) (p : ℝ) : ℝ :=
  (∑' i : ℤ, |forwardDifference u j i| ^ p) ^ (1 / p)

lemma lpNormDiff_nonneg (u : ℤ →₀ ℝ) (j : ℕ) (p : ℝ) : 0 ≤ lpNormDiff u j p := by
  unfold lpNormDiff
  refine Real.rpow_nonneg (tsum_nonneg fun i => Real.rpow_nonneg (abs_nonneg _) p) _

lemma lpNormDiff_rpow_eq (u : ℤ →₀ ℝ) (j : ℕ) {p : ℝ} (hp : 0 < p) :
    (lpNormDiff u j p) ^ p = ∑' i : ℤ, |forwardDifference u j i| ^ p := by
  unfold lpNormDiff
  rw [← Real.rpow_mul (tsum_nonneg fun i => Real.rpow_nonneg (abs_nonneg _) p),
    one_div_mul_cancel hp.ne', Real.rpow_one]

lemma tsum_abs_rpow_eq_sum (u : ℤ →₀ ℝ) (j : ℕ) {p : ℝ} (hp : 0 < p)
    {M : ℕ} (hM : ∀ i : ℤ, ¬ (-(M : ℤ) ≤ i ∧ i ≤ (M : ℤ)) → forwardDifference u j i = 0) :
    ∑' i : ℤ, |forwardDifference u j i| ^ p =
      ∑ i ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), |forwardDifference u j i| ^ p := by
  rw [tsum_eq_sum]
  intro i hi
  have h0 : forwardDifference u j i = 0 := hM i (by simpa [Finset.mem_Icc] using hi)
  rw [h0, abs_zero, Real.zero_rpow hp.ne']

lemma gagliardo_step_one (u : ℤ →₀ ℝ) {r : ℕ} (hr : 2 ≤ r) :
    (lpNormDiff u 1 (2 * (r : ℝ))) ^ 2 ≤
      2 * (2 * (r : ℝ) - 1) * maxAbs u * lpNormDiff u 2 (r : ℝ) := by
  set p : ℝ := 2 * (r : ℝ)
  set s : ℝ := (r : ℝ)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hp_gt2 : 2 < p := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    dsimp only [p]; linarith
  have hα : 0 < p - 2 := by linarith
  set a : ℤ → ℝ := forwardDifference u 1
  set c : ℤ → ℝ := forwardDifference u 2
  obtain ⟨N, hN⟩ := exists_bound_support u
  set M : ℕ := N + 5
  have hu_supp : ∀ i : ℤ, ¬ (-(M : ℤ) ≤ i ∧ i ≤ (M : ℤ)) → u i = 0 := fun i hi =>
    hN i (by omega)
  have ha_supp : ∀ i : ℤ, ¬ (-(M : ℤ) ≤ i ∧ i ≤ (M : ℤ)) → a i = 0 := fun i hi =>
    forwardDifference_support_subset u N 1 hN i (by omega)
  have hc_supp : ∀ i : ℤ, ¬ (-(M : ℤ) ≤ i ∧ i ≤ (M : ℤ)) → c i = 0 := fun i hi =>
    forwardDifference_support_subset u N 2 hN i (by omega)
  have ha1_supp : ∀ i : ℤ, ¬ (-(M : ℤ) ≤ i ∧ i ≤ (M : ℤ)) → a (i + 1) = 0 := fun i hi =>
    forwardDifference_support_subset u N 1 hN (i + 1) (by omega)
  let phi : ℝ → ℝ := fun x => |x| ^ (p - 2) * x
  have hphi0 : phi 0 = 0 := by simp [phi]
  have hsupp_u : (Function.support (fun i : ℤ => u i)).Finite := finite_support_of_bound hu_supp
  have hsupp_phi : (Function.support (fun i : ℤ => phi (a i))).Finite := by
    refine (finite_support_of_bound ha_supp).subset fun i hi => ?_
    simp only [Function.mem_support] at hi ⊢
    intro h0; exact hi (by rw [h0, hphi0])
  have hpow_eq : ∑' i : ℤ, |a i| ^ p = ∑' i : ℤ, (u (i + 1) - u i) * phi (a i) := by
    refine tsum_congr fun i => ?_
    change |a i| ^ p = a i * (|a i| ^ (p - 2) * a i)
    have hmul : a i * (|a i| ^ (p - 2) * a i) = |a i| ^ (p - 2) * (a i) ^ 2 := by ring
    rw [hmul, ← sq_abs]
    by_cases ha0 : a i = 0
    · rw [ha0, abs_zero, Real.zero_rpow (by linarith), sq, zero_mul, mul_zero]
    · have habs : 0 < |a i| := abs_pos.mpr ha0
      rw [← Real.rpow_natCast |a i| 2, ← Real.rpow_add habs]
      norm_num
  have hsbp : ∑' i : ℤ, (u (i + 1) - u i) * phi (a i) =
      - ∑' i : ℤ, u (i + 1) * (phi (a (i + 1)) - phi (a i)) := by
    have hcomm : (fun i : ℤ => (u (i + 1) - u i) * phi (a i)) =
        (fun i : ℤ => phi (a i) * (u (i + 1) - u i)) := by ext i; ring
    rw [hcomm, tsum_summation_by_parts _ _ hsupp_phi hsupp_u]
    congr 1; refine tsum_congr fun i => by ring
  set S : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hsbp_fin : - ∑' i : ℤ, u (i + 1) * (phi (a (i + 1)) - phi (a i)) =
      - ∑ i ∈ S, u (i + 1) * (phi (a (i + 1)) - phi (a i)) := by
    congr 1
    rw [tsum_eq_sum]
    intro i hi
    have hhi : ¬ (-(M : ℤ) ≤ i ∧ i ≤ (M : ℤ)) := by simpa [S, Finset.mem_Icc] using hi
    have h1 : a (i + 1) = 0 := ha1_supp i hhi
    have h0 : a i = 0 := ha_supp i hhi
    rw [h1, h0, sub_self, mul_zero]
  have hbound_sum : ∑' i : ℤ, |a i| ^ p ≤
      (p - 1) * maxAbs u *
        (∑ i ∈ S, |c i| * |a i| ^ (p - 2) + ∑ i ∈ S, |c i| * |a (i + 1)| ^ (p - 2)) := by
    rw [hpow_eq, hsbp, hsbp_fin, ← Finset.sum_add_distrib, Finset.mul_sum]
    calc - ∑ i ∈ S, u (i + 1) * (phi (a (i + 1)) - phi (a i))
        ≤ |∑ i ∈ S, u (i + 1) * (phi (a (i + 1)) - phi (a i))| := neg_le_abs _
      _ ≤ ∑ i ∈ S, |u (i + 1) * (phi (a (i + 1)) - phi (a i))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ S, (p - 1) * maxAbs u *
            (|c i| * |a i| ^ (p - 2) + |c i| * |a (i + 1)| ^ (p - 2)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          have hsub := abs_signed_rpow_sub_le (p - 2) hα (a i) (a (i + 1))
          have hci : a (i + 1) - a i = c i := rfl
          rw [hci] at hsub
          have hp1 : p - 2 + 1 = p - 1 := by ring
          rw [hp1] at hsub
          calc |u (i + 1)| * |phi (a (i + 1)) - phi (a i)|
              ≤ maxAbs u * ((p - 1) * (|a i| ^ (p - 2) + |a (i + 1)| ^ (p - 2)) * |c i|) :=
                mul_le_mul (abs_le_maxAbs u (i + 1)) hsub (abs_nonneg _) (maxAbs_nonneg u)
            _ = (p - 1) * maxAbs u *
                (|c i| * |a i| ^ (p - 2) + |c i| * |a (i + 1)| ^ (p - 2)) := by ring
  set t : ℝ := p / (p - 2)
  have hs_gt1 : 1 < s := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    dsimp only [s]; linarith
  have hst : 1 / s + 1 / t = 1 := by
    dsimp only [s, t, p]
    field_simp [hr_pos.ne', hα.ne']
    ring
  have hhol1 := finset_holder_two S (fun i => |c i|) (fun i => |a i| ^ (p - 2))
    (fun i _ => abs_nonneg _) (fun i _ => Real.rpow_nonneg (abs_nonneg _) _) hs_gt1 hst
  have hhol2 := finset_holder_two S (fun i => |c i|) (fun i => |a (i + 1)| ^ (p - 2))
    (fun i _ => abs_nonneg _) (fun i _ => Real.rpow_nonneg (abs_nonneg _) _) hs_gt1 hst
  have hpow_a : ∀ g : ℤ → ℝ,
      ∑ i ∈ S, (|g i| ^ (p - 2)) ^ t = ∑ i ∈ S, |g i| ^ p := fun g =>
    Finset.sum_congr rfl fun i _ => by
      rw [← Real.rpow_mul (abs_nonneg _)]
      have : (p - 2) * t = p := by dsimp only [t]; field_simp [hα.ne']
      rw [this]
  rw [hpow_a a] at hhol1
  rw [hpow_a (fun i => a (i + 1))] at hhol2
  have hSa_eq : ∑ i ∈ S, |a i| ^ p = ∑' i : ℤ, |a i| ^ p :=
    (tsum_abs_rpow_eq_sum u 1 (by linarith) ha_supp).symm
  have hSa1_eq : ∑ i ∈ S, |a (i + 1)| ^ p = ∑' i : ℤ, |a i| ^ p := by
    have hts : ∑' i : ℤ, |a (i + 1)| ^ p = ∑' i : ℤ, |a i| ^ p :=
      tsum_shift_int (fun i => |a i| ^ p) 1
    rw [← hts, tsum_eq_sum]
    intro i hi
    have h0 : a (i + 1) = 0 := ha1_supp i (by simpa [S, Finset.mem_Icc] using hi)
    rw [h0, abs_zero, Real.zero_rpow (by linarith)]
  have hSc_eq : ∑ i ∈ S, |c i| ^ s = ∑' i : ℤ, |c i| ^ s :=
    (tsum_abs_rpow_eq_sum u 2 hr_pos hc_supp).symm
  rw [hSa_eq, hSc_eq] at hhol1
  rw [hSa1_eq, hSc_eq] at hhol2
  have hcomb : ∑' i : ℤ, |a i| ^ p ≤
      2 * (p - 1) * maxAbs u * lpNormDiff u 2 s *
        (∑' i : ℤ, |a i| ^ p) ^ (1 / t) := by
    have hnn : 0 ≤ (p - 1) * maxAbs u := mul_nonneg (by linarith) (maxAbs_nonneg u)
    have hsum2 : ∑ i ∈ S, |c i| * |a i| ^ (p - 2) + ∑ i ∈ S, |c i| * |a (i + 1)| ^ (p - 2) ≤
        2 * lpNormDiff u 2 s * (∑' i : ℤ, |a i| ^ p) ^ (1 / t) := by
      unfold lpNormDiff
      linarith
    calc ∑' i : ℤ, |a i| ^ p
        ≤ (p - 1) * maxAbs u *
            (∑ i ∈ S, |c i| * |a i| ^ (p - 2) + ∑ i ∈ S, |c i| * |a (i + 1)| ^ (p - 2)) := hbound_sum
      _ ≤ (p - 1) * maxAbs u * (2 * lpNormDiff u 2 s * (∑' i : ℤ, |a i| ^ p) ^ (1 / t)) :=
          mul_le_mul_of_nonneg_left hsum2 hnn
      _ = 2 * (p - 1) * maxAbs u * lpNormDiff u 2 s * (∑' i : ℤ, |a i| ^ p) ^ (1 / t) := by ring
  by_cases hN0 : lpNormDiff u 1 p = 0
  · rw [hN0, sq, zero_mul]
    have hM0 := maxAbs_nonneg u
    have hL0 := lpNormDiff_nonneg u 2 s
    have hp1 : 0 ≤ 2 * (r : ℝ) - 1 := by linarith
    positivity
  · have hN_pos : 0 < lpNormDiff u 1 p := lt_of_le_of_ne (lpNormDiff_nonneg u 1 p) (Ne.symm hN0)
    have hLp : ∑' i : ℤ, |a i| ^ p = (lpNormDiff u 1 p) ^ p :=
      (lpNormDiff_rpow_eq u 1 (by linarith)).symm
    rw [hLp, ← Real.rpow_mul hN_pos.le] at hcomb
    have hexp : p * (1 / t) = p - 2 := by dsimp only [t]; field_simp [show p ≠ 0 by linarith, hα.ne']
    rw [hexp] at hcomb
    have hsplit : (lpNormDiff u 1 p) ^ p = (lpNormDiff u 1 p) ^ 2 * (lpNormDiff u 1 p) ^ (p - 2) := by
      rw [← Real.rpow_natCast (lpNormDiff u 1 p) 2, ← Real.rpow_add hN_pos]
      norm_num
    rw [hsplit] at hcomb
    have hpos_pow : 0 < (lpNormDiff u 1 p) ^ (p - 2) := Real.rpow_pos_of_pos hN_pos _
    exact le_of_mul_le_mul_right hcomb hpos_pow

lemma gagliardo_step_mid (u : ℤ →₀ ℝ) {r j : ℕ} (hj2 : 2 ≤ j) (hjr : j + 1 ≤ r) :
    (lpNormDiff u j (2 * (r : ℝ) / (j : ℝ))) ^ 2 ≤
      2 * (2 * (r : ℝ) / (j : ℝ) - 1) *
        lpNormDiff u (j - 1) (2 * (r : ℝ) / ((j - 1 : ℕ) : ℝ)) *
        lpNormDiff u (j + 1) (2 * (r : ℝ) / ((j + 1 : ℕ) : ℝ)) := by
  set p : ℝ := 2 * (r : ℝ) / (j : ℝ)
  set q : ℝ := 2 * (r : ℝ) / ((j - 1 : ℕ) : ℝ)
  set s : ℝ := 2 * (r : ℝ) / ((j + 1 : ℕ) : ℝ)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hj1_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < j - 1 by omega)
  have hjp1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < j + 1 by omega)
  have hp_gt2 : 2 < p := by
    dsimp only [p]
    rw [lt_div_iff₀ hj_pos]
    have : (j : ℝ) < (r : ℝ) := by exact_mod_cast (show j < r by omega)
    linarith
  have hα : 0 < p - 2 := by linarith
  have hq_gt1 : 1 < q := by
    dsimp only [q]
    rw [one_lt_div hj1_pos]
    have : ((j - 1 : ℕ) : ℝ) < 2 * (r : ℝ) := by exact_mod_cast (show j - 1 < 2 * r by omega)
    linarith
  have hs_gt1 : 1 < s := by
    dsimp only [s]
    rw [one_lt_div hjp1_pos]
    have : ((j + 1 : ℕ) : ℝ) < 2 * (r : ℝ) := by exact_mod_cast (show j + 1 < 2 * r by omega)
    linarith
  set f : ℤ → ℝ := forwardDifference u (j - 1)
  set b : ℤ → ℝ := forwardDifference u j
  set c : ℤ → ℝ := forwardDifference u (j + 1)
  have hfb : ∀ i : ℤ, f (i + 1) - f i = b i := fun i => by
    have hj_eq : j = (j - 1) + 1 := by omega
    dsimp only [f, b]
    conv_rhs => rw [hj_eq]
    rfl
  obtain ⟨N, hN⟩ := exists_bound_support u
  set M : ℕ := N + r + 5
  have hf_supp : ∀ i : ℤ, ¬ (-(M : ℤ) ≤ i ∧ i ≤ (M : ℤ)) → f i = 0 := fun i hi =>
    forwardDifference_support_subset u N (j - 1) hN i (by omega)
  have hb_supp : ∀ i : ℤ, ¬ (-(M : ℤ) ≤ i ∧ i ≤ (M : ℤ)) → b i = 0 := fun i hi =>
    forwardDifference_support_subset u N j hN i (by omega)
  have hc_supp : ∀ i : ℤ, ¬ (-(M : ℤ) ≤ i ∧ i ≤ (M : ℤ)) → c i = 0 := fun i hi =>
    forwardDifference_support_subset u N (j + 1) hN i (by omega)
  have hf1_supp : ∀ i : ℤ, ¬ (-(M : ℤ) ≤ i ∧ i ≤ (M : ℤ)) → f (i + 1) = 0 := fun i hi =>
    forwardDifference_support_subset u N (j - 1) hN (i + 1) (by omega)
  have hb1_supp : ∀ i : ℤ, ¬ (-(M : ℤ) ≤ i ∧ i ≤ (M : ℤ)) → b (i + 1) = 0 := fun i hi =>
    forwardDifference_support_subset u N j hN (i + 1) (by omega)
  let phi : ℝ → ℝ := fun x => |x| ^ (p - 2) * x
  have hphi0 : phi 0 = 0 := by simp [phi]
  have hsupp_f : (Function.support f).Finite := finite_support_of_bound hf_supp
  have hsupp_phi : (Function.support (fun i : ℤ => phi (b i))).Finite := by
    refine (finite_support_of_bound hb_supp).subset fun i hi => ?_
    simp only [Function.mem_support] at hi ⊢
    intro h0; exact hi (by rw [h0, hphi0])
  have hpow_eq : ∑' i : ℤ, |b i| ^ p = ∑' i : ℤ, (f (i + 1) - f i) * phi (b i) := by
    refine tsum_congr fun i => ?_
    rw [hfb i]
    change |b i| ^ p = b i * (|b i| ^ (p - 2) * b i)
    have hmul : b i * (|b i| ^ (p - 2) * b i) = |b i| ^ (p - 2) * (b i) ^ 2 := by ring
    rw [hmul, ← sq_abs]
    by_cases hb0 : b i = 0
    · rw [hb0, abs_zero, Real.zero_rpow (by linarith), sq, zero_mul, mul_zero]
    · have habs : 0 < |b i| := abs_pos.mpr hb0
      rw [← Real.rpow_natCast |b i| 2, ← Real.rpow_add habs]
      norm_num
  have hsbp : ∑' i : ℤ, (f (i + 1) - f i) * phi (b i) =
      - ∑' i : ℤ, f (i + 1) * (phi (b (i + 1)) - phi (b i)) := by
    have hcomm : (fun i : ℤ => (f (i + 1) - f i) * phi (b i)) =
        (fun i : ℤ => phi (b i) * (f (i + 1) - f i)) := by ext i; ring
    rw [hcomm, tsum_summation_by_parts _ _ hsupp_phi hsupp_f]
    congr 1; refine tsum_congr fun i => by ring
  set S : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hsbp_fin : - ∑' i : ℤ, f (i + 1) * (phi (b (i + 1)) - phi (b i)) =
      - ∑ i ∈ S, f (i + 1) * (phi (b (i + 1)) - phi (b i)) := by
    congr 1
    rw [tsum_eq_sum]
    intro i hi
    have hhi : ¬ (-(M : ℤ) ≤ i ∧ i ≤ (M : ℤ)) := by simpa [S, Finset.mem_Icc] using hi
    rw [hf1_supp i hhi, zero_mul]
  have hbound_sum : ∑' i : ℤ, |b i| ^ p ≤
      (p - 1) *
        (∑ i ∈ S, |f (i + 1)| * |c i| * |b i| ^ (p - 2) +
         ∑ i ∈ S, |f (i + 1)| * |c i| * |b (i + 1)| ^ (p - 2)) := by
    rw [hpow_eq, hsbp, hsbp_fin, ← Finset.sum_add_distrib, Finset.mul_sum]
    calc - ∑ i ∈ S, f (i + 1) * (phi (b (i + 1)) - phi (b i))
        ≤ |∑ i ∈ S, f (i + 1) * (phi (b (i + 1)) - phi (b i))| := neg_le_abs _
      _ ≤ ∑ i ∈ S, |f (i + 1) * (phi (b (i + 1)) - phi (b i))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ S, (p - 1) *
            (|f (i + 1)| * |c i| * |b i| ^ (p - 2) +
             |f (i + 1)| * |c i| * |b (i + 1)| ^ (p - 2)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          have hsub := abs_signed_rpow_sub_le (p - 2) hα (b i) (b (i + 1))
          have hci : b (i + 1) - b i = c i := rfl
          rw [hci] at hsub
          have hp1 : p - 2 + 1 = p - 1 := by ring
          rw [hp1] at hsub
          calc |f (i + 1)| * |phi (b (i + 1)) - phi (b i)|
              ≤ |f (i + 1)| * ((p - 1) * (|b i| ^ (p - 2) + |b (i + 1)| ^ (p - 2)) * |c i|) :=
                mul_le_mul_of_nonneg_left hsub (abs_nonneg _)
            _ = (p - 1) *
                (|f (i + 1)| * |c i| * |b i| ^ (p - 2) +
                 |f (i + 1)| * |c i| * |b (i + 1)| ^ (p - 2)) := by ring
  set t : ℝ := p / (p - 2)
  have ht_gt1 : 1 < t := by
    dsimp only [t]
    rw [one_lt_div hα]
    linarith
  have hqst : 1 / q + 1 / s + 1 / t = 1 := by
    have hj_sub : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hj_add : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
    have hq_inv : 1 / q = ((j : ℝ) - 1) / (2 * (r : ℝ)) := by
      dsimp only [q]; rw [hj_sub, one_div_div]
    have hs_inv : 1 / s = ((j : ℝ) + 1) / (2 * (r : ℝ)) := by
      dsimp only [s]; rw [hj_add, one_div_div]
    have ht_inv : 1 / t = 1 - (j : ℝ) / (r : ℝ) := by
      dsimp only [t, p]
      field_simp [hr_pos.ne', hj_pos.ne', hα.ne']
    rw [hq_inv, hs_inv, ht_inv]
    field_simp [hr_pos.ne']
    ring
  have hhol1 := finset_holder_three S (fun i => |f (i + 1)|) (fun i => |c i|)
    (fun i => |b i| ^ (p - 2))
    (fun i _ => abs_nonneg _) (fun i _ => abs_nonneg _)
    (fun i _ => Real.rpow_nonneg (abs_nonneg _) _) hq_gt1 hs_gt1 ht_gt1 hqst
  have hhol2 := finset_holder_three S (fun i => |f (i + 1)|) (fun i => |c i|)
    (fun i => |b (i + 1)| ^ (p - 2))
    (fun i _ => abs_nonneg _) (fun i _ => abs_nonneg _)
    (fun i _ => Real.rpow_nonneg (abs_nonneg _) _) hq_gt1 hs_gt1 ht_gt1 hqst
  have hpow_b : ∀ g : ℤ → ℝ,
      ∑ i ∈ S, (|g i| ^ (p - 2)) ^ t = ∑ i ∈ S, |g i| ^ p := fun g =>
    Finset.sum_congr rfl fun i _ => by
      rw [← Real.rpow_mul (abs_nonneg _)]
      have : (p - 2) * t = p := by dsimp only [t]; field_simp [hα.ne']
      rw [this]
  rw [hpow_b b] at hhol1
  rw [hpow_b (fun i => b (i + 1))] at hhol2
  have hSf1_eq : ∑ i ∈ S, |f (i + 1)| ^ q = ∑' i : ℤ, |f i| ^ q := by
    have hts : ∑' i : ℤ, |f (i + 1)| ^ q = ∑' i : ℤ, |f i| ^ q :=
      tsum_shift_int (fun i => |f i| ^ q) 1
    rw [← hts, tsum_eq_sum]
    intro i hi
    have h0 : f (i + 1) = 0 := hf1_supp i (by simpa [S, Finset.mem_Icc] using hi)
    rw [h0, abs_zero, Real.zero_rpow (by linarith)]
  have hSb_eq : ∑ i ∈ S, |b i| ^ p = ∑' i : ℤ, |b i| ^ p :=
    (tsum_abs_rpow_eq_sum u j (by linarith) hb_supp).symm
  have hSb1_eq : ∑ i ∈ S, |b (i + 1)| ^ p = ∑' i : ℤ, |b i| ^ p := by
    have hts : ∑' i : ℤ, |b (i + 1)| ^ p = ∑' i : ℤ, |b i| ^ p :=
      tsum_shift_int (fun i => |b i| ^ p) 1
    rw [← hts, tsum_eq_sum]
    intro i hi
    have h0 : b (i + 1) = 0 := hb1_supp i (by simpa [S, Finset.mem_Icc] using hi)
    rw [h0, abs_zero, Real.zero_rpow (by linarith)]
  have hSc_eq : ∑ i ∈ S, |c i| ^ s = ∑' i : ℤ, |c i| ^ s :=
    (tsum_abs_rpow_eq_sum u (j + 1) (by linarith) hc_supp).symm
  rw [hSf1_eq, hSc_eq, hSb_eq] at hhol1
  rw [hSf1_eq, hSc_eq, hSb1_eq] at hhol2
  have hcomb : ∑' i : ℤ, |b i| ^ p ≤
      2 * (p - 1) * lpNormDiff u (j - 1) q * lpNormDiff u (j + 1) s *
        (∑' i : ℤ, |b i| ^ p) ^ (1 / t) := by
    have hsum2 :
        ∑ i ∈ S, |f (i + 1)| * |c i| * |b i| ^ (p - 2) +
        ∑ i ∈ S, |f (i + 1)| * |c i| * |b (i + 1)| ^ (p - 2) ≤
        2 * (lpNormDiff u (j - 1) q * lpNormDiff u (j + 1) s *
          (∑' i : ℤ, |b i| ^ p) ^ (1 / t)) := by
      unfold lpNormDiff
      linarith
    calc ∑' i : ℤ, |b i| ^ p
        ≤ (p - 1) *
            (∑ i ∈ S, |f (i + 1)| * |c i| * |b i| ^ (p - 2) +
             ∑ i ∈ S, |f (i + 1)| * |c i| * |b (i + 1)| ^ (p - 2)) := hbound_sum
      _ ≤ (p - 1) * (2 * (lpNormDiff u (j - 1) q * lpNormDiff u (j + 1) s *
            (∑' i : ℤ, |b i| ^ p) ^ (1 / t))) :=
          mul_le_mul_of_nonneg_left hsum2 (by linarith)
      _ = 2 * (p - 1) * lpNormDiff u (j - 1) q * lpNormDiff u (j + 1) s *
            (∑' i : ℤ, |b i| ^ p) ^ (1 / t) := by ring
  by_cases hN0 : lpNormDiff u j p = 0
  · rw [hN0, sq, zero_mul]
    have hL1 := lpNormDiff_nonneg u (j - 1) q
    have hL2 := lpNormDiff_nonneg u (j + 1) s
    have hp1 : 0 ≤ 2 * (r : ℝ) / (j : ℝ) - 1 := by linarith
    positivity
  · have hN_pos : 0 < lpNormDiff u j p := lt_of_le_of_ne (lpNormDiff_nonneg u j p) (Ne.symm hN0)
    have hLp : ∑' i : ℤ, |b i| ^ p = (lpNormDiff u j p) ^ p :=
      (lpNormDiff_rpow_eq u j (by linarith)).symm
    rw [hLp, ← Real.rpow_mul hN_pos.le] at hcomb
    have hexp : p * (1 / t) = p - 2 := by dsimp only [t]; field_simp [show p ≠ 0 by linarith, hα.ne']
    rw [hexp] at hcomb
    have hsplit : (lpNormDiff u j p) ^ p = (lpNormDiff u j p) ^ 2 * (lpNormDiff u j p) ^ (p - 2) := by
      rw [← Real.rpow_natCast (lpNormDiff u j p) 2, ← Real.rpow_add hN_pos]
      norm_num
    rw [hsplit] at hcomb
    have hpos_pow : 0 < (lpNormDiff u j p) ^ (p - 2) := Real.rpow_pos_of_pos hN_pos _
    exact le_of_mul_le_mul_right hcomb hpos_pow

lemma log_convex_chain (r : ℕ) (hr : 2 ≤ r) (A : ℕ → ℝ) (C : ℝ)
    (hC : 0 < C)
    (hAnn : ∀ j : ℕ, j ≤ r → 0 ≤ A j)
    (hstep : ∀ j : ℕ, 1 ≤ j → j < r → (A j) ^ 2 ≤ C * A (j - 1) * A (j + 1)) :
    (A 1) ^ r ≤ C ^ (r * (r - 1) / 2) * (A 0) ^ (r - 1) * A r := by
  have h_ind : ∀ t : ℕ, 1 ≤ t → t ≤ r →
      (A 1) ^ t ≤ C ^ (t * (t - 1) / 2) * (A 0) ^ (t - 1) * A t := by
    intro t ht1 htr
    induction t with
    | zero => omega
    | succ t ih =>
      rcases t with _ | t
      · simp
      · have hih := ih (by omega) (by omega)
        have hst : (A (t + 1)) ^ 2 ≤ C * A t * A (t + 2) := hstep (t + 1) (by omega) (by omega)
        by_cases hA1 : A 1 = 0
        · rw [hA1, zero_pow (by omega)]
          have h0 := hAnn 0 (by omega)
          have h2 := hAnn (t + 2) (by omega)
          positivity
        · have hA1_pos : 0 < A 1 := lt_of_le_of_ne (hAnn 1 (by omega)) (Ne.symm hA1)
          have hAt_pos : 0 < A (t + 1) := by
            by_contra hle
            have h0 : A (t + 1) = 0 := le_antisymm (not_lt.mp hle) (hAnn (t + 1) (by omega))
            rw [h0, mul_zero] at hih
            linarith [pow_pos hA1_pos (t + 1)]
          have h_chain_step :
              ∀ s : ℕ, 1 ≤ s → s ≤ t + 1 →
                (A s) ^ (s + 1) ≤ C ^ (s * (s + 1) / 2) * A 0 * (A (s + 1)) ^ s := by
            intro s hs1 hst1
            induction s with
            | zero => omega
            | succ s ihs =>
              rcases s with _ | s
              · have hs := hstep 1 (by omega) (by omega)
                simpa using hs
              · have hihs := ihs (by omega) (by omega)
                have hcur := hstep (s + 2) (by omega) (by omega)
                have hcur_pow : ((A (s + 2)) ^ 2) ^ (s + 2) ≤
                    (C * A (s + 1) * A (s + 3)) ^ (s + 2) :=
                  pow_le_pow_left₀ (sq_nonneg _) hcur (s + 2)
                have hmul := mul_le_mul hcur_pow hihs (pow_nonneg (hAnn (s + 1) (by omega)) _)
                  (pow_nonneg (by
                    have := hAnn (s + 1) (by omega); have := hAnn (s + 3) (by omega); positivity) _)
                have hAs1_nn : 0 ≤ A (s + 1) := hAnn (s + 1) (by omega)
                have hAs2_nn : 0 ≤ A (s + 2) := hAnn (s + 2) (by omega)
                by_cases hAs2 : A (s + 2) = 0
                · rw [hAs2, zero_pow (by omega)]
                  have := hAnn 0 (by omega); have := hAnn (s + 3) (by omega); positivity
                · have hAs2_pos : 0 < A (s + 2) := lt_of_le_of_ne hAs2_nn (Ne.symm hAs2)
                  by_cases hAs1 : A (s + 1) = 0
                  · rw [show s + 2 - 1 = s + 1 by omega, hAs1, mul_zero, zero_mul] at hcur
                    have : A (s + 2) = 0 := by nlinarith [hAs2_pos]
                    exact absurd this hAs2
                  · have hAs1_pos : 0 < A (s + 1) := lt_of_le_of_ne hAs1_nn (Ne.symm hAs1)
                    have htri : (s + 2) * (s + 3) / 2 = (s + 2) + (s + 1) * (s + 2) / 2 := by
                      have : (s + 2) * (s + 3) = 2 * (s + 2) + (s + 1) * (s + 2) := by ring
                      omega
                    have hfactor : 0 < (A (s + 1)) ^ (s + 2) * (A (s + 2)) ^ (s + 1) :=
                      mul_pos (pow_pos hAs1_pos _) (pow_pos hAs2_pos _)
                    have hlhs : ((A (s + 2)) ^ 2) ^ (s + 2) * (A (s + 1)) ^ (s + 2) =
                        (A (s + 2)) ^ (s + 3) * ((A (s + 1)) ^ (s + 2) * (A (s + 2)) ^ (s + 1)) := by
                      rw [← pow_mul]; ring
                    have hrhs : (C * A (s + 1) * A (s + 3)) ^ (s + 2) *
                        (C ^ ((s + 1) * (s + 2) / 2) * A 0 * (A (s + 2)) ^ (s + 1)) =
                        (C ^ ((s + 2) * (s + 3) / 2) * A 0 * (A (s + 3)) ^ (s + 2)) *
                          ((A (s + 1)) ^ (s + 2) * (A (s + 2)) ^ (s + 1)) := by
                      rw [htri, pow_add]; ring
                    rw [hlhs, hrhs] at hmul
                    exact le_of_mul_le_mul_right hmul hfactor
          have hc := h_chain_step (t + 1) (by omega) (le_refl _)
          have hih_pow : ((A 1) ^ (t + 1)) ^ (t + 2) ≤
              (C ^ ((t + 1) * t / 2) * (A 0) ^ t * A (t + 1)) ^ (t + 2) :=
            pow_le_pow_left₀ (pow_nonneg hA1_pos.le _) hih (t + 2)
          have hmul := mul_le_mul hih_pow hc (pow_nonneg hAt_pos.le _)
            (pow_nonneg (by have := hAnn 0 (by omega); positivity) _)
          have hexp_C : (t + 1) * t / 2 * (t + 2) + (t + 1) * (t + 2) / 2 =
              (t + 2) * (t + 1) / 2 * (t + 1) := by
            have h2a : 2 * ((t + 1) * t / 2) = (t + 1) * t :=
              Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self (t + 1))
            have h2b : 2 * ((t + 1) * (t + 2) / 2) = (t + 1) * (t + 2) :=
              Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self (t + 1))
            have h2c : 2 * ((t + 2) * (t + 1) / 2) = (t + 2) * (t + 1) := by
              rw [mul_comm (t + 2) (t + 1)]; exact h2b
            have hmul2 : 2 * ((t + 1) * t / 2 * (t + 2) + (t + 1) * (t + 2) / 2) =
                2 * ((t + 2) * (t + 1) / 2 * (t + 1)) := by
              calc 2 * ((t + 1) * t / 2 * (t + 2) + (t + 1) * (t + 2) / 2)
                  = (2 * ((t + 1) * t / 2)) * (t + 2) + 2 * ((t + 1) * (t + 2) / 2) := by ring
                _ = (t + 1) * t * (t + 2) + (t + 1) * (t + 2) := by rw [h2a, h2b]
                _ = (t + 2) * (t + 1) * (t + 1) := by ring
                _ = (2 * ((t + 2) * (t + 1) / 2)) * (t + 1) := by rw [h2c]
                _ = 2 * ((t + 2) * (t + 1) / 2 * (t + 1)) := by ring
            omega
          have hpow_C : (C ^ ((t + 1) * t / 2)) ^ (t + 2) * C ^ ((t + 1) * (t + 2) / 2) =
              (C ^ ((t + 2) * (t + 1) / 2)) ^ (t + 1) := by
            rw [← pow_mul, ← pow_mul, ← pow_add, hexp_C]
          have h1 : ((A 1) ^ (t + 2)) ^ (t + 1) * (A (t + 1)) ^ (t + 2) =
              ((A 1) ^ (t + 1)) ^ (t + 2) * (A (t + 1)) ^ (t + 2) := by
            rw [← pow_mul, ← pow_mul, mul_comm (t + 2) (t + 1)]
          have h2 : (C ^ ((t + 1) * t / 2) * (A 0) ^ t * A (t + 1)) ^ (t + 2) *
              (C ^ ((t + 1) * (t + 2) / 2) * A 0 * (A (t + 2)) ^ (t + 1)) =
              (C ^ ((t + 2) * (t + 1) / 2) * (A 0) ^ (t + 1) * A (t + 2)) ^ (t + 1) *
                (A (t + 1)) ^ (t + 2) := by
            have hA0 : ((A 0) ^ t) ^ (t + 2) * A 0 = ((A 0) ^ (t + 1)) ^ (t + 1) := by
              rw [← pow_mul, ← pow_mul, ← pow_succ]
              congr 1; ring
            calc (C ^ ((t + 1) * t / 2) * (A 0) ^ t * A (t + 1)) ^ (t + 2) *
                  (C ^ ((t + 1) * (t + 2) / 2) * A 0 * (A (t + 2)) ^ (t + 1))
                = ((C ^ ((t + 1) * t / 2)) ^ (t + 2) * C ^ ((t + 1) * (t + 2) / 2)) *
                  (((A 0) ^ t) ^ (t + 2) * A 0) * (A (t + 2)) ^ (t + 1) * (A (t + 1)) ^ (t + 2) := by
                  ring
              _ = (C ^ ((t + 2) * (t + 1) / 2)) ^ (t + 1) *
                  ((A 0) ^ (t + 1)) ^ (t + 1) * (A (t + 2)) ^ (t + 1) * (A (t + 1)) ^ (t + 2) := by
                  rw [hpow_C, hA0]
              _ = (C ^ ((t + 2) * (t + 1) / 2) * (A 0) ^ (t + 1) * A (t + 2)) ^ (t + 1) *
                  (A (t + 1)) ^ (t + 2) := by ring
          rw [← h1, h2] at hmul
          have hcancel := le_of_mul_le_mul_right hmul (pow_pos hAt_pos (t + 2))
          have hnnR : 0 ≤ C ^ ((t + 2) * (t + 1) / 2) * (A 0) ^ (t + 1) * A (t + 2) := by
            have := hAnn 0 (by omega); have := hAnn (t + 2) (by omega); positivity
          exact le_of_pow_le_pow_left₀ (by omega : t + 1 ≠ 0) hnnR hcancel
  exact h_ind r (by omega) (le_refl r)

lemma discrete_gagliardo_nirenberg (r : ℕ) (hr : 2 ≤ r) (u : ℤ →₀ ℝ) :
    ∑' i : ℤ, |forwardDifference u 1 i| ^ (2 * r) ≤
      ((4 * (r : ℝ)) ^ (r * (r - 1) / 2)) ^ 2 *
        (maxAbs u) ^ (2 * (r - 1)) *
        ∑' j : ℤ, (forwardDifference u r j) ^ 2 := by
  let A : ℕ → ℝ := fun j =>
    if j = 0 then maxAbs u else lpNormDiff u j (2 * (r : ℝ) / (j : ℝ))
  have hAnn : ∀ j : ℕ, j ≤ r → 0 ≤ A j := by
    intro j _
    dsimp only [A]
    split_ifs
    · exact maxAbs_nonneg u
    · exact lpNormDiff_nonneg u j _
  have hC_pos : 0 < 4 * (r : ℝ) := by
    have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    positivity
  have hstep : ∀ j : ℕ, 1 ≤ j → j < r → (A j) ^ 2 ≤ (4 * (r : ℝ)) * A (j - 1) * A (j + 1) := by
    intro j hj1 hjr
    by_cases hj : j = 1
    · subst hj
      have hA0 : A 0 = maxAbs u := by simp [A]
      have hA1 : A 1 = lpNormDiff u 1 (2 * (r : ℝ)) := by simp [A]
      have hA2 : A 2 = lpNormDiff u 2 (r : ℝ) := by
        simp only [A, show (2 : ℕ) ≠ 0 by omega, ↓reduceIte]
        congr 1; push_cast; ring
      rw [hA1, show 1 - 1 = 0 by omega, hA0, hA2]
      have h1 := gagliardo_step_one u hr
      have hnn : 0 ≤ maxAbs u * lpNormDiff u 2 (r : ℝ) :=
        mul_nonneg (maxAbs_nonneg u) (lpNormDiff_nonneg u 2 _)
      have hcoef : 2 * (2 * (r : ℝ) - 1) ≤ 4 * (r : ℝ) := by linarith
      calc (lpNormDiff u 1 (2 * (r : ℝ))) ^ 2
          ≤ 2 * (2 * (r : ℝ) - 1) * maxAbs u * lpNormDiff u 2 (r : ℝ) := h1
        _ = (2 * (2 * (r : ℝ) - 1)) * (maxAbs u * lpNormDiff u 2 (r : ℝ)) := by ring
        _ ≤ (4 * (r : ℝ)) * (maxAbs u * lpNormDiff u 2 (r : ℝ)) :=
            mul_le_mul_of_nonneg_right hcoef hnn
        _ = 4 * (r : ℝ) * maxAbs u * lpNormDiff u 2 (r : ℝ) := by ring
    · have hj2 : 2 ≤ j := by omega
      have hAj : A j = lpNormDiff u j (2 * (r : ℝ) / (j : ℝ)) := by
        simp [A, show j ≠ 0 by omega]
      have hAjm : A (j - 1) = lpNormDiff u (j - 1) (2 * (r : ℝ) / ((j - 1 : ℕ) : ℝ)) := by
        simp [A, show j - 1 ≠ 0 by omega]
      have hAjp : A (j + 1) = lpNormDiff u (j + 1) (2 * (r : ℝ) / ((j + 1 : ℕ) : ℝ)) := by
        simp [A]
      rw [hAj, hAjm, hAjp]
      have hm := gagliardo_step_mid u (r := r) hj2 (by omega)
      have hnn : 0 ≤ lpNormDiff u (j - 1) (2 * (r : ℝ) / ((j - 1 : ℕ) : ℝ)) *
          lpNormDiff u (j + 1) (2 * (r : ℝ) / ((j + 1 : ℕ) : ℝ)) :=
        mul_nonneg (lpNormDiff_nonneg _ _ _) (lpNormDiff_nonneg _ _ _)
      have hcoef : 2 * (2 * (r : ℝ) / (j : ℝ) - 1) ≤ 4 * (r : ℝ) := by
        have hj1' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
        have hdiv : 2 * (r : ℝ) / (j : ℝ) ≤ 2 * (r : ℝ) :=
          div_le_self (by positivity) hj1'
        linarith
      calc (lpNormDiff u j (2 * (r : ℝ) / (j : ℝ))) ^ 2
          ≤ 2 * (2 * (r : ℝ) / (j : ℝ) - 1) *
            lpNormDiff u (j - 1) (2 * (r : ℝ) / ((j - 1 : ℕ) : ℝ)) *
            lpNormDiff u (j + 1) (2 * (r : ℝ) / ((j + 1 : ℕ) : ℝ)) := hm
        _ = (2 * (2 * (r : ℝ) / (j : ℝ) - 1)) *
            (lpNormDiff u (j - 1) (2 * (r : ℝ) / ((j - 1 : ℕ) : ℝ)) *
             lpNormDiff u (j + 1) (2 * (r : ℝ) / ((j + 1 : ℕ) : ℝ))) := by ring
        _ ≤ (4 * (r : ℝ)) *
            (lpNormDiff u (j - 1) (2 * (r : ℝ) / ((j - 1 : ℕ) : ℝ)) *
             lpNormDiff u (j + 1) (2 * (r : ℝ) / ((j + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right hcoef hnn
        _ = 4 * (r : ℝ) *
            lpNormDiff u (j - 1) (2 * (r : ℝ) / ((j - 1 : ℕ) : ℝ)) *
            lpNormDiff u (j + 1) (2 * (r : ℝ) / ((j + 1 : ℕ) : ℝ)) := by ring
  have hch := log_convex_chain r hr A (4 * (r : ℝ)) hC_pos hAnn hstep
  have hsq := pow_le_pow_left₀ (pow_nonneg (hAnn 1 (by omega)) r) hch 2
  have hA0 : A 0 = maxAbs u := by simp [A]
  have hA1 : (A 1) ^ (2 * r) = ∑' i : ℤ, |forwardDifference u 1 i| ^ (2 * r) := by
    have h1 : A 1 = lpNormDiff u 1 (2 * (r : ℝ)) := by simp [A]
    rw [h1]
    have hpos : (0 : ℝ) < 2 * (r : ℝ) := by
      have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
      positivity
    have hrp := lpNormDiff_rpow_eq u 1 hpos
    have hcast : (2 * (r : ℝ)) = ((2 * r : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]
    rw [hcast, Real.rpow_natCast] at hrp
    rw [hrp]
    refine tsum_congr fun i => by rw [Real.rpow_natCast]
  have hAr : (A r) ^ 2 = ∑' j : ℤ, (forwardDifference u r j) ^ 2 := by
    have h1 : A r = lpNormDiff u r 2 := by
      simp only [A, show r ≠ 0 by omega, ↓reduceIte]
      congr 1
      have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
      field_simp [hr_ne]
    rw [h1]
    have hrp := lpNormDiff_rpow_eq u r (show (0 : ℝ) < 2 by norm_num)
    have h2cast : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [h2cast]
    rw [h2cast, Real.rpow_natCast] at hrp
    rw [hrp]
    refine tsum_congr fun j => by rw [Real.rpow_natCast, sq_abs]
  rw [hA0] at hsq
  calc ∑' i : ℤ, |forwardDifference u 1 i| ^ (2 * r)
      = ((A 1) ^ r) ^ 2 := by rw [← hA1, ← pow_mul, mul_comm r 2]
    _ ≤ ((4 * (r : ℝ)) ^ (r * (r - 1) / 2) * (maxAbs u) ^ (r - 1) * A r) ^ 2 := hsq
    _ = ((4 * (r : ℝ)) ^ (r * (r - 1) / 2)) ^ 2 *
        (maxAbs u) ^ (2 * (r - 1)) * (A r) ^ 2 := by
        rw [mul_pow, mul_pow, ← pow_mul (maxAbs u) (r - 1) 2, mul_comm (r - 1) 2]
    _ = ((4 * (r : ℝ)) ^ (r * (r - 1) / 2)) ^ 2 *
        (maxAbs u) ^ (2 * (r - 1)) * ∑' j : ℤ, (forwardDifference u r j) ^ 2 := by rw [hAr]

lemma coercivity_odd (k : ℕ) (hk : 2 ≤ k) (hodd : Odd k) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℤ →₀ ℝ, jumpPowerSum k u ≤ C * scaledDissipation k u := by
  obtain ⟨m, rfl⟩ := hodd
  have hm : 1 ≤ m := by omega
  set r : ℕ := m + 1
  have hr : 2 ≤ r := by omega
  set C_gn : ℝ := ((4 * (r : ℝ)) ^ (r * (r - 1) / 2)) ^ 2
  set C_hs : ℝ := (2 * m + 1 : ℝ) * (2 : ℝ) ^ (2 * m) * dualConst (2 * m)
  have hCgn_pos : 0 < C_gn := by
    have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    positivity
  have hChs_pos : 0 < C_hs := by
    have := dualConst_pos (2 * m)
    positivity
  refine ⟨C_gn * C_hs, mul_pos hCgn_pos hChs_pos, fun u => ?_⟩
  unfold jumpPowerSum scaledDissipation
  have hgn := discrete_gagliardo_nirenberg r hr u
  have hhs := hidden_square_bound m hm u
  have hexp1 : 2 * m + 1 + 1 = 2 * r := by omega
  have hexp2 : 2 * m + 1 - 1 = 2 * (r - 1) := by omega
  rw [hexp1, hexp2]
  change ∑' i : ℤ, |forwardDifference u 1 i| ^ (2 * r) ≤
      (C_gn * C_hs) * ((maxAbs u) ^ (2 * (r - 1)) *
        ∑' i : ℤ, (u (i + 1) - u i) * reconstructedJump (2 * m + 1) u i)
  have hnn : 0 ≤ C_gn * (maxAbs u) ^ (2 * (r - 1)) :=
    mul_nonneg hCgn_pos.le (pow_nonneg (maxAbs_nonneg u) _)
  calc ∑' i : ℤ, |forwardDifference u 1 i| ^ (2 * r)
      ≤ C_gn * (maxAbs u) ^ (2 * (r - 1)) * ∑' j : ℤ, (forwardDifference u r j) ^ 2 := hgn
    _ ≤ C_gn * (maxAbs u) ^ (2 * (r - 1)) *
        (C_hs * ∑' i : ℤ, (u (i + 1) - u i) * reconstructedJump (2 * m + 1) u i) :=
        mul_le_mul_of_nonneg_left hhs hnn
    _ = (C_gn * C_hs) * ((maxAbs u) ^ (2 * (r - 1)) *
        ∑' i : ℤ, (u (i + 1) - u i) * reconstructedJump (2 * m + 1) u i) := by ring

/-! ### Section 5: Euler polynomials and even-order counterexamples (k ≥ 4 even) -/

noncomputable def eulerPoly (n : ℕ) : Polynomial ℝ :=
  Polynomial.X ^ n - Polynomial.C (1 / 2 : ℝ) *
    ∑ j : Fin n, Polynomial.C (Nat.choose n j.1 : ℝ) * eulerPoly j.1
termination_by n
decreasing_by exact j.2

lemma eulerPoly_eq (n : ℕ) :
    eulerPoly n = Polynomial.X ^ n - Polynomial.C (1 / 2 : ℝ) *
      ∑ j ∈ Finset.range n, Polynomial.C (Nat.choose n j : ℝ) * eulerPoly j := by
  rw [eulerPoly]
  congr 2
  exact Fin.sum_univ_eq_sum_range (fun j => Polynomial.C (Nat.choose n j : ℝ) * eulerPoly j) n

lemma eulerPoly_zero : eulerPoly 0 = 1 := by
  rw [eulerPoly_eq 0]
  simp

lemma eulerPoly_natDegree_and_monic (n : ℕ) :
    (eulerPoly n).natDegree = n ∧ (eulerPoly n).Monic := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · rw [eulerPoly_zero]
      exact ⟨Polynomial.natDegree_one, Polynomial.monic_one⟩
    · rw [eulerPoly_eq (n + 1)]
      set S : Polynomial ℝ := Polynomial.C (1 / 2 : ℝ) *
        ∑ j ∈ Finset.range (n + 1), Polynomial.C (Nat.choose (n + 1) j : ℝ) * eulerPoly j
      have hS_deg : S.natDegree ≤ n := by
        refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
        refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le n, fun j hj => ?_⟩
        have hjn : j < n + 1 := Finset.mem_range.mp hj
        refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
        rw [(ih j hjn).1]
        omega
      have hlt : S.natDegree < (Polynomial.X ^ (n + 1) : Polynomial ℝ).natDegree := by
        rw [Polynomial.natDegree_X_pow]
        omega
      have hdeg : (Polynomial.X ^ (n + 1) - S).natDegree = n + 1 := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
      have hmon : (Polynomial.X ^ (n + 1) - S).Monic := by
        have hdeg_lt : S.degree < (Polynomial.X ^ (n + 1) : Polynomial ℝ).degree := by
          by_cases hS0 : S = 0
          · rw [hS0, Polynomial.degree_zero, Polynomial.degree_X_pow]
            exact WithBot.bot_lt_coe _
          · rw [Polynomial.degree_eq_natDegree hS0, Polynomial.degree_X_pow]
            exact WithBot.coe_lt_coe.mpr (show S.natDegree < n + 1 by omega)
        exact (Polynomial.monic_X_pow (n + 1)).sub_of_left hdeg_lt
      exact ⟨hdeg, hmon⟩

lemma succ_mul_choose_eq_aux (n j : ℕ) :
    (n + 1) * Nat.choose n j = Nat.choose (n + 1) (j + 1) * (j + 1) := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [Nat.choose_zero_succ, mul_zero]
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
  | succ n ih =>
    cases j with
    | zero => simp
    | succ j =>
      have h1 := ih j
      have h2 := ih (j + 1)
      have h3 : Nat.choose (n + 1) (j + 1) = Nat.choose n j + Nat.choose n (j + 1) :=
        Nat.choose_succ_succ n j
      rw [Nat.choose_succ_succ (n + 1) (j + 1)]
      calc (n + 1 + 1) * Nat.choose (n + 1) (j + 1)
          = (n + 1) * Nat.choose (n + 1) (j + 1) + Nat.choose (n + 1) (j + 1) := by ring
        _ = (n + 1) * Nat.choose n j + (n + 1) * Nat.choose n (j + 1) +
            Nat.choose (n + 1) (j + 1) := by rw [h3]; ring
        _ = Nat.choose (n + 1) (j + 1) * (j + 1) + Nat.choose (n + 1) (j + 2) * (j + 2) +
            Nat.choose (n + 1) (j + 1) := by rw [h1, h2]
        _ = (Nat.choose (n + 1) (j + 1) + Nat.choose (n + 1) (j + 2)) * (j + 2) := by ring

lemma eulerPoly_derivative (n : ℕ) :
    (eulerPoly (n + 1)).derivative = Polynomial.C ((n + 1 : ℕ) : ℝ) * eulerPoly n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [eulerPoly_eq (n + 1), Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_C_mul, map_sum, Finset.sum_range_succ']
    have h0 : (Polynomial.C (Nat.choose (n + 1) 0 : ℝ) * eulerPoly 0).derivative = 0 := by
      rw [eulerPoly_zero, mul_one, Polynomial.derivative_C]
    rw [h0, add_zero]
    have hsum :
        ∑ j ∈ Finset.range n,
          (Polynomial.C (Nat.choose (n + 1) (j + 1) : ℝ) * eulerPoly (j + 1)).derivative =
        Polynomial.C ((n + 1 : ℕ) : ℝ) *
          ∑ j ∈ Finset.range n, Polynomial.C (Nat.choose n j : ℝ) * eulerPoly j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjn : j < n := Finset.mem_range.mp hj
      rw [Polynomial.derivative_C_mul, ih j hjn]
      have hch : (Nat.choose (n + 1) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
          ((n + 1 : ℕ) : ℝ) * (Nat.choose n j : ℝ) := by
        exact_mod_cast (succ_mul_choose_eq_aux n j).symm
      rw [← mul_assoc, ← map_mul, hch, map_mul, mul_assoc]
    rw [hsum, eulerPoly_eq n]
    simp only [Nat.add_sub_cancel]
    ring

lemma eulerPoly_iterate_derivative (n m : ℕ) (hm : m ≤ n) :
    Polynomial.derivative^[m] (eulerPoly n) =
      Polynomial.C ((Nat.descFactorial n m : ℕ) : ℝ) * eulerPoly (n - m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih (by omega), Polynomial.derivative_C_mul]
    have hnm : n - m = (n - (m + 1)) + 1 := by omega
    rw [hnm, eulerPoly_derivative, ← mul_assoc, ← map_mul]
    congr 2
    rw [Nat.descFactorial_succ, hnm]
    push_cast
    ring

lemma iterate_derivative_X_pow (d m : ℕ) :
    Polynomial.derivative^[m] (Polynomial.X ^ d : Polynomial ℝ) =
      if m ≤ d then Polynomial.C ((Nat.descFactorial d m : ℕ) : ℝ) * Polynomial.X ^ (d - m)
      else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases hmd : m + 1 ≤ d
    · rw [if_pos (by omega), if_pos hmd, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
      have hdm : d - m = (d - (m + 1)) + 1 := by omega
      rw [hdm]
      simp only [Nat.add_sub_cancel]
      rw [← mul_assoc, ← map_mul]
      congr 2
      rw [Nat.descFactorial_succ, hdm]
      push_cast
      ring
    · rw [if_neg hmd]
      by_cases hm : m ≤ d
      · rw [if_pos hm]
        have hdm : d - m = 0 := by omega
        rw [hdm, pow_zero, mul_one, Polynomial.derivative_C]
      · rw [if_neg hm, Polynomial.derivative_zero]

lemma iterate_derivative_add (m : ℕ) (P Q : Polynomial ℝ) :
    Polynomial.derivative^[m] (P + Q) =
      Polynomial.derivative^[m] P + Polynomial.derivative^[m] Q := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, Polynomial.derivative_add]

lemma iterate_derivative_C_mul (m : ℕ) (a : ℝ) (P : Polynomial ℝ) :
    Polynomial.derivative^[m] (Polynomial.C a * P) =
      Polynomial.C a * Polynomial.derivative^[m] P := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Polynomial.derivative_C_mul]

lemma iterate_derivative_zero (m : ℕ) :
    Polynomial.derivative^[m] (0 : Polynomial ℝ) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, Polynomial.derivative_zero]

lemma finset_sum_comp {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (Q : Polynomial ℝ) :
    (∑ i ∈ s, f i).comp Q = ∑ i ∈ s, (f i).comp Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.add_comp, ih]

lemma poly_comp_X_add_one (P : Polynomial ℝ) (n : ℕ) (hn : P.natDegree ≤ n) :
    P.comp (Polynomial.X + 1) =
      ∑ m ∈ Finset.range (n + 1),
        Polynomial.C (1 / (m.factorial : ℝ)) * (Polynomial.derivative^[m] P) := by
  have hmon : ∀ (a : ℝ) (d : ℕ), d ≤ n →
      (Polynomial.C a * Polynomial.X ^ d).comp (Polynomial.X + 1) =
        ∑ m ∈ Finset.range (n + 1),
          Polynomial.C (1 / (m.factorial : ℝ)) *
            (Polynomial.derivative^[m] (Polynomial.C a * Polynomial.X ^ d)) := by
    intro a d hd
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      add_pow, Finset.mul_sum]
    have hsplit :
        ∑ m ∈ Finset.range (n + 1),
          Polynomial.C (1 / (m.factorial : ℝ)) *
            (Polynomial.derivative^[m] (Polynomial.C a * Polynomial.X ^ d)) =
        ∑ m ∈ Finset.range (d + 1),
          Polynomial.C a * (Polynomial.X ^ (d - m) * (1 : Polynomial ℝ) ^ m *
            ((Nat.choose d m : ℕ) : Polynomial ℝ)) := by
      have hterm : ∀ m ∈ Finset.range (n + 1),
          Polynomial.C (1 / (m.factorial : ℝ)) *
            (Polynomial.derivative^[m] (Polynomial.C a * Polynomial.X ^ d)) =
          if m ≤ d then
            Polynomial.C a * (Polynomial.X ^ (d - m) * (1 : Polynomial ℝ) ^ m *
              ((Nat.choose d m : ℕ) : Polynomial ℝ))
          else 0 := by
        intro m _
        rw [iterate_derivative_C_mul, iterate_derivative_X_pow]
        split_ifs with hmd
        · simp only [one_pow, mul_one]
          have hdesc : ((Nat.descFactorial d m : ℕ) : ℝ) =
              (m.factorial : ℝ) * (Nat.choose d m : ℝ) := by
            exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose d m
          have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
          have hC : Polynomial.C (1 / (m.factorial : ℝ)) *
              (Polynomial.C a * Polynomial.C ((Nat.descFactorial d m : ℕ) : ℝ)) =
              Polynomial.C a * ((Nat.choose d m : ℕ) : Polynomial ℝ) := by
            rw [← map_mul, ← map_mul, hdesc]
            have : 1 / (m.factorial : ℝ) * (a * ((m.factorial : ℝ) * (Nat.choose d m : ℝ))) =
                a * (Nat.choose d m : ℝ) := by field_simp [hmf]
            rw [this, map_mul, map_natCast]
          calc Polynomial.C (1 / (m.factorial : ℝ)) *
                (Polynomial.C a * (Polynomial.C ((Nat.descFactorial d m : ℕ) : ℝ) * Polynomial.X ^ (d - m)))
              = (Polynomial.C (1 / (m.factorial : ℝ)) *
                  (Polynomial.C a * Polynomial.C ((Nat.descFactorial d m : ℕ) : ℝ))) *
                Polynomial.X ^ (d - m) := by ring
            _ = Polynomial.C a * ((Nat.choose d m : ℕ) : Polynomial ℝ) * Polynomial.X ^ (d - m) := by rw [hC]
            _ = Polynomial.C a * (Polynomial.X ^ (d - m) * ((Nat.choose d m : ℕ) : Polynomial ℝ)) := by ring
        · simp
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext m
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hsplit]
    refine Finset.sum_nbij (fun k => d - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
    · intro k1 hk1 k2 hk2 heq
      simp only [Finset.mem_coe, Finset.mem_range] at hk1 hk2
      dsimp only at heq
      omega
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_range] at hm
      refine ⟨d - m, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_range]; omega
      · dsimp only; omega
    · intro k hk
      simp only [Finset.mem_range] at hk
      have hsub : d - (d - k) = k := by omega
      rw [hsub, Nat.choose_symm (by omega)]
  have hPsum : P = ∑ d ∈ Finset.range (n + 1), Polynomial.C (P.coeff d) * Polynomial.X ^ d :=
    Polynomial.as_sum_range_C_mul_X_pow' (n := n + 1) P (by omega)
  conv_lhs => rw [hPsum]
  conv_rhs => rw [hPsum]
  rw [finset_sum_comp]
  have hderiv_sum : ∀ m : ℕ,
      Polynomial.derivative^[m]
        (∑ d ∈ Finset.range (n + 1), Polynomial.C (P.coeff d) * Polynomial.X ^ d) =
      ∑ d ∈ Finset.range (n + 1),
        Polynomial.derivative^[m] (Polynomial.C (P.coeff d) * Polynomial.X ^ d) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, map_sum]
      refine Finset.sum_congr rfl fun d _ => (Function.iterate_succ_apply' _ m _).symm
  have hstep :
      ∑ d ∈ Finset.range (n + 1), (Polynomial.C (P.coeff d) * Polynomial.X ^ d).comp (Polynomial.X + 1) =
      ∑ d ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
        Polynomial.C (1 / (m.factorial : ℝ)) *
          Polynomial.derivative^[m] (Polynomial.C (P.coeff d) * Polynomial.X ^ d) :=
    Finset.sum_congr rfl fun d hd => hmon (P.coeff d) d (by have := Finset.mem_range.mp hd; omega)
  rw [hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hderiv_sum m, Finset.mul_sum]

lemma eulerPoly_comp_X_add_one (n : ℕ) :
    (eulerPoly n).comp (Polynomial.X + 1) =
      ∑ j ∈ Finset.range (n + 1), Polynomial.C (Nat.choose n j : ℝ) * eulerPoly j := by
  rw [poly_comp_X_add_one (eulerPoly n) n (eulerPoly_natDegree_and_monic n).1.le]
  have h1 :
      ∑ m ∈ Finset.range (n + 1),
        Polynomial.C (1 / (m.factorial : ℝ)) * (Polynomial.derivative^[m] (eulerPoly n)) =
      ∑ m ∈ Finset.range (n + 1), Polynomial.C (Nat.choose n m : ℝ) * eulerPoly (n - m) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmn : m ≤ n := by have := Finset.mem_range.mp hm; omega
    rw [eulerPoly_iterate_derivative n m hmn, ← mul_assoc, ← map_mul]
    congr 2
    have hdesc : ((Nat.descFactorial n m : ℕ) : ℝ) =
        (m.factorial : ℝ) * (Nat.choose n m : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n m
    have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
    rw [hdesc]
    field_simp [hmf]
  rw [h1]
  refine Finset.sum_nbij (fun m => n - m) ?_ ?_ ?_ ?_
  · intro m hm; simp only [Finset.mem_range] at hm ⊢; omega
  · intro m1 hm1 m2 hm2 heq
    simp only [Finset.mem_coe, Finset.mem_range] at hm1 hm2
    dsimp only at heq
    omega
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_range] at hj
    refine ⟨n - j, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_range]; omega
    · dsimp only; omega
  · intro m hm
    simp only [Finset.mem_range] at hm
    rw [Nat.choose_symm (by omega)]

lemma eulerPoly_functional_eq (n : ℕ) :
    (eulerPoly n).comp (Polynomial.X + 1) + eulerPoly n =
      Polynomial.C 2 * Polynomial.X ^ n := by
  rw [eulerPoly_comp_X_add_one n, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one,
    map_one, one_mul]
  have hdef := eulerPoly_eq n
  have h2 : Polynomial.C (2 : ℝ) * eulerPoly n +
      ∑ j ∈ Finset.range n, Polynomial.C (Nat.choose n j : ℝ) * eulerPoly j =
      Polynomial.C 2 * Polynomial.X ^ n := by
    have h1 := congrArg (fun p : Polynomial ℝ => Polynomial.C (2 : ℝ) * p) hdef
    have hC2 : Polynomial.C (2 : ℝ) * Polynomial.C (1 / 2 : ℝ) = 1 := by
      rw [← map_mul]; norm_num
    calc Polynomial.C (2 : ℝ) * eulerPoly n +
          ∑ j ∈ Finset.range n, Polynomial.C (Nat.choose n j : ℝ) * eulerPoly j
        = Polynomial.C (2 : ℝ) * Polynomial.X ^ n -
          (Polynomial.C (2 : ℝ) * Polynomial.C (1 / 2 : ℝ)) *
            ∑ j ∈ Finset.range n, Polynomial.C (Nat.choose n j : ℝ) * eulerPoly j +
          ∑ j ∈ Finset.range n, Polynomial.C (Nat.choose n j : ℝ) * eulerPoly j := by
          rw [h1]; ring
      _ = Polynomial.C 2 * Polynomial.X ^ n := by rw [hC2]; ring
  have hC2eq : Polynomial.C (2 : ℝ) * eulerPoly n = eulerPoly n + eulerPoly n := by
    have : Polynomial.C (2 : ℝ) = (1 : Polynomial ℝ) + 1 := by
      rw [← map_one Polynomial.C, ← map_add]; norm_num
    rw [this]; ring
  rw [hC2eq] at h2
  calc (∑ j ∈ Finset.range n, Polynomial.C (Nat.choose n j : ℝ) * eulerPoly j) +
        eulerPoly n + eulerPoly n
      = (eulerPoly n + eulerPoly n) +
        ∑ j ∈ Finset.range n, Polynomial.C (Nat.choose n j : ℝ) * eulerPoly j := by ring
    _ = Polynomial.C 2 * Polynomial.X ^ n := h2

lemma poly_eq_zero_of_comp_X_add_one_add_eq_zero (P : Polynomial ℝ)
    (h : P.comp (Polynomial.X + 1) + P = 0) : P = 0 := by
  by_contra hne
  have hdeg1 : (Polynomial.X + (1 : Polynomial ℝ)).natDegree = 1 := by
    simpa using Polynomial.natDegree_X_add_C (1 : ℝ)
  have hmon : (Polynomial.X + (1 : Polynomial ℝ)).Monic := Polynomial.monic_X_add_C 1
  have hdeg_comp : (P.comp (Polynomial.X + 1)).natDegree = P.natDegree := by
    rw [Polynomial.natDegree_comp, hdeg1, mul_one]
  have hlc_comp : (P.comp (Polynomial.X + 1)).coeff P.natDegree = P.leadingCoeff := by
    rw [← hdeg_comp, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_comp (by omega),
      hmon.leadingCoeff, one_pow, mul_one]
  have hcoeff := congrArg (fun q : Polynomial ℝ => q.coeff P.natDegree) h
  rw [Polynomial.coeff_add, Polynomial.coeff_zero, hlc_comp] at hcoeff
  have hlc_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  have hlead : P.coeff P.natDegree = P.leadingCoeff := rfl
  rw [hlead] at hcoeff
  exact hlc_ne (by linarith)

lemma eulerPoly_reflect (n : ℕ) :
    (eulerPoly n).comp (1 - Polynomial.X) = Polynomial.C ((-1 : ℝ) ^ n) * eulerPoly n := by
  set D : Polynomial ℝ := (eulerPoly n).comp (1 - Polynomial.X) -
    Polynomial.C ((-1 : ℝ) ^ n) * eulerPoly n
  suffices hD : D = 0 from sub_eq_zero.mp hD
  apply poly_eq_zero_of_comp_X_add_one_add_eq_zero
  have hcomp1 : ((eulerPoly n).comp (1 - Polynomial.X)).comp (Polynomial.X + 1) =
      (eulerPoly n).comp (-Polynomial.X) := by
    rw [Polynomial.comp_assoc]
    congr 1
    simp [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp]
  have hcomp2 : (eulerPoly n).comp (1 - Polynomial.X) =
      ((eulerPoly n).comp (Polynomial.X + 1)).comp (-Polynomial.X) := by
    rw [Polynomial.comp_assoc]
    congr 1
    simp [Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp]
    ring
  have hfeq_neg :
      ((eulerPoly n).comp (Polynomial.X + 1) + eulerPoly n).comp (-Polynomial.X) =
      Polynomial.C ((-1 : ℝ) ^ n) * (Polynomial.C 2 * Polynomial.X ^ n) := by
    rw [eulerPoly_functional_eq n, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
      Polynomial.X_comp]
    have hneg : (-Polynomial.X : Polynomial ℝ) ^ n = Polynomial.C ((-1 : ℝ) ^ n) * Polynomial.X ^ n := by
      rw [show (-Polynomial.X : Polynomial ℝ) = Polynomial.C (-1 : ℝ) * Polynomial.X by simp,
        mul_pow, ← map_pow]
    rw [hneg]
    ring
  have hDcomp : D.comp (Polynomial.X + 1) =
      (eulerPoly n).comp (-Polynomial.X) -
        Polynomial.C ((-1 : ℝ) ^ n) * (eulerPoly n).comp (Polynomial.X + 1) := by
    simp only [D, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp, hcomp1]
  have hsum : D.comp (Polynomial.X + 1) + D =
      ((eulerPoly n).comp (Polynomial.X + 1) + eulerPoly n).comp (-Polynomial.X) -
        Polynomial.C ((-1 : ℝ) ^ n) * ((eulerPoly n).comp (Polynomial.X + 1) + eulerPoly n) := by
    rw [hDcomp, Polynomial.add_comp, ← hcomp2]
    dsimp only [D]
    ring
  rw [hsum, hfeq_neg, eulerPoly_functional_eq n, sub_self]

lemma eulerPoly_even_eval_zero {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    (eulerPoly n).eval 0 = 0 := by
  have h1 := congrArg (fun p : Polynomial ℝ => p.eval 0) (eulerPoly_functional_eq n)
  simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_one,
    zero_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    zero_pow (by omega : n ≠ 0), mul_zero] at h1
  have h2 := congrArg (fun p : Polynomial ℝ => p.eval 0) (eulerPoly_reflect n)
  simp only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
    sub_zero, Polynomial.eval_mul, Polynomial.eval_C, heven.neg_one_pow, one_mul] at h2
  linarith

lemma eulerPoly_sub_eval_zero_dvd {k : ℕ} (hk : 4 ≤ k) (heven : Even k) :
    ∃ Q : Polynomial ℝ,
      eulerPoly (k - 1) - Polynomial.C ((eulerPoly (k - 1)).eval 0) = Polynomial.X ^ 2 * Q := by
  set P : Polynomial ℝ := eulerPoly (k - 1) - Polynomial.C ((eulerPoly (k - 1)).eval 0)
  suffices hdvd : Polynomial.X ^ 2 ∣ P from hdvd
  rw [Polynomial.X_pow_dvd_iff]
  intro d hd
  have hd_cases : d = 0 ∨ d = 1 := by omega
  rcases hd_cases with rfl | rfl
  · rw [Polynomial.coeff_zero_eq_eval_zero]
    simp [P]
  · have hcoeff1 : P.coeff 1 = P.derivative.eval 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
      simp
    rw [hcoeff1]
    have hPderiv : P.derivative = (eulerPoly (k - 1)).derivative := by
      simp [P]
    rw [hPderiv]
    have hk1 : k - 1 = (k - 2) + 1 := by omega
    rw [hk1, eulerPoly_derivative, Polynomial.eval_mul, Polynomial.eval_C]
    have hk2_even : Even (k - 2) := by
      obtain ⟨m, hm⟩ := heven
      exact ⟨m - 1, by omega⟩
    rw [eulerPoly_even_eval_zero (by omega) hk2_even, mul_zero]

lemma poly_eval_abs_bound (P : Polynomial ℝ) (R : ℝ) (hR : 1 ≤ R) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, |x| ≤ R → |P.eval x| ≤ B := by
  refine ⟨1 + ∑ d ∈ Finset.range (P.natDegree + 1), |P.coeff d| * R ^ d, ?_, ?_⟩
  · have hsum_nn : 0 ≤ ∑ d ∈ Finset.range (P.natDegree + 1), |P.coeff d| * R ^ d :=
      Finset.sum_nonneg fun d _ => mul_nonneg (abs_nonneg _) (pow_nonneg (by linarith) d)
    linarith
  · intro x hx
    rw [Polynomial.eval_eq_sum_range]
    calc |∑ d ∈ Finset.range (P.natDegree + 1), P.coeff d * x ^ d|
        ≤ ∑ d ∈ Finset.range (P.natDegree + 1), |P.coeff d * x ^ d| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.range (P.natDegree + 1), |P.coeff d| * R ^ d := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [abs_mul, abs_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx d) (abs_nonneg _)
      _ ≤ 1 + ∑ d ∈ Finset.range (P.natDegree + 1), |P.coeff d| * R ^ d := by linarith

lemma exists_eulerPoly_ne_eval_zero (k : ℕ) (hk : 4 ≤ k) :
    ∃ s : ℕ, 1 ≤ s ∧ s < k ∧
      (eulerPoly (k - 1)).eval ((s : ℝ) / (k : ℝ)) ≠ (eulerPoly (k - 1)).eval 0 := by
  set P : Polynomial ℝ := eulerPoly (k - 1) - Polynomial.C ((eulerPoly (k - 1)).eval 0)
  have hP_deg : P.natDegree = k - 1 := by
    have h1 := (eulerPoly_natDegree_and_monic (k - 1)).1
    have hlt : (Polynomial.C ((eulerPoly (k - 1)).eval 0)).natDegree < (eulerPoly (k - 1)).natDegree := by
      rw [Polynomial.natDegree_C, h1]; omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, h1]
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hP_deg
    omega
  by_contra hall
  push Not at hall
  have hzero_all : ∀ s ∈ Finset.range k, P.eval ((s : ℝ) / (k : ℝ)) = 0 := by
    intro s hs
    have hsk : s < k := Finset.mem_range.mp hs
    by_cases hs0 : s = 0
    · subst hs0; simp [P]
    · have := hall s (by omega) hsk
      simp [P, this]
  let pts : Finset ℝ := (Finset.range k).image (fun s : ℕ => (s : ℝ) / (k : ℝ))
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hcard : pts.card = k := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range k
    · intro a b hab
      have : (a : ℝ) = (b : ℝ) := by
        have := congrArg (fun x : ℝ => x * (k : ℝ)) hab
        field_simp [hk_ne] at this
        exact this
      exact_mod_cast this
  have hsub : pts.val ⊆ P.roots := by
    intro x hx
    rw [Polynomial.mem_roots hP_ne]
    simp only [pts, Finset.mem_val, Finset.mem_image] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    exact hzero_all s hs
  have hle : pts.card ≤ P.roots.card := by
    simpa using Multiset.card_le_card ((Multiset.le_iff_subset pts.nodup).mpr hsub)
  have hroots : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
  omega

lemma pow_sum_le_card_pow_mul_sum_pow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (n : ℕ) (hn : 1 ≤ n) :
    (∑ i ∈ s, f i) ^ n ≤ (s.card : ℝ) ^ (n - 1) * ∑ i ∈ s, (f i) ^ n := by
  by_cases hs : s.Nonempty
  · have hc_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
    have hconv := (convexOn_pow n).map_sum_le (t := s)
      (w := fun _ => (1 : ℝ) / (s.card : ℝ)) (p := f)
      (fun _ _ => by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hc_pos.ne'])
      (fun i hi => hf i hi)
    simp only [smul_eq_mul] at hconv
    rw [← Finset.mul_sum, ← Finset.mul_sum, mul_pow, one_div, inv_pow] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv (pow_nonneg hc_pos.le n)
    have hne : (s.card : ℝ) ^ n ≠ 0 := pow_ne_zero n hc_pos.ne'
    have hL : (s.card : ℝ) ^ n * (((s.card : ℝ) ^ n)⁻¹ * (∑ i ∈ s, f i) ^ n) =
        (∑ i ∈ s, f i) ^ n := by
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    have hR : (s.card : ℝ) ^ n * ((s.card : ℝ)⁻¹ * ∑ i ∈ s, (f i) ^ n) =
        (s.card : ℝ) ^ (n - 1) * ∑ i ∈ s, (f i) ^ n := by
      have hn1 : n = (n - 1) + 1 := by omega
      rw [← mul_assoc]
      congr 1
      conv_lhs => rw [hn1, pow_succ]
      rw [mul_assoc, mul_inv_cancel₀ hc_pos.ne', mul_one]
    rw [hL, hR] at hmul
    exact hmul
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp [show n ≠ 0 by omega]

noncomputable def eulerFun (k L : ℕ) (i : ℤ) : ℝ :=
  let N := k * (L + 1)
  let M := N ^ (k + 1)
  if 0 ≤ i ∧ i < ((M * N : ℕ) : ℤ) then
    let n := i.toNat
    (-1 : ℝ) ^ (n / N) * (eulerPoly (k - 1)).eval (((n % N : ℕ) : ℝ) / (N : ℝ))
  else 0

noncomputable def eulerData (k L : ℕ) : ℤ →₀ ℝ :=
  Finsupp.onFinset (Finset.Ico 0 (((k * (L + 1)) ^ (k + 1) * (k * (L + 1)) : ℕ) : ℤ))
    (eulerFun k L)
    (fun i hi => by
      simp only [Finset.mem_Ico]
      by_contra hnot
      apply hi
      unfold eulerFun
      dsimp only
      rw [if_neg hnot])

lemma eulerData_apply (k L : ℕ) (i : ℤ) : eulerData k L i = eulerFun k L i := rfl

lemma eulerData_apply_block (k L : ℕ) (hk : 4 ≤ k) {m r : ℕ}
    (hm : m < (k * (L + 1)) ^ (k + 1)) (hr : r < k * (L + 1)) :
    eulerData k L ((m * (k * (L + 1)) + r : ℕ) : ℤ) =
      (-1 : ℝ) ^ m * (eulerPoly (k - 1)).eval ((r : ℝ) / ((k * (L + 1) : ℕ) : ℝ)) := by
  set N : ℕ := k * (L + 1)
  set M : ℕ := N ^ (k + 1)
  have hN_pos : 0 < N := Nat.mul_pos (by omega) (Nat.succ_pos L)
  have hlt : m * N + r < M * N := by
    calc m * N + r < m * N + N := Nat.add_lt_add_left hr _
      _ = (m + 1) * N := by ring
      _ ≤ M * N := Nat.mul_le_mul_right N hm
  rw [eulerData_apply, eulerFun]
  dsimp only
  have hcond : 0 ≤ ((m * N + r : ℕ) : ℤ) ∧ ((m * N + r : ℕ) : ℤ) < ((M * N : ℕ) : ℤ) :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast hlt⟩
  rw [if_pos hcond, Int.toNat_natCast]
  have hdiv : (m * N + r) / N = m := by
    rw [mul_comm m N, Nat.mul_add_div hN_pos, Nat.div_eq_of_lt hr, add_zero]
  have hmod : (m * N + r) % N = r := by
    rw [mul_comm m N, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  change (-1 : ℝ) ^ ((m * N + r) / N) *
      (eulerPoly (k - 1)).eval ((((m * N + r) % N : ℕ) : ℝ) / (N : ℝ)) = _
  rw [hdiv, hmod]

lemma eulerData_apply_block_end (k L : ℕ) (hk : 4 ≤ k) (_heven : Even k) {m : ℕ}
    (hm : m + 1 < (k * (L + 1)) ^ (k + 1)) :
    eulerData k L (((m + 1) * (k * (L + 1)) : ℕ) : ℤ) =
      (-1 : ℝ) ^ m * (eulerPoly (k - 1)).eval 1 := by
  set N : ℕ := k * (L + 1)
  have hN_pos : 0 < N := Nat.mul_pos (by omega) (Nat.succ_pos L)
  have h0 := eulerData_apply_block k L hk (m := m + 1) (r := 0) hm hN_pos
  simp only [add_zero, Nat.cast_zero, zero_div] at h0
  rw [h0]
  have hfeq := congrArg (fun p : Polynomial ℝ => p.eval 0) (eulerPoly_functional_eq (k - 1))
  simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_one,
    zero_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    zero_pow (by omega : k - 1 ≠ 0), mul_zero] at hfeq
  have hE1 : (eulerPoly (k - 1)).eval 1 = -(eulerPoly (k - 1)).eval 0 := by linarith
  rw [hE1, pow_succ]
  ring

lemma eulerData_ne_zero (k L : ℕ) (hk : 4 ≤ k) : eulerData k L ≠ 0 := by
  intro h0
  obtain ⟨s, hs1, hsk, hne⟩ := exists_eulerPoly_ne_eval_zero k hk
  set N : ℕ := k * (L + 1)
  set M : ℕ := N ^ (k + 1)
  have hM_pos : 0 < M := pow_pos (Nat.mul_pos (by omega) (Nat.succ_pos L)) _
  have hN_pos : 0 < N := Nat.mul_pos (by omega) (Nat.succ_pos L)
  have hr0_lt : s * (L + 1) < N := Nat.mul_lt_mul_of_pos_right hsk (Nat.succ_pos L)
  have hv0 := congrArg (fun f : ℤ →₀ ℝ => f 0) h0
  have hv1 := congrArg (fun f : ℤ →₀ ℝ => f ((s * (L + 1) : ℕ) : ℤ)) h0
  have he0 := eulerData_apply_block k L hk (m := 0) (r := 0) hM_pos hN_pos
  have he1 := eulerData_apply_block k L hk (m := 0) (r := s * (L + 1)) hM_pos hr0_lt
  simp only [zero_mul, zero_add, Nat.cast_zero, pow_zero, one_mul, zero_div, Finsupp.coe_zero,
    Pi.zero_apply] at hv0 hv1 he0 he1
  have hdiv : ((s * (L + 1) : ℕ) : ℝ) / ((k * (L + 1) : ℕ) : ℝ) = (s : ℝ) / (k : ℝ) := by
    have hL : ((L + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hL]
  rw [hdiv] at he1
  rw [hv0] at he0
  rw [hv1] at he1
  exact hne (by linarith)

lemma sum_biUnion_le_sum {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (g : β → ℝ) (hg : ∀ b : β, 0 ≤ g b) :
    ∑ b ∈ s.biUnion t, g b ≤ ∑ a ∈ s, ∑ b ∈ t a, g b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hui := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := g)
    have hinter : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, g b := Finset.sum_nonneg fun b _ => hg b
    linarith

lemma counterexample_even (k : ℕ) (hk : 4 ≤ k) (heven : Even k) :
    ∃ data : ℕ → (ℤ →₀ ℝ),
      Tendsto (fun L : ℕ => jumpPowerSum k (data L) / scaledDissipation k (data L))
        atTop atTop := by
  refine ⟨eulerData k, ?_⟩
  obtain ⟨B_E, hBE_pos, hBE⟩ := poly_eval_abs_bound (eulerPoly (k - 1)) 1 (le_refl 1)
  obtain ⟨Q, hQ⟩ := eulerPoly_sub_eval_zero_dvd hk heven
  obtain ⟨B_Q, hBQ_pos, hBQ⟩ := poly_eval_abs_bound Q 1 (le_refl 1)
  obtain ⟨s, hs1, hsk, hne_s⟩ := exists_eulerPoly_ne_eval_zero k hk
  set δ : ℝ := |(eulerPoly (k - 1)).eval ((s : ℝ) / (k : ℝ)) - (eulerPoly (k - 1)).eval 0|
  have hδ_pos : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hne_s)
  set C_junc : ℝ :=
    (2 * (B_Q + 2) * (k : ℝ) ^ 2) * ((2 : ℝ) ^ (k + 1) * (k : ℝ) ^ (k - 1))
  set C_out : ℝ := (2 * (k : ℝ)) * ((2 * B_E) * ((2 : ℝ) ^ k * B_E))
  set D_k : ℝ := B_E ^ (k - 1) * ((1 / (k : ℝ)) * ((k : ℝ) * C_junc + C_out))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hCjunc_pos : 0 < C_junc := by positivity
  have hCout_pos : 0 < C_out := by positivity
  have hDk_pos : 0 < D_k := by positivity
  have hratio_lb : ∀ L : ℕ,
      (δ ^ (k + 1) * (k : ℝ) / D_k) * ((L : ℝ) + 1) ≤
        jumpPowerSum k (eulerData k L) / scaledDissipation k (eulerData k L) := by
    intro L
    set N : ℕ := k * (L + 1)
    set M : ℕ := N ^ (k + 1)
    have hN_ge_k : k ≤ N := Nat.le_mul_of_pos_right k (Nat.succ_pos L)
    have hN_pos : 0 < N := by omega
    have hN_posR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    have hM_pos : 0 < M := pow_pos hN_pos _
    set u : ℤ →₀ ℝ := eulerData k L
    -- 1. Strict positivity of scaledDissipation
    have hsd_pos : 0 < scaledDissipation k u :=
      scaledDissipation_pos_of_ne_zero k (by omega) (eulerData_ne_zero k L hk)
    -- 2. Uniform bound on |u i| and maxAbs u
    have hu_le_BE : ∀ i : ℤ, |u i| ≤ B_E := by
      intro i
      rw [show u i = eulerFun k L i from rfl]
      unfold eulerFun
      dsimp only
      split_ifs with hcond
      · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        apply hBE
        have hrem : i.toNat % N < N := Nat.mod_lt _ hN_pos
        rw [abs_of_nonneg (by positivity)]
        rw [div_le_one hN_posR]
        exact_mod_cast hrem.le
      · rw [abs_zero]; exact hBE_pos.le
    have hmax_le : maxAbs u ≤ B_E := maxAbs_le u hu_le_BE
    -- 3. Upper bound on canonical sum: split into interior (0), interior junctions, and outer boundaries
    have hdk_zero_outside : ∀ j : ℤ,
        ¬ (-(k : ℤ) ≤ j ∧ j < ((M * N : ℕ) : ℤ)) → forwardDifference u k j = 0 := by
      intro j hj
      apply (forwardDifference_congr (v := 0) ?_).trans (forwardDifference_zero_fn k j)
      intro t ht
      rw [show u (j + (t : ℤ)) = eulerFun k L (j + (t : ℤ)) from rfl]
      unfold eulerFun
      dsimp only
      have hneg : ¬ (0 ≤ j + (t : ℤ) ∧ j + (t : ℤ) < ((M * N : ℕ) : ℤ)) := by omega
      rw [if_neg hneg]
      rfl
    have hdk_zero_block : ∀ m : ℕ, m < M → ∀ j : ℤ,
        ((m * N : ℕ) : ℤ) ≤ j →
        ((m + 1 < M ∧ j + (k : ℤ) ≤ (((m + 1) * N : ℕ) : ℤ)) ∨
         (m + 1 = M ∧ j + (k : ℤ) < ((M * N : ℕ) : ℤ))) →
        forwardDifference u k j = 0 := by
      intro m hm j hlo hhi
      let P : Polynomial ℝ :=
        Polynomial.C ((-1 : ℝ) ^ m) *
          (eulerPoly (k - 1)).comp
            (Polynomial.C (1 / (N : ℝ)) * (Polynomial.X - Polynomial.C ((m * N : ℕ) : ℝ)))
      have hP_deg : P.natDegree < k := by
        refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) ?_
        rw [Polynomial.natDegree_comp, (eulerPoly_natDegree_and_monic (k - 1)).1]
        have hlin : (Polynomial.C (1 / (N : ℝ)) *
            (Polynomial.X - Polynomial.C ((m * N : ℕ) : ℝ))).natDegree ≤ 1 := by
          refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
          rw [Polynomial.natDegree_X_sub_C]
        calc (k - 1) * (Polynomial.C (1 / (N : ℝ)) *
              (Polynomial.X - Polynomial.C ((m * N : ℕ) : ℝ))).natDegree
            ≤ (k - 1) * 1 := Nat.mul_le_mul_left _ hlin
          _ < k := by omega
      apply forwardDifference_poly_eq_zero P k u j hP_deg
      intro t ht
      have hPeval : P.eval ((j : ℝ) + (t : ℝ)) =
          (-1 : ℝ) ^ m * (eulerPoly (k - 1)).eval
            ((((j : ℝ) + (t : ℝ)) - ((m * N : ℕ) : ℝ)) / (N : ℝ)) := by
        simp only [P, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
          Polynomial.eval_sub, Polynomial.eval_X]
        congr 2
        ring
      rw [hPeval]
      set idx : ℤ := j + (t : ℤ)
      have hidx_ge : ((m * N : ℕ) : ℤ) ≤ idx := by omega
      by_cases hlt_end : idx < (((m + 1) * N : ℕ) : ℤ)
      · set r : ℕ := (idx - ((m * N : ℕ) : ℤ)).toNat
        have hr_lt : r < N := by
          have : (m + 1) * N = m * N + N := by ring
          omega
        have hidx_eq : idx = ((m * N + r : ℕ) : ℤ) := by omega
        rw [hidx_eq, eulerData_apply_block k L hk hm hr_lt]
        congr 2
        have hR : ((j : ℝ) + (t : ℝ)) - ((m * N : ℕ) : ℝ) = (r : ℝ) := by
          have hZ : j + (t : ℤ) - ((m * N : ℕ) : ℤ) = (r : ℤ) := by omega
          exact_mod_cast hZ
        rw [hR]
      · have hm1 : m + 1 < M := by
          rcases hhi with ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact h1
          · exfalso; rw [h1] at hlt_end; omega
        have hidx_eq : idx = (((m + 1) * N : ℕ) : ℤ) := by
          rcases hhi with ⟨_, h2⟩ | ⟨h1, h2⟩
          · omega
          · exfalso; rw [h1] at hlt_end; omega
        rw [hidx_eq, eulerData_apply_block_end k L hk heven hm1]
        congr 2
        have hR : ((j : ℝ) + (t : ℝ)) - ((m * N : ℕ) : ℝ) = (N : ℝ) := by
          have hZ : j + (t : ℤ) - ((m * N : ℕ) : ℤ) = (N : ℤ) := by
            have : (m + 1) * N = m * N + N := by ring
            omega
          exact_mod_cast hZ
        rw [hR, div_self hN_posR.ne']
    -- Junction bound for 1 ≤ m < M and j ∈ Ico (m * N - k + 1) (m * N)
    have hjunc_bound : ∀ m : ℕ, 1 ≤ m → m < M → ∀ j : ℤ,
        ((m * N : ℕ) : ℤ) - (k : ℤ) + 1 ≤ j → j < ((m * N : ℕ) : ℤ) →
        blockMaxDiff k (by omega) u j * |forwardDifference u k j| ≤
          C_junc / (N : ℝ) ^ (k + 1) := by
      intro m hm1 hmM j hj_lo hj_hi
      let P_L : Polynomial ℝ :=
        Polynomial.C ((-1 : ℝ) ^ (m - 1)) *
          (eulerPoly (k - 1)).comp
            (Polynomial.C (1 / (N : ℝ)) * (Polynomial.X - Polynomial.C (((m - 1) * N : ℕ) : ℝ)))
      have hPL_deg : P_L.natDegree < k := by
        refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) ?_
        rw [Polynomial.natDegree_comp, (eulerPoly_natDegree_and_monic (k - 1)).1]
        have hlin : (Polynomial.C (1 / (N : ℝ)) *
            (Polynomial.X - Polynomial.C (((m - 1) * N : ℕ) : ℝ))).natDegree ≤ 1 := by
          refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
          rw [Polynomial.natDegree_X_sub_C]
        calc (k - 1) * (Polynomial.C (1 / (N : ℝ)) *
              (Polynomial.X - Polynomial.C (((m - 1) * N : ℕ) : ℝ))).natDegree
            ≤ (k - 1) * 1 := Nat.mul_le_mul_left _ hlin
          _ < k := by omega
      have hPL_eval : ∀ x : ℝ,
          P_L.eval x = (-1 : ℝ) ^ (m - 1) *
            (eulerPoly (k - 1)).eval ((x - ((m * N : ℕ) : ℝ)) / (N : ℝ) + 1) := by
        intro x
        simp only [P_L, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
          Polynomial.eval_sub, Polynomial.eval_X]
        congr 2
        have hmN : ((m * N : ℕ) : ℝ) - (((m - 1) * N : ℕ) : ℝ) = (N : ℝ) := by
          have : m * N = (m - 1) * N + N := by
            have : m = (m - 1) + 1 := by omega
            conv_lhs => rw [this]
            ring
          have hR : ((m * N : ℕ) : ℝ) = (((m - 1) * N : ℕ) : ℝ) + (N : ℝ) := by exact_mod_cast this
          linarith
        field_simp [hN_posR.ne']
        linarith
      -- Estimate |u i - P_L.eval i| and |u i - (-1)^m E_{k-1}(0)| for m*N - k ≤ i < m*N + k
      have hnear : ∀ i : ℤ,
          ((m * N : ℕ) : ℤ) - (k : ℤ) ≤ i → i < ((m * N : ℕ) : ℤ) + (k : ℤ) →
          |u i - P_L.eval (i : ℝ)| ≤ 2 * ((k : ℝ) / (N : ℝ)) ^ (k - 1) ∧
          |u i - (-1 : ℝ) ^ m * (eulerPoly (k - 1)).eval 0| ≤
            (B_Q + 2) * ((k : ℝ) / (N : ℝ)) ^ 2 := by
        intro i hi_lo hi_hi
        set t : ℝ := ((i : ℝ) - ((m * N : ℕ) : ℝ)) / (N : ℝ)
        have ht_abs : |t| ≤ (k : ℝ) / (N : ℝ) := by
          dsimp only [t]
          rw [abs_div, abs_of_pos hN_posR]
          refine div_le_div_of_nonneg_right ?_ hN_posR.le
          rw [abs_le]
          have h1 : -((k : ℝ)) ≤ (i : ℝ) - ((m * N : ℕ) : ℝ) := by
            have : -(k : ℤ) ≤ i - ((m * N : ℕ) : ℤ) := by omega
            exact_mod_cast this
          have h2 : (i : ℝ) - ((m * N : ℕ) : ℝ) ≤ (k : ℝ) := by
            have : i - ((m * N : ℕ) : ℤ) ≤ (k : ℤ) := by omega
            exact_mod_cast this
          exact ⟨h1, h2⟩
        have ht_le1 : |t| ≤ 1 := by
          refine le_trans ht_abs ?_
          rw [div_le_one hN_posR]
          exact_mod_cast hN_ge_k
        have hE_quad : |(eulerPoly (k - 1)).eval t - (eulerPoly (k - 1)).eval 0| ≤
            B_Q * ((k : ℝ) / (N : ℝ)) ^ 2 := by
          have hq := congrArg (fun p : Polynomial ℝ => p.eval t) hQ
          simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
            Polynomial.eval_pow, Polynomial.eval_X] at hq
          rw [hq, abs_mul, abs_pow]
          have htsq : |t| ^ 2 ≤ ((k : ℝ) / (N : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg t) ht_abs 2
          calc |t| ^ 2 * |Q.eval t|
              ≤ ((k : ℝ) / (N : ℝ)) ^ 2 * B_Q :=
                mul_le_mul htsq (hBQ t ht_le1) (abs_nonneg _) (by positivity)
            _ = B_Q * ((k : ℝ) / (N : ℝ)) ^ 2 := by ring
        have hpow_le_sq : |t| ^ (k - 1) ≤ ((k : ℝ) / (N : ℝ)) ^ 2 := by
          calc |t| ^ (k - 1) ≤ |t| ^ 2 := pow_le_pow_of_le_one (abs_nonneg t) ht_le1 (by omega)
            _ ≤ ((k : ℝ) / (N : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg t) ht_abs 2
        have hfeq_t := congrArg (fun p : Polynomial ℝ => p.eval t) (eulerPoly_functional_eq (k - 1))
        simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_one,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow] at hfeq_t
        have hsign : (-1 : ℝ) ^ (m - 1) = -((-1 : ℝ) ^ m) := by
          have hm_eq : m = (m - 1) + 1 := by omega
          conv_rhs => rw [hm_eq, pow_succ]
          ring
        by_cases hilt : i < ((m * N : ℕ) : ℤ)
        · -- Left side of junction: i ∈ [(m-1)*N, m*N)
          set r : ℕ := (i - (((m - 1) * N : ℕ) : ℤ)).toNat
          have hmN_eq : m * N = (m - 1) * N + N := by
            have : m = (m - 1) + 1 := by omega
            conv_lhs => rw [this]; ring
          have hr_lt : r < N := by omega
          have hi_eq : i = (((m - 1) * N + r : ℕ) : ℤ) := by omega
          have hui : u i = (-1 : ℝ) ^ (m - 1) * (eulerPoly (k - 1)).eval ((r : ℝ) / (N : ℝ)) := by
            rw [hi_eq]
            exact eulerData_apply_block k L hk (Nat.lt_of_le_of_lt (Nat.sub_le m 1) hmM) hr_lt
          have hr_t : (r : ℝ) / (N : ℝ) = t + 1 := by
            dsimp only [t]
            have hZ : (r : ℤ) = i - ((m * N : ℕ) : ℤ) + (N : ℤ) := by omega
            have hR : (r : ℝ) = (i : ℝ) - ((m * N : ℕ) : ℝ) + (N : ℝ) := by exact_mod_cast hZ
            rw [hR]
            field_simp [hN_posR.ne']
          rw [hr_t] at hui
          have hu_eq_PL : u i = P_L.eval (i : ℝ) := by
            rw [hui, hPL_eval (i : ℝ)]
          have hE1 : (eulerPoly (k - 1)).eval (t + 1) =
              2 * t ^ (k - 1) - (eulerPoly (k - 1)).eval t := by linarith [hfeq_t]
          constructor
          · rw [hu_eq_PL, sub_self, abs_zero]
            positivity
          · have hdiff : u i - (-1 : ℝ) ^ m * (eulerPoly (k - 1)).eval 0 =
                (-1 : ℝ) ^ m * (((eulerPoly (k - 1)).eval t - (eulerPoly (k - 1)).eval 0) -
                  2 * t ^ (k - 1)) := by
              rw [hui, hsign, hE1]
              ring
            rw [hdiff, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            calc |((eulerPoly (k - 1)).eval t - (eulerPoly (k - 1)).eval 0) - 2 * t ^ (k - 1)|
                ≤ |(eulerPoly (k - 1)).eval t - (eulerPoly (k - 1)).eval 0| + |2 * t ^ (k - 1)| :=
                  abs_sub _ _
              _ = |(eulerPoly (k - 1)).eval t - (eulerPoly (k - 1)).eval 0| + 2 * |t| ^ (k - 1) := by
                  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_pow]
              _ ≤ B_Q * ((k : ℝ) / (N : ℝ)) ^ 2 + 2 * ((k : ℝ) / (N : ℝ)) ^ 2 := by linarith
              _ = (B_Q + 2) * ((k : ℝ) / (N : ℝ)) ^ 2 := by ring
        · -- Right side of junction: i ∈ [m*N, m*N + k)
          set r : ℕ := (i - ((m * N : ℕ) : ℤ)).toNat
          have hr_lt : r < N := by omega
          have hi_eq : i = ((m * N + r : ℕ) : ℤ) := by omega
          have hui : u i = (-1 : ℝ) ^ m * (eulerPoly (k - 1)).eval ((r : ℝ) / (N : ℝ)) := by
            rw [hi_eq]
            exact eulerData_apply_block k L hk hmM hr_lt
          have hr_t : (r : ℝ) / (N : ℝ) = t := by
            dsimp only [t]
            have hZ : (r : ℤ) = i - ((m * N : ℕ) : ℤ) := by omega
            have hR : (r : ℝ) = (i : ℝ) - ((m * N : ℕ) : ℝ) := by exact_mod_cast hZ
            rw [hR]
          rw [hr_t] at hui
          have hE1 : (eulerPoly (k - 1)).eval (t + 1) =
              2 * t ^ (k - 1) - (eulerPoly (k - 1)).eval t := by linarith [hfeq_t]
          constructor
          · have hdiff : u i - P_L.eval (i : ℝ) = (-1 : ℝ) ^ m * (2 * t ^ (k - 1)) := by
              rw [hui, hPL_eval (i : ℝ), show ((i : ℝ) - ((m * N : ℕ) : ℝ)) / (N : ℝ) = t from rfl,
                hsign, hE1]
              ring
            rw [hdiff, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul,
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) ht_abs (k - 1))
              (by norm_num)
          · have hdiff : u i - (-1 : ℝ) ^ m * (eulerPoly (k - 1)).eval 0 =
                (-1 : ℝ) ^ m * ((eulerPoly (k - 1)).eval t - (eulerPoly (k - 1)).eval 0) := by
              rw [hui]; ring
            rw [hdiff, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            calc |(eulerPoly (k - 1)).eval t - (eulerPoly (k - 1)).eval 0|
                ≤ B_Q * ((k : ℝ) / (N : ℝ)) ^ 2 := hE_quad
              _ ≤ (B_Q + 2) * ((k : ℝ) / (N : ℝ)) ^ 2 := by nlinarith [sq_nonneg ((k : ℝ) / (N : ℝ))]
      have hdk_junc : |forwardDifference u k j| ≤
          ((2 : ℝ) ^ (k + 1) * (k : ℝ) ^ (k - 1)) / (N : ℝ) ^ (k - 1) := by
        have hPL_zero : forwardDifference (fun i : ℤ => P_L.eval (i : ℝ)) k j = 0 :=
          forwardDifference_poly_eq_zero P_L k (fun i : ℤ => P_L.eval (i : ℝ)) j hPL_deg
            (fun t _ => by push_cast; rfl)
        have hsub : forwardDifference u k j =
            forwardDifference (fun i : ℤ => u i - P_L.eval (i : ℝ)) k j := by
          rw [forwardDifference_sub, hPL_zero, sub_zero]
        rw [hsub]
        have hle := abs_forwardDifference_le (fun i : ℤ => u i - P_L.eval (i : ℝ)) k j
          (2 * ((k : ℝ) / (N : ℝ)) ^ (k - 1))
          (fun t ht => (hnear (j + (t : ℤ)) (by omega) (by omega)).1)
        calc |forwardDifference (fun i : ℤ => u i - P_L.eval (i : ℝ)) k j|
            ≤ (2 : ℝ) ^ k * (2 * ((k : ℝ) / (N : ℝ)) ^ (k - 1)) := hle
          _ = ((2 : ℝ) ^ (k + 1) * (k : ℝ) ^ (k - 1)) / (N : ℝ) ^ (k - 1) := by
              rw [pow_succ, div_pow]; ring
      have hbm_junc : blockMaxDiff k (by omega) u j ≤
          (2 * (B_Q + 2) * (k : ℝ) ^ 2) / (N : ℝ) ^ 2 := by
        apply blockMaxDiff_le
        intro t ht
        change |u (j + (t : ℤ) + 1) - u (j + (t : ℤ))| ≤ _
        set c0 : ℝ := (-1 : ℝ) ^ m * (eulerPoly (k - 1)).eval 0
        have h1 := (hnear (j + (t : ℤ) + 1) (by omega) (by omega)).2
        have h0 := (hnear (j + (t : ℤ)) (by omega) (by omega)).2
        calc |u (j + (t : ℤ) + 1) - u (j + (t : ℤ))|
            = |(u (j + (t : ℤ) + 1) - c0) - (u (j + (t : ℤ)) - c0)| := by ring_nf
          _ ≤ |u (j + (t : ℤ) + 1) - c0| + |u (j + (t : ℤ)) - c0| := abs_sub _ _
          _ ≤ (B_Q + 2) * ((k : ℝ) / (N : ℝ)) ^ 2 + (B_Q + 2) * ((k : ℝ) / (N : ℝ)) ^ 2 :=
              add_le_add h1 h0
          _ = (2 * (B_Q + 2) * (k : ℝ) ^ 2) / (N : ℝ) ^ 2 := by rw [div_pow]; ring
      calc blockMaxDiff k (by omega) u j * |forwardDifference u k j|
          ≤ ((2 * (B_Q + 2) * (k : ℝ) ^ 2) / (N : ℝ) ^ 2) *
              (((2 : ℝ) ^ (k + 1) * (k : ℝ) ^ (k - 1)) / (N : ℝ) ^ (k - 1)) :=
            mul_le_mul hbm_junc hdk_junc (abs_nonneg _) (by positivity)
        _ = C_junc / (N : ℝ) ^ (k + 1) := by
            dsimp only [C_junc]
            have hpowN : (N : ℝ) ^ 2 * (N : ℝ) ^ (k - 1) = (N : ℝ) ^ (k + 1) := by
              rw [← pow_add]
              congr 1; omega
            rw [div_mul_div_comm, hpowN]
    -- Crude global bound on every canonical term (for outer boundaries)
    have hterm_crude : ∀ j : ℤ,
        blockMaxDiff k (by omega) u j * |forwardDifference u k j| ≤
          (2 * B_E) * ((2 : ℝ) ^ k * B_E) := by
      intro j
      have hbm : blockMaxDiff k (by omega) u j ≤ 2 * B_E := by
        apply blockMaxDiff_le
        intro t _
        change |u (j + (t : ℤ) + 1) - u (j + (t : ℤ))| ≤ 2 * B_E
        calc |u (j + (t : ℤ) + 1) - u (j + (t : ℤ))|
            ≤ |u (j + (t : ℤ) + 1)| + |u (j + (t : ℤ))| := abs_sub _ _
          _ ≤ B_E + B_E := add_le_add (hu_le_BE _) (hu_le_BE _)
          _ = 2 * B_E := by ring
      have hdk : |forwardDifference u k j| ≤ (2 : ℝ) ^ k * B_E :=
        abs_forwardDifference_le u k j B_E (fun t _ => hu_le_BE _)
      exact mul_le_mul hbm hdk (abs_nonneg _) (by positivity)
    -- Sum canonical terms over Ico (-k) (M * N)
    set S_all : Finset ℤ := Finset.Ico (-(k : ℤ)) ((M * N : ℕ) : ℤ)
    set S_left : Finset ℤ := Finset.Ico (-(k : ℤ)) 0
    set S_right : Finset ℤ := Finset.Ico (((M * N : ℕ) : ℤ) - (k : ℤ)) ((M * N : ℕ) : ℤ)
    set S_junc : Finset ℤ :=
      (Finset.Ico 1 M).biUnion fun m =>
        Finset.Ico (((m * N : ℕ) : ℤ) - (k : ℤ) + 1) ((m * N : ℕ) : ℤ)
    set g : ℤ → ℝ := fun j => blockMaxDiff k (by omega) u j * |forwardDifference u k j|
    have hcanon_tsum : ∑' j : ℤ, g j ≤ (k : ℝ) * C_junc + C_out := by
      have hts : ∑' j : ℤ, g j = ∑ j ∈ S_all, g j := by
        rw [tsum_eq_sum]
        intro j hj
        have h0 := hdk_zero_outside j (by simpa [S_all, Finset.mem_Ico] using hj)
        simp only [g, h0, abs_zero, mul_zero]
      rw [hts]
      -- Every j ∈ S_all \ (S_left ∪ S_right ∪ S_junc) has forwardDifference u k j = 0!
      have hsub_supp : ∀ j ∈ S_all, j ∉ S_left ∪ S_right ∪ S_junc → g j = 0 := by
        intro j hj hnot
        simp only [S_all, Finset.mem_Ico] at hj
        simp only [Finset.mem_union, not_or] at hnot
        obtain ⟨⟨hnotL, hnotR⟩, hnotJ⟩ := hnot
        simp only [S_left, S_right, Finset.mem_Ico] at hnotL hnotR
        have hj0 : 0 ≤ j := by omega
        have hj_hi : j + (k : ℤ) < ((M * N : ℕ) : ℤ) := by omega
        set m : ℕ := j.toNat / N
        have hm_lt : m < M := by
          have : j.toNat < M * N := by omega
          exact (Nat.div_lt_iff_lt_mul hN_pos).mpr this
        have hlo : ((m * N : ℕ) : ℤ) ≤ j := by
          have : m * N ≤ j.toNat := Nat.div_mul_le_self j.toNat N
          omega
        have hdk0 : forwardDifference u k j = 0 := by
          by_cases hm_last : m + 1 = M
          · exact hdk_zero_block m hm_lt j hlo (Or.inr ⟨hm_last, hj_hi⟩)
          · have hm1_lt : m + 1 < M := by omega
            have hj_le_next : j + (k : ℤ) ≤ (((m + 1) * N : ℕ) : ℤ) := by
              by_contra hgt
              apply hnotJ
              simp only [S_junc, Finset.mem_biUnion, Finset.mem_Ico]
              refine ⟨m + 1, ⟨Nat.succ_le_succ (Nat.zero_le m), hm1_lt⟩, ?_, ?_⟩
              · omega
              · have hj_lt_next : j.toNat < (m + 1) * N := by
                  have hrem : j.toNat % N < N := Nat.mod_lt _ hN_pos
                  have hdm : j.toNat = m * N + j.toNat % N := by
                    dsimp only [m]
                    rw [mul_comm (j.toNat / N) N]
                    exact (Nat.div_add_mod j.toNat N).symm
                  have hadd : (m + 1) * N = m * N + N := by ring
                  omega
                omega
            exact hdk_zero_block m hm_lt j hlo (Or.inl ⟨hm1_lt, hj_le_next⟩)
        simp only [g, hdk0, abs_zero, mul_zero]
      have hnn : ∀ j : ℤ, 0 ≤ g j :=
        fun j => mul_nonneg (blockMaxDiff_nonneg k (by omega) u j) (abs_nonneg _)
      have hsum_le_union : ∑ j ∈ S_all, g j ≤ ∑ j ∈ S_left ∪ S_right ∪ S_junc, g j := by
        have h1 : ∑ j ∈ S_all, g j = ∑ j ∈ S_all ∩ (S_left ∪ S_right ∪ S_junc), g j := by
          symm
          refine Finset.sum_subset Finset.inter_subset_left fun j hj hnot => ?_
          apply hsub_supp j hj
          intro hm
          exact hnot (Finset.mem_inter.mpr ⟨hj, hm⟩)
        rw [h1]
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun j _ _ => hnn j
      have hsum_union_le : ∀ A B : Finset ℤ,
          ∑ j ∈ A ∪ B, g j ≤ (∑ j ∈ A, g j) + (∑ j ∈ B, g j) := by
        intro A B
        have hui := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := g)
        have hinter : 0 ≤ ∑ j ∈ A ∩ B, g j := Finset.sum_nonneg fun j _ => hnn j
        linarith
      have hunion_le : ∑ j ∈ S_left ∪ S_right ∪ S_junc, g j ≤
          (∑ j ∈ S_left, g j) + (∑ j ∈ S_right, g j) + (∑ j ∈ S_junc, g j) := by
        have h1 := hsum_union_le (S_left ∪ S_right) S_junc
        have h2 := hsum_union_le S_left S_right
        linarith
      have hL_le : ∑ j ∈ S_left, g j ≤ (k : ℝ) * ((2 * B_E) * ((2 : ℝ) ^ k * B_E)) := by
        calc ∑ j ∈ S_left, g j
            ≤ ∑ _j ∈ S_left, ((2 * B_E) * ((2 : ℝ) ^ k * B_E)) :=
              Finset.sum_le_sum fun j _ => hterm_crude j
          _ = (S_left.card : ℝ) * ((2 * B_E) * ((2 : ℝ) ^ k * B_E)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = (k : ℝ) * ((2 * B_E) * ((2 : ℝ) ^ k * B_E)) := by
              have hc : S_left.card = k := by simp only [S_left, Int.card_Ico]; omega
              rw [hc]
      have hR_le : ∑ j ∈ S_right, g j ≤ (k : ℝ) * ((2 * B_E) * ((2 : ℝ) ^ k * B_E)) := by
        calc ∑ j ∈ S_right, g j
            ≤ ∑ _j ∈ S_right, ((2 * B_E) * ((2 : ℝ) ^ k * B_E)) :=
              Finset.sum_le_sum fun j _ => hterm_crude j
          _ = (S_right.card : ℝ) * ((2 * B_E) * ((2 : ℝ) ^ k * B_E)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = (k : ℝ) * ((2 * B_E) * ((2 : ℝ) ^ k * B_E)) := by
              have hc : S_right.card = k := by simp only [S_right, Int.card_Ico]; omega
              rw [hc]
      have hJ_le : ∑ j ∈ S_junc, g j ≤ (k : ℝ) * C_junc := by
        have hbi : ∑ j ∈ S_junc, g j ≤
            ∑ m ∈ Finset.Ico 1 M,
              ∑ j ∈ Finset.Ico (((m * N : ℕ) : ℤ) - (k : ℤ) + 1) ((m * N : ℕ) : ℤ), g j :=
          sum_biUnion_le_sum (Finset.Ico 1 M)
            (fun m => Finset.Ico (((m * N : ℕ) : ℤ) - (k : ℤ) + 1) ((m * N : ℕ) : ℤ)) g hnn
        refine le_trans hbi ?_
        calc ∑ m ∈ Finset.Ico 1 M,
              ∑ j ∈ Finset.Ico (((m * N : ℕ) : ℤ) - (k : ℤ) + 1) ((m * N : ℕ) : ℤ), g j
            ≤ ∑ m ∈ Finset.Ico 1 M,
              ∑ _j ∈ Finset.Ico (((m * N : ℕ) : ℤ) - (k : ℤ) + 1) ((m * N : ℕ) : ℤ),
                (C_junc / (N : ℝ) ^ (k + 1)) := by
              refine Finset.sum_le_sum fun m hm => ?_
              simp only [Finset.mem_Ico] at hm
              refine Finset.sum_le_sum fun j hj => ?_
              simp only [Finset.mem_Ico] at hj
              exact hjunc_bound m hm.1 hm.2 j hj.1 hj.2
          _ = ∑ _m ∈ Finset.Ico 1 M, ((k - 1 : ℕ) : ℝ) * (C_junc / (N : ℝ) ^ (k + 1)) := by
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [Finset.sum_const, nsmul_eq_mul]
              congr 1
              have hc : (Finset.Ico (((m * N : ℕ) : ℤ) - (k : ℤ) + 1) ((m * N : ℕ) : ℤ)).card =
                  k - 1 := by simp only [Int.card_Ico]; omega
              rw [hc]
          _ = ((M - 1 : ℕ) : ℝ) * (((k - 1 : ℕ) : ℝ) * (C_junc / (N : ℝ) ^ (k + 1))) := by
              rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
          _ ≤ (M : ℝ) * ((k : ℝ) * (C_junc / (N : ℝ) ^ (k + 1))) := by
              have hM1 : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
              have hk1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
              refine mul_le_mul hM1 (mul_le_mul_of_nonneg_right hk1 (by positivity))
                (by positivity) (by positivity)
          _ = (k : ℝ) * C_junc := by
              have hMR : (M : ℝ) = (N : ℝ) ^ (k + 1) := by exact_mod_cast rfl
              rw [hMR]
              have hpow_ne : (N : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero _ hN_posR.ne'
              field_simp [hpow_ne]
      calc ∑ j ∈ S_all, g j
          ≤ ∑ j ∈ S_left ∪ S_right ∪ S_junc, g j := hsum_le_union
        _ ≤ (∑ j ∈ S_left, g j) + (∑ j ∈ S_right, g j) + (∑ j ∈ S_junc, g j) := hunion_le
        _ ≤ (k : ℝ) * ((2 * B_E) * ((2 : ℝ) ^ k * B_E)) +
            (k : ℝ) * ((2 * B_E) * ((2 : ℝ) ^ k * B_E)) + (k : ℝ) * C_junc := by linarith
        _ = (k : ℝ) * C_junc + C_out := by dsimp only [C_out]; ring
    -- Combine maxAbs bound + dissipation_le_canonical to get scaledDissipation k u ≤ D_k
    have hsd_le : scaledDissipation k u ≤ D_k := by
      unfold scaledDissipation
      change (maxAbs u) ^ (k - 1) * ∑' i : ℤ, (u (i + 1) - u i) * reconstructedJump k u i ≤ D_k
      have hd_le := le_trans (dissipation_le_canonical k (by omega) u)
        (mul_le_mul_of_nonneg_left hcanon_tsum (by positivity))
      have hd_nn : 0 ≤ ∑' i : ℤ, (u (i + 1) - u i) * reconstructedJump k u i := by
        rw [dissipation_eq_tsum_dualWalk k (by omega) u]
        refine tsum_nonneg fun j => div_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ?_
        positivity
      exact mul_le_mul (pow_le_pow_left₀ (maxAbs_nonneg u) hmax_le (k - 1)) hd_le hd_nn
        (pow_nonneg hBE_pos.le _)
    -- 4. Lower bound on jumpPowerSum k u
    set r0 : ℕ := s * (L + 1)
    have hr0_lt : r0 < N := Nat.mul_lt_mul_of_pos_right hsk (Nat.succ_pos L)
    have hblk_jps : ∀ m : ℕ, m < M →
        δ ^ (k + 1) / (N : ℝ) ^ k ≤
          ∑ r ∈ Finset.range N, |u (((m * N + r : ℕ) : ℤ) + 1) - u ((m * N + r : ℕ) : ℤ)| ^ (k + 1) := by
      intro m hm
      have htel : ∑ r ∈ Finset.range r0,
          (u (((m * N + r : ℕ) : ℤ) + 1) - u ((m * N + r : ℕ) : ℤ)) =
          u ((m * N + r0 : ℕ) : ℤ) - u ((m * N : ℕ) : ℤ) := by
        have hIco := sum_Ico_sub_eq (fun i => u i) (a := ((m * N : ℕ) : ℤ))
          (b := ((m * N + r0 : ℕ) : ℤ)) (by omega)
        rw [← hIco]
        refine Finset.sum_nbij (fun r : ℕ => ((m * N + r : ℕ) : ℤ)) ?_ ?_ ?_ ?_
        · intro r hr; simp only [Finset.mem_range, Finset.mem_Ico] at hr ⊢; omega
        · intro r1 _ r2 _ heq; dsimp only at heq; omega
        · intro x hx
          simp only [Finset.mem_coe, Finset.mem_Ico] at hx
          refine ⟨(x - ((m * N : ℕ) : ℤ)).toNat, ?_, ?_⟩
          · simp only [Finset.mem_coe, Finset.mem_range]; omega
          · dsimp only; omega
        · intro _ _; rfl
      have hu_r0 := eulerData_apply_block k L hk hm hr0_lt
      have hu_0 := eulerData_apply_block k L hk hm hN_pos
      simp only [add_zero, Nat.cast_zero, zero_div] at hu_0
      have hdiv_r0 : (r0 : ℝ) / (N : ℝ) = (s : ℝ) / (k : ℝ) := by
        have hL : ((L + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        dsimp only [r0, N]
        push_cast
        field_simp [hL]
      rw [hdiv_r0] at hu_r0
      have hδ_le : δ ≤ ∑ r ∈ Finset.range r0,
          |u (((m * N + r : ℕ) : ℤ) + 1) - u ((m * N + r : ℕ) : ℤ)| := by
        have habs_tel : |u ((m * N + r0 : ℕ) : ℤ) - u ((m * N : ℕ) : ℤ)| = δ := by
          rw [hu_r0, hu_0]
          have hfact : (-1 : ℝ) ^ m * (eulerPoly (k - 1)).eval ((s : ℝ) / (k : ℝ)) -
              (-1 : ℝ) ^ m * (eulerPoly (k - 1)).eval 0 =
              (-1 : ℝ) ^ m * ((eulerPoly (k - 1)).eval ((s : ℝ) / (k : ℝ)) -
                (eulerPoly (k - 1)).eval 0) := by ring
          rw [hfact, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        rw [← habs_tel, ← htel]
        exact Finset.abs_sum_le_sum_abs _ _
      have hpow_le := pow_sum_le_card_pow_mul_sum_pow (Finset.range r0)
        (fun r => |u (((m * N + r : ℕ) : ℤ) + 1) - u ((m * N + r : ℕ) : ℤ)|)
        (fun _ _ => abs_nonneg _) (k + 1) (by omega)
      simp only [Finset.card_range, Nat.add_sub_cancel] at hpow_le
      have hsub_sum :
          ∑ r ∈ Finset.range r0,
            |u (((m * N + r : ℕ) : ℤ) + 1) - u ((m * N + r : ℕ) : ℤ)| ^ (k + 1) ≤
          ∑ r ∈ Finset.range N,
            |u (((m * N + r : ℕ) : ℤ) + 1) - u ((m * N + r : ℕ) : ℤ)| ^ (k + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr0_lt.le)
          (fun _ _ _ => pow_nonneg (abs_nonneg _) _)
      have hr0_leN : (r0 : ℝ) ^ k ≤ (N : ℝ) ^ k :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hr0_lt.le) k
      have hδ_pow : δ ^ (k + 1) ≤ (N : ℝ) ^ k *
          ∑ r ∈ Finset.range N,
            |u (((m * N + r : ℕ) : ℤ) + 1) - u ((m * N + r : ℕ) : ℤ)| ^ (k + 1) := by
        calc δ ^ (k + 1)
            ≤ (∑ r ∈ Finset.range r0,
                |u (((m * N + r : ℕ) : ℤ) + 1) - u ((m * N + r : ℕ) : ℤ)|) ^ (k + 1) :=
              pow_le_pow_left₀ hδ_pos.le hδ_le (k + 1)
          _ ≤ (r0 : ℝ) ^ k * ∑ r ∈ Finset.range r0,
                |u (((m * N + r : ℕ) : ℤ) + 1) - u ((m * N + r : ℕ) : ℤ)| ^ (k + 1) := hpow_le
          _ ≤ (N : ℝ) ^ k * ∑ r ∈ Finset.range N,
                |u (((m * N + r : ℕ) : ℤ) + 1) - u ((m * N + r : ℕ) : ℤ)| ^ (k + 1) :=
              mul_le_mul hr0_leN hsub_sum
                (Finset.sum_nonneg fun _ _ => pow_nonneg (abs_nonneg _) _)
                (pow_nonneg hN_posR.le _)
      rw [div_le_iff₀ (pow_pos hN_posR k)]
      linarith
    have hjps_ge : δ ^ (k + 1) * (k : ℝ) * ((L : ℝ) + 1) ≤ jumpPowerSum k u := by
      unfold jumpPowerSum
      have hsumm_jps : Summable (fun i : ℤ => |u (i + 1) - u i| ^ (k + 1)) := by
        apply summable_of_hasFiniteSupport
        refine (finite_support_forwardDifference u 1).subset fun i hi => ?_
        simp only [Function.mem_support] at hi ⊢
        intro h0
        change u (i + 1) - u i = 0 at h0
        exact hi (by rw [h0, abs_zero, zero_pow (by omega)])
      have hfin_le : ∑ i ∈ Finset.Ico (0 : ℤ) ((M * N : ℕ) : ℤ), |u (i + 1) - u i| ^ (k + 1) ≤
          ∑' i : ℤ, |u (i + 1) - u i| ^ (k + 1) :=
        hsumm_jps.sum_le_tsum (Finset.Ico (0 : ℤ) ((M * N : ℕ) : ℤ))
          (fun _ _ => pow_nonneg (abs_nonneg _) _)
      have hpart :
          ∑ m ∈ Finset.range M,
            ∑ r ∈ Finset.range N, |u (((m * N + r : ℕ) : ℤ) + 1) - u ((m * N + r : ℕ) : ℤ)| ^ (k + 1) =
          ∑ i ∈ Finset.Ico (0 : ℤ) ((M * N : ℕ) : ℤ), |u (i + 1) - u i| ^ (k + 1) := by
        rw [← Finset.sum_product']
        refine Finset.sum_nbij (fun p : ℕ × ℕ => ((p.1 * N + p.2 : ℕ) : ℤ)) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hp ⊢
          have hlt : p.1 * N + p.2 < M * N := by
            calc p.1 * N + p.2 < p.1 * N + N := Nat.add_lt_add_left hp.2 _
              _ = (p.1 + 1) * N := by ring
              _ ≤ M * N := Nat.mul_le_mul_right N hp.1
          exact ⟨Nat.cast_nonneg _, by exact_mod_cast hlt⟩
        · intro p1 hp1 p2 hp2 heq
          simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hp1 hp2
          dsimp only at heq
          have hnat : p1.1 * N + p1.2 = p2.1 * N + p2.2 := by exact_mod_cast heq
          have h1 : p1.1 = p2.1 := by
            have hd1 : (p1.1 * N + p1.2) / N = p1.1 := by
              rw [mul_comm p1.1 N, Nat.mul_add_div hN_pos, Nat.div_eq_of_lt hp1.2, add_zero]
            have hd2 : (p2.1 * N + p2.2) / N = p2.1 := by
              rw [mul_comm p2.1 N, Nat.mul_add_div hN_pos, Nat.div_eq_of_lt hp2.2, add_zero]
            rw [← hd1, ← hd2, hnat]
          have h2 : p1.2 = p2.2 := by
            rw [h1] at hnat; omega
          exact Prod.ext h1 h2
        · intro i hi
          simp only [Finset.mem_coe, Finset.mem_Ico] at hi
          have hlt : i.toNat < M * N := by omega
          refine ⟨(i.toNat / N, i.toNat % N), ?_, ?_⟩
          · simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
            exact ⟨(Nat.div_lt_iff_lt_mul hN_pos).mpr hlt, Nat.mod_lt _ hN_pos⟩
          · dsimp only
            have hdm : i.toNat / N * N + i.toNat % N = i.toNat := by
              rw [mul_comm]; exact Nat.div_add_mod i.toNat N
            rw [hdm]
            exact Int.toNat_of_nonneg hi.1
        · intro _ _; rfl
      calc δ ^ (k + 1) * (k : ℝ) * ((L : ℝ) + 1)
          = (M : ℝ) * (δ ^ (k + 1) / (N : ℝ) ^ k) := by
            have hMR : (M : ℝ) = (N : ℝ) ^ (k + 1) := by exact_mod_cast rfl
            have hNR : (N : ℝ) = (k : ℝ) * ((L : ℝ) + 1) := by dsimp only [N]; push_cast; ring
            rw [hMR, pow_succ]
            have hpow_ne : (N : ℝ) ^ k ≠ 0 := pow_ne_zero _ hN_posR.ne'
            field_simp [hpow_ne]
            rw [hNR]; ring
        _ = ∑ _m ∈ Finset.range M, (δ ^ (k + 1) / (N : ℝ) ^ k) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ m ∈ Finset.range M,
              ∑ r ∈ Finset.range N,
                |u (((m * N + r : ℕ) : ℤ) + 1) - u ((m * N + r : ℕ) : ℤ)| ^ (k + 1) :=
            Finset.sum_le_sum fun m hm => hblk_jps m (Finset.mem_range.mp hm)
        _ = ∑ i ∈ Finset.Ico (0 : ℤ) ((M * N : ℕ) : ℤ), |u (i + 1) - u i| ^ (k + 1) := hpart
        _ ≤ ∑' i : ℤ, |u (i + 1) - u i| ^ (k + 1) := hfin_le
    -- 5. Combine lower bound on jumpPowerSum and upper bound on scaledDissipation
    calc (δ ^ (k + 1) * (k : ℝ) / D_k) * ((L : ℝ) + 1)
        = (δ ^ (k + 1) * (k : ℝ) * ((L : ℝ) + 1)) / D_k := by ring
      _ ≤ jumpPowerSum k u / D_k := div_le_div_of_nonneg_right hjps_ge hDk_pos.le
      _ ≤ jumpPowerSum k u / scaledDissipation k u := by
          have hjps_nn : 0 ≤ jumpPowerSum k u :=
            tsum_nonneg fun _ => pow_nonneg (abs_nonneg _) _
          exact div_le_div_of_nonneg_left hjps_nn hsd_pos hsd_le
  -- Final Tendsto from hratio_lb:
  have hslope_pos : 0 < δ ^ (k + 1) * (k : ℝ) / D_k := by positivity
  have hlin : Tendsto (fun L : ℕ => (δ ^ (k + 1) * (k : ℝ) / D_k) * ((L : ℝ) + 1)) atTop atTop := by
    have h1 : Tendsto (fun L : ℕ => (L : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact Tendsto.const_mul_atTop hslope_pos h1
  exact tendsto_atTop_mono hratio_lb hlin

end OMA.S_arxiv_2607_19283_Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_19283.main := by
  refine ⟨?_, ?_⟩
  · intro k hk
    constructor
    · rintro ⟨C, hC, hbound⟩
      by_contra hnot
      push Not at hnot
      obtain ⟨hne2, hnotodd⟩ := hnot
      have heven : Even k := Nat.not_odd_iff_even.mp hnotodd
      have hk4 : 4 ≤ k := by
        obtain ⟨m, hm⟩ := heven
        omega
      obtain ⟨data, htend⟩ := OMA.S_arxiv_2607_19283_Proof.counterexample_even k hk4 heven
      have hev := htend.eventually_gt_atTop C
      obtain ⟨L, hL⟩ := hev.exists
      have hsd_pos : 0 < OMA.S_arxiv_2607_19283.scaledDissipation k (data L) := by
        by_contra hle
        have hle' : OMA.S_arxiv_2607_19283.scaledDissipation k (data L) ≤ 0 := not_lt.mp hle
        have hjps_nn : 0 ≤ OMA.S_arxiv_2607_19283.jumpPowerSum k (data L) :=
          tsum_nonneg fun _ => pow_nonneg (abs_nonneg _) _
        have hdiv_le : OMA.S_arxiv_2607_19283.jumpPowerSum k (data L) /
            OMA.S_arxiv_2607_19283.scaledDissipation k (data L) ≤ 0 :=
          div_nonpos_of_nonneg_of_nonpos hjps_nn hle'
        linarith
      have hgt : C * OMA.S_arxiv_2607_19283.scaledDissipation k (data L) <
          OMA.S_arxiv_2607_19283.jumpPowerSum k (data L) :=
        (lt_div_iff₀ hsd_pos).mp hL
      linarith [hbound (data L)]
    · intro hpar
      rcases hpar with rfl | hodd
      · exact ⟨4, by norm_num, OMA.S_arxiv_2607_19283_Proof.coercivity_k2⟩
      · exact OMA.S_arxiv_2607_19283_Proof.coercivity_odd k hk hodd
  · intro k hk heven
    exact OMA.S_arxiv_2607_19283_Proof.counterexample_even k hk heven

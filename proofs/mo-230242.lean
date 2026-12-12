import OMAStatements.S_mo_230242
import Mathlib

open PowerSeries

theorem OMA.cm {R : Type} [CommRing R] (f g : ℕ → R) (k : ℕ) :
    coeff k (mk f * mk g) = ∑ i ∈ Finset.range (k + 1), f i * g (k - i) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (mk f) * coeff j (mk g))]
  simp [coeff_mk]

theorem OMA.toSum {R : Type} [CommRing R] (w wbar : ℕ → R) (h : mk w * mk wbar = 1) :
    ∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range (k + 1), w i * wbar (k - i) = 0 := by
  intro k hk
  rw [← OMA.cm, h, coeff_one, if_neg (by omega)]

theorem OMA.ofSum {R : Type} [CommRing R] (w wbar : ℕ → R) (h0 : w 0 = 1) (h0' : wbar 0 = 1)
    (hs : ∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range (k + 1), w i * wbar (k - i) = 0) :
    mk w * mk wbar = 1 := by
  ext k
  rw [OMA.cm, coeff_one]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [h0, h0']
  · rw [if_neg (by omega)]; exact hs k hk

theorem OMA.rec {R : Type} [CommRing R] (w wbar : ℕ → R) (h0 : w 0 = 1) (h : mk w * mk wbar = 1)
    (k : ℕ) (hk : 1 ≤ k) :
    wbar k = -∑ i ∈ Finset.range k, w (i + 1) * wbar (k - (i + 1)) := by
  have := OMA.toSum w wbar h k hk
  rw [Finset.sum_range_succ'] at this
  simp only [h0, Nat.sub_zero, one_mul] at this
  linear_combination this

theorem OMA.clos {R : Type} [CommRing R] (w wbar : ℕ → R) (h0 : w 0 = 1) (h0' : wbar 0 = 1)
    (h : mk w * mk wbar = 1) :
    ∀ k : ℕ, wbar k ∈ Subring.closure {x : R | ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ x = w i} := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [h0']; exact Subring.one_mem _
    · rw [OMA.rec w wbar h0 h k hk]
      refine Subring.neg_mem _ (Subring.sum_mem _ fun i hi => ?_)
      have hi' := Finset.mem_range.1 hi
      refine Subring.mul_mem _ (Subring.subset_closure ⟨i + 1, by omega, by omega, rfl⟩) ?_
      refine Subring.closure_mono ?_ (ih (k - (i + 1)) (by omega))
      rintro x ⟨j, h1, h2, rfl⟩
      exact ⟨j, h1, by omega, rfl⟩

theorem OMA.closn {R : Type} [CommRing R] (w wbar : ℕ → R) (h0 : w 0 = 1) (h0' : wbar 0 = 1)
    (h : mk w * mk wbar = 1) (n : ℕ) (hn : ∀ i : ℕ, n < i → w i = 0) :
    ∀ k : ℕ, wbar k ∈ Subring.closure {x : R | ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ x = w i} := by
  intro k
  refine (Subring.closure_le.2 ?_) (OMA.clos w wbar h0 h0' h k)
  rintro x ⟨i, h1, h2, rfl⟩
  by_cases hin : i ≤ n
  · exact Subring.subset_closure ⟨i, h1, hin, rfl⟩
  · rw [hn i (by omega)]; exact Subring.zero_mem _

theorem OMA.solution : type_of% @OMA.S_mo_230242.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ w h0
    have hc : constantCoeff (mk w) = ((1 : Rˣ) : R) := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, h0]; simp
    have hinv := PowerSeries.mul_invOfUnit (mk w) 1 hc
    refine ⟨fun k => coeff k (invOfUnit (mk w) 1), ⟨?_, ?_⟩, ?_⟩
    · have := congrArg (coeff 0) hinv
      rw [coeff_mul] at this
      simpa [coeff_mk, h0] using this
    · have h2 : mk w * mk (fun k => coeff k (invOfUnit (mk w) 1)) = 1 := by
        convert hinv; ext k; simp [coeff_mk]
      exact OMA.toSum w (fun k => coeff k (invOfUnit (mk w) 1)) h2
    · rintro y ⟨hy0, hy⟩
      have h1 := OMA.ofSum w y h0 hy0 hy
      have h2 : mk w * mk (fun k => coeff k (invOfUnit (mk w) 1)) = 1 := by
        convert hinv; ext k; simp [coeff_mk]
      have : mk y = mk (fun k => coeff k (invOfUnit (mk w) 1)) := by
        calc mk y = (mk (fun k => coeff k (invOfUnit (mk w) 1)) * mk w) * mk y := by
                rw [mul_comm _ (mk w), h2, one_mul]
          _ = mk (fun k => coeff k (invOfUnit (mk w) 1)) := by rw [mul_assoc, h1, mul_one]
      funext k
      have := congrArg (coeff k) this
      simpa [coeff_mk] using this
  · intro R _ w wbar h0 h0' hs
    have h := OMA.ofSum w wbar h0 h0' hs
    have h' : mk wbar * mk w = 1 := by rw [mul_comm]; exact h
    refine ⟨OMA.clos w wbar h0 h0' h, OMA.clos wbar w h0' h0 h', ?_⟩
    intro n m hn hm
    have e : Subring.closure {x : R | ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ x = w i} =
        Subring.closure {x : R | ∃ j : ℕ, 1 ≤ j ∧ j ≤ m ∧ x = wbar j} := by
      apply le_antisymm
      · rw [Subring.closure_le]
        rintro x ⟨i, -, -, rfl⟩
        exact OMA.closn wbar w h0' h0 h' m hm i
      · rw [Subring.closure_le]
        rintro x ⟨i, -, -, rfl⟩
        exact OMA.closn w wbar h0 h0' h n hn i
    refine ⟨e, le_antisymm (Subring.closure_mono Set.subset_union_left) ?_⟩
    rw [Subring.closure_le]
    refine Set.union_subset Subring.subset_closure ?_
    rw [e]; exact Subring.subset_closure
  · intro R _ n m w wbar h0 h0' hn hs
    have h := OMA.ofSum w wbar h0 h0' hs
    constructor
    · intro H j hj _; exact H j (by omega)
    · intro H j hj
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        by_cases hjn : j ≤ m + n
        · exact H j (by omega) hjn
        · rw [OMA.rec w wbar h0 h j (by omega)]
          rw [neg_eq_zero]
          refine Finset.sum_eq_zero fun i hi => ?_
          have hi' := Finset.mem_range.1 hi
          by_cases hin : i + 1 ≤ n
          · rw [ih (j - (i + 1)) (by omega) (by omega), mul_zero]
          · rw [hn (i + 1) (by omega), zero_mul]
  · intro R _ w₁ wbar₁ w₂ wbar₂ a0 b0 c0 d0 h1 h2
    refine ⟨by simp [a0, c0], by simp [b0, d0], ?_⟩
    intro k hk
    have H1 := OMA.ofSum w₁ wbar₁ a0 b0 h1
    have H2 := OMA.ofSum w₂ wbar₂ c0 d0 h2
    have eF : mk (fun i => ∑ a ∈ Finset.range (i + 1), w₁ a * w₂ (i - a)) = mk w₁ * mk w₂ := by
      ext i; rw [coeff_mk, OMA.cm]
    have eG : mk (fun i => ∑ a ∈ Finset.range (i + 1), wbar₁ a * wbar₂ (i - a)) =
        mk wbar₁ * mk wbar₂ := by
      ext i; rw [coeff_mk, OMA.cm]
    have := OMA.cm (fun i => ∑ a ∈ Finset.range (i + 1), w₁ a * w₂ (i - a))
      (fun i => ∑ a ∈ Finset.range (i + 1), wbar₁ a * wbar₂ (i - a)) k
    rw [eF, eG, mul_mul_mul_comm, H1, H2, one_mul, coeff_one, if_neg (by omega)] at this
    exact this.symm
  · intro R _ x k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp
    ring

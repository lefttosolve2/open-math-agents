-- Upstream: statements/mo-230242.lean (declaration OMA.S_mo_230242.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_230242
import Mathlib

namespace OMA.S_mo_230242

open PowerSeries

theorem sb_cm {R : Type} [CommRing R] (w v : ℕ → R) (k : ℕ) :
    coeff k (mk w * mk v) = ∑ i ∈ Finset.range (k + 1), w i * v (k - i) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (mk w) * coeff j (mk v))]
  simp [coeff_mk]

theorem sb_L {R : Type} [CommRing R] (w v : ℕ → R) (hw : w 0 = 1) (hv : v 0 = 1) :
    (∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range (k + 1), w i * v (k - i) = 0) ↔
      mk w * mk v = 1 := by
  constructor
  · intro h
    ext k
    rw [sb_cm, coeff_one]
    split_ifs with hk
    · subst hk; simp [hw, hv]
    · exact h k (by omega)
  · intro h k hk
    rw [← sb_cm, h, coeff_one, if_neg (by omega)]

theorem sb_mem {R : Type} [CommRing R] (w v : ℕ → R) (hv : v 0 = 1) (hw : w 0 = 1)
    (h : ∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range (k + 1), w i * v (k - i) = 0) :
    ∀ k : ℕ, v k ∈ Subring.closure {x : R | ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ x = w i} := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; rw [hv]; exact Subring.one_mem _
    · have e := h k hk
      rw [Finset.sum_range_succ', hw, one_mul, Nat.sub_zero] at e
      have e2 : v k = -∑ i ∈ Finset.range k, w (i + 1) * v (k - (i + 1)) := by
        linear_combination e
      rw [e2]
      refine Subring.neg_mem _ (Subring.sum_mem _ fun i hi => Subring.mul_mem _ ?_ ?_)
      · rw [Finset.mem_range] at hi
        exact Subring.subset_closure ⟨i + 1, by omega, by omega, rfl⟩
      · rw [Finset.mem_range] at hi
        refine Subring.closure_mono ?_ (ih (k - (i + 1)) (by omega))
        rintro x ⟨j, h1, h2, rfl⟩
        exact ⟨j, h1, by omega, rfl⟩

theorem sb_sub {R : Type} [CommRing R] (w v : ℕ → R) (hw : w 0 = 1) (hv : v 0 = 1)
    (h : ∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range (k + 1), v i * w (k - i) = 0) (n m : ℕ)
    (hz : ∀ j : ℕ, m < j → v j = 0) :
    Subring.closure {x : R | ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ x = w i} ≤
      Subring.closure {x : R | ∃ j : ℕ, 1 ≤ j ∧ j ≤ m ∧ x = v j} := by
  rw [Subring.closure_le]
  rintro x ⟨i, h1, h2, rfl⟩
  refine (Subring.closure_le.mpr ?_) (sb_mem v w hw hv h i)
  rintro y ⟨j, hj1, hj2, rfl⟩
  by_cases hjm : j ≤ m
  · exact Subring.subset_closure ⟨j, hj1, hjm, rfl⟩
  · rw [hz j (by omega)]; exact Subring.zero_mem _

theorem sb_swap {R : Type} [CommRing R] (w v : ℕ → R) (hw : w 0 = 1) (hv : v 0 = 1)
    (h : ∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range (k + 1), w i * v (k - i) = 0) :
    ∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range (k + 1), v i * w (k - i) = 0 := by
  rw [sb_L v w hv hw, mul_comm]; exact (sb_L w v hw hv).mp h

theorem sb_main :
    (∀ {R : Type} [CommRing R] (w : ℕ → R), w 0 = 1 →
      ∃! wbar : ℕ → R, wbar 0 = 1 ∧
        ∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range (k + 1), w i * wbar (k - i) = 0) ∧
    (∀ {R : Type} [CommRing R] (w wbar : ℕ → R),
      w 0 = 1 → wbar 0 = 1 →
      (∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range (k + 1), w i * wbar (k - i) = 0) →
      (∀ k : ℕ, wbar k ∈ Subring.closure {x : R | ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ x = w i}) ∧
      (∀ k : ℕ, w k ∈ Subring.closure {x : R | ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ x = wbar j}) ∧
      (∀ n m : ℕ, (∀ i : ℕ, n < i → w i = 0) → (∀ j : ℕ, m < j → wbar j = 0) →
        Subring.closure {x : R | ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ x = w i} =
          Subring.closure {x : R | ∃ j : ℕ, 1 ≤ j ∧ j ≤ m ∧ x = wbar j} ∧
        Subring.closure {x : R | ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ x = w i} =
          Subring.closure ({x : R | ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ x = w i} ∪
            {x : R | ∃ j : ℕ, 1 ≤ j ∧ j ≤ m ∧ x = wbar j}))) ∧
    (∀ {R : Type} [CommRing R] (n m : ℕ) (w wbar : ℕ → R),
      w 0 = 1 → wbar 0 = 1 →
      (∀ i : ℕ, n < i → w i = 0) →
      (∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range (k + 1), w i * wbar (k - i) = 0) →
      ((∀ j : ℕ, m < j → wbar j = 0) ↔
        (∀ j : ℕ, m + 1 ≤ j → j ≤ m + n → wbar j = 0))) ∧
    (∀ {R : Type} [CommRing R] (w₁ wbar₁ w₂ wbar₂ : ℕ → R),
      w₁ 0 = 1 → wbar₁ 0 = 1 → w₂ 0 = 1 → wbar₂ 0 = 1 →
      (∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range (k + 1), w₁ i * wbar₁ (k - i) = 0) →
      (∀ k : ℕ, 1 ≤ k → ∑ i ∈ Finset.range (k + 1), w₂ i * wbar₂ (k - i) = 0) →
      (∑ i ∈ Finset.range 1, w₁ i * w₂ (0 - i) = 1 ∧
        ∑ i ∈ Finset.range 1, wbar₁ i * wbar₂ (0 - i) = 1 ∧
        ∀ k : ℕ, 1 ≤ k →
          ∑ i ∈ Finset.range (k + 1),
            (∑ a ∈ Finset.range (i + 1), w₁ a * w₂ (i - a)) *
            (∑ b ∈ Finset.range (k - i + 1), wbar₁ b * wbar₂ (k - i - b)) = 0)) ∧
    (∀ {R : Type} [CommRing R] (x : R) (k : ℕ), 1 ≤ k →
      ∑ i ∈ Finset.range (k + 1),
        (match i with | 0 => (1 : R) | 1 => x | _ + 2 => 0) * (-x) ^ (k - i) = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ w hw
    have hc : constantCoeff (mk w) = ((1 : Rˣ) : R) := by rw [constantCoeff_mk, hw]; rfl
    have hV := mul_invOfUnit (mk w) 1 hc
    set V := invOfUnit (mk w) 1
    have hmk : mk (fun k => coeff k V) = V := by ext k; rw [coeff_mk]
    have h0 : coeff 0 V = 1 := by
      have := congrArg (coeff 0) hV
      rw [← hmk, sb_cm, coeff_one] at this
      simpa [hw] using this
    refine ⟨fun k => coeff k V, ⟨h0, (sb_L w _ hw h0).mpr (by rw [hmk]; exact hV)⟩, ?_⟩
    rintro v ⟨hv0, hv⟩
    have h1 := (sb_L w v hw hv0).mp hv
    have h2 : mk v = mk (fun k => coeff k V) := by
      calc mk v = mk v * (mk w * mk (fun k => coeff k V)) := by rw [hmk, hV, mul_one]
        _ = (mk w * mk v) * mk (fun k => coeff k V) := by ring
        _ = mk (fun k => coeff k V) := by rw [h1, one_mul]
    funext k
    have := congrArg (coeff k) h2
    simpa [coeff_mk] using this
  · intro R _ w wbar hw hb h
    have hs := sb_swap w wbar hw hb h
    refine ⟨sb_mem w wbar hb hw h, sb_mem wbar w hw hb hs, ?_⟩
    intro n m hwz hbz
    have e1 : Subring.closure {x : R | ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ x = w i} =
        Subring.closure {x : R | ∃ j : ℕ, 1 ≤ j ∧ j ≤ m ∧ x = wbar j} :=
      le_antisymm (sb_sub w wbar hw hb hs n m hbz) (sb_sub wbar w hb hw h m n hwz)
    refine ⟨e1, le_antisymm (Subring.closure_mono Set.subset_union_left) ?_⟩
    rw [Subring.closure_le]
    refine Set.union_subset Subring.subset_closure fun x hx => ?_
    rw [e1]; exact Subring.subset_closure hx
  · intro R _ n m w wbar hw hb hwz h
    constructor
    · intro hz j hj _; exact hz j (by omega)
    · intro hh j hj
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        by_cases hj2 : j ≤ m + n
        · exact hh j (by omega) hj2
        · have e := h j (by omega)
          rw [Finset.sum_range_succ', hw, one_mul, Nat.sub_zero] at e
          have hs : ∑ i ∈ Finset.range j, w (i + 1) * wbar (j - (i + 1)) = 0 :=
            Finset.sum_eq_zero fun i hi => by
              rw [Finset.mem_range] at hi
              by_cases hin : n < i + 1
              · rw [hwz _ hin, zero_mul]
              · rw [ih (j - (i + 1)) (by omega) (by omega), mul_zero]
          rw [hs, zero_add] at e
          exact e
  · intro R _ w₁ wbar₁ w₂ wbar₂ h1 hb1 h2 hb2 e1 e2
    refine ⟨by simp [h1, h2], by simp [hb1, hb2], ?_⟩
    intro k hk
    have eu : mk (fun i => ∑ a ∈ Finset.range (i + 1), w₁ a * w₂ (i - a)) = mk w₁ * mk w₂ := by
      ext i; rw [coeff_mk, sb_cm]
    have ev : mk (fun i => ∑ b ∈ Finset.range (i + 1), wbar₁ b * wbar₂ (i - b)) =
        mk wbar₁ * mk wbar₂ := by
      ext i; rw [coeff_mk, sb_cm]
    have f1 := (sb_L w₁ wbar₁ h1 hb1).mp e1
    have f2 := (sb_L w₂ wbar₂ h2 hb2).mp e2
    have key := sb_cm (fun i => ∑ a ∈ Finset.range (i + 1), w₁ a * w₂ (i - a))
      (fun i => ∑ b ∈ Finset.range (i + 1), wbar₁ b * wbar₂ (i - b)) k
    rw [eu, ev, show mk w₁ * mk w₂ * (mk wbar₁ * mk wbar₂) =
      (mk w₁ * mk wbar₁) * (mk w₂ * mk wbar₂) by ring, f1, f2, mul_one, coeff_one,
      if_neg (by omega)] at key
    exact key.symm
  · intro R _ x k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Finset.sum_const_zero, zero_mul, zero_add]
    simp only [Nat.add_sub_cancel, Nat.sub_zero, one_mul, pow_succ]
    ring

end OMA.S_mo_230242

theorem OMA.solution : type_of% @OMA.S_mo_230242.main := OMA.S_mo_230242.sb_main

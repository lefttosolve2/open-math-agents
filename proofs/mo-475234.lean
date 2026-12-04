import OMAStatements.S_mo_475234
import Mathlib

namespace OMA.X_mo_475234
open Finset

/-- Number of `d`-subsets `T` of `range n` such that every `a ∈ range n \ T` has
the number of elements of `T` above `a` is congruent to `e` mod 2. -/
def A (n d e : ℕ) : ℕ :=
  ((powersetCard d (range n)).filter
    (fun T => ∀ a ∈ range n, a ∉ T → (T.filter (fun x => a < x)).card % 2 = e)).card

lemma A_rec (n d e : ℕ) (he : e < 2) :
    A (n + 1) (d + 1) e = (if e = 0 then A n (d + 1) 0 else 0) + A n d ((e + 1) % 2) := by
  unfold A
  have hn : n ∉ range n := by simp
  rw [range_add_one, powersetCard_succ_insert hn, filter_union, card_union_of_disjoint]
  · congr 1
    · split_ifs with h0
      · subst h0
        congr 1
        apply filter_congr
        intro T hT
        rw [mem_powersetCard] at hT
        constructor
        · intro h a ha haT
          exact h a (mem_insert_of_mem ha) haT
        · intro h a ha haT
          rcases mem_insert.mp ha with rfl | ha
          · have : T.filter (fun x => a < x) = ∅ := by
              apply filter_eq_empty_iff.mpr
              intro x hx
              have := mem_range.mp (hT.1 hx)
              omega
            simp [this]
          · exact h a ha haT
      · rw [card_eq_zero, filter_eq_empty_iff]
        intro T hT h
        rw [mem_powersetCard] at hT
        have := h n (mem_insert_self _ _) (fun hm => by simpa using hT.1 hm)
        have h2 : T.filter (fun x => n < x) = ∅ := by
          apply filter_eq_empty_iff.mpr
          intro x hx
          have := mem_range.mp (hT.1 hx)
          omega
        simp [h2] at this
        omega
    · rw [filter_image, card_image_of_injOn]
      · congr 1
        apply filter_congr
        intro T hT
        rw [mem_powersetCard] at hT
        have hnT : n ∉ T := fun hm => by simpa using hT.1 hm
        constructor
        · intro h a ha haT
          have h1 := h a (mem_insert_of_mem ha) (by
            rw [mem_insert]; push Not; exact ⟨by simp at ha; omega, haT⟩)
          have : (insert n T).filter (fun x => a < x) = insert n (T.filter (fun x => a < x)) := by
            rw [filter_insert, if_pos (by simp at ha; omega)]
          rw [this, card_insert_of_notMem (by simp [hnT])] at h1
          omega
        · intro h a ha haT
          rw [mem_insert] at haT
          push Not at haT
          rcases mem_insert.mp ha with rfl | ha
          · exact absurd rfl haT.1
          · have h1 := h a ha haT.2
            have : (insert n T).filter (fun x => a < x) = insert n (T.filter (fun x => a < x)) := by
              rw [filter_insert, if_pos (by simp at ha; omega)]
            rw [this, card_insert_of_notMem (by simp [hnT])]
            omega
      · intro T hT T' hT' h
        simp only [coe_filter, mem_powersetCard] at hT hT'
        have h1 : n ∉ T := fun hm => by simpa using hT.1.1 hm
        have h2 : n ∉ T' := fun hm => by simpa using hT'.1.1 hm
        simpa [h1, h2] using congrArg (fun U => U.erase n) h
  · rw [disjoint_left]
    intro T h1 h2
    rw [mem_filter, mem_powersetCard] at h1
    rw [mem_filter, mem_image] at h2
    obtain ⟨U, _, rfl⟩ := h2.1
    simpa using h1.1.1 (mem_insert_self n U)


lemma A_zero_zero (n : ℕ) : A n 0 0 = 1 := by
  unfold A
  rw [powersetCard_zero, filter_singleton, if_pos]
  · simp
  · intro a _ _
    simp

lemma A_succ_zero_one (n : ℕ) : A (n + 1) 0 1 = 0 := by
  unfold A
  rw [powersetCard_zero, filter_singleton, if_neg]
  · simp
  · intro h
    have := h 0 (by simp) (by simp)
    simp at this

lemma A_self (d e : ℕ) : A d d e = 1 := by
  unfold A
  have : powersetCard d (range d) = {range d} := by simpa using powersetCard_self (range d)
  rw [this, filter_singleton, if_pos]
  · simp
  · intro a ha haT
    exact absurd ha haT

lemma A1 (k j : ℕ) : A (k + 1) (j + 1) 1 = A k j 0 := by
  simpa using A_rec k j 1 (by norm_num)

lemma A0 (k j : ℕ) : A (k + 1) (j + 1) 0 = A k (j + 1) 0 + A k j 1 := by
  simpa using A_rec k j 0 (by norm_num)

lemma A_even (m r : ℕ) : A (2 * m + r) (2 * m) 0 = Nat.choose (m + r) m := by
  induction m generalizing r with
  | zero => simpa using A_zero_zero r
  | succ m ih =>
    induction r with
    | zero => simpa using A_self (2 * (m + 1)) 0
    | succ r ihr =>
      have hA : A (2 * m + 2 + r) (2 * m + 1 + 1) 0 = Nat.choose (m + 1 + r) (m + 1) := by
        have := ihr
        rw [show 2 * (m + 1) + r = 2 * m + 2 + r by ring,
          show 2 * (m + 1) = 2 * m + 1 + 1 by ring] at this
        exact this
      have hB : A (2 * m + 2 + r) (2 * m + 1) 1 = Nat.choose (m + (r + 1)) m := by
        rw [show 2 * m + 2 + r = (2 * m + 1 + r) + 1 by ring, A1,
          show 2 * m + 1 + r = 2 * m + (r + 1) by ring]
        exact ih (r + 1)
      rw [show 2 * (m + 1) + (r + 1) = (2 * m + 2 + r) + 1 by ring,
        show 2 * (m + 1) = (2 * m + 1) + 1 by ring, A0, hA, hB,
        show m + 1 + (r + 1) = (m + r + 1) + 1 by ring, Nat.choose_succ_succ,
        show m + 1 + r = m + r + 1 by ring, show m + (r + 1) = m + r + 1 by ring]
      ring

lemma A_odd (m r : ℕ) : A (2 * m + 1 + r) (2 * m + 1) 0 = Nat.choose (m + r) m := by
  induction m generalizing r with
  | zero =>
    induction r with
    | zero => simpa using A_self 1 0
    | succ r ihr =>
      rw [show 2 * 0 + 1 + (r + 1) = (r + 1) + 1 by ring, show 2 * 0 + 1 = 0 + 1 by ring, A0,
        A_succ_zero_one]
      simpa [add_comm] using ihr
  | succ m ih =>
    induction r with
    | zero => simpa using A_self (2 * (m + 1) + 1) 0
    | succ r ihr =>
      have hA : A (2 * m + 3 + r) (2 * m + 2 + 1) 0 = Nat.choose (m + 1 + r) (m + 1) := by
        have := ihr
        rw [show 2 * (m + 1) + 1 + r = 2 * m + 3 + r by ring,
          show 2 * (m + 1) + 1 = 2 * m + 2 + 1 by ring] at this
        exact this
      have hB : A (2 * m + 3 + r) (2 * m + 2) 1 = Nat.choose (m + (r + 1)) m := by
        rw [show 2 * m + 3 + r = (2 * m + 2 + r) + 1 by ring, show 2 * m + 2 = (2 * m + 1) + 1 by ring,
          A1, show 2 * m + 1 + 1 + r = 2 * m + 1 + (r + 1) by ring]
        exact ih (r + 1)
      rw [show 2 * (m + 1) + 1 + (r + 1) = (2 * m + 3 + r) + 1 by ring,
        show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by ring, A0, hA, hB,
        show m + 1 + (r + 1) = (m + r + 1) + 1 by ring, Nat.choose_succ_succ,
        show m + 1 + r = m + r + 1 by ring, show m + (r + 1) = m + r + 1 by ring]
      ring

/-- Gale's evenness condition for a subset of `range n`. -/
def GN (n : ℕ) (T : Finset ℕ) : Prop :=
  ∀ a ∈ range n, a ∉ T → ∀ b ∈ range n, b ∉ T →
    (T.filter (fun x => a < x)).card % 2 = (T.filter (fun x => b < x)).card % 2

instance GN_dec (n : ℕ) : DecidablePred (GN n) := fun T => by
  unfold GN; infer_instance

lemma GN_count (n d : ℕ) (h : d < n) :
    ((powersetCard d (range n)).filter (GN n)).card = A n d 0 + A n d 1 := by
  classical
  unfold A
  rw [← card_union_of_disjoint]
  · congr 1
    rw [← filter_or]
    apply filter_congr
    intro T hT
    rw [mem_powersetCard] at hT
    obtain ⟨a0, ha0, ha0T⟩ : ∃ a0 ∈ range n, a0 ∉ T := by
      by_contra hc
      push Not at hc
      have : range n ⊆ T := fun a ha => hc a ha
      have := card_le_card this
      simp at this
      omega
    constructor
    · intro hg
      have h2 : (T.filter (fun x => a0 < x)).card % 2 < 2 := Nat.mod_lt _ (by norm_num)
      interval_cases hv : (T.filter (fun x => a0 < x)).card % 2
      · left
        intro a ha haT
        rw [hg a ha haT a0 ha0 ha0T, hv]
      · right
        intro a ha haT
        rw [hg a ha haT a0 ha0 ha0T, hv]
    · rintro (hg | hg) a ha haT b hb hbT
      · rw [hg a ha haT, hg b hb hbT]
      · rw [hg a ha haT, hg b hb hbT]
  · rw [disjoint_filter]
    intro T hT h0 h1
    rw [mem_powersetCard] at hT
    obtain ⟨a0, ha0, ha0T⟩ : ∃ a0 ∈ range n, a0 ∉ T := by
      by_contra hc
      push Not at hc
      have : range n ⊆ T := fun a ha => hc a ha
      have := card_le_card this
      simp at this
      omega
    have := h0 a0 ha0 ha0T
    rw [h1 a0 ha0 ha0T] at this
    exact absurd this (by norm_num)

lemma GN_formula (d n : ℕ) (hd : 1 ≤ d) (hn : d + 1 ≤ n) :
    ((powersetCard d (range n)).filter (GN n)).card =
      if Even d then (n - d / 2).choose (d / 2) + (n - d / 2 - 1).choose (d / 2 - 1)
      else 2 * (n - d / 2 - 1).choose (d / 2) := by
  rw [GN_count n d (by omega)]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' d
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have e1 : A (2 * (m + 1) + 1 + r) (2 * (m + 1)) 0 = Nat.choose (m + 1 + (r + 1)) (m + 1) := by
      rw [← A_even]; congr 1; ring
    have e2 : A (2 * (m + 1) + 1 + r) (2 * (m + 1)) 1 = Nat.choose (m + (r + 1)) m := by
      rw [show 2 * (m + 1) + 1 + r = (2 * m + 1 + (r + 1)) + 1 by ring,
        show 2 * (m + 1) = (2 * m + 1) + 1 by ring, A1, A_odd]
    rw [e1, e2, if_pos (by simp)]
    have h1 : 2 * (m + 1) / 2 = m + 1 := by omega
    rw [h1]
    congr 2 <;> omega
  · have e1 : A (2 * k + 1 + 1 + r) (2 * k + 1) 0 = Nat.choose (k + (r + 1)) k := by
      rw [← A_odd]; congr 1; ring
    have e2 : A (2 * k + 1 + 1 + r) (2 * k + 1) 1 = Nat.choose (k + (r + 1)) k := by
      rw [show 2 * k + 1 + 1 + r = (2 * k + (r + 1)) + 1 by ring, A1, A_even]
    rw [e1, e2, if_neg (by rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one k)]
    have h1 : (2 * k + 1) / 2 = k := by omega
    rw [h1, show 2 * k + 1 + 1 + r - k - 1 = k + (r + 1) by omega]
    ring

section rank
variable {n : ℕ} (t : Fin n → ℝ)

noncomputable def rk (i : Fin n) : ℕ := (univ.filter (fun j => t j < t i)).card

noncomputable def NN (S : Finset (Fin n)) (j : Fin n) : ℕ := (S.filter (fun i => t j < t i)).card

def GaleR (S : Finset (Fin n)) : Prop :=
  ∀ j ∉ S, ∀ j' ∉ S, NN t S j % 2 = NN t S j' % 2

noncomputable instance GaleR_dec : DecidablePred (GaleR t) := Classical.decPred _

variable {t}

lemma rk_lt_iff (ht : Function.Injective t) (i j : Fin n) : rk t j < rk t i ↔ t j < t i := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have : rk t i ≤ rk t j := by
      apply card_le_card
      intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      linarith
    omega
  · intro h
    apply card_lt_card
    rw [ssubset_iff_of_subset]
    · refine ⟨j, by simp [h], by simp⟩
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      linarith

lemma rk_inj (ht : Function.Injective t) : Function.Injective (rk t) := by
  intro i j h
  by_contra hne
  rcases lt_or_gt_of_ne (fun e => hne (ht e)) with h1 | h1
  · have := (rk_lt_iff ht j i).mpr h1; omega
  · have := (rk_lt_iff ht i j).mpr h1; omega

lemma rk_lt (i : Fin n) : rk t i < n := by
  have : rk t i < (univ : Finset (Fin n)).card := by
    apply card_lt_card
    rw [ssubset_iff_of_subset (subset_univ _)]
    exact ⟨i, mem_univ _, by simp⟩
  simpa using this

lemma image_rk (ht : Function.Injective t) : univ.image (rk t) = range n := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (rk_lt i)
  · rw [card_image_of_injective _ (rk_inj ht)]
    simp

lemma NN_eq (ht : Function.Injective t) (S : Finset (Fin n)) (j : Fin n) :
    NN t S j = ((S.image (rk t)).filter (fun x => rk t j < x)).card := by
  unfold NN
  rw [filter_image, card_image_of_injective _ (rk_inj ht)]
  congr 1
  apply filter_congr
  intro i _
  exact (rk_lt_iff ht i j).symm

lemma count_transport (ht : Function.Injective t) (d : ℕ) :
    (univ.filter (fun S : Finset (Fin n) => S.card = d ∧ GaleR t S)).card =
      ((powersetCard d (range n)).filter (GN n)).card := by
  classical
  have hsurj : ∀ a ∈ range n, ∃ j, rk t j = a := by
    intro a ha
    rw [← image_rk ht] at ha
    obtain ⟨j, _, hj⟩ := mem_image.mp ha
    exact ⟨j, hj⟩
  apply card_bij (fun S _ => S.image (rk t))
  · intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS
    rw [mem_filter, mem_powersetCard]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (rk_lt i)
    · rw [card_image_of_injective _ (rk_inj ht), hS.1]
    · intro a ha haT b hb hbT
      obtain ⟨j, rfl⟩ := hsurj a ha
      obtain ⟨j', rfl⟩ := hsurj b hb
      have hj : j ∉ S := fun h => haT (mem_image_of_mem _ h)
      have hj' : j' ∉ S := fun h => hbT (mem_image_of_mem _ h)
      have := hS.2 j hj j' hj'
      rwa [NN_eq ht, NN_eq ht] at this
  · intro S _ S' _ h
    exact image_injective (rk_inj ht) h
  · intro T hT
    rw [mem_filter, mem_powersetCard] at hT
    have himg : (univ.filter (fun i => rk t i ∈ T)).image (rk t) = T := by
      ext a
      simp only [mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro ha
        obtain ⟨j, hj⟩ := hsurj a (hT.1.1 ha)
        exact ⟨j, hj ▸ ha, hj⟩
    refine ⟨univ.filter (fun i => rk t i ∈ T), ?_, himg⟩
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · have := card_image_of_injective (univ.filter (fun i => rk t i ∈ T)) (rk_inj ht)
      rw [himg] at this
      omega
    · intro j hj j' hj'
      rw [NN_eq ht, NN_eq ht, himg]
      have h1 : rk t j ∉ T := by simpa using hj
      have h2 : rk t j' ∉ T := by simpa using hj'
      exact hT.2 _ (mem_range.mpr (rk_lt j)) h1 _ (mem_range.mpr (rk_lt j')) h2

end rank

end OMA.X_mo_475234

namespace OMA.X_mo_475234
open Finset Polynomial OMA.S_mo_475234

section sign
variable {n : ℕ} {t : Fin n → ℝ}

lemma sign_prod (ht : Function.Injective t) (S : Finset (Fin n)) (j : Fin n) (hj : j ∉ S) :
    0 < (-1 : ℝ) ^ (NN t S j) * ∏ i ∈ S, (t j - t i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [NN]
  | insert a S ha ih =>
    have hja : j ≠ a := fun h => hj (h ▸ mem_insert_self _ _)
    have hjS : j ∉ S := fun h => hj (mem_insert_of_mem h)
    have ih := ih hjS
    rw [prod_insert ha]
    have hN : NN t (insert a S) j = if t j < t a then NN t S j + 1 else NN t S j := by
      unfold NN
      rw [filter_insert]
      split_ifs with h
      · rw [card_insert_of_notMem (by simp [ha])]
      · rfl
    rw [hN]
    split_ifs with h
    · rw [pow_succ]
      have : 0 < t a - t j := by linarith
      nlinarith
    · have h2 : t a < t j := lt_of_le_of_ne (not_lt.mp h) (fun e => hja (ht e).symm)
      have : 0 < t j - t a := by linarith
      nlinarith

lemma galeR_iff (ht : Function.Injective t) (S : Finset (Fin n)) :
    GaleR t S ↔ ∀ j ∉ S, ∀ j' ∉ S, 0 < (∏ i ∈ S, (t j - t i)) * ∏ i ∈ S, (t j' - t i) := by
  constructor
  · intro h j hj j' hj'
    have h1 := sign_prod ht S j hj
    have h2 := sign_prod ht S j' hj'
    have hp := h j hj j' hj'
    have he : Even (NN t S j + NN t S j') := by
      rw [Nat.even_add, Nat.even_iff, Nat.even_iff]; omega
    have hm := mul_pos h1 h2
    have : (-1 : ℝ) ^ NN t S j * (-1) ^ NN t S j' = 1 := by
      rw [← pow_add]; exact he.neg_one_pow
    nlinarith
  · intro h j hj j' hj'
    by_contra hne
    have h1 := sign_prod ht S j hj
    have h2 := sign_prod ht S j' hj'
    have hp := h j hj j' hj'
    have he : Odd (NN t S j + NN t S j') := by
      rw [Nat.odd_add, Nat.odd_iff, Nat.even_iff]; omega
    have hm := mul_pos h1 h2
    have : (-1 : ℝ) ^ NN t S j * (-1) ^ NN t S j' = -1 := by
      rw [← pow_add]; exact he.neg_one_pow
    nlinarith

end sign

section geo
variable {d n : ℕ}

lemma face (v : Fin n → (Fin d → ℝ)) (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) (h : ∀ i, ℓ (v i) ≤ c) :
    convexHull ℝ (Set.range v) ∩ {x | ℓ x = c} = convexHull ℝ (v '' {i | ℓ (v i) = c}) := by
  classical
  apply Set.Subset.antisymm
  · rintro x ⟨hx, hxc⟩
    rw [convexHull_range_eq_exists_affineCombination] at hx
    obtain ⟨s, w, hw0, hw1, rfl⟩ := hx
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1] at hxc ⊢
    change ℓ (∑ i ∈ s, w i • v i) = c at hxc
    simp only [map_sum, map_smul, smul_eq_mul] at hxc
    have hz : ∀ i ∈ s, w i * (c - ℓ (v i)) = 0 := by
      have hsum : ∑ i ∈ s, w i * (c - ℓ (v i)) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul, hxc]
        ring
      exact (Finset.sum_eq_zero_iff_of_nonneg
        (fun i hi => mul_nonneg (hw0 i hi) (sub_nonneg.mpr (h i)))).mp hsum
    have key : ∀ i ∈ s, w i ≠ 0 → ℓ (v i) = c := by
      intro i hi hwi
      have := hz i hi
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hwi
      · linarith
    have hx' : ∑ i ∈ s.filter (fun i => ℓ (v i) = c), w i • v i = ∑ i ∈ s, w i • v i := by
      apply Finset.sum_filter_of_ne
      intro i hi hne
      exact key i hi (fun h0 => hne (by simp [h0]))
    have hw1' : ∑ i ∈ s.filter (fun i => ℓ (v i) = c), w i = 1 := by
      rw [← hw1]
      apply Finset.sum_filter_of_ne
      intro i hi hne
      exact key i hi hne
    rw [← hx']
    have hzz : ∀ i ∈ s.filter (fun i => ℓ (v i) = c), v i ∈ v '' {i | ℓ (v i) = c} :=
      fun i hi => ⟨i, (mem_filter.mp hi).2, rfl⟩
    have := (s.filter (fun i => ℓ (v i) = c)).centerMass_mem_convexHull (R := ℝ)
      (fun i hi => hw0 i (mem_filter.mp hi).1) (by rw [hw1']; norm_num) hzz
    rwa [Finset.centerMass, hw1', inv_one, one_smul] at this
  · intro x hx
    refine ⟨convexHull_mono (by rintro _ ⟨i, _, rfl⟩; exact ⟨i, rfl⟩) hx, ?_⟩
    exact convexHull_min (by rintro _ ⟨i, hi, rfl⟩; exact hi) (convex_hyperplane ℓ.isLinear c) hx

/-- The polynomial `s ↦ ℓ (γ s) - c`. -/
noncomputable def Rp (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) : ℝ[X] :=
  ∑ k : Fin d, C (ℓ (fun j => if k = j then 1 else 0)) * X ^ (k.val + 1) - C c

lemma Rp_eval (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (c s : ℝ) :
    (Rp ℓ c).eval s = ℓ (momentCurve d s) - c := by
  unfold Rp
  simp only [eval_sub, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  rw [LinearMap.pi_apply_eq_sum_univ ℓ (momentCurve d s)]
  simp [momentCurve, mul_comm]

lemma Rp_natDegree (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) : (Rp ℓ c).natDegree ≤ d := by
  unfold Rp
  refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
  apply natDegree_sum_le_of_forall_le
  intro k _
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

lemma Rp_coeff (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) (k : Fin d) :
    (Rp ℓ c).coeff (k.val + 1) = ℓ (fun j => if k = j then 1 else 0) := by
  unfold Rp
  rw [coeff_sub, finsetSum_coeff, coeff_C, if_neg (by omega), sub_zero]
  simp only [coeff_C_mul_X_pow, add_left_inj]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    rw [if_neg]
    intro h
    exact hb (Fin.ext h.symm)
  · simp

lemma Rp_ne_zero (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) (c : ℝ) : Rp ℓ c ≠ 0 := by
  intro h
  apply hℓ
  apply LinearMap.ext
  intro x
  rw [LinearMap.pi_apply_eq_sum_univ ℓ, LinearMap.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  rw [← Rp_coeff ℓ c k, h, coeff_zero, smul_zero]

end geo

section geo2
variable {d n : ℕ} {t : Fin n → ℝ}

noncomputable def Qp (t : Fin n → ℝ) (S : Finset (Fin n)) : ℝ[X] := ∏ i ∈ S, (X - C (t i))

lemma Qp_eval (S : Finset (Fin n)) (s : ℝ) : (Qp t S).eval s = ∏ i ∈ S, (s - t i) := by
  simp [Qp, eval_prod]

lemma Qp_monic (S : Finset (Fin n)) : (Qp t S).Monic :=
  monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C (t i))

lemma Qp_natDegree (S : Finset (Fin n)) : (Qp t S).natDegree = S.card := by
  simp [Qp]

lemma facet_gale (ht : Function.Injective t) (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) (c : ℝ)
    (hle : ∀ i, ℓ (momentCurve d (t i)) ≤ c) :
    (univ.filter (fun i => ℓ (momentCurve d (t i)) = c)).card ≤ d ∧
      ((univ.filter (fun i => ℓ (momentCurve d (t i)) = c)).card = d →
        GaleR t (univ.filter (fun i => ℓ (momentCurve d (t i)) = c))) := by
  set S := univ.filter (fun i => ℓ (momentCurve d (t i)) = c) with hSdef
  have hR := Rp_ne_zero ℓ hℓ c
  have hnd : (S.val.map t).Nodup := S.nodup.map ht
  have hle_roots : S.val.map t ≤ (Rp ℓ c).roots := by
    rw [Multiset.le_iff_subset hnd]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hx
    rw [mem_roots hR, IsRoot, Rp_eval]
    have : i ∈ S := hi
    rw [hSdef, mem_filter] at this
    linarith [this.2]
  have hcard : S.card ≤ d := by
    have h1 := Multiset.card_le_card hle_roots
    have h2 := card_roots' (Rp ℓ c)
    have h3 := Rp_natDegree ℓ c
    simp only [Multiset.card_map, card_val] at h1
    omega
  refine ⟨hcard, fun hSd => ?_⟩
  have hdvd : Qp t S ∣ Rp ℓ c := by
    have := (Multiset.prod_X_sub_C_dvd_iff_le_roots hR _).mpr hle_roots
    rw [Multiset.map_map] at this
    exact this
  obtain ⟨U, hU⟩ := hdvd
  have hU0 : U ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hU
    exact hR hU
  have hdeg : (Rp ℓ c).natDegree = S.card + U.natDegree := by
    rw [hU, natDegree_mul (Qp_monic S).ne_zero hU0, Qp_natDegree]
  have hU' : U = C (U.coeff 0) :=
    eq_C_of_natDegree_eq_zero (by have := Rp_natDegree ℓ c; omega)
  have hu : U.coeff 0 ≠ 0 := by
    intro h
    apply hU0
    rw [hU', h, C_0]
  have hneg : ∀ j ∉ S, (∏ i ∈ S, (t j - t i)) * U.coeff 0 < 0 := by
    intro j hj
    have h1 : (Rp ℓ c).eval (t j) < 0 := by
      rw [Rp_eval]
      have : ℓ (momentCurve d (t j)) ≠ c := by
        intro h
        exact hj (by rw [hSdef, mem_filter]; exact ⟨mem_univ _, h⟩)
      exact sub_neg.mpr (lt_of_le_of_ne (hle j) this)
    rw [hU, hU', eval_mul, eval_C, Qp_eval] at h1
    exact h1
  rw [galeR_iff ht]
  intro j hj j' hj'
  have h1 := hneg j hj
  have h2 := hneg j' hj'
  have h3 := mul_pos_of_neg_of_neg h1 h2
  have h4 : 0 < U.coeff 0 * U.coeff 0 := mul_self_pos.mpr hu
  nlinarith

/-- The linear functional with coefficients from a polynomial. -/
noncomputable def ellQ (d : ℕ) (Q : ℝ[X]) (σ : ℝ) : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
  σ • ∑ k : Fin d, Q.coeff (k.val + 1) • LinearMap.proj k

lemma ellQ_apply (Q : ℝ[X]) (σ : ℝ) (x : Fin d → ℝ) :
    ellQ d Q σ x = σ * ∑ k : Fin d, Q.coeff (k.val + 1) * x k := by
  simp [ellQ]

lemma ellQ_curve (Q : ℝ[X]) (σ : ℝ) (hQ : Q.natDegree ≤ d) (s : ℝ) :
    ellQ d Q σ (momentCurve d s) = σ * (Q.eval s - Q.coeff 0) := by
  rw [ellQ_apply, eval_eq_sum_range' (show Q.natDegree < d + 1 by omega), Finset.sum_range_succ']
  simp only [momentCurve, pow_zero, mul_one, add_sub_cancel_right]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun k => Q.coeff (k + 1) * s ^ (k + 1)) d

lemma gale_data (ht : Function.Injective t) (hd : 1 ≤ d) (S : Finset (Fin n)) (hS : S.card = d)
    (hn : d < n) (hg : GaleR t S) :
    ∃ (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (c : ℝ), ℓ ≠ 0 ∧ (∀ i, ℓ (momentCurve d (t i)) ≤ c) ∧
      {i | ℓ (momentCurve d (t i)) = c} = (S : Set (Fin n)) := by
  obtain ⟨j0, hj0⟩ : ∃ j0, j0 ∉ S := by
    by_contra hc
    push Not at hc
    have : S = univ := eq_univ_of_forall hc
    rw [this, card_univ, Fintype.card_fin] at hS
    omega
  set Q := Qp t S with hQdef
  have hQd : Q.natDegree = d := by rw [hQdef, Qp_natDegree, hS]
  have hnz : ∀ j ∉ S, Q.eval (t j) ≠ 0 := by
    intro j hj
    rw [hQdef, Qp_eval]
    apply prod_ne_zero_iff.mpr
    intro i hi h
    apply hj
    rw [ht (sub_eq_zero.mp h)]
    exact hi
  have hzero : ∀ i ∈ S, Q.eval (t i) = 0 := by
    intro i hi
    rw [hQdef, Qp_eval]
    exact prod_eq_zero hi (sub_self _)
  set σ : ℝ := if 0 < Q.eval (t j0) then -1 else 1 with hσ
  have hσ2 : σ * σ = 1 := by rw [hσ]; split_ifs <;> norm_num
  have hσ0 : σ * Q.eval (t j0) < 0 := by
    rw [hσ]
    split_ifs with h
    · linarith
    · have := hnz j0 hj0
      have : Q.eval (t j0) < 0 := lt_of_le_of_ne (not_lt.mp h) this
      linarith
  have hgale := (galeR_iff ht S).mp hg
  have hneg : ∀ j ∉ S, σ * Q.eval (t j) < 0 := by
    intro j hj
    have h1 := hgale j hj j0 hj0
    rw [← Qp_eval, ← Qp_eval, ← hQdef] at h1
    nlinarith
  refine ⟨ellQ d Q σ, -(σ * Q.coeff 0), ?_, ?_, ?_⟩
  · intro h
    have h1 := LinearMap.congr_fun h (Pi.single ⟨d - 1, by omega⟩ 1)
    rw [ellQ_apply, LinearMap.zero_apply] at h1
    rw [Finset.sum_eq_single ⟨d - 1, by omega⟩] at h1
    · simp only [Pi.single_eq_same, mul_one] at h1
      have hc : Q.coeff (d - 1 + 1) = 1 := by
        rw [show d - 1 + 1 = d by omega, ← hQd]
        exact (Qp_monic S).coeff_natDegree
      rw [hc] at h1
      have : σ = 0 := by linarith
      rw [this] at hσ2
      norm_num at hσ2
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, mul_zero]
    · simp
  · intro i
    rw [ellQ_curve Q σ hQd.le]
    by_cases hi : i ∈ S
    · rw [hzero i hi]; linarith
    · have := hneg i hi; linarith
  · ext i
    simp only [Set.mem_setOf_eq, mem_coe]
    rw [ellQ_curve Q σ hQd.le]
    constructor
    · intro h
      by_contra hi
      have := hneg i hi
      linarith
    · intro hi
      rw [hzero i hi]
      ring

lemma moment_sum {ι : Type*} (u : Finset ι) (w : ι → ℝ) (τ : ι → ℝ) (hw : ∑ i ∈ u, w i = 0)
    (hv : ∑ i ∈ u, w i • momentCurve d (τ i) = 0) (p : ℝ[X]) (hp : p.natDegree ≤ d) :
    ∑ i ∈ u, w i * p.eval (τ i) = 0 := by
  simp_rw [eval_eq_sum_range' (show p.natDegree < d + 1 by omega), Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k hk
  rw [mem_range] at hk
  have : ∑ i ∈ u, w i * τ i ^ k = 0 := by
    rcases k with _ | k
    · simpa using hw
    · have := congrFun hv ⟨k, by omega⟩
      simpa [Finset.sum_apply, momentCurve] using this
  calc ∑ i ∈ u, w i * (p.coeff k * τ i ^ k) = p.coeff k * ∑ i ∈ u, w i * τ i ^ k := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    _ = 0 := by rw [this, mul_zero]

lemma affInd (ht : Function.Injective t) (S : Finset (Fin n)) (hS : S.card ≤ d + 1) :
    AffineIndependent ℝ (fun i : S => momentCurve d (t i)) := by
  classical
  rw [affineIndependent_iff_of_fintype]
  intro w hw hv i0
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at hv
  have hp : (∏ i ∈ (univ : Finset S).erase i0, (X - C (t i))).natDegree ≤ d := by
    rw [natDegree_finsetProd_X_sub_C_eq_card, card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_coe]
    omega
  have := moment_sum univ w (fun i : S => t i) hw hv _ hp
  rw [Finset.sum_eq_single i0] at this
  · have hne : (∏ i ∈ (univ : Finset S).erase i0, (X - C (t i))).eval (t i0) ≠ 0 := by
      rw [eval_prod]
      apply prod_ne_zero_iff.mpr
      intro i hi h
      simp only [eval_sub, eval_X, eval_C] at h
      exact (mem_erase.mp hi).1 (Subtype.ext (ht (sub_eq_zero.mp h)).symm)
    exact (mul_eq_zero.mp this).resolve_right hne
  · intro b _ hb
    rw [eval_prod, prod_eq_zero (mem_erase.mpr ⟨hb, mem_univ _⟩) (by simp), mul_zero]
  · simp

end geo2

end OMA.X_mo_475234

namespace OMA.X_mo_475234
open Finset OMA.S_mo_475234

lemma facets_eq {d n : ℕ} {t : Fin n → ℝ} (ht : Function.Injective t) (hd : 1 ≤ d)
    (hn : d + 1 ≤ n) :
    {F : Set (Fin d → ℝ) | IsFacet d (cyclicPolytope d n t) F} =
      (fun S : Finset (Fin n) =>
        convexHull ℝ ((fun i => momentCurve d (t i)) '' (S : Set (Fin n)))) ''
        {S | S.card = d ∧ GaleR t S} := by
  ext F
  constructor
  · rintro ⟨⟨ℓ, c, hℓ, hP, hF⟩, hne, hrank⟩
    have hle : ∀ i, ℓ (momentCurve d (t i)) ≤ c := fun i =>
      hP _ (subset_convexHull ℝ _ ⟨i, rfl⟩)
    set S := univ.filter (fun i => ℓ (momentCurve d (t i)) = c) with hSdef
    have hFS : F = convexHull ℝ ((fun i => momentCurve d (t i)) '' (S : Set (Fin n))) := by
      rw [hF]
      unfold cyclicPolytope
      rw [face (fun i => momentCurve d (t i)) ℓ c hle, hSdef, coe_filter]
      simp
    obtain ⟨hcard, hgale⟩ := facet_gale ht ℓ hℓ c hle
    have hge : d ≤ S.card := by
      rw [hFS] at hne hrank
      have hSne : S.Nonempty := by
        rw [convexHull_nonempty_iff] at hne
        obtain ⟨x, i, hi, rfl⟩ := hne
        exact ⟨i, hi⟩
      obtain ⟨m, hm⟩ : ∃ m, S.card = m + 1 := ⟨S.card - 1, by have := hSne.card_pos; omega⟩
      have h1 := finrank_vectorSpan_image_finset_le ℝ (fun i => momentCurve d (t i)) S hm
      rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan] at hrank
      rw [coe_image] at h1
      omega
    exact ⟨S, ⟨le_antisymm hcard hge, hgale (le_antisymm hcard hge)⟩, hFS.symm⟩
  · rintro ⟨S, ⟨hS, hg⟩, rfl⟩
    obtain ⟨ℓ, c, hℓ, hle, hset⟩ := gale_data ht hd S hS (by omega) hg
    refine ⟨⟨ℓ, c, hℓ, ?_, ?_⟩, ?_, ?_⟩
    · intro x hx
      exact convexHull_min (by rintro _ ⟨i, rfl⟩; exact hle i)
        (convex_halfSpace_le ℓ.isLinear c) hx
    · unfold cyclicPolytope
      rw [face (fun i => momentCurve d (t i)) ℓ c hle, hset]
    · obtain ⟨i, hi⟩ : S.Nonempty := by rw [← card_pos]; omega
      exact ⟨_, subset_convexHull ℝ _ ⟨i, hi, rfl⟩⟩
    · rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan,
        Set.image_eq_range]
      exact (affInd ht S (by omega)).finrank_vectorSpan (by simp [hS]; omega)

lemma injOn_hull {d n : ℕ} {t : Fin n → ℝ} (ht : Function.Injective t) (hd : 1 ≤ d)
    (hn : d + 1 ≤ n) :
    Set.InjOn (fun S : Finset (Fin n) =>
        convexHull ℝ ((fun i => momentCurve d (t i)) '' (S : Set (Fin n))))
      {S | S.card = d ∧ GaleR t S} := by
  have key : ∀ S ∈ {S : Finset (Fin n) | S.card = d ∧ GaleR t S}, ∀ i,
      momentCurve d (t i) ∈ convexHull ℝ ((fun i => momentCurve d (t i)) '' (S : Set (Fin n)))
        ↔ i ∈ S := by
    rintro S ⟨hS, hg⟩ i
    obtain ⟨ℓ, c, hℓ, hle, hset⟩ := gale_data ht hd S hS (by omega) hg
    constructor
    · intro h
      have hsub : convexHull ℝ ((fun i => momentCurve d (t i)) '' (S : Set (Fin n))) ⊆
          {x | ℓ x = c} := by
        apply convexHull_min _ (convex_hyperplane ℓ.isLinear c)
        rintro _ ⟨k, hk, rfl⟩
        have : k ∈ {i | ℓ (momentCurve d (t i)) = c} := by rw [hset]; exact hk
        exact this
      have h2 : i ∈ {i | ℓ (momentCurve d (t i)) = c} := hsub h
      rw [hset] at h2
      exact h2
    · intro h
      exact subset_convexHull ℝ _ ⟨i, h, rfl⟩
  intro S hS S' hS' h
  ext i
  rw [← key S hS i, ← key S' hS' i]
  simp only at h
  rw [h]

end OMA.X_mo_475234

theorem OMA.solution : type_of% @OMA.S_mo_475234.main := by
  intro d n t hd hn ht
  rw [OMA.X_mo_475234.facets_eq ht hd hn,
    Set.ncard_image_of_injOn (OMA.X_mo_475234.injOn_hull ht hd hn)]
  have : {S : Finset (Fin n) | S.card = d ∧ OMA.X_mo_475234.GaleR t S} =
      ↑(Finset.univ.filter (fun S : Finset (Fin n) => S.card = d ∧ OMA.X_mo_475234.GaleR t S)) := by
    ext
    simp
  rw [this, Set.ncard_coe_finset, OMA.X_mo_475234.count_transport ht,
    OMA.X_mo_475234.GN_formula d n hd hn]

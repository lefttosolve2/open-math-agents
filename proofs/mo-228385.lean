import OMAStatements.S_mo_228385
import Mathlib

namespace OMA.P_mo_228385
open OMA.S_mo_228385 Finset

lemma sum_cons {m n : ℕ} {β : Type*} [AddCommMonoid β] (f : (Fin (n+1) → Fin m) → β) :
    ∑ w, f w = ∑ x, ∑ w' : Fin n → Fin m, f (Fin.cons x w') := by
  rw [← (Fin.consEquiv fun _ => Fin m).sum_comp, Fintype.sum_prod_type]
  rfl

lemma weight_cons {m n : ℕ} (P : Fin m → Fin m → ℝ) (p : Fin m → ℝ) (x : Fin m)
    (w' : Fin n → Fin m) :
    weight P (n+1) p (Fin.cons x w') = p x * weight P n (P x) w' := by
  simp [weight, Fin.tail_cons]

lemma weight_nonneg {m : ℕ} (P : Fin m → Fin m → ℝ) (hP : ∀ x y, 0 ≤ P x y) :
    ∀ (n : ℕ) (p : Fin m → ℝ), (∀ x, 0 ≤ p x) → ∀ w, 0 ≤ weight P n p w := by
  intro n
  induction n with
  | zero => intro p _ w; simp [weight]
  | succ n ih =>
    intro p hp w
    simp only [weight]
    exact mul_nonneg (hp _) (ih _ (hP _) _)

lemma weight_sum {m : ℕ} (P : Fin m → Fin m → ℝ) (hP1 : ∀ x, ∑ y, P x y = 1) :
    ∀ (n : ℕ) (p : Fin m → ℝ), ∑ x, p x = 1 → ∑ w, weight P n p w = 1 := by
  intro n
  induction n with
  | zero => intro p _; simp [weight]
  | succ n ih =>
    intro p hp
    rw [sum_cons]
    simp only [weight_cons, ← Finset.mul_sum]
    simp [ih _ (hP1 _), hp]

lemma visits_cons {m n : ℕ} (C : Fin m → Bool) (x : Fin m) (w' : Fin n → Fin m) :
    visits C (Fin.cons x w' : Fin (n+1) → Fin m) = (if C x then 1 else 0) + visits C w' := by
  unfold visits
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

lemma threshold_eq {m : ℕ} (P : Fin m → Fin m → ℝ) (C : Fin m → Bool) :
    ∀ (n : ℕ) (p : Fin m → ℝ) (B : Fin n → Fin m → Bool) (r : ℕ),
      threshold P C n p B r =
        ∑ w, if (∀ s, B s (w s) = true) ∧ r ≤ visits C w then weight P n p w else 0 := by
  intro n
  induction n with
  | zero =>
    intro p B r
    simp [threshold, visits, weight]
  | succ n ih =>
    intro p B r
    rw [sum_cons]
    simp only [threshold, ih, weight_cons, visits_cons, Fin.forall_fin_succ, Fin.cons_zero,
      Fin.cons_succ]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hB : B 0 x = true
    · simp only [hB, if_true, true_and, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w' _
      have : (r - (if C x = true then 1 else 0) ≤ visits C w') ↔
          (r ≤ (if C x = true then 1 else 0) + visits C w') := by omega
      generalize (if C x = true then 1 else 0) = c at this ⊢
      rw [mul_ite, mul_zero]
      split_ifs with h2 h3 h3
      · rfl
      · exact absurd ⟨h2.1, this.mp h2.2⟩ h3
      · exact absurd ⟨h3.1, this.mpr h3.2⟩ h2
      · simp
    · simp only [hB, if_false, false_and, Bool.false_eq_true]
      simp

/-- counting lemma for down-closed predicates -/
lemma kth_iff {m n : ℕ} (D : Fin m → Prop) [DecidablePred D]
    (hD : ∀ x y, y ≤ x → D x → D y) (w : Fin n → Fin m) (j : Fin n) :
    D (kth w j) ↔ j.val + 1 ≤ (univ.filter fun t => D (w t)).card := by
  set σ := Tuple.sort w
  have hmono : Monotone (w ∘ σ) := Tuple.monotone_sort w
  have hcard : (univ.filter fun t => D (w t)).card = (univ.filter fun s => D (w (σ s))).card := by
    rw [Finset.card_filter, Finset.card_filter]
    exact (Equiv.sum_comp σ (fun t => if D (w t) then 1 else 0)).symm
  rw [hcard]
  have hk : kth w j = w (σ j) := rfl
  rw [hk]
  constructor
  · intro hj
    have hsub : Finset.Iic j ⊆ univ.filter fun s => D (w (σ s)) := by
      intro s hs
      simp only [Finset.mem_Iic] at hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hD _ _ (hmono hs) hj
    have := Finset.card_le_card hsub
    simpa [Fin.card_Iic] using this
  · intro hc
    by_contra hj
    have hsub : (univ.filter fun s => D (w (σ s))) ⊆ Finset.Iio j := by
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      simp only [Finset.mem_Iio]
      by_contra hjs
      push_neg at hjs
      exact hj (hD _ _ (hmono hjs) hs)
    have := Finset.card_le_card hsub
    simp [Fin.card_Iio] at this
    omega

lemma visits_eq {m n : ℕ} (D : Fin m → Prop) [DecidablePred D] (w : Fin n → Fin m) :
    visits (fun x => decide (D x)) w = (univ.filter fun t => D (w t)).card := by
  unfold visits
  rw [Finset.card_filter]
  simp only [decide_eq_true_eq]

lemma rank_eq {m n : ℕ} (p : Fin m → ℝ) (P : Fin m → Fin m → ℝ)
    (B : Fin n → Fin m → Bool) (j : Fin n) (i : Fin m) :
    rankMass p P B j i =
      ∑ w, if (∀ s, B s (w s) = true) ∧ kth w j = i then weight P n p w else 0 := by
  unfold rankMass
  rw [threshold_eq, threshold_eq, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro w _
  rw [visits_eq (fun x => x ≤ i), visits_eq (fun x => x < i)]
  have h1 := kth_iff (fun x => x ≤ i) (fun x y hyx hx => le_trans hyx hx) w j
  have h2 := kth_iff (fun x => x < i) (fun x y hyx hx => lt_of_le_of_lt hyx hx) w j
  have h3 : kth w j = i ↔ kth w j ≤ i ∧ ¬ kth w j < i := by
    constructor
    · rintro h; rw [h]; exact ⟨le_refl _, lt_irrefl _⟩
    · rintro ⟨a, b⟩; exact le_antisymm a (not_lt.mp b)
  by_cases hB : ∀ s, B s (w s) = true
  · by_cases ha : kth w j ≤ i <;> by_cases hb : kth w j < i
    · have := h3.not.mpr (fun h => h.2 hb)
      simp [hB, h1.mp ha, h2.mp hb, this]
    · have := h3.mpr ⟨ha, hb⟩
      simp [hB, h1.mp ha, mt h2.mpr hb, this]
    · exact absurd (le_of_lt hb) ha
    · have := h3.not.mpr (fun h => ha h.1)
      simp [hB, mt h1.mpr ha, mt h2.mpr hb, this]
  · simp [hB]

end OMA.P_mo_228385

open OMA.S_mo_228385 OMA.P_mo_228385 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_228385.main := by
  intro m n p P hp hp1 hP hP1 j t
  refine ⟨weight_nonneg P hP n p hp, weight_sum P hP1 n p hp1, ?_, ?_⟩
  · intro i
    rw [rank_eq]
    unfold pathProb
    apply Finset.sum_congr rfl
    intro w _
    simp
  · simp only [rank_eq]
    rw [Finset.sum_comm]
    unfold pathProb
    apply Finset.sum_congr rfl
    intro w _
    have : ∀ i : Fin m, ((∀ s, atState t i s (w s) = true) ∧ kth w j = i) ↔
        (w t = i ∧ kth w j = i) := by
      intro i
      simp only [atState, decide_eq_true_eq]
      constructor
      · rintro ⟨h, h2⟩
        refine ⟨?_, h2⟩
        rcases h t with h1 | h1
        · exact absurd rfl h1
        · exact h1
      · rintro ⟨h1, h2⟩
        refine ⟨fun s => ?_, h2⟩
        by_cases hs : s = t
        · right; rw [hs]; exact h1
        · left; exact hs
    simp only [this]
    by_cases hw : w t = kth w j
    · rw [if_pos hw, Finset.sum_eq_single (w t)]
      · simp [hw]
      · intro b _ hb
        rw [if_neg]
        rintro ⟨h1, -⟩
        exact hb h1.symm
      · simp
    · rw [if_neg hw]
      symm
      apply Finset.sum_eq_zero
      intro i _
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact hw (h1.trans h2.symm)

import OMAStatements.S_mo_228385
import Mathlib

namespace OMA.S_mo_228385
open Finset

lemma aux_sum_cons {m n : ℕ} (F : (Fin (n+1) → Fin m) → ℝ) :
    ∑ w, F w = ∑ x : Fin m, ∑ v : Fin n → Fin m, F (Fin.cons x v) := by
  rw [← Fintype.sum_prod_type' (f := fun (x : Fin m) (v : Fin n → Fin m) => F (Fin.cons x v))]
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => Fin m))
    (fun q => F (Fin.cons q.1 q.2)) F (fun q => rfl)).symm

lemma aux_weight_cons {m n : ℕ} (P : Fin m → Fin m → ℝ) (p : Fin m → ℝ) (x : Fin m)
    (v : Fin n → Fin m) :
    weight P (n+1) p (Fin.cons x v) = p x * weight P n (P x) v := by
  simp [weight]

lemma aux_visits_cons {m n : ℕ} (C : Fin m → Bool) (x : Fin m) (v : Fin n → Fin m) :
    visits C (Fin.cons x v : Fin (n+1) → Fin m) = (if C x then 1 else 0) + visits C v := by
  unfold visits
  rw [Fin.sum_univ_succ]
  simp

lemma aux_weight_nonneg {m : ℕ} (P : Fin m → Fin m → ℝ) (hP : ∀ x y, 0 ≤ P x y) :
    ∀ (n : ℕ) (p : Fin m → ℝ), (∀ x, 0 ≤ p x) → ∀ w : Fin n → Fin m, 0 ≤ weight P n p w
  | 0, _, _, _ => by simp [weight]
  | n+1, p, hp, w => by
      simp only [weight]
      exact mul_nonneg (hp _) (aux_weight_nonneg P hP n _ (hP _) _)

lemma aux_weight_sum {m : ℕ} (P : Fin m → Fin m → ℝ) (hP1 : ∀ x, ∑ y, P x y = 1) :
    ∀ (n : ℕ) (p : Fin m → ℝ), ∑ x, p x = 1 → ∑ w : Fin n → Fin m, weight P n p w = 1
  | 0, _, _ => by simp [weight]
  | n+1, p, hp => by
      rw [aux_sum_cons]
      simp only [aux_weight_cons]
      simp_rw [← Finset.mul_sum, aux_weight_sum P hP1 n _ (hP1 _)]
      simpa using hp

lemma aux_threshold_eq {m : ℕ} (P : Fin m → Fin m → ℝ) (C : Fin m → Bool) :
    ∀ (n : ℕ) (p : Fin m → ℝ) (B : Fin n → Fin m → Bool) (r : ℕ),
      threshold P C n p B r =
        ∑ w : Fin n → Fin m,
          if (∀ s, B s (w s) = true) ∧ r ≤ visits C w then weight P n p w else 0
  | 0, p, B, r => by
      simp [threshold, visits, weight]
  | n+1, p, B, r => by
      rw [aux_sum_cons]
      simp only [threshold]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hB : B 0 x = true
      · rw [if_pos hB, aux_threshold_eq P C n, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [aux_weight_cons, aux_visits_cons]
        have h1 : (∀ s : Fin (n+1), B s ((Fin.cons x v : Fin (n+1) → Fin m) s) = true) ↔
            (∀ s : Fin n, Fin.tail B s (v s) = true) := by
          rw [Fin.forall_fin_succ]
          simp [hB, Fin.tail]
        have h2 : (r - (if C x = true then 1 else 0) ≤ visits C v) ↔
            (r ≤ (if C x = true then 1 else 0) + visits C v) := by
          omega
        by_cases hc : (∀ s : Fin n, Fin.tail B s (v s) = true) ∧
            r - (if C x = true then 1 else 0) ≤ visits C v
        · rw [if_pos hc, if_pos ⟨h1.mpr hc.1, h2.mp hc.2⟩]
        · rw [if_neg hc, if_neg (fun h => hc ⟨h1.mp h.1, h2.mpr h.2⟩), mul_zero]
      · rw [if_neg hB]
        symm
        apply Finset.sum_eq_zero
        intro v _
        rw [if_neg]
        intro h
        exact hB (by simpa using h.1 0)

lemma aux_mono_count {m n : ℕ} (f : Fin n → Fin m) (hf : Monotone f) (C : Fin m → Bool)
    (hC : ∀ x y, x ≤ y → C y = true → C x = true) (j : Fin n) :
    j.val + 1 ≤ (∑ s, if C (f s) = true then 1 else 0) ↔ C (f j) = true := by
  have hcard : (∑ s, if C (f s) = true then 1 else 0) =
      (univ.filter fun s => C (f s) = true).card := by
    rw [Finset.card_filter]
  rw [hcard]
  constructor
  · intro h
    by_contra hj
    have hsub : (univ.filter fun s => C (f s) = true) ⊆ Finset.Iio j := by
      intro s hs
      rw [Finset.mem_filter] at hs
      rw [Finset.mem_Iio]
      by_contra hsj
      exact hj (hC _ _ (hf (not_lt.mp hsj)) hs.2)
    have h3 := Finset.card_le_card hsub
    rw [Fin.card_Iio] at h3
    omega
  · intro h
    have hsub : Finset.Iic j ⊆ (univ.filter fun s => C (f s) = true) := by
      intro s hs
      rw [Finset.mem_Iic] at hs
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hC _ _ (hf hs) h⟩
    have h3 := Finset.card_le_card hsub
    rw [Fin.card_Iic] at h3
    omega

lemma aux_visits_perm {m n : ℕ} (C : Fin m → Bool) (w : Fin n → Fin m)
    (σ : Equiv.Perm (Fin n)) :
    visits C w = ∑ s, if C (w (σ s)) = true then 1 else 0 := by
  unfold visits
  exact (Equiv.sum_comp σ (fun s => if C (w s) = true then 1 else 0)).symm

lemma aux_kth_iff {m n : ℕ} (w : Fin n → Fin m) (j : Fin n) (i : Fin m) :
    kth w j = i ↔ (j.val + 1 ≤ visits (fun x => decide (x ≤ i)) w ∧
      ¬ (j.val + 1 ≤ visits (fun x => decide (x < i)) w)) := by
  rw [aux_visits_perm _ w (Tuple.sort w), aux_visits_perm _ w (Tuple.sort w)]
  have hmono : Monotone (fun s => w (Tuple.sort w s)) := Tuple.monotone_sort w
  rw [aux_mono_count (fun s => w (Tuple.sort w s)) hmono (fun x => decide (x ≤ i))
      (by intro x y hxy hy; simp only [decide_eq_true_eq] at hy ⊢; exact le_trans hxy hy) j,
    aux_mono_count (fun s => w (Tuple.sort w s)) hmono (fun x => decide (x < i))
      (by intro x y hxy hy; simp only [decide_eq_true_eq] at hy ⊢; exact lt_of_le_of_lt hxy hy) j]
  simp only [decide_eq_true_eq, kth]
  constructor
  · intro h
    rw [h]
    exact ⟨le_rfl, lt_irrefl _⟩
  · rintro ⟨h1, h2⟩
    exact le_antisymm h1 (not_lt.mp h2)

lemma aux_visits_mono {m n : ℕ} (w : Fin n → Fin m) (i : Fin m) :
    visits (fun x => decide (x < i)) w ≤ visits (fun x => decide (x ≤ i)) w := by
  unfold visits
  apply Finset.sum_le_sum
  intro s _
  by_cases h : w s < i
  · simp [h, le_of_lt h]
  · simp [h]

lemma aux_rankMass_eq {m n : ℕ} (p : Fin m → ℝ) (P : Fin m → Fin m → ℝ)
    (B : Fin n → Fin m → Bool) (j : Fin n) (i : Fin m) :
    rankMass p P B j i =
      ∑ w : Fin n → Fin m,
        if (∀ s, B s (w s) = true) ∧ kth w j = i then weight P n p w else 0 := by
  unfold rankMass
  rw [aux_threshold_eq, aux_threshold_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [aux_kth_iff]
  have hle := aux_visits_mono w i
  by_cases hB : ∀ s, B s (w s) = true
  · by_cases h1 : j.val + 1 ≤ visits (fun x => decide (x ≤ i)) w
    · by_cases h2 : j.val + 1 ≤ visits (fun x => decide (x < i)) w
      · simp [hB, h1, h2]
      · simp [hB, h1, h2]
    · have h2 : ¬ (j.val + 1 ≤ visits (fun x => decide (x < i)) w) := fun h => h1 (le_trans h hle)
      simp [hB, h1, h2]
  · simp [hB]

lemma aux_atState {m n : ℕ} (t : Fin n) (i : Fin m) (w : Fin n → Fin m) :
    (∀ s, atState t i s (w s) = true) ↔ w t = i := by
  unfold atState
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    rcases h t with h | h
    · exact absurd rfl h
    · exact h
  · intro h s
    by_cases hs : s = t
    · right
      rw [hs]
      exact h
    · left
      exact hs

end OMA.S_mo_228385

open OMA.S_mo_228385 in
theorem OMA.solution : type_of% @OMA.S_mo_228385.main := by
  intro m n p P hp hp1 hP hP1 j t
  refine ⟨aux_weight_nonneg P hP n p hp, aux_weight_sum P hP1 n p hp1, ?_, ?_⟩
  · intro i
    rw [aux_rankMass_eq]
    unfold pathProb
    refine Finset.sum_congr rfl fun w _ => ?_
    simp
  · unfold pathProb
    simp_rw [aux_rankMass_eq, aux_atState]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h : w t = kth w j
    · rw [if_pos h]
      rw [Finset.sum_eq_single (w t)]
      · rw [if_pos ⟨rfl, h.symm⟩]
      · intro b _ hb
        rw [if_neg]
        intro hh
        exact hb hh.1.symm
      · intro hh
        exact absurd (Finset.mem_univ _) hh
    · rw [if_neg h]
      symm
      apply Finset.sum_eq_zero
      intro b _
      rw [if_neg]
      intro hh
      exact h (hh.1.trans hh.2.symm)

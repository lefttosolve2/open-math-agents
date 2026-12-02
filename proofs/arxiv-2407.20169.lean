import OMAStatements.S_arxiv_2407_20169
import Mathlib

namespace W183G

def NoGap (s : Multiset (ℝ × ℝ)) : Prop :=
  ∀ c : ℝ, (∀ q ∈ s, q.1 + q.2 < c ∨ c < q.1 - q.2) → (∃ q ∈ s, q.1 + q.2 < c) →
    (∃ q ∈ s, c < q.1 - q.2) → False

lemma ms_min (s : Multiset (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (h : s ≠ 0) :
    ∃ y ∈ s, ∀ z ∈ s, f y ≤ f z := by
  obtain ⟨y, hy, hm⟩ := Finset.exists_min_image s.toFinset f (Multiset.toFinset_nonempty.mpr h)
  exact ⟨y, Multiset.mem_toFinset.mp hy, fun z hz => hm z (Multiset.mem_toFinset.mpr hz)⟩

lemma sum_lin (t : Multiset (ℝ × ℝ)) (A : ℝ) :
    (t.map (fun q => q.2 * (A - q.1))).sum =
      A * (t.map Prod.snd).sum - (t.map (fun q => q.2 * q.1)).sum := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; ring

lemma snd_nonneg (t : Multiset (ℝ × ℝ)) (h : ∀ q ∈ t, 0 < q.2) : 0 ≤ (t.map Prod.snd).sum := by
  apply Multiset.sum_nonneg
  intro x hx
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hx
  exact (h q hq).le

lemma oneD : ∀ (N : ℕ) (s : Multiset (ℝ × ℝ)), Multiset.card s = N → (∀ q ∈ s, 0 < q.2) →
    NoGap s → ∀ p ∈ s,
      (s.map (fun q => q.2 * (p.1 + p.2 - q.1))).sum ≤ (s.map Prod.snd).sum ^ 2 := by
  intro N
  induction N with
  | zero =>
    intro s hs _ _ p hp
    rw [Multiset.card_eq_zero] at hs
    subst hs; simp at hp
  | succ N ih =>
    intro s hs hpos hng p hp
    by_cases h1 : N = 0
    · subst h1
      obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp hs
      rw [Multiset.mem_singleton] at hp
      subst hp
      simp only [Multiset.map_singleton, Multiset.sum_singleton]
      nlinarith
    have hs0 : s ≠ 0 := by
      intro h; rw [h] at hs; simp at hs
    obtain ⟨j0, hj0, hmin⟩ := ms_min s (fun q => q.1 + q.2) hs0
    have hcard : Multiset.card (s.erase j0) = N := by
      rw [Multiset.card_erase_of_mem hj0, hs]; simp
    have hne : s.erase j0 ≠ 0 := by
      intro h; rw [h] at hcard; simp at hcard; omega
    obtain ⟨k, hk, hov⟩ : ∃ k ∈ s.erase j0, k.1 - k.2 ≤ j0.1 + j0.2 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨μq, hμq, hμ⟩ := ms_min (s.erase j0) (fun q => q.1 - q.2) hne
      have hc0 := hcon μq hμq
      apply hng ((j0.1 + j0.2 + (μq.1 - μq.2)) / 2)
      · intro q hq
        rcases eq_or_ne q j0 with rfl | hqne
        · left; linarith
        · right
          have := (Multiset.mem_erase_of_ne hqne).mpr hq
          have := hμ q this
          linarith
      · exact ⟨j0, hj0, by linarith⟩
      · exact ⟨μq, Multiset.mem_of_mem_erase hμq, by linarith⟩
    have hks : k ∈ s := Multiset.mem_of_mem_erase hk
    set rest := (s.erase j0).erase k with hrest
    have hs' : s = j0 ::ₘ k ::ₘ rest := by
      rw [hrest, Multiset.cons_erase hk, Multiset.cons_erase hj0]
    have r0 := hpos j0 hj0
    have rk := hpos k hks
    have hkmin : j0.1 + j0.2 ≤ k.1 + k.2 := hmin k hks
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c * (j0.2 + k.2) = j0.2 * j0.1 + k.2 * k.1 :=
      ⟨(j0.2 * j0.1 + k.2 * k.1) / (j0.2 + k.2), by field_simp⟩
    have hsum : 0 < j0.2 + k.2 := by linarith
    have c1 : j0.1 + j0.2 ≤ c + (j0.2 + k.2) := by
      by_contra hh; push Not at hh
      nlinarith [mul_lt_mul_of_pos_right hh hsum]
    have c2 : k.1 + k.2 ≤ c + (j0.2 + k.2) := by
      by_contra hh; push Not at hh
      nlinarith [mul_lt_mul_of_pos_right hh hsum]
    have c3 : c - (j0.2 + k.2) ≤ j0.1 - j0.2 := by
      by_contra hh; push Not at hh
      nlinarith [mul_lt_mul_of_pos_right hh hsum]
    have c4 : c - (j0.2 + k.2) ≤ k.1 - k.2 := by
      by_contra hh; push Not at hh
      nlinarith [mul_lt_mul_of_pos_right hh hsum]
    set m : ℝ × ℝ := (c, j0.2 + k.2) with hm
    have hrs : ∀ q ∈ rest, q ∈ s := fun q hq => by rw [hs']; simp [hq]
    have hcardn : Multiset.card (m ::ₘ rest) = N := by
      have := congrArg Multiset.card hs'
      simp only [Multiset.card_cons] at this
      simp only [Multiset.card_cons]; omega
    have hposn : ∀ q ∈ m ::ₘ rest, 0 < q.2 := by
      intro q hq
      rcases Multiset.mem_cons.mp hq with rfl | hq
      · exact hsum
      · exact hpos q (hrs q hq)
    have hngn : NoGap (m ::ₘ rest) := by
      intro c' hall hL hR
      have hmside := hall m (Multiset.mem_cons_self _ _)
      simp only [hm] at hmside
      apply hng c'
      · intro q hq
        rw [hs'] at hq
        rcases Multiset.mem_cons.mp hq with rfl | hq
        · rcases hmside with h | h
          · left; linarith
          · right; linarith
        rcases Multiset.mem_cons.mp hq with rfl | hq
        · rcases hmside with h | h
          · left; linarith
          · right; linarith
        · exact hall q (Multiset.mem_cons_of_mem hq)
      · obtain ⟨q, hq, hql⟩ := hL
        rcases Multiset.mem_cons.mp hq with rfl | hq
        · exact ⟨j0, hj0, by simp only [hm] at hql; linarith⟩
        · exact ⟨q, hrs q hq, hql⟩
      · obtain ⟨q, hq, hql⟩ := hR
        rcases Multiset.mem_cons.mp hq with rfl | hq
        · exact ⟨j0, hj0, by simp only [hm] at hql; linarith⟩
        · exact ⟨q, hrs q hq, hql⟩
    obtain ⟨p', hp', hpp'⟩ : ∃ p' ∈ m ::ₘ rest, p.1 + p.2 ≤ p'.1 + p'.2 := by
      rw [hs'] at hp
      rcases Multiset.mem_cons.mp hp with rfl | hp
      · exact ⟨m, Multiset.mem_cons_self _ _, by simp only [hm]; linarith⟩
      rcases Multiset.mem_cons.mp hp with rfl | hp
      · exact ⟨m, Multiset.mem_cons_self _ _, by simp only [hm]; linarith⟩
      · exact ⟨p, Multiset.mem_cons_of_mem hp, le_refl _⟩
    have H := ih (m ::ₘ rest) hcardn hposn hngn p' hp'
    rw [hs']
    rw [sum_lin] at H ⊢
    simp only [Multiset.map_cons, Multiset.sum_cons, hm] at H ⊢
    have hS := snd_nonneg rest (fun q hq => hpos q (hrs q hq))
    have hT : 0 ≤ j0.2 + (k.2 + (rest.map Prod.snd).sum) := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hpp' hT]

end W183G

namespace W183G

open Metric

lemma left_side (u xj p : EuclideanSpace ℝ (Fin 2)) (r c : ℝ) (hp : p ∈ closedBall xj r)
    (h : inner ℝ u xj + r * ‖u‖ < c) : inner ℝ u p < c := by
  have e : inner ℝ u p = inner ℝ u xj + inner ℝ u (p - xj) := by
    rw [inner_sub_right]; ring
  have h1 : inner ℝ u (p - xj) ≤ ‖u‖ * ‖p - xj‖ := real_inner_le_norm _ _
  have h2 : ‖p - xj‖ ≤ r := by rw [← dist_eq_norm]; exact mem_closedBall.mp hp
  have h3 : ‖u‖ * ‖p - xj‖ ≤ ‖u‖ * r := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  linarith

lemma right_side (u xj p : EuclideanSpace ℝ (Fin 2)) (r c : ℝ) (hp : p ∈ closedBall xj r)
    (h : c < inner ℝ u xj - r * ‖u‖) : c < inner ℝ u p := by
  have e : inner ℝ u p = inner ℝ u xj + inner ℝ u (p - xj) := by
    rw [inner_sub_right]; ring
  have h1 : |inner ℝ u (p - xj)| ≤ ‖u‖ * ‖p - xj‖ := abs_real_inner_le_norm _ _
  have h2 : ‖p - xj‖ ≤ r := by rw [← dist_eq_norm]; exact mem_closedBall.mp hp
  have h3 : ‖u‖ * ‖p - xj‖ ≤ ‖u‖ * r := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  have h4 := neg_abs_le (inner ℝ u (p - xj))
  linarith

end W183G

open W183G Metric in
theorem OMA.solution : type_of% @OMA.S_arxiv_2407_20169.main := by
  intro n x τ hτ hsep
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, fun i => i.elim0⟩
  set T := ∑ j, τ j with hTdef
  have hT : 0 < T := Finset.sum_pos (fun j _ => hτ j) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  set z : EuclideanSpace ℝ (Fin 2) := T⁻¹ • ∑ j, τ j • x j with hz
  refine ⟨z, fun i => ?_⟩
  apply closedBall_subset_closedBall'
  rw [dist_eq_norm]
  set u := x i - z with hu
  have hτT : τ i ≤ T := Finset.single_le_sum (fun j _ => (hτ j).le) (Finset.mem_univ i)
  by_cases hu0 : u = 0
  · rw [hu0, norm_zero]; linarith
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  let s : Multiset (ℝ × ℝ) := Finset.univ.val.map (fun j => (inner ℝ u (x j), τ j * ‖u‖))
  have hcard : Multiset.card s = Multiset.card s := rfl
  have hpos : ∀ q ∈ s, 0 < q.2 := by
    intro q hq
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hq
    exact mul_pos (hτ j) hun
  have hng : NoGap s := by
    intro c hall hL hR
    apply hsep
    refine ⟨u, c, hu0, ?_, ?_, ?_⟩
    · intro j
      rcases hall _ (Multiset.mem_map_of_mem _ (Finset.mem_univ j)) with h | h
      · left; intro p hp; exact left_side u (x j) p (τ j) c hp h
      · right; intro p hp; exact right_side u (x j) p (τ j) c hp h
    · obtain ⟨q, hq, h⟩ := hL
      obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hq
      exact ⟨j, fun p hp => left_side u (x j) p (τ j) c hp h⟩
    · obtain ⟨q, hq, h⟩ := hR
      obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hq
      exact ⟨j, fun p hp => right_side u (x j) p (τ j) c hp h⟩
  have H := oneD _ s hcard hpos hng _ (Multiset.mem_map_of_mem _ (Finset.mem_univ i))
  simp only [s, Multiset.map_map, Function.comp_def] at H
  set A := inner ℝ u (x i) + τ i * ‖u‖ with hA
  have H' : ∑ j, τ j * ‖u‖ * (A - inner ℝ u (x j)) ≤ (∑ j, τ j * ‖u‖) ^ 2 := H
  have e1 : ∑ j, τ j * ‖u‖ * (A - inner ℝ u (x j)) =
      ‖u‖ * A * T - ‖u‖ * ∑ j, τ j * inner ℝ u (x j) := by
    have : ∀ j, τ j * ‖u‖ * (A - inner ℝ u (x j)) = ‖u‖ * A * τ j - ‖u‖ * (τ j * inner ℝ u (x j)) := by
      intro j; ring
    rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
  have e2 : ∑ j, τ j * inner ℝ u (x j) = T * inner ℝ u z := by
    rw [hz, inner_smul_right, inner_sum]
    simp only [inner_smul_right]
    field_simp
  have e3 : inner ℝ u (x i) - inner ℝ u z = ‖u‖ ^ 2 := by
    rw [← inner_sub_right, ← hu]; exact real_inner_self_eq_norm_sq u
  have e4 : (∑ j, τ j * ‖u‖) ^ 2 = ‖u‖ ^ 2 * T ^ 2 := by
    rw [← Finset.sum_mul]; ring
  rw [e1, e2, e4] at H'
  have key : ‖u‖ ^ 2 * T * (‖u‖ + τ i - T) ≤ 0 := by
    have : ‖u‖ * A * T - ‖u‖ * (T * inner ℝ u z) = ‖u‖ ^ 2 * T * (‖u‖ + τ i) := by
      rw [hA]; linear_combination (‖u‖ * T) * e3
    nlinarith
  have hpos2 : 0 < ‖u‖ ^ 2 * T := by positivity
  have : ‖u‖ + τ i - T ≤ 0 := by
    by_contra hh; push Not at hh
    have := mul_pos hpos2 hh
    linarith
  linarith

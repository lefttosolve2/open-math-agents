import OMAStatements.S_oeis_a338042

/-!
Proof of the vertex count for A338042. For indices s, t (at most (n-1)/2) the left ray s and the
right ray t meet above the axis exactly when the two angles add up to more than pi, that is when
n < 2 (s + t); the meeting point is unique, and a point above the axis lies on at most one left
ray and at most one right ray, so the upper crossings are in bijection with these pairs. The
lower crossings are their reflections, and the two centers lie on the axis. Counting the pairs
gives M (M + 1) / 2 for n = 2 M + 1 and (K - 1) (K - 2) / 2 for n = 2 K, hence the closed forms;
the recurrence and the generating function follow from them.
-/

namespace OMA.P338042

open OMA.S_oeis_a338042

theorem mem_indices (n s : ℕ) : s ∈ indices n ↔ 1 ≤ s ∧ s ≤ (n - 1) / 2 := by
  simp [indices, Finset.mem_Icc]

theorem angle_bounds (n s : ℕ) (hs : s ∈ indices n) :
    0 < angle n s ∧ angle n s < Real.pi := by
  rw [mem_indices] at hs
  have h2 : 2 * s < n := by omega
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs1 : (1:ℝ) ≤ s := by exact_mod_cast hs.1
  have h2' : (2 * s : ℝ) < n := by exact_mod_cast h2
  unfold angle
  constructor
  · apply div_pos _ hn
    have := Real.pi_pos
    positivity
  · rw [div_lt_iff₀ hn]
    nlinarith [Real.pi_pos]

theorem sum_gt (n s t : ℕ) (hn : 0 < n) :
    Real.pi < angle n s + angle n t ↔ n < 2 * (s + t) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  unfold angle
  rw [← add_div, lt_div_iff₀ hn']
  constructor
  · intro h
    have : (n:ℝ) < 2 * ((s:ℝ) + t) := by nlinarith [Real.pi_pos]
    exact_mod_cast this
  · intro h
    have : (n:ℝ) < 2 * ((s:ℝ) + t) := by exact_mod_cast h
    nlinarith [Real.pi_pos]

theorem sin_sum_neg_iff (a b : ℝ) (ha : 0 < a) (ha' : a < Real.pi) (hb : 0 < b)
    (hb' : b < Real.pi) : Real.sin (a + b) < 0 ↔ Real.pi < a + b := by
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hle
    linarith
  · intro h
    have h1 : 0 < Real.sin (a + b - Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at h1
    linarith

theorem dir_unique {x y r r' a b : ℝ} (ha : 0 < a) (ha' : a < Real.pi) (hb : 0 < b)
    (hb' : b < Real.pi) (hr : 0 ≤ r) (hr' : 0 ≤ r') (hy : 0 < y)
    (h1 : x = r * Real.cos a) (h2 : y = r * Real.sin a) (h3 : x = r' * Real.cos b)
    (h4 : y = r' * Real.sin b) : a = b := by
  have e1 : x ^ 2 + y ^ 2 = r ^ 2 := by
    rw [h1, h2]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq a
  have e2 : x ^ 2 + y ^ 2 = r' ^ 2 := by
    rw [h3, h4]
    linear_combination r' ^ 2 * Real.sin_sq_add_cos_sq b
  have hrr : r = r' := by
    have : r ^ 2 = r' ^ 2 := by rw [← e1, ← e2]
    nlinarith
  subst hrr
  have hrpos : 0 < r := by
    rcases lt_or_eq_of_le hr with h | h
    · exact h
    · rw [← h] at h2
      linarith
  have hc : Real.cos a = Real.cos b := by
    have : r * Real.cos a = r * Real.cos b := by rw [← h1, ← h3]
    exact mul_left_cancel₀ hrpos.ne' this
  exact Real.injOn_cos ⟨ha.le, ha'.le⟩ ⟨hb.le, hb'.le⟩ hc

theorem angle_inj (n s s' : ℕ) (hn : 0 < n) (h : angle n s = angle n s') : s = s' := by
  unfold angle at h
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [div_left_inj' hn'] at h
  have h2 : (2 * Real.pi) ≠ 0 := by positivity
  have : (s:ℝ) = s' := mul_left_cancel₀ h2 h
  exact_mod_cast this

/-- The valid pairs of indices: the two rays meet above the axis. -/
def V (n : ℕ) : Finset (ℕ × ℕ) :=
  (indices n ×ˢ indices n).filter (fun st => n < 2 * (st.1 + st.2))

noncomputable def rr (n s t : ℕ) : ℝ :=
  -2 * Real.sin (angle n t) / Real.sin (angle n s + angle n t)

noncomputable def F (n : ℕ) (st : ℕ × ℕ) : Point :=
  (-1 - rr n st.1 st.2 * Real.cos (angle n st.1), rr n st.1 st.2 * Real.sin (angle n st.1))

theorem mem_V (n s t : ℕ) : (s, t) ∈ V n ↔ s ∈ indices n ∧ t ∈ indices n ∧ n < 2 * (s + t) := by
  simp only [V, Finset.mem_filter, Finset.mem_product, and_assoc]

/-- The point `F n (s, t)` lies above the axis on the left ray `s` and on the right ray `t`. -/
theorem F_rays (n s t : ℕ) (hst : (s, t) ∈ V n) :
    0 < (F n (s, t)).2 ∧
    (∃ r : ℝ, 0 ≤ r ∧ (F n (s, t)).1 = -1 + r * Real.cos (Real.pi - angle n s) ∧
      (F n (s, t)).2 = r * Real.sin (Real.pi - angle n s)) ∧
    (∃ r : ℝ, 0 ≤ r ∧ (F n (s, t)).1 = 1 + r * Real.cos (angle n t) ∧
      (F n (s, t)).2 = r * Real.sin (angle n t)) := by
  rw [mem_V] at hst
  obtain ⟨hs, ht, hsum⟩ := hst
  obtain ⟨as0, as1⟩ := angle_bounds n s hs
  obtain ⟨at0, at1⟩ := angle_bounds n t ht
  have hn : 0 < n := by rw [mem_indices] at hs; omega
  have hsin_s : 0 < Real.sin (angle n s) := Real.sin_pos_of_pos_of_lt_pi as0 as1
  have hsin_t : 0 < Real.sin (angle n t) := Real.sin_pos_of_pos_of_lt_pi at0 at1
  have hneg : Real.sin (angle n s + angle n t) < 0 :=
    (sin_sum_neg_iff _ _ as0 as1 at0 at1).mpr ((sum_gt n s t hn).mpr hsum)
  have hr : 0 < rr n s t := by
    unfold rr
    apply div_pos_of_neg_of_neg _ hneg
    linarith
  have hkey : rr n s t * Real.sin (angle n s + angle n t) = -2 * Real.sin (angle n t) := by
    unfold rr
    exact div_mul_cancel₀ _ hneg.ne
  rw [Real.sin_add] at hkey
  simp only [F]
  refine ⟨mul_pos hr hsin_s, ⟨rr n s t, hr.le, ?_, ?_⟩, ⟨rr n s t * Real.sin (angle n s) /
    Real.sin (angle n t), by positivity, ?_, ?_⟩⟩
  · rw [Real.cos_pi_sub]
    ring
  · rw [Real.sin_pi_sub]
  · have hst' := hsin_t.ne'
    field_simp
    first
    | linear_combination -hkey
    | linear_combination hkey
    | linear_combination -(Real.sin (angle n t)) * hkey
    | linear_combination (Real.sin (angle n t)) * hkey
  · have hst' := hsin_t.ne'
    field_simp

theorem uc_iff (n : ℕ) (p : Point) : UpperCrossing n p ↔ ∃ st ∈ V n, F n st = p := by
  constructor
  · rintro ⟨hp2, ⟨s, hs, r, hr0, e1, e2⟩, ⟨t, ht, r', hr0', e3, e4⟩⟩
    rw [Real.cos_pi_sub] at e1
    rw [Real.sin_pi_sub] at e2
    obtain ⟨as0, as1⟩ := angle_bounds n s hs
    obtain ⟨at0, at1⟩ := angle_bounds n t ht
    have hn : 0 < n := by rw [mem_indices] at hs; omega
    have hsin_s : 0 < Real.sin (angle n s) := Real.sin_pos_of_pos_of_lt_pi as0 as1
    have hsin_t : 0 < Real.sin (angle n t) := Real.sin_pos_of_pos_of_lt_pi at0 at1
    have hrpos : 0 < r := by
      rcases lt_or_eq_of_le hr0 with h | h
      · exact h
      · rw [← h] at e2
        linarith
    have hkey : r * Real.sin (angle n s + angle n t) = -2 * Real.sin (angle n t) := by
      rw [Real.sin_add]
      have q1 : r * Real.sin (angle n s) = r' * Real.sin (angle n t) := by rw [← e2, ← e4]
      have q2 : -1 + r * -Real.cos (angle n s) = 1 + r' * Real.cos (angle n t) := by
        rw [← e1, ← e3]
      linear_combination (Real.cos (angle n t)) * q1 - (Real.sin (angle n t)) * q2
    have hneg : Real.sin (angle n s + angle n t) < 0 := by
      by_contra hc
      push Not at hc
      have : 0 ≤ r * Real.sin (angle n s + angle n t) := mul_nonneg hr0 hc
      linarith
    have hsum : n < 2 * (s + t) :=
      (sum_gt n s t hn).mp ((sin_sum_neg_iff _ _ as0 as1 at0 at1).mp hneg)
    refine ⟨(s, t), (mem_V n s t).mpr ⟨hs, ht, hsum⟩, ?_⟩
    have hrr : rr n s t = r := by
      unfold rr
      rw [div_eq_iff hneg.ne, hkey]
    obtain ⟨p1, p2⟩ := p
    simp only [F, hrr]
    simp only at e1 e2
    rw [e1, e2]
    congr 1
    ring
  · rintro ⟨⟨s, t⟩, hst, rfl⟩
    obtain ⟨h1, ⟨r, hr, e1, e2⟩, ⟨r', hr', e3, e4⟩⟩ := F_rays n s t hst
    rw [mem_V] at hst
    exact ⟨h1, ⟨s, hst.1, r, hr, e1, e2⟩, ⟨t, hst.2.1, r', hr', e3, e4⟩⟩

theorem F_injOn (n : ℕ) : Set.InjOn (F n) (V n : Set (ℕ × ℕ)) := by
  rintro ⟨s, t⟩ hst ⟨s', t'⟩ hst' heq
  simp only [Finset.mem_coe] at hst hst'
  obtain ⟨h1, ⟨r1, hr1, e1, e2⟩, ⟨q1, hq1, f1, f2⟩⟩ := F_rays n s t hst
  obtain ⟨-, ⟨r2, hr2, e3, e4⟩, ⟨q2, hq2, f3, f4⟩⟩ := F_rays n s' t' hst'
  rw [heq] at h1 e1 e2 f1 f2
  rw [mem_V] at hst hst'
  have hn : 0 < n := by have := hst.1; rw [mem_indices] at this; omega
  obtain ⟨as0, as1⟩ := angle_bounds n s hst.1
  obtain ⟨as0', as1'⟩ := angle_bounds n s' hst'.1
  obtain ⟨at0, at1⟩ := angle_bounds n t hst.2.1
  obtain ⟨at0', at1'⟩ := angle_bounds n t' hst'.2.1
  have hs : Real.pi - angle n s = Real.pi - angle n s' :=
    dir_unique (x := (F n (s', t')).1 + 1) (y := (F n (s', t')).2) (by linarith) (by linarith)
      (by linarith) (by linarith) hr1 hr2 h1 (by linarith) e2 (by linarith) e4
  have ht : angle n t = angle n t' :=
    dir_unique (x := (F n (s', t')).1 - 1) (y := (F n (s', t')).2) at0 at1 at0' at1' hq1 hq2 h1
      (by linarith) f2 (by linarith) f4
  have hs' : s = s' := angle_inj n s s' hn (by linarith)
  have ht' : t = t' := angle_inj n t t' hn ht
  rw [hs', ht']

theorem reflect_reflect (p : Point) : reflect (reflect p) = p := by
  obtain ⟨a, b⟩ := p
  simp [reflect]

theorem sum_id (M : ℕ) : 2 * (∑ s ∈ Finset.Icc 1 M, s) = M * (M + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    ring

theorem sum_pred (M : ℕ) : 2 * (∑ s ∈ Finset.Icc 1 M, (s - 1)) = M * (M - 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    rcases M with _ | M
    · simp
    · simp only [Nat.add_sub_cancel]
      ring

theorem card_V_sum (n : ℕ) : (V n).card =
    ∑ s ∈ indices n, ((indices n).filter (fun t => n < 2 * (s + t))).card := by
  unfold V
  rw [Finset.card_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.card_filter]

theorem card_V_odd (M : ℕ) : 2 * (V (2 * M + 1)).card = M * (M + 1) := by
  rw [card_V_sum, ← sum_id M]
  congr 1
  have hI : indices (2 * M + 1) = Finset.Icc 1 M := by
    unfold indices
    congr 1
    omega
  rw [hI]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mem_Icc] at hs
  have : (Finset.Icc 1 M).filter (fun t => 2 * M + 1 < 2 * (s + t)) = Finset.Icc (M + 1 - s) M := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [this, Nat.card_Icc]
  omega

theorem card_V_even (K : ℕ) (hK : 1 ≤ K) : 2 * (V (2 * K)).card = (K - 1) * (K - 2) := by
  rw [card_V_sum]
  have hI : indices (2 * K) = Finset.Icc 1 (K - 1) := by
    unfold indices
    congr 1
    omega
  rw [hI]
  have e := sum_pred (K - 1)
  rw [show K - 1 - 1 = K - 2 by omega] at e
  rw [← e]
  congr 1
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mem_Icc] at hs
  have : (Finset.Icc 1 (K - 1)).filter (fun t => 2 * K < 2 * (s + t)) =
      Finset.Icc (K + 1 - s) (K - 1) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [this, Nat.card_Icc]
  omega

theorem img_pos (n : ℕ) (p : Point) (h : ∃ st ∈ V n, F n st = p) : 0 < p.2 := by
  obtain ⟨⟨s, t⟩, hst, rfl⟩ := h
  exact (F_rays n s t hst).1

theorem img_neg (n : ℕ) (p : Point) (h : ∃ st ∈ V n, reflect (F n st) = p) : p.2 < 0 := by
  obtain ⟨⟨s, t⟩, hst, rfl⟩ := h
  have := (F_rays n s t hst).1
  simp only [reflect]
  linarith

theorem graphV_eq (n : ℕ) (hn : 0 < n) : graphV n = 2 + 2 * (V n).card := by
  classical
  set A : Finset Point := {((-1 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ))} with hA
  set B : Finset Point := (V n).image (F n) with hB
  set C : Finset Point := (V n).image (reflect ∘ F n) with hC
  have memA : ∀ p, p ∈ A ↔ p = ((-1 : ℝ), (0 : ℝ)) ∨ p = ((1 : ℝ), (0 : ℝ)) := by
    intro p
    rw [hA, Finset.mem_insert, Finset.mem_singleton]
  have memB : ∀ p, p ∈ B ↔ ∃ st ∈ V n, F n st = p := by
    intro p
    rw [hB, Finset.mem_image]
  have memC : ∀ p, p ∈ C ↔ ∃ st ∈ V n, reflect (F n st) = p := by
    intro p
    rw [hC, Finset.mem_image]
    rfl
  have hG : geometricVertices n = ((A ∪ B ∪ C : Finset Point) : Set Point) := by
    ext p
    rw [Finset.mem_coe, Finset.mem_union, Finset.mem_union, memA, memB, memC]
    show (p = ((-1 : ℝ), (0 : ℝ)) ∨ p = ((1 : ℝ), (0 : ℝ)) ∨ UpperCrossing n p ∨
      UpperCrossing n (reflect p)) ↔ _
    rw [uc_iff, uc_iff]
    constructor
    · rintro (h | h | h | ⟨st, hst, h⟩)
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · refine Or.inr ⟨st, hst, ?_⟩
        rw [h, reflect_reflect]
    · intro hh
      rcases hh with hh | ⟨st, hst, h⟩
      · rcases hh with hh | h
        · rcases hh with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · refine Or.inr (Or.inr (Or.inr ⟨st, hst, ?_⟩))
        rw [← h, reflect_reflect]
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hp hq
    have h2 := img_pos n p ((memB p).mp hq)
    rcases (memA p).mp hp with h | h <;> rw [h] at h2 <;> simp at h2
  have hABC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]
    intro p hp hq
    have h2 := img_neg n p ((memC p).mp hq)
    rw [Finset.mem_union] at hp
    rcases hp with hp | hp
    · rcases (memA p).mp hp with h | h <;> rw [h] at h2 <;> simp at h2
    · have := img_pos n p ((memB p).mp hp)
      linarith
  have hBc : B.card = (V n).card := by
    rw [hB]
    exact Finset.card_image_of_injOn (F_injOn n)
  have hCc : C.card = (V n).card := by
    rw [hC]
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    apply F_injOn n ha hb
    have := congrArg reflect hab
    simpa [reflect_reflect] using this
  have hAc : A.card = 2 := by
    rw [hA]
    apply Finset.card_pair
    simp only [ne_eq, Prod.mk.injEq, not_and]
    intro h
    norm_num at h
  unfold graphV
  rw [if_neg (by omega), hG, Set.ncard_coe_finset, Finset.card_union_of_disjoint hABC,
    Finset.card_union_of_disjoint hAB, hAc, hBc, hCc]
  ring

theorem closed (n : ℕ) (hn : 0 < n) :
    4 * (graphV n : ℤ) = if n % 2 = 1 then (n:ℤ)^2 + 7 else (n:ℤ)^2 - 6 * n + 16 := by
  rw [graphV_eq n hn]
  rcases Nat.even_or_odd n with ⟨K, hK⟩ | ⟨M, hM⟩
  · rw [if_neg (by omega)]
    have hn2 : n = 2 * K := by omega
    subst hn2
    have h := card_V_even K (by omega)
    have h' : (2 * ((V (2 * K)).card : ℤ)) = ((K:ℤ) - 1) * ((K:ℤ) - 2) := by
      rcases (show K = 1 ∨ 2 ≤ K by omega) with hk | hk
      · subst hk
        have h0 : (V (2 * 1)).card = 0 := by omega
        rw [h0]
        norm_num
      · have hc := congrArg (fun x : ℕ => (x : ℤ)) h
        simp only [Nat.cast_mul, Nat.cast_ofNat] at hc
        have e1 : ((K - 1 : ℕ) : ℤ) = (K:ℤ) - 1 := by omega
        have e2 : ((K - 2 : ℕ) : ℤ) = (K:ℤ) - 2 := by omega
        rw [hc, e1, e2]
    push_cast
    linear_combination 4 * h'
  · rw [if_pos (by omega)]
    subst hM
    have h := card_V_odd M
    have h' := congrArg (fun x : ℕ => (x : ℤ)) h
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at h'
    push_cast
    linear_combination 4 * h'

end OMA.P338042

open OMA.S_oeis_a338042 OMA.P338042 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a338042.main := by
  have rec5 : ∀ (n : ℕ), 5 < n → (graphV n : ℤ) = graphV (n-1) + 2 * (graphV (n-2) : ℤ) -
      2 * (graphV (n-3) : ℤ) - graphV (n-4) + graphV (n-5) := by
    intro n hn
    have c0 := closed n (by omega)
    have c1 := closed (n-1) (by omega)
    have c2 := closed (n-2) (by omega)
    have c3 := closed (n-3) (by omega)
    have c4 := closed (n-4) (by omega)
    have c5 := closed (n-5) (by omega)
    have e1 : ((n - 1 : ℕ) : ℤ) = (n:ℤ) - 1 := by omega
    have e2 : ((n - 2 : ℕ) : ℤ) = (n:ℤ) - 2 := by omega
    have e3 : ((n - 3 : ℕ) : ℤ) = (n:ℤ) - 3 := by omega
    have e4 : ((n - 4 : ℕ) : ℤ) = (n:ℤ) - 4 := by omega
    have e5 : ((n - 5 : ℕ) : ℤ) = (n:ℤ) - 5 := by omega
    rw [e1] at c1
    rw [e2] at c2
    rw [e3] at c3
    rw [e4] at c4
    rw [e5] at c5
    rcases Nat.even_or_odd n with ⟨K, hK⟩ | ⟨M, hM⟩
    · rw [if_neg (show ¬ (n % 2 = 1) by omega)] at c0
      rw [if_pos (show (n - 1) % 2 = 1 by omega)] at c1
      rw [if_neg (show ¬ ((n - 2) % 2 = 1) by omega)] at c2
      rw [if_pos (show (n - 3) % 2 = 1 by omega)] at c3
      rw [if_neg (show ¬ ((n - 4) % 2 = 1) by omega)] at c4
      rw [if_pos (show (n - 5) % 2 = 1 by omega)] at c5
      have key : 4 * ((graphV n : ℤ) - (graphV (n-1) + 2 * (graphV (n-2) : ℤ) -
          2 * (graphV (n-3) : ℤ) - graphV (n-4) + graphV (n-5))) = 0 := by
        linear_combination c0 - c1 - 2 * c2 + 2 * c3 + c4 - c5
      omega
    · rw [if_pos (show n % 2 = 1 by omega)] at c0
      rw [if_neg (show ¬ ((n - 1) % 2 = 1) by omega)] at c1
      rw [if_pos (show (n - 2) % 2 = 1 by omega)] at c2
      rw [if_neg (show ¬ ((n - 3) % 2 = 1) by omega)] at c3
      rw [if_pos (show (n - 4) % 2 = 1 by omega)] at c4
      rw [if_neg (show ¬ ((n - 5) % 2 = 1) by omega)] at c5
      have key : 4 * ((graphV n : ℤ) - (graphV (n-1) + 2 * (graphV (n-2) : ℤ) -
          2 * (graphV (n-3) : ℤ) - graphV (n-4) + graphV (n-5))) = 0 := by
        linear_combination c0 - c1 - 2 * c2 + 2 * c3 + c4 - c5
      omega
  refine ⟨fun n hn => closed n hn, rec5, ?_⟩
  have v0 : graphV 0 = 0 := by simp [graphV]
  have v1 : (graphV 1 : ℤ) = 2 := by have := closed 1 (by norm_num); norm_num at this; linarith
  have v2 : (graphV 2 : ℤ) = 2 := by have := closed 2 (by norm_num); norm_num at this; linarith
  have v3 : (graphV 3 : ℤ) = 4 := by have := closed 3 (by norm_num); norm_num at this; linarith
  have v4 : (graphV 4 : ℤ) = 2 := by have := closed 4 (by norm_num); norm_num at this; linarith
  have v5 : (graphV 5 : ℤ) = 8 := by have := closed 5 (by norm_num); norm_num at this; linarith
  have eL : series graphV * commonDen =
      series graphV - series graphV * X^1 - (series graphV * X^2) * C (2:ℤ) +
        (series graphV * X^3) * C (2:ℤ) + series graphV * X^4 - series graphV * X^5 := by
    unfold commonDen
    simp only [map_ofNat]
    ring
  have eR : (2 : PowerSeries ℤ) * X * (1 - X^2 - X^3 + 2 * X^4) =
      X^1 * C (2:ℤ) - X^3 * C (2:ℤ) - X^4 * C (2:ℤ) + X^5 * C (4:ℤ) := by
    simp only [map_ofNat]
    ring
  rw [eL, eR]
  ext m
  simp only [map_sub, map_add, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, series, coeff_mk]
  rcases (show m ≤ 5 ∨ 6 ≤ m by omega) with hm | hm
  · interval_cases m <;> simp [v0, v1, v2, v3, v4, v5] <;> norm_num
  · rw [if_pos (show 1 ≤ m by omega), if_pos (show 2 ≤ m by omega), if_pos (show 3 ≤ m by omega),
      if_pos (show 4 ≤ m by omega), if_pos (show 5 ≤ m by omega), if_neg (show ¬ (m = 1) by omega),
      if_neg (show ¬ (m = 3) by omega), if_neg (show ¬ (m = 4) by omega),
      if_neg (show ¬ (m = 5) by omega)]
    have := rec5 m (by omega)
    linear_combination this

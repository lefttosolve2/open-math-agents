import OMAStatements.S_mo_496063

-- Credit: @hooplajoop
-- Proof idea (telescoping mean-distance barrier function) due to @ordinarybob (notes #1154430, #1154444).

open scoped BigOperators

namespace OMA.S_mo_496063.Sol

open OMA.S_mo_496063

variable {G : Type*} [Group G] {s : Finset G}

theorem wl_le {x : G} (w : List G) (hw : ∀ a ∈ w, a ∈ s) (hp : w.prod = x) :
    wordLength s x ≤ w.length :=
  Nat.sInf_le ⟨w, hw, hp, rfl⟩

theorem wl_spec (hgen : ∀ x : G, ∃ w : List G, (∀ a ∈ w, a ∈ s) ∧ w.prod = x) (x : G) :
    ∃ w : List G, (∀ a ∈ w, a ∈ s) ∧ w.prod = x ∧ w.length = wordLength s x := by
  obtain ⟨w, hw, hp⟩ := hgen x
  exact Nat.sInf_mem
    (s := {n | ∃ w : List G, (∀ a ∈ w, a ∈ s) ∧ w.prod = x ∧ w.length = n}) ⟨_, w, hw, hp, rfl⟩

theorem wl_one : wordLength s (1 : G) = 0 := by
  have h := wl_le (s := s) (x := (1 : G)) [] (by simp) (by simp)
  simpa using h

theorem wl_mem {a : G} (ha : a ∈ s) : wordLength s a ≤ 1 := by
  have h := wl_le (s := s) (x := a) [a] (by simpa using ha) (by simp)
  simpa using h

theorem wl_mul_le (hgen : ∀ x : G, ∃ w : List G, (∀ a ∈ w, a ∈ s) ∧ w.prod = x) (x y : G) :
    wordLength s (x * y) ≤ wordLength s x + wordLength s y := by
  obtain ⟨u, hu, hpu, hlu⟩ := wl_spec hgen x
  obtain ⟨v, hv, hpv, hlv⟩ := wl_spec hgen y
  calc wordLength s (x * y) ≤ (u ++ v).length := wl_le (u ++ v) (by
        intro a ha
        rcases List.mem_append.mp ha with h | h
        · exact hu a h
        · exact hv a h) (by rw [List.prod_append, hpu, hpv])
    _ = wordLength s x + wordLength s y := by rw [List.length_append, hlu, hlv]

theorem wl_inv_le (hsym : ∀ a ∈ s, a⁻¹ ∈ s)
    (hgen : ∀ x : G, ∃ w : List G, (∀ a ∈ w, a ∈ s) ∧ w.prod = x) (x : G) :
    wordLength s x⁻¹ ≤ wordLength s x := by
  obtain ⟨u, hu, hpu, hlu⟩ := wl_spec hgen x
  calc wordLength s x⁻¹ ≤ (u.map (fun a => a⁻¹)).reverse.length := wl_le _ (by
        intro a ha
        rw [List.mem_reverse, List.mem_map] at ha
        obtain ⟨b, hb, rfl⟩ := ha
        exact hsym b (hu b hb)) (by rw [← List.prod_inv_reverse, hpu])
    _ = wordLength s x := by simp [hlu]

theorem wl_abs (hsym : ∀ a ∈ s, a⁻¹ ∈ s)
    (hgen : ∀ x : G, ∃ w : List G, (∀ a ∈ w, a ∈ s) ∧ w.prod = x) (x y : G) :
    |(wordLength s (x * y) : ℝ) - wordLength s y| ≤ wordLength s x := by
  have h1 := wl_mul_le hgen x y
  have h2 := wl_mul_le hgen x⁻¹ (x * y)
  have h3 := wl_inv_le hsym hgen x
  rw [inv_mul_cancel_left] at h2
  have h1' : (wordLength s (x * y) : ℝ) ≤ wordLength s x + wordLength s y := by exact_mod_cast h1
  have h2' : (wordLength s y : ℝ) ≤ wordLength s x⁻¹ + wordLength s (x * y) := by
    exact_mod_cast h2
  have h3' : (wordLength s x⁻¹ : ℝ) ≤ wordLength s x := by exact_mod_cast h3
  rw [abs_le]
  constructor <;> linarith

theorem md_succ (j : ℕ) (x : G) :
    meanDistance s (j + 1) x = average s (meanDistance s j) x := rfl

theorem md_lip (hne : s.Nonempty) (hsym : ∀ a ∈ s, a⁻¹ ∈ s)
    (hgen : ∀ x : G, ∃ w : List G, (∀ a ∈ w, a ∈ s) ∧ w.prod = x) (j : ℕ) :
    ∀ x y : G, |meanDistance s j (x * y) - meanDistance s j y| ≤ wordLength s x := by
  induction j with
  | zero => intro x y; exact wl_abs hsym hgen x y
  | succ j ih =>
    intro x y
    have hc : (0 : ℝ) < s.card := by exact_mod_cast hne.card_pos
    rw [md_succ, md_succ]
    unfold average
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hc, div_le_iff₀ hc]
    calc |∑ a ∈ s, (meanDistance s j (x * y * a) - meanDistance s j (y * a))|
        ≤ ∑ a ∈ s, |meanDistance s j (x * y * a) - meanDistance s j (y * a)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ s, (wordLength s x : ℝ) :=
          Finset.sum_le_sum (fun a _ => by rw [mul_assoc]; exact ih x (y * a))
      _ = (wordLength s x : ℝ) * s.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

noncomputable def barrier (s : Finset G) (r n : ℕ) (y : G) : ℝ :=
  (n : ℝ) * r + ∑ j ∈ Finset.range n, (meanDistance s j 1 - meanDistance s j y)

theorem barrier_one (r n : ℕ) : barrier s r n 1 = (n : ℝ) * r := by
  simp [barrier]

theorem barrier_avg (hc : (0 : ℝ) < s.card) (r n : ℕ) (x : G) :
    average s (barrier s r n) x
      = (n : ℝ) * r + ∑ j ∈ Finset.range n, (meanDistance s j 1 - meanDistance s (j + 1) x) := by
  unfold average barrier
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_comm, add_div,
    mul_div_cancel_left₀ _ hc.ne', Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_div,
    mul_div_cancel_left₀ _ hc.ne', md_succ]
  rfl

theorem barrier_drift (hc : (0 : ℝ) < s.card) (r n : ℕ) (x : G) :
    barrier s r n x - average s (barrier s r n) x = meanDistance s n x - wordLength s x := by
  rw [barrier_avg hc]
  unfold barrier
  have h := Finset.sum_range_sub (fun j => meanDistance s j x) n
  rw [show meanDistance s 0 x = (wordLength s x : ℝ) from rfl] at h
  rw [← h, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

theorem barrier_nonneg (hne : s.Nonempty) (hsym : ∀ a ∈ s, a⁻¹ ∈ s)
    (hgen : ∀ x : G, ∃ w : List G, (∀ a ∈ w, a ∈ s) ∧ w.prod = x) (r n : ℕ) (x : G)
    (hx : wordLength s x ≤ r) : 0 ≤ barrier s r n x := by
  have hx' : (wordLength s x : ℝ) ≤ r := by exact_mod_cast hx
  have h : ∑ _j ∈ Finset.range n, (-(r : ℝ))
      ≤ ∑ j ∈ Finset.range n, (meanDistance s j 1 - meanDistance s j x) := by
    refine Finset.sum_le_sum (fun j _ => ?_)
    have h1 := md_lip hne hsym hgen j x 1
    rw [mul_one] at h1
    have h2 := (abs_le.mp h1).2
    linarith
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  unfold barrier
  linarith

theorem tt_bound (hne : s.Nonempty) (hsym : ∀ a ∈ s, a⁻¹ ∈ s)
    (hgen : ∀ x : G, ∃ w : List G, (∀ a ∈ w, a ∈ s) ∧ w.prod = x) (r n : ℕ)
    (t : ℕ) :
    ∀ x : G, wordLength s x ≤ r →
      (meanDistance s n 1 - 2 * (r : ℝ)) * truncatedTime s r t x ≤ barrier s r n x := by
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hne.card_pos
  induction t with
  | zero =>
    intro x hx
    rw [show truncatedTime s r 0 x = 0 from rfl, mul_zero]
    exact barrier_nonneg hne hsym hgen r n x hx
  | succ t ih =>
    intro x hx
    rw [show truncatedTime s r (t + 1) x
      = if wordLength s x < r then 1 + average s (truncatedTime s r t) x else 0 from rfl]
    split_ifs with hlt
    · have hdrift := barrier_drift hc r n x
      have hl := md_lip hne hsym hgen n x 1
      rw [mul_one] at hl
      have hl2 := (abs_le.mp hl).1
      have hx' : (wordLength s x : ℝ) ≤ r := by exact_mod_cast hx
      have havg : (meanDistance s n 1 - 2 * (r : ℝ)) * average s (truncatedTime s r t) x
          ≤ average s (barrier s r n) x := by
        unfold average
        rw [← mul_div_assoc, Finset.mul_sum]
        gcongr with a ha
        apply ih
        have h1 := wl_mul_le hgen x a
        have h2 := wl_mem ha
        omega
      rw [mul_add, mul_one]
      linarith
    · rw [mul_zero]
      exact barrier_nonneg hne hsym hgen r n x hx

theorem hitting_bound (hne : s.Nonempty) (hsym : ∀ a ∈ s, a⁻¹ ∈ s)
    (hgen : ∀ x : G, ∃ w : List G, (∀ a ∈ w, a ∈ s) ∧ w.prod = x) (r n : ℕ)
    (hδ : 0 < meanDistance s n 1 - 2 * (r : ℝ)) :
    meanHittingTime s r
      ≤ ENNReal.ofReal ((n : ℝ) * r / (meanDistance s n 1 - 2 * (r : ℝ))) := by
  unfold meanHittingTime
  refine iSup_le (fun t => ENNReal.ofReal_le_ofReal ?_)
  have h := tt_bound hne hsym hgen r n t 1 (by rw [wl_one]; exact Nat.zero_le _)
  rw [barrier_one] at h
  rw [le_div_iff₀ hδ, mul_comm]
  exact h

end OMA.S_mo_496063.Sol

open OMA.S_mo_496063 in
theorem OMA.solution : type_of% @OMA.S_mo_496063.main := by
  intro G _ _ s hne _ hsym hgen β hβ hgrowth
  obtain ⟨c, _C, hc, _hC, N, hN⟩ := hgrowth
  refine ⟨(N : ℝ) + (3 / c) ^ (1 / β) + 1, by positivity, 1, fun r hr => ?_⟩
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hβ' : (0 : ℝ) ≤ 1 / β := by positivity
  set x : ℝ := (3 * (r : ℝ) / c) ^ (1 / β) with hxdef
  have hx0 : 0 ≤ x := by positivity
  set m : ℕ := max N ⌈x⌉₊ with hmdef
  have hmN : N ≤ m := le_max_left _ _
  have hmx : x ≤ (m : ℝ) := by
    have h1 : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
    have h2 : (⌈x⌉₊ : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right N ⌈x⌉₊
    linarith
  have hmup : (m : ℝ) ≤ (N : ℝ) + x + 1 := by
    have h1 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
    rw [hmdef, Nat.cast_max]
    refine max_le ?_ ?_ <;> linarith
  have hpow : c * (m : ℝ) ^ β ≥ 3 * r := by
    have h1 : x ^ β ≤ (m : ℝ) ^ β := Real.rpow_le_rpow hx0 hmx hβ.le
    have h2 : x ^ β = 3 * (r : ℝ) / c := by
      rw [hxdef, ← Real.rpow_mul (by positivity), one_div_mul_cancel hβ.ne', Real.rpow_one]
    rw [h2] at h1
    have h3 : c * (3 * (r : ℝ) / c) = 3 * r := by field_simp
    nlinarith
  have hσ := (hN m hmN).1
  have hδ : (r : ℝ) ≤ meanDistance s m 1 - 2 * (r : ℝ) := by linarith
  have hδpos : 0 < meanDistance s m 1 - 2 * (r : ℝ) := by linarith
  refine le_trans (Sol.hitting_bound hne hsym hgen r m hδpos) (ENNReal.ofReal_le_ofReal ?_)
  have hstep1 : (m : ℝ) * r / (meanDistance s m 1 - 2 * (r : ℝ)) ≤ m := by
    rw [div_le_iff₀ hδpos]
    exact mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg m)
  have hρ : 1 ≤ (r : ℝ) ^ (1 / β) := Real.one_le_rpow hr1 hβ'
  have hxsplit : x = (3 / c) ^ (1 / β) * (r : ℝ) ^ (1 / β) := by
    rw [hxdef, ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    ring
  have hA : 0 ≤ (3 / c) ^ (1 / β) := by positivity
  have hN0 : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
  have hkey : ((N : ℝ) + 1) * 1 ≤ ((N : ℝ) + 1) * (r : ℝ) ^ (1 / β) :=
    mul_le_mul_of_nonneg_left hρ hN0
  nlinarith

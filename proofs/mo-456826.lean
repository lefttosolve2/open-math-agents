import OMAStatements.S_mo_456826

namespace OMA.P_mo_456826

open OMA.S_mo_456826 Finset

theorem dc_mono {n : ℕ} (w : Fin (2 * n) → Fin n) {s t : ℕ} (h : s ≤ t) :
    distinctCount w s ≤ distinctCount w t := by
  unfold distinctCount
  apply Finset.card_le_card
  apply Finset.image_subset_image
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  omega

theorem dc_le {n : ℕ} (w : Fin (2 * n) → Fin n) (t : ℕ) : distinctCount w t ≤ n := by
  unfold distinctCount
  calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
    _ = n := by simp

theorem dc_one {n : ℕ} (hn : 1 ≤ n) (w : Fin (2 * n) → Fin n) : distinctCount w 1 = 1 := by
  unfold distinctCount
  have : (Finset.univ.filter (fun i : Fin (2 * n) => i.val < 1)) = {⟨0, by omega⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [this, Finset.image_singleton, Finset.card_singleton]

theorem pos_of_no_tie {n : ℕ} (hn : 1 ≤ n) (w : Fin (2 * n) → Fin n) (T : ℕ) (hT : 1 ≤ T)
    (h : ∀ t, 1 ≤ t → t ≤ T → t ≠ 2 * distinctCount w t) : T < 2 * distinctCount w T := by
  induction T with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [dc_one hn]
      omega
    · have h1 := ih hm (fun t ht1 ht2 => h t ht1 (by omega))
      have h2 := dc_mono w (show m ≤ m + 1 by omega)
      have h3 := h (m + 1) (by omega) le_rfl
      omega

theorem stop_spec {n : ℕ} (hn : 1 ≤ n) (w : Fin (2 * n) → Fin n) :
    1 ≤ stopTime w ∧ stopTime w ≤ 2 * n ∧ stopTime w = 2 * distinctCount w (stopTime w) := by
  have hex : ∃ t, 1 ≤ t ∧ t ≤ 2 * n ∧ t = 2 * distinctCount w t := by
    by_contra hcon
    have h1 := pos_of_no_tie hn w (2 * n) (by omega) (fun t h1 h2 h3 => hcon ⟨t, h1, h2, h3⟩)
    have h2 := dc_le w (2 * n)
    omega
  obtain ⟨t, h1, h2, h3⟩ := hex
  have hne : ({t : ℕ | 1 ≤ t ∧ t = 2 * distinctCount w t} : Set ℕ).Nonempty := ⟨t, h1, h3⟩
  have hmem := Nat.sInf_mem hne
  have hle : sInf {t : ℕ | 1 ≤ t ∧ t = 2 * distinctCount w t} ≤ t := Nat.sInf_le ⟨h1, h3⟩
  unfold stopTime
  exact ⟨hmem.1, by omega, hmem.2⟩

theorem late_pos {n : ℕ} (hn : 1 ≤ n) (w : Fin (2 * n) → Fin n) (T : ℕ) (hT : 1 ≤ T)
    (hlt : T < stopTime w) : T < 2 * distinctCount w T := by
  apply pos_of_no_tie hn w T hT
  intro t h1 h2 heq
  have : stopTime w ≤ t := Nat.sInf_le ⟨h1, heq⟩
  omega

theorem two_finalN {n : ℕ} (hn : 1 ≤ n) (w : Fin (2 * n) → Fin n) :
    2 * finalN w = stopTime w := by
  unfold finalN
  exact (stop_spec hn w).2.2.symm

theorem count_sub {n : ℕ} (t : ℕ) (ht : t ≤ 2 * n) (T : Finset (Fin n)) :
    (Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
      ∀ i : Fin (2 * n), i.val < t → w i ∈ T)).card = T.card ^ t * n ^ (2 * n - t) := by
  classical
  have hset : (Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
      ∀ i : Fin (2 * n), i.val < t → w i ∈ T)) =
      Fintype.piFinset (fun i : Fin (2 * n) => if i.val < t then T else Finset.univ) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i
      split_ifs with hi
      · exact h i hi
      · exact Finset.mem_univ _
    · intro h i hi
      have := h i
      rw [if_pos hi] at this
      exact this
  rw [hset, Fintype.card_piFinset]
  simp only [apply_ite Finset.card, Finset.card_univ, Fintype.card_fin]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hc1 : (Finset.univ.filter (fun i : Fin (2 * n) => i.val < t)).card = t := by
    have := Fin.card_filter_val_lt (n := 2 * n) (m := t)
    rw [this]
    omega
  have hc2 : (Finset.univ.filter (fun i : Fin (2 * n) => ¬ i.val < t)).card = 2 * n - t := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * n))))
      (fun i : Fin (2 * n) => i.val < t)
    rw [hc1, Finset.card_univ, Fintype.card_fin] at this
    omega
  rw [hc1, hc2]

theorem count_sub_real {n : ℕ} (hn : 1 ≤ n) (t : ℕ) (ht : t ≤ 2 * n) (T : Finset (Fin n)) :
    ((Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
      ∀ i : Fin (2 * n), i.val < t → w i ∈ T)).card : ℝ) =
      (n : ℝ) ^ (2 * n) * ((T.card : ℝ) / n) ^ t := by
  rw [count_sub t ht T]
  push_cast
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [div_pow, show (n : ℝ) ^ (2 * n) = (n : ℝ) ^ t * (n : ℝ) ^ (2 * n - t) by
    rw [← pow_add]; congr 1; omega]
  field_simp

theorem chi_sum {n : ℕ} (w : Fin (2 * n) → Fin n) (t : ℕ) :
    ∑ j : Fin n, (if ∀ i : Fin (2 * n), i.val < t → w i ∈ Finset.univ.erase j then (1 : ℝ) else 0) =
      (n : ℝ) - distinctCount w t := by
  rw [Finset.sum_boole]
  set I := (Finset.univ.filter (fun i : Fin (2 * n) => i.val < t)).image w with hI
  have hfil : (Finset.univ.filter (fun j : Fin n =>
      ∀ i : Fin (2 * n), i.val < t → w i ∈ Finset.univ.erase j)) =
      Finset.univ.filter (fun j => j ∉ I) := by
    apply Finset.filter_congr
    intro j _
    simp only [hI, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
      not_and, Finset.mem_erase, ne_eq, and_true]
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun j => j ∈ I)
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at h
  rw [hfil]
  unfold distinctCount
  rw [← hI]
  have h' := congrArg (Nat.cast (R := ℝ)) h
  push_cast at h'
  linarith

theorem sum_Z {n : ℕ} (hn : 1 ≤ n) (t : ℕ) (ht : t ≤ 2 * n) :
    ∑ w : Fin (2 * n) → Fin n, ((n : ℝ) - distinctCount w t) =
      (n : ℝ) ^ (2 * n) * (n * (((n : ℝ) - 1) / n) ^ t) := by
  simp_rw [← chi_sum]
  rw [Finset.sum_comm]
  have hj : ∀ j : Fin n, ∑ w : Fin (2 * n) → Fin n,
      (if ∀ i : Fin (2 * n), i.val < t → w i ∈ Finset.univ.erase j then (1 : ℝ) else 0) =
      (n : ℝ) ^ (2 * n) * (((n : ℝ) - 1) / n) ^ t := by
    intro j
    rw [Finset.sum_boole, count_sub_real hn t ht, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin, Nat.cast_sub hn]
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun j _ => hj j), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

theorem pair_le {n : ℕ} (hn : 2 ≤ n) (t : ℕ) (ht : t ≤ 2 * n) (j k : Fin n) :
    ∑ w : Fin (2 * n) → Fin n,
      (if ∀ i : Fin (2 * n), i.val < t → w i ∈ Finset.univ.erase j then (1 : ℝ) else 0) *
      (if ∀ i : Fin (2 * n), i.val < t → w i ∈ Finset.univ.erase k then (1 : ℝ) else 0) ≤
      (n : ℝ) ^ (2 * n) * ((((n : ℝ) - 2) / n) ^ t +
        if j = k then (((n : ℝ) - 1) / n) ^ t else 0) := by
  simp_rw [ite_zero_mul_ite_zero, mul_one]
  have hfa : ∀ w : Fin (2 * n) → Fin n,
      ((∀ i : Fin (2 * n), i.val < t → w i ∈ Finset.univ.erase j) ∧
        (∀ i : Fin (2 * n), i.val < t → w i ∈ Finset.univ.erase k)) ↔
        ∀ i : Fin (2 * n), i.val < t → w i ∈ (Finset.univ.erase j).erase k := by
    intro w
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      exact ⟨h2 i hi, h1 i hi⟩
    · intro h
      exact ⟨fun i hi => (h i hi).2, fun i hi => (h i hi).1⟩
  simp_rw [hfa]
  rw [Finset.sum_boole, count_sub_real (by omega) t ht]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hy : 0 ≤ ((n : ℝ) - 2) / n := div_nonneg (by linarith) (by positivity)
  by_cases hjk : j = k
  · subst hjk
    rw [if_pos rfl, Finset.erase_idem, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin, Nat.cast_sub (by omega)]
    push_cast
    have := pow_nonneg hy t
    linarith
  · rw [if_neg hjk]
    have hk : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨fun h => hjk h.symm, Finset.mem_univ k⟩
    rw [Finset.card_erase_of_mem hk, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin, show n - 1 - 1 = n - 2 by omega, Nat.cast_sub hn]
    push_cast
    linarith

theorem sum_Z_sq_le {n : ℕ} (hn : 2 ≤ n) (t : ℕ) (ht : t ≤ 2 * n) :
    ∑ w : Fin (2 * n) → Fin n, ((n : ℝ) - distinctCount w t) ^ 2 ≤
      (n : ℝ) ^ (2 * n) * ((n : ℝ) ^ 2 * (((n : ℝ) - 2) / n) ^ t + n * (((n : ℝ) - 1) / n) ^ t) := by
  simp_rw [← chi_sum, sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun j _ => Finset.sum_comm)]
  calc _ ≤ ∑ j : Fin n, ∑ k : Fin n, (n : ℝ) ^ (2 * n) * ((((n : ℝ) - 2) / n) ^ t +
        if j = k then (((n : ℝ) - 1) / n) ^ t else 0) :=
        Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun k _ => pair_le hn t ht j k))
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        if_true]
      ring

theorem var_le {n : ℕ} (hn : 2 ≤ n) (t : ℕ) (ht : t ≤ 2 * n) :
    ∑ w : Fin (2 * n) → Fin n,
      (((n : ℝ) - distinctCount w t) - n * (((n : ℝ) - 1) / n) ^ t) ^ 2 ≤
      (n : ℝ) ^ (2 * n) * n := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  set x := ((n : ℝ) - 1) / n with hx
  set y := ((n : ℝ) - 2) / n with hy
  have expand : ∀ w : Fin (2 * n) → Fin n, (((n : ℝ) - distinctCount w t) - n * x ^ t) ^ 2 =
      ((n : ℝ) - distinctCount w t) ^ 2 - 2 * (n * x ^ t) * ((n : ℝ) - distinctCount w t) +
        (n * x ^ t) ^ 2 := by
    intro w; ring
  simp_rw [expand]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_Z (by omega) t ht,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : ((Fintype.card (Fin (2 * n) → Fin n) : ℕ) : ℝ) = (n : ℝ) ^ (2 * n) := by
    simp
  rw [hcard]
  have h2 := sum_Z_sq_le hn t ht
  rw [← hx, ← hy] at h2
  have hx0 : 0 ≤ x := div_nonneg (by linarith) hnpos.le
  have hx1 : x ≤ 1 := by rw [hx, div_le_one hnpos]; linarith
  have hy0 : 0 ≤ y := div_nonneg (by linarith) hnpos.le
  have hyx : y ≤ x ^ 2 := by
    rw [hx, hy, div_pow, le_div_iff₀ (by positivity)]
    field_simp
    nlinarith
  have hyt : y ^ t ≤ x ^ (2 * t) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ hy0 hyx t
  have hxt : x ^ t ≤ 1 := pow_le_one₀ hx0 hx1
  have hN : (0 : ℝ) ≤ (n : ℝ) ^ (2 * n) := by positivity
  have key : (n : ℝ) ^ (2 * n) * ((n : ℝ) ^ 2 * y ^ t + n * x ^ t) -
      2 * ((n : ℝ) * x ^ t) * ((n : ℝ) ^ (2 * n) * (n * x ^ t)) +
      (n : ℝ) ^ (2 * n) * ((n : ℝ) * x ^ t) ^ 2 =
      (n : ℝ) ^ (2 * n) * ((n : ℝ) ^ 2 * (y ^ t - x ^ (2 * t)) + n * x ^ t) := by
    rw [pow_mul']
    ring
  have hfin : (n : ℝ) ^ (2 * n) * ((n : ℝ) ^ 2 * (y ^ t - x ^ (2 * t)) + n * x ^ t) ≤
      (n : ℝ) ^ (2 * n) * n := by
    apply mul_le_mul_of_nonneg_left _ hN
    have : (n : ℝ) ^ 2 * (y ^ t - x ^ (2 * t)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    nlinarith
  nlinarith

theorem cheb {n : ℕ} (hn : 2 ≤ n) (t : ℕ) (ht : t ≤ 2 * n) (a : ℝ) (ha : 0 < a) :
    ((Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
      a ≤ |((n : ℝ) - distinctCount w t) - n * (((n : ℝ) - 1) / n) ^ t|)).card : ℝ) * a ^ 2 ≤
      (n : ℝ) ^ (2 * n) * n := by
  refine le_trans ?_ (var_le hn t ht)
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
  calc _ ≤ ∑ w ∈ Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
        a ≤ |((n : ℝ) - distinctCount w t) - n * (((n : ℝ) - 1) / n) ^ t|),
        (((n : ℝ) - distinctCount w t) - n * (((n : ℝ) - 1) / n) ^ t) ^ 2 := by
        apply Finset.sum_le_sum
        intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        rw [Nat.cast_one, one_mul, ← sq_abs (((n : ℝ) - distinctCount w t) - _)]
        exact pow_le_pow_left₀ ha.le hw 2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => sq_nonneg _)

theorem low_event {n : ℕ} (hn : 2 ≤ n) (t L : ℕ) (ht : t ≤ 2 * n) (a : ℝ) (ha : 0 < a)
    (hcond : (n : ℝ) * (((n : ℝ) - 1) / n) ^ t + a ≤ n - ((t : ℝ) + L) / 2) :
    ((Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
      2 * distinctCount w t < t + L)).card : ℝ) * a ^ 2 ≤ (n : ℝ) ^ (2 * n) * n := by
  refine le_trans ?_ (cheb hn t ht a ha)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hsub : Finset.univ.filter (fun w : Fin (2 * n) → Fin n => 2 * distinctCount w t < t + L) ⊆
      Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
        a ≤ |((n : ℝ) - distinctCount w t) - n * (((n : ℝ) - 1) / n) ^ t|) := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    have h1 : (2 * distinctCount w t : ℝ) < t + L := by exact_mod_cast hw
    have h2 : a ≤ ((n : ℝ) - distinctCount w t) - n * (((n : ℝ) - 1) / n) ^ t := by linarith
    exact le_abs.mpr (Or.inl h2)
  exact_mod_cast Finset.card_le_card hsub

theorem high_event {n : ℕ} (hn : 2 ≤ n) (T : ℕ) (hT : T ≤ 2 * n) (a : ℝ) (ha : 0 < a)
    (hcond : (n : ℝ) - (T : ℝ) / 2 ≤ (n : ℝ) * (((n : ℝ) - 1) / n) ^ T - a) :
    ((Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
      T < 2 * distinctCount w T)).card : ℝ) * a ^ 2 ≤ (n : ℝ) ^ (2 * n) * n := by
  refine le_trans ?_ (cheb hn T hT a ha)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hsub : Finset.univ.filter (fun w : Fin (2 * n) → Fin n => T < 2 * distinctCount w T) ⊆
      Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
        a ≤ |((n : ℝ) - distinctCount w T) - n * (((n : ℝ) - 1) / n) ^ T|) := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    have h1 : (T : ℝ) < 2 * distinctCount w T := by exact_mod_cast hw
    have h2 : a ≤ -(((n : ℝ) - distinctCount w T) - n * (((n : ℝ) - 1) / n) ^ T) := by linarith
    exact le_abs.mpr (Or.inr h2)
  exact_mod_cast Finset.card_le_card hsub

noncomputable def gf (s : ℝ) : ℝ := 2 - 2 * Real.exp (-s) - s

theorem gf_zero : gf 0 = 0 := by
  unfold gf
  simp

theorem exists_c : ∃ c : ℝ, 1 < c ∧ c < 2 ∧ 1 - Real.exp (-c) = c / 2 := by
  have hcont : ContinuousOn (fun x : ℝ => 1 - Real.exp (-x) - x / 2) (Set.Icc 1 2) := by
    fun_prop
  have he1 : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add]
    simp
  have he2 : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (x := 1) one_ne_zero
    linarith
  have hpos := Real.exp_pos (-1)
  have h1 : 0 < 1 - Real.exp (-1) - 1 / 2 := by nlinarith
  have h2 : 1 - Real.exp (-2) - 2 / 2 < 0 := by
    have := Real.exp_pos (-2)
    linarith
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 2) hcont
    ⟨h2.le, h1.le⟩
  simp only at hc0
  refine ⟨c, ?_, ?_, by linarith⟩
  · rcases eq_or_lt_of_le hc.1 with h | h
    · subst h
      linarith
    · exact h
  · rcases eq_or_lt_of_le hc.2 with h | h
    · subst h
      linarith
    · exact h

theorem gf_comb (a b l : ℝ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    l * gf a + (1 - l) * gf b ≤ gf (l * a + (1 - l) * b) := by
  unfold gf
  have hconv := convexOn_exp.2 (Set.mem_univ (-a)) (Set.mem_univ (-b)) hl0
    (by linarith : (0 : ℝ) ≤ 1 - l) (by ring : l + (1 - l) = 1)
  simp only [smul_eq_mul] at hconv
  have hh : -(l * a + (1 - l) * b) = l * -a + (1 - l) * -b := by ring
  rw [hh]
  nlinarith

theorem gf_min (a b s : ℝ) (hab : a < b) (has : a ≤ s) (hsb : s ≤ b) :
    min (gf a) (gf b) ≤ gf s := by
  set l := (b - s) / (b - a) with hl
  have hba : 0 < b - a := by linarith
  have hl0 : 0 ≤ l := div_nonneg (by linarith) hba.le
  have hl1 : l ≤ 1 := by
    rw [hl, div_le_one hba]
    linarith
  have hs : s = l * a + (1 - l) * b := by
    rw [hl]
    field_simp
    ring
  have hc := gf_comb a b l hl0 hl1
  rw [← hs] at hc
  have hm1 := min_le_left (gf a) (gf b)
  have hm2 := min_le_right (gf a) (gf b)
  nlinarith [mul_nonneg hl0 (sub_nonneg.2 hm1), mul_nonneg (sub_nonneg.2 hl1) (sub_nonneg.2 hm2)]

theorem gf_pos (c s : ℝ) (hc : gf c = 0) (hs0 : 0 < s) (hsc : s < c) : 0 < gf s := by
  have hc0 : 0 < c := by linarith
  set l := s / c with hl
  have hl0 : 0 < l := div_pos hs0 hc0
  have hl1 : l < 1 := by
    rw [hl, div_lt_one hc0]
    exact hsc
  have hstrict := strictConvexOn_exp.2 (Set.mem_univ (-c)) (Set.mem_univ 0)
    (by linarith : -c ≠ 0) hl0 (by linarith : (0 : ℝ) < 1 - l) (by ring : l + (1 - l) = 1)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hstrict
  have hsl : s = l * c := by
    rw [hl]
    field_simp
  have hh : l * -c = -s := by
    rw [hsl]
    ring
  rw [hh] at hstrict
  unfold gf at hc ⊢
  nlinarith

theorem gf_neg (c y : ℝ) (hc : gf c = 0) (hc0 : 0 < c) (hy : c < y) : gf y < 0 := by
  have hy0 : 0 < y := by linarith
  set l := c / y with hl
  have hl0 : 0 < l := div_pos hc0 hy0
  have hl1 : l < 1 := by
    rw [hl, div_lt_one hy0]
    exact hy
  have hstrict := strictConvexOn_exp.2 (Set.mem_univ (-y)) (Set.mem_univ 0)
    (by linarith : -y ≠ 0) hl0 (by linarith : (0 : ℝ) < 1 - l) (by ring : l + (1 - l) = 1)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hstrict
  have hcl : c = l * y := by
    rw [hl]
    field_simp
  have hh : l * -y = -c := by
    rw [hcl]
    ring
  rw [hh] at hstrict
  unfold gf at hc ⊢
  by_contra hcon
  push Not at hcon
  nlinarith

theorem gf_le (x y : ℝ) (hy0 : 0 < y) (hyx : y ≤ x) (hgy : gf y < 0) : gf x ≤ gf y := by
  have hx0 : 0 < x := by linarith
  set l := y / x with hl
  have hl0 : 0 ≤ l := (div_pos hy0 hx0).le
  have hl1 : l ≤ 1 := by
    rw [hl, div_le_one hx0]
    exact hyx
  have hc := gf_comb x 0 l hl0 hl1
  simp only [gf_zero, mul_zero, add_zero] at hc
  have hyl : l * x = y := by
    rw [hl]
    field_simp
  rw [hyl] at hc
  by_contra hcon
  push Not at hcon
  nlinarith

theorem mu_le_exp {n : ℕ} (hn : 1 ≤ n) (t : ℕ) :
    (n : ℝ) * (((n : ℝ) - 1) / n) ^ t ≤ n * Real.exp (-(t : ℝ) / n) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  apply mul_le_mul_of_nonneg_left _ hnpos.le
  have h1 : ((n : ℝ) - 1) / n = -1 / n + 1 := by
    field_simp
    ring
  have h2 : 0 ≤ ((n : ℝ) - 1) / n := div_nonneg (by linarith) hnpos.le
  calc (((n : ℝ) - 1) / n) ^ t ≤ (Real.exp (-1 / n)) ^ t := by
        apply pow_le_pow_left₀ h2
        rw [h1]
        exact Real.add_one_le_exp _
    _ = Real.exp (-(t : ℝ) / n) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring

theorem mu_ge_exp {n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    (n : ℝ) * Real.exp (-(t : ℝ) / ((n : ℝ) - 1)) ≤ (n : ℝ) * (((n : ℝ) - 1) / n) ^ t := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hm : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  apply mul_le_mul_of_nonneg_left _ hnpos.le
  have key : Real.exp (-1 / ((n : ℝ) - 1)) ≤ ((n : ℝ) - 1) / n := by
    have h := Real.add_one_le_exp (1 / ((n : ℝ) - 1))
    have he : Real.exp (-1 / ((n : ℝ) - 1)) = (Real.exp (1 / ((n : ℝ) - 1)))⁻¹ := by
      rw [← Real.exp_neg]
      congr 1
      ring
    rw [he]
    have hpos : 0 < 1 / ((n : ℝ) - 1) + 1 := by positivity
    calc (Real.exp (1 / ((n : ℝ) - 1)))⁻¹ ≤ (1 / ((n : ℝ) - 1) + 1)⁻¹ := inv_anti₀ hpos h
      _ = ((n : ℝ) - 1) / n := by
          field_simp
          ring
  calc Real.exp (-(t : ℝ) / ((n : ℝ) - 1)) = (Real.exp (-1 / ((n : ℝ) - 1))) ^ t := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
    _ ≤ (((n : ℝ) - 1) / n) ^ t := pow_le_pow_left₀ (Real.exp_pos _).le key t

theorem small_count {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (hk : k ≤ n) :
    ((Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
      distinctCount w (2 * k) ≤ k)).card : ℝ) ≤
      (n.choose k : ℝ) * ((n : ℝ) ^ (2 * n) * ((k : ℝ) / n) ^ (2 * k)) := by
  have hsub : Finset.univ.filter (fun w : Fin (2 * n) → Fin n => distinctCount w (2 * k) ≤ k) ⊆
      (Finset.univ.powersetCard k).biUnion (fun K => Finset.univ.filter
        (fun w : Fin (2 * n) → Fin n => ∀ i : Fin (2 * n), i.val < 2 * k → w i ∈ K)) := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    unfold distinctCount at hw
    obtain ⟨u, hu1, -, hu3⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ _) hw
      (by rw [Finset.card_univ, Fintype.card_fin]; exact hk)
    rw [Finset.mem_biUnion]
    refine ⟨u, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hu3⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hi
    apply hu1
    exact Finset.mem_image.mpr ⟨i, by simp [hi], rfl⟩
  calc ((Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
        distinctCount w (2 * k) ≤ k)).card : ℝ)
      ≤ (((Finset.univ.powersetCard k).biUnion (fun K => Finset.univ.filter
        (fun w : Fin (2 * n) → Fin n => ∀ i : Fin (2 * n), i.val < 2 * k → w i ∈ K))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ K ∈ Finset.univ.powersetCard k, ((Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
        ∀ i : Fin (2 * n), i.val < 2 * k → w i ∈ K)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ = ∑ K ∈ Finset.univ.powersetCard k, (n : ℝ) ^ (2 * n) * ((k : ℝ) / n) ^ (2 * k) := by
        apply Finset.sum_congr rfl
        intro K hK
        rw [count_sub_real hn (2 * k) (by omega), (Finset.mem_powersetCard.mp hK).2]
    _ = _ := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]

theorem small_ratio {n k : ℕ} (hk : 1 ≤ k) (hkn : 4 * k ≤ n) :
    (n.choose k : ℝ) * ((k : ℝ) / n) ^ (2 * k) ≤ 4 / n * (k * (3 / 4 : ℝ) ^ k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hkn' : (4 : ℝ) * ((m + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hkn
  have hkpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hnpos : (0 : ℝ) < n := by linarith
  have hch : ((n.choose (m + 1) : ℕ) : ℝ) ≤ (n : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ) :=
    Nat.choose_le_pow_div (m + 1) n
  have hfac : (((m + 1 : ℕ) : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ) ≤
      Real.exp ((m + 1 : ℕ) : ℝ) :=
    Real.pow_div_factorial_le_exp _ hkpos.le (m + 1)
  have he3 : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith
  have hepos := Real.exp_pos 1
  have hfpos : (0 : ℝ) < ((m + 1).factorial : ℝ) := by positivity
  set k : ℝ := ((m + 1 : ℕ) : ℝ) with hkdef
  have hx : Real.exp 1 * k / n ≤ 3 / 4 := by
    rw [div_le_iff₀ hnpos]
    nlinarith
  have hx0 : 0 ≤ Real.exp 1 * k / n := by positivity
  calc ((n.choose (m + 1) : ℕ) : ℝ) * (k / n) ^ (2 * (m + 1))
      ≤ ((n : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) * (k / n) ^ (2 * (m + 1)) :=
        mul_le_mul_of_nonneg_right hch (by positivity)
    _ = (k ^ (m + 1) / ((m + 1).factorial : ℝ)) * (k / n) ^ (m + 1) := by
        rw [pow_mul', div_pow, div_pow]
        field_simp
    _ ≤ Real.exp k * (k / n) ^ (m + 1) := mul_le_mul_of_nonneg_right hfac (by positivity)
    _ = (Real.exp 1 * k / n) ^ (m + 1) := by
        rw [show Real.exp k = Real.exp 1 ^ (m + 1) by
          rw [← Real.exp_nat_mul, hkdef]
          push_cast
          ring_nf]
        rw [mul_div_assoc, mul_pow]
    _ = (Real.exp 1 * k / n) * (Real.exp 1 * k / n) ^ m := by rw [pow_succ']
    _ ≤ (3 * k / n) * (3 / 4) ^ m := by
        apply mul_le_mul _ (pow_le_pow_left₀ hx0 hx m) (by positivity) (by positivity)
        apply div_le_div_of_nonneg_right _ hnpos.le
        nlinarith
    _ = 4 / n * (k * (3 / 4 : ℝ) ^ (m + 1)) := by
        rw [pow_succ]
        field_simp

theorem geo_sum_le (s : Finset ℕ) : ∑ k ∈ s, (k : ℝ) * (3 / 4 : ℝ) ^ k ≤ 12 := by
  have hr : ‖(3 / 4 : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]
    norm_num
  have h := hasSum_coe_mul_geometric_of_norm_lt_one hr
  have h2 := sum_le_hasSum s (fun k _ => by positivity) h
  calc _ ≤ (3 / 4 : ℝ) / (1 - 3 / 4) ^ 2 := h2
    _ = 12 := by norm_num

theorem small_bad {n : ℕ} (hn : 1 ≤ n) (A : ℕ) (hA : 4 * A ≤ n) :
    ((Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
      ∃ t ∈ Finset.range A, 1 ≤ t ∧ t = 2 * distinctCount w t)).card : ℝ) ≤
      (n : ℝ) ^ (2 * n) * (48 / n) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsub : Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
      ∃ t ∈ Finset.range A, 1 ≤ t ∧ t = 2 * distinctCount w t) ⊆
      (Finset.Icc 1 A).biUnion (fun k => Finset.univ.filter
        (fun w : Fin (2 * n) → Fin n => distinctCount w (2 * k) ≤ k)) := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hw
    obtain ⟨t, htA, ht1, hteq⟩ := hw
    rw [Finset.mem_biUnion]
    refine ⟨distinctCount w t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hteq]
  calc ((Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
        ∃ t ∈ Finset.range A, 1 ≤ t ∧ t = 2 * distinctCount w t)).card : ℝ)
      ≤ (((Finset.Icc 1 A).biUnion (fun k => Finset.univ.filter
        (fun w : Fin (2 * n) → Fin n => distinctCount w (2 * k) ≤ k))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ k ∈ Finset.Icc 1 A, ((Finset.univ.filter
        (fun w : Fin (2 * n) → Fin n => distinctCount w (2 * k) ≤ k)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ k ∈ Finset.Icc 1 A, (n : ℝ) ^ (2 * n) * (4 / n * (k * (3 / 4 : ℝ) ^ k)) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [Finset.mem_Icc] at hk
        calc _ ≤ (n.choose k : ℝ) * ((n : ℝ) ^ (2 * n) * ((k : ℝ) / n) ^ (2 * k)) :=
              small_count hn k (by omega)
          _ = (n : ℝ) ^ (2 * n) * ((n.choose k : ℝ) * ((k : ℝ) / n) ^ (2 * k)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (small_ratio hk.1 (by omega)) (by positivity)
    _ = (n : ℝ) ^ (2 * n) * (4 / n * ∑ k ∈ Finset.Icc 1 A, (k : ℝ) * (3 / 4 : ℝ) ^ k) := by
        rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ (n : ℝ) ^ (2 * n) * (4 / n * 12) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left (geo_sum_le _) (by positivity)
    _ = (n : ℝ) ^ (2 * n) * (48 / n) := by ring

theorem mid_bad {n : ℕ} (hn : 2 ≤ n) (A T1 L : ℕ) (hL : 1 ≤ L) (hAT : A ≤ T1)
    (hT1 : T1 ≤ 2 * n) (a : ℝ) (ha : 0 < a)
    (hcond : ∀ t : ℕ, A ≤ t → t ≤ T1 →
      (n : ℝ) * (((n : ℝ) - 1) / n) ^ t + a ≤ n - ((t : ℝ) + L) / 2) :
    ((Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
      ∃ t ∈ Finset.range T1, A ≤ t ∧ t = 2 * distinctCount w t)).card : ℝ) * a ^ 2 ≤
      (((T1 - A) / L + 1 : ℕ) : ℝ) * ((n : ℝ) ^ (2 * n) * n) := by
  have hsub : Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
      ∃ t ∈ Finset.range T1, A ≤ t ∧ t = 2 * distinctCount w t) ⊆
      (Finset.range ((T1 - A) / L + 1)).biUnion (fun j => Finset.univ.filter
        (fun w : Fin (2 * n) → Fin n => 2 * distinctCount w (A + j * L) < A + j * L + L)) := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hw
    obtain ⟨t, htT, hAt, hteq⟩ := hw
    rw [Finset.mem_biUnion]
    have hq1 : (t - A) / L * L ≤ t - A := Nat.div_mul_le_self (t - A) L
    have hq2 : t - A < (t - A) / L * L + L := Nat.lt_div_mul_add (by omega)
    have hq3 : (t - A) / L ≤ (T1 - A) / L := Nat.div_le_div_right (by omega)
    refine ⟨(t - A) / L, Finset.mem_range.mpr (by omega), ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hmono := dc_mono w (show A + (t - A) / L * L ≤ t by omega)
    generalize (t - A) / L * L = P at hq1 hq2 hmono ⊢
    omega
  have hgrid : ∀ j ∈ Finset.range ((T1 - A) / L + 1),
      ((Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
        2 * distinctCount w (A + j * L) < A + j * L + L)).card : ℝ) * a ^ 2 ≤
        (n : ℝ) ^ (2 * n) * n := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hj1 : j * L ≤ (T1 - A) / L * L := Nat.mul_le_mul_right L (by omega)
    have hj2 : (T1 - A) / L * L ≤ T1 - A := Nat.div_mul_le_self (T1 - A) L
    have ht' : A + j * L ≤ T1 := by omega
    have hc := hcond (A + j * L) (by omega) ht'
    exact low_event hn (A + j * L) L (by omega) a ha (by push_cast at hc ⊢; linarith)
  calc ((Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
        ∃ t ∈ Finset.range T1, A ≤ t ∧ t = 2 * distinctCount w t)).card : ℝ) * a ^ 2
      ≤ (∑ j ∈ Finset.range ((T1 - A) / L + 1), ((Finset.univ.filter
        (fun w : Fin (2 * n) → Fin n =>
          2 * distinctCount w (A + j * L) < A + j * L + L)).card : ℝ)) * a ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg a)
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ = ∑ j ∈ Finset.range ((T1 - A) / L + 1), ((Finset.univ.filter
        (fun w : Fin (2 * n) → Fin n =>
          2 * distinctCount w (A + j * L) < A + j * L + L)).card : ℝ) * a ^ 2 :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ j ∈ Finset.range ((T1 - A) / L + 1), (n : ℝ) ^ (2 * n) * n := Finset.sum_le_sum hgrid
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem card_fun_eq {n : ℕ} :
    ((Fintype.card (Fin (2 * n) → Fin n) : ℕ) : ℝ) = (n : ℝ) ^ (2 * n) := by
  simp

theorem sum_final_upper {n : ℕ} (hn : 1 ≤ n) (T0 : ℕ) (hT0 : 1 ≤ T0) :
    ∑ w : Fin (2 * n) → Fin n, (finalN w : ℝ) ≤
      (n : ℝ) ^ (2 * n) * ((T0 : ℝ) / 2) +
        n * ((Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
          T0 < 2 * distinctCount w T0)).card : ℝ) := by
  have hpt : ∀ w : Fin (2 * n) → Fin n, (finalN w : ℝ) ≤ (T0 : ℝ) / 2 +
      n * (if T0 < 2 * distinctCount w T0 then (1 : ℝ) else 0) := by
    intro w
    have h2 := two_finalN hn w
    have hs := stop_spec hn w
    have hnn : (0 : ℝ) ≤ n := by positivity
    by_cases hle : stopTime w ≤ T0
    · have h3 : 2 * finalN w ≤ T0 := by omega
      have h4 : (2 * finalN w : ℝ) ≤ T0 := by exact_mod_cast h3
      have h5 : 0 ≤ (n : ℝ) * (if T0 < 2 * distinctCount w T0 then (1 : ℝ) else 0) := by
        split_ifs <;> positivity
      linarith
    · have hlt : T0 < stopTime w := by omega
      have hpos := late_pos hn w T0 hT0 hlt
      rw [if_pos hpos]
      have h3 : finalN w ≤ n := by omega
      have h4 : (finalN w : ℝ) ≤ n := by exact_mod_cast h3
      have h5 : (0 : ℝ) ≤ T0 / 2 := by positivity
      linarith
  calc ∑ w : Fin (2 * n) → Fin n, (finalN w : ℝ)
      ≤ ∑ w : Fin (2 * n) → Fin n, ((T0 : ℝ) / 2 +
        n * (if T0 < 2 * distinctCount w T0 then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum (fun w _ => hpt w)
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, Finset.sum_boole,
          Finset.card_univ, nsmul_eq_mul, card_fun_eq]

theorem sum_final_lower {n : ℕ} (hn : 1 ≤ n) (T1 : ℕ) (hT1 : T1 ≤ 2 * n) :
    (n : ℝ) ^ (2 * n) * ((T1 : ℝ) / 2) -
      n * ((Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
        ∃ t ∈ Finset.range T1, 1 ≤ t ∧ t = 2 * distinctCount w t)).card : ℝ) ≤
      ∑ w : Fin (2 * n) → Fin n, (finalN w : ℝ) := by
  have hpt : ∀ w : Fin (2 * n) → Fin n, (T1 : ℝ) / 2 -
      n * (if ∃ t ∈ Finset.range T1, 1 ≤ t ∧ t = 2 * distinctCount w t then (1 : ℝ) else 0) ≤
      (finalN w : ℝ) := by
    intro w
    have h2 := two_finalN hn w
    have hs := stop_spec hn w
    by_cases hlt : stopTime w < T1
    · rw [if_pos ⟨stopTime w, Finset.mem_range.mpr hlt, hs.1, hs.2.2⟩]
      have h3 : (T1 : ℝ) ≤ 2 * n := by exact_mod_cast hT1
      have h4 : (0 : ℝ) ≤ finalN w := by positivity
      linarith
    · have h3 : T1 ≤ 2 * finalN w := by omega
      have h4 : (T1 : ℝ) ≤ 2 * finalN w := by exact_mod_cast h3
      have h5 : 0 ≤ (n : ℝ) * (if ∃ t ∈ Finset.range T1, 1 ≤ t ∧ t = 2 * distinctCount w t
          then (1 : ℝ) else 0) := by
        split_ifs <;> positivity
      linarith
  calc (n : ℝ) ^ (2 * n) * ((T1 : ℝ) / 2) -
      n * ((Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
        ∃ t ∈ Finset.range T1, 1 ≤ t ∧ t = 2 * distinctCount w t)).card : ℝ)
      = ∑ w : Fin (2 * n) → Fin n, ((T1 : ℝ) / 2 -
        n * (if ∃ t ∈ Finset.range T1, 1 ≤ t ∧ t = 2 * distinctCount w t then (1 : ℝ) else 0)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, Finset.sum_boole,
          Finset.card_univ, nsmul_eq_mul, card_fun_eq]
    _ ≤ _ := Finset.sum_le_sum (fun w _ => hpt w)

theorem upper_est (c η : ℝ) (hc1 : 1 < c) (hgc : gf c = 0) (hη : 0 < η) (hη2 : c + η ≤ 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n → expectedN n / n ≤ (c + η) / 2 + K / n := by
  have hγ := gf_neg c (c + η) hgc (by linarith) (by linarith)
  set γ := -gf (c + η) with hγdef
  have hγpos : 0 < γ := by linarith
  refine ⟨1 / 2 + 16 / γ ^ 2, by positivity, ⌈6 / γ⌉₊ + 2, ?_⟩
  intro n hn
  have hn2 : 2 ≤ n := by omega
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hnpos : (0 : ℝ) < n := by linarith
  have hnγ : 6 ≤ n * γ := by
    have h1 := Nat.le_ceil (6 / γ)
    have h2 : ((⌈6 / γ⌉₊ + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h2
    have h3 : 6 / γ ≤ n := by linarith
    rw [div_le_iff₀ hγpos] at h3
    linarith
  set T0 := ⌈(c + η) * ((n : ℝ) - 1)⌉₊ with hT0def
  have hm1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by linarith
  have hce : 1 < c + η := by linarith
  have hT0ge : (c + η) * ((n : ℝ) - 1) ≤ T0 := Nat.le_ceil _
  have hT0lt : (T0 : ℝ) < (c + η) * ((n : ℝ) - 1) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hT0one : 1 ≤ T0 := by
    have : (1 : ℝ) ≤ T0 := by nlinarith
    exact_mod_cast this
  have hT0le : T0 ≤ 2 * n := by
    have : (T0 : ℝ) ≤ 2 * n := by nlinarith
    exact_mod_cast this
  set x := (T0 : ℝ) / ((n : ℝ) - 1) with hx
  have hxge : c + η ≤ x := by
    rw [hx, le_div_iff₀ (by linarith)]
    exact hT0ge
  have hT0x : (T0 : ℝ) = x * ((n : ℝ) - 1) := by
    rw [hx]
    field_simp
  have hxle : x ≤ 3 := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have hgx : gf x ≤ gf (c + η) := gf_le x (c + η) (by linarith) hxge hγ
  have hmu := mu_ge_exp hn2 T0
  have hexp : -(T0 : ℝ) / ((n : ℝ) - 1) = -x := by
    rw [hx]
    ring
  rw [hexp] at hmu
  have hcond : (n : ℝ) - (T0 : ℝ) / 2 ≤ (n : ℝ) * (((n : ℝ) - 1) / n) ^ T0 - n * γ / 4 := by
    have hgx' : 2 - 2 * Real.exp (-x) - x ≤ -γ := by
      have : gf x ≤ -γ := by rw [hγdef]; linarith
      unfold gf at this
      exact this
    have hex : (2 - x + γ) / 2 ≤ Real.exp (-x) := by linarith
    have hmu2 : (n : ℝ) * ((2 - x + γ) / 2) ≤ (n : ℝ) * Real.exp (-x) :=
      mul_le_mul_of_nonneg_left hex hnpos.le
    rw [hT0x]
    nlinarith
  have hev := high_event hn2 T0 hT0le (n * γ / 4) (by positivity) hcond
  have hsum := sum_final_upper (n := n) (by omega) T0 hT0one
  have hB0 : (0 : ℝ) ≤ ((Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
    T0 < 2 * distinctCount w T0)).card : ℝ) := Nat.cast_nonneg _
  have hT0n : (T0 : ℝ) ≤ (c + η) * n + 1 := by nlinarith
  unfold expectedN
  rw [div_div, div_le_iff₀ (by positivity)]
  have hNpos : (0 : ℝ) < (n : ℝ) ^ (2 * n) := by positivity
  generalize ((Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
    T0 < 2 * distinctCount w T0)).card : ℝ) = B at hev hsum hB0
  generalize (∑ w : Fin (2 * n) → Fin n, (finalN w : ℝ)) = Sm at hsum ⊢
  generalize (n : ℝ) ^ (2 * n) = N at hev hsum hNpos ⊢
  have hBle : B * (n * γ ^ 2) ≤ 16 * N := by
    have h1 : B * (n * γ / 4) ^ 2 = (B * (n * γ ^ 2)) * (n / 16) := by ring
    rw [h1] at hev
    have h2 : (B * (n * γ ^ 2)) * (n / 16) ≤ (16 * N) * (n / 16) := by linarith
    exact le_of_mul_le_mul_right h2 (by positivity)
  have hnB : (n : ℝ) * B ≤ 16 * N / γ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have e1 : (n : ℝ) * B * γ ^ 2 = B * (n * γ ^ 2) := by ring
    rw [e1]
    exact hBle
  have hK : ((c + η) / 2 + (1 / 2 + 16 / γ ^ 2) / n) * (N * n) =
      N * (((c + η) * n + 1) / 2) + 16 * N / γ ^ 2 := by
    field_simp
    ring
  rw [hK]
  have h3 : N * ((T0 : ℝ) / 2) ≤ N * (((c + η) * n + 1) / 2) := by
    apply mul_le_mul_of_nonneg_left _ hNpos.le
    linarith
  linarith

theorem lower_est (c η : ℝ) (hc1 : 1 < c) (hgc : gf c = 0) (hη : 0 < η) (hη2 : η ≤ 1 / 2)
    (hc2 : c ≤ 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n → (c - η) / 2 - K / n ≤ expectedN n / n := by
  have hg1 := gf_pos c (1 / 8) hgc (by norm_num) (by linarith)
  have hg2 := gf_pos c (c - η) hgc (by linarith) (by linarith)
  set m := min (gf (1 / 8)) (gf (c - η)) with hmdef
  have hmpos : 0 < m := lt_min hg1 hg2
  set q := ⌈2 / m⌉₊ + 1 with hqdef
  have hq1 : 1 ≤ q := by omega
  have hqm : 2 ≤ (q : ℝ) * m := by
    have h1 := Nat.le_ceil (2 / m)
    have h2 : (2 / m) ≤ (q : ℝ) := by
      rw [hqdef]
      push_cast
      linarith
    rw [div_le_iff₀ hmpos] at h2
    linarith
  refine ⟨1 / 2 + 48 + 16 * (4 * q + 1) / m ^ 2, by positivity, 2 * q + 8, ?_⟩
  intro n hn
  have hn8 : 8 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hnR : (8 : ℝ) ≤ n := by exact_mod_cast hn8
  have hnpos : (0 : ℝ) < n := by linarith
  have hNpos : (0 : ℝ) < (n : ℝ) ^ (2 * n) := by positivity
  set A := n / 4 with hAdef
  set T1 := ⌊(c - η) * n⌋₊ with hT1def
  set L := n / q with hLdef
  have hA4 : 4 * A ≤ n := by omega
  have hA4' : n ≤ 4 * A + 3 := by omega
  have hT1le : (T1 : ℝ) ≤ (c - η) * n := Nat.floor_le (by nlinarith)
  have hT1gt : (c - η) * n - 1 < T1 := by
    have := Nat.lt_floor_add_one ((c - η) * n)
    linarith
  have hT1le2 : T1 ≤ 2 * n := by
    have : (T1 : ℝ) ≤ 2 * n := by nlinarith
    exact_mod_cast this
  have hAT : A ≤ T1 := by
    have h1 : (A : ℝ) * 4 ≤ n := by exact_mod_cast (by omega : A * 4 ≤ n)
    have h2 : (A : ℝ) < T1 + 1 := by nlinarith
    have h3 : A < T1 + 1 := by exact_mod_cast h2
    omega
  have hqL : n ≤ 2 * (q * L) := by
    have h1 := Nat.div_add_mod n q
    have h2 := Nat.mod_lt n (show q > 0 by omega)
    rw [← hLdef] at h1
    generalize q * L = X at h1 ⊢
    omega
  have hL1 : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · rw [h, mul_zero] at hqL
      omega
    · exact h
  have hLR : (L : ℝ) ≤ n * m / 2 := by
    have h1 : (L : ℝ) ≤ (n : ℝ) / q := Nat.cast_div_le
    have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have h2 : (n : ℝ) / q ≤ n * m / 2 := by
      rw [div_le_div_iff₀ hqpos (by norm_num)]
      nlinarith
    linarith
  have hJ : ((((T1 - A) / L + 1 : ℕ)) : ℝ) ≤ 4 * q + 1 := by
    have hLpos : (0 : ℝ) < L := by exact_mod_cast hL1
    have h1 : (((T1 - A) / L : ℕ) : ℝ) ≤ ((T1 - A : ℕ) : ℝ) / L := Nat.cast_div_le
    have h2 : ((T1 - A : ℕ) : ℝ) ≤ 2 * n := by
      have : T1 - A ≤ 2 * n := by omega
      exact_mod_cast this
    have h3 : (n : ℝ) ≤ 2 * (q * L) := by exact_mod_cast hqL
    have h4 : ((T1 - A : ℕ) : ℝ) / L ≤ 4 * q := by
      rw [div_le_iff₀ hLpos]
      nlinarith
    push_cast
    linarith
  have hcondmid : ∀ t : ℕ, A ≤ t → t ≤ T1 →
      (n : ℝ) * (((n : ℝ) - 1) / n) ^ t + n * m / 4 ≤ n - ((t : ℝ) + L) / 2 := by
    intro t hAt htT
    have htA : (n : ℝ) ≤ 4 * t + 3 := by
      have : n ≤ 4 * t + 3 := by omega
      exact_mod_cast this
    have htT' : (t : ℝ) ≤ (c - η) * n := le_trans (by exact_mod_cast htT) hT1le
    set s := (t : ℝ) / n with hs
    have hts : (t : ℝ) = s * n := by
      rw [hs]
      field_simp
    have hs1 : 1 / 8 ≤ s := by
      rw [hs, le_div_iff₀ hnpos]
      nlinarith
    have hs2 : s ≤ c - η := by
      rw [hs, div_le_iff₀ hnpos]
      linarith
    have hgs := gf_min (1 / 8) (c - η) s (by linarith) hs1 hs2
    rw [← hmdef] at hgs
    unfold gf at hgs
    have hmu := mu_le_exp (by omega : 1 ≤ n) t
    have hexp : -(t : ℝ) / n = -s := by
      rw [hs]
      ring
    rw [hexp] at hmu
    have hmu2 : (n : ℝ) * Real.exp (-s) ≤ n * ((2 - s - m) / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hnpos.le
    rw [hts]
    nlinarith
  have hsmall := small_bad (by omega : 1 ≤ n) A hA4
  have hmid := mid_bad hn2 A T1 L hL1 hAT hT1le2 (n * m / 4) (by positivity) hcondmid
  have hlow := sum_final_lower (by omega : 1 ≤ n) T1 hT1le2
  have hsplit : ((Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
      ∃ t ∈ Finset.range T1, 1 ≤ t ∧ t = 2 * distinctCount w t)).card : ℝ) ≤
      ((Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
        ∃ t ∈ Finset.range A, 1 ≤ t ∧ t = 2 * distinctCount w t)).card : ℝ) +
      ((Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
        ∃ t ∈ Finset.range T1, A ≤ t ∧ t = 2 * distinctCount w t)).card : ℝ) := by
    have hsub : Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
        ∃ t ∈ Finset.range T1, 1 ≤ t ∧ t = 2 * distinctCount w t) ⊆
        Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
          ∃ t ∈ Finset.range A, 1 ≤ t ∧ t = 2 * distinctCount w t) ∪
        Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
          ∃ t ∈ Finset.range T1, A ≤ t ∧ t = 2 * distinctCount w t) := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hw
      obtain ⟨t, htT, ht1, hteq⟩ := hw
      rw [Finset.mem_union]
      by_cases htA : t < A
      · left
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        exact ⟨t, htA, ht1, hteq⟩
      · right
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        exact ⟨t, htT, by omega, hteq⟩
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hS0 : (0 : ℝ) ≤ ((Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
      ∃ t ∈ Finset.range A, 1 ≤ t ∧ t = 2 * distinctCount w t)).card : ℝ) := Nat.cast_nonneg _
  have hM0 : (0 : ℝ) ≤ ((Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
      ∃ t ∈ Finset.range T1, A ≤ t ∧ t = 2 * distinctCount w t)).card : ℝ) := Nat.cast_nonneg _
  have hT1R : (c - η) * n - 1 ≤ (T1 : ℝ) := hT1gt.le
  unfold expectedN
  rw [div_div, le_div_iff₀ (by positivity)]
  have hNpos : (0 : ℝ) < (n : ℝ) ^ (2 * n) := by positivity
  generalize ((Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
    ∃ t ∈ Finset.range A, 1 ≤ t ∧ t = 2 * distinctCount w t)).card : ℝ) = S at hsmall hsplit hS0
  generalize ((Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
    ∃ t ∈ Finset.range T1, A ≤ t ∧ t = 2 * distinctCount w t)).card : ℝ) = M at hmid hsplit hM0
  generalize ((Finset.univ.filter (fun w : Fin (2 * n) → Fin n =>
    ∃ t ∈ Finset.range T1, 1 ≤ t ∧ t = 2 * distinctCount w t)).card : ℝ) = Bd at hsplit hlow
  generalize (∑ w : Fin (2 * n) → Fin n, (finalN w : ℝ)) = Sm at hlow ⊢
  generalize ((((T1 - A) / L + 1 : ℕ)) : ℝ) = J at hJ hmid
  generalize (n : ℝ) ^ (2 * n) = N at hsmall hmid hlow hNpos ⊢
  have hM2 : M * (n * m ^ 2) ≤ 16 * (4 * q + 1) * N := by
    have h1 : M * (n * m / 4) ^ 2 = (M * (n * m ^ 2)) * (n / 16) := by ring
    rw [h1] at hmid
    have h2 : J * (N * n) ≤ (4 * q + 1) * (N * n) :=
      mul_le_mul_of_nonneg_right hJ (by positivity)
    have h3 : (M * (n * m ^ 2)) * (n / 16) ≤ (16 * (4 * q + 1) * N) * (n / 16) := by
      have e1 : (16 * (4 * q + 1) * N) * (n / 16) = (4 * q + 1) * (N * n) := by ring
      rw [e1]
      linarith
    exact le_of_mul_le_mul_right h3 (by positivity)
  have hnM : (n : ℝ) * M ≤ 16 * (4 * q + 1) * N / m ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have e1 : (n : ℝ) * M * m ^ 2 = M * (n * m ^ 2) := by ring
    rw [e1]
    exact hM2
  have hS2 : (n : ℝ) * S ≤ 48 * N := by
    have h1 : (n : ℝ) * (N * (48 / n)) = 48 * N := by
      field_simp
    have h2 : (n : ℝ) * S ≤ (n : ℝ) * (N * (48 / n)) := mul_le_mul_of_nonneg_left hsmall hnpos.le
    linarith
  have hK : ((c - η) / 2 - (1 / 2 + 48 + 16 * (4 * q + 1) / m ^ 2) / n) * (N * n) =
      N * (((c - η) * n - 1) / 2) - 48 * N - 16 * (4 * q + 1) * N / m ^ 2 := by
    field_simp
    ring
  rw [hK]
  have h3 : N * (((c - η) * n - 1) / 2) ≤ N * ((T1 : ℝ) / 2) := by
    apply mul_le_mul_of_nonneg_left _ hNpos.le
    linarith
  have h4 : (n : ℝ) * Bd ≤ n * S + n * M := by
    have := mul_le_mul_of_nonneg_left hsplit hnpos.le
    linarith
  linarith

end OMA.P_mo_456826

theorem OMA.solution : type_of% @OMA.S_mo_456826.main := by
  obtain ⟨c, hc1, hc2, hceq⟩ := OMA.P_mo_456826.exists_c
  refine ⟨c, by linarith, hceq, ?_⟩
  have hgc : OMA.P_mo_456826.gf c = 0 := by
    unfold OMA.P_mo_456826.gf
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η := min ε (min (2 - c) (1 / 2)) with hηdef
  have hη0 : 0 < η := lt_min hε (lt_min (by linarith) (by norm_num))
  have hηε : η ≤ ε := min_le_left _ _
  have hη2 : η ≤ 2 - c := le_trans (min_le_right _ _) (min_le_left _ _)
  have hη3 : η ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  obtain ⟨K1, hK1, N1, hup⟩ := OMA.P_mo_456826.upper_est c η hc1 hgc hη0 (by linarith)
  obtain ⟨K2, hK2, N2, hlow⟩ := OMA.P_mo_456826.lower_est c η hc1 hgc hη0 hη3 hc2.le
  obtain ⟨N3, hN3⟩ := exists_nat_gt ((K1 + K2 + 1) * 2 / ε)
  refine ⟨max (max N1 N2) N3, ?_⟩
  intro n hn
  have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : N3 ≤ n := le_trans (le_max_right _ _) hn
  have hn3R : (N3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hpos : 0 < (K1 + K2 + 1) * 2 / ε := by positivity
  have hnpos : (0 : ℝ) < n := by linarith
  have hbig : (K1 + K2 + 1) * 2 < ε * n := by
    have h1 : (K1 + K2 + 1) * 2 / ε < n := by linarith
    rw [div_lt_iff₀ hε] at h1
    linarith
  have hK1n : K1 / n < ε / 2 := by
    rw [div_lt_iff₀ hnpos]
    nlinarith
  have hK2n : K2 / n < ε / 2 := by
    rw [div_lt_iff₀ hnpos]
    nlinarith
  have hu := hup n hn1
  have hl := hlow n hn2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

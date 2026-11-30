import OMAStatements.S_mo_185330
import Mathlib

open OMA.S_mo_185330

theorem OMA.mo185330_rev (n k : ℕ) (x : Fin n → ℝ) (h : n < k + zeros n x) :
    sigma n k x = 0 := by
  unfold sigma
  apply Finset.sum_eq_zero
  intro s hs
  rw [Finset.mem_powersetCard] at hs
  have hne : (s ∩ Finset.univ.filter (fun i => x i = 0)).Nonempty := by
    apply Finset.inter_nonempty_of_card_lt_card_add_card (Finset.subset_univ _)
      (Finset.subset_univ _)
    rw [Finset.card_univ, Fintype.card_fin, hs.2]
    exact h
  obtain ⟨i, hi⟩ := hne
  rw [Finset.mem_inter, Finset.mem_filter] at hi
  exact Finset.prod_eq_zero hi.1 hi.2.2

theorem OMA.mo185330_cnt (n : ℕ) (x : Fin n → ℝ) (T : Finset (Fin n)) (hT : ∀ i ∈ T, x i = 0) :
    T.card ≤ zeros n x :=
  Finset.card_le_card (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT i hi⟩)

theorem OMA.mo185330_e2 (x : Fin 2 → ℝ) :
    sigma 2 1 x = x 0 + x 1 ∧ sigma 2 2 x = x 0 * x 1 := by
  unfold sigma
  simp only [← Finset.esymm_map_val, Fin.univ_val_map]
  rw [show List.ofFn x = [x 0, x 1] from rfl]
  simp only [← Multiset.cons_coe, Multiset.coe_nil]
  simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.powersetCard_zero_left,
    Multiset.powersetCard_zero_right, Multiset.map_add, Multiset.map_map, Multiset.map_cons,
    Multiset.map_zero, Multiset.sum_add, Multiset.sum_cons, Multiset.sum_zero, Multiset.prod_cons,
    Multiset.prod_zero, Multiset.map_singleton, Multiset.sum_singleton, Function.comp_apply]
  constructor <;> ring

theorem OMA.mo185330_e3 (x : Fin 3 → ℝ) :
    sigma 3 1 x = x 0 + x 1 + x 2 ∧ sigma 3 2 x = x 0 * x 1 + x 0 * x 2 + x 1 * x 2 ∧
      sigma 3 3 x = x 0 * x 1 * x 2 := by
  unfold sigma
  simp only [← Finset.esymm_map_val, Fin.univ_val_map]
  rw [show List.ofFn x = [x 0, x 1, x 2] from rfl]
  simp only [← Multiset.cons_coe, Multiset.coe_nil]
  simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.powersetCard_zero_left,
    Multiset.powersetCard_zero_right, Multiset.map_add, Multiset.map_map, Multiset.map_cons,
    Multiset.map_zero, Multiset.sum_add, Multiset.sum_cons, Multiset.sum_zero, Multiset.prod_cons,
    Multiset.prod_zero, Multiset.map_singleton, Multiset.sum_singleton, Function.comp_apply]
  refine ⟨by ring, by ring, by ring⟩

theorem OMA.mo185330_e4 (x : Fin 4 → ℝ) :
    sigma 4 1 x = x 0 + x 1 + x 2 + x 3 ∧
    sigma 4 2 x = x 0 * x 1 + x 0 * x 2 + x 0 * x 3 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3 ∧
    sigma 4 3 x = x 0 * x 1 * x 2 + x 0 * x 1 * x 3 + x 0 * x 2 * x 3 + x 1 * x 2 * x 3 ∧
    sigma 4 4 x = x 0 * x 1 * x 2 * x 3 := by
  unfold sigma
  simp only [← Finset.esymm_map_val, Fin.univ_val_map]
  rw [show List.ofFn x = [x 0, x 1, x 2, x 3] from rfl]
  simp only [← Multiset.cons_coe, Multiset.coe_nil]
  simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.powersetCard_zero_left,
    Multiset.powersetCard_zero_right, Multiset.map_add, Multiset.map_map, Multiset.map_cons,
    Multiset.map_zero, Multiset.sum_add, Multiset.sum_cons, Multiset.sum_zero, Multiset.prod_cons,
    Multiset.prod_zero, Multiset.map_singleton, Multiset.sum_singleton, Function.comp_apply]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem OMA.mo185330_sq2 (a b : ℝ) (h1 : a + b = 0) (h2 : a * b = 0) : a = 0 ∧ b = 0 := by
  have hs : a ^ 2 + b ^ 2 = 0 := by linear_combination (a + b) * h1 - 2 * h2
  have ha : a ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  have hb : b ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  exact ⟨pow_eq_zero_iff (by norm_num) |>.mp ha, pow_eq_zero_iff (by norm_num) |>.mp hb⟩

theorem OMA.mo185330_sq3 (a b c : ℝ) (h1 : a + b + c = 0) (h2 : a * b + a * c + b * c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hs : a ^ 2 + b ^ 2 + c ^ 2 = 0 := by linear_combination (a + b + c) * h1 - 2 * h2
  have ha : a ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have hb : b ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have hc : c ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  exact ⟨pow_eq_zero_iff (by norm_num) |>.mp ha, pow_eq_zero_iff (by norm_num) |>.mp hb,
    pow_eq_zero_iff (by norm_num) |>.mp hc⟩

theorem OMA.mo185330_sq4 (a b c d : ℝ) (h1 : a + b + c + d = 0)
    (h2 : a * b + a * c + a * d + b * c + b * d + c * d = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hs : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 0 := by
    linear_combination (a + b + c + d) * h1 - 2 * h2
  have ha : a ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
  have hb : b ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
  have hc : c ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
  have hd : d ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
  exact ⟨pow_eq_zero_iff (by norm_num) |>.mp ha, pow_eq_zero_iff (by norm_num) |>.mp hb,
    pow_eq_zero_iff (by norm_num) |>.mp hc, pow_eq_zero_iff (by norm_num) |>.mp hd⟩

/-- Two of three numbers vanish when their second and third elementary functions do. -/
theorem OMA.mo185330_p3 (a b c : ℝ) (h2 : a * b + a * c + b * c = 0) (h3 : a * b * c = 0) :
    (a = 0 ∧ b = 0) ∨ (a = 0 ∧ c = 0) ∨ (b = 0 ∧ c = 0) := by
  rcases mul_eq_zero.mp h3 with h | hc
  · rcases mul_eq_zero.mp h with ha | hb
    · subst ha
      have : b * c = 0 := by linarith
      rcases mul_eq_zero.mp this with hb | hc
      · exact Or.inl ⟨rfl, hb⟩
      · exact Or.inr (Or.inl ⟨rfl, hc⟩)
    · subst hb
      have : a * c = 0 := by linarith
      rcases mul_eq_zero.mp this with ha | hc
      · exact Or.inl ⟨ha, rfl⟩
      · exact Or.inr (Or.inr ⟨rfl, hc⟩)
  · subst hc
    have : a * b = 0 := by linarith
    rcases mul_eq_zero.mp this with ha | hb
    · exact Or.inr (Or.inl ⟨ha, rfl⟩)
    · exact Or.inr (Or.inr ⟨hb, rfl⟩)

/-- The product of four numbers vanishes when their second and third elementary functions do. -/
theorem OMA.mo185330_p4 (a b c d : ℝ)
    (h2 : a * b + a * c + a * d + b * c + b * d + c * d = 0)
    (h3 : a * b * c + a * b * d + a * c * d + b * c * d = 0) : a * b * c * d = 0 := by
  have key : (b * c * d) ^ 2 + (a * c * d) ^ 2 + (a * b * d) ^ 2 + (a * b * c) ^ 2 = 0 := by
    linear_combination (a * b * c + a * b * d + a * c * d + b * c * d) * h3
      - 2 * (a * b * c * d) * h2
  have h : (b * c * d) ^ 2 = 0 := by
    nlinarith [sq_nonneg (b * c * d), sq_nonneg (a * c * d), sq_nonneg (a * b * d),
      sq_nonneg (a * b * c)]
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
  rw [show a * b * c * d = a * (b * c * d) by ring, this, mul_zero]

theorem OMA.mo185330_f2 (x : Fin 2 → ℝ) (h1 : sigma 2 1 x = 0) (h2 : sigma 2 2 x = 0) :
    2 ≤ zeros 2 x := by
  obtain ⟨e1, e2⟩ := OMA.mo185330_e2 x
  rw [e1] at h1
  rw [e2] at h2
  obtain ⟨a, b⟩ := OMA.mo185330_sq2 _ _ h1 h2
  refine le_trans (le_of_eq (by rfl)) (OMA.mo185330_cnt 2 x Finset.univ ?_)
  intro i _
  fin_cases i <;> assumption

theorem OMA.mo185330_f31 (x : Fin 3 → ℝ) (h1 : sigma 3 1 x = 0) (h2 : sigma 3 2 x = 0) :
    3 ≤ zeros 3 x := by
  obtain ⟨e1, e2, e3⟩ := OMA.mo185330_e3 x
  rw [e1] at h1
  rw [e2] at h2
  obtain ⟨a, b, c⟩ := OMA.mo185330_sq3 _ _ _ h1 h2
  refine le_trans (le_of_eq (by rfl)) (OMA.mo185330_cnt 3 x Finset.univ ?_)
  intro i _
  fin_cases i <;> assumption

theorem OMA.mo185330_f32 (x : Fin 3 → ℝ) (h2 : sigma 3 2 x = 0) (h3 : sigma 3 3 x = 0) :
    2 ≤ zeros 3 x := by
  obtain ⟨e1, e2, e3⟩ := OMA.mo185330_e3 x
  rw [e2] at h2
  rw [e3] at h3
  rcases OMA.mo185330_p3 _ _ _ h2 h3 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact le_trans (le_of_eq (by rfl)) (OMA.mo185330_cnt 3 x {0, 1} (by
      intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> assumption))
  · exact le_trans (le_of_eq (by rfl)) (OMA.mo185330_cnt 3 x {0, 2} (by
      intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> assumption))
  · exact le_trans (le_of_eq (by rfl)) (OMA.mo185330_cnt 3 x {1, 2} (by
      intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> assumption))

theorem OMA.mo185330_f41 (x : Fin 4 → ℝ) (h1 : sigma 4 1 x = 0) (h2 : sigma 4 2 x = 0) :
    4 ≤ zeros 4 x := by
  obtain ⟨e1, e2, e3, e4⟩ := OMA.mo185330_e4 x
  rw [e1] at h1
  rw [e2] at h2
  obtain ⟨a, b, c, d⟩ := OMA.mo185330_sq4 _ _ _ _ h1 h2
  refine le_trans (le_of_eq (by rfl)) (OMA.mo185330_cnt 4 x Finset.univ ?_)
  intro i _
  fin_cases i <;> assumption

theorem OMA.mo185330_f42 (x : Fin 4 → ℝ) (h2 : sigma 4 2 x = 0) (h3 : sigma 4 3 x = 0) :
    3 ≤ zeros 4 x := by
  obtain ⟨e1, e2, e3, e4⟩ := OMA.mo185330_e4 x
  rw [e2] at h2
  rw [e3] at h3
  have h4 := OMA.mo185330_p4 _ _ _ _ h2 h3
  have hz : x 0 = 0 ∨ x 1 = 0 ∨ x 2 = 0 ∨ x 3 = 0 := by
    rcases mul_eq_zero.mp h4 with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  rcases hz with z | z | z | z
  · rw [z] at h2 h3
    have h2' : x 1 * x 2 + x 1 * x 3 + x 2 * x 3 = 0 := by linarith
    have h3' : x 1 * x 2 * x 3 = 0 := by linarith
    rcases OMA.mo185330_p3 _ _ _ h2' h3' with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact le_trans (le_of_eq (by rfl)) (OMA.mo185330_cnt 4 x {0, 1, 2} (by
        intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> assumption))
    · exact le_trans (le_of_eq (by rfl)) (OMA.mo185330_cnt 4 x {0, 1, 3} (by
        intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> assumption))
    · exact le_trans (le_of_eq (by rfl)) (OMA.mo185330_cnt 4 x {0, 2, 3} (by
        intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> assumption))
  · rw [z] at h2 h3
    have h2' : x 0 * x 2 + x 0 * x 3 + x 2 * x 3 = 0 := by linarith
    have h3' : x 0 * x 2 * x 3 = 0 := by linarith
    rcases OMA.mo185330_p3 _ _ _ h2' h3' with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact le_trans (le_of_eq (by rfl)) (OMA.mo185330_cnt 4 x {0, 1, 2} (by
        intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> assumption))
    · exact le_trans (le_of_eq (by rfl)) (OMA.mo185330_cnt 4 x {0, 1, 3} (by
        intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> assumption))
    · exact le_trans (le_of_eq (by rfl)) (OMA.mo185330_cnt 4 x {1, 2, 3} (by
        intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> assumption))
  · rw [z] at h2 h3
    have h2' : x 0 * x 1 + x 0 * x 3 + x 1 * x 3 = 0 := by linarith
    have h3' : x 0 * x 1 * x 3 = 0 := by linarith
    rcases OMA.mo185330_p3 _ _ _ h2' h3' with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact le_trans (le_of_eq (by rfl)) (OMA.mo185330_cnt 4 x {0, 1, 2} (by
        intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> assumption))
    · exact le_trans (le_of_eq (by rfl)) (OMA.mo185330_cnt 4 x {0, 2, 3} (by
        intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> assumption))
    · exact le_trans (le_of_eq (by rfl)) (OMA.mo185330_cnt 4 x {1, 2, 3} (by
        intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> assumption))
  · rw [z] at h2 h3
    have h2' : x 0 * x 1 + x 0 * x 2 + x 1 * x 2 = 0 := by linarith
    have h3' : x 0 * x 1 * x 2 = 0 := by linarith
    rcases OMA.mo185330_p3 _ _ _ h2' h3' with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact le_trans (le_of_eq (by rfl)) (OMA.mo185330_cnt 4 x {0, 1, 3} (by
        intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> assumption))
    · exact le_trans (le_of_eq (by rfl)) (OMA.mo185330_cnt 4 x {0, 2, 3} (by
        intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> assumption))
    · exact le_trans (le_of_eq (by rfl)) (OMA.mo185330_cnt 4 x {1, 2, 3} (by
        intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> assumption))

theorem OMA.mo185330_f43 (x : Fin 4 → ℝ) (h3 : sigma 4 3 x = 0) (h4 : sigma 4 4 x = 0) :
    2 ≤ zeros 4 x := by
  obtain ⟨e1, e2, e3, e4⟩ := OMA.mo185330_e4 x
  rw [e3] at h3
  rw [e4] at h4
  have pair : ∀ i j : Fin 4, i ≠ j → x i = 0 → x j = 0 → 2 ≤ zeros 4 x := by
    intro i j hij hi hj
    refine le_trans (le_of_eq ?_) (OMA.mo185330_cnt 4 x {i, j} (by
      intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl <;> assumption))
    rw [Finset.card_pair hij]
  rcases mul_eq_zero.mp h4 with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rw [h] at h3
        have : x 1 * x 2 * x 3 = 0 := by linarith
        rcases mul_eq_zero.mp this with g | g
        · rcases mul_eq_zero.mp g with g | g
          · exact pair 0 1 (by decide) h g
          · exact pair 0 2 (by decide) h g
        · exact pair 0 3 (by decide) h g
      · rw [h] at h3
        have : x 0 * x 2 * x 3 = 0 := by linarith
        rcases mul_eq_zero.mp this with g | g
        · rcases mul_eq_zero.mp g with g | g
          · exact pair 1 0 (by decide) h g
          · exact pair 1 2 (by decide) h g
        · exact pair 1 3 (by decide) h g
    · rw [h] at h3
      have : x 0 * x 1 * x 3 = 0 := by linarith
      rcases mul_eq_zero.mp this with g | g
      · rcases mul_eq_zero.mp g with g | g
        · exact pair 2 0 (by decide) h g
        · exact pair 2 1 (by decide) h g
      · exact pair 2 3 (by decide) h g
  · rw [h] at h3
    have : x 0 * x 1 * x 2 = 0 := by linarith
    rcases mul_eq_zero.mp this with g | g
    · rcases mul_eq_zero.mp g with g | g
      · exact pair 3 0 (by decide) h g
      · exact pair 3 1 (by decide) h g
    · exact pair 3 2 (by decide) h g

theorem OMA.solution : type_of% @OMA.S_mo_185330.main := by
  intro n hn k hk1 hk2 x
  constructor
  · rintro ⟨h1, h2⟩
    have hk3 : k < n := by omega
    interval_cases n <;> interval_cases k <;>
      first
      | exact OMA.mo185330_f2 x h1 h2
      | exact OMA.mo185330_f31 x h1 h2
      | exact OMA.mo185330_f32 x h1 h2
      | exact OMA.mo185330_f41 x h1 h2
      | exact OMA.mo185330_f42 x h1 h2
      | exact OMA.mo185330_f43 x h1 h2
  · intro h
    exact ⟨OMA.mo185330_rev n k x (by omega), OMA.mo185330_rev n (k + 1) x (by omega)⟩

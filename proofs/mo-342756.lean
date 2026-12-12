import OMAStatements.S_mo_342756
import Mathlib
open OMA.S_mo_342756 Finset

theorem OMA.S_mo_342756.dec_iff : ∀ (n m : ℕ) (t : Fin n → ℕ),
    t ∈ decTuples n m ↔ (∀ i, t i ≤ m) ∧ (∀ i j : Fin n, i ≤ j → t j ≤ t i)
  | 0, m, t => by
    simp only [decTuples, Finset.mem_singleton]
    constructor
    · intro _; exact ⟨fun i => i.elim0, fun i => i.elim0⟩
    · intro _; funext i; exact i.elim0
  | n + 1, m, t => by
    simp only [decTuples, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨a, ha, s, hs, rfl⟩
      rw [OMA.S_mo_342756.dec_iff n a s] at hs
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
        · simp only [Fin.cons_zero]; omega
        · simp only [Fin.cons_succ]; exact le_trans (hs.1 i) (by omega)
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · have : i = 0 := Fin.le_zero_iff.mp hij
          subst this; exact le_rfl
        · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
          · simp only [Fin.cons_zero, Fin.cons_succ]; exact hs.1 j'
          · simp only [Fin.cons_succ]; exact hs.2 i' j' (Fin.succ_le_succ_iff.mp hij)
    · rintro ⟨h1, h2⟩
      refine ⟨t 0, by have := h1 0; omega, Fin.tail t, ?_, Fin.cons_self_tail t⟩
      rw [OMA.S_mo_342756.dec_iff n (t 0)]
      exact ⟨fun i => h2 0 i.succ (Fin.le_def.mpr (by simp)),
        fun i j hij => h2 i.succ j.succ (Fin.succ_le_succ_iff.mpr hij)⟩

theorem OMA.S_mo_342756.slice_iff (n m : ℕ) (v : Fin (n + 1) → ℤ) :
    v ∈ hilbertSlice n m ↔ v 0 = 1 ∧ (∀ i : Fin n, 0 ≤ v i.succ) ∧ (∀ i : Fin n, v i.succ ≤ m) ∧
      (∀ i j : Fin n, i ≤ j → v j.succ ≤ v i.succ) := by
  simp only [hilbertSlice, Finset.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [OMA.S_mo_342756.dec_iff] at ht
    simp only [Fin.cons_zero, Fin.cons_succ]
    exact ⟨by simp, fun i => by positivity, fun i => by exact_mod_cast ht.1 i,
      fun i j hij => by exact_mod_cast ht.2 i j hij⟩
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨fun i => (v i.succ).toNat, ?_, ?_⟩
    · rw [OMA.S_mo_342756.dec_iff]
      exact ⟨fun i => by have := h2 i; omega, fun i j hij => by have := h3 i j hij; omega⟩
    · funext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
      · simp [h0]
      · simp only [Fin.cons_succ]; exact Int.toNat_of_nonneg (h1 i)

theorem OMA.S_mo_342756.pointed (n m : ℕ) (v : Fin (n + 1) → ℤ) (hv : InDualCone n m v)
    (h0 : v 0 = 0) : v = 0 := by
  funext i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
  · simpa using h0
  · have a := hv.2.1 i
    have b := hv.2.2.1 i
    rw [h0, mul_zero] at b
    simp only [Pi.zero_apply]; omega

theorem OMA.S_mo_342756.slice_cone (n m : ℕ) (v : Fin (n + 1) → ℤ) :
    v ∈ hilbertSlice n m ↔ InDualCone n m v ∧ v 0 = 1 := by
  rw [OMA.S_mo_342756.slice_iff]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨⟨by rw [h0]; norm_num, h1, fun i => by rw [h0, mul_one]; exact h2 i, h3⟩, h0⟩
  · rintro ⟨⟨-, h1, h2, h3⟩, h0⟩
    exact ⟨h0, h1, fun i => by have := h2 i; rw [h0, mul_one] at this; exact this, h3⟩

theorem OMA.S_mo_342756.hockey (n : ℕ) : ∀ m : ℕ,
    ∑ a ∈ range (m + 1), (a + n).choose n = (m + n + 1).choose (n + 1)
  | 0 => by simp
  | m + 1 => by
    rw [sum_range_succ, OMA.S_mo_342756.hockey n m, show m + 1 + n + 1 = (m + n + 1) + 1 by omega,
      Nat.choose_succ_succ (m + n + 1) n, show m + 1 + n = m + n + 1 by omega]
    ring

theorem OMA.S_mo_342756.card_dec : ∀ n m : ℕ, (decTuples n m).card = (m + n).choose n
  | 0, m => by simp [decTuples]
  | n + 1, m => by
    rw [decTuples, card_biUnion]
    · have : ∀ a ∈ range (m + 1), ((decTuples n a).image (Fin.cons (α := fun _ => ℕ) a)).card = (a + n).choose n :=
        fun a _ => by
          rw [card_image_of_injective _ (Fin.cons_right_injective (α := fun _ => ℕ) a),
            OMA.S_mo_342756.card_dec n a]
      rw [sum_congr rfl this, OMA.S_mo_342756.hockey, Nat.add_assoc m n 1]
    · intro a _ b _ hab
      refine Finset.disjoint_left.mpr (fun t ht1 ht2 => hab ?_)
      simp only [Finset.mem_image] at ht1 ht2
      obtain ⟨s1, -, rfl⟩ := ht1
      obtain ⟨s2, -, h2⟩ := ht2
      have := congrFun h2 0
      simpa using this.symm

theorem OMA.S_mo_342756.card_slice (n m : ℕ) : (hilbertSlice n m).card = (m + n).choose n := by
  rw [hilbertSlice, card_image_of_injective, OMA.S_mo_342756.card_dec]
  intro s t h
  funext i
  have := congrFun h i.succ
  simpa using this

theorem OMA.S_mo_342756.two_pow_le : ∀ n : ℕ, 2 ^ n ≤ (2 * n).choose n
  | 0 => by simp
  | n + 1 => by
    have ih := OMA.S_mo_342756.two_pow_le n
    have h := Nat.succ_mul_centralBinom_succ n
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
    have h2 : (n + 1) * (2 * (2 * n).choose n) ≤ (n + 1) * (2 * (n + 1)).choose (n + 1) := by
      rw [h]; nlinarith
    have h3 := Nat.le_of_mul_le_mul_left h2 (Nat.succ_pos n)
    rw [pow_succ]; omega

theorem OMA.S_mo_342756.tel1 (y B : ℕ → ℚ) (m : ℚ)
    (hB : ∀ i, B i = if i = 0 then y 0 - y (i + 1) / m else (y i - y (i + 1)) / m) :
    ∀ N : ℕ, ∑ i ∈ range (N + 1), B i = y 0 - y (N + 1) / m
  | 0 => by simp [hB]
  | N + 1 => by
    rw [sum_range_succ, OMA.S_mo_342756.tel1 y B m hB N, hB (N + 1), if_neg (by omega)]
    ring

theorem OMA.S_mo_342756.tel2 (y B : ℕ → ℚ) (m : ℚ) (hm : m ≠ 0)
    (hB : ∀ i, B i = if i = 0 then y 0 - y (i + 1) / m else (y i - y (i + 1)) / m)
    (j : ℕ) (hj : 1 ≤ j) : ∀ N : ℕ,
    ∑ i ∈ range (N + 1), B i * (if j = 0 then 1 else if j ≤ i then m else 0) =
      if j ≤ N then y j - y (N + 1) else 0
  | 0 => by
    rw [sum_range_one, hB 0]
    simp only [show ¬ j ≤ 0 by omega, show j ≠ 0 by omega, if_false, mul_zero]
  | N + 1 => by
    rw [sum_range_succ, OMA.S_mo_342756.tel2 y B m hm hB j hj N, hB (N + 1)]
    have hN : N + 1 ≠ 0 := by omega
    have hj0 : j ≠ 0 := by omega
    by_cases h : j ≤ N
    · have h' : j ≤ N + 1 := by omega
      simp only [hN, hj0, h, h', if_true, if_false]
      rw [div_mul_cancel₀ _ hm]; ring
    · by_cases h' : j = N + 1
      · subst h'
        simp only [hN, h, le_refl, if_true, if_false]
        rw [div_mul_cancel₀ _ hm]; ring
      · have h'' : ¬ j ≤ N + 1 := by omega
        simp only [hN, hj0, h, h'', if_true, if_false]; ring

/-- Rays r_k are triangular hence independent; barycentric weights telescope; integral points of
the polytope / cone slice are exactly Fin.cons 1 of decreasing tuples in [0,m], counted by the
hockey-stick identity; slice points are irreducible since the cone is pointed in v₀, so any
generating set contains them; growth follows from central binomial bounds. -/
theorem OMA.solution : type_of% @OMA.S_mo_342756.main := by
  have cardn : ∀ n, (hilbertSlice n n).card = (2 * n).choose n := fun n => by
    rw [OMA.S_mo_342756.card_slice, two_mul]
  refine ⟨fun n m hm => ⟨fun k => ?_, fun c hc => ?_, fun x hP => ?_, fun v => ?_⟩,
    fun n m hm => ⟨OMA.S_mo_342756.pointed n m, OMA.S_mo_342756.slice_cone n m, fun v hv => ?_,
      fun G hG hgen => ?_⟩, fun n m => by rw [OMA.S_mo_342756.card_slice],
    ⟨fun n => ⟨by rw [cardn]; exact OMA.S_mo_342756.two_pow_le n,
      by rw [cardn]; exact Nat.four_pow_le_two_mul_add_one_mul_central_binom n⟩, fun C k => ?_⟩⟩
  -- rays in cone
  · refine ⟨by simp [rayGen], fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
    · simp only [rayGen, Fin.succ_ne_zero, if_false]; split_ifs <;> simp
    · simp only [rayGen, Fin.succ_ne_zero, ↓reduceIte, mul_one]; split_ifs <;> simp
    · simp only [rayGen, Fin.succ_ne_zero, if_false]
      have : i.succ ≤ j.succ := Fin.succ_le_succ_iff.mpr hij
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd (le_trans this h1) h2
      · simp
      · exact le_rfl
  -- independence
  · have rg : ∀ k j : Fin (n + 1), (rayGen n m k j : ℚ) =
        if j.val = 0 then 1 else if j.val ≤ k.val then (m : ℚ) else 0 := by
      intro k j
      unfold rayGen
      by_cases h0 : j = 0
      · simp [h0]
      · have h0' : j.val ≠ 0 := fun h => h0 (Fin.ext h)
        simp only [h0, h0', if_false, Fin.le_def]
        split_ifs <;> simp
    have hm' : (1 : ℚ) ≤ m := by exact_mod_cast hm
    have key : ∀ t, ∀ k : Fin (n + 1), n - k.val = t → c k = 0 := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        intro k hk
        have hz : ∀ k' : Fin (n + 1), k.val < k'.val → c k' = 0 :=
          fun k' hlt => ih (n - k'.val) (by omega) k' rfl
        have e := hc k
        rw [sum_eq_single k] at e
        · rw [rg] at e
          simp only [le_refl, if_true] at e
          split_ifs at e with h0
          · simpa using e
          · rcases mul_eq_zero.mp e with h | h
            · exact h
            · exfalso; linarith
        · intro b _ hb
          have hb' : b.val ≠ k.val := fun h => hb (Fin.ext h)
          rcases lt_or_gt_of_ne hb' with h | h
          · rw [rg]
            have : k.val ≠ 0 := by omega
            simp only [this, if_false]
            rw [if_neg (by omega), mul_zero]
          · rw [hz b h, zero_mul]
        · intro h; exact absurd (mem_univ k) h
    exact fun k => key _ k rfl
  -- barycentric
  · obtain ⟨p0, p1, p2, p3, p4⟩ := hP
    have hmq : (0 : ℚ) < m := by exact_mod_cast hm
    obtain ⟨y, hy1, hy2⟩ : ∃ y : ℕ → ℚ, (∀ i (h : i < n + 1), y i = x ⟨i, h⟩) ∧
        (∀ i, n + 1 ≤ i → y i = 0) :=
      ⟨fun i => if h : i < n + 1 then x ⟨i, h⟩ else 0, fun i h => dif_pos h,
        fun i h => dif_neg (by omega)⟩
    have y0 : y 0 = x 0 := hy1 0 (by omega)
    have ysucc : ∀ j (h : j < n), y (j + 1) = x (Fin.succ ⟨j, h⟩) := fun j h => by
      rw [hy1 _ (by omega)]; rfl
    have ynn : ∀ i, 1 ≤ i → 0 ≤ y i := by
      intro i hi
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      by_cases h : j < n
      · rw [ysucc j h]; exact p2 _
      · rw [hy2 _ (by omega)]
    have ydec : ∀ i, 1 ≤ i → y (i + 1) ≤ y i := by
      intro i hi
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      by_cases h : j + 1 < n
      · rw [ysucc (j + 1) h, ysucc j (by omega)]
        exact p4 ⟨j, by omega⟩ ⟨j + 1, h⟩ (Fin.mk_le_mk.mpr (by omega))
      · rw [hy2 (j + 1 + 1) (by omega)]; exact ynn _ (by omega)
    have y1le : y 1 ≤ m * y 0 := by
      by_cases h : 0 < n
      · rw [ysucc 0 h, y0]; exact p3 ⟨0, h⟩
      · rw [hy2 1 (by omega), y0]; exact mul_nonneg (Nat.cast_nonneg _) p0
    obtain ⟨B, hB⟩ : ∃ B : ℕ → ℚ, ∀ i, B i =
        if i = 0 then y 0 - y (i + 1) / m else (y i - y (i + 1)) / m := ⟨_, fun i => rfl⟩
    have bw : ∀ k : Fin (n + 1), baryWeight n m x k = B k.val := by
      intro k
      have hn : (if h : k.val + 1 < n + 1 then x ⟨k.val + 1, h⟩ else 0) = y (k.val + 1) := by
        split_ifs with h
        · rw [hy1 _ h]
        · rw [hy2 _ (by omega)]
      simp only [baryWeight, hn, hB]
      split_ifs with h0
      · rw [y0]
      · rw [hy1 _ k.isLt]
    have rg : ∀ k j : Fin (n + 1), (rayGen n m k j : ℚ) =
        if j.val = 0 then 1 else if j.val ≤ k.val then (m : ℚ) else 0 := by
      intro k j
      unfold rayGen
      by_cases h0 : j = 0
      · simp [h0]
      · have h0' : j.val ≠ 0 := fun h => h0 (Fin.ext h)
        simp only [h0, h0', if_false, Fin.le_def]
        split_ifs <;> simp
    have sumB : (∑ k : Fin (n + 1), baryWeight n m x k) = ∑ i ∈ range (n + 1), B i := by
      rw [← Fin.sum_univ_eq_sum_range]; exact sum_congr rfl (fun k _ => bw k)
    have tot : ∑ i ∈ range (n + 1), B i = x 0 := by
      rw [OMA.S_mo_342756.tel1 y B m hB n, hy2 (n + 1) le_rfl, zero_div, sub_zero, y0]
    refine ⟨by linarith, fun k => ?_, by rw [sumB, tot]; ring, fun j => ?_⟩
    · rw [bw, hB]
      split_ifs with h0
      · rw [h0, sub_nonneg, div_le_iff₀ hmq]; linarith
      · exact div_nonneg (sub_nonneg.mpr (ydec _ (by omega))) hmq.le
    · rw [show (∑ k : Fin (n + 1), baryWeight n m x k * (rayGen n m k j : ℚ)) =
          ∑ i ∈ range (n + 1), B i * (if j.val = 0 then 1 else if j.val ≤ i then (m : ℚ) else 0) from by
        rw [← Fin.sum_univ_eq_sum_range]; exact sum_congr rfl (fun k _ => by rw [bw, rg])]
      by_cases hj0 : j.val = 0
      · simp only [hj0, if_true, mul_one]
        rw [tot, show j = 0 from Fin.ext hj0]
      · rw [OMA.S_mo_342756.tel2 y B m hmq.ne' hB j.val (by omega) n, if_pos (by omega),
          hy2 (n + 1) le_rfl, sub_zero, hy1 _ j.isLt]
  -- integer points
  · rw [OMA.S_mo_342756.slice_iff]
    constructor
    · rintro ⟨⟨p0, p1, p2, p3, p4⟩, hne⟩
      have q0 : 0 ≤ v 0 := by simp only at p0; exact_mod_cast p0
      have q1 : v 0 ≤ 1 := by simp only at p1; exact_mod_cast p1
      have q2 : ∀ i : Fin n, 0 ≤ v i.succ := fun i => by have := p2 i; simp only at this; exact_mod_cast this
      have q3 : ∀ i : Fin n, v i.succ ≤ (m : ℤ) * v 0 := fun i => by have := p3 i; simp only at this; exact_mod_cast this
      have q4 : ∀ i j : Fin n, i ≤ j → v j.succ ≤ v i.succ := fun i j h => by have := p4 i j h; simp only at this; exact_mod_cast this
      have h0 : v 0 = 1 := by
        by_contra h
        exact hne (OMA.S_mo_342756.pointed n m v ⟨q0, q2, q3, q4⟩ (by omega))
      exact ⟨h0, q2, fun i => by have := q3 i; rw [h0, mul_one] at this; exact this, q4⟩
    · rintro ⟨h0, h1, h2, h3⟩
      refine ⟨⟨?_, ?_, fun i => ?_, fun i => ?_, fun i j hij => ?_⟩, ?_⟩
      · show (0 : ℚ) ≤ (v 0 : ℚ); rw [h0]; norm_num
      · show (v 0 : ℚ) ≤ 1; rw [h0]; norm_num
      · show (0 : ℚ) ≤ (v i.succ : ℚ); exact_mod_cast h1 i
      · show (v i.succ : ℚ) ≤ (m : ℚ) * (v 0 : ℚ)
        rw [h0]; simp only [Int.cast_one, mul_one]; exact_mod_cast h2 i
      · show (v j.succ : ℚ) ≤ (v i.succ : ℚ); exact_mod_cast h3 i j hij
      · intro h; have := congrFun h 0; rw [h0] at this; simp at this
  -- Hilbert elements
  · have hv' := (OMA.S_mo_342756.slice_cone n m v).1 hv
    refine ⟨hv'.1, fun h => by have := congrFun h 0; rw [hv'.2] at this; simp at this,
      fun u w hu hw hu0 hw0 huw => ?_⟩
    have e := congrFun huw 0
    simp only [Pi.add_apply] at e
    rw [hv'.2] at e
    have a := hu.1
    have b := hw.1
    rcases (by omega : u 0 = 0 ∨ w 0 = 0) with h | h
    · exact hu0 (OMA.S_mo_342756.pointed n m u hu h)
    · exact hw0 (OMA.S_mo_342756.pointed n m w hw h)
  -- generating sets
  · have sub : hilbertSlice n m ⊆ G := by
      intro v hv
      have hv' := (OMA.S_mo_342756.slice_cone n m v).1 hv
      obtain ⟨c, hc⟩ := hgen v hv'.1
      have h0 := hc 0
      rw [hv'.2] at h0
      have nonneg : ∀ g ∈ G, 0 ≤ (c g : ℤ) * g 0 := fun g hg => mul_nonneg (by positivity) (hG g hg).1
      obtain ⟨g, hg, hgne⟩ : ∃ g ∈ G, (c g : ℤ) * g 0 ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        rw [sum_eq_zero hcon] at h0
        norm_num at h0
      have hrest := add_sum_erase G (fun x => (c x : ℤ) * x 0) hg
      rw [h0] at hrest
      have hpos : 1 ≤ (c g : ℤ) * g 0 := by have := nonneg g hg; omega
      have hsum_nn : 0 ≤ ∑ x ∈ G.erase g, (c x : ℤ) * x 0 :=
        sum_nonneg (fun x hx => nonneg x (mem_of_mem_erase hx))
      have hone : (c g : ℤ) * g 0 = 1 := by omega
      have hzero : ∑ x ∈ G.erase g, (c x : ℤ) * x 0 = 0 := by omega
      rw [sum_eq_zero_iff_of_nonneg (fun x hx => nonneg x (mem_of_mem_erase hx))] at hzero
      have hc1 : (c g : ℤ) = 1 := Int.eq_one_of_mul_eq_one_right (by positivity) hone
      have hvg : v = g := by
        funext j
        have hz2 : ∑ x ∈ G.erase g, (c x : ℤ) * x j = 0 := by
          refine sum_eq_zero (fun x hx => ?_)
          rcases mul_eq_zero.mp (hzero x hx) with h | h
          · rw [h, zero_mul]
          · rw [OMA.S_mo_342756.pointed n m x (hG x (mem_of_mem_erase hx)) h]; simp
        have := add_sum_erase G (fun x => (c x : ℤ) * x j) hg
        rw [hz2, hc j, hc1] at this
        linarith
      rw [hvg]; exact hg
    exact ⟨sub, card_le_card sub⟩
  -- super-polynomial
  · obtain ⟨s, hs⟩ : ∃ s, s = C + 2 * k + 1 := ⟨_, rfl⟩
    have h4 : 4 ≤ 2 ^ (2 * s) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (2 * s) := Nat.pow_le_pow_right (by norm_num) (by omega)
    refine ⟨2 ^ (2 * s) - 1, by omega, ?_⟩
    have h1 : 1 ≤ 2 ^ (2 * s) := by omega
    rw [cardn, Nat.sub_add_cancel h1]
    refine lt_of_lt_of_le ?_ (OMA.S_mo_342756.two_pow_le _)
    have hss : s + 1 ≤ 2 ^ s := s.lt_two_pow_self
    have hsq : (s + 1) * (s + 1) ≤ 2 ^ (2 * s) := by
      rw [pow_mul', sq]; exact Nat.mul_le_mul hss hss
    rw [← pow_mul]
    have hC : C < 2 ^ C := C.lt_two_pow_self
    have hsC : C ≤ s * C := Nat.le_mul_of_pos_left C (by omega)
    have e : s * s = s * C + 2 * s * k + s := by nth_rewrite 2 [hs]; ring
    have e2 : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by ring
    have hexp : C + 2 * s * k ≤ 2 ^ (2 * s) - 1 := by omega
    calc C * 2 ^ (2 * s * k) < 2 ^ C * 2 ^ (2 * s * k) := Nat.mul_lt_mul_of_pos_right hC (by positivity)
      _ = 2 ^ (C + 2 * s * k) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (2 ^ (2 * s) - 1) := Nat.pow_le_pow_right (by norm_num) hexp

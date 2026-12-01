import OMAStatements.S_mo_141774

open Finset

-- Squaring-map fibre count: the product of all element orders in terms of the
-- image of the squaring map, when every nontrivial element has even order.
theorem OMA.fiber_aux (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (h2 : ∀ x : G, x ≠ 1 → 2 ∣ orderOf x) :
    ∏ x : G, orderOf x =
        2 ^ (Fintype.card G - 1) *
          (∏ b ∈ (univ : Finset G).image (fun x : G => x ^ 2), orderOf b) ^
            ((univ : Finset G).filter (fun x : G => x ^ 2 = 1)).card ∧
      Fintype.card G =
        ((univ : Finset G).image (fun x : G => x ^ 2)).card *
          ((univ : Finset G).filter (fun x : G => x ^ 2 = 1)).card := by
  have hfib : ∀ b ∈ (univ : Finset G).image (fun x : G => x ^ 2),
      ((univ : Finset G).filter (fun a : G => a ^ 2 = b)).card =
        ((univ : Finset G).filter (fun x : G => x ^ 2 = 1)).card := by
    intro b hb
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hb
    have := MonoidHom.card_fiber_eq_of_mem_range (powMonoidHom 2 : G →* G)
      (x := a ^ 2) (y := 1) ⟨a, rfl⟩ ⟨1, by simp⟩
    simpa using this
  constructor
  · have h1 : ∀ x : G, orderOf x = (if x = 1 then (1 : ℕ) else 2) * orderOf (x ^ 2) := by
      intro x
      by_cases hx : x = 1
      · subst hx
        simp
      · rw [if_neg hx, orderOf_pow_of_dvd two_ne_zero (h2 x hx)]
        exact (Nat.mul_div_cancel' (h2 x hx)).symm
    have hstep : ∏ x : G, orderOf x =
        ∏ x : G, (if x = 1 then (1 : ℕ) else 2) * orderOf (x ^ 2) :=
      Finset.prod_congr rfl (fun x _ => h1 x)
    have hA : ∏ x : G, (if x = 1 then (1 : ℕ) else 2) = 2 ^ (Fintype.card G - 1) := by
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
      congr 1
      have he : ((univ : Finset G).filter fun x : G => ¬ x = 1) = (univ : Finset G).erase 1 := by
        ext x
        simp
      rw [he, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hB : ∏ x : G, orderOf (x ^ 2) =
        (∏ b ∈ (univ : Finset G).image (fun x : G => x ^ 2), orderOf b) ^
          ((univ : Finset G).filter (fun x : G => x ^ 2 = 1)).card := by
      have hc := Finset.prod_comp (s := (univ : Finset G)) (fun b : G => orderOf b)
        (fun x : G => x ^ 2)
      have he : ∏ b ∈ (univ : Finset G).image (fun x : G => x ^ 2),
          orderOf b ^ ((univ : Finset G).filter (fun a : G => a ^ 2 = b)).card =
          ∏ b ∈ (univ : Finset G).image (fun x : G => x ^ 2),
            orderOf b ^ ((univ : Finset G).filter (fun x : G => x ^ 2 = 1)).card :=
        Finset.prod_congr rfl (fun b hb => by rw [hfib b hb])
      rw [← Finset.prod_pow, ← he]
      exact hc
    rw [hstep, Finset.prod_mul_distrib, hA, hB]
  · rw [← Finset.card_univ, Finset.card_eq_sum_card_image (fun x : G => x ^ 2) univ,
      Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]

-- One step for a group of order 2 ^ (n + 1) with at most one involution.
theorem OMA.step_aux (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] (n : ℕ)
    (hc : Fintype.card G = 2 ^ (n + 1))
    (hP : ∀ x y : G, x ^ 2 = 1 → y ^ 2 = 1 → x = 1 ∨ y = 1 ∨ x = y) :
    ∏ x : G, orderOf x = 2 ^ (2 ^ (n + 1) - 1) *
        (∏ b ∈ (univ : Finset G).image (fun x : G => x ^ 2), orderOf b) ^ 2 ∧
      ((univ : Finset G).image (fun x : G => x ^ 2)).card = 2 ^ n := by
  have h2 : ∀ x : G, x ≠ 1 → 2 ∣ orderOf x := by
    intro x hx
    have hd : orderOf x ∣ 2 ^ (n + 1) := by
      rw [← hc]
      exact orderOf_dvd_card
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact absurd (by simpa using hk) hx
    · rw [hk]
      exact dvd_pow_self 2 hkpos.ne'
  obtain ⟨hprod, hcard⟩ := OMA.fiber_aux G h2
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card (G := G) 2
    (by rw [hc]; exact dvd_pow_self 2 (Nat.succ_ne_zero n))
  have hu1 : u ≠ 1 := by
    rintro rfl
    simp at hu
  have hu2 : u ^ 2 = 1 := by
    rw [← hu]
    exact pow_orderOf_eq_one u
  have hker : ((univ : Finset G).filter (fun x : G => x ^ 2 = 1)) = {1, u} := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro hx
      rcases hP x u hx hu2 with h | h | h
      · exact Or.inl h
      · exact absurd h hu1
      · exact Or.inr h
    · rintro (rfl | rfl)
      · simp
      · exact hu2
  have hk2 : ((univ : Finset G).filter (fun x : G => x ^ 2 = 1)).card = 2 := by
    rw [hker]
    exact Finset.card_pair (Ne.symm hu1)
  rw [hk2] at hprod hcard
  refine ⟨by rw [hprod, hc], ?_⟩
  have h3 : 2 ^ n * 2 = ((univ : Finset G).image (fun x : G => x ^ 2)).card * 2 := by
    rw [← pow_succ, ← hc]
    exact hcard
  exact (Nat.eq_of_mul_eq_mul_right two_pos h3).symm

-- A finite abelian group of order 2 ^ (n + 1) with at most one involution has
-- product of element orders 2 ^ (n * 2 ^ (n + 1) + 1).
theorem OMA.uniq_aux.{u} (n : ℕ) : ∀ (G : Type u) [CommGroup G] [Fintype G],
    Fintype.card G = 2 ^ (n + 1) →
    (∀ x y : G, x ^ 2 = 1 → y ^ 2 = 1 → x = 1 ∨ y = 1 ∨ x = y) →
    ∏ x : G, orderOf x = 2 ^ (n * 2 ^ (n + 1) + 1) := by
  classical
  induction n with
  | zero =>
    intro G _ _ hc hP
    obtain ⟨hprod, hI⟩ := OMA.step_aux G 0 hc hP
    have hone : ∀ b ∈ (univ : Finset G).image (fun x : G => x ^ 2), b = 1 := by
      intro b hb
      have h1 : (1 : G) ∈ (univ : Finset G).image (fun x : G => x ^ 2) :=
        Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp⟩
      exact Finset.card_le_one.mp (by rw [hI]; simp) b hb 1 h1
    rw [hprod, Finset.prod_eq_one (fun b hb => by rw [hone b hb]; exact orderOf_one)]
    norm_num
  | succ m ih =>
    intro G _ _ hc hP
    obtain ⟨hprod, hI⟩ := OMA.step_aux G (m + 1) hc hP
    let K : Subgroup G := (powMonoidHom 2 : G →* G).range
    let _ : Fintype K := Fintype.ofFinite K
    have hmem : ∀ x : G, x ∈ (univ : Finset G).image (fun x : G => x ^ 2) ↔ x ∈ K := by
      intro x
      simp [K, MonoidHom.mem_range]
    have hKc : Fintype.card K = 2 ^ (m + 1) := by
      rw [← hI]
      exact Fintype.card_of_subtype _ hmem
    have hKP : ∀ x y : K, x ^ 2 = 1 → y ^ 2 = 1 → x = 1 ∨ y = 1 ∨ x = y := by
      intro x y hx hy
      have hx' : (x : G) ^ 2 = 1 := by
        rw [← Subgroup.coe_pow, hx, Subgroup.coe_one]
      have hy' : (y : G) ^ 2 = 1 := by
        rw [← Subgroup.coe_pow, hy, Subgroup.coe_one]
      rcases hP x y hx' hy' with h | h | h
      · exact Or.inl (Subtype.ext (h.trans (Subgroup.coe_one K).symm))
      · exact Or.inr (Or.inl (Subtype.ext (h.trans (Subgroup.coe_one K).symm)))
      · exact Or.inr (Or.inr (Subtype.ext h))
    have hK := ih K hKc hKP
    have hconv : ∏ b ∈ (univ : Finset G).image (fun x : G => x ^ 2), orderOf b =
        ∏ y : K, orderOf y := by
      have hs := Finset.prod_subtype (F := (inferInstance : Fintype K)) _ hmem
        (fun b : G => orderOf b)
      rw [hs]
      exact Finset.prod_congr rfl (fun y _ => Subgroup.orderOf_coe y)
    rw [hprod, hconv, hK, ← pow_mul, ← pow_add]
    congr 1
    have e1 : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by ring
    have hpos : 0 < 2 ^ (m + 1) := by positivity
    rw [e1]
    generalize 2 ^ (m + 1) = a at hpos ⊢
    have e2 : (m + 1) * (2 * a) = 2 * (m * a) + 2 * a := by ring
    rw [e2]
    generalize m * a = c
    omega

theorem OMA.solution : type_of% @OMA.S_mo_141774.main := by
  intro G _ _ h
  classical
  have hord : ∀ x : G, ∃ k, orderOf x = 2 ^ k := by
    intro x
    have hd : orderOf x ∣ 2 ^ 2009 := by
      rw [← h]
      exact Finset.dvd_prod_of_mem (fun x : G => orderOf x) (Finset.mem_univ x)
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    exact ⟨k, hk⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card (p := 2) (G := G)).mp (IsPGroup.iff_orderOf.mpr hord)
  rw [Nat.card_eq_fintype_card] at hn
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · have hsub : Subsingleton G :=
      Fintype.card_le_one_iff_subsingleton.mp (by rw [hn]; simp)
    have h1 : ∏ x : G, orderOf x = 1 :=
      Finset.prod_eq_one (fun x _ => by rw [Subsingleton.elim x 1]; exact orderOf_one)
    rw [h1] at h
    have hlt : 1 < 2 ^ 2009 := Nat.one_lt_two_pow (n := 2009) (by decide)
    exact hlt.ne h
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel hnpos).symm⟩
  have h2 : ∀ x : G, x ≠ 1 → 2 ∣ orderOf x := by
    intro x hx
    obtain ⟨j, hj⟩ := hord x
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact absurd (by simpa using hj) hx
    · rw [hj]
      exact dvd_pow_self 2 hjpos.ne'
  obtain ⟨hprod, hcard⟩ := OMA.fiber_aux G h2
  obtain ⟨c, hcdef⟩ : ∃ c, c = ((univ : Finset G).filter (fun x : G => x ^ 2 = 1)).card :=
    ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P, P = ∏ b ∈ (univ : Finset G).image (fun x : G => x ^ 2), orderOf b :=
    ⟨_, rfl⟩
  rw [← hcdef, ← hPdef] at hprod
  rw [← hcdef] at hcard
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card (G := G) 2
    (by rw [hn]; exact dvd_pow_self 2 (Nat.succ_ne_zero k))
  have hu1 : u ≠ 1 := by
    rintro rfl
    simp at hu
  have hu2 : u ^ 2 = 1 := by
    rw [← hu]
    exact pow_orderOf_eq_one u
  have hc2 : 1 < c := by
    rw [hcdef]
    exact Finset.one_lt_card.mpr ⟨1, by simp, u, by simp [hu2], Ne.symm hu1⟩
  have hcd : c ∣ 2 ^ (k + 1) := by
    rw [← hn, hcard]
    exact dvd_mul_left _ _
  obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hcd
  have hPd : P ∣ 2 ^ 2009 := by
    rw [← h, hprod]
    exact dvd_mul_of_dvd_right (dvd_pow_self P (Nat.ne_of_gt (lt_trans Nat.zero_lt_one hc2))) _
  obtain ⟨t, -, ht⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hPd
  have heq : 2 ^ (2 ^ (k + 1) - 1 + t * c) = 2 ^ 2009 := by
    rw [pow_add, pow_mul, ← ht, ← hn, ← hprod, h]
  have hexp : 2 ^ (k + 1) - 1 + t * c = 2009 := Nat.pow_right_injective (le_refl 2) heq
  have hr1 : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with rfl | h'
    · simp at hr
      omega
    · exact h'
  have hr2 : r ≤ 1 := by
    by_contra hcon
    have h4 : 4 ∣ c := by
      rw [hr]
      exact dvd_trans (by norm_num : (4 : ℕ) ∣ 2 ^ 2) (pow_dvd_pow 2 (by omega : 2 ≤ r))
    have hpos : 0 < 2 ^ (k + 1) := by positivity
    obtain ⟨a, ha⟩ := dvd_trans h4 hcd
    obtain ⟨b, hb⟩ := dvd_mul_of_dvd_right h4 t
    rw [ha, hb] at hexp
    rw [ha] at hpos
    omega
  have hc' : c = 2 := by
    rw [hr, le_antisymm hr2 hr1]
    norm_num
  have hP : ∀ x y : G, x ^ 2 = 1 → y ^ 2 = 1 → x = 1 ∨ y = 1 ∨ x = y := by
    intro x y hx hy
    by_contra hcon
    obtain ⟨hx1, hcon'⟩ := not_or.mp hcon
    obtain ⟨hy1, hxy⟩ := not_or.mp hcon'
    have hsub : ({1, x, y} : Finset G) ⊆ (univ : Finset G).filter (fun x : G => x ^ 2 = 1) := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> simp [hx, hy]
    have h3 : ({1, x, y} : Finset G).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hxy]
      simp [Ne.symm hx1, Ne.symm hy1]
    have hle : 3 ≤ c := by
      rw [hcdef, ← h3]
      exact Finset.card_le_card hsub
    omega
  have hfin := OMA.uniq_aux k G hn hP
  rw [h] at hfin
  have hk : 2009 = k * 2 ^ (k + 1) + 1 := Nat.pow_right_injective (le_refl 2) hfin
  have hk9 : k < 10 := by
    by_contra hcon
    have h11 : 2 ^ 11 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h10 : 20480 ≤ k * 2 ^ (k + 1) :=
      le_trans (by norm_num) (Nat.mul_le_mul (show 10 ≤ k by omega) h11)
    omega
  interval_cases k <;> norm_num at hk

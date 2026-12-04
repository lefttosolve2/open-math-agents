import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3_H4_R2

theorem L1 : ∀ p m n : ℕ, p.Prime → ((Finset.range n).filter (fun j => p ≤ 2 * (m / p ^ j % p))).card ≤ m.centralBinom.factorization p := by
  intro p m n hp
  have f := Nat.factorization_choose' (p := p) (n := m) (k := m)
    (b := max n (Nat.log p (m+m)) + 1) hp (Nat.lt_succ_of_le (le_max_right _ _))
  rw [Nat.centralBinom, two_mul, f]
  apply Finset.card_le_card_of_injOn (fun j => j + 1)
  · intro j hj
    try simp only [Finset.mem_coe] at hj ⊢
    obtain ⟨hjr, hd⟩ := Finset.mem_filter.mp hj
    have hjn := Finset.mem_range.mp hjr
    have hmod : m % p ^ (j+1) = m % p ^ j + p ^ j * (m / p ^ j % p) := by
      first
      | (rw [Nat.mod_pow_succ]; ring)
      | (have h1 := Nat.div_add_mod (m % (p ^ j * p)) (p ^ j)
         rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod] at h1
         rw [pow_succ]; omega)
    have h2 : p ^ j * p ≤ p ^ j * (2 * (m / p ^ j % p)) := Nat.mul_le_mul_left _ hd
    have h3 : p ^ (j+1) = p ^ j * p := pow_succ p j
    have h4 : p ^ j * (2 * (m / p ^ j % p)) = 2 * (p ^ j * (m / p ^ j % p)) := by ring
    have hc : p ^ (j+1) ≤ m % p ^ (j+1) + m % p ^ (j+1) := by
      rw [hmod]
      have key : p ^ (j+1) ≤ 2 * (p ^ j * (m / p ^ j % p)) := by
        rw [h3, ← h4]; exact h2
      generalize p ^ j * (m / p ^ j % p) = h at key ⊢
      generalize m % p ^ j = g
      generalize p ^ (j+1) = q at key ⊢
      omega
    have hmx := le_max_left n (Nat.log p (m+m))
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, ?_⟩
    · omega
    · omega
    · exact hc
  · intro a _ b _ h
    try simp only at h
    omega

theorem L2_aux1 (p : ℕ) (hp : 2 ≤ p) : ∀ n : ℕ, n < p ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have : p ^ k * 2 ≤ p ^ k * p := Nat.mul_le_mul (le_refl (p ^ k)) hp
    omega

theorem L2_aux2 (p L m j i : ℕ) (hp : 2 ≤ p) (hL : L < p ^ j) (hji : j ≤ i)
    (h : p ^ i ≤ L % p ^ i + m % p ^ i) : p ^ j ≤ m % p ^ j + L := by
  have hpos : 0 < p ^ j := pow_pos (by omega) j
  obtain ⟨q, hq⟩ := pow_dvd_pow p hji
  have hdvd : p ^ j ∣ p ^ i := pow_dvd_pow p hji
  have hQR : p ^ j ≤ p ^ i := Nat.pow_le_pow_right (by omega) hji
  have hLmod : L % p ^ i = L := Nat.mod_eq_of_lt (lt_of_lt_of_le hL hQR)
  have hc : m % p ^ i % p ^ j = m % p ^ j := Nat.mod_mod_of_dvd m hdvd
  have ha : m % p ^ i < p ^ i := Nat.mod_lt _ (lt_of_lt_of_le hpos hQR)
  rw [hLmod] at h
  have hsplit := Nat.div_add_mod (m % p ^ i) (p ^ j)
  rw [hc] at hsplit
  have ha' : m % p ^ i < q * p ^ j := by
    have := ha
    rw [Nat.mul_comm q, ← hq]
    exact this
  have hd : m % p ^ i / p ^ j < q := (Nat.div_lt_iff_lt_mul hpos).mpr ha'
  have hd' : m % p ^ i / p ^ j + 1 ≤ q := hd
  have h1 : p ^ j * (m % p ^ i / p ^ j + 1) ≤ p ^ j * q := Nat.mul_le_mul (le_refl (p ^ j)) hd'
  rw [mul_add, mul_one, ← hq] at h1
  omega

theorem L2 : ∀ p L m t : ℕ, p.Prime → ((m + L).descFactorial L).factorization p ≤ 2 * L + t ∨ p ^ (L + t + 1) ≤ m % p ^ (L + t + 1) + L := by
  intro p L m t hp
  by_cases hc : p ^ (L + t + 1) ≤ m % p ^ (L + t + 1) + L
  · exact Or.inr hc
  left
  have h2 : 2 ≤ p := hp.two_le
  have hle : L ≤ m + L := Nat.le_add_left L m
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    Nat.factorization_mul (Nat.factorial_ne_zero L) (Nat.choose_pos hle).ne', Finsupp.add_apply]
  have hfact : (Nat.factorial L).factorization p ≤ L := by
    haveI := Fact.mk hp
    rw [Nat.factorization_def _ hp]
    have h1 : (p - 1) * padicValNat p (Nat.factorial L) = L - (p.digits L).sum := by
      first
      | exact sub_one_mul_padicValNat_factorial L
      | exact Nat.sub_one_mul_padicValNat_factorial L
      | exact padicValNat.sub_one_mul_padicValNat_factorial L
      | exact sub_one_mul_padicValNat_factorial
      | exact Nat.sub_one_mul_padicValNat_factorial
    have h2' : 1 ≤ p - 1 := by omega
    have h3 : padicValNat p (Nat.factorial L) ≤ (p - 1) * padicValNat p (Nat.factorial L) := by
      calc padicValNat p (Nat.factorial L) = 1 * padicValNat p (Nat.factorial L) := (one_mul _).symm
        _ ≤ (p - 1) * padicValNat p (Nat.factorial L) := Nat.mul_le_mul h2' (le_refl _)
    omega
  have hchoose : ((m + L).choose L).factorization p ≤ L + t := by
    rw [Nat.factorization_choose' (p := p) (n := m) (k := L)
      (b := Nat.log p (m + L) + L + t + 1) hp (by omega)]
    calc _ ≤ (Finset.Icc 1 (L + t)).card := by
          apply Finset.card_le_card
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_Ico] at hi
          rw [Finset.mem_Icc]
          refine ⟨hi.1.1, ?_⟩
          by_contra hlt
          push_neg at hlt
          exact hc (L2_aux2 p L m (L + t + 1) i h2
            (lt_of_le_of_lt (show L ≤ L + t + 1 by omega) (L2_aux1 p h2 (L + t + 1)))
            (by omega) hi.2)
      _ = L + t := by simp
  omega

theorem L3_aux1 (p n r q : ℕ) (hp : 0 < p) (hr : r < p) :
    ((Finset.range (n + 1)).filter (fun j => p ≤ 2 * ((r + p * q) / p ^ j % p))).card
      = (if p ≤ 2 * r then 1 else 0) + ((Finset.range n).filter (fun j => p ≤ 2 * (q / p ^ j % p))).card := by
  have hdiv : (r + p * q) / p = q := by
    rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hr, zero_add]
  have hs : ∀ i, (r + p * q) / p ^ (i + 1) % p = q / p ^ i % p := by
    intro i
    rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ', pow_zero, Nat.div_one,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  simp only [hs]
  exact Nat.add_comm _ _

theorem L3_aux4 (p N : ℕ) (f : ℕ → ℕ) :
    ∑ m ∈ Finset.range (p * N), f m = ∑ q ∈ Finset.range N, ∑ r ∈ Finset.range p, f (r + p * q) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show p * (N + 1) = p * N + p by ring, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    rw [Nat.add_comm (p * N) r]

theorem L3_aux3 (p : ℕ) (hp : 2 ≤ p) :
    ∑ r ∈ Finset.range p, 2 ^ (1 - (if p ≤ 2 * r then 1 else 0)) ≤ 2 * p - 1 := by
  obtain ⟨s, rfl⟩ : ∃ s, p = s + 1 := ⟨p - 1, by omega⟩
  rw [Finset.sum_range_succ]
  have h1 : ∑ r ∈ Finset.range s, 2 ^ (1 - (if s + 1 ≤ 2 * r then 1 else 0))
      ≤ ∑ r ∈ Finset.range s, 2 ^ 1 :=
    Finset.sum_le_sum fun r _ => Nat.pow_le_pow_right (by norm_num) (Nat.sub_le 1 _)
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul, pow_one] at h1
  have h2 : (if s + 1 ≤ 2 * s then 1 else 0) = 1 := if_pos (by omega)
  rw [h2, Nat.sub_self, pow_zero]
  omega

theorem L3_aux2 (p : ℕ) (hp : 2 ≤ p) : ∀ n : ℕ,
    ∑ m ∈ Finset.range (p ^ n), 2 ^ (n - ((Finset.range n).filter (fun j => p ≤ 2 * (m / p ^ j % p))).card)
      ≤ (2 * p - 1) ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hp0 : 0 < p := by omega
    have key : ∀ q r, r < p →
        2 ^ (n + 1 - ((Finset.range (n + 1)).filter (fun j => p ≤ 2 * ((r + p * q) / p ^ j % p))).card)
          = 2 ^ (1 - (if p ≤ 2 * r then 1 else 0))
            * 2 ^ (n - ((Finset.range n).filter (fun j => p ≤ 2 * (q / p ^ j % p))).card) := by
      intro q r hr
      rw [L3_aux1 p n r q hp0 hr, ← pow_add]
      have hB : ((Finset.range n).filter (fun j => p ≤ 2 * (q / p ^ j % p))).card ≤ n :=
        (Finset.card_filter_le _ _).trans (Finset.card_range n).le
      congr 1
      split_ifs <;> omega
    calc ∑ m ∈ Finset.range (p ^ (n + 1)),
          2 ^ (n + 1 - ((Finset.range (n + 1)).filter (fun j => p ≤ 2 * (m / p ^ j % p))).card)
        = ∑ q ∈ Finset.range (p ^ n), ∑ r ∈ Finset.range p,
          2 ^ (n + 1 - ((Finset.range (n + 1)).filter (fun j => p ≤ 2 * ((r + p * q) / p ^ j % p))).card) := by
          rw [show p ^ (n + 1) = p * p ^ n from pow_succ' p n]
          exact L3_aux4 p (p ^ n) _
      _ = ∑ q ∈ Finset.range (p ^ n), (∑ r ∈ Finset.range p, 2 ^ (1 - (if p ≤ 2 * r then 1 else 0)))
            * 2 ^ (n - ((Finset.range n).filter (fun j => p ≤ 2 * (q / p ^ j % p))).card) := by
          apply Finset.sum_congr rfl
          intro q _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro r hr
          exact key q r (Finset.mem_range.mp hr)
      _ ≤ ∑ q ∈ Finset.range (p ^ n), (2 * p - 1)
            * 2 ^ (n - ((Finset.range n).filter (fun j => p ≤ 2 * (q / p ^ j % p))).card) := by
          apply Finset.sum_le_sum
          intro q _
          exact Nat.mul_le_mul (L3_aux3 p hp) (le_refl _)
      _ = (2 * p - 1) * ∑ q ∈ Finset.range (p ^ n),
            2 ^ (n - ((Finset.range n).filter (fun j => p ≤ 2 * (q / p ^ j % p))).card) := by
          rw [Finset.mul_sum]
      _ ≤ (2 * p - 1) * (2 * p - 1) ^ n := Nat.mul_le_mul (le_refl _) ih
      _ = (2 * p - 1) ^ (n + 1) := by rw [pow_succ']

theorem L3 : ∀ p n k : ℕ, 2 ≤ p → ((Finset.range (p ^ n)).filter (fun m => ((Finset.range n).filter (fun j => p ≤ 2 * (m / p ^ j % p))).card < k)).card * 2 ^ n ≤ 2 ^ k * (2 * p - 1) ^ n := by
  intro p n k hp
  by_cases hk : n ≤ k
  · calc _ ≤ p ^ n * 2 ^ k :=
          Nat.mul_le_mul ((Finset.card_filter_le _ _).trans (Finset.card_range _).le)
            (Nat.pow_le_pow_right (by norm_num) hk)
      _ ≤ (2 * p - 1) ^ n * 2 ^ k := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) n) (le_refl _)
      _ = 2 ^ k * (2 * p - 1) ^ n := Nat.mul_comm _ _
  · have hk' : k ≤ n := by omega
    have this : ((Finset.range (p ^ n)).filter (fun m => ((Finset.range n).filter (fun j => p ≤ 2 * (m / p ^ j % p))).card < k)).card * 2 ^ (n - k) ≤ (2 * p - 1) ^ n := by
      calc _ = ∑ m ∈ (Finset.range (p ^ n)).filter (fun m => ((Finset.range n).filter (fun j => p ≤ 2 * (m / p ^ j % p))).card < k), 2 ^ (n - k) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ m ∈ (Finset.range (p ^ n)).filter (fun m => ((Finset.range n).filter (fun j => p ≤ 2 * (m / p ^ j % p))).card < k),
              2 ^ (n - ((Finset.range n).filter (fun j => p ≤ 2 * (m / p ^ j % p))).card) :=
            Finset.sum_le_sum fun m hm => by
              obtain ⟨_, h2⟩ := Finset.mem_filter.mp hm
              exact Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ ∑ m ∈ Finset.range (p ^ n),
              2 ^ (n - ((Finset.range n).filter (fun j => p ≤ 2 * (m / p ^ j % p))).card) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ ≤ (2 * p - 1) ^ n := L3_aux2 p hp n
    have e : (2 : ℕ) ^ n = 2 ^ (n - k) * 2 ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hk']
    rw [e, ← mul_assoc, mul_comm (2 ^ k)]
    exact Nat.mul_le_mul this (le_refl _)

theorem L4 : ∀ X s L : ℕ, 0 < s → ((Finset.range X).filter (fun m => s ≤ m % s + L)).card ≤ (X / s + 1) * L := by
  intro X s L hs
  have hsub : (Finset.range X).filter (fun m => s ≤ m % s + L) ⊆
      ((Finset.range (X / s + 1)) ×ˢ (Finset.range L)).image
        (fun qi : ℕ × ℕ => qi.1 * s + (s - 1 - qi.2)) := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_range] at hm
    obtain ⟨hmX, hmL⟩ := hm
    have hle : m ≤ X := hmX.le
    have hmod : m % s < s := Nat.mod_lt m hs
    rw [Finset.mem_image]
    refine ⟨(m / s, s - 1 - m % s), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      refine ⟨?_, ?_⟩
      · have hdiv : m / s ≤ X / s := by gcongr <;> omega
        show m / s < X / s + 1
        omega
      · show s - 1 - m % s < L
        omega
    · have key : m / s * s + m % s = m := by
        rw [Nat.mul_comm]
        exact Nat.div_add_mod m s
      have h2 : s - 1 - (s - 1 - m % s) = m % s := by omega
      show m / s * s + (s - 1 - (s - 1 - m % s)) = m
      rw [h2]
      exact key
  calc ((Finset.range X).filter (fun m => s ≤ m % s + L)).card
      ≤ (((Finset.range (X / s + 1)) ×ˢ (Finset.range L)).image
          (fun qi : ℕ × ℕ => qi.1 * s + (s - 1 - qi.2))).card := Finset.card_le_card hsub
    _ ≤ ((Finset.range (X / s + 1)) ×ˢ (Finset.range L)).card := Finset.card_image_le
    _ = (X / s + 1) * L := by
      rw [Finset.card_product, Finset.card_range, Finset.card_range]

theorem L5 : ∀ p L X t : ℕ, p.Prime → ((Finset.range X).filter (fun m => m.centralBinom.factorization p < 2 * ((m + L).descFactorial L).factorization p)).card ≤ (X / p ^ (L + t + 1) + 1) * L + 2 ^ (2 * (2 * L + t)) * (2 * p - 1) ^ (Nat.log p X + 1) / 2 ^ (Nat.log p X + 1) := by
  intro p L X t hp
  have hX : X < p ^ (Nat.log p X + 1) := Nat.lt_pow_succ_log_self hp.one_lt X
  have hs : 0 < p ^ (L + t + 1) := pow_pos hp.pos _
  have sub : (Finset.range X).filter (fun m => m.centralBinom.factorization p < 2 * ((m + L).descFactorial L).factorization p)
      ⊆ (Finset.range X).filter (fun m => p ^ (L + t + 1) ≤ m % p ^ (L + t + 1) + L)
        ∪ (Finset.range (p ^ (Nat.log p X + 1))).filter (fun m => ((Finset.range (Nat.log p X + 1)).filter (fun j => p ≤ 2 * (m / p ^ j % p))).card < 2 * (2 * L + t)) := by
    intro m hm
    rw [Finset.mem_filter] at hm
    obtain ⟨hmX, hlt⟩ := hm
    rw [Finset.mem_union]
    rcases L2 p L m t hp with h | h
    · right
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hmX) hX), ?_⟩
      have h1 := L1 p m (Nat.log p X + 1) hp
      omega
    · left
      exact Finset.mem_filter.mpr ⟨hmX, h⟩
  refine le_trans (Finset.card_le_card sub)
    (le_trans (Finset.card_union_le _ _) (Nat.add_le_add (L4 X _ L hs) ?_))
  exact (Nat.le_div_iff_mul_le (pow_pos (by norm_num : (0:ℕ) < 2) _)).mpr
    (L3 p (Nat.log p X + 1) (2 * (2 * L + t)) hp.two_le)

theorem L6_aux1 (a : ℕ) : ∀ m : ℕ, a ^ m * (a + m) ≤ (a + 1) ^ m * a := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : a ^ (m + 1) * (a + (m + 1)) ≤ (a + 1) * (a ^ m * (a + m)) := by
      have e : a ^ (m + 1) * (a + (m + 1)) + a ^ m * m = (a + 1) * (a ^ m * (a + m)) := by ring
      rw [← e]
      exact Nat.le_add_right _ _
    calc a ^ (m + 1) * (a + (m + 1)) ≤ (a + 1) * (a ^ m * (a + m)) := h1
      _ ≤ (a + 1) * ((a + 1) ^ m * a) := Nat.mul_le_mul le_rfl ih
      _ = (a + 1) ^ (m + 1) * a := by ring

theorem L6_aux2 (p : ℕ) (hp : 1 ≤ p) : 16 * (2 * p - 1) ^ (8 * p) ≤ (2 * p) ^ (8 * p) := by
  obtain ⟨a, ha⟩ : ∃ a, 2 * p = a + 1 := ⟨2 * p - 1, by omega⟩
  have e1 : 2 * p - 1 = a := by omega
  have e2 : 8 * p = 4 * (a + 1) := by omega
  rw [e1, e2, ha]
  have h := L6_aux1 a (a + 1)
  have hpos : 0 < a := by omega
  have h3 : 2 * a ^ (a + 1) ≤ (a + 1) ^ (a + 1) := by
    have h4 : (2 * a ^ (a + 1)) * a ≤ (a + 1) ^ (a + 1) * a := by
      calc (2 * a ^ (a + 1)) * a ≤ a ^ (a + 1) * (a + (a + 1)) := by
            rw [show a ^ (a + 1) * (a + (a + 1)) = 2 * a ^ (a + 1) * a + a ^ (a + 1) by ring]
            exact Nat.le_add_right _ _
        _ ≤ _ := h
    exact Nat.le_of_mul_le_mul_right h4 hpos
  calc 16 * a ^ (4 * (a + 1)) = 2 ^ 4 * (a ^ (a + 1)) ^ 4 := by
        rw [← pow_mul, Nat.mul_comm (a + 1) 4]; norm_num
    _ = (2 * a ^ (a + 1)) ^ 4 := (mul_pow 2 (a ^ (a + 1)) 4).symm
    _ ≤ ((a + 1) ^ (a + 1)) ^ 4 := Nat.pow_le_pow_left h3 4
    _ = (a + 1) ^ (4 * (a + 1)) := by rw [← pow_mul, Nat.mul_comm (a + 1) 4]

theorem L6_aux3 : ∀ n : ℕ, n < 2 ^ n := by
  intro n
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; omega

theorem L6 : ∀ p L M : ℕ, 2 ≤ p → ∃ d N : ℕ, 1 ≤ d ∧ ∀ X ≥ N, (M * ((X / p ^ (L + (Nat.log p X + 1) / (8 * p) + 1) + 1) * L + 2 ^ (2 * (2 * L + (Nat.log p X + 1) / (8 * p))) * (2 * p - 1) ^ (Nat.log p X + 1) / 2 ^ (Nat.log p X + 1))) ^ (d + 1) ≤ X ^ d := by
  intro p L M hp
  obtain ⟨C, hC⟩ : ∃ C, C = 2 * L + 16 ^ L := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = M * C * p := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = p * (8 * p) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = c * (d + 1) + d := ⟨_, rfl⟩
  refine ⟨d, p ^ (8 * p * T), ?_, ?_⟩
  · have := Nat.mul_pos (show 0 < p by omega) (show 0 < 8 * p by omega)
    omega
  · intro X hX
    have hp0 : 0 < p := by omega
    have hp1 : 1 < p := by omega
    have hN1 : 1 ≤ p ^ (8 * p * T) := Nat.one_le_pow _ _ hp0
    have hX0 : X ≠ 0 := by omega
    have hlog : 8 * p * T ≤ Nat.log p X := by
      have h1 : Nat.log p (p ^ (8 * p * T)) ≤ Nat.log p X := Nat.log_mono_right hX
      rwa [Nat.log_pow hp1] at h1
    have hlt : X < p ^ (Nat.log p X + 1) := Nat.lt_pow_succ_log_self hp1 X
    have hle : p ^ (Nat.log p X) ≤ X := Nat.pow_log_le_self p hX0
    have hle' : p ^ (Nat.log p X + 1) ≤ p * X := by
      calc p ^ (Nat.log p X + 1) = p * p ^ (Nat.log p X) := by ring
        _ ≤ p * X := Nat.mul_le_mul le_rfl hle
    have hlog' : 8 * p * T ≤ Nat.log p X + 1 := by omega
    generalize hn : Nat.log p X + 1 = n at hlt hle' hlog' ⊢
    have ht : T ≤ n / (8 * p) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr ((Nat.mul_comm T (8 * p)).trans_le hlog')
    have hdiv1 : 8 * p * (n / (8 * p)) ≤ n := Nat.mul_div_le n (8 * p)
    have hdiv2 : n < 8 * p * (n / (8 * p) + 1) := by
      have h1 := Nat.div_add_mod n (8 * p)
      have h2 := Nat.mod_lt n (show 8 * p > 0 by omega)
      rw [Nat.mul_add, Nat.mul_one]
      generalize 8 * p * (n / (8 * p)) = A at h1 ⊢
      generalize n % (8 * p) = B at h1 h2
      omega
    generalize htt : n / (8 * p) = t at ht hdiv1 hdiv2 ⊢
    have h2p : 2 ^ t ≤ p ^ t := Nat.pow_le_pow_left hp t
    have htn : t ≤ n := by
      have := Nat.mul_le_mul hp (le_refl t)
      nlinarith
    have hpt : p ^ t ≤ p ^ n := Nat.pow_le_pow_right hp0 htn
    have hA1 : 2 ^ t * (X / p ^ (L + t + 1)) ≤ p ^ n := by
      have h1 : X / p ^ (L + t + 1) ≤ X / p ^ t :=
        Nat.div_le_div_left (Nat.pow_le_pow_right hp0 (by omega)) (pow_pos hp0 t)
      calc 2 ^ t * (X / p ^ (L + t + 1)) ≤ p ^ t * (X / p ^ t) := Nat.mul_le_mul h2p h1
        _ ≤ X := Nat.mul_div_le X (p ^ t)
        _ ≤ p ^ n := hlt.le
    have hA : 2 ^ t * ((X / p ^ (L + t + 1) + 1) * L) ≤ 2 * L * p ^ n := by
      have h1 : 2 ^ t * (X / p ^ (L + t + 1) + 1) ≤ 2 * p ^ n := by
        rw [Nat.mul_add, Nat.mul_one]
        linarith [hA1, h2p, hpt]
      calc 2 ^ t * ((X / p ^ (L + t + 1) + 1) * L) = (2 ^ t * (X / p ^ (L + t + 1) + 1)) * L :=
            (Nat.mul_assoc _ _ _).symm
        _ ≤ (2 * p ^ n) * L := Nat.mul_le_mul h1 le_rfl
        _ = 2 * L * p ^ n := by ring
    have key : 8 ^ t * (2 * p - 1) ^ n ≤ (2 * p) ^ n := by
      obtain ⟨r, hr⟩ : ∃ r, n = 8 * p * t + r := ⟨n - 8 * p * t, by omega⟩
      have h8 : 8 * (2 * p - 1) ^ (8 * p) ≤ (2 * p) ^ (8 * p) := by
        have := L6_aux2 p (by omega)
        omega
      have hr' : (2 * p - 1) ^ r ≤ (2 * p) ^ r := Nat.pow_le_pow_left (by omega) r
      rw [hr, pow_add, pow_add, pow_mul (2 * p - 1) (8 * p) t, pow_mul (2 * p) (8 * p) t]
      generalize (2 * p - 1) ^ (8 * p) = u at h8 ⊢
      generalize (2 * p) ^ (8 * p) = v at h8 ⊢
      generalize (2 * p - 1) ^ r = w at hr' ⊢
      generalize (2 * p) ^ r = z at hr' ⊢
      calc 8 ^ t * (u ^ t * w) = (8 * u) ^ t * w := by rw [mul_pow, mul_assoc]
        _ ≤ v ^ t * z := Nat.mul_le_mul (Nat.pow_le_pow_left h8 t) hr'
    have hB : 2 ^ t * (2 ^ (2 * (2 * L + t)) * (2 * p - 1) ^ n / 2 ^ n) ≤ 16 ^ L * p ^ n := by
      have hdm := Nat.div_mul_le_self (2 ^ (2 * (2 * L + t)) * (2 * p - 1) ^ n) (2 ^ n)
      generalize 2 ^ (2 * (2 * L + t)) * (2 * p - 1) ^ n / 2 ^ n = B at hdm ⊢
      have h2n : 0 < 2 ^ n := by positivity
      refine Nat.le_of_mul_le_mul_right ?_ h2n
      calc 2 ^ t * B * 2 ^ n = 2 ^ t * (B * 2 ^ n) := by ring
        _ ≤ 2 ^ t * (2 ^ (2 * (2 * L + t)) * (2 * p - 1) ^ n) := Nat.mul_le_mul le_rfl hdm
        _ = 16 ^ L * (8 ^ t * (2 * p - 1) ^ n) := by
            have e1 : (16 : ℕ) ^ L = 2 ^ (4 * L) := by rw [pow_mul]; norm_num
            have e2 : (8 : ℕ) ^ t = 2 ^ (3 * t) := by rw [pow_mul]; norm_num
            rw [e1, e2, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
            rw [show t + 2 * (2 * L + t) = 4 * L + 3 * t by ring]
        _ ≤ 16 ^ L * (2 * p) ^ n := Nat.mul_le_mul le_rfl key
        _ = 16 ^ L * p ^ n * 2 ^ n := by rw [mul_pow]; ring
    generalize X / p ^ (L + t + 1) = q at hA ⊢
    generalize 2 ^ (2 * (2 * L + t)) * (2 * p - 1) ^ n / 2 ^ n = B at hB ⊢
    have hsum : 2 ^ t * (M * ((q + 1) * L + B)) ≤ c * X := by
      calc 2 ^ t * (M * ((q + 1) * L + B)) = M * (2 ^ t * ((q + 1) * L) + 2 ^ t * B) := by ring
        _ ≤ M * (2 * L * p ^ n + 16 ^ L * p ^ n) := Nat.mul_le_mul le_rfl (Nat.add_le_add hA hB)
        _ = M * C * p ^ n := by rw [hC]; ring
        _ ≤ M * C * (p * X) := Nat.mul_le_mul le_rfl hle'
        _ = c * X := by rw [hc]; ring
    have hpn : p * n ≤ d * (t + 1) := by
      rw [hd, Nat.mul_assoc]
      exact Nat.mul_le_mul le_rfl hdiv2.le
    have hX2 : X ≤ 2 ^ (d * (t + 1)) := by
      calc X ≤ p ^ n := hlt.le
        _ ≤ (2 ^ p) ^ n := Nat.pow_le_pow_left (L6_aux3 p).le n
        _ = 2 ^ (p * n) := (pow_mul 2 p n).symm
        _ ≤ 2 ^ (d * (t + 1)) := Nat.pow_le_pow_right (by norm_num) hpn
    have hexp : c * (d + 1) + d * (t + 1) ≤ t * (d + 1) := by nlinarith [ht, hT]
    have hc2 : c < 2 ^ c := L6_aux3 c
    generalize M * ((q + 1) * L + B) = Y at hsum ⊢
    have h1 : (2 ^ t * Y) ^ (d + 1) ≤ (c * X) ^ (d + 1) := Nat.pow_le_pow_left hsum _
    have key2 : 2 ^ (t * (d + 1)) * Y ^ (d + 1) ≤ 2 ^ (t * (d + 1)) * X ^ d := by
      calc 2 ^ (t * (d + 1)) * Y ^ (d + 1) = (2 ^ t * Y) ^ (d + 1) := by rw [mul_pow, pow_mul]
        _ ≤ (c * X) ^ (d + 1) := h1
        _ = c ^ (d + 1) * X * X ^ d := by ring
        _ ≤ (2 ^ c) ^ (d + 1) * 2 ^ (d * (t + 1)) * X ^ d :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hc2.le _) hX2) le_rfl
        _ = 2 ^ (c * (d + 1) + d * (t + 1)) * X ^ d := by rw [← pow_mul, ← pow_add]
        _ ≤ 2 ^ (t * (d + 1)) * X ^ d :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hexp) le_rfl
    exact Nat.le_of_mul_le_mul_left key2 (by positivity)

theorem L7 : ∀ p L M : ℕ, p.Prime → ∃ d N : ℕ, 1 ≤ d ∧ ∀ X ≥ N, (M * ((Finset.range X).filter (fun m => m.centralBinom.factorization p < 2 * ((m + L).descFactorial L).factorization p)).card) ^ (d + 1) ≤ X ^ d := by
  intro p L M hp
  obtain ⟨d, N, hd, h⟩ := L6 p L M hp.two_le
  refine ⟨d, N, hd, fun X hX => ?_⟩
  exact le_trans
    (Nat.pow_le_pow_left
      (Nat.mul_le_mul (le_refl M) (L5 p L X ((Nat.log p X + 1) / (8 * p)) hp)) (d + 1))
    (h X hX)

theorem L8 : ∀ a X d d' : ℕ, 1 ≤ d → d ≤ d' → a ^ (d + 1) ≤ X ^ d → a ^ (d' + 1) ≤ X ^ d' := by
  intro a X d d' hd hdd' h
  have haX : a ≤ X := by
    by_contra hlt
    push_neg at hlt
    have h1 : X ^ d < a ^ d := Nat.pow_lt_pow_left hlt (by omega)
    have ha : 0 < a := by omega
    have h2 : a ^ d ≤ a ^ (d + 1) := Nat.pow_le_pow_right ha (by omega)
    omega
  calc a ^ (d' + 1) = a ^ (d + 1) * a ^ (d' - d) := by
        rw [← pow_add]; congr 1; omega
    _ ≤ X ^ d * X ^ (d' - d) := Nat.mul_le_mul h (Nat.pow_le_pow_left haX _)
    _ = X ^ d' := by
        rw [← pow_add]; congr 1; omega

theorem L9 : ∀ (S : Finset ℕ) (f : ℕ → ℕ → ℕ), (∀ p ∈ S, ∃ d N : ℕ, 1 ≤ d ∧ ∀ X ≥ N, (S.card * f p X) ^ (d + 1) ≤ X ^ d) → ∃ d N : ℕ, 1 ≤ d ∧ ∀ X ≥ N, (∑ p ∈ S, f p X) ^ (d + 1) ≤ X ^ d := by
  intro S f h
  choose! dd NN hd hb using h
  refine ⟨max 1 (S.sup dd), S.sup NN, le_max_left _ _, ?_⟩
  intro X hX
  rcases S.eq_empty_or_nonempty with hS | hS
  · subst hS
    rw [Finset.sum_empty, zero_pow (Nat.succ_ne_zero _)]
    exact Nat.zero_le _
  · obtain ⟨p0, hp0, hmax⟩ := Finset.exists_max_image S (fun p => f p X) hS
    have hsum : ∑ p ∈ S, f p X ≤ S.card * f p0 X := by
      have := Finset.sum_le_card_nsmul S (fun p => f p X) (f p0 X) hmax
      rw [smul_eq_mul] at this
      exact this
    have hdle : dd p0 ≤ max 1 (S.sup dd) :=
      le_trans (Finset.le_sup (f := dd) hp0) (le_max_right _ _)
    have hN : NN p0 ≤ X := le_trans (Finset.le_sup (f := NN) hp0) hX
    have key := L8 (S.card * f p0 X) X (dd p0) (max 1 (S.sup dd)) (hd p0 hp0) hdle
      (hb p0 hp0 X hN)
    exact le_trans (Nat.pow_le_pow_left hsum _) key

theorem L10 : ∀ L C : ℕ, 0 < C → ∃ d N : ℕ, 1 ≤ d ∧ ∀ X ≥ N, ((Finset.range X).filter (fun m => ∃ p ∈ C.primeFactors, m.centralBinom.factorization p < 2 * ((m + L).descFactorial L).factorization p)).card ^ (d + 1) ≤ X ^ d := by
  intro L C _
  obtain ⟨d, N, hd, h⟩ := L9 C.primeFactors
    (fun p X => ((Finset.range X).filter (fun m => m.centralBinom.factorization p < 2 * ((m + L).descFactorial L).factorization p)).card)
    (fun p hp => L7 p L C.primeFactors.card (Nat.prime_of_mem_primeFactors hp))
  refine ⟨d, N, hd, fun X hX => ?_⟩
  have hsub : (Finset.range X).filter (fun m => ∃ p ∈ C.primeFactors, m.centralBinom.factorization p < 2 * ((m + L).descFactorial L).factorization p)
      ⊆ C.primeFactors.biUnion (fun p => (Finset.range X).filter (fun m => m.centralBinom.factorization p < 2 * ((m + L).descFactorial L).factorization p)) := by
    intro m hm
    rw [Finset.mem_filter] at hm
    obtain ⟨hr, p, hp, hlt⟩ := hm
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hr, hlt⟩⟩
  have hcard : ((Finset.range X).filter (fun m => ∃ p ∈ C.primeFactors, m.centralBinom.factorization p < 2 * ((m + L).descFactorial L).factorization p)).card
      ≤ ∑ p ∈ C.primeFactors, ((Finset.range X).filter (fun m => m.centralBinom.factorization p < 2 * ((m + L).descFactorial L).factorization p)).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  exact le_trans (Nat.pow_le_pow_left hcard (d + 1)) (h X hX)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3_H4_R2.H1 := by
  exact fun L C hC => L10 L C hC

import OMAStatements.S_mo_228095

noncomputable def Hh (n : ℕ) : ℝ := ∑ k ∈ Finset.Ioc 0 n, (1:ℝ) / k

lemma Hh_succ (n : ℕ) : Hh (n+1) = Hh n + 1 / ((n:ℝ)+1) := by
  unfold Hh
  rw [Finset.sum_Ioc_succ_top (by omega)]
  push_cast; ring

lemma log_step (n : ℕ) (hn : 1 ≤ n) :
    2 / (2 * (n:ℝ) + 1) ≤ Real.log (2 * ((n:ℝ) + 1)) - Real.log (2 * n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h := Real.hasSum_log_one_add_inv hn'
  have h0 := le_hasSum h 0 (fun i _ => by positivity)
  simp only [mul_zero, zero_add, Nat.cast_zero, pow_one, div_one, mul_one] at h0
  have hl : Real.log (2 * ((n:ℝ) + 1)) - Real.log (2 * n) = Real.log (1 + (n:ℝ)⁻¹) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [hl]
  have : 2 * (1 / (2 * (n:ℝ) + 1)) = 2 / (2 * n + 1) := by ring
  linarith

lemma E_bound (n : ℕ) (hn : 1 ≤ n) :
    2 * Hh (2 * n) - Hh n ≤ Real.log (2 * n) + 3 / 2 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h2 := Real.log_two_gt_d9
    have : Hh 2 = 3/2 := by
      unfold Hh
      simp [Finset.sum_Ioc_succ_top]; norm_num
    have h1 : Hh 1 = 1 := by
      unfold Hh; simp
    rw [show 2 * 1 = 2 from rfl, this, h1]
    norm_num
    linarith
  | succ n hn ih =>
    have e : Hh (2 * (n+1)) = Hh (2*n) + 1 / ((2*n:ℕ) + 1 : ℝ) + 1 / (((2*n+1 : ℕ):ℝ) + 1) := by
      rw [show 2 * (n+1) = (2*n+1)+1 by ring, Hh_succ, Hh_succ]
    have e2 := Hh_succ n
    have ls := log_step n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    push_cast at e ⊢
    rw [e, e2]
    have : 2 * (1 / (2 * (n:ℝ) + 1) + 1 / (2 * n + 1 + 1)) - 1 / ((n:ℝ) + 1) = 2 / (2 * n + 1) := by
      field_simp; ring
    nlinarith [this]

lemma cnt1 (c : ℝ) (hc : 0 ≤ c) (s : Finset ℕ) (h : ∀ y ∈ s, c < y ∧ (y:ℝ) ≤ 2 * c) :
    (s.card : ℝ) ≤ c + 1 / 2 := by
  have hsub : s ⊆ Finset.Ioc ⌊c⌋₊ ⌊2 * c⌋₊ := by
    intro y hy
    obtain ⟨h1, h2⟩ := h y hy
    rw [Finset.mem_Ioc]
    refine ⟨?_, Nat.le_floor h2⟩
    have : (⌊c⌋₊ : ℝ) < y := lt_of_le_of_lt (Nat.floor_le hc) h1
    exact_mod_cast this
  have hcard : s.card ≤ ⌊2 * c⌋₊ - ⌊c⌋₊ := by
    have := Finset.card_le_card hsub
    simpa using this
  set n := ⌊c⌋₊ with hn
  set m := ⌊2 * c⌋₊ with hm
  have hnm : n ≤ m := Nat.floor_le_floor (by linarith)
  have hn1 : (n : ℝ) ≤ c := Nat.floor_le hc
  have hn2 : c < n + 1 := Nat.lt_floor_add_one c
  have hm1 : (m : ℝ) ≤ 2 * c := Nat.floor_le (by linarith)
  have hm2 : 2 * c < m + 1 := Nat.lt_floor_add_one (2 * c)
  have hc1 : ((s.card : ℕ) : ℝ) ≤ ((m - n : ℕ) : ℝ) := by exact_mod_cast hcard
  rw [Nat.cast_sub hnm] at hc1
  by_cases hcase : c < n + 1 / 2
  · have : (m : ℝ) < 2 * n + 1 := by linarith
    have hm' : m ≤ 2 * n := by
      have : m < 2 * n + 1 := by exact_mod_cast this
      omega
    have : (m : ℝ) ≤ 2 * n := by exact_mod_cast hm'
    linarith
  · have : (m : ℝ) < 2 * n + 2 := by linarith
    have hm' : m ≤ 2 * n + 1 := by
      have : m < 2 * n + 2 := by exact_mod_cast this
      omega
    have : (m : ℝ) ≤ 2 * n + 1 := by exact_mod_cast hm'
    linarith

lemma cnt2 (L U : ℝ) (hL : 0 ≤ L) (hLU : L ≤ U) (s : Finset ℕ)
    (h : ∀ y ∈ s, L ≤ y ∧ (y:ℝ) ≤ U) : (s.card : ℝ) ≤ U - L + 1 := by
  have hU : 0 ≤ U := le_trans hL hLU
  have hsub : s ⊆ Finset.Icc ⌈L⌉₊ ⌊U⌋₊ := by
    intro y hy
    obtain ⟨h1, h2⟩ := h y hy
    rw [Finset.mem_Icc]
    exact ⟨Nat.ceil_le.mpr h1, Nat.le_floor h2⟩
  have hcard : s.card ≤ ⌊U⌋₊ + 1 - ⌈L⌉₊ := by
    have := Finset.card_le_card hsub
    simpa using this
  have h1 : (⌈L⌉₊ : ℝ) < L + 1 := Nat.ceil_lt_add_one hL
  have h2 : U < ⌊U⌋₊ + 1 := Nat.lt_floor_add_one U
  have h3 : ⌈L⌉₊ ≤ ⌊U⌋₊ + 1 := by
    have : (⌈L⌉₊ : ℝ) < ⌊U⌋₊ + 2 := by linarith
    have : ⌈L⌉₊ < ⌊U⌋₊ + 2 := by exact_mod_cast this
    omega
  have hc1 : ((s.card : ℕ) : ℝ) ≤ ((⌊U⌋₊ + 1 - ⌈L⌉₊ : ℕ) : ℝ) := by exact_mod_cast hcard
  rw [Nat.cast_sub h3] at hc1
  have h4 : (⌊U⌋₊ : ℝ) ≤ U := Nat.floor_le hU
  have h5 : L ≤ ⌈L⌉₊ := Nat.le_ceil L
  push_cast at hc1
  linarith

noncomputable def gk (a b k : ℕ) : ℝ :=
  if k ≤ a then (b:ℝ) + (a:ℝ) * b / k + 1 / 2
  else (b:ℝ) + 2 * a * b / k - (b:ℝ) * k / a + 1

def Yset (a b k : ℕ) : Finset ℕ :=
  (Finset.range (2 * b * (a + k) + 1)).filter
    (fun y => b * (a + k) ≤ a * y ∧ b * (a + k) < y * k ∧ y * k ≤ 2 * b * (a + k))

lemma Yset_card (a b k : ℕ) (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hk2 : k ≤ 2 * a) :
    ((Yset a b k).card : ℝ) ≤ gk a b k := by
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  unfold gk
  split_ifs with hka
  · have key := cnt1 ((b:ℝ) * (a + k) / k) (by positivity) (Yset a b k) (by
      intro y hy
      simp only [Yset, Finset.mem_filter] at hy
      obtain ⟨_, h1, h2, h3⟩ := hy
      constructor
      · rw [div_lt_iff₀ hk']
        exact_mod_cast h2
      · have : (y:ℝ) * k ≤ 2 * b * (a + k) := by exact_mod_cast h3
        rw [show 2 * ((b:ℝ) * (a + k) / k) = 2 * b * (a + k) / k by ring, le_div_iff₀ hk']
        exact this)
    have e : (b:ℝ) * (a + k) / k = b + a * b / k := by field_simp; ring
    rw [e] at key
    exact key
  · have hk3 : (a:ℝ) ≤ k := by exact_mod_cast (not_le.mp hka).le
    have hk4 : (k:ℝ) ≤ 2 * a := by exact_mod_cast hk2
    have key := cnt2 ((b:ℝ) * (a + k) / a) (2 * b * (a + k) / k) (by positivity) (by
      rw [div_le_div_iff₀ ha' hk']
      nlinarith [mul_pos hb' (add_pos ha' hk')]) (Yset a b k) (by
      intro y hy
      simp only [Yset, Finset.mem_filter] at hy
      obtain ⟨_, h1, h2, h3⟩ := hy
      constructor
      · rw [div_le_iff₀ ha']
        have : (b:ℝ) * (a + k) ≤ a * y := by exact_mod_cast h1
        linarith
      · have : (y:ℝ) * k ≤ 2 * b * (a + k) := by exact_mod_cast h3
        rw [le_div_iff₀ hk']
        exact this)
    have e : 2 * (b:ℝ) * (a + k) / k - (b:ℝ) * (a + k) / a + 1 =
        b + 2 * a * b / k - b * k / a + 1 := by field_simp; ring
    rw [e] at key
    exact key


lemma sum_id_Ioc (a m : ℕ) :
    ∑ k ∈ Finset.Ioc a (a + m), (k:ℝ) = m * a + (m:ℝ) * (m + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, Finset.sum_Ioc_succ_top (by omega), ih]
    push_cast; ring

lemma gk_sum (a b : ℕ) (ha : 0 < a) :
    ∑ k ∈ Finset.Ioc 0 (2 * a), gk a b k =
      (a:ℝ) * b * (1 / 2 + 2 * Hh (2 * a) - Hh a) + (3 * a - b) / 2 := by
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le a) (by omega : a ≤ 2 * a)]
  have s1 : ∑ k ∈ Finset.Ioc 0 a, gk a b k =
      a * ((b:ℝ) + 1 / 2) + (a:ℝ) * b * Hh a := by
    have : ∀ k ∈ Finset.Ioc 0 a, gk a b k = ((b:ℝ) + 1 / 2) + (a:ℝ) * b * (1 / k) := by
      intro k hk
      rw [Finset.mem_Ioc] at hk
      unfold gk
      rw [if_pos hk.2]
      ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [Hh]
    ring
  have hH : Hh (2 * a) - Hh a = ∑ k ∈ Finset.Ioc a (2 * a), (1:ℝ) / k := by
    unfold Hh
    rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le a) (by omega : a ≤ 2 * a)]
    ring
  have s2 : ∑ k ∈ Finset.Ioc a (2 * a), gk a b k =
      a * ((b:ℝ) + 1) + 2 * a * b * (Hh (2 * a) - Hh a) - (b:ℝ) / a * (a * (3 * a + 1) / 2) := by
    have : ∀ k ∈ Finset.Ioc a (2 * a), gk a b k =
        ((b:ℝ) + 1) + 2 * a * b * (1 / k) - (b:ℝ) / a * k := by
      intro k hk
      rw [Finset.mem_Ioc] at hk
      unfold gk
      rw [if_neg (by omega)]
      have hk0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      field_simp
      ring
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hH]
    have h3 := sum_id_Ioc a a
    rw [show a + a = 2 * a by ring] at h3
    rw [h3]
    have hc : (Finset.Ioc a (2 * a)).card = a := by simp; omega
    rw [Finset.sum_const, hc]
    simp only [nsmul_eq_mul]
    field_simp
    ring
  rw [s1, s2]
  field_simp
  ring

def Tset (A B C : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {t | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧
    A * t.2.1 * t.2.2 + B * t.1 * t.2.2 + C * t.1 * t.2.1 = t.1 * t.2.1 * t.2.2 ∧
    B * t.1 ≤ A * t.2.1 ∧ C * t.2.1 ≤ B * t.2.2}

noncomputable def FF (a b : ℕ) : ℝ :=
  (a:ℝ) * b * (1 / 2 + 2 * Hh (2 * a) - Hh a) + (3 * a - b) / 2

lemma Tset_bound (A B C : ℕ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    (Tset A B C).Finite ∧ (((Tset A B C).ncard : ℕ) : ℝ) ≤ FF A B := by
  let P : Finset (Σ _ : ℕ, ℕ) := (Finset.Ioc 0 (2 * A)).sigma (fun k => Yset A B k)
  let φ : ℕ × ℕ × ℕ → (Σ _ : ℕ, ℕ) := fun t => ⟨t.1 - A, t.2.1⟩
  have hmaps : Set.MapsTo φ (Tset A B C) (P : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨X, Y, Z⟩ ⟨hX, hY, hZ, he, h1, h2⟩
    simp only at hX hY hZ he h1 h2
    have hXA : A < X := by
      by_contra hcon
      have : X ≤ A := not_lt.mp hcon
      have : X * Y * Z ≤ A * Y * Z := by
        apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; exact this
      have : 0 < B * X * Z := by positivity
      omega
    obtain ⟨k, rfl⟩ : ∃ k, X = A + k := ⟨X - A, by omega⟩
    have hk : 0 < k := by omega
    have e1 : B * (A + k) * Z ≤ A * Y * Z := Nat.mul_le_mul_right Z h1
    have e2 : C * (A + k) * Y ≤ B * (A + k) * Z := by
      have := Nat.mul_le_mul_left (A + k) h2
      nlinarith
    have hk' : k * Y * Z = B * (A + k) * Z + C * (A + k) * Y := by
      have : (A + k) * Y * Z = A * Y * Z + k * Y * Z := by ring
      omega
    have hX3 : k ≤ 2 * A := by
      have : (A + k) * Y * Z ≤ (3 * A) * Y * Z := by nlinarith
      have h4 : A + k ≤ 3 * A := by
        have hYZ : 0 < Y * Z := by positivity
        have : (A + k) * (Y * Z) ≤ (3 * A) * (Y * Z) := by nlinarith
        exact Nat.le_of_mul_le_mul_right this hYZ
      omega
    have hii : B * (A + k) < Y * k := by
      by_contra hcon
      have hc : Y * k ≤ B * (A + k) := not_lt.mp hcon
      have : Y * k * Z ≤ B * (A + k) * Z := Nat.mul_le_mul_right Z hc
      have : 0 < C * (A + k) * Y := by positivity
      nlinarith
    have hiii : Y * k ≤ 2 * B * (A + k) := by
      have : Y * k * Z ≤ 2 * B * (A + k) * Z := by nlinarith
      exact Nat.le_of_mul_le_mul_right this hZ
    have hk0 : A + k - A = k := by omega
    simp only [P, φ, Finset.mem_coe, Finset.mem_sigma, Finset.mem_Ioc, Yset,
      Finset.mem_filter, Finset.mem_range, hk0]
    refine ⟨⟨hk, hX3⟩, ⟨?_, h1, hii, hiii⟩⟩
    nlinarith
  have hinj : Set.InjOn φ (Tset A B C) := by
    rintro ⟨X, Y, Z⟩ ⟨hX, hY, hZ, he, h1, h2⟩ ⟨X', Y', Z'⟩ ⟨hX', hY', hZ', he', h1', h2'⟩ hφ
    simp only at hX hY hZ he h1 h2 hX' hY' hZ' he' h1' h2'
    have hXA : A < X := by
      by_contra hcon
      have : X ≤ A := not_lt.mp hcon
      have : X * Y * Z ≤ A * Y * Z := by
        apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; exact this
      have : 0 < B * X * Z := by positivity
      omega
    have hXA' : A < X' := by
      by_contra hcon
      have : X' ≤ A := not_lt.mp hcon
      have : X' * Y' * Z' ≤ A * Y' * Z' := by
        apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; exact this
      have : 0 < B * X' * Z' := by positivity
      omega
    have hφ' := hφ
    simp only [φ, Sigma.mk.injEq, heq_eq_eq] at hφ'
    obtain ⟨hx, hy⟩ := hφ'
    have hx2 : X = X' := by omega
    subst hx2; subst hy
    have eZ : (Z : ℤ) * (X * Y - A * Y - B * X) = C * X * Y := by
      have : (A:ℤ) * Y * Z + B * X * Z + C * X * Y = X * Y * Z := by exact_mod_cast he
      linarith
    have eZ' : (Z' : ℤ) * (X * Y - A * Y - B * X) = C * X * Y := by
      have : (A:ℤ) * Y * Z' + B * X * Z' + C * X * Y = X * Y * Z' := by exact_mod_cast he'
      linarith
    have hpos : (0:ℤ) < C * X * Y := by positivity
    have hD : (X * Y - A * Y - B * X : ℤ) ≠ 0 := by
      intro h0
      rw [h0] at eZ
      linarith
    have : (Z : ℤ) = Z' := mul_right_cancel₀ hD (eZ.trans eZ'.symm)
    have : Z = Z' := by exact_mod_cast this
    rw [this]
  have hfin : (Tset A B C).Finite := Set.Finite.of_injOn hmaps hinj P.finite_toSet
  refine ⟨hfin, ?_⟩
  have hle := Set.ncard_le_ncard_of_injOn φ (fun a ha => hmaps ha) hinj P.finite_toSet
  rw [Set.ncard_coe_finset] at hle
  have hP : (P.card : ℝ) ≤ FF A B := by
    rw [Finset.card_sigma]
    push_cast
    calc ∑ k ∈ Finset.Ioc 0 (2 * A), (((Yset A B k).card : ℕ) : ℝ)
        ≤ ∑ k ∈ Finset.Ioc 0 (2 * A), gk A B k := by
          apply Finset.sum_le_sum
          intro k hk
          rw [Finset.mem_Ioc] at hk
          exact Yset_card A B k hA hB hk.1 hk.2
      _ = FF A B := gk_sum A B hA
  calc (((Tset A B C).ncard : ℕ) : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hle
    _ ≤ FF A B := hP

lemma mem_T (A B C X Y Z : ℕ) (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z)
    (e : (A : ℚ) / X + (B : ℚ) / Y + (C : ℚ) / Z = 1)
    (h1 : (B : ℚ) / Y ≤ (A : ℚ) / X) (h2 : (C : ℚ) / Z ≤ (B : ℚ) / Y) :
    (X, Y, Z) ∈ Tset A B C := by
  have hX' : (0:ℚ) < X := by exact_mod_cast hX
  have hY' : (0:ℚ) < Y := by exact_mod_cast hY
  have hZ' : (0:ℚ) < Z := by exact_mod_cast hZ
  refine ⟨hX, hY, hZ, ?_, ?_, ?_⟩
  · have : (A:ℚ) * Y * Z + B * X * Z + C * X * Y = X * Y * Z := by
      field_simp at e
      linarith
    exact_mod_cast this
  · rw [div_le_div_iff₀ hY' hX'] at h1
    exact_mod_cast (by linarith : (B:ℚ) * X ≤ A * Y)
  · rw [div_le_div_iff₀ hZ' hY'] at h2
    exact_mod_cast (by linarith : (C:ℚ) * Y ≤ B * Z)

lemma pair_bound (a b a1 a2 : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a * b ≤ a1 * a2)
    (haa : a ≤ a1) (hbb : b ≤ a1) :
    FF a b + FF b a ≤ (a1 : ℝ) * a2 * (6 + 2 * Real.log (2 * a1)) := by
  have hEa := E_bound a ha
  have hEb := E_bound b hb
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have ha1 : (1:ℝ) ≤ a1 := by exact_mod_cast (le_trans ha haa)
  have la : Real.log (2 * a) ≤ Real.log (2 * a1) :=
    Real.log_le_log (by positivity) (by have : (a:ℝ) ≤ a1 := by exact_mod_cast haa
                                        linarith)
  have lb : Real.log (2 * b) ≤ Real.log (2 * a1) :=
    Real.log_le_log (by positivity) (by have : (b:ℝ) ≤ a1 := by exact_mod_cast hbb
                                        linarith)
  have hL : 0 ≤ Real.log (2 * a1) := Real.log_nonneg (by linarith)
  have hab' : (a:ℝ) * b ≤ a1 * a2 := by exact_mod_cast hab
  have hab1 : (1:ℝ) ≤ a * b := by
    have : 1 ≤ a * b := Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact_mod_cast this
  have hsum : (a:ℝ) + b ≤ 2 * (a * b) := by
    have h1 : (1:ℝ) ≤ a := by exact_mod_cast ha
    have h2 : (1:ℝ) ≤ b := by exact_mod_cast hb
    nlinarith
  unfold FF
  have hprod : 0 ≤ (a:ℝ) * b := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (show 2 * Hh (2 * a) - Hh a + (2 * Hh (2 * b) - Hh b)
    ≤ 2 * Real.log (2 * a1) + 3 by linarith) hprod,
    mul_le_mul_of_nonneg_right hab' (show (0:ℝ) ≤ 6 + 2 * Real.log (2 * a1) by linarith)]

lemma final : ∀ a₁ a₂ a₃ : ℕ, 0 < a₃ → a₃ ≤ a₂ → a₂ ≤ a₁ →
    {x : ℕ × ℕ × ℕ | 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2 ∧
      (a₁ : ℚ) / x.1 + (a₂ : ℚ) / x.2.1 + (a₃ : ℚ) / x.2.2 = 1}.Finite ∧
    (({x : ℕ × ℕ × ℕ | 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2 ∧
      (a₁ : ℚ) / x.1 + (a₂ : ℚ) / x.2.1 + (a₃ : ℚ) / x.2.2 = 1}.ncard : ℕ) : ℝ) ≤
      6 * (a₁ : ℝ) * a₂ * (3 + Real.log (2 * a₁)) := by
  intro a1 a2 a3 h3 h32 h21
  have h2 : 0 < a2 := lt_of_lt_of_le h3 h32
  have h1 : 0 < a1 := lt_of_lt_of_le h2 h21
  -- the six pieces
  obtain ⟨f123, b123⟩ := Tset_bound a1 a2 a3 h1 h2 h3
  obtain ⟨f132, b132⟩ := Tset_bound a1 a3 a2 h1 h3 h2
  obtain ⟨f213, b213⟩ := Tset_bound a2 a1 a3 h2 h1 h3
  obtain ⟨f231, b231⟩ := Tset_bound a2 a3 a1 h2 h3 h1
  obtain ⟨f312, b312⟩ := Tset_bound a3 a1 a2 h3 h1 h2
  obtain ⟨f321, b321⟩ := Tset_bound a3 a2 a1 h3 h2 h1
  let V1 : Set (ℕ × ℕ × ℕ) := (fun t => t) '' Tset a1 a2 a3
  let V2 : Set (ℕ × ℕ × ℕ) := (fun t => (t.1, t.2.2, t.2.1)) '' Tset a1 a3 a2
  let V3 : Set (ℕ × ℕ × ℕ) := (fun t => (t.2.1, t.1, t.2.2)) '' Tset a2 a1 a3
  let V4 : Set (ℕ × ℕ × ℕ) := (fun t => (t.2.2, t.1, t.2.1)) '' Tset a2 a3 a1
  let V5 : Set (ℕ × ℕ × ℕ) := (fun t => (t.2.1, t.2.2, t.1)) '' Tset a3 a1 a2
  let V6 : Set (ℕ × ℕ × ℕ) := (fun t => (t.2.2, t.2.1, t.1)) '' Tset a3 a2 a1
  have hsub : {x : ℕ × ℕ × ℕ | 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2 ∧
      (a1 : ℚ) / x.1 + (a2 : ℚ) / x.2.1 + (a3 : ℚ) / x.2.2 = 1} ⊆ V1 ∪ V2 ∪ V3 ∪ V4 ∪ V5 ∪ V6 := by
    rintro ⟨x1, x2, x3⟩ ⟨hx1, hx2, hx3, e⟩
    simp only at hx1 hx2 hx3 e
    rcases le_total ((a1:ℚ) / x1) ((a2:ℚ) / x2) with c12 | c12
    · rcases le_total ((a2:ℚ) / x2) ((a3:ℚ) / x3) with c23 | c23
      · exact Or.inr ⟨(x3, x2, x1), mem_T a3 a2 a1 x3 x2 x1 hx3 hx2 hx1 (by linarith) c23 c12, rfl⟩
      · rcases le_total ((a1:ℚ) / x1) ((a3:ℚ) / x3) with c13 | c13
        · exact Or.inl (Or.inl (Or.inr
            ⟨(x2, x3, x1), mem_T a2 a3 a1 x2 x3 x1 hx2 hx3 hx1 (by linarith) c23 c13, rfl⟩))
        · exact Or.inl (Or.inl (Or.inl (Or.inr
            ⟨(x2, x1, x3), mem_T a2 a1 a3 x2 x1 x3 hx2 hx1 hx3 (by linarith) c12 c13, rfl⟩)))
    · rcases le_total ((a2:ℚ) / x2) ((a3:ℚ) / x3) with c23 | c23
      · rcases le_total ((a1:ℚ) / x1) ((a3:ℚ) / x3) with c13 | c13
        · exact Or.inl (Or.inr
            ⟨(x3, x1, x2), mem_T a3 a1 a2 x3 x1 x2 hx3 hx1 hx2 (by linarith) c13 c12, rfl⟩)
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
            ⟨(x1, x3, x2), mem_T a1 a3 a2 x1 x3 x2 hx1 hx3 hx2 (by linarith) c13 c23, rfl⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
          ⟨(x1, x2, x3), mem_T a1 a2 a3 x1 x2 x3 hx1 hx2 hx3 (by linarith) c12 c23, rfl⟩))))
  have hfinU : (V1 ∪ V2 ∪ V3 ∪ V4 ∪ V5 ∪ V6).Finite :=
    (((((f123.image _).union (f132.image _)).union (f213.image _)).union (f231.image _)).union
      (f312.image _)).union (f321.image _)
  refine ⟨hfinU.subset hsub, ?_⟩
  have n1 : V1.ncard ≤ (Tset a1 a2 a3).ncard := Set.ncard_image_le f123
  have n2 : V2.ncard ≤ (Tset a1 a3 a2).ncard := Set.ncard_image_le f132
  have n3 : V3.ncard ≤ (Tset a2 a1 a3).ncard := Set.ncard_image_le f213
  have n4 : V4.ncard ≤ (Tset a2 a3 a1).ncard := Set.ncard_image_le f231
  have n5 : V5.ncard ≤ (Tset a3 a1 a2).ncard := Set.ncard_image_le f312
  have n6 : V6.ncard ≤ (Tset a3 a2 a1).ncard := Set.ncard_image_le f321
  have hU : (V1 ∪ V2 ∪ V3 ∪ V4 ∪ V5 ∪ V6).ncard ≤
      V1.ncard + V2.ncard + V3.ncard + V4.ncard + V5.ncard + V6.ncard := by
    refine le_trans (Set.ncard_union_le _ _) ?_
    have := Set.ncard_union_le (V1 ∪ V2 ∪ V3 ∪ V4) V5
    have := Set.ncard_union_le (V1 ∪ V2 ∪ V3) V4
    have := Set.ncard_union_le (V1 ∪ V2) V3
    have := Set.ncard_union_le V1 V2
    omega
  have hS := Set.ncard_le_ncard hsub hfinU
  have hN : ((Set.ncard {x : ℕ × ℕ × ℕ | 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2 ∧
      (a1 : ℚ) / x.1 + (a2 : ℚ) / x.2.1 + (a3 : ℚ) / x.2.2 = 1} : ℕ) : ℝ) ≤
      (Tset a1 a2 a3).ncard + (Tset a1 a3 a2).ncard + (Tset a2 a1 a3).ncard +
      (Tset a2 a3 a1).ncard + (Tset a3 a1 a2).ncard + (Tset a3 a2 a1).ncard := by
    exact_mod_cast (by omega : Set.ncard {x : ℕ × ℕ × ℕ | 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2 ∧
      (a1 : ℚ) / x.1 + (a2 : ℚ) / x.2.1 + (a3 : ℚ) / x.2.2 = 1} ≤
      (Tset a1 a2 a3).ncard + (Tset a1 a3 a2).ncard + (Tset a2 a1 a3).ncard +
      (Tset a2 a3 a1).ncard + (Tset a3 a1 a2).ncard + (Tset a3 a2 a1).ncard)
  have p12 := pair_bound a1 a2 a1 a2 h1 h2 le_rfl le_rfl h21
  have p13 := pair_bound a1 a3 a1 a2 h1 h3 (Nat.mul_le_mul_left a1 h32) le_rfl (le_trans h32 h21)
  have p23 := pair_bound a2 a3 a1 a2 h2 h3 (Nat.mul_le_mul h21 h32) h21 (le_trans h32 h21)
  have p12' : FF a1 a2 + FF a2 a1 ≤ (a1 : ℝ) * a2 * (6 + 2 * Real.log (2 * a1)) := p12
  nlinarith [p12, p13, p23]

theorem OMA.solution : type_of% @OMA.S_mo_228095.main := final

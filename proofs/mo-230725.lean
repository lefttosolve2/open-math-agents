import OMAStatements.S_mo_230725

namespace OMA.S_mo_230725

def candidateModulus (K : ℕ) (t : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  (((t.2.1 : ℤ) * (t.1 : ℤ) ^ 2 - (t.2.2.1 : ℤ) * t.1 -
      ((t.2.2.2 : ℤ) - K)) / (t.2.1 : ℤ) ^ 2).toNat

def residueBox (T K : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  Finset.range T ×ˢ (Finset.range K ×ˢ (Finset.range K ×ˢ Finset.range (2 * K)))

theorem card_residueBox (T K : ℕ) :
    (residueBox T K).card = T * (K * (K * (2 * K))) := by
  simp [residueBox]

theorem mem_candidateModuli {a b A T K : ℕ} (ha : 0 < a) (hAa : A ≤ a)
    (hab : a < b ^ 2) (hT : T ^ 2 ≤ A * K) (hb : b < T)
    (hr : b ^ 2 % a < T) (hs : b ^ 3 % a < T) :
    a ∈ (residueBox T K).image (candidateModulus K) := by
  let r := b ^ 2 % a
  let s := b ^ 3 % a
  let k := b ^ 2 / a
  let l := b * r / a
  -- Multiplying w by a gives a difference of two products of bounded residues.
  let w : ℤ := (k : ℤ) * r - (l : ℤ) * b
  have hbr : b * r % a = s := by
    dsimp [r, s]
    rw [Nat.mul_mod_mod, ← pow_succ' b 2]
  have h₁ : (r : ℤ) + (a : ℤ) * k = (b : ℤ) ^ 2 := by
    exact_mod_cast Nat.mod_add_div (b ^ 2) a
  have h₂ : (s : ℤ) + (a : ℤ) * l = (b : ℤ) * r := by
    exact_mod_cast (show s + a * l = b * r by
      simpa only [hbr] using Nat.mod_add_div (b * r) a)
  have hw : (a : ℤ) * w = (b : ℤ) * s - (r : ℤ) ^ 2 := by
    dsimp only [w]
    linear_combination (r : ℤ) * h₁ - (b : ℤ) * h₂
  have hdet : (k : ℤ) * (b : ℤ) ^ 2 - (l : ℤ) * b - w = (a : ℤ) * (k : ℤ) ^ 2 := by
    dsimp only [w]
    linear_combination -(k : ℤ) * h₁
  have haZ : 0 < (a : ℤ) := by exact_mod_cast ha
  have hkZ : 0 < (k : ℤ) := by exact_mod_cast Nat.div_pos hab.le ha
  have hbound : (T : ℤ) ^ 2 ≤ (a : ℤ) * K := by
    exact_mod_cast hT.trans (Nat.mul_le_mul_right K hAa)
  have prodBound {x y : ℕ} (hx : x < T) (hy : y < T) :
      (x : ℤ) * (y : ℤ) < (T : ℤ) ^ 2 := by
    rw [pow_two]
    exact mul_lt_mul'' (by exact_mod_cast hx) (by exact_mod_cast hy)
      (Int.natCast_nonneg x) (Int.natCast_nonneg y)
  have hkl : (k : ℤ) < K := by
    apply (mul_lt_mul_iff_right₀ haZ).mp
    calc
      (a : ℤ) * k ≤ (b : ℤ) ^ 2 := by linarith only [h₁, Int.natCast_nonneg r]
      _ < (T : ℤ) ^ 2 := by simpa only [pow_two] using prodBound hb hb
      _ ≤ (a : ℤ) * K := hbound
  have hll : (l : ℤ) < K := by
    apply (mul_lt_mul_iff_right₀ haZ).mp
    calc
      (a : ℤ) * l ≤ (b : ℤ) * r := by linarith only [h₂, Int.natCast_nonneg s]
      _ < (T : ℤ) ^ 2 := prodBound hb hr
      _ ≤ (a : ℤ) * K := hbound
  have hwlo : -(K : ℤ) < w := by
    apply (mul_lt_mul_iff_right₀ haZ).mp
    rw [mul_neg, hw]
    have hrr : (r : ℤ) ^ 2 < (T : ℤ) ^ 2 := calc
      (r : ℤ) ^ 2 = (r : ℤ) * r := pow_two _
      _ < (T : ℤ) ^ 2 := prodBound (x := r) (y := r) hr hr
    have hbs : 0 ≤ (b : ℤ) * s := by positivity
    linarith only [hrr, hbound, hbs]
  have hwhi : w < (K : ℤ) := by
    apply (mul_lt_mul_iff_right₀ haZ).mp
    rw [hw]
    have hbs := prodBound hb hs
    linarith only [hbs, hbound, sq_nonneg (r : ℤ)]
  let offset := (w + K).toNat
  have hoffset : (offset : ℤ) = w + K :=
    Int.toNat_of_nonneg (by linarith only [hwlo])
  have hoffsetLt : offset < 2 * K := by
    have h : (offset : ℤ) < 2 * (K : ℤ) := by linarith only [hoffset, hwhi]
    exact_mod_cast h
  refine Finset.mem_image.mpr ⟨(b, k, l, offset), ?_, ?_⟩
  · simp only [residueBox, Finset.mem_product, Finset.mem_range]
    exact ⟨hb, by exact_mod_cast hkl, by exact_mod_cast hll, hoffsetLt⟩
  · change (((k : ℤ) * (b : ℤ) ^ 2 - (l : ℤ) * b -
      ((offset : ℤ) - K)) / (k : ℤ) ^ 2).toNat = a
    rw [show (offset : ℤ) - K = w by rw [hoffset, add_sub_cancel_right],
      hdet, Int.mul_ediv_cancel _ (pow_ne_zero _ hkZ.ne'), Int.toNat_natCast]

theorem window_bound {a m : ℕ} (ha : 0 < a) (hm : 0 < m) (ham : a ≤ 2 * m ^ 16) :
    Real.sqrt (a : ℝ) * Real.log (a : ℝ) ≤ ((64 * m ^ 9 : ℕ) : ℝ) := by
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hamR : (a : ℝ) ≤ 2 * (m : ℝ) ^ 16 := by exact_mod_cast ham
  have hsqrt : Real.sqrt (a : ℝ) ≤ 2 * (m : ℝ) ^ 8 := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity, hamR.trans ?_⟩
    nlinarith only [pow_nonneg hmR.le 16]
  have hlog : Real.log (a : ℝ) ≤ 32 * (m : ℝ) := by
    apply (Real.log_le_log haR hamR).trans
    rw [Real.log_mul two_ne_zero (pow_ne_zero _ hmR.ne'), Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    have htwo := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have hmLog := Real.log_le_sub_one_of_pos hmR
    linarith only [htwo, hmLog, hmR]
  have haOne : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  calc
    Real.sqrt (a : ℝ) * Real.log (a : ℝ) ≤ (2 * (m : ℝ) ^ 8) * (32 * (m : ℝ)) :=
      mul_le_mul hsqrt hlog (Real.log_nonneg haOne) (by positivity)
    _ = ((64 * m ^ 9 : ℕ) : ℝ) := by push_cast; ring

theorem mem_candidateModuli_of_three {a A T K : ℕ} (ha : 0 < a) (hAa : A ≤ a)
    (hT : T ^ 2 ≤ A * K)
    (hwindowBound : Real.sqrt (a : ℝ) * Real.log (a : ℝ) ≤ (T : ℝ))
    (hwitness : ∃ b c : ℕ, 0 < b ∧ b < c ∧ c < a ∧
      ∀ i ∈ Finset.Icc 1 3, InWindow a (b ^ i) ∧ InWindow a (c ^ i)) :
    a ∈ (residueBox T K).image (candidateModulus K) := by
  obtain ⟨b, c, hb, hbc, hca, hwindow⟩ := hwitness
  have hba : b < a := hbc.trans hca
  have hbOne : InWindow a b := by
    simpa only [pow_one] using (hwindow 1 (by norm_num [Finset.mem_Icc])).1
  simp only [InWindow, Nat.mod_eq_of_lt hba] at hbOne
  have hbTwo := (hwindow 2 (by norm_num [Finset.mem_Icc])).1
  have hbThree := (hwindow 3 (by norm_num [Finset.mem_Icc])).1
  have hab : a < b ^ 2 := by
    have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
    exact_mod_cast (Real.sqrt_lt' hbR).mp hbOne.1
  exact mem_candidateModuli ha hAa hab hT
    (by exact_mod_cast hbOne.2.trans_le hwindowBound)
    (by exact_mod_cast hbTwo.2.trans_le hwindowBound)
    (by exact_mod_cast hbThree.2.trans_le hwindowBound)

theorem no_full_interval {m : ℕ} (hm : 2 ^ 43 < m) :
    ¬ ∀ a : ℕ, m ^ 16 ≤ a → a < 2 * m ^ 16 →
      ∃ b c : ℕ, 0 < b ∧ b < c ∧ c < a ∧
        ∀ i ∈ Finset.Icc 1 3, InWindow a (b ^ i) ∧ InWindow a (c ^ i) := by
  intro hall
  -- The interval contains m^16 moduli, while the box has size 2^43 * m^15.
  let A := m ^ 16
  let T := 64 * m ^ 9
  let K := 4096 * m ^ 2
  have hmPos : 0 < m := by omega
  have hT : T ^ 2 ≤ A * K := by
    apply le_of_eq
    dsimp only [T, A, K]
    ring
  have hcard : (residueBox T K).card < A := by
    rw [card_residueBox]
    calc
      T * (K * (K * (2 * K))) = 2 ^ 43 * m ^ 15 := by dsimp only [T, K]; ring
      _ < m * m ^ 15 := Nat.mul_lt_mul_of_pos_right hm (pow_pos hmPos _)
      _ = A := by dsimp only [A]; ring
  let moduli := Finset.Ico A (2 * A)
  have hsub : moduli ⊆ (residueBox T K).image (candidateModulus K) := by
    intro a ha
    have ha' : A ≤ a ∧ a < 2 * A := Finset.mem_Ico.mp ha
    have haPos : 0 < a := (pow_pos hmPos 16).trans_le ha'.1
    exact mem_candidateModuli_of_three haPos ha'.1 hT
      (window_bound (m := m) haPos hmPos ha'.2.le) (hall a ha'.1 ha'.2)
  have hle : moduli.card ≤ (residueBox T K).card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  have heq : moduli.card = A := by
    change (Finset.Ico A (2 * A)).card = A
    rw [Nat.card_Ico]
    omega
  exact (hle.not_gt) (hcard.trans_eq heq.symm)

end OMA.S_mo_230725

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_230725.main) := by
  intro h
  obtain ⟨a₀, hall⟩ := h 3
  let m := 2 ^ 43 + (a₀ + 1)
  have hm : 2 ^ 43 < m := by dsimp only [m]; omega
  have hA : a₀ < m ^ 16 := by
    have hlt : a₀ < m := by dsimp only [m]; omega
    exact hlt.trans_le (Nat.le_self_pow (by norm_num) m)
  exact OMA.S_mo_230725.no_full_interval hm (fun a ha _ => hall a (hA.trans_le ha))

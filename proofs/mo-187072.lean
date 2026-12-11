import OMAStatements.S_mo_187072

open OMA.S_mo_187072
open Finset

namespace OMA.Aux187072

lemma e1 : Complex.exp (2 * Real.pi * Complex.I * ((1:ℕ):ℂ) / ((4:ℕ):ℂ)) = Complex.I := by
  have h : (2 * Real.pi * Complex.I * ((1:ℕ):ℂ) / ((4:ℕ):ℂ)) = ((Real.pi/2 : ℝ):ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

lemma e3 : Complex.exp (2 * Real.pi * Complex.I * ((3:ℕ):ℂ) / ((4:ℕ):ℂ)) = -Complex.I := by
  have h : (2 * Real.pi * Complex.I * ((3:ℕ):ℂ) / ((4:ℕ):ℂ))
      = ((3:ℕ):ℂ) * (2 * Real.pi * Complex.I * ((1:ℕ):ℂ) / ((4:ℕ):ℂ)) := by
    push_cast; ring
  rw [h, Complex.exp_nat_mul, e1, pow_succ, Complex.I_sq]
  ring

lemma term (u v : ℤ) (h : 0 < u ^ 2 + v ^ 2) :
    Complex.I ^ (u ^ 2 + v ^ 2).toNat - (-Complex.I) ^ (u ^ 2 + v ^ 2).toNat
      = if Odd (u + v) then 2 * Complex.I else 0 := by
  have hk : (((u ^ 2 + v ^ 2).toNat : ℕ) : ℤ) = u ^ 2 + v ^ 2 := Int.toNat_of_nonneg h.le
  generalize (u ^ 2 + v ^ 2).toNat = k at hk ⊢
  have key : (Odd (u + v) ∧ k % 4 = 1) ∨ (¬ Odd (u + v) ∧ Even k) := by
    rcases Int.even_or_odd' u with ⟨a, ha | ha⟩ <;> rcases Int.even_or_odd' v with ⟨b, hb | hb⟩
    · right
      subst ha hb
      refine ⟨Int.not_odd_iff_even.mpr ⟨a + b, by ring⟩, ?_⟩
      rw [← Int.even_coe_nat, hk]
      exact ⟨2 * a ^ 2 + 2 * b ^ 2, by ring⟩
    · left
      subst ha hb
      refine ⟨⟨a + b, by ring⟩, ?_⟩
      have h2 : (k : ℤ) = 4 * (a ^ 2 + b ^ 2 + b) + 1 := by rw [hk]; ring
      generalize a ^ 2 + b ^ 2 + b = t at h2
      omega
    · left
      subst ha hb
      refine ⟨⟨a + b, by ring⟩, ?_⟩
      have h2 : (k : ℤ) = 4 * (a ^ 2 + b ^ 2 + a) + 1 := by rw [hk]; ring
      generalize a ^ 2 + b ^ 2 + a = t at h2
      omega
    · right
      subst ha hb
      refine ⟨Int.not_odd_iff_even.mpr ⟨a + b + 1, by ring⟩, ?_⟩
      rw [← Int.even_coe_nat, hk]
      exact ⟨2 * a ^ 2 + 2 * a + 2 * b ^ 2 + 2 * b + 1, by ring⟩
  rcases key with ⟨ho, hm⟩ | ⟨ho, he⟩
  · rw [if_pos ho]
    have hI : Complex.I ^ k = Complex.I := by
      have : k = 4 * (k / 4) + 1 := by omega
      rw [this, pow_succ, pow_mul, Complex.I_pow_four, one_pow, one_mul]
    have hodd : Odd k := ⟨2 * (k / 4), by omega⟩
    rw [hodd.neg_pow, hI]
    ring
  · rw [if_neg ho, he.neg_pow]
    ring

lemma diff (x : ℕ) : twist 1 4 x - twist 3 4 x
    = 2 * Complex.I * ((((disk x).filter (fun p : ℤ × ℤ => Odd (p.1 + p.2))).card : ℕ) : ℂ) := by
  unfold twist
  rw [e1, e3, ← Finset.sum_sub_distrib]
  have : ∀ p ∈ disk x, (Complex.I ^ (p.1 ^ 2 + p.2 ^ 2).toNat - (-Complex.I) ^ (p.1 ^ 2 + p.2 ^ 2).toNat)
      = if Odd (p.1 + p.2) then 2 * Complex.I else 0 := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2.1
    exact term p.1 p.2 hp'
  rw [Finset.sum_congr rfl this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  ring

lemma cnt (k : ℕ) : k ^ 2 ≤ ((disk (8 * k ^ 2)).filter (fun p : ℤ × ℤ => Odd (p.1 + p.2))).card := by
  have : (range k ×ˢ range k).card = k ^ 2 := by simp [sq]
  refine le_trans (le_of_eq this.symm) ?_
  apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => ((2 * (p.1 : ℤ), 2 * (p.2 : ℤ) + 1) : ℤ × ℤ))
  · intro p hp
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hp
    obtain ⟨hi, hj⟩ := hp
    have hi' : (p.1 : ℤ) + 1 ≤ k := by exact_mod_cast hi
    have hj' : (p.2 : ℤ) + 1 ≤ k := by exact_mod_cast hj
    have h0 : (0 : ℤ) ≤ p.1 := by positivity
    have h0' : (0 : ℤ) ≤ p.2 := by positivity
    simp only [Finset.mem_coe, Finset.mem_filter, disk, Finset.product_eq_sprod,
      Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, ⟨p.1 + p.2, ?_⟩⟩
    · push_cast; nlinarith
    · push_cast; nlinarith
    · push_cast; nlinarith
    · push_cast; nlinarith
    · nlinarith
    · push_cast; nlinarith
    · ring
  · intro p _ q _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    ext
    · omega
    · omega

end OMA.Aux187072

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_187072.main) := by
  rintro ⟨c, h⟩
  obtain ⟨N1, h1⟩ := h 1 4 (by norm_num) (by norm_num) (by norm_num) (1 / 16) (by norm_num)
  obtain ⟨N3, h3⟩ := h 3 4 (by norm_num) (by norm_num) (by norm_num) (1 / 16) (by norm_num)
  obtain ⟨k, hkd⟩ : ∃ k : ℕ, k = max N1 N3 + 1 := ⟨_, rfl⟩
  have hk0 : 1 ≤ k := by omega
  have hk1 : N1 ≤ 8 * k ^ 2 := by
    have := le_max_left N1 N3
    nlinarith
  have hk3 : N3 ≤ 8 * k ^ 2 := by
    have := le_max_right N1 N3
    nlinarith
  have A := h1 _ hk1
  have B := h3 _ hk3
  have D := OMA.Aux187072.diff (8 * k ^ 2)
  have C := OMA.Aux187072.cnt k
  generalize ((disk (8 * k ^ 2)).filter (fun p : ℤ × ℤ => Odd (p.1 + p.2))).card = m at D C
  generalize twist 1 4 (8 * k ^ 2) = t1 at A D
  generalize twist 3 4 (8 * k ^ 2) = t3 at B D
  generalize c 4 * ((8 * k ^ 2 : ℕ) : ℂ) / ((4 : ℕ) : ℂ) = Z at A B
  have E : ‖t1 - t3‖ ≤ ‖t1 - Z‖ + ‖t3 - Z‖ := by
    have : t1 - t3 = (t1 - Z) - (t3 - Z) := by ring
    rw [this]
    exact norm_sub_le _ _
  have F : ‖t1 - t3‖ = 2 * (m : ℝ) := by
    rw [D, norm_mul, norm_mul]
    simp
  have G : (k : ℝ) ^ 2 ≤ m := by exact_mod_cast C
  have H : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  have A' : ‖t1 - Z‖ ≤ 1 / 16 * (8 * (k : ℝ) ^ 2) := by exact_mod_cast A
  have B' : ‖t3 - Z‖ ≤ 1 / 16 * (8 * (k : ℝ) ^ 2) := by exact_mod_cast B
  nlinarith

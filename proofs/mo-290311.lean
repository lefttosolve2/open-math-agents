import OMAStatements.S_mo_290311

open OMA.S_mo_290311
open scoped BigOperators
namespace KLCounter

lemma kl_form {F : Type} [Field F] [Fintype F] [DecidableEq F] (e : AddChar F ℂ) (b : F) :
    kloostermanSum e 1 b = ∑ r ∈ (Finset.univ.erase (0 : F)), e (r + b/r) := by
  classical
  unfold kloostermanSum
  apply Finset.sum_congr
  · ext; simp
  · simp

lemma kernel_sum {F : Type} [Field F] [Fintype F] [CharP F 2] [DecidableEq F]
    (e : AddChar F ℂ) (he : e ≠ 1) (r s : F) :
    ∑ b : F, e (r+b/r) * e (s+b/s) = if r = s then (Fintype.card F : ℂ) else 0 := by
  have H (b : F) : e (r+b/r) * e (s+b/s) = e (r+s) * e (b*(r⁻¹+s⁻¹)) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    simp only [div_eq_mul_inv]
    ring
  simp_rw [H]
  rw [← Finset.mul_sum, AddChar.sum_mulShift _ (AddChar.IsPrimitive.of_ne_one he)]
  by_cases h : r = s
  · simp [h, CharTwo.add_self_eq_zero]
  · simp [CharTwo.add_eq_zero, h]

lemma moment {F : Type} [Field F] [Fintype F] [CharP F 2]
    (e : AddChar F ℂ) (he : e ≠ 1) :
    ∑ b : F, kloostermanSum e 1 b ^ 2 = (Fintype.card F : ℂ) * (Fintype.card F - 1 : ℂ) := by
  classical
  let D := Finset.univ.erase (0 : F)
  let f := fun (b r : F) => e (r+b/r)
  have hsq (b : F) : kloostermanSum e 1 b ^ 2 = ∑ r ∈ D, ∑ s ∈ D, f b r * f b s := by
    rw [kl_form, sq, Finset.sum_mul]
    simp only [Finset.mul_sum, D, f]
  simp_rw [hsq]
  rw [Finset.sum_comm]
  have hinner (r : F) (hr : r ∈ D) : ∑ b : F, ∑ s ∈ D, f b r * f b s = Fintype.card F := by
    rw [Finset.sum_comm]
    simp only [f, kernel_sum e he]
    simp [hr]
  rw [Finset.sum_congr rfl hinner]
  simp [D, Finset.card_erase_of_mem, Nat.cast_sub (Nat.succ_le_of_lt Fintype.card_pos), nsmul_eq_mul, mul_comm]

lemma kl_zero {F : Type} [Field F] [Fintype F] (e : AddChar F ℂ) (he : e ≠ 1) :
    kloostermanSum e 1 0 = -1 := by
  classical
  rw [kl_form]
  simp only [zero_div, add_zero, Finset.sum_erase_eq_sub (Finset.mem_univ (0 : F)), AddChar.sum_eq_zero_iff_ne_zero.mpr he, AddChar.map_zero_eq_one, zero_sub]

lemma card_bound {F : Type} [Field F] [Fintype F] [CharP F 2]
    (e : AddChar F ℂ) (he : e ≠ 1) (C : ℝ) (hC : 0 < C)
    (h : ∀ b : F, b ≠ 0 → ‖kloostermanSum e 1 b‖ ≤ C) :
    (Fintype.card F : ℝ) ≤ (C+1)^2 + 1 := by
  classical
  have hq : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hq1 : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
  have h_all (b : F) : ‖kloostermanSum e 1 b‖ ≤ C + 1 := by
    by_cases hb : b = 0
    · simp [hb, kl_zero e he, hC.le]
    · linarith [h b hb]
  have H : (Fintype.card F : ℝ) * (Fintype.card F - 1) ≤ Fintype.card F * (C+1)^2 := calc
    _ = ‖((Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1) : ℝ)‖ := by rw [Real.norm_of_nonneg (mul_nonneg hq.le (sub_nonneg.mpr hq1))]
    _ = ‖∑ b : F, kloostermanSum e 1 b ^ 2‖ := by
      rw [moment e he, ← Complex.norm_real]
      simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_one]
    _ ≤ ∑ b : F, ‖kloostermanSum e 1 b ^ 2‖ := norm_sum_le _ _
    _ ≤ ∑ _b : F, (C+1)^2 := Finset.sum_le_sum fun b _ => by rw [norm_pow]; gcongr; exact h_all b
    _ = _ := by simp [nsmul_eq_mul]
  linarith [(le_of_mul_le_mul_left H hq)]

lemma large_field (C : ℝ) : ∃ n : ℕ, (C+1)^2 + 1 < (Nat.card (GaloisField 2 n) : ℝ) := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((C+1)^2+1)
  refine ⟨m+1, hm.trans_le ?_⟩
  rw [GaloisField.card 2 _ (Nat.succ_ne_zero _)]
  exact_mod_cast (Nat.le_of_lt (Nat.lt_two_pow_self (n := m+1)) |>.trans' (Nat.le_succ _))

lemma char_exists (F : Type) [Field F] [Fintype F] : ∃ e : AddChar F ℂ, e ≠ 1 := by
  obtain ⟨e, he⟩ := AddChar.exists_apply_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0)
  exact ⟨e, fun h => he (by simp [h])⟩

lemma no_bound (S : ∀ (F : Type) [Field F] [Fintype F], AddChar F ℂ → F → F → ℂ)
    (hs : ∀ (F : Type) [Field F] [Fintype F] [CharP F 2] (e : AddChar F ℂ) (b : F),
      S F e 1 b = kloostermanSum e 1 b) : ¬ HasUniformBound (1 : RatFunc (ZMod 2)) S := by
  classical
  rintro ⟨C, hC, h⟩
  obtain ⟨n, hn⟩ := large_field C
  let F := GaloisField 2 n
  letI : Fintype F := Fintype.ofFinite F
  obtain ⟨e, he⟩ := char_exists F
  have hb : ∀ b : F, b ≠ 0 → ‖kloostermanSum e 1 b‖ ≤ C := by
    intro b hb
    have H := h F (algebraMap (ZMod 2) F) e he b hb
    have hq : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
    simpa [hs, nsmul_eq_mul, mul_comm C, hq] using H
  have H := card_bound e he C hC hb
  change _ < (Nat.card F : ℝ) at hn
  rw [Nat.card_eq_fintype_card] at hn
  exact hn.not_ge H

lemma salie_eq (F : Type) [Field F] [Fintype F] [CharP F 2] (e : AddChar F ℂ) (b : F) :
    salieSum e 1 b = kloostermanSum e 1 b := by
  classical
  apply Finset.sum_congr rfl
  intro r hr
  have h0 := (Finset.mem_filter.mp hr).2
  have hq := quadraticCharFun_eq_one_of_char_two (ringChar.eq F 2) h0
  simp [quadraticChar_apply, hq]

end KLCounter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290311.main) := by
  intro h
  rcases h (ZMod 2) 1 with h | h
  · exact KLCounter.no_bound (@kloostermanSum) (by intros; rfl) h
  · exact KLCounter.no_bound (@salieSum) KLCounter.salie_eq h
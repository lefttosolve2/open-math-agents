import OMAReductions.R_oeis_a002620_R2

/-!
# Left Oppermann intervals and odd prime powers

The von Mangoldt sum detects prime powers. Every square lies outside the open
interval between a square and the following pronic number. Consequently its
only nonprime contributions come from odd powers of primes with exponent at
least three. The second hypothesis asks about intervals indexed by the
integer square roots of these powers. The counting lemmas below show that
even allowing all integer bases gives a set of indices of natural density zero.
-/
-- Credit: @kumagi

namespace OMA.R_oeis_a002620_R2_H1_R1
open Finset ArithmeticFunction
open scoped Classical

/-- Positivity of the von Mangoldt sum on each left Oppermann interval. -/
def H1 : Prop := ∀ m : ℕ, 300 ≤ m →
  0 < ∑ n ∈ Ioo (m*m) (m*m+m), vonMangoldt n

/-- Prime existence in the left intervals containing an odd higher power of a prime. -/
def H2 : Prop := ∀ p k : ℕ, p.Prime → Odd k → 3 ≤ k →
  let m := Nat.sqrt (p^k)
  300 ≤ m → m*m < p^k → p^k < m*m+m → ∃ q ∈ Ioo (m*m) (m*m+m), Nat.Prime q

private theorem root_of_mem {m n : ℕ} (hn : n ∈ Ioo (m*m) (m*m+m)) : Nat.sqrt n = m := by
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hn
  apply le_antisymm _ (Nat.le_sqrt.mpr hl.le)
  apply Nat.le_of_lt_succ
  apply Nat.sqrt_lt.mpr
  nlinarith

/-- Among indices below T³, at most T² times (1 + log₂(T⁶)) can have a
higher power in their interval. Send a base and exponent to the integer
square root of their power to cover every exceptional index. -/
theorem exceptional_cubic (E : ℕ → Prop)
    (rep : ∀ m, E m → ∃ b ≥ 2, ∃ k ≥ 3, b^k ∈ Ioo (m*m) (m*m+m))
    (T : ℕ) : ((range (T^3)).filter E).card ≤ T^2 * (Nat.log 2 (T^6)+1) := by
  classical
  let pairs := (range (T^2)) ×ˢ range (Nat.log 2 (T^6)+1)
  let root (z : ℕ × ℕ) := Nat.sqrt (z.1^z.2)
  have subset : (range (T^3)).filter E ⊆ pairs.image root := by
    intro m hm
    obtain ⟨hlt,hmE⟩ := mem_filter.mp hm
    obtain ⟨b,hb,k,hk,hw⟩ := rep m hmE
    have hmT : m+1 ≤ T^3 := mem_range.mp hlt
    have lt : b^k < T^6 := calc
      b^k < m*m + m := (mem_Ioo.mp hw).2
      _ ≤ (m+1)^2 := by nlinarith
      _ ≤ (T^3)^2 := Nat.pow_le_pow_left hmT _
      _ = T^6 := by ring
    have ub : b < T^2 := by
      by_contra! bad
      have h : (T^2)^3 ≤ b^k :=
        (Nat.pow_le_pow_left bad 3).trans (Nat.pow_le_pow_right (by omega) hk)
      rw [← pow_mul] at h
      exact (not_le_of_gt lt) h
    have kb : k ≤ Nat.log 2 (T^6) :=
      Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left hb k).trans lt.le)
    exact mem_image.mpr ⟨(b,k),mem_product.mpr ⟨mem_range.mpr ub,mem_range.mpr (by omega)⟩,
      root_of_mem hw⟩
  exact (card_le_card subset).trans (card_image_le.trans (by simp [pairs]))

theorem exceptional_density_zero (P : ℕ → Prop)
    (rep : ∀ m, P m → ∃ b ≥ 2, ∃ k ≥ 3, b^k ∈ Ioo (m*m) (m*m+m)) :
    Filter.Tendsto (fun N : ℕ => (((range N).filter P).card : ℝ) / N)
      Filter.atTop (nhds 0) := by
  classical
  let E (N : ℕ) := ((range N).filter P).card
  let B (k : ℕ) : ℝ := (24 * k + 28) / 2^k
  have decay : Filter.Tendsto B Filter.atTop (nhds 0) := by
    have h₁ := (tendsto_pow_const_div_const_pow_of_one_lt 1 (r := 2) (by norm_num)).const_mul 24
    have h₂ := (tendsto_pow_const_div_const_pow_of_one_lt 0 (r := 2) (by norm_num)).const_mul 28
    convert h₁.add h₂ using 1
    · funext k
      simp [B, div_eq_mul_inv]
      ring
    · norm_num
  have logs : Filter.Tendsto (Nat.log 8) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop_atTop.mpr
    intro k
    exact ⟨8^k, fun _ h => Nat.le_log_of_pow_le (by decide) h⟩
  apply squeeze_zero' (g := fun N => B (Nat.log 8 N)) _ _ (decay.comp logs)
  · exact Filter.Eventually.of_forall (fun _ => by positivity)
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    let k := Nat.log 8 N
    let t := 2^(k+1)
    have Nlo : 8^k ≤ N := Nat.pow_log_le_self _ (by omega)
    have Nhi : N ≤ t^3 := by
      have h : N < 8^(k+1) := Nat.lt_pow_succ_log_self (by decide) N
      have eq : t^3 = 8^(k+1) := by dsimp [t]; rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
      exact eq ▸ h.le
    have count : E N ≤ t^2 * (6*(k+1)+1) := by
      have mono : E N ≤ E (t^3) := card_le_card (filter_subset_filter _ (range_mono Nhi))
      have logs' : Nat.log 2 (t^6) = 6*(k+1) := by
        dsimp [t]
        rw [← pow_mul, Nat.log_pow (by decide : 1 < 2), Nat.mul_comm]
      simpa [logs'] using mono.trans (exceptional_cubic P rep t)
    change (E N : ℝ) / N ≤ B k
    have eN : (0:ℝ) < N := by exact_mod_cast hN
    have castCount : (E N : ℝ) ≤ ((2:ℝ)^(k+1))^2 * (6*((k:ℝ)+1)+1) := by exact_mod_cast count
    have castLo : (2:ℝ)^k * 2^k * 2^k ≤ N := by
      rw [← mul_pow, ← mul_pow]
      exact_mod_cast Nlo
    have hkpos : (0:ℝ) < 2^k := by positivity
    dsimp [B]
    rw [div_le_div_iff₀ eN hkpos]
    have bound := mul_le_mul_of_nonneg_right castCount hkpos.le
    have bound' := mul_le_mul_of_nonneg_left castLo (show (0:ℝ) ≤ 24*k+28 by positivity)
    rw [pow_succ (2:ℝ) k] at bound
    linarith only [bound,bound']

theorem main : H1 → H2 → OMA.R_oeis_a002620_R2.H1 := by
  intro positive exceptional m hm
  obtain ⟨x, hx, hΛ⟩ := (sum_pos_iff_of_nonneg (fun _ _ => vonMangoldt_nonneg)).mp (positive m hm)
  obtain ⟨p,k,hp,hk,e⟩ := (isPrimePow_nat_iff x).mp (vonMangoldt_pos_iff.mp hΛ)
  obtain rfl := e
  have hs := root_of_mem hx
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hx
  by_cases one : k = 1
  · subst k
    exact ⟨p,hp,by simpa using hl,by simpa using hu⟩
  have odd : Odd k := by
    by_contra! even
    obtain ⟨t,ht⟩ := (Nat.not_odd_iff_even.mp even)
    have eq : p^k = (p^t)^2 := by rw [ht,pow_add]; ring
    rw [eq, Nat.sqrt_eq'] at hs
    rw [eq, hs, pow_two] at hl
    omega
  obtain ⟨q,hq,hprime⟩ := exceptional p k hp odd (by obtain ⟨t,ht⟩ := odd; omega)
    (hs ▸ hm) (hs ▸ hl) (hs ▸ hu)
  rw [hs] at hq
  exact ⟨q,hprime,(mem_Ioo.mp hq).1,(mem_Ioo.mp hq).2⟩

end OMA.R_oeis_a002620_R2_H1_R1

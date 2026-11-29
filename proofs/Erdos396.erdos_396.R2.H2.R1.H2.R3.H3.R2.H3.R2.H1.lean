import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R2_H3_R2
import Mathlib

/-!
# Step H1 of Erdos396.erdos_396.R2.H2.R1.H2.R3.H3.R2.H3.R2

Write `n_t = M (t + 1) - 1` and `q = p ^ (d + 1)`. Since `p ∤ M`, the map `t ↦ (t / q, n_t % q)` is
injective. For a counted `t`, the lowest base-`p` digit of `n_t` is at most `k` (it equals the `i`
with `p ∣ n_t - i`), and its next `d` digits are small, so `n_t % q` lies in a set of at most
`(k + 1) s ^ d` residues, where `s ≤ (p + 1) / 2` counts the small digits. Hence the count is at most
`(T / q + 1) (k + 1) s ^ d ≤ 2 (k + 1) T (s / p) ^ d / p`, and `3 s ≤ 2 p` for `p ≥ 3`.
-/

open Finset
open scoped Classical

/-- Number of small base-`p` digits (`2 c < p`). -/
def ktSmall (p : ℕ) : ℕ := ((range p).filter (fun c => 2 * c < p)).card

theorem ktSmall_le (p : ℕ) : 2 * ktSmall p ≤ p + 1 := by
  unfold ktSmall
  have h : ((range p).filter (fun c => 2 * c < p)) ⊆ range ((p + 1) / 2) := by
    intro c hc
    rw [mem_filter, mem_range] at hc
    rw [mem_range]
    omega
  have := card_le_card h
  rw [card_range] at this
  omega

/-- At most `ktSmall p ^ L` residues below `p ^ L` have all `L` lowest base-`p` digits small. -/
theorem kt_count (p : ℕ) (hp : 0 < p) : ∀ L : ℕ,
    ((range (p ^ L)).filter (fun c => ∀ r < L, 2 * ((c / p ^ r) % p) < p)).card ≤
      ktSmall p ^ L := by
  intro L
  induction L with
  | zero =>
    simp only [pow_zero]
    calc ((range 1).filter (fun c => ∀ r < 0, 2 * ((c / p ^ r) % p) < p)).card
        ≤ (range 1).card := card_le_card (filter_subset _ _)
      _ = 1 := card_range 1
  | succ L ih =>
    calc ((range (p ^ (L + 1))).filter (fun c => ∀ r < L + 1, 2 * ((c / p ^ r) % p) < p)).card
        ≤ (((range p).filter (fun c => 2 * c < p)) ×ˢ
            ((range (p ^ L)).filter (fun c => ∀ r < L, 2 * ((c / p ^ r) % p) < p))).card := by
          apply card_le_card_of_injOn (fun c => (c % p, c / p))
          · intro c hc
            rw [mem_coe, mem_filter, mem_range] at hc
            rw [mem_coe, mem_product, mem_filter, mem_filter, mem_range, mem_range]
            refine ⟨⟨Nat.mod_lt c hp, ?_⟩, ?_, ?_⟩
            · have h0 := hc.2 0 (by omega)
              simpa using h0
            · rw [Nat.div_lt_iff_lt_mul hp, ← pow_succ]
              exact hc.1
            · intro r hr
              have h1 := hc.2 (r + 1) (by omega)
              rw [Nat.div_div_eq_div_mul, ← pow_succ']
              exact h1
          · intro a _ b _ h
            simp only [Prod.mk.injEq] at h
            have h1 := Nat.div_add_mod a p
            have h2 := Nat.div_add_mod b p
            rw [h.1, h.2] at h1
            exact h1.symm.trans h2
      _ = ktSmall p * ((range (p ^ L)).filter
            (fun c => ∀ r < L, 2 * ((c / p ^ r) % p) < p)).card := by
          rw [card_product]; rfl
      _ ≤ ktSmall p * ktSmall p ^ L := Nat.mul_le_mul_left _ ih
      _ = ktSmall p ^ (L + 1) := by rw [pow_succ']

/-- Digit `r` of `n % p ^ L` agrees with digit `r` of `n` when `r < L`. -/
theorem kt_digit_mod (p n L r : ℕ) (hr : r < L) : n % p ^ L / p ^ r % p = n / p ^ r % p := by
  have hL : p ^ L = p ^ r * p ^ (L - r) := by
    rw [← pow_add]; congr 1; omega
  rw [hL, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]

/-- The counting bound for any set of indices `t < T` satisfying the digit condition. -/
theorem kt_main (k M T p d : ℕ) (pp : p.Prime) (hp2 : 2 < p) (hkp : k < p) (hkM : k + 1 < M)
    (hpM : ¬ p ∣ M) (hq : p ^ (d + 1) ≤ T) (S : Finset ℕ)
    (hS : ∀ t ∈ S, t < T ∧ (∃ i ≤ k, p ∣ M * (t + 1) - 1 - i) ∧
      ∀ r : ℕ, 2 * (((M * (t + 1) - 1) / p ^ r) % p) < p) :
    (S.card : ℚ) ≤ (2 * ((k : ℚ) + 1) * (T : ℚ) * (2 / 3 : ℚ) ^ d) * (1 / (p : ℚ)) := by
  set q := p ^ (d + 1) with hqdef
  have hp0 : 0 < p := pp.pos
  have hq0 : 0 < q := by positivity
  have hcop : Nat.Coprime q M :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd pp).mpr hpM)
  set G := (range q).filter (fun c => c % p ≤ k ∧ ∀ r < d, 2 * ((c / p / p ^ r) % p) < p)
    with hG
  have hGcard : G.card ≤ (k + 1) * ktSmall p ^ d := by
    calc G.card ≤ (range (k + 1) ×ˢ ((range (p ^ d)).filter
          (fun c => ∀ r < d, 2 * ((c / p ^ r) % p) < p))).card := by
          apply card_le_card_of_injOn (fun c => (c % p, c / p))
          · intro c hc
            rw [mem_coe, hG, mem_filter, mem_range] at hc
            rw [mem_coe, mem_product, mem_range, mem_filter, mem_range]
            refine ⟨show c % p < k + 1 by omega, ?_, hc.2.2⟩
            rw [Nat.div_lt_iff_lt_mul hp0, ← pow_succ]
            exact hc.1
          · intro a _ b _ h
            simp only [Prod.mk.injEq] at h
            have h1 := Nat.div_add_mod a p
            have h2 := Nat.div_add_mod b p
            rw [h.1, h.2] at h1
            exact h1.symm.trans h2
      _ = (k + 1) * ((range (p ^ d)).filter
            (fun c => ∀ r < d, 2 * ((c / p ^ r) % p) < p)).card := by
          rw [card_product, card_range]
      _ ≤ (k + 1) * ktSmall p ^ d := Nat.mul_le_mul_left _ (kt_count p hp0 d)
  have hScard : S.card ≤ (T / q + 1) * G.card := by
    calc S.card ≤ (range (T / q + 1) ×ˢ G).card := by
          apply card_le_card_of_injOn (fun t => (t / q, (M * (t + 1) - 1) % q))
          · intro t ht
            rw [mem_coe] at ht
            obtain ⟨htT, ⟨i, hik, hdvd⟩, hsmall⟩ := hS t ht
            rw [mem_coe, mem_product, mem_range, hG, mem_filter, mem_range]
            refine ⟨?_, Nat.mod_lt _ hq0, ?_, ?_⟩
            · have : t / q ≤ T / q := Nat.div_le_div_right htT.le
              show t / q < T / q + 1
              omega
            · rw [hqdef, Nat.mod_mod_of_dvd _ (dvd_pow_self p (Nat.succ_ne_zero d))]
              have hMt : k + 1 ≤ M * (t + 1) - 1 := by
                have : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
                omega
              have hmod : i ≡ M * (t + 1) - 1 [MOD p] :=
                (Nat.modEq_iff_dvd' (by omega)).mpr hdvd
              have hmod' : i % p = (M * (t + 1) - 1) % p := hmod
              have hi : (M * (t + 1) - 1) % p = i := by
                rw [← hmod']
                exact Nat.mod_eq_of_lt (by omega)
              omega
            · intro r hr
              rw [Nat.div_div_eq_div_mul, ← pow_succ', hqdef,
                kt_digit_mod p _ (d + 1) (r + 1) (by omega)]
              exact hsmall (r + 1)
          · intro a _ b _ h
            simp only [Prod.mk.injEq] at h
            have hM0 : 0 < M := by omega
            have ha1 : 1 ≤ M * (a + 1) := Nat.mul_pos hM0 (Nat.succ_pos a)
            have hb1 : 1 ≤ M * (b + 1) := Nat.mul_pos hM0 (Nat.succ_pos b)
            have hmn : M * (a + 1) - 1 ≡ M * (b + 1) - 1 [MOD q] := h.2
            have hm1 : M * (a + 1) ≡ M * (b + 1) [MOD q] := by
              have h3 := hmn.add_right 1
              rwa [Nat.sub_add_cancel ha1, Nat.sub_add_cancel hb1] at h3
            have hab1 : a + 1 ≡ b + 1 [MOD q] := Nat.ModEq.cancel_left_of_coprime hcop hm1
            have hab : a ≡ b [MOD q] := Nat.ModEq.add_right_cancel' 1 hab1
            have hab' : a % q = b % q := hab
            have h1 := Nat.div_add_mod a q
            have h2 := Nat.div_add_mod b q
            rw [h.1, hab'] at h1
            exact h1.symm.trans h2
      _ = (T / q + 1) * G.card := by rw [card_product, card_range]
  have hnat : S.card ≤ (T / q + 1) * ((k + 1) * ktSmall p ^ d) :=
    le_trans hScard (Nat.mul_le_mul_left _ hGcard)
  have h3s : 3 * ktSmall p ≤ 2 * p := by
    have := ktSmall_le p
    omega
  have hcast : (S.card : ℚ) ≤
      (((T / q : ℕ) : ℚ) + 1) * (((k : ℚ) + 1) * (ktSmall p : ℚ) ^ d) := by
    exact_mod_cast hnat
  have hqQ : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq0
  have hTq : ((T / q : ℕ) : ℚ) + 1 ≤ 2 * ((T : ℚ) / (q : ℚ)) := by
    have h1 : ((T / q : ℕ) : ℚ) ≤ (T : ℚ) / (q : ℚ) := Nat.cast_div_le
    have h2 : (1 : ℚ) ≤ (T : ℚ) / (q : ℚ) := by
      rw [le_div_iff₀ hqQ, one_mul]
      exact_mod_cast hq
    linarith
  have hpQ : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp0
  have hsp : (ktSmall p : ℚ) / p ≤ 2 / 3 := by
    rw [div_le_iff₀ hpQ]
    have h4 : ((3 * ktSmall p : ℕ) : ℚ) ≤ ((2 * p : ℕ) : ℚ) := by exact_mod_cast h3s
    push_cast at h4
    linarith
  have hpow : ((ktSmall p : ℚ) / p) ^ d ≤ (2 / 3 : ℚ) ^ d :=
    pow_le_pow_left₀ (by positivity) hsp d
  calc (S.card : ℚ) ≤ (((T / q : ℕ) : ℚ) + 1) * (((k : ℚ) + 1) * (ktSmall p : ℚ) ^ d) := hcast
    _ ≤ (2 * ((T : ℚ) / (q : ℚ))) * (((k : ℚ) + 1) * (ktSmall p : ℚ) ^ d) :=
        mul_le_mul_of_nonneg_right hTq (by positivity)
    _ = 2 * ((k : ℚ) + 1) * (T : ℚ) * ((ktSmall p : ℚ) / p) ^ d * (1 / (p : ℚ)) := by
        have hpne : (p : ℚ) ≠ 0 := ne_of_gt hpQ
        rw [hqdef, div_pow]
        push_cast
        field_simp
        ring
    _ ≤ 2 * ((k : ℚ) + 1) * (T : ℚ) * (2 / 3 : ℚ) ^ d * (1 / (p : ℚ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hpow (by positivity)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R2_H3_R2.H1 := by
  intro k M T p d pp hp2 hkp hkM hpM hq S
  refine kt_main k M T p d pp hp2 hkp hkM hpM hq S ?_
  intro t ht
  have h := Finset.mem_filter.mp ht
  exact ⟨Finset.mem_range.mp h.1, h.2⟩

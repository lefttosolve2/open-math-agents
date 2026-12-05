import OMAReductions.R_Taxicab_taxicab_for_5_2_n_R1
import Mathlib

-- Proof of Taxicab.taxicab_for_5_2_n.R1.H1
-- Credit: @DiscoCharlie

open Taxicab

namespace OMA.P_Taxicab_taxicab_for_5_2_n_R1_H1

private lemma pow_five_modEq_thirty (x : ℕ) : x ^ 5 ≡ x [MOD 30] := by
  have hsmall : ∀ r < 30, r ^ 5 % 30 = r := by decide
  have h1 : x ^ 5 ≡ (x % 30) ^ 5 [MOD 30] := (Nat.mod_modEq x 30).symm.pow 5
  have h2 : (x % 30) ^ 5 ≡ x % 30 [MOD 30] := by
    rw [Nat.ModEq, hsmall (x % 30) (Nat.mod_lt x (by norm_num)), Nat.mod_mod]
  exact (h1.trans h2).trans (Nat.mod_modEq x 30)

private lemma extract_ordered_of_ge_two {n x : ℕ} (hn : 2 ≤ n) (hx : IsTaxicabFor' 5 2 n x) :
    ∃ a b c d : ℕ, 0 < a ∧ a < c ∧ c ≤ d ∧ d < b ∧
      a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5 := by
  obtain ⟨S, hScard, hS⟩ := hx
  obtain ⟨s, hs, t, ht, hst⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  obtain ⟨hs_card, hs_nz, hs_sum⟩ := hS s hs
  obtain ⟨ht_card, ht_nz, ht_sum⟩ := hS t ht
  obtain ⟨a₁, b₁, rfl⟩ := Multiset.card_eq_two.mp hs_card
  obtain ⟨c₁, d₁, rfl⟩ := Multiset.card_eq_two.mp ht_card
  simp at hs_nz ht_nz hs_sum ht_sum
  have normalize : ∀ u v : ℕ, ({u, v} : Multiset ℕ) = {min u v, max u v} := by
    intro u v
    rcases le_total u v with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, Multiset.pair_comm]
  set a := min a₁ b₁
  set b := max a₁ b₁
  set c := min c₁ d₁
  set d := max c₁ d₁
  have hab_le : a ≤ b := min_le_max
  have hcd_le : c ≤ d := min_le_max
  have ha_pos : 0 < a := by
    have : a₁ ≠ 0 := fun h => hs_nz.1 h.symm
    have : b₁ ≠ 0 := fun h => hs_nz.2 h.symm
    omega
  have hc_pos : 0 < c := by
    have : c₁ ≠ 0 := fun h => ht_nz.1 h.symm
    have : d₁ ≠ 0 := fun h => ht_nz.2 h.symm
    omega
  have hsum_ab : a ^ 5 + b ^ 5 = a₁ ^ 5 + b₁ ^ 5 := by
    rcases le_total a₁ b₁ with h | h
    · simp [a, b, min_eq_left h, max_eq_right h]
    · simp [a, b, min_eq_right h, max_eq_left h, add_comm]
  have hsum_cd : c ^ 5 + d ^ 5 = c₁ ^ 5 + d₁ ^ 5 := by
    rcases le_total c₁ d₁ with h | h
    · simp [c, d, min_eq_left h, max_eq_right h]
    · simp [c, d, min_eq_right h, max_eq_left h, add_comm]
  have heq : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5 := by omega
  have hne_ms : ({a, b} : Multiset ℕ) ≠ {c, d} := by
    rw [← normalize a₁ b₁, ← normalize c₁ d₁]
    exact hst
  have hac_ne : a ≠ c := by
    intro hac
    have hbd5 : b ^ 5 = d ^ 5 := by rw [hac] at heq; omega
    have hbd : b = d := Nat.pow_left_injective (by norm_num : 5 ≠ 0) hbd5
    exact hne_ms (by rw [hac, hbd])
  rcases lt_or_gt_of_ne hac_ne with hac | hca
  · have hlt5 : a ^ 5 < c ^ 5 := Nat.pow_lt_pow_left hac (by norm_num)
    have hdb : d < b := by
      by_contra hle
      push_neg at hle
      have h5 : b ^ 5 ≤ d ^ 5 := Nat.pow_le_pow_left hle 5
      omega
    exact ⟨a, b, c, d, ha_pos, hac, hcd_le, hdb, heq⟩
  · have hlt5 : c ^ 5 < a ^ 5 := Nat.pow_lt_pow_left hca (by norm_num)
    have hbd : b < d := by
      by_contra hle
      push_neg at hle
      have h5 : d ^ 5 ≤ b ^ 5 := Nat.pow_le_pow_left hle 5
      omega
    exact ⟨c, d, a, b, hc_pos, hca, hab_le, hbd, heq.symm⟩

theorem proof : OMA.R_Taxicab_taxicab_for_5_2_n_R1.H1 := by
  constructor
  · rintro ⟨n, hn, x, hx⟩
    obtain ⟨a, b, c, d, ha, hac, hcd, hdb, heq⟩ := extract_ordered_of_ge_two hn hx.1
    set g := Nat.gcd (Nat.gcd a b) (Nat.gcd c d)
    have hga : g ∣ a := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    have hgb : g ∣ b := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hgc : g ∣ c := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have hgd : g ∣ d := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hga ha
    set a' := a / g
    set b' := b / g
    set c' := c / g
    set d' := d / g
    have ha_eq : g * a' = a := Nat.mul_div_cancel' hga
    have hb_eq : g * b' = b := Nat.mul_div_cancel' hgb
    have hc_eq : g * c' = c := Nat.mul_div_cancel' hgc
    have hd_eq : g * d' = d := Nat.mul_div_cancel' hgd
    have ha' : 0 < a' := by nlinarith
    have hac' : a' < c' := by nlinarith
    have hcd' : c' ≤ d' := by nlinarith
    have hdb' : d' < b' := by nlinarith
    have heq' : a' ^ 5 + b' ^ 5 = c' ^ 5 + d' ^ 5 := by
      have hmul : g ^ 5 * (a' ^ 5 + b' ^ 5) = g ^ 5 * (c' ^ 5 + d' ^ 5) := by
        calc g ^ 5 * (a' ^ 5 + b' ^ 5)
            = (g * a') ^ 5 + (g * b') ^ 5 := by ring
          _ = a ^ 5 + b ^ 5 := by rw [ha_eq, hb_eq]
          _ = c ^ 5 + d ^ 5 := heq
          _ = (g * c') ^ 5 + (g * d') ^ 5 := by rw [hc_eq, hd_eq]
          _ = g ^ 5 * (c' ^ 5 + d' ^ 5) := by ring
      exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul
    have hgcd' : Nat.gcd (Nat.gcd a' b') (Nat.gcd c' d') = 1 := by
      set k := Nat.gcd (Nat.gcd a' b') (Nat.gcd c' d')
      have hka : k ∣ a' := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      have hkb : k ∣ b' := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have hkc : k ∣ c' := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      have hkd : k ∣ d' := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
      have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hka ha'
      have hgk_a : g * k ∣ a := by rw [← ha_eq]; exact mul_dvd_mul_left g hka
      have hgk_b : g * k ∣ b := by rw [← hb_eq]; exact mul_dvd_mul_left g hkb
      have hgk_c : g * k ∣ c := by rw [← hc_eq]; exact mul_dvd_mul_left g hkc
      have hgk_d : g * k ∣ d := by rw [← hd_eq]; exact mul_dvd_mul_left g hkd
      have hgk_g : g * k ∣ g :=
        Nat.dvd_gcd (Nat.dvd_gcd hgk_a hgk_b) (Nat.dvd_gcd hgk_c hgk_d)
      have hle : g * k ≤ g := Nat.le_of_dvd hg_pos hgk_g
      nlinarith
    have hmod : a' + b' ≡ c' + d' [MOD 30] := by
      have h1 : a' + b' ≡ a' ^ 5 + b' ^ 5 [MOD 30] :=
        (pow_five_modEq_thirty a').symm.add (pow_five_modEq_thirty b').symm
      have h2 : c' ^ 5 + d' ^ 5 ≡ c' + d' [MOD 30] :=
        (pow_five_modEq_thirty c').add (pow_five_modEq_thirty d')
      rw [heq'] at h1
      exact h1.trans h2
    exact ⟨a', b', c', d', ha', hac', hcd', hdb', heq', hgcd', hmod⟩
  · rintro ⟨a, b, c, d, ha, hac, hcd, hdb, heq, _, _⟩
    have hex : ∃ y : ℕ, IsTaxicabFor' 5 2 2 y := by
      refine ⟨a ^ 5 + b ^ 5, {({a, b} : Multiset ℕ), {c, d}}, ?_, ?_⟩
      · have hne : ({a, b} : Multiset ℕ) ≠ {c, d} := by
          intro h
          have ha_mem : a ∈ ({c, d} : Multiset ℕ) := by
            rw [← h]; simp
          simp at ha_mem
          omega
        rw [Finset.card_pair hne]
      · intro L hL
        simp only [Finset.mem_insert, Finset.mem_singleton] at hL
        rcases hL with rfl | rfl
        · refine ⟨by simp, by simp; omega, by simp⟩
        · refine ⟨by simp, by simp; omega, by simp [heq]⟩
    classical
    exact ⟨2, le_rfl, Nat.find hex, Nat.find_spec hex, fun y hy => Nat.find_min' hex hy⟩

end OMA.P_Taxicab_taxicab_for_5_2_n_R1_H1

theorem OMA.solution : OMA.R_Taxicab_taxicab_for_5_2_n_R1.H1 :=
  OMA.P_Taxicab_taxicab_for_5_2_n_R1_H1.proof

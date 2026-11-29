import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2_H1_R1_H2_R2
import Mathlib

/-!
# Gaps of pairs with a fixed sum in a set with no four-term progression

Step H1 of reduction R2.H1.R1.H2.R2.H1.R3.H1.R3.H2.R2.H1.R1.H2.R2 of Erdős 142 (reduction by
@Satoshi-Kusumoto): if P ⊆ [0, N) has no four-term progression, then for every s the number of
gaps g > 0 of pairs x, x + g in P with x + (x + g) = s is at most the number of
g in [1, min(s, 2(N - 1) - s)] with g ≡ s mod 2 and even 3-adic valuation. A counting argument.

Proof. A gap g and the gap 3g cannot both occur: the pairs (x, x + g) and (y, y + 3g) with
the same sum have x = y + g, so y, y + g, y + 2g, y + 3g would all lie in P. Map a gap g to
itself if its 3-adic valuation is even and to g / 3 otherwise. The image has even valuation,
the same parity as s and lies in the stated range, and the map is injective on the set of gaps
because g and 3g never both occur.
-/

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2_H1_R1_H2_R2.H1 := by
  classical
  intro N P hlt hfree s
  -- a gap g and the gap 3 g cannot both occur with the same sum s
  have key : ∀ g x y : ℕ, 0 < g → x + (x + g) = s → P x → P (x + g) →
      y + (y + 3 * g) = s → P y → P (y + 3 * g) → False := by
    intro g x y hg hx hPx hPxg hy hPy hPyg
    have e1 : x = y + g := by omega
    have e2 : x + g = y + 2 * g := by omega
    rw [e1] at hPx
    rw [e2] at hPxg
    exact hfree y g hg hPy hPx hPxg hPyg
  have h3 : (3 : ℕ).factorization 3 = 1 := Nat.Prime.factorization_self Nat.prime_three
  have hv : ∀ h : ℕ, 0 < h → (3 * h).factorization 3 = 1 + h.factorization 3 := by
    intro h hh
    rw [Nat.factorization_mul (by norm_num) (Nat.ne_of_gt hh), Finsupp.add_apply, h3]
  apply Finset.card_le_card_of_injOn (fun g => if g.factorization 3 % 2 = 0 then g else g / 3)
  · intro g hg
    obtain ⟨_, hg0, x, hx, hPx, hPg⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hg)
    have h1 := hlt _ hPg
    by_cases he : g.factorization 3 % 2 = 0
    · refine Finset.mem_coe.mpr ?_
      show (if g.factorization 3 % 2 = 0 then g else g / 3) ∈ _
      rw [if_pos he]
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hg0, by omega, he⟩
    · have hne : g.factorization 3 ≠ 0 := by omega
      obtain ⟨h, rfl⟩ := Nat.dvd_of_factorization_pos hne
      have hh : 0 < h := by omega
      have e : 3 * h / 3 = h := Nat.mul_div_cancel_left h (by norm_num)
      have hvh := hv h hh
      refine Finset.mem_coe.mpr ?_
      show (if (3 * h).factorization 3 % 2 = 0 then 3 * h else 3 * h / 3) ∈ _
      rw [if_neg he, e]
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hh, by omega, by omega⟩
  · intro g1 hg1 g2 hg2 heq
    obtain ⟨_, hp1, x1, hx1, hPx1, hPg1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hg1)
    obtain ⟨_, hp2, x2, hx2, hPx2, hPg2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hg2)
    have heq' : (if g1.factorization 3 % 2 = 0 then g1 else g1 / 3)
        = (if g2.factorization 3 % 2 = 0 then g2 else g2 / 3) := heq
    by_cases he1 : g1.factorization 3 % 2 = 0
    · by_cases he2 : g2.factorization 3 % 2 = 0
      · rw [if_pos he1, if_pos he2] at heq'
        exact heq'
      · rw [if_pos he1, if_neg he2] at heq'
        have hne : g2.factorization 3 ≠ 0 := by omega
        obtain ⟨h, rfl⟩ := Nat.dvd_of_factorization_pos hne
        have e : 3 * h / 3 = h := Nat.mul_div_cancel_left h (by norm_num)
        rw [e] at heq'
        rw [heq'] at hx1 hPg1 hp1
        exact (key h x1 x2 hp1 hx1 hPx1 hPg1 hx2 hPx2 hPg2).elim
    · by_cases he2 : g2.factorization 3 % 2 = 0
      · rw [if_neg he1, if_pos he2] at heq'
        have hne : g1.factorization 3 ≠ 0 := by omega
        obtain ⟨h, rfl⟩ := Nat.dvd_of_factorization_pos hne
        have e : 3 * h / 3 = h := Nat.mul_div_cancel_left h (by norm_num)
        rw [e] at heq'
        rw [← heq'] at hx2 hPg2 hp2
        exact (key h x2 x1 hp2 hx2 hPx2 hPg2 hx1 hPx1 hPg1).elim
      · rw [if_neg he1, if_neg he2] at heq'
        have hne1 : g1.factorization 3 ≠ 0 := by omega
        have hne2 : g2.factorization 3 ≠ 0 := by omega
        obtain ⟨h1, rfl⟩ := Nat.dvd_of_factorization_pos hne1
        obtain ⟨h2, rfl⟩ := Nat.dvd_of_factorization_pos hne2
        rw [Nat.mul_div_cancel_left h1 (by norm_num), Nat.mul_div_cancel_left h2 (by norm_num)]
          at heq'
        rw [heq']

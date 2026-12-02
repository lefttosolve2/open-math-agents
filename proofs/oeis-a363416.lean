import OMAStatements.S_oeis_a363416
import Mathlib

/-!
# OEIS A363416: every prime divides a term of positive index of a(n) = Im(prod_{k=0..n} (1 + k*sqrt(-5)))/sqrt(5)

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

Outline. For p = 2 take n = 3: a(3) = -24. For odd p take n = p - 1 and pair the factor k with the factor p -
k (1 <= k <= (p-1)/2): (1 + k*w)(1 + (p-k)*w) = 1 - 5k(p-k) + p*w with w = sqrt(-5), whose
w-coordinate is p. The elements of Z[w] whose w-coordinate is divisible by p form a subring, so the
whole product, the factor k = 0 being 1, has w-coordinate divisible by p.
-/

open OMA.S_oeis_a363416

namespace OMA.A363416Proof

def factor (k : ℕ) : ℤ√(-5) := ⟨1, (k : ℤ)⟩

def Good (p : ℕ) (z : ℤ√(-5)) : Prop := (p : ℤ) ∣ z.im

lemma good_one (p : ℕ) : Good p 1 :=
  dvd_zero _

lemma good_mul {p : ℕ} {z w : ℤ√(-5)} (hz : Good p z) (hw : Good p w) :
    Good p (z * w) := by
  change (p : ℤ) ∣ z.re * w.im + z.im * w.re
  exact dvd_add (dvd_mul_of_dvd_right hw _) (dvd_mul_of_dvd_left hz _)

lemma good_prod (p : ℕ) (s : Finset ℕ) (f : ℕ → ℤ√(-5))
    (h : ∀ k ∈ s, Good p (f k)) : Good p (∏ k ∈ s, f k) :=
  Finset.prod_induction f (Good p) (fun _ _ hz hw => good_mul hz hw)
    (good_one p) h

lemma paired_product (m : ℕ) :
    (∏ k ∈ Finset.range (2 * m + 1), factor k) =
      ∏ k ∈ Finset.range m, factor (k + 1) * factor (2 * m - k) := by
  have hreflect : (∏ k ∈ Finset.range m, factor (m + k + 1)) =
      ∏ k ∈ Finset.range m, factor (2 * m - k) := by
    rw [← Finset.prod_range_reflect (fun k => factor (m + k + 1)) m]
    exact Finset.prod_congr rfl fun k hk => by have := Finset.mem_range.1 hk; congr 1; omega
  calc
    (∏ k ∈ Finset.range (2 * m + 1), factor k) =
        ∏ k ∈ Finset.range (2 * m), factor (k + 1) := by
      rw [Finset.prod_range_succ', show factor 0 = 1 from rfl, mul_one]
    _ = (∏ k ∈ Finset.range m, factor (k + 1)) *
        ∏ k ∈ Finset.range m, factor (m + k + 1) := by
      rw [show 2 * m = m + m by omega, Finset.prod_range_add]
    _ = (∏ k ∈ Finset.range m, factor (k + 1)) *
        ∏ k ∈ Finset.range m, factor (2 * m - k) := by rw [hreflect]
    _ = _ := Finset.prod_mul_distrib.symm

lemma good_pair (m k : ℕ) (hk : k < m) :
    Good (2 * m + 1) (factor (k + 1) * factor (2 * m - k)) :=
  ⟨1, by simp [factor]; omega⟩

lemma odd_term (m : ℕ) : ((2 * m + 1 : ℕ) : ℤ) ∣ a (2 * m) := by
  change Good (2 * m + 1) (∏ k ∈ Finset.range (2 * m + 1), factor k)
  rw [paired_product]
  exact good_prod _ _ _ fun k hk => good_pair m k (Finset.mem_range.1 hk)

lemma a_three : a 3 = -24 := by
  decide +kernel

end OMA.A363416Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a363416.main := by
  intro p hp
  by_cases htwo : p = 2
  · subst p
    exact ⟨3, by omega, by norm_num [OMA.A363416Proof.a_three]⟩
  · obtain ⟨m, hm⟩ := hp.odd_of_ne_two htwo
    refine ⟨2 * m, ?_, ?_⟩
    · have hp2 := hp.two_le
      omega
    · rw [hm]
      exact OMA.A363416Proof.odd_term m

import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1_H2_R1
import Mathlib

/-!
# Freiman embedding of `[1, N]` into `ZMod p`, `p > 2 N` (step `H2`)

A `k`-AP-free `S ⊆ [1, N]` (`k ≥ 3`) has no nontrivial `k`-term progression in its image in `ZMod p`.

Proof. Pick `s i ∈ S` with `(s i : ZMod p) = a + i d` for `i < k`. The second differences
`s (i + 2) - 2 s (i + 1) + s i` vanish mod `p` and have absolute value `< 2 N < p`, so they vanish: `s` is an
integer progression with difference `e = s 1 - s 0`, and `e ≠ 0` because `d ≠ 0`. For `e > 0` it is a
progression in `S`, for `e < 0` the reversed one is.
-/

namespace E142Embed2

theorem h2_main : ∀ (k N p : ℕ), 3 ≤ k → p.Prime → 2 * N < p → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
    ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k →
      a + (i : ZMod p) * d ∈ S.image (fun x : ℕ => (x : ZMod p)) := by
  intro k N p hk hp hNp S hS hfree
  rintro ⟨a, d, hd, h⟩
  have h' : ∀ i : ℕ, i < k → ∃ x : ℕ, x ∈ S ∧ (x : ZMod p) = a + (i : ZMod p) * d := by
    intro i hi
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp (h i hi)
    exact ⟨x, hx, hxe⟩
  choose! s hs using h'
  have hsS : ∀ i, i < k → s i ∈ S := fun i hi => (hs i hi).1
  have hsE : ∀ i, i < k → ((s i : ℕ) : ZMod p) = a + (i : ZMod p) * d := fun i hi => (hs i hi).2
  have hb : ∀ i, i < k → 1 ≤ s i ∧ s i ≤ N := fun i hi => Finset.mem_Icc.mp (hS (hsS i hi))
  obtain ⟨e, he⟩ : ∃ e : ℤ, e = (s 1 : ℤ) - (s 0 : ℤ) := ⟨_, rfl⟩
  have hdiff : ∀ i, i + 1 < k → (s (i + 1) : ℤ) - (s i : ℤ) = e := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [he]
    | succ i ih =>
      intro hi
      have ih' := ih (by omega)
      have h0 := hb i (by omega)
      have h1 := hb (i + 1) (by omega)
      have h2 := hb (i + 1 + 1) hi
      have hz : (s (i + 1 + 1) : ℤ) - 2 * (s (i + 1) : ℤ) + (s i : ℤ) = 0 := by
        apply Int.eq_zero_of_abs_lt_dvd (m := (p : ℤ))
        · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          rw [hsE (i + 1 + 1) hi, hsE (i + 1) (by omega), hsE i (by omega)]
          push_cast
          ring
        · rw [abs_lt]
          constructor <;> omega
      linarith
  have hAP : ∀ i, i < k → (s i : ℤ) = (s 0 : ℤ) + (i : ℤ) * e := by
    intro i
    induction i with
    | zero =>
      intro _
      simp
    | succ i ih =>
      intro hi
      have ih' := ih (by omega)
      have hd' := hdiff i hi
      push_cast
      linarith
  have he0 : e ≠ 0 := by
    intro h0
    apply hd
    have h1 : s 1 = s 0 := by
      have := he
      rw [h0] at this
      omega
    have e1 := hsE 1 (by omega)
    have e0 := hsE 0 (by omega)
    rw [h1, e0] at e1
    simpa using e1.symm
  rcases lt_or_gt_of_ne he0 with hneg | hpos
  · obtain ⟨d', hd'⟩ : ∃ d' : ℕ, (d' : ℤ) = -e := ⟨(-e).toNat, Int.toNat_of_nonneg (by omega)⟩
    refine hfree ⟨s (k - 1), d', by omega, fun i hi => ?_⟩
    have h1 := hAP (k - 1) (by omega)
    have h2 := hAP (k - 1 - i) (by omega)
    have hck : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    have hc : ((k - 1 - i : ℕ) : ℤ) = (k : ℤ) - 1 - (i : ℤ) := by omega
    rw [hck] at h1
    rw [hc] at h2
    have e1 : ((s (k - 1) + i * d' : ℕ) : ℤ) = ((s (k - 1 - i) : ℕ) : ℤ) := by
      push_cast
      linear_combination h1 - h2 + (i : ℤ) * hd'
    have e2 : s (k - 1) + i * d' = s (k - 1 - i) := by exact_mod_cast e1
    rw [e2]
    exact hsS _ (by omega)
  · obtain ⟨d', hd'⟩ : ∃ d' : ℕ, (d' : ℤ) = e := ⟨e.toNat, Int.toNat_of_nonneg (by omega)⟩
    refine hfree ⟨s 0, d', by omega, fun i hi => ?_⟩
    have h1 := hAP i hi
    have e1 : ((s 0 + i * d' : ℕ) : ℤ) = ((s i : ℕ) : ℤ) := by
      push_cast
      linear_combination (i : ℤ) * hd' - h1
    have e2 : s 0 + i * d' = s i := by exact_mod_cast e1
    rw [e2]
    exact hsS i hi

end E142Embed2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1_H2_R1.H2 :=
  E142Embed2.h2_main

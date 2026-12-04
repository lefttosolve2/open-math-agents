import OMAReductions.R_Green12_green_12_R1
import Mathlib

/-!
# Proof of `Green12.green_12.R1.H1`

Write `r z` for the number of pairs in `A × A` with difference `z`, `S = ∑ r z = |A|²` and `N = |G|`.
Then `∑ z, (N r z - S)² = N (N ∑ r z² - S²)`, and the `z = 0` term is positive because
`N r 0 ≥ N |A| > |A|² = S` for a proper nonempty `A`. Hence `|A|⁴ = S² < N ∑ r z²`.
-/

namespace Green12H1

theorem key {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (A : Finset G)
    (hne : A.Nonempty) (hlt : A.card < Fintype.card G) :
    A.card^4 < Fintype.card G *
      (∑ z : G, (((A ×ˢ A).filter (fun t => t.1 - t.2 = z)).card)^2) := by
  set r : G → ℕ := fun z => ((A ×ˢ A).filter (fun t => t.1 - t.2 = z)).card with hr
  set N := Fintype.card G with hN
  have hsum : ∑ z : G, r z = A.card ^ 2 := by
    have h := Finset.card_eq_sum_card_fiberwise (s := A ×ˢ A) (t := Finset.univ)
      (f := fun t : G × G => t.1 - t.2) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_product] at h
    rw [sq, h]
  have hr0 : A.card ≤ r 0 := by
    have h := Finset.card_le_card_of_injOn (fun a : G => (a, a))
      (s := A) (t := (A ×ˢ A).filter (fun t => t.1 - t.2 = 0))
      (fun a ha => by simpa using Finset.mem_coe.mp ha) (fun a _ b _ h => by simpa using congrArg Prod.fst h)
    simpa [hr] using h
  have hApos : 0 < A.card := hne.card_pos
  set s := ∑ z : G, r z ^ 2 with hs
  -- integer identity
  have hid : ∑ z : G, ((N:ℤ) * r z - (A.card:ℤ)^2)^2 =
      (N:ℤ) * ((N:ℤ) * s - ((A.card:ℤ)^2)^2) := by
    have hsumZ : ∑ z : G, (r z : ℤ) = (A.card:ℤ)^2 := by exact_mod_cast hsum
    have hsZ : ∑ z : G, (r z : ℤ)^2 = (s:ℤ) := by rw [hs]; push_cast; rfl
    have e : ∀ z : G, ((N:ℤ) * r z - (A.card:ℤ)^2)^2 =
        (N:ℤ)^2 * (r z:ℤ)^2 - 2 * (N:ℤ) * (A.card:ℤ)^2 * (r z:ℤ) + ((A.card:ℤ)^2)^2 := by
      intro z; ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumZ, hsZ,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← hN]
    ring
  have hpos : 0 < ((N:ℤ) * r 0 - (A.card:ℤ)^2)^2 := by
    have h1 : (N:ℤ) * A.card ≤ (N:ℤ) * r 0 := by
      have : (A.card:ℤ) ≤ r 0 := by exact_mod_cast hr0
      nlinarith
    have h2 : (A.card:ℤ)^2 < (N:ℤ) * A.card := by
      have : (A.card:ℤ) < N := by exact_mod_cast hlt
      have : (0:ℤ) < A.card := by exact_mod_cast hApos
      nlinarith
    have : 0 < (N:ℤ) * r 0 - (A.card:ℤ)^2 := by linarith
    positivity
  have hle : ((N:ℤ) * r 0 - (A.card:ℤ)^2)^2 ≤ ∑ z : G, ((N:ℤ) * r z - (A.card:ℤ)^2)^2 :=
    Finset.single_le_sum (f := fun z => ((N:ℤ) * r z - (A.card:ℤ)^2)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)
  rw [hid] at hle
  have hNpos : (0:ℤ) < N := by
    have : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hlt
    exact_mod_cast this
  have hfin : ((A.card:ℤ)^2)^2 < (N:ℤ) * s := by
    by_contra hc
    rw [not_lt] at hc
    have : (N:ℤ) * ((N:ℤ) * s - ((A.card:ℤ)^2)^2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hNpos.le (by linarith)
    linarith
  have : (A.card ^ 4 : ℤ) < (N * s : ℕ) := by push_cast; nlinarith [hfin]
  exact_mod_cast this

end Green12H1

theorem OMA.solution : OMA.R_Green12_green_12_R1.H1 := fun A hne hlt => Green12H1.key A hne hlt

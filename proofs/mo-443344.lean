import OMAStatements.S_mo_443344
import Mathlib

/-!
# MathOverflow 443344: sphere-packing upper bound for the minimum Hamming distance

AI-assisted (Claude). Credit: @timlantin.
Source: https://mathoverflow.net/questions/443344

Proof: the Hamming (sphere-packing) bound. If all pairwise distances of a sample are at
least d = ceil (gamma * n), then the radius (d - 1) / 2 balls around the sample points are
pairwise disjoint, each has the cardinality of the ball around the zero word (xor
translation), so N * |B| is at most 2 ^ n. Under the hypothesis no such sample exists.
-/

namespace OMA.P443344

open OMA.S_mo_443344

theorem dist_xor {n : ℕ} (a y : Word n) :
    hammingDist a (fun k => xor (a k) (y k)) = hammingDist (fun _ : Fin n => false) y := by
  unfold hammingDist
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases a k <;> cases y k <;> simp

theorem ball_card_le {n : ℕ} (a : Word n) (t : ℕ) :
    (ball (fun _ : Fin n => false) t).card ≤ (ball a t).card := by
  apply Finset.card_le_card_of_injOn (fun y => fun k => xor (a k) (y k))
  · intro y hy
    have hy' : hammingDist (fun _ : Fin n => false) y ≤ t := by
      simpa [ball] using hy
    simp only [ball, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    rw [dist_xor]
    exact hy'
  · intro y _ z _ h
    funext k
    have hk := congrFun h k
    simp only at hk
    cases hak : a k <;> cases hyk : y k <;> cases hzk : z k <;> simp_all

theorem packing {N n : ℕ} (d : ℕ) (hd : 0 < d) (x : Fin N → Word n)
    (hx : ∀ i j, i ≠ j → d ≤ hammingDist (x i) (x j)) :
    N * (ball (fun _ : Fin n => false) ((d - 1) / 2)).card ≤ Fintype.card (Word n) := by
  have hdisj : ∀ i ∈ (Finset.univ : Finset (Fin N)), ∀ j ∈ (Finset.univ : Finset (Fin N)),
      i ≠ j → Disjoint (ball (x i) ((d - 1) / 2)) (ball (x j) ((d - 1) / 2)) := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro y hyi hyj
    have h1 : hammingDist (x i) y ≤ (d - 1) / 2 := by simpa [ball] using hyi
    have h2 : hammingDist (x j) y ≤ (d - 1) / 2 := by simpa [ball] using hyj
    have h3 := hammingDist_triangle (x i) y (x j)
    rw [hammingDist_comm y (x j)] at h3
    have h4 := hx i j hij
    omega
  calc N * (ball (fun _ : Fin n => false) ((d - 1) / 2)).card
      = ∑ _i : Fin N, (ball (fun _ : Fin n => false) ((d - 1) / 2)).card := by
        simp
    _ ≤ ∑ i : Fin N, (ball (x i) ((d - 1) / 2)).card :=
        Finset.sum_le_sum (fun i _ => ball_card_le (x i) _)
    _ = (Finset.univ.biUnion (fun i : Fin N => ball (x i) ((d - 1) / 2))).card :=
        (Finset.card_biUnion hdisj).symm
    _ ≤ (Finset.univ : Finset (Word n)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card (Word n) := Finset.card_univ

end OMA.P443344

theorem OMA.solution : type_of% @OMA.S_mo_443344.main := by
  intro N n γ _ hn hγ _ hlt
  have hempty : OMA.S_mo_443344.realGoodSamples N n γ = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    have hx' : ∀ i j, i ≠ j → γ * (n : ℝ) ≤ (hammingDist (x i) (x j) : ℝ) := by
      simpa [OMA.S_mo_443344.realGoodSamples] using hx
    have hpos : 0 < Nat.ceil (γ * (n : ℝ)) :=
      Nat.ceil_pos.mpr (mul_pos hγ (Nat.cast_pos.mpr hn))
    have := OMA.P443344.packing (Nat.ceil (γ * (n : ℝ))) hpos x
      (fun i j hij => Nat.ceil_le.mpr (hx' i j hij))
    omega
  unfold OMA.S_mo_443344.tailProb
  rw [hempty]
  simp

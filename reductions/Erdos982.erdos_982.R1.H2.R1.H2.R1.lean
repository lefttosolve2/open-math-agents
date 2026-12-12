import OMAReductions.R_Erdos982_erdos_982_R1_H2_R1

/-! Count tied pairs at each pivot and isolate the unique triple shell. -/

open private E982C.genA E982C.asg from OMAReductions.R_Erdos982_erdos_982_R1
open private OMA.R_Erdos982_erdos_982_R1_H2_R1.hK_of_genA
  from OMAReductions.R_Erdos982_erdos_982_R1_H2_R1

open Std.Sat EuclideanGeometry Classical
open scoped BigOperators

namespace OMA.R_Erdos982_erdos_982_R1_H2_R1_H2_R1

noncomputable section

private def radii {n : ℕ} (p : Fin n → ℝ²) (v : Fin n) : Finset ℝ :=
  (Finset.univ.erase v).image (fun j => dist (p v) (p j))

private def shellSize {n : ℕ} (p : Fin n → ℝ²) (v : Fin n) (r : ℝ) : ℕ :=
  ((Finset.univ.erase v).filter (fun j => dist (p v) (p j) = r)).card

private def ties {n : ℕ} (p : Fin n → ℝ²) (v : Fin n) : ℕ :=
  ∑ r ∈ radii p v, (shellSize p v r).choose 2

private theorem card_radii {n : ℕ} (p : Fin n → ℝ²) (v : Fin n) :
    (radii p v).card = {r : ℝ | ∃ j : Fin n, j ≠ v ∧ r = dist (p v) (p j)}.ncard := by
  have h : (↑(radii p v) : Set ℝ) = {r : ℝ | ∃ j : Fin n, j ≠ v ∧
      r = dist (p v) (p j)} := by
    ext r
    change r ∈ radii p v ↔ ∃ j : Fin n, j ≠ v ∧ r = dist (p v) (p j)
    simp only [radii, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨j, hj, e⟩
      exact ⟨j, hj, e.symm⟩
    · rintro ⟨j, hj, e⟩
      exact ⟨j, hj, e.symm⟩
  rw [← h, Set.ncard_coe_finset]

private theorem sum_shellSize {n : ℕ} (p : Fin n → ℝ²) (v : Fin n) :
    ∑ r ∈ radii p v, shellSize p v r = n - 1 := by
  have h := Finset.card_eq_sum_card_fiberwise (s := Finset.univ.erase v)
    (t := radii p v) (f := fun j => dist (p v) (p j))
    (fun j hj => Finset.mem_image_of_mem _ hj)
  simpa [shellSize, Finset.card_erase_of_mem (Finset.mem_univ v)] using h.symm

private theorem shell_pos {n : ℕ} (p : Fin n → ℝ²) (v : Fin n) {r : ℝ}
    (hr : r ∈ radii p v) : 0 < shellSize p v r := by
  obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hr
  exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, he⟩⟩

private theorem shell_ineq (k : ℕ) (hk : 0 < k) :
    2 * k ≤ k.choose 2 + 3 ∧
      (2 * k = k.choose 2 + 3 → k = 2 ∨ k = 3) := by
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with h | h | h | h
  · subst k
    decide
  · subst k
    decide
  · subst k
    decide
  · have he : 2 * k.choose 2 = k * (k - 1) := by
      rw [Nat.choose_two_right, Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self k)]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show 4 + j - 1 = 3 + j by omega] at he
    have hlt : 2 * (4 + j) < (4 + j).choose 2 + 3 := by
      nlinarith [Nat.zero_le j, Nat.zero_le (j * j)]
    exact ⟨hlt.le, fun e => False.elim (hlt.ne e)⟩

private theorem extremal_shells {m : ℕ} (hm : 7 ≤ m) (p : Fin (2*m) → ℝ²)
    (v : Fin (2*m)) (hd : (radii p v).card < m) (ht : ties p v < m + 2)
    (htr : ∃ r : ℝ, 2 < shellSize p v r) :
    ∃ a ∈ radii p v, shellSize p v a = 3 ∧
      ∀ r ∈ radii p v, r ≠ a → shellSize p v r = 2 := by
  have hsumL : (∑ r ∈ radii p v, 2 * shellSize p v r) = 2 * (2*m - 1) := by
    rw [← Finset.mul_sum, sum_shellSize]
  have hsumR : (∑ r ∈ radii p v, ((shellSize p v r).choose 2 + 3)) =
      ties p v + 3 * (radii p v).card := by
    simp [Finset.sum_add_distrib, ties, Nat.mul_comm]
  have hle : ∀ r ∈ radii p v, 2 * shellSize p v r ≤ (shellSize p v r).choose 2 + 3 :=
    fun r hr => (shell_ineq _ (shell_pos p v hr)).1
  have hs := Finset.sum_le_sum hle
  rw [hsumL, hsumR] at hs
  have hc : (radii p v).card = m - 1 := by omega
  have hshell : ∀ r ∈ radii p v, shellSize p v r = 2 ∨ shellSize p v r = 3 := by
    intro r hr
    apply (shell_ineq _ (shell_pos p v hr)).2
    apply le_antisymm (hle r hr)
    by_contra! hlt
    have hstrict := Finset.sum_lt_sum hle ⟨r, hr, hlt⟩
    rw [hsumL, hsumR] at hstrict
    omega
  obtain ⟨a, ha⟩ := htr
  have ham : a ∈ radii p v := by
    have hp : 0 < shellSize p v a := by omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hp
    obtain ⟨hj, he⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_image.mpr ⟨j, hj, he⟩
  have ha3 : shellSize p v a = 3 := by
    rcases hshell a ham with h | h <;> omega
  refine ⟨a, ham, ha3, ?_⟩
  intro r hr hra
  rcases hshell r hr with h | h
  · exact h
  · exfalso
    have hbase : ∀ x ∈ (radii p v).erase a, 2 ≤ shellSize p v x := by
      intro x hx
      rcases hshell x (Finset.mem_of_mem_erase hx) with hx | hx <;> omega
    have hrest := Finset.sum_lt_sum hbase ⟨r, Finset.mem_erase.mpr ⟨hra, hr⟩,
      by omega⟩
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem ham] at hrest
    change ((radii p v).card - 1) * 2 < ∑ x ∈ (radii p v).erase a, shellSize p v x at hrest
    have hsplit := Finset.sum_erase_add (s := radii p v) (f := shellSize p v) ham
    rw [sum_shellSize, ha3] at hsplit
    omega

/-- An observer pivot has one triple and all its remaining distance classes are pairs. -/
def H1 : Prop := ∀ (m : ℕ), 7 ≤ m → ∀ p : Fin (2*m) → ℝ²,
  Function.Injective p → IsCcwConvexPolygon p →
  (∃ v : Fin (2*m), ∃ a ∈ radii p v, shellSize p v a = 3 ∧
    ∀ r ∈ radii p v, r ≠ a → shellSize p v r = 2) →
  ∃ w : Fin (2*m), m ≤ (radii p w).card

/-- Every pivot has at least one triple and at least m + 2 tied unordered pairs. -/
def H2 : Prop := ∀ (m : ℕ), 7 ≤ m → ∀ p : Fin (2*m) → ℝ²,
  Function.Injective p → IsCcwConvexPolygon p →
  (∀ v : Fin (2*m), ∃ r : ℝ, 2 < shellSize p v r) →
  (∀ v : Fin (2*m), m + 2 ≤ ties p v) →
  ∃ w : Fin (2*m), m ≤ (radii p w).card

theorem main : H1 → H2 → OMA.R_Erdos982_erdos_982_R1_H2_R1.H2 := by
  intro h₁ h₂ m hm _ p hinj hccw _ htr
  cases he : (E982C.genA (2*m) (m-1)).eval (E982C.asg p) with
  | false => rfl
  | true =>
    exfalso
    have hd : ∀ v : Fin (2*m), (radii p v).card < m := by
      intro v
      have h := OMA.R_Erdos982_erdos_982_R1_H2_R1.hK_of_genA he v
      rw [card_radii]
      omega
    by_cases ht : ∀ v : Fin (2*m), m + 2 ≤ ties p v
    · obtain ⟨w, hw⟩ := h₂ m hm p hinj hccw htr ht
      exact (not_le.mpr (hd w)) hw
    · push Not at ht
      obtain ⟨v, hv⟩ := ht
      obtain ⟨w, hw⟩ := h₁ m hm p hinj hccw
        ⟨v, extremal_shells hm p v (hd v) hv (htr v)⟩
      exact (not_le.mpr (hd w)) hw

end

end OMA.R_Erdos982_erdos_982_R1_H2_R1_H2_R1

import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1_H2_R2
import Mathlib

/-!
# A large level set in a subset of the Behrend box

Step H1 of reduction R2.H1.R1.H2.R2.H1.R2.H1.R1.H2.R1.H1.R1.H2.R2 of Erdős 142 (reduction by
@Katsurado): for a nonempty W ⊆ Behrend.box r 3 and 5^r ≤ 2N there is k such that the set V of
points of W with exactly k coordinates equal to 1 is nonempty and |W|^3 ≤ 7 N |V|^2. Elementary.

Proof. the r + 1 level sets partition W, so the largest one V has |W| ≤ (r + 1) |V| and is
nonempty. With |W| ≤ 3^r this gives |W|^3 ≤ 3^r (r + 1)^2 |V|^2, and 2 · 3^r (r + 1)^2 ≤ 7 · 5^r ≤
14 N (lemma num, by induction with the cases r ≤ 3 checked directly).
-/

namespace OMABox

/-- 2 · 3^r · (r+1)^2 ≤ 7 · 5^r. -/
theorem num (r : ℕ) : 2 * 3 ^ r * (r + 1) ^ 2 ≤ 7 * 5 ^ r := by
  induction r with
  | zero => norm_num
  | succ n ih =>
    rcases Nat.lt_or_ge n 3 with h | h
    · interval_cases n <;> norm_num
    · have h1 : 3 * (n + 2) ^ 2 ≤ 5 * (n + 1) ^ 2 := by nlinarith
      calc 2 * 3 ^ (n + 1) * (n + 1 + 1) ^ 2 = 2 * 3 ^ n * (3 * (n + 2) ^ 2) := by ring
        _ ≤ 2 * 3 ^ n * (5 * (n + 1) ^ 2) := Nat.mul_le_mul_left _ h1
        _ = 5 * (2 * 3 ^ n * (n + 1) ^ 2) := by ring
        _ ≤ 5 * (7 * 5 ^ n) := Nat.mul_le_mul_left _ ih
        _ = 7 * 5 ^ (n + 1) := by ring

/-- Some level set of the number of coordinates equal to 1 is a large part of W. -/
theorem box (N r : ℕ) (W : Finset (Fin r → ℕ)) (hW : W ⊆ Behrend.box r 3) (hne : W.Nonempty)
    (hN : 5 ^ r ≤ 2 * N) :
    ∃ k : ℕ, (W.filter (fun x => (Finset.univ.filter fun i => x i = 1).card = k)).Nonempty ∧
      W.card ^ 3 ≤ 7 * N *
        (W.filter (fun x => (Finset.univ.filter fun i => x i = 1).card = k)).card ^ 2 := by
  have hf : ∀ x ∈ W, (Finset.univ.filter fun i => x i = 1).card ∈ Finset.range (r + 1) := by
    intro x _
    have h := Finset.card_filter_le (Finset.univ : Finset (Fin r)) (fun i => x i = 1)
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact Finset.mem_range.mpr (by omega)
  have hsum := Finset.card_eq_sum_card_fiberwise hf
  obtain ⟨k0, _, hk0⟩ := Finset.exists_max_image (Finset.range (r + 1))
    (fun k : ℕ => (W.filter
      (fun x : Fin r → ℕ => (Finset.univ.filter fun i : Fin r => x i = 1).card = k)).card)
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  beta_reduce at hk0
  obtain ⟨V, hV⟩ : ∃ V, V = W.filter
      (fun x => (Finset.univ.filter fun i => x i = 1).card = k0) := ⟨_, rfl⟩
  rw [← hV] at hk0
  refine ⟨k0, ?_⟩
  rw [← hV]
  have hWle : W.card ≤ (r + 1) * V.card := by
    rw [hsum]
    calc _ ≤ ∑ _k ∈ Finset.range (r + 1), V.card := Finset.sum_le_sum hk0
      _ = (r + 1) * V.card := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hWpos : 0 < W.card := Finset.card_pos.mpr hne
  have hcpos : 0 < V.card := by
    by_contra h
    have h0 : V.card = 0 := by omega
    rw [h0] at hWle
    omega
  have hW3 : W.card ≤ 3 ^ r := by
    have h := Finset.card_le_card hW
    rwa [Behrend.card_box] at h
  refine ⟨Finset.card_pos.mp hcpos, ?_⟩
  have hnum := num r
  have h1 : W.card ^ 3 ≤ 3 ^ r * ((r + 1) * V.card) ^ 2 := by
    calc W.card ^ 3 = W.card * W.card ^ 2 := by ring
      _ ≤ 3 ^ r * ((r + 1) * V.card) ^ 2 := Nat.mul_le_mul hW3 (Nat.pow_le_pow_left hWle 2)
  have h2 : 2 * (3 ^ r * ((r + 1) * V.card) ^ 2) ≤ 2 * (7 * N * V.card ^ 2) := by
    calc 2 * (3 ^ r * ((r + 1) * V.card) ^ 2) = (2 * 3 ^ r * (r + 1) ^ 2) * V.card ^ 2 := by ring
      _ ≤ (7 * 5 ^ r) * V.card ^ 2 := Nat.mul_le_mul_right _ hnum
      _ ≤ (7 * (2 * N)) * V.card ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 7 hN)
      _ = 2 * (7 * N * V.card ^ 2) := by ring
  exact h1.trans (Nat.le_of_mul_le_mul_left h2 (by norm_num))

end OMABox

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1_H2_R2.H1 := by
  intro N r W hW hne hN
  exact OMABox.box N r W hW hne hN

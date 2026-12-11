import OMAReductions.R_oeis_a282173_R1

/-
For k ≥ 6, the three smallest positive k-gonal pyramidal numbers are 1,
k + 1 and 4 * k - 2. Trading one copy of 4 * k - 2 and six ones for
four copies of k + 1 lowers the summand count by three. This proves a
uniform initial interval of quadratic length before the large-k hypothesis.
-/

namespace OMA.R_oeis_a282173_R1_H3_R1

open OMA.S_oeis_a282173

private theorem pyramidal_values (k : ℕ) (hk : 6 ≤ k) :
    IsPyramidal k 1 ∧ IsPyramidal k (k + 1) ∧ IsPyramidal k (4 * k - 2) := by
  refine ⟨⟨1, ?_⟩, ⟨2, ?_⟩, ⟨3, ?_⟩⟩ <;> norm_num <;> omega

private theorem represent_counts {k a b c : ℕ}
    (ha : IsPyramidal k a) (hb : IsPyramidal k b) (hc : IsPyramidal k c)
    (x y z : ℕ) :
    ∃ f : Fin (x + y + z) → ℕ, (∀ i, IsPyramidal k (f i)) ∧
      ∑ i, f i = x * a + y * b + z * c := by
  let f : Fin (x + y + z) → ℕ :=
    Fin.addCases (Fin.addCases (fun _ : Fin x => a) (fun _ : Fin y => b))
      (fun _ : Fin z => c)
  refine ⟨f, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) j
      · simpa [f] using ha
      · simpa [f] using hb
    · simpa [f] using hc
  · simp [f, Fin.sum_univ_add]

private theorem quadratic_interval (k n : ℕ) (hk : 6 ≤ k)
    (hn : n < (4 * k - 2) * (k / 2 - 2)) :
    ∃ (r : ℕ) (f : Fin r → ℕ), r ≤ k + 2 ∧
      (∀ i, IsPyramidal k (f i)) ∧ ∑ i, f i = n := by
  let A := k + 1
  let B := 4 * k - 2
  let q := n / B
  let r := n % B
  let u := r / A
  let v := r % A
  let t := min q (v / 6)
  have hA : 0 < A := by dsimp [A]; omega
  have hB : 0 < B := by dsimp [B]; omega
  have htrade : B + 6 = 4 * A := by dsimp [A, B]; omega
  have hq : q < k / 2 - 2 := (Nat.div_lt_iff_lt_mul hB).2 (by
    simpa only [B, Nat.mul_comm] using hn)
  have hr : r < B := Nat.mod_lt _ hB
  have hu : u < 4 := (Nat.div_lt_iff_lt_mul hA).2 (by omega)
  have hv : v < A := Nat.mod_lt _ hA
  have hnr : r + B * q = n := Nat.mod_add_div n B
  have hrv : v + A * u = r := Nat.mod_add_div r A
  have htq : t ≤ q := min_le_left _ _
  have htv : 6 * t ≤ v :=
    (Nat.mul_le_mul_left 6 (min_le_right q (v / 6))).trans (Nat.mul_div_le v 6)
  have hcount : (q - t) + (u + 4 * t) + (v - 6 * t) ≤ k + 2 := by
    rcases le_total q (v / 6) with h | h
    · have ht : t = q := min_eq_left h
      by_cases hq0 : q = 0
      · by_cases hu3 : u = 3
        · rw [hu3] at hrv
          dsimp [A, B] at hrv hr hv
          omega
        · dsimp [A] at hv
          omega
      · dsimp [A] at hv
        omega
    · have ht : t = v / 6 := min_eq_right h
      dsimp [A] at hv
      omega
  obtain ⟨hOne, hSecond, hThird⟩ := pyramidal_values k hk
  obtain ⟨f, hf, hsum⟩ :=
    represent_counts (a := B) (b := A) hThird hSecond hOne (q - t) (u + 4 * t) (v - 6 * t)
  refine ⟨_, f, hcount, hf, hsum.trans ?_⟩
  have htraded := congrArg (fun s : ℕ => s * t) htrade
  calc
    (q - t) * B + (u + 4 * t) * A + (v - 6 * t) * 1 =
        (q - t + t) * B + u * A + (v - 6 * t + 6 * t) := by
          nlinarith only [htraded]
    _ = q * B + u * A + v := by rw [Nat.sub_add_cancel htq, Nat.sub_add_cancel htv]
    _ = v + A * u + B * q := by ac_rfl
    _ = n := by rw [hrv, hnr]

/-- The two small polygon types are the tetrahedral and square cases. -/
def H1 : Prop := ∀ k : ℕ, 3 ≤ k → k ≤ 4 → ∀ n : ℕ,
  ∃ (r : ℕ) (f : Fin r → ℕ), r ≤ k + 2 ∧
    (∀ i, IsPyramidal k (f i)) ∧ ∑ i, f i = n

/-- For all larger polygon types only the range beyond the quadratic interval remains. -/
def H2 : Prop := ∀ k : ℕ, 6 ≤ k → ∀ n : ℕ, (4 * k - 2) * (k / 2 - 2) ≤ n →
  ∃ (r : ℕ) (f : Fin r → ℕ), r ≤ k + 2 ∧
    (∀ i, IsPyramidal k (f i)) ∧ ∑ i, f i = n

theorem main : H1 → H2 → OMA.R_oeis_a282173_R1.H3 := by
  intro hsmall htail k hk hk5 n
  by_cases hk4 : k ≤ 4
  · exact hsmall k hk hk4 n
  have hk6 : 6 ≤ k := by omega
  by_cases hn : n < (4 * k - 2) * (k / 2 - 2)
  · exact quadratic_interval k n hk6 hn
  exact htail k hk6 n (Nat.le_of_not_gt hn)

end OMA.R_oeis_a282173_R1_H3_R1

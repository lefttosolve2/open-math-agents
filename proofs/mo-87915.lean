import OMAStatements.S_mo_87915
import Mathlib

def OMA.mo87915P (n : ℕ) : Prop := Odd n →
    ((((Finset.range n).filter (fun i =>
        Nat.Coprime i n ∧ Nat.Coprime (i + 1) n ∧ Nat.Coprime (i + 2) n)).card : ℕ) : ℚ) =
      (n : ℚ) * ∏ p ∈ (Finset.range (n + 1)).filter (fun p => p ∣ n ∧ p.Prime),
        (1 - 3 / (p : ℚ))

theorem OMA.mo87915_c0 : ∀ n ∈ Finset.Icc 3 100, OMA.mo87915P n := by
  unfold OMA.mo87915P
  decide +kernel

theorem OMA.mo87915_c1 : ∀ n ∈ Finset.Icc 101 200, OMA.mo87915P n := by
  unfold OMA.mo87915P
  decide +kernel

theorem OMA.mo87915_c2 : ∀ n ∈ Finset.Icc 201 300, OMA.mo87915P n := by
  unfold OMA.mo87915P
  decide +kernel

theorem OMA.mo87915_c3 : ∀ n ∈ Finset.Icc 301 400, OMA.mo87915P n := by
  unfold OMA.mo87915P
  decide +kernel

theorem OMA.mo87915_c4 : ∀ n ∈ Finset.Icc 401 500, OMA.mo87915P n := by
  unfold OMA.mo87915P
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_87915.main := by
  intro n hn
  simp only [Finset.mem_Icc] at hn
  show OMA.mo87915P n
  rcases (show (3 ≤ n ∧ n ≤ 100) ∨ (101 ≤ n ∧ n ≤ 200) ∨ (201 ≤ n ∧ n ≤ 300) ∨ (301 ≤ n ∧ n ≤ 400) ∨ (401 ≤ n ∧ n ≤ 500) by omega) with h0 | h1 | h2 | h3 | h4
  · exact OMA.mo87915_c0 n (Finset.mem_Icc.mpr h0)
  · exact OMA.mo87915_c1 n (Finset.mem_Icc.mpr h1)
  · exact OMA.mo87915_c2 n (Finset.mem_Icc.mpr h2)
  · exact OMA.mo87915_c3 n (Finset.mem_Icc.mpr h3)
  · exact OMA.mo87915_c4 n (Finset.mem_Icc.mpr h4)

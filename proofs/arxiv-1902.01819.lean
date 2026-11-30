import OMAStatements.S_arxiv_1902_01819
import Mathlib

-- Along the recursion C_{n,121} = 0, C_{n,2} = (1-q) C_{n,21} and C_{n,1} = (1-q) C_{n,12}.
-- With them the recursion closes on a = C_{n,0}, b = C_{n,12}, d = C_{n,21}:
-- a' = q² d + q(q-1)² b, b' = a - (q-1)² b, d' = q b, and the palindromic identities for
-- a, b, d follow by induction; those for C_{n,1} and C_{n,2} follow from b and d.

namespace OMA.Proof_arxiv_1902_01819

open Polynomial OMA.S_arxiv_1902_01819

noncomputable def ev (n : ℕ) (i : Fin 6) (q : ℚ) : ℚ := aeval q (Coef n i)

theorem r0 (n : ℕ) (q : ℚ) : ev (n + 1) 0 q = q ^ 2 * ev n 4 q - q * (q - 1) * ev n 1 q := by
  simp [ev, Coef]
theorem r1 (n : ℕ) (q : ℚ) : ev (n + 1) 1 q =
    -(q - 1) ^ 2 * ev n 1 q - (q - 1) * ev n 0 q + q ^ 2 * ev n 5 q := by
  simp [ev, Coef]
theorem r2 (n : ℕ) (q : ℚ) : ev (n + 1) 2 q = q * ev n 1 q := by
  simp [ev, Coef]
theorem r3 (n : ℕ) (q : ℚ) : ev (n + 1) 3 q = (q - 1) * ev n 1 q + ev n 0 q := by
  simp [ev, Coef]
theorem r4 (n : ℕ) (q : ℚ) : ev (n + 1) 4 q = -(q - 1) * ev n 2 q + q * ev n 3 q -
    (q - 1) ^ 2 * ev n 4 q + q * (q - 1) * ev n 5 q := by
  simp [ev, Coef]
theorem r5 (n : ℕ) (q : ℚ) : ev (n + 1) 5 q = ev n 2 q + (q - 1) * ev n 4 q := by
  simp [ev, Coef]

theorem invs (n : ℕ) (q : ℚ) : ev n 5 q = 0 ∧ ev n 2 q = (1 - q) * ev n 4 q ∧
    ev n 1 q = (1 - q) * ev n 3 q := by
  induction n with
  | zero => simp [ev, Coef]
  | succ n ih =>
    obtain ⟨h5, h2, h1⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · rw [r5, h2]; ring
    · rw [r2, r4, h5, h2, h1]; ring
    · rw [r1, r3, h5, h1]; ring

theorem pal (m : ℕ) (q : ℚ) (hq : q ≠ 0) :
    ev (m + 1) 0 q = q ^ (2 * m + 2) * ev (m + 1) 0 q⁻¹ ∧
    ev (m + 1) 3 q = q ^ (2 * m) * ev (m + 1) 3 q⁻¹ ∧
    ev (m + 1) 4 q = q ^ (2 * m) * ev (m + 1) 4 q⁻¹ := by
  induction m with
  | zero =>
    simp [ev, Coef]
  | succ m ih =>
    obtain ⟨ha, hb, hd⟩ := ih
    obtain ⟨_, _, h1⟩ := invs (m + 1) q
    obtain ⟨_, _, h1'⟩ := invs (m + 1) q⁻¹
    obtain ⟨_, h2, _⟩ := invs (m + 1) q
    obtain ⟨_, h2', _⟩ := invs (m + 1) q⁻¹
    obtain ⟨h5, _, _⟩ := invs (m + 1) q
    obtain ⟨h5', _, _⟩ := invs (m + 1) q⁻¹
    refine ⟨?_, ?_, ?_⟩
    · rw [r0, r0, h1, h1', hd, hb]
      field_simp
      ring
    · rw [r3, r3, h1, h1', ha, hb]
      field_simp
      ring
    · rw [r4 (m + 1) q, r4 (m + 1) q⁻¹, h2, h2', h5, h5', hb, hd]
      field_simp
      ring

theorem main_proof : ∀ n : ℕ, 1 ≤ n → ∀ q : ℚ, q ≠ 0 →
    aeval q (Coef n 0) = q ^ (2 * n) * aeval q⁻¹ (Coef n 0) ∧
    aeval q (Coef n 1) = -q ^ (2 * n - 1) * aeval q⁻¹ (Coef n 1) ∧
    aeval q (Coef n 2) = -q ^ (2 * n - 1) * aeval q⁻¹ (Coef n 2) ∧
    aeval q (Coef n 3) = q ^ (2 * n - 2) * aeval q⁻¹ (Coef n 3) ∧
    aeval q (Coef n 4) = q ^ (2 * n - 2) * aeval q⁻¹ (Coef n 4) := by
  intro n hn q hq
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have e2 : 2 * (m + 1) - 2 = 2 * m := by omega
  rw [e1, e2]
  obtain ⟨ha, hb, hd⟩ := pal m q hq
  obtain ⟨_, h2, h1⟩ := invs (m + 1) q
  obtain ⟨_, h2', h1'⟩ := invs (m + 1) q⁻¹
  change ev (m + 1) 0 q = _ * ev (m + 1) 0 q⁻¹ ∧ ev (m + 1) 1 q = _ * ev (m + 1) 1 q⁻¹ ∧
    ev (m + 1) 2 q = _ * ev (m + 1) 2 q⁻¹ ∧ ev (m + 1) 3 q = _ * ev (m + 1) 3 q⁻¹ ∧
    ev (m + 1) 4 q = _ * ev (m + 1) 4 q⁻¹
  refine ⟨ha, ?_, ?_, hb, hd⟩
  · rw [h1, h1', hb]
    field_simp
    ring
  · rw [h2, h2', hd]
    field_simp
    ring

end OMA.Proof_arxiv_1902_01819

open OMA.Proof_arxiv_1902_01819 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1902_01819.main := main_proof

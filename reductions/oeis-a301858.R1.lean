import OMAStatements.S_oeis_a301858

-- Reduction oeis-a301858.R1 of A301858: sums of two squares that are not x^2 + y^2 + 2z^2
-- with z nonzero.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a301858_R1

/-- Every other sum of two squares does admit such a representation (the open core). -/
def H1 : Prop :=
  ∀ n : ℕ, _root_.OMA.S_oeis_a301858.T n → (n = 1 ∨ n = 5 ∨ n = 29 ∨ n = 65)

/-- Each of the four listed numbers is a sum of two squares and admits no such representation
(a finite check: x, y and z are bounded by the square root of n, and only their absolute values
matter). -/
def H2 : Prop :=
  ∀ n : ℕ, (n = 1 ∨ n = 5 ∨ n = 29 ∨ n = 65) → _root_.OMA.S_oeis_a301858.T n

/-- Only the absolute values matter, so the integer search reduces to a search over naturals. -/
lemma bridge {n : ℕ}
    (hsearch : ∀ a b c : ℕ, 1 ≤ c → a ^ 2 + b ^ 2 + 2 * c ^ 2 = n → False) :
    ¬ ∃ x y z : ℤ, z ≠ 0 ∧ (n : ℤ) = x ^ 2 + y ^ 2 + 2 * z ^ 2 := by
  rintro ⟨x, y, z, hz, heq⟩
  have hc : 1 ≤ z.natAbs := Int.natAbs_pos.2 hz
  have key : ((x.natAbs : ℤ)) ^ 2 + ((y.natAbs : ℤ)) ^ 2 + 2 * ((z.natAbs : ℤ)) ^ 2 = (n : ℤ) := by
    rw [Int.natAbs_sq, Int.natAbs_sq, Int.natAbs_sq]
    linarith
  have keyn : x.natAbs ^ 2 + y.natAbs ^ 2 + 2 * z.natAbs ^ 2 = n := by exact_mod_cast key
  exact hsearch _ _ _ hc keyn

set_option maxHeartbeats 2000000 in
lemma h2_true : H2 := by
  intro n hn
  simp only [_root_.OMA.S_oeis_a301858.T]
  rcases hn with rfl | rfl | rfl | rfl
  · refine ⟨by norm_num, ⟨0, 1, by norm_num⟩, bridge ?_⟩
    intro a b c hc heq
    have ha : a ≤ 1 := by nlinarith
    have hb : b ≤ 1 := by nlinarith
    have hcb : c ≤ 0 := by nlinarith
    interval_cases a <;> interval_cases b <;> interval_cases c <;> omega
  · refine ⟨by norm_num, ⟨1, 2, by norm_num⟩, bridge ?_⟩
    intro a b c hc heq
    have ha : a ≤ 2 := by nlinarith
    have hb : b ≤ 2 := by nlinarith
    have hcb : c ≤ 1 := by nlinarith
    interval_cases a <;> interval_cases b <;> interval_cases c <;> omega
  · refine ⟨by norm_num, ⟨2, 5, by norm_num⟩, bridge ?_⟩
    intro a b c hc heq
    have ha : a ≤ 5 := by nlinarith
    have hb : b ≤ 5 := by nlinarith
    have hcb : c ≤ 3 := by nlinarith
    interval_cases a <;> interval_cases b <;> interval_cases c <;> omega
  · refine ⟨by norm_num, ⟨1, 8, by norm_num⟩, bridge ?_⟩
    intro a b c hc heq
    have ha : a ≤ 8 := by nlinarith
    have hb : b ≤ 8 := by nlinarith
    have hcb : c ≤ 5 := by nlinarith
    interval_cases a <;> interval_cases b <;> interval_cases c <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a301858.main := by
  intro h1 h2
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h => h1 n h, fun h => h2 n h⟩

end OMA.R_oeis_a301858_R1

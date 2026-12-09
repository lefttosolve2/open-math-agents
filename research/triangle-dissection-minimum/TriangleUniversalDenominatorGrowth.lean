import TriangleSpectrumPrimitive

/-! Lower bounds on a single integer that clears the normalized lengths of every
admissible integral board at a fixed tile count. -/

open Fig8
namespace TriLower.TwoTile

/-- A common normalized-side denominator for every admissible board of this order. -/
def UniversalBoardDenominator (n E : ℕ) : Prop :=
  ∀ {D t u : ℕ} {rest : List Tile}, rest.length + 2 = n → Board D t u rest →
    ClearsWidths D E (rows D t u rest)

private theorem gap_growth (a b k : ℕ) :
    cornerGaps a b 3 * 2^(k/2) ≤ cornerGaps a b (k+3) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have h : cornerGaps a b 4 = cornerGaps a b 2 + cornerGaps a b 3 := rfl
    simp [h]
  | more k ih _ =>
    have fourth : cornerGaps a b (k+4) = cornerGaps a b (k+2) + cornerGaps a b (k+3) := rfl
    have fifth : cornerGaps a b (k+5) = cornerGaps a b (k+3) + cornerGaps a b (k+4) := rfl
    rw [show (k+2)/2 = k/2+1 by omega, pow_succ, ← Nat.mul_assoc]
    change cornerGaps a b 3 * 2^(k/2) * 2 ≤ cornerGaps a b (k+5)
    omega

/-- The odd construction forces its exact primitive side to divide every universal denominator. -/
theorem odd_order_denominator_growth (k E : ℕ) (he : 0 < E)
    (h : UniversalBoardDenominator (15+2*k) E) :
    (cornerGaps 7 20 (k+3)-8) ∣ E ∧ 47*2^(k/2)-8 ≤ E := by
  obtain ⟨rest,len,board,p⟩ := odd_order_primitive_scales k
  have div := (p.2.2.2 E).mp (h len board)
  have g := gap_growth 7 20 k
  change 47*2^(k/2) ≤ cornerGaps 7 20 (k+3) at g
  exact ⟨div,(Nat.sub_le_sub_right g 8).trans (Nat.le_of_dvd he div)⟩

/-- The even construction gives the analogous divisor, with different initial data. -/
theorem even_order_denominator_growth (k E : ℕ) (he : 0 < E)
    (h : UniversalBoardDenominator (16+2*k) E) :
    (cornerGaps 8 28 (k+3)-16) ∣ E ∧ 64*2^(k/2)-16 ≤ E := by
  obtain ⟨rest,len,board,p⟩ := even_order_primitive_scales k
  have div := (p.2.2.2 E).mp (h len board)
  have g := gap_growth 8 28 k
  change 64*2^(k/2) ≤ cornerGaps 8 28 (k+3) at g
  exact ⟨div,(Nat.sub_le_sub_right g 16).trans (Nat.le_of_dvd he div)⟩

/-- Any positive integer clearing every admissible board has exponential growth in its order. -/
theorem universal_board_denominator_growth {n E : ℕ} (hn : 15 ≤ n) (he : 0 < E)
    (h : UniversalBoardDenominator n E) : 47*2^((n-15)/4)-8 ≤ E := by
  by_cases odd : n % 2 = 1
  · let k := (n-15)/2
    have order : 15+2*k = n := by dsimp [k]; omega
    have exponent : (n-15)/4 = k/2 := by dsimp [k]; omega
    rw [exponent]
    exact (odd_order_denominator_growth k E he (order ▸ h)).2
  · let k := (n-16)/2
    have order : 16+2*k = n := by dsimp [k]; omega
    have exponent : (n-15)/4 = k/2 := by dsimp [k]; omega
    have bound := (even_order_denominator_growth k E he (order ▸ h)).2
    have pos : 0 < (2:ℕ)^(k/2) := by positivity
    rw [exponent]
    omega

end TriLower.TwoTile

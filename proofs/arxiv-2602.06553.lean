import OMAStatements.S_arxiv_2602_06553

open OMA.S_arxiv_2602_06553

namespace OMA.X_arxiv_2602_06553

def terms0 : List Term :=
  [⟨.pureZ, ⟨0, 0, 0, 3⟩⟩, ⟨.pureBase, ⟨6, 0, 0, 0⟩⟩, ⟨.pureBase, ⟨0, 6, 0, 0⟩⟩,
   ⟨.mixed, ⟨2, 0, 0, 2⟩⟩]

def tailSt (z b : ℕ) : State := ⟨[⟨.pureZ, ⟨0, 2, 0, z⟩⟩, ⟨.mixed, ⟨0, 0, 0, 2⟩⟩], ⟨0, 0, 0, b⟩⟩

theorem focused0 : Focused terms0 := by unfold Focused; decide

theorem mono0 : ∀ i ≤ 5, monomialPhase (next (initialState terms0) i) = false := by
  intro i hi
  interval_cases i <;> rfl

theorem st5 : next (initialState terms0) 5 =
    ⟨[⟨.pureZ, ⟨0, 2, 0, 3⟩⟩, ⟨.mixed, ⟨0, 0, 0, 2⟩⟩], ⟨0, 4, 0, 0⟩⟩ := by rfl

theorem st6 : next (initialState terms0) 6 = tailSt 4 2 := by rfl

theorem step_tail (z b : ℕ) (hz : 3 ≤ z) : step (tailSt z b) = tailSt (2 * z - 2) (b + 2) := by
  have hz0 : z ≠ 0 := by omega
  have ho : order (tailSt z b) = 2 := by
    simp [order, tailSt, pureZ, zPower]
  have hc : center (tailSt z b) = .z := by
    simp [center, tailSt, pureMaximum, setExponent, extract, base, hz0]
  simp only [step, ho, hc]
  simp only [tailSt, setExponent, extract, zPower, List.map_cons, List.map_nil]
  rw [show z + z - 2 = 2 * z - 2 by omega]
  have h2 : (2 + (2 * z - 2) != 0) = true := by
    simp only [bne_iff_ne, ne_eq]; omega
  simp [List.filter, degree, h2]

theorem order_tail (z b : ℕ) : order (tailSt z b) = 2 := by
  simp [order, tailSt, pureZ, zPower]

theorem tail (n : ℕ) : next (initialState terms0) (6 + n) = tailSt (2 ^ (n + 1) + 2) (2 * (n + 1)) := by
  induction n with
  | zero => exact st6
  | succ n ih =>
    show step (next (initialState terms0) (6 + n)) = _
    rw [ih, step_tail _ _ (by have := Nat.one_le_two_pow (n := n + 1); omega)]
    congr 1
    · rw [pow_succ]; omega

theorem lead_tail (z b : ℕ) : leadingRank (tailSt z b) = 2 + 1 / 4 := by
  have hm : monomialPhase (tailSt z b) = false := by
    simp [monomialPhase, tailSt]
  simp [leadingRank, hm, order_tail]

theorem other_tail (z b : ℕ) :
    (tailSt z b).terms.filter (fun t => t.exp != zPower (order (tailSt z b))) =
      [⟨.pureZ, ⟨0, 2, 0, z⟩⟩] := by
  rw [order_tail]
  simp [tailSt, zPower, List.filter]

theorem wo_tail (z b : ℕ) (hz : z ≠ 0) : weightedOrder (tailSt z b) = 2 / z := by
  unfold weightedOrder
  simp only []
  rw [other_tail]
  simp [S_arxiv_2602_06553.residual, tailSt, hz]

def s5 : State := ⟨[⟨.pureZ, ⟨0, 2, 0, 3⟩⟩, ⟨.mixed, ⟨0, 0, 0, 2⟩⟩], ⟨0, 4, 0, 0⟩⟩

theorem rank1 (s : State) : (rank s).1 = leadingRank s := by
  unfold rank; dsimp only

theorem rank2 (s : State) : (rank s).2.1 = weightedOrder s := by
  unfold rank; dsimp only

theorem lead5 : leadingRank s5 = 2 + 1 / 4 := by
  have ho : order s5 = 2 := by decide
  have hm : monomialPhase s5 = false := by decide
  simp [leadingRank, hm, ho]

theorem wo5 : weightedOrder s5 = 0 := by
  have hother : s5.terms.filter (fun t => t.exp != zPower (order s5)) = [⟨.pureZ, ⟨0, 2, 0, 3⟩⟩] := by
    decide
  have hr : S_arxiv_2602_06553.residual s5 ⟨0, 2, 0, 3⟩ = 0 := by decide
  unfold weightedOrder
  simp only []
  rw [hother]
  simp [hr]

end OMA.X_arxiv_2602_06553

open OMA.X_arxiv_2602_06553 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2602_06553.main) := by
  rintro ⟨m, -, h⟩
  obtain ⟨j, hj1, -, hall⟩ := h terms0 focused0 5 mono0
  have hlt := hall 5 le_rfl
  obtain ⟨n, rfl⟩ : ∃ n, j = 6 + n := ⟨j - 6, by omega⟩
  rw [tail n, st5] at hlt
  have hz : 2 ^ (n + 1) + 2 ≠ 0 := by positivity
  have e1 : (rank (tailSt (2 ^ (n + 1) + 2) (2 * (n + 1)))).1 = 2 + 1 / 4 := by
    rw [rank1]; exact lead_tail _ _
  have e2 : 0 < (rank (tailSt (2 ^ (n + 1) + 2) (2 * (n + 1)))).2.1 := by
    rw [rank2]
    rw [wo_tail _ _ hz]; positivity
  have f1 : (rank s5).1 = 2 + 1 / 4 := by rw [rank1]; exact lead5
  have f2 : (rank s5).2.1 = 0 := by rw [rank2]; exact wo5
  change RankLT _ (rank s5) at hlt
  unfold RankLT at hlt
  rw [e1, f1, f2] at hlt
  rcases hlt with h1 | ⟨-, h2 | ⟨h3, -⟩⟩
  · exact lt_irrefl _ h1
  · linarith
  · linarith

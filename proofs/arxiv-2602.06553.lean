import OMAStatements.S_arxiv_2602_06553

namespace OMA.S_arxiv_2602_06553

def T0 : List Term := [⟨.pureZ, zPower 3⟩, ⟨.pureBase, ⟨6,0,0,0⟩⟩, ⟨.pureBase, ⟨0,6,0,0⟩⟩,
  ⟨.mixed, ⟨1,0,0,2⟩⟩]

def SS (c b : ℕ) : State := ⟨[⟨.pureZ, ⟨2,3,0,c⟩⟩, ⟨.mixed, ⟨0,0,0,2⟩⟩], ⟨0,0,0,b⟩⟩

lemma focused_T0 : Focused T0 := by unfold Focused; decide

lemma center_SS (c b : ℕ) (hc : 3 ≤ c) : center (SS c b) = .z := by
  have : c ≠ 0 := by omega
  simp [center, SS, pureMaximum, setExponent, extract, base, this]

lemma order_SS (c b : ℕ) : order (SS c b) = 2 := by
  simp [order, SS, pureZ, zPower]

lemma step_SS (c b : ℕ) (h : 3 ≤ c) : step (SS c b) = SS (2*c-2) (b+2) := by
  unfold step
  rw [center_SS c b h, order_SS]
  simp [SS, setExponent, extract, zPower, degree]
  omega

lemma next7 : next (initialState T0) 7 = SS 4 2 := by rfl

lemma inv (n : ℕ) : ∃ c b, 3 ≤ c ∧ next (initialState T0) (n+7) = SS c b := by
  induction n with
  | zero => exact ⟨4, 2, by norm_num, next7⟩
  | succ n ih =>
    obtain ⟨c, b, hc, h⟩ := ih
    refine ⟨2*c-2, b+2, by omega, ?_⟩
    show step (next (initialState T0) (n+7)) = _
    rw [h, step_SS c b hc]

lemma rank1_SS (c b : ℕ) : (rank (SS c b)).1 = 2 + 1/4 := by
  show leadingRank (SS c b) = _
  unfold leadingRank
  rw [order_SS]
  simp [monomialPhase, SS]

lemma rank2_SS (c b : ℕ) (hc : 3 ≤ c) : (rank (SS c b)).2.1 = 5 / c := by
  show weightedOrder (SS c b) = _
  unfold weightedOrder
  rw [order_SS]
  have : c ≠ 0 := by omega
  simp [SS, zPower, residual, this]
  norm_num

def S1 : State := ⟨[⟨.pureZ, ⟨0,0,0,3⟩⟩, ⟨.pureBase, ⟨3,0,0,0⟩⟩, ⟨.pureBase, ⟨0,6,0,0⟩⟩,
  ⟨.mixed, ⟨0,0,0,2⟩⟩], ⟨3,0,0,0⟩⟩
def S5 : State := ⟨[⟨.pureZ, ⟨1,3,0,3⟩⟩, ⟨.pureBase, ⟨1,0,0,0⟩⟩,
  ⟨.mixed, ⟨0,0,0,2⟩⟩], ⟨0,2,0,0⟩⟩
def S6 : State := ⟨[⟨.pureZ, ⟨2,3,0,3⟩⟩, ⟨.mixed, ⟨0,0,0,2⟩⟩], ⟨2,0,0,0⟩⟩

lemma n1 : next (initialState T0) 1 = S1 := by rfl
lemma n5 : next (initialState T0) 5 = S5 := by rfl
lemma n6 : next (initialState T0) 6 = S6 := by rfl

lemma r1 : (rank S1).1 = 2 + 1/4 ∧ (rank S1).2.1 = 0 := by
  have ho : order S1 = 2 := by decide
  constructor
  · show leadingRank S1 = _
    unfold leadingRank; rw [ho]; simp [monomialPhase, S1]
  · show weightedOrder S1 = _
    unfold weightedOrder; rw [ho]; simp [S1, zPower, residual]; norm_num

lemma r5 : (rank S5).1 = 2 + 1/4 ∧ 0 < (rank S5).2.1 := by
  have ho : order S5 = 2 := by decide
  constructor
  · show leadingRank S5 = _
    unfold leadingRank; rw [ho]; simp [monomialPhase, S5]
  · show 0 < weightedOrder S5
    unfold weightedOrder; rw [ho]; simp [S5, zPower, residual]

lemma r6 : (rank S6).1 = 2 + 1/4 ∧ 0 < (rank S6).2.1 := by
  have ho : order S6 = 2 := by decide
  constructor
  · show leadingRank S6 = _
    unfold leadingRank; rw [ho]; simp [monomialPhase, S6]
  · show 0 < weightedOrder S6
    unfold weightedOrder; rw [ho]; simp [S6, zPower, residual]

lemma rj (j : ℕ) (hj : 5 ≤ j) :
    (rank (next (initialState T0) j)).1 = 2 + 1/4 ∧ 0 < (rank (next (initialState T0) j)).2.1 := by
  rcases (show j = 5 ∨ j = 6 ∨ 7 ≤ j by omega) with h | h | h
  · subst h; rw [n5]; exact r5
  · subst h; rw [n6]; exact r6
  · obtain ⟨n, rfl⟩ : ∃ n, j = n + 7 := ⟨j - 7, by omega⟩
    obtain ⟨c, b, hc, he⟩ := inv n
    rw [he, rank1_SS, rank2_SS c b hc]
    refine ⟨rfl, ?_⟩
    have : (0:ℝ) < c := by exact_mod_cast (show 0 < c by omega)
    positivity

end OMA.S_arxiv_2602_06553

open OMA.S_arxiv_2602_06553 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2602_06553.main) := by
  rintro ⟨m, hm, H⟩
  obtain ⟨j, hkj, -, hall⟩ := H T0 focused_T0 4 (by intro i hi; interval_cases i <;> rfl)
  have h1 := hall 1 (by norm_num)
  rw [n1] at h1
  obtain ⟨a1, b1⟩ := r1
  obtain ⟨aj, bj⟩ := rj j (by omega)
  unfold RankLT at h1
  rw [a1, b1, aj] at h1
  rcases h1 with h | ⟨-, h | ⟨h, -⟩⟩
  · exact lt_irrefl _ h
  · linarith
  · linarith

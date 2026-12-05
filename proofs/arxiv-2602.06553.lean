import OMAStatements.S_arxiv_2602_06553

open OMA.S_arxiv_2602_06553

namespace OMA.Arxiv260206553

-- The quadratic perturbation involves only w and z, so it survives each x or y step.
def crossTerms (a b : ℕ) : List Term :=
  [⟨.pureZ, zPower 3⟩,
   ⟨.pureBase, ⟨3 * a, 0, 0, 0⟩⟩,
   ⟨.pureBase, ⟨0, 3 * b, 0, 0⟩⟩,
   ⟨.pureBase, ⟨0, 0, 3, 0⟩⟩,
   ⟨.mixed, ⟨0, 0, 3, 2⟩⟩]

def crossState (a b : ℕ) (e : Exp) : State := ⟨crossTerms a b, e⟩

def xBoundary : Exp := ⟨3, 0, 0, 0⟩
def yBoundary : Exp := ⟨0, 3, 0, 0⟩

theorem cross_order (a b : ℕ) (e : Exp) : order (crossState a b e) = 3 := by
  simp [order, crossState, crossTerms, pureZ, zPower, Exp.mk.injEq]

theorem cross_phase (a b : ℕ) (e : Exp) :
    monomialPhase (crossState a b e) = false := by
  rfl

theorem cross_max_x (a b : ℕ) : pureMaximum (crossTerms a b) .x = 3 * a := by
  simp [pureMaximum, crossTerms, zPower, setExponent, extract, Exp.mk.injEq]

theorem cross_max_y (a b : ℕ) : pureMaximum (crossTerms a b) .y = 3 * b := by
  simp [pureMaximum, crossTerms, zPower, setExponent, extract, Exp.mk.injEq]

theorem cross_max_w (a b : ℕ) : pureMaximum (crossTerms a b) .w = 3 := by
  simp [pureMaximum, crossTerms, zPower, setExponent, extract, Exp.mk.injEq]

theorem cross_focused (a b : ℕ) (ha : 1 < a) (hb : 1 < b) :
    Focused (crossTerms a b) := by
  have ha' : 3 ≤ 3 * a := by omega
  have hb' : 3 ≤ 3 * b := by omega
  have ha'' : 6 ≤ 3 * a := by omega
  have hb'' : 6 ≤ 3 * b := by omega
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp [crossTerms, degree, ha', hb']
  · simp [baseAxes, cross_max_x, cross_max_y, cross_max_w, ha'', hb'']
  · simp [baseAxes, cross_max_x, cross_max_y, cross_max_w]

theorem cross_center (a b : ℕ) (e : Exp) (ha : 1 < a) (hb : 1 < b) :
    center (crossState a b e) = if b ≤ a then Axis.x else Axis.y := by
  have ha' : 3 ≤ 3 * a := by omega
  have hb' : 3 ≤ 3 * b := by omega
  have hab : 3 * b ≤ 3 * a ↔ b ≤ a := by omega
  have hp : 0 < max (3 * a) (max (3 * b) 3) := by omega
  have ht : (crossState a b e).terms = crossTerms a b := rfl
  simp only [center, ht, cross_max_x, cross_max_y, cross_max_w, if_pos hp,
    largestBase, ha', hb', hab, and_true, if_true]

theorem cross_step_x (a b : ℕ) (e : Exp) (ha : 1 < a) (hb : 1 < b) (h : b ≤ a) :
    step (crossState a b e) = crossState (a - 1) b ⟨e.x + 3, 0, 0, e.z⟩ := by
  have hc : center (crossState a b e) = .x := by simp [cross_center a b e ha hb, h]
  have hs : 3 * a - 3 = 3 * (a - 1) := by omega
  have hp : 3 * (a - 1) ≠ 0 := by omega
  have hb' : b ≠ 0 := by omega
  simp only [step, hc, cross_order]
  simp [crossState, crossTerms, setExponent, extract, zPower,
    degree, hs, hp, hb']

theorem cross_step_y (a b : ℕ) (e : Exp) (ha : 1 < a) (hb : 1 < b) (h : a < b) :
    step (crossState a b e) = crossState a (b - 1) ⟨0, e.y + 3, 0, e.z⟩ := by
  have hc : center (crossState a b e) = .y := by
    simp [cross_center a b e ha hb, Nat.not_le_of_gt h]
  have hs : 3 * b - 3 = 3 * (b - 1) := by omega
  have hp : 3 * (b - 1) ≠ 0 := by omega
  have ha' : a ≠ 0 := by omega
  simp only [step, hc, cross_order]
  simp [crossState, crossTerms, setExponent, extract, zPower,
    degree, hs, hp, ha']

theorem cross_base_minimum (a b : ℕ) (e : Exp) (ha : 1 < a) (hb : 1 < b) :
    minimumDegree (base (crossState a b e).terms) = 3 := by
  have ha' : 1 ≤ a := by omega
  have hb' : 1 ≤ b := by omega
  simp [minimumDegree, base, crossState, crossTerms, zPower, degree, List.min?, ha', hb']

theorem cross_base_initial (a b : ℕ) (e : Exp) (ha : 1 < a) (hb : 1 < b) :
    baseInitial (crossState a b e) = [⟨.pureBase, ⟨0, 0, 3, 0⟩⟩] := by
  have ha' : 3 * a ≠ 3 := by omega
  have hb' : 3 * b ≠ 3 := by omega
  simp only [baseInitial, cross_base_minimum a b e ha hb]
  simp [base, crossState, crossTerms, zPower, degree, ha', hb']

theorem cross_initial (a b : ℕ) (e : Exp) (ha : 1 < a) (hb : 1 < b) :
    initial (crossState a b e) = [⟨.pureZ, zPower 3⟩, ⟨.pureBase, ⟨0, 0, 3, 0⟩⟩] := by
  have ha' : 3 * a ≠ 3 := by omega
  have hb' : 3 * b ≠ 3 := by omega
  simp only [initial, cross_order]
  simp [crossState, crossTerms, zPower, degree, ha', hb']

theorem cross_jacobian (a b : ℕ) (e : Exp) :
    jacobianDegrees (crossState a b e) = [4] := by
  simp [jacobianDegrees, crossState, crossTerms, axes, baseAxes, extract, zPower, degree]

theorem cross_weight_list (p q : ℕ) (hp : 3 ≤ p) (hq : 3 ≤ q) :
    ([(p : ℝ) / 3, (q : ℝ) / 3, 1, 3 / 2].min?).getD 0 = 1 := by
  have hp' : (1 : ℝ) ≤ (p : ℝ) / 3 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3), one_mul]
    exact_mod_cast hp
  have hq' : (1 : ℝ) ≤ (q : ℝ) / 3 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3), one_mul]
    exact_mod_cast hq
  have hlast : (1 : ℝ) ≤ 3 / 2 := by norm_num
  have hmin : [(p : ℝ) / 3, (q : ℝ) / 3, 1, 3 / 2].min? = some 1 := by
    rw [List.min?_eq_some_iff]
    simp [hp', hq', hlast]
  rw [hmin]
  rfl

theorem cross_weighted (a b : ℕ) (e : Exp) (ha : 1 < a) (hb : 1 < b)
    (he : e = xBoundary ∨ e = yBoundary) : weightedOrder (crossState a b e) = 1 := by
  have hx : 3 ≤ 3 * a - e.x := by
    rcases he with rfl | rfl <;> dsimp [xBoundary, yBoundary] <;> omega
  have hy : 3 ≤ 3 * b - e.y := by
    rcases he with rfl | rfl <;> dsimp [xBoundary, yBoundary] <;> omega
  have hw : e.w = 0 := by rcases he with rfl | rfl <;> rfl
  unfold weightedOrder
  simp only [cross_order]
  simpa [crossState, crossTerms, zPower, Exp.mk.injEq, OMA.S_arxiv_2602_06553.residual, hw] using
    cross_weight_list (3 * a - e.x) (3 * b - e.y) hx hy

-- The two large powers contribute neither initial terms nor Jacobian degrees.
theorem cross_rank (a b : ℕ) (e : Exp) (ha : 1 < a) (hb : 1 < b)
    (he : e = xBoundary ∨ e = yBoundary) :
    rank (crossState a b e) = rank (crossState 2 2 xBoundary) := by
  have hweight := cross_weighted a b e ha hb he
  have href := cross_weighted 2 2 xBoundary (by decide) (by decide) (Or.inl rfl)
  have htwo : 1 < (2 : ℕ) := by decide
  simp only [rank, leadingRank, cross_order, cross_phase, hweight, href, baseFree, baseHilbert,
    cross_base_minimum a b e ha hb, cross_base_minimum 2 2 xBoundary htwo htwo,
    cross_base_initial a b e ha hb, cross_base_initial 2 2 xBoundary htwo htwo,
    cross_initial a b e ha hb, cross_initial 2 2 xBoundary htwo htwo, cross_jacobian]
  rcases he with rfl | rfl <;> rfl

-- The tie is resolved along x, after which y is larger by one unit of three.
theorem cross_orbit (n i : ℕ) (hn : i + 3 ≤ n) :
    ∃ a, n - i - 1 ≤ a ∧
      (next (initialState (crossTerms n n)) (i + 1) = crossState a (a + 1) xBoundary ∨
        next (initialState (crossTerms n n)) (i + 1) = crossState a a yBoundary) := by
  induction i with
  | zero =>
    have hn' : 1 < n := by omega
    have he : n - 1 + 1 = n := by omega
    refine ⟨n - 1, by omega, Or.inl ?_⟩
    change step (crossState n n ⟨0, 0, 0, 0⟩) = _
    rw [cross_step_x n n _ hn' hn' le_rfl, he]
    rfl
  | succ i ih =>
    obtain ⟨a, ha, h | h⟩ := ih (by omega)
    · have ha' : 1 < a := by omega
      have hs := cross_step_y a (a + 1) xBoundary ha' (by omega) (by omega)
      refine ⟨a, by omega, Or.inr ?_⟩
      rw [next, h, hs]
      rfl
    · have ha' : 1 < a := by omega
      have he : a - 1 + 1 = a := by omega
      refine ⟨a - 1, by omega, Or.inl ?_⟩
      rw [next, h, cross_step_x a a yBoundary ha' ha' le_rfl, he]
      rfl

end OMA.Arxiv260206553

open OMA.Arxiv260206553

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2602_06553.main) := by
  rintro ⟨m, _, descent⟩
  let n := m + 3
  have hn : 1 < n := by dsimp [n]; omega
  have hphase (i : ℕ) (hi : i ≤ 1) :
      monomialPhase (next (initialState (crossTerms n n)) i) = false := by
    have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with rfl | rfl
    · exact cross_phase n n _
    · obtain ⟨a, _, h | h⟩ := cross_orbit n 0 (by dsimp [n]; omega)
      · rw [h, cross_phase]
      · rw [h, cross_phase]
  have hplateau (i : ℕ) (hi : i + 3 ≤ n) :
      rank (next (initialState (crossTerms n n)) (i + 1)) = rank (crossState 2 2 xBoundary) := by
    obtain ⟨a, ha, h | h⟩ := cross_orbit n i hi
    · rw [h]
      exact cross_rank a (a + 1) xBoundary (by omega) (by omega) (Or.inl rfl)
    · rw [h]
      exact cross_rank a a yBoundary (by omega) (by omega) (Or.inr rfl)
  obtain ⟨j, hj, hjm, hlt⟩ := descent (crossTerms n n) (cross_focused n n hn hn) 1 hphase
  have hfirst := hplateau 0 (by dsimp [n]; omega)
  have hlast := hplateau (j - 1) (by dsimp [n]; omega)
  have hj' : j - 1 + 1 = j := by omega
  rw [hj'] at hlast
  have hstrict := hlt 1 le_rfl
  rw [hlast, hfirst] at hstrict
  simp [RankLT] at hstrict

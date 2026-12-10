import OMAReductions.R_oeis_a279144_R1_H1_R1

-- Reduction oeis-a279144.R1.H1.R1.H1.R4 of step oeis-a279144.R1.H1.R1.H1
-- Credit: @nodex0

/-!
# Row 4 quiet from the tip triangles (agent r2-tip, swarm round 2)

Tip triangle `T_K = {(t,x,y) : (t - x) + |y| ≤ K}`; in the comoving frame `d = t - x` it evolves on
its own.  For `K = 2P - 1`, `P = 2^k`, three families of statements are used, each of which has
only BOUNDED quantifiers (a finite, decidable statement for each `k`):

* `TipRecur P`   : the state of `T_{2P-1}` at time `3P` equals its state at time `2P`
                   (all cells `0 ≤ d`, `d + |y| ≤ 2P-1`).
* `EdgeTrans4 P` : row 4, the lightlike copy `cell(t+P, x+P, 4) = cell(t, x, 4)` for the finitely
                   many `t < 2P`, `1 ≤ x ≤ t`, `t + 5 ≤ x + 2P` (the transient of the tip).
* `AxisH1 P`     : row-4 quietness at column 0 for `P < t + 7 ≤ 2P` (the axis is fixed by the
                   reflection and is not reached by lightlike copies).
* `BaseH1 P`     : row-4 quietness on ONE period window `2P ≤ u < 3P` of `T_{2P-1}`, only for the
                   depths `d = u - x` with `P < d + 7 ≤ 2P` (the depths that are new at this scale).

Theorem `main`: if these hold for every `k ≥ 4`, then H1 ∧ H2.

Proof idea.  `TipRecur` + autonomy of `T_K` (`agree_step`) + the light cone give `EdgeOdo4 P`
(the lightlike copy by `P` on row 4 for ALL `t`, all `x ≥ 1`, depth `≤ 2P - 5`).  Lightlike copies
preserve the depth `d = t - x`, so on the diagonal of depth `d` row-4 quietness is `P`-periodic in
`t` for the scale `P` with `P < d + 7 ≤ 2P`; one period window is `BaseH1`.

Numerically (exact simulation, see r2-tip report): `TipRecur (2^k)` for k ≤ 12, `EdgeTrans4 (2^k)`
for k ≤ 11, `BaseH1 (2^k)` for k ≤ 15 (it is a sub-case of H1, checked by others to t = 131072).

NOTE (honest scope): this is a reformulation of H1 ∧ H2 as a family of finite statements; each
`BaseH1 (2^k)` still has about 4^k / 4 cells.  It is progress only if `k ↦ k+1` can be proved.
-/

open OMA.S_oeis_a279144

namespace OMA.R_oeis_a279144_R1_H1_R1_H1_R4

/-- The tip triangle T_{2P-1}, P = 2^k, recurs: its state at time 3P equals its state at time 2P (finite for each k). -/
def H1 : Prop := ∀ k : ℕ, 4 ≤ k → ∀ d y : ℤ, 0 ≤ d → d + y ≤ 2 * ((2 ^ k : ℕ) : ℤ) - 1 → d - y ≤ 2 * ((2 ^ k : ℕ) : ℤ) - 1 →
  cell 137 (3 * 2 ^ k) (((3 * 2 ^ k : ℕ) : ℤ) - d) y = cell 137 (2 * 2 ^ k) (((2 * 2 ^ k : ℕ) : ℤ) - d) y

/-- Transient part of the row-4 lightlike copy by P = 2^k, times t < 2P (finite for each k). -/
def H2 : Prop := ∀ k : ℕ, 4 ≤ k → ∀ t x : ℕ, t < 2 * 2 ^ k → 1 ≤ x → x ≤ t → t + 5 ≤ x + 2 * 2 ^ k →
  cell 137 (t + 2 ^ k) ((x + 2 ^ k : ℕ) : ℤ) 4 = cell 137 t (x : ℤ) 4

/-- Row 4 is quiet on one period window 2P ≤ u < 3P of T_{2P-1}, depths P < d + 7 ≤ 2P (finite for each k). -/
def H3 : Prop := ∀ k : ℕ, 4 ≤ k → ∀ u d : ℕ, 2 * 2 ^ k ≤ u → u < 3 * 2 ^ k → 15 ≤ d → d + 7 ≤ 2 * 2 ^ k →
  2 ^ k < d + 7 → cell 137 (u + 2) ((u - d : ℕ) : ℤ) 4 = cell 137 u ((u - d : ℕ) : ℤ) 4

/-- Column 0 of row 4 is quiet for depths P < t + 7 ≤ 2P (finite for each k). -/
def H4 : Prop := ∀ k : ℕ, 4 ≤ k → ∀ t : ℕ, 15 ≤ t → t + 7 ≤ 2 * 2 ^ k → 2 ^ k < t + 7 →
  cell 137 (t + 2) (0 : ℤ) 4 = cell 137 t (0 : ℤ) 4

private def RowQuiet : Prop := (∀ t x : ℕ, x % 2 = 0 → x + 15 ≤ t →
  cell 137 (t + 2) (x : ℤ) 4 = cell 137 t (x : ℤ) 4) ∧
  (∀ t x : ℕ, x % 2 = 1 → x + 15 ≤ t →
  cell 137 (t + 2) (x : ℤ) 4 = cell 137 t (x : ℤ) 4)

/-- Row-4 lightlike copy by `P` inside the tip triangle `T_{2P-1}`, for all times. -/
private def EdgeOdo4 (P : ℕ) : Prop := ∀ t x : ℕ, 1 ≤ x → t + 5 ≤ x + 2 * P →
  cell 137 (t + P) ((x + P : ℕ) : ℤ) 4 = cell 137 t (x : ℤ) 4

/-- Row-4 quietness on one period window of `T_{2P-1}`, depths `d` with `P < d + 7 ≤ 2P`. -/
private def BaseH1 (P : ℕ) : Prop := ∀ u d : ℕ, 2 * P ≤ u → u < 3 * P → 15 ≤ d → d + 7 ≤ 2 * P →
  P < d + 7 → cell 137 (u + 2) ((u - d : ℕ) : ℤ) 4 = cell 137 u ((u - d : ℕ) : ℤ) 4

/-- Column 0 (the symmetry axis, not reached by any lightlike copy), depths `P < t + 7 ≤ 2P`. -/
private def AxisH1 (P : ℕ) : Prop := ∀ t : ℕ, 15 ≤ t → t + 7 ≤ 2 * P → P < t + 7 →
  cell 137 (t + 2) (0 : ℤ) 4 = cell 137 t (0 : ℤ) 4

/-- The state of the tip triangle `T_{2P-1}` recurs: time `3P` equals time `2P` (finite). -/
private def TipRecur (P : ℕ) : Prop := ∀ d y : ℤ, 0 ≤ d → d + y ≤ 2 * (P : ℤ) - 1 → d - y ≤ 2 * (P : ℤ) - 1 →
  cell 137 (3 * P) (((3 * P : ℕ) : ℤ) - d) y = cell 137 (2 * P) (((2 * P : ℕ) : ℤ) - d) y

/-- Transient part of the row-4 lightlike copy (finite). -/
private def EdgeTrans4 (P : ℕ) : Prop := ∀ t x : ℕ, t < 2 * P → 1 ≤ x → x ≤ t → t + 5 ≤ x + 2 * P →
  cell 137 (t + P) ((x + P : ℕ) : ℤ) 4 = cell 137 t (x : ℤ) 4

/-! ## Arithmetic helpers -/

lemma exists_pow (n : ℕ) (hn : 2 ≤ n) : ∃ k : ℕ, n ≤ 2 * 2 ^ k ∧ 2 ^ k < n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n ≤ 2
    · exact ⟨0, by simp only [pow_zero]; omega, by simp only [pow_zero]; omega⟩
    · obtain ⟨k, hk1, hk2⟩ := ih ((n + 1) / 2) (by omega) (by omega)
      refine ⟨k + 1, ?_, ?_⟩
      · rw [pow_succ]; omega
      · rw [pow_succ]; omega

lemma four_le (k : ℕ) (h : 11 ≤ 2 ^ k) : 4 ≤ k := by
  by_contra hk
  push Not at hk
  interval_cases k <;> norm_num at h

lemma even_pow (k : ℕ) (hk : 4 ≤ k) : 2 ^ k % 2 = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [pow_succ]; omega

/-! ## Part A: lightlike copies + one window per scale ⇒ row 4 quiet -/

theorem quiet_of_edge (hE : ∀ k : ℕ, 4 ≤ k → EdgeOdo4 (2 ^ k))
    (hB : ∀ k : ℕ, 4 ≤ k → BaseH1 (2 ^ k)) (hA : ∀ k : ℕ, 4 ≤ k → AxisH1 (2 ^ k)) :
    ∀ t x : ℕ, x + 15 ≤ t → cell 137 (t + 2) (x : ℤ) 4 = cell 137 t (x : ℤ) 4 := by
  intro t x hxt
  rcases Nat.eq_zero_or_pos x with hx0 | hx0
  · subst hx0
    obtain ⟨k, hk1, hk2⟩ := exists_pow (t + 7) (by omega)
    exact hA k (four_le k (by omega)) t (by omega) hk1 hk2
  obtain ⟨k, hk1, hk2⟩ := exists_pow (t - x + 7) (by omega)
  have hk4 : 4 ≤ k := four_le k (by omega)
  have E := hE k hk4
  have B := hB k hk4
  set P := 2 ^ k with hP
  set d := t - x with hd
  have shift : ∀ s : ℕ, d + 1 ≤ s →
      (cell 137 (s + P + 2) ((s + P - d : ℕ) : ℤ) 4 = cell 137 (s + P) ((s + P - d : ℕ) : ℤ) 4 ↔
       cell 137 (s + 2) ((s - d : ℕ) : ℤ) 4 = cell 137 s ((s - d : ℕ) : ℤ) 4) := by
    intro s hs
    have e1 := E (s + 2) (s - d) (by omega) (by omega)
    have e0 := E s (s - d) (by omega) (by omega)
    rw [show s + P + 2 = s + 2 + P by omega, show s + P - d = s - d + P by omega, e1, e0]
  have Qall : ∀ s : ℕ, 2 * P ≤ s →
      cell 137 (s + 2) ((s - d : ℕ) : ℤ) 4 = cell 137 s ((s - d : ℕ) : ℤ) 4 := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro hs
      by_cases h3 : s < 3 * P
      · exact B s d hs h3 (by omega) (by omega) (by omega)
      · have h := ih (s - P) (by omega) (by omega)
        rw [← shift (s - P) (by omega)] at h
        rwa [show s - P + P = s by omega] at h
  have hq := Qall (t + 2 * P) (by omega)
  rw [show t + 2 * P = t + P + P by omega] at hq
  have h1 := (shift t (by omega)).mp ((shift (t + P) (by omega)).mp hq)
  rwa [show t - d = x by omega] at h1

theorem main_edge (hE : ∀ k : ℕ, 4 ≤ k → EdgeOdo4 (2 ^ k))
    (hB : ∀ k : ℕ, 4 ≤ k → BaseH1 (2 ^ k)) (hA : ∀ k : ℕ, 4 ≤ k → AxisH1 (2 ^ k)) : RowQuiet :=
  ⟨fun t x _ h => quiet_of_edge hE hB hA t x h, fun t x _ h => quiet_of_edge hE hB hA t x h⟩

/-! ## Part B: the tip triangle is autonomous; one recurrence gives the copy for all times -/

/-- Light cone: right of the front every cell shows the vacuum phase `t % 2`. -/
theorem vac (t : ℕ) : ∀ x y : ℤ, (t : ℤ) < x → cell 137 t x y = decide (t % 2 = 1) := by
  induction t with
  | zero =>
    intro x y hx
    simp only [cell]
    have : x ≠ 0 := by omega
    simp [this]
  | succ t ih =>
    intro x y hx
    simp only [cell]
    rw [ih x y (by omega), ih (x + 1) y (by omega), ih (x - 1) y (by omega),
      ih x (y + 1) (by omega), ih x (y - 1) (by omega)]
    have hp : decide ((t + 1) % 2 = 1) = !decide (t % 2 = 1) := by
      rcases Nat.mod_two_eq_zero_or_one t with h | h
      · have h' : (t + 1) % 2 = 1 := by omega
        simp [h, h']
      · have h' : (t + 1) % 2 = 0 := by omega
        simp [h, h']
    rw [hp]
    cases decide (t % 2 = 1) <;> decide

/-- Two time slices agree on `T_K` in the comoving frame `x = t - d` (`d ± y ≤ K`). -/
private def Agree (K : ℤ) (t1 t2 : ℕ) : Prop :=
  ∀ d y : ℤ, d + y ≤ K → d - y ≤ K → cell 137 t1 ((t1 : ℤ) - d) y = cell 137 t2 ((t2 : ℤ) - d) y

theorem step_congr (t1 t2 : ℕ) (x1 x2 y1 y2 : ℤ)
    (h0 : cell 137 t1 x1 y1 = cell 137 t2 x2 y2)
    (h1 : cell 137 t1 (x1 + 1) y1 = cell 137 t2 (x2 + 1) y2)
    (h2 : cell 137 t1 (x1 - 1) y1 = cell 137 t2 (x2 - 1) y2)
    (h3 : cell 137 t1 x1 (y1 + 1) = cell 137 t2 x2 (y2 + 1))
    (h4 : cell 137 t1 x1 (y1 - 1) = cell 137 t2 x2 (y2 - 1)) :
    cell 137 (t1 + 1) x1 y1 = cell 137 (t2 + 1) x2 y2 := by
  simp only [cell]
  rw [h0, h1, h2, h3, h4]

/-- Autonomy of the tip triangle. -/
theorem agree_step (K : ℤ) (t1 t2 : ℕ) (h : Agree K t1 t2) : Agree K (t1 + 1) (t2 + 1) := by
  intro d y h1 h2
  have key : ∀ e z : ℤ, e + z ≤ K → e - z ≤ K → ∀ a b : ℤ, a = (t1 : ℤ) - e → b = (t2 : ℤ) - e →
      cell 137 t1 a z = cell 137 t2 b z := by
    intro e z he1 he2 a b ha hb
    subst ha hb
    exact h e z he1 he2
  apply step_congr
  · exact key (d - 1) y (by omega) (by omega) _ _ (by push_cast; omega) (by push_cast; omega)
  · exact key (d - 2) y (by omega) (by omega) _ _ (by push_cast; omega) (by push_cast; omega)
  · exact key d y (by omega) (by omega) _ _ (by push_cast; omega) (by push_cast; omega)
  · exact key (d - 1) (y + 1) (by omega) (by omega) _ _ (by push_cast; omega) (by push_cast; omega)
  · exact key (d - 1) (y - 1) (by omega) (by omega) _ _ (by push_cast; omega) (by push_cast; omega)

theorem agree_base (P : ℕ) (hP : P % 2 = 0) (h : TipRecur P) :
    Agree (2 * (P : ℤ) - 1) (2 * P) (3 * P) := by
  intro d y h1 h2
  by_cases hd : 0 ≤ d
  · exact (h d y hd h1 h2).symm
  · rw [vac (2 * P) (((2 * P : ℕ) : ℤ) - d) y (by omega),
      vac (3 * P) (((3 * P : ℕ) : ℤ) - d) y (by omega)]
    have : (2 * P) % 2 = (3 * P) % 2 := by omega
    rw [this]

theorem agree_all (P : ℕ) (hP : P % 2 = 0) (h : TipRecur P) :
    ∀ j : ℕ, Agree (2 * (P : ℤ) - 1) (2 * P + j) (3 * P + j) := by
  intro j
  induction j with
  | zero => exact agree_base P hP h
  | succ j ih => exact agree_step _ _ _ ih

theorem edge_of_tip (P : ℕ) (hP : P % 2 = 0) (hT : TipRecur P) (hTr : EdgeTrans4 P) :
    EdgeOdo4 P := by
  intro t x hx ht
  by_cases h2 : 2 * P ≤ t
  · have A := agree_all P hP hT (t - 2 * P) ((t : ℤ) - x) 4 (by omega)
      (by omega)
    rw [show 2 * P + (t - 2 * P) = t by omega, show 3 * P + (t - 2 * P) = t + P by omega] at A
    rw [show ((t : ℕ) : ℤ) - ((t : ℤ) - x) = (x : ℤ) by ring,
      show ((t + P : ℕ) : ℤ) - ((t : ℤ) - x) = ((x + P : ℕ) : ℤ) by push_cast; ring] at A
    exact A.symm
  · by_cases hxt : x ≤ t
    · exact hTr t x (by omega) hx hxt ht
    · rw [vac (t + P) ((x + P : ℕ) : ℤ) 4 (by omega), vac t (x : ℤ) 4 (by omega)]
      have : (t + P) % 2 = t % 2 := by omega
      rw [this]

/-- MAIN: three families of FINITE statements about the tip triangles `T_{2^(k+1)-1}`, k ≥ 4,
imply that row 4 is quiet (H1 ∧ H2). -/
theorem main_aux (hT : ∀ k : ℕ, 4 ≤ k → TipRecur (2 ^ k))
    (hTr : ∀ k : ℕ, 4 ≤ k → EdgeTrans4 (2 ^ k))
    (hB : ∀ k : ℕ, 4 ≤ k → BaseH1 (2 ^ k)) (hA : ∀ k : ℕ, 4 ≤ k → AxisH1 (2 ^ k)) : RowQuiet :=
  main_edge (fun k hk => edge_of_tip _ (even_pow k hk) (hT k hk) (hTr k hk)) hB hA

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a279144_R1_H1_R1.H1 :=
  fun h1 h2 h3 h4 => (main_aux h1 h2 h3 h4).1

end OMA.R_oeis_a279144_R1_H1_R1_H1_R4


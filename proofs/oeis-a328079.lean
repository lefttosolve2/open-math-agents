import OMAStatements.S_oeis_a328079

-- Proof of OMA.S_oeis_a328079.main (Conant gasket first differences generating function)
-- Credit: @Gavin-LingMing

namespace OMA.P_oeis_a328079

open OMA.S_oeis_a328079
open PowerSeries
open scoped PowerSeries BigOperators

/-! ### Part 1: Local wall-continuity invariants and corner bijection -/

private structure ValidGrid (s : ℕ) (g : Grid) : Prop where
  hbv : ∀ y, y < s → g.vertical 0 y = true
  hbh : ∀ x, x < s → g.horizontal x 0 = true
  inv_v : ∀ x y, x < s → 0 < y → y < s →
    g.horizontal x y = false → g.vertical x y = g.vertical x (y - 1)
  inv_h : ∀ x y, 0 < x → x < s → y < s →
    g.vertical x y = false → g.horizontal x y = g.horizontal (x - 1) y

private lemma penDown_eq_pred {wall : ℕ → Bool} {j : ℕ} (hj : 0 < j) (hw : wall j = false) :
    penDown wall j = penDown wall (j - 1) := by
  unfold penDown
  congr 1
  have hsub : Finset.Icc 1 j = insert j (Finset.Icc 1 (j - 1)) := by
    ext t
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsub, Finset.filter_insert]
  simp [hw]

private lemma valid_boundary (s : ℕ) : ValidGrid s (boundary s) where
  hbv y hy := by simp [boundary, hy]
  hbh x hx := by simp [boundary, hx]
  inv_v x y _ hy hy' _ := by
    have : y - 1 < s := by omega
    simp [boundary, hy', this]
  inv_h x y hx hx' _ _ := by
    have : x - 1 < s := by omega
    simp [boundary, hx', this]

private lemma valid_weave (s d : ℕ) (upright : Bool) {g : Grid} (hg : ValidGrid s g) :
    ValidGrid s (weave s d upright g) := by
  cases upright with
  | true =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro y hy
      simp [weave, hg.hbv y hy]
    · intro x hx
      simp [weave, hg.hbh x hx]
    · intro x y hx hy hy' hh
      simp only [weave, ite_true] at hh ⊢
      have hy1 : y - 1 < s := by omega
      rw [hg.inv_v x y hx hy hy' hh, penDown_eq_pred hy hh]
      simp [hy', hy1]
    · intro x y hx hx' hy hv
      simp only [weave, ite_true, Bool.or_eq_false_iff] at hv ⊢
      exact hg.inv_h x y hx hx' hy hv.1
  | false =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro y hy
      simp [weave, hg.hbv y hy]
    · intro x hx
      simp [weave, hg.hbh x hx]
    · intro x y hx hy hy' hh
      simp only [weave, Bool.false_eq_true, ite_false, Bool.or_eq_false_iff] at hh ⊢
      exact hg.inv_v x y hx hy hy' hh.1
    · intro x y hx hx' hy hv
      simp only [weave, Bool.false_eq_true, ite_false] at hv ⊢
      have hx1 : x - 1 < s := by omega
      rw [hg.inv_h x y hx hx' hy hv, penDown_eq_pred hx hv]
      simp [hx', hx1]

private lemma valid_passes (s n : ℕ) : ValidGrid s (passes s n) := by
  induction n with
  | zero => exact valid_boundary s
  | succ k ih => exact valid_weave s _ _ ih

private def walkLeft (g : Grid) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | x + 1, y => if g.vertical (x + 1) y then x + 1 else walkLeft g x y

private def walkDown (g : Grid) (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | y + 1 => if g.horizontal x (y + 1) then y + 1 else walkDown g x y

private lemma walkLeft_le (g : Grid) (x y : ℕ) : walkLeft g x y ≤ x := by
  induction x with
  | zero => simp [walkLeft]
  | succ x ih =>
    unfold walkLeft
    split <;> omega

private lemma walkDown_le (g : Grid) (x y : ℕ) : walkDown g x y ≤ y := by
  induction y with
  | zero => simp [walkDown]
  | succ y ih =>
    unfold walkDown
    split <;> omega

private lemma walkLeft_vert {s : ℕ} {g : Grid} (hg : ValidGrid s g) {x y : ℕ} (hy : y < s) :
    g.vertical (walkLeft g x y) y = true := by
  induction x with
  | zero => exact hg.hbv y hy
  | succ x ih =>
    unfold walkLeft
    split
    · assumption
    · exact ih

private lemma walkDown_horz {s : ℕ} {g : Grid} (hg : ValidGrid s g) {x y : ℕ} (hx : x < s) :
    g.horizontal x (walkDown g x y) = true := by
  induction y with
  | zero => exact hg.hbh x hx
  | succ y ih =>
    unfold walkDown
    split
    · assumption
    · exact ih

private lemma walkLeft_false_between (g : Grid) (x y t : ℕ)
    (ht1 : walkLeft g x y < t) (ht2 : t ≤ x) : g.vertical t y = false := by
  induction x with
  | zero => omega
  | succ x ih =>
    unfold walkLeft at ht1
    split at ht1
    · omega
    · next hv =>
      rcases eq_or_lt_of_le ht2 with rfl | hlt
      · exact Bool.eq_false_iff.mpr hv
      · exact ih ht1 (by omega)

private lemma walkDown_false_between (g : Grid) (x y t : ℕ)
    (ht1 : walkDown g x y < t) (ht2 : t ≤ y) : g.horizontal x t = false := by
  induction y with
  | zero => omega
  | succ y ih =>
    unfold walkDown at ht1
    split at ht1
    · omega
    · next hh =>
      rcases eq_or_lt_of_le ht2 with rfl | hlt
      · exact Bool.eq_false_iff.mpr hh
      · exact ih ht1 (by omega)

private lemma walkLeft_eq_self {g : Grid} {x y : ℕ}
    (hv : g.vertical x y = true) : walkLeft g x y = x := by
  cases x with
  | zero => rfl
  | succ x => simp [walkLeft, hv]

private lemma walkDown_eq_self {g : Grid} {x y : ℕ}
    (hh : g.horizontal x y = true) : walkDown g x y = y := by
  cases y with
  | zero => rfl
  | succ y => simp [walkDown, hh]

private lemma horz_false_left {s : ℕ} {g : Grid} (hg : ValidGrid s g) {x y : ℕ}
    (hx : x < s) (hy : y + 1 < s) (hh : g.horizontal x (y + 1) = false) :
    ∀ t, walkLeft g x y ≤ t → t ≤ x → g.horizontal t (y + 1) = false := by
  intro t ht1 ht2
  obtain ⟨k, hk⟩ : ∃ k, t + k = x := ⟨x - t, by omega⟩
  induction k generalizing t with
  | zero =>
    have : t = x := by omega
    subst this
    exact hh
  | succ k ih =>
    have htk : t + 1 ≤ x := by omega
    have h1 : g.horizontal (t + 1) (y + 1) = false := ih (t + 1) (by omega) htk (by omega)
    have hv_y : g.vertical (t + 1) y = false := walkLeft_false_between g x y (t + 1) (by omega) htk
    have hv_y1 : g.vertical (t + 1) (y + 1) = false := by
      have := hg.inv_v (t + 1) (y + 1) (by omega) (by omega) hy h1
      simpa [hv_y] using this
    have := hg.inv_h (t + 1) (y + 1) (by omega) (by omega) hy hv_y1
    simpa [h1] using this.symm

private lemma walkLeft_vert_step {s : ℕ} {g : Grid} (hg : ValidGrid s g) {x y : ℕ}
    (hx : x < s) (hy : y + 1 < s) (hh : g.horizontal x (y + 1) = false) :
    walkLeft g x (y + 1) = walkLeft g x y := by
  have hall := horz_false_left hg hx hy hh
  have hv_eq : ∀ t, walkLeft g x y ≤ t → t ≤ x → g.vertical t (y + 1) = g.vertical t y := by
    intro t ht1 ht2
    exact hg.inv_v t (y + 1) (by omega) (by omega) hy (hall t ht1 ht2)
  have hgen : ∀ z, walkLeft g x y ≤ z → z ≤ x → walkLeft g z (y + 1) = walkLeft g x y := by
    intro z hz1 hz2
    obtain ⟨k, hk⟩ : ∃ k, walkLeft g x y + k = z := ⟨z - walkLeft g x y, by omega⟩
    induction k generalizing z with
    | zero =>
      have hzeq : z = walkLeft g x y := by omega
      subst hzeq
      have hvt : g.vertical (walkLeft g x y) (y + 1) = true := by
        rw [hv_eq _ le_rfl (walkLeft_le g x y)]
        exact walkLeft_vert hg (by omega)
      exact walkLeft_eq_self hvt
    | succ k ih =>
      have hzpos : 0 < z := by omega
      cases z with
      | zero => omega
      | succ z =>
        have hvf : g.vertical (z + 1) (y + 1) = false := by
          rw [hv_eq (z + 1) (by omega) hz2]
          exact walkLeft_false_between g x y (z + 1) (by omega) hz2
        simp only [walkLeft, hvf, Bool.false_eq_true, ite_false]
        exact ih z (by omega) (by omega) (by omega)
  exact hgen x (walkLeft_le g x y) le_rfl

private def cellGraph (s : ℕ) (g : Grid) : SimpleGraph (Fin s × Fin s) :=
  SimpleGraph.fromRel fun u v =>
    ((v.1 : ℕ) = (u.1 : ℕ) + 1 ∧ v.2 = u.2 ∧ g.vertical v.1 v.2 = false) ∨
    ((v.2 : ℕ) = (u.2 : ℕ) + 1 ∧ v.1 = u.1 ∧ g.horizontal v.1 v.2 = false)

private lemma cells_eq_cellGraph (n : ℕ) : cells n = cellGraph (side n) (grid n) := rfl

private def rootFn {s : ℕ} (g : Grid) (u : Fin s × Fin s) : Fin s × Fin s :=
  let x0 := walkLeft g u.1 u.2
  let y0 := walkDown g x0 u.2
  (⟨x0, lt_of_le_of_lt (walkLeft_le g u.1 u.2) u.1.isLt⟩,
   ⟨y0, lt_of_le_of_lt (walkDown_le g x0 u.2) u.2.isLt⟩)

private lemma rootFn_is_corner {s : ℕ} {g : Grid} (hg : ValidGrid s g) (u : Fin s × Fin s) :
    g.vertical (rootFn g u).1 (rootFn g u).2 = true ∧
    g.horizontal (rootFn g u).1 (rootFn g u).2 = true := by
  dsimp only [rootFn]
  set x0 := walkLeft g u.1 u.2
  set y0 := walkDown g x0 u.2
  have hx0 : x0 < s := lt_of_le_of_lt (walkLeft_le g u.1 u.2) u.1.isLt
  have hh0 : g.horizontal x0 y0 = true := walkDown_horz hg hx0
  have hv_same : ∀ y, y0 ≤ y → y ≤ u.2 → g.vertical x0 y = g.vertical x0 y0 := by
    intro y hy1 hy2
    obtain ⟨k, hk⟩ : ∃ k, y0 + k = y := ⟨y - y0, by omega⟩
    induction k generalizing y with
    | zero =>
      have : y = y0 := by omega
      subst this; rfl
    | succ k ih =>
      have hhf : g.horizontal x0 y = false :=
        walkDown_false_between g x0 u.2 y (by omega) hy2
      have hstep := hg.inv_v x0 y hx0 (by omega) (by omega) hhf
      rw [hstep]
      exact ih (y - 1) (by omega) (by omega) (by omega)
  have hvy : g.vertical x0 u.2 = true := walkLeft_vert hg u.2.isLt
  have hv0 : g.vertical x0 y0 = true := by
    rw [← hv_same u.2 (walkDown_le g x0 u.2) le_rfl]
    exact hvy
  exact ⟨hv0, hh0⟩

private lemma rootFn_adj_eq {s : ℕ} {g : Grid} (hg : ValidGrid s g)
    {u v : Fin s × Fin s} (h : (cellGraph s g).Adj u v) : rootFn g u = rootFn g v := by
  have hdir : ∀ {a b : Fin s × Fin s},
      (((b.1 : ℕ) = (a.1 : ℕ) + 1 ∧ b.2 = a.2 ∧ g.vertical b.1 b.2 = false) ∨
       ((b.2 : ℕ) = (a.2 : ℕ) + 1 ∧ b.1 = a.1 ∧ g.horizontal b.1 b.2 = false)) →
      rootFn g a = rootFn g b := by
    rintro a b (⟨h1, h2, hv⟩ | ⟨h1, h2, hh⟩)
    · ext
      · change walkLeft g a.1 a.2 = walkLeft g b.1 b.2
        rw [h1, h2]
        simp only [walkLeft]
        rw [← h1, ← h2, hv]
        simp
      · change walkDown g (walkLeft g a.1 a.2) a.2 = walkDown g (walkLeft g b.1 b.2) b.2
        have hwl : walkLeft g b.1 b.2 = walkLeft g a.1 a.2 := by
          rw [h1, h2]
          simp only [walkLeft]
          rw [← h1, ← h2, hv]
          simp
        rw [hwl, h2]
    · have hwl : walkLeft g b.1 b.2 = walkLeft g a.1 a.2 := by
        rw [h2, h1]
        exact walkLeft_vert_step hg a.1.isLt (h1 ▸ b.2.isLt) (by simpa [h1, h2] using hh)
      have hh0 : g.horizontal (walkLeft g a.1 a.2) (a.2 + 1) = false :=
        horz_false_left hg a.1.isLt (h1 ▸ b.2.isLt) (by simpa [h1, h2] using hh)
          (walkLeft g a.1 a.2) le_rfl (walkLeft_le g a.1 a.2)
      ext
      · exact hwl.symm
      · change walkDown g (walkLeft g a.1 a.2) a.2 = walkDown g (walkLeft g b.1 b.2) b.2
        rw [hwl, h1]
        simp [walkDown, hh0]
  rcases h with ⟨_, hab | hba⟩
  · exact hdir hab
  · exact (hdir hba).symm

private lemma rootFn_reachable {s : ℕ} {g : Grid} (u : Fin s × Fin s) :
    (cellGraph s g).Reachable (rootFn g u) u := by
  let x0 := walkLeft g u.1 u.2
  let y0 := walkDown g x0 u.2
  have hx0 : x0 < s := lt_of_le_of_lt (walkLeft_le g u.1 u.2) u.1.isLt
  have hy0 : y0 < s := lt_of_le_of_lt (walkDown_le g x0 u.2) u.2.isLt
  let mid : Fin s × Fin s := (⟨x0, hx0⟩, u.2)
  have h1 : (cellGraph s g).Reachable (rootFn g u) mid := by
    have hwalk : ∀ y, y0 ≤ y → (hy : y < s) → y ≤ u.2 →
        (cellGraph s g).Reachable (rootFn g u) (⟨x0, hx0⟩, ⟨y, hy⟩) := by
      intro y hy1 hy hy2
      obtain ⟨k, hk⟩ : ∃ k, y0 + k = y := ⟨y - y0, by omega⟩
      induction k generalizing y with
      | zero =>
        have hyeq : y = y0 := by omega
        subst hyeq
        exact SimpleGraph.Reachable.refl _
      | succ k ih =>
        have hy_prev : y - 1 < s := by omega
        have hprev := ih (y - 1) (by omega) hy_prev (by omega) (by omega)
        have hhf : g.horizontal x0 y = false :=
          walkDown_false_between g x0 u.2 y (by omega) hy2
        have hadj : (cellGraph s g).Adj (⟨x0, hx0⟩, ⟨y - 1, hy_prev⟩) (⟨x0, hx0⟩, ⟨y, hy⟩) := by
          refine ⟨?_, Or.inl (Or.inr ⟨by dsimp; omega, rfl, hhf⟩)⟩
          intro heq
          have := congrArg (fun p : Fin s × Fin s => (p.2 : ℕ)) heq
          dsimp at this
          omega
        exact hprev.trans hadj.reachable
    exact hwalk u.2 (walkDown_le g x0 u.2) u.2.isLt le_rfl
  have h2 : (cellGraph s g).Reachable mid u := by
    have hwalk : ∀ x, x0 ≤ x → (hx : x < s) → x ≤ u.1 →
        (cellGraph s g).Reachable mid (⟨x, hx⟩, u.2) := by
      intro x hx1 hx hx2
      obtain ⟨k, hk⟩ : ∃ k, x0 + k = x := ⟨x - x0, by omega⟩
      induction k generalizing x with
      | zero =>
        have hxeq : x = x0 := by omega
        subst hxeq
        exact SimpleGraph.Reachable.refl _
      | succ k ih =>
        have hx_prev : x - 1 < s := by omega
        have hprev := ih (x - 1) (by omega) hx_prev (by omega) (by omega)
        have hvf : g.vertical x u.2 = false :=
          walkLeft_false_between g u.1 u.2 x (by omega) hx2
        have hadj : (cellGraph s g).Adj (⟨x - 1, hx_prev⟩, u.2) (⟨x, hx⟩, u.2) := by
          refine ⟨?_, Or.inl (Or.inl ⟨by dsimp; omega, rfl, hvf⟩)⟩
          intro heq
          have := congrArg (fun p : Fin s × Fin s => (p.1 : ℕ)) heq
          dsimp at this
          omega
        exact hprev.trans hadj.reachable
    exact hwalk u.1 (walkLeft_le g u.1 u.2) u.1.isLt le_rfl
  exact h1.trans h2

private def corners (s : ℕ) (g : Grid) : ℕ :=
  ((Finset.univ : Finset (Fin s × Fin s)).filter
    (fun u => g.vertical u.1 u.2 = true ∧ g.horizontal u.1 u.2 = true)).card

private lemma card_cc_eq_corners {s : ℕ} {g : Grid} (hg : ValidGrid s g) :
    Nat.card (cellGraph s g).ConnectedComponent = corners s g := by
  let Corner := {u : Fin s × Fin s // g.vertical u.1 u.2 = true ∧ g.horizontal u.1 u.2 = true}
  have hreach : ∀ {u v : Fin s × Fin s}, (cellGraph s g).Reachable u v → rootFn g u = rootFn g v := by
    intro u v h
    obtain ⟨w⟩ := h
    induction w with
    | nil => rfl
    | cons hadj _ ih => exact (rootFn_adj_eq hg hadj).trans ih
  let toCorner : (cellGraph s g).ConnectedComponent → Corner :=
    Quot.lift (fun u => ⟨rootFn g u, rootFn_is_corner hg u⟩)
      (fun _ _ h => Subtype.ext (hreach h))
  let ofCorner : Corner → (cellGraph s g).ConnectedComponent :=
    fun c => (cellGraph s g).connectedComponentMk c.1
  have e : (cellGraph s g).ConnectedComponent ≃ Corner :=
    { toFun := toCorner
      invFun := ofCorner
      left_inv := fun cc => Quot.inductionOn cc fun u => by
        change (cellGraph s g).connectedComponentMk (rootFn g u) =
          (cellGraph s g).connectedComponentMk u
        exact SimpleGraph.ConnectedComponent.eq.mpr (rootFn_reachable u)
      right_inv := fun ⟨u, hv, hh⟩ => by
        apply Subtype.ext
        change rootFn g u = u
        ext
        · exact walkLeft_eq_self hv
        · change walkDown g (walkLeft g u.1 u.2) u.2 = u.2
          rw [walkLeft_eq_self hv]
          exact walkDown_eq_self hh }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

private lemma a_eq_corners (n : ℕ) : a n = corners (side n) (grid n) := by
  unfold a
  rw [cells_eq_cellGraph]
  exact card_cc_eq_corners (valid_passes (side n) n)

/-! ### Part 2: Binary matrices M, P, Q and exact recurrence -/

private def R (k : ℕ) : ℕ := 2 ^ (k / 2)
private def C (k : ℕ) : ℕ := 2 ^ ((k + 1) / 2)

private lemma R_zero : R 0 = 1 := rfl
private lemma C_zero : C 0 = 1 := rfl
private lemma R_one : R 1 = 1 := rfl
private lemma C_one : C 1 = 2 := rfl
private lemma R_succ (k : ℕ) : R (k + 1) = C k := by
  unfold R C; rfl
private lemma C_succ (k : ℕ) : C (k + 1) = 2 * R k := by
  unfold R C
  have h : (k + 1 + 1) / 2 = k / 2 + 1 := by omega
  rw [h, pow_succ']
private lemma R_add_two (k : ℕ) : R (k + 2) = 2 * R k := by
  rw [R_succ, C_succ]
private lemma C_add_two (k : ℕ) : C (k + 2) = 2 * C k := by
  rw [C_succ, R_succ]

private def xorRange (g : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n + 1 => xor (xorRange g n) (g n)

private lemma xorRange_congr {g h : ℕ → Bool} {n : ℕ} (hgh : ∀ t < n, g t = h t) :
    xorRange g n = xorRange h n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [xorRange]
    rw [ih (fun t ht => hgh t (by omega)), hgh n (by omega)]

private lemma xorRange_xor (g h : ℕ → Bool) (n : ℕ) :
    xorRange (fun t => xor (g t) (h t)) n = xor (xorRange g n) (xorRange h n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [xorRange, ih]
    cases xorRange g n <;> cases xorRange h n <;> cases g n <;> cases h n <;> rfl

private lemma xorRange_const_false (n : ℕ) : xorRange (fun _ => false) n = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [xorRange, ih]

private lemma xorRange_two_mul (g : ℕ → Bool) (n : ℕ) :
    xorRange g (2 * n) = xorRange (fun t => xor (g (2 * t)) (g (2 * t + 1))) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
    simp only [xorRange, ih, Bool.xor_assoc]

private lemma xorRange_swap (f : ℕ → ℕ → Bool) (m n : ℕ) :
    xorRange (fun i => xorRange (fun j => f i j) n) m =
    xorRange (fun j => xorRange (fun i => f i j) m) n := by
  induction m with
  | zero => simp [xorRange, xorRange_const_false]
  | succ m ih =>
    simp only [xorRange, ih, xorRange_xor]

private lemma xorRange_div_two (g : ℕ → Bool) (n : ℕ) :
    xorRange (fun t => g (t / 2)) (2 * n) = false := by
  rw [xorRange_two_mul]
  have : ∀ t < n, xor (g (2 * t / 2)) (g ((2 * t + 1) / 2)) = false := by
    intro t _
    have h1 : 2 * t / 2 = t := by omega
    have h2 : (2 * t + 1) / 2 = t := by omega
    rw [h1, h2, Bool.xor_self]
  rw [xorRange_congr this, xorRange_const_false]

private lemma xorRange_decide_eq (a n : ℕ) :
    xorRange (fun t => decide (t = a)) n = decide (a < n) := by
  induction n with
  | zero => simp [xorRange]
  | succ n ih =>
    simp only [xorRange, ih]
    by_cases h1 : a < n
    · have h2 : n ≠ a := by omega
      have h3 : a < n + 1 := by omega
      simp [h1, h2, h3]
    · by_cases h2 : n = a
      · subst h2
        simp
      · have h3 : ¬ a < n + 1 := by omega
        simp [h1, h2, h3]

private lemma xorRange_eq_card_mod_two (g : ℕ → Bool) (n : ℕ) :
    xorRange g n = decide (((Finset.range n).filter (fun t => g t = true)).card % 2 = 1) := by
  induction n with
  | zero => simp [xorRange]
  | succ n ih =>
    simp only [xorRange, ih, Finset.range_add_one, Finset.filter_insert]
    have hnot : n ∉ (Finset.range n).filter (fun t => g t = true) := by simp
    cases h : g n
    · simp
    · simp only [ite_true, Finset.card_insert_of_notMem hnot]
      rcases Nat.mod_two_eq_zero_or_one ((Finset.range n).filter (fun t => g t = true)).card with hm | hm
      · have : (((Finset.range n).filter (fun t => g t = true)).card + 1) % 2 = 1 := by omega
        simp [hm, this]
      · have : (((Finset.range n).filter (fun t => g t = true)).card + 1) % 2 = 0 := by omega
        simp [hm, this]

private lemma penDown_eq_not_xorRange (wall : ℕ → Bool) (j : ℕ) :
    penDown wall j = !(xorRange (fun t => wall (t + 1)) j) := by
  rw [xorRange_eq_card_mod_two]
  unfold penDown
  have hcard : ((Finset.Icc 1 j).filter (fun t => wall t = true)).card =
      ((Finset.range j).filter (fun t => wall (t + 1) = true)).card := by
    refine Finset.card_bij (fun t _ => t - 1) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at ht ⊢
      refine ⟨by omega, ?_⟩
      have : t - 1 + 1 = t := by omega
      rw [this]
      exact ht.2
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_Icc] at ha hb
      omega
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hb ⊢
      exact ⟨b + 1, ⟨⟨by omega, by omega⟩, hb.2⟩, by omega⟩
  rw [hcard]
  rcases Nat.mod_two_eq_zero_or_one ((Finset.range j).filter (fun t => wall (t + 1) = true)).card with hm | hm <;>
    simp [hm]

private def M : ℕ → ℕ → ℕ → Bool
  | 0, i, _ => decide (i = 0)
  | 1, _, j => decide (j = 0)
  | k + 2, i, j => xor (M k (i / 2) (j / 2)) (xorRange (fun t => M (k + 1) t i) (j / 2 + j % 2))

private def P (k r c : ℕ) : Bool := xorRange (fun t => M k t c) r
private def Q (k r c : ℕ) : Bool := xorRange (fun a => P k r a) c

private lemma M_add_two_even (k i j : ℕ) :
    M (k + 2) i (2 * j) = xor (M k (i / 2) j) (P (k + 1) j i) := by
  simp only [M, P]
  have h1 : 2 * j / 2 = j := by omega
  have h2 : 2 * j % 2 = 0 := by omega
  rw [h1, h2, add_zero]

private lemma M_add_two_odd (k i j : ℕ) :
    M (k + 2) i (2 * j + 1) = xor (M k (i / 2) j) (P (k + 1) (j + 1) i) := by
  simp only [M, P]
  have h1 : (2 * j + 1) / 2 = j := by omega
  have h2 : (2 * j + 1) % 2 = 1 := by omega
  rw [h1, h2]

private lemma M_succ_pair_xor (k i j : ℕ) :
    xor (M (k + 1) i (2 * j)) (M (k + 1) i (2 * j + 1)) = M k j i := by
  cases k with
  | zero =>
    cases j with
    | zero => simp [M]
    | succ j =>
      simp only [M]
      have h1 : 2 * (j + 1) ≠ 0 := by omega
      simp [h1]
  | succ k =>
    rw [M_add_two_even, M_add_two_odd]
    simp only [P, xorRange]
    cases M k (i / 2) j <;> cases xorRange (fun t => M (k + 1) t i) j <;> cases M (k + 1) j i <;> rfl

/-! ### Part 2b: Scale invariance and grid-to-matrix bridge -/

private lemma passes_succ (s k : ℕ) :
    passes s (k + 1) = weave s (s / 2 ^ (k / 2 + 1)) (decide (k % 2 = 0)) (passes s k) := rfl

private lemma xorRange_double {f g : ℕ → Bool}
    (heven : ∀ t, f (2 * t) = g t) (hodd : ∀ t, f (2 * t + 1) = false) (j : ℕ) :
    xorRange (fun t => f (t + 1)) j = xorRange (fun u => g (u + 1)) (j / 2) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [xorRange, ih]
    rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h1 : (k + k + 1) / 2 = k := by omega
      have h2 : (k + k) / 2 = k := by omega
      have hf : f (k + k + 1) = false := by
        rw [show k + k + 1 = 2 * k + 1 by omega]
        exact hodd k
      rw [h1, h2, hf, Bool.xor_false]
    · have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      have h2 : (2 * k + 1) / 2 = k := by omega
      have hf : f (2 * k + 1 + 1) = g (k + 1) := by
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
        exact heven (k + 1)
      rw [h1, h2, hf]
      rfl

private lemma penDown_double {f g : ℕ → Bool}
    (heven : ∀ t, f (2 * t) = g t) (hodd : ∀ t, f (2 * t + 1) = false) (j : ℕ) :
    penDown f j = penDown g (j / 2) := by
  rw [penDown_eq_not_xorRange, penDown_eq_not_xorRange, xorRange_double heven hodd]

private lemma passes_double (n s : ℕ) (hdiv : 2 ^ ((n + 1) / 2) ∣ s) :
    (∀ x y, (passes (2 * s) n).vertical (2 * x) y = (passes s n).vertical x (y / 2)) ∧
    (∀ x y, (passes (2 * s) n).vertical (2 * x + 1) y = false) ∧
    (∀ x y, (passes (2 * s) n).horizontal x (2 * y) = (passes s n).horizontal (x / 2) y) ∧
    (∀ x y, (passes (2 * s) n).horizontal x (2 * y + 1) = false) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y
      simp only [passes, boundary, decide_eq_decide]
      omega
    · intro x y
      simp only [passes, boundary, decide_eq_false_iff_not]
      omega
    · intro x y
      simp only [passes, boundary, decide_eq_decide]
      omega
    · intro x y
      simp only [passes, boundary, decide_eq_false_iff_not]
      omega
  | succ k ih =>
    have hpow_le : (k + 1) / 2 ≤ (k + 2) / 2 := by omega
    have hdiv_prev : 2 ^ ((k + 1) / 2) ∣ s := dvd_trans (Nat.pow_dvd_pow 2 hpow_le) hdiv
    obtain ⟨hv_e, hv_o, hh_e, hh_o⟩ := ih hdiv_prev
    have hdiv_step : 2 ^ (k / 2 + 1) ∣ s := by
      have : k / 2 + 1 = (k + 2) / 2 := by omega
      rwa [this]
    have hd : (2 * s) / 2 ^ (k / 2 + 1) = 2 * (s / 2 ^ (k / 2 + 1)) := by
      obtain ⟨q, hq⟩ := hdiv_step
      have hp : 0 < 2 ^ (k / 2 + 1) := by positivity
      rw [hq, show 2 * (2 ^ (k / 2 + 1) * q) = 2 ^ (k / 2 + 1) * (2 * q) by ring]
      rw [Nat.mul_div_cancel_left _ hp, Nat.mul_div_cancel_left _ hp]
    set d := s / 2 ^ (k / 2 + 1)
    by_cases hpar : k % 2 = 0
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro x y
        rw [passes_succ, passes_succ]
        simp only [weave, hpar, decide_true, ite_true, hd]
        rw [hv_e x y]
        have hint : decide (0 < 2 * x ∧ 2 * x < 2 * s ∧ (2 * x) % (2 * (2 * d)) = 2 * d) =
            decide (0 < x ∧ x < s ∧ x % (2 * d) = d) := by
          rw [decide_eq_decide]
          have hmod : (2 * x) % (2 * (2 * d)) = 2 * (x % (2 * d)) := Nat.mul_mod_mul_left 2 x (2 * d)
          omega
        have hlt : decide (y < 2 * s) = decide (y / 2 < s) := by
          rw [decide_eq_decide]; omega
        have hpen : penDown (fun j => (passes (2 * s) k).horizontal (2 * x) j) y =
            penDown (fun j => (passes s k).horizontal x j) (y / 2) :=
          penDown_double
            (fun t => by simpa [show 2 * x / 2 = x by omega] using hh_e (2 * x) t)
            (fun t => hh_o (2 * x) t) y
        rw [hint, hlt, hpen]
      · intro x y
        rw [passes_succ]
        simp only [weave, hpar, decide_true, ite_true, hd]
        rw [hv_o x y]
        have hmod : ¬ ((2 * x + 1) % (2 * (2 * d)) = 2 * d) := by
          intro heq
          have h1 : ((2 * x + 1) % (2 * (2 * d))) % 2 = (2 * d) % 2 := congrArg (· % 2) heq
          have h2 : (2 * x + 1) % (2 * (2 * d)) % 2 = (2 * x + 1) % 2 :=
            Nat.mod_mod_of_dvd _ (dvd_mul_right 2 (2 * d))
          omega
        simp [hmod]
      · intro x y
        rw [passes_succ, passes_succ]
        simp only [weave, hpar, decide_true, ite_true]
        exact hh_e x y
      · intro x y
        rw [passes_succ]
        simp only [weave, hpar, decide_true, ite_true]
        exact hh_o x y
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro x y
        rw [passes_succ, passes_succ]
        simp only [weave, hpar, decide_false, Bool.false_eq_true, ite_false]
        exact hv_e x y
      · intro x y
        rw [passes_succ]
        simp only [weave, hpar, decide_false, Bool.false_eq_true, ite_false]
        exact hv_o x y
      · intro x y
        rw [passes_succ, passes_succ]
        simp only [weave, hpar, decide_false, Bool.false_eq_true, ite_false, hd]
        rw [hh_e x y]
        have hint : decide (0 < 2 * y ∧ 2 * y < 2 * s ∧ (2 * y) % (2 * (2 * d)) = 2 * d) =
            decide (0 < y ∧ y < s ∧ y % (2 * d) = d) := by
          rw [decide_eq_decide]
          have hmod : (2 * y) % (2 * (2 * d)) = 2 * (y % (2 * d)) := Nat.mul_mod_mul_left 2 y (2 * d)
          omega
        have hlt : decide (x < 2 * s) = decide (x / 2 < s) := by
          rw [decide_eq_decide]; omega
        have hpen : penDown (fun i => (passes (2 * s) k).vertical i (2 * y)) x =
            penDown (fun i => (passes s k).vertical i y) (x / 2) :=
          penDown_double
            (fun t => by simpa [show 2 * y / 2 = y by omega] using hv_e t (2 * y))
            (fun t => hv_o t (2 * y)) x
        rw [hint, hlt, hpen]
      · intro x y
        rw [passes_succ]
        simp only [weave, hpar, decide_false, Bool.false_eq_true, ite_false, hd]
        rw [hh_o x y]
        have hmod : ¬ ((2 * y + 1) % (2 * (2 * d)) = 2 * d) := by
          intro heq
          have h1 : ((2 * y + 1) % (2 * (2 * d))) % 2 = (2 * d) % 2 := congrArg (· % 2) heq
          have h2 : (2 * y + 1) % (2 * (2 * d)) % 2 = (2 * y + 1) % 2 :=
            Nat.mod_mod_of_dvd _ (dvd_mul_right 2 (2 * d))
          omega
        simp [hmod]

private lemma corners_double (n s : ℕ) (hdiv : 2 ^ ((n + 1) / 2) ∣ s) :
    corners (2 * s) (passes (2 * s) n) = corners s (passes s n) := by
  obtain ⟨hv_e, hv_o, hh_e, hh_o⟩ := passes_double n s hdiv
  unfold corners
  symm
  refine Finset.card_bij (fun u _ => (⟨2 * u.1, by omega⟩, ⟨2 * u.2, by omega⟩)) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    refine ⟨?_, ?_⟩
    · rw [hv_e u.1 (2 * u.2), show 2 * (u.2 : ℕ) / 2 = u.2 by omega]
      exact hu.1
    · rw [hh_e (2 * u.1) u.2, show 2 * (u.1 : ℕ) / 2 = u.1 by omega]
      exact hu.2
  · intro a _ b _ hab
    simp only [Prod.mk.injEq, Fin.mk.injEq] at hab
    ext <;> omega
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have hx_even : (v.1 : ℕ) % 2 = 0 := by
      by_contra hodd
      have h1 : (v.1 : ℕ) = 2 * ((v.1 : ℕ) / 2) + 1 := by omega
      have hfalse := hv_o ((v.1 : ℕ) / 2) v.2
      rw [← h1, hv.1] at hfalse
      exact Bool.noConfusion hfalse
    have hy_even : (v.2 : ℕ) % 2 = 0 := by
      by_contra hodd
      have h1 : (v.2 : ℕ) = 2 * ((v.2 : ℕ) / 2) + 1 := by omega
      have hfalse := hh_o v.1 ((v.2 : ℕ) / 2)
      rw [← h1, hv.2] at hfalse
      exact Bool.noConfusion hfalse
    refine ⟨(⟨(v.1 : ℕ) / 2, by omega⟩, ⟨(v.2 : ℕ) / 2, by omega⟩), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : 2 * ((v.1 : ℕ) / 2) = v.1 := by omega
      have h2 : 2 * ((v.2 : ℕ) / 2) = v.2 := by omega
      refine ⟨?_, ?_⟩
      · have := hv_e ((v.1 : ℕ) / 2) v.2
        rw [h1, hv.1] at this
        exact this.symm
      · have := hh_e v.1 ((v.2 : ℕ) / 2)
        rw [h2, hv.2] at this
        exact this.symm
    · ext <;> dsimp <;> omega

private lemma a_eq_corners_next (n : ℕ) :
    a n = corners (side (n + 1)) (passes (side (n + 1)) n) := by
  rw [a_eq_corners]
  unfold grid
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have hs : side (n + 1) = 2 * side n := by
      unfold side
      have : (n + 1 + 1) / 2 = (n + 1) / 2 + 1 := by omega
      rw [this, pow_succ']
    rw [hs]
    exact (corners_double n (side n) dvd_rfl).symm
  · have hs : side (n + 1) = side n := by
      unfold side
      have : (n + 1 + 1) / 2 = (n + 1) / 2 := by omega
      rw [this]
    rw [hs]

private lemma xorRange_odd_mult (d : ℕ) (hd : 0 < d) (f g : ℕ → Bool) (s y : ℕ) (hy : y < s)
    (hf : ∀ t, 1 ≤ t → t < s → f t = if t % (2 * d) = d then g (t / (2 * d)) else false) :
    xorRange (fun t => f (t + 1)) y = xorRange g ((y / d) / 2 + (y / d) % 2) := by
  induction y with
  | zero => simp [xorRange]
  | succ y ih =>
    simp only [xorRange, ih (by omega)]
    rw [hf (y + 1) (by omega) hy]
    by_cases hmod : (y + 1) % (2 * d) = d
    · simp only [hmod, ite_true]
      have hdm : 2 * d * ((y + 1) / (2 * d)) + (y + 1) % (2 * d) = y + 1 :=
        Nat.div_add_mod (y + 1) (2 * d)
      rw [hmod] at hdm
      set u := (y + 1) / (2 * d)
      have hy_eq : y = d * (2 * u) + (d - 1) := by
        have : 2 * d * u = d * (2 * u) := by ring
        omega
      have hy1_eq : y + 1 = d * (2 * u + 1) := by
        have : 2 * d * u + d = d * (2 * u + 1) := by ring
        omega
      have hy_div : y / d = 2 * u := by
        rw [hy_eq, Nat.mul_add_div hd, Nat.div_eq_of_lt (by omega), add_zero]
      have hy1_div : (y + 1) / d = 2 * u + 1 := by
        rw [hy1_eq, Nat.mul_div_cancel_left _ hd]
      rw [hy_div, hy1_div]
      have h1 : 2 * u / 2 + 2 * u % 2 = u := by omega
      have h2 : (2 * u + 1) / 2 + (2 * u + 1) % 2 = u + 1 := by omega
      rw [h1, h2]
      rfl
    · simp only [hmod, ite_false, Bool.xor_false]
      congr 1
      by_cases hdiv : d ∣ y + 1
      · obtain ⟨q, hq⟩ := hdiv
        have hqpos : 0 < q := by
          cases q with
          | zero => simp at hq
          | succ _ => omega
        have hqeven : q % 2 = 0 := by
          by_contra hodd
          have : q = 2 * (q / 2) + 1 := by omega
          have : (y + 1) % (2 * d) = d := by
            rw [hq, this, show d * (2 * (q / 2) + 1) = (2 * d) * (q / 2) + d by ring]
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          exact hmod this
        have hy1_div : (y + 1) / d = q := by
          rw [hq, Nat.mul_div_cancel_left _ hd]
        have hy_div : y / d = q - 1 := by
          have : y = d * (q - 1) + (d - 1) := by
            cases q with
            | zero => omega
            | succ q' =>
              simp only [Nat.add_sub_cancel]
              rw [Nat.mul_succ] at hq
              omega
          rw [this, Nat.mul_add_div hd, Nat.div_eq_of_lt (by omega), add_zero]
        rw [hy1_div, hy_div]
        omega
      · have hy_div : (y + 1) / d = y / d := by
          have h1 : y % d + 1 < d := by
            have hlt := Nat.mod_lt y hd
            by_contra hge
            have heq : y % d + 1 = d := by omega
            have hdm := Nat.div_add_mod y d
            have : y + 1 = d * (y / d + 1) := by
              rw [Nat.mul_succ]
              omega
            exact hdiv ⟨y / d + 1, this⟩
          have hdm := Nat.div_add_mod y d
          have : y + 1 = d * (y / d) + (y % d + 1) := by omega
          rw [this, Nat.mul_add_div hd, Nat.div_eq_of_lt h1, add_zero]
        rw [hy_div]

private lemma xorRange_const_of_dvd {D s : ℕ} (hD : 0 < D) {f : ℕ → Bool}
    (hf : ∀ t, 1 ≤ t → t < s → ¬ (D ∣ t) → f t = false) {y1 y2 : ℕ}
    (hy1 : y1 < s) (hy2 : y2 < s) (hdiv : y1 / D = y2 / D) :
    xorRange (fun t => f (t + 1)) y1 = xorRange (fun t => f (t + 1)) y2 := by
  have hbase : ∀ y, y < s → xorRange (fun t => f (t + 1)) y =
      xorRange (fun t => f (t + 1)) ((y / D) * D) := by
    intro y hy
    obtain ⟨r, hr⟩ : ∃ r, (y / D) * D + r = y := ⟨y % D, by
      have := Nat.div_add_mod y D; rw [mul_comm]; exact this⟩
    have hrlt : r < D := by
      have h1 := Nat.div_add_mod y D
      have h2 := Nat.mod_lt y hD
      rw [mul_comm] at h1
      omega
    induction r generalizing y with
    | zero =>
      congr 1
      omega
    | succ r ih =>
      have hndvd : ¬ (D ∣ y) := by
        intro ⟨q, hq⟩
        have hrem : y % D = 0 := by rw [hq, Nat.mul_mod_right]
        have h1 := Nat.div_add_mod y D
        rw [mul_comm] at h1
        omega
      have hypos : 1 ≤ y := by omega
      cases y with
      | zero => omega
      | succ y' =>
        simp only [xorRange]
        rw [hf (y' + 1) hypos hy hndvd, Bool.xor_false]
        have hq : y' / D = (y' + 1) / D := by
          have hy'_eq : y' = D * ((y' + 1) / D) + r := by
            have hcomm : (y' + 1) / D * D = D * ((y' + 1) / D) := mul_comm _ _
            omega
          have hrdiv : r / D = 0 := Nat.div_eq_of_lt (by omega)
          calc y' / D = (D * ((y' + 1) / D) + r) / D := congrArg (· / D) hy'_eq
            _ = (y' + 1) / D + r / D := Nat.mul_add_div hD _ _
            _ = (y' + 1) / D := by rw [hrdiv, add_zero]
        rw [← hq]
        exact ih y' (by omega) (by rw [hq]; omega) (by omega)
  rw [hbase y1 hy1, hbase y2 hy2, hdiv]

private structure PassesSpec (m n : ℕ) : Prop where
  vert_dvd : ∀ x y, 0 < x → x < 2 ^ m → ¬ (2 ^ m / C n ∣ x) →
    (passes (2 ^ m) n).vertical x y = false
  horz_dvd : ∀ x y, 0 < y → y < 2 ^ m → ¬ (2 ^ m / R n ∣ y) →
    (passes (2 ^ m) n).horizontal x y = false
  vert_y_const : ∀ x y1 y2, x < 2 ^ m → y1 < 2 ^ m → y2 < 2 ^ m →
    (n = 0 ∨ y1 / (2 * (2 ^ m / C n)) = y2 / (2 * (2 ^ m / C n))) →
    (passes (2 ^ m) n).vertical x y1 = (passes (2 ^ m) n).vertical x y2
  horz_x_const : ∀ x1 x2 y, x1 < 2 ^ m → x2 < 2 ^ m → y < 2 ^ m →
    x1 / (2 ^ m / R n) = x2 / (2 ^ m / R n) →
    (passes (2 ^ m) n).horizontal x1 y = (passes (2 ^ m) n).horizontal x2 y
  vert_pass : ∀ r < (n + 1) / 2, ∀ i < R (2 * r), ∀ y < 2 ^ m,
    (passes (2 ^ m) n).vertical ((2 * i + 1) * (2 ^ m / 2 ^ (r + 1))) y =
      M (2 * r) i (y / (2 * (2 ^ m / 2 ^ (r + 1))))
  horz_pass : ∀ r < n / 2, ∀ i < R (2 * r + 1), ∀ x < 2 ^ m,
    (passes (2 ^ m) n).horizontal x ((2 * i + 1) * (2 ^ m / 2 ^ (r + 1))) =
      M (2 * r + 1) i (x / (2 ^ m / 2 ^ (r + 1)))

private lemma two_pow_div_two_pow {a b : ℕ} (h : b ≤ a) : 2 ^ a / 2 ^ b = 2 ^ (a - b) := by
  have h1 : 2 ^ a = 2 ^ b * 2 ^ (a - b) := by rw [← pow_add, Nat.add_sub_of_le h]
  rw [h1, Nat.mul_div_cancel_left _ (by positivity)]

private lemma passes_spec_zero (m : ℕ) : PassesSpec m 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hx1 hx2 _
    simp only [passes, boundary, decide_eq_false_iff_not]; omega
  · intro x y hy1 hy2 _
    simp only [passes, boundary, decide_eq_false_iff_not]; omega
  · intro x y1 y2 _ hy1 hy2 _
    simp [passes, boundary, hy1, hy2]
  · intro x1 x2 y hx1 hx2 _ _
    simp [passes, boundary, hx1, hx2]
  · intro r hr; omega
  · intro r hr; omega

private lemma passes_spec_one {m : ℕ} (hm : 1 ≤ m) : PassesSpec m 1 := by
  have hd : 2 ^ m / 2 ^ (0 / 2 + 1) = 2 ^ (m - 1) := by
    simpa using two_pow_div_two_pow hm
  have h2d : 2 * 2 ^ (m - 1) = 2 ^ m := by
    rw [← pow_succ', Nat.sub_add_cancel hm]
  have hC1 : 2 ^ m / C 1 = 2 ^ (m - 1) := by
    unfold C; simpa using two_pow_div_two_pow hm
  have hpen0 : ∀ x y, y < 2 ^ m → penDown (fun j => (boundary (2 ^ m)).horizontal x j) y = true := by
    intro x y hy
    unfold penDown
    have : (Finset.Icc 1 y).filter (fun t => (boundary (2 ^ m)).horizontal x t = true) = ∅ := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
      intro ht
      simp only [boundary, decide_eq_true_eq]
      omega
    simp [this]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hx1 hx2 hnd
    rw [hC1] at hnd
    rw [passes_succ]
    simp only [passes, weave, hd, Nat.zero_mod, decide_true, ite_true]
    have hb : (boundary (2 ^ m)).vertical x y = false := by
      simp only [boundary, decide_eq_false_iff_not]; omega
    have hmod : x % (2 * 2 ^ (m - 1)) ≠ 2 ^ (m - 1) := by
      rw [h2d, Nat.mod_eq_of_lt hx2]
      intro heq
      exact hnd (heq ▸ dvd_rfl)
    simp [hb, hmod]
  · intro x y hy1 hy2 _
    rw [passes_succ]
    simp only [passes, weave, Nat.zero_mod, decide_true, ite_true, boundary, decide_eq_false_iff_not]
    omega
  · intro x y1 y2 _ hy1 hy2 _
    rw [passes_succ]
    simp only [passes, weave, hd, Nat.zero_mod, decide_true, ite_true]
    rw [hpen0 x y1 hy1, hpen0 x y2 hy2]
    simp [boundary, hy1, hy2]
  · intro x1 x2 y hx1 hx2 _ _
    rw [passes_succ]
    simp only [passes, weave, Nat.zero_mod, decide_true, ite_true, boundary]
    simp [hx1, hx2]
  · intro r hr i hi y hy
    have hr0 : r = 0 := by omega
    have hi0 : i = 0 := by subst hr0; simp [R] at hi; omega
    subst hr0; subst hi0
    rw [passes_succ]
    simp only [passes, weave, hd, Nat.zero_mod, decide_true, ite_true]
    rw [hpen0 _ y hy]
    have hpos : 0 < 2 ^ (m - 1) := by positivity
    have hlt : 2 ^ (m - 1) < 2 ^ m := by omega
    have hmod : 2 ^ (m - 1) % (2 * 2 ^ (m - 1)) = 2 ^ (m - 1) := Nat.mod_eq_of_lt (by omega)
    simp [hpos, hlt, hmod, hy, M]
  · intro r hr; omega

private lemma passes_spec_two {m : ℕ} (hm : 1 ≤ m) : PassesSpec m 2 := by
  have hspec1 := passes_spec_one hm
  have hd : 2 ^ m / 2 ^ (1 / 2 + 1) = 2 ^ (m - 1) := by
    simpa using two_pow_div_two_pow hm
  have h2d : 2 * 2 ^ (m - 1) = 2 ^ m := by
    rw [← pow_succ', Nat.sub_add_cancel hm]
  have hC1 : 2 ^ m / C 1 = 2 ^ (m - 1) := by
    unfold C; simpa using two_pow_div_two_pow hm
  have hC2 : 2 ^ m / C 2 = 2 ^ (m - 1) := by
    unfold C; simpa using two_pow_div_two_pow hm
  have hR2 : 2 ^ m / R 2 = 2 ^ (m - 1) := by
    unfold R; simpa using two_pow_div_two_pow hm
  have hpen1 : ∀ x y, x < 2 ^ m → y < 2 ^ m →
      penDown (fun i => (passes (2 ^ m) 1).vertical i y) x = decide (x / 2 ^ (m - 1) = 0) := by
    intro x y hx hy
    rw [penDown_eq_not_xorRange]
    have hf : ∀ t, 1 ≤ t → t < 2 ^ m → (passes (2 ^ m) 1).vertical t y = decide (t = 2 ^ (m - 1)) := by
      intro t ht1 ht2
      by_cases hteq : t = 2 ^ (m - 1)
      · subst hteq
        have hv := hspec1.vert_pass 0 (by omega) 0 (by simp [R]) y hy
        have hdiv1 : 2 ^ m / 2 ^ (0 + 1) = 2 ^ (m - 1) := by simpa using two_pow_div_two_pow hm
        rw [hdiv1] at hv
        simpa [M] using hv
      · have hnd : ¬ (2 ^ m / C 1 ∣ t) := by
          rw [hC1]
          intro ⟨q, hq⟩
          have : q = 0 ∨ q = 1 ∨ 2 ≤ q := by omega
          rcases this with rfl | rfl | hq2
          · simp at hq; omega
          · simp at hq; exact hteq hq
          · have : 2 ^ m ≤ 2 ^ (m - 1) * q := by
              calc 2 ^ m = 2 ^ (m - 1) * 2 := by omega
                _ ≤ 2 ^ (m - 1) * q := Nat.mul_le_mul_left _ hq2
            omega
        rw [hspec1.vert_dvd t y (by omega) ht2 hnd]
        simp [hteq]
    have hpos : 0 < 2 ^ (m - 1) := by positivity
    have hcongr : xorRange (fun t => (passes (2 ^ m) 1).vertical (t + 1) y) x =
        xorRange (fun t => decide (t = 2 ^ (m - 1) - 1)) x := by
      refine xorRange_congr fun t ht => ?_
      rw [hf (t + 1) (by omega) (by omega), decide_eq_decide]
      omega
    rw [hcongr, xorRange_decide_eq]
    by_cases hlt : x < 2 ^ (m - 1)
    · have h1 : ¬ (2 ^ (m - 1) - 1 < x) := by omega
      have h2 : x / 2 ^ (m - 1) = 0 := Nat.div_eq_of_lt hlt
      simp [h1, h2]
    · have h1 : 2 ^ (m - 1) - 1 < x := by omega
      have h2 : x / 2 ^ (m - 1) ≠ 0 := by
        intro h0
        have hdm := Nat.div_add_mod x (2 ^ (m - 1))
        have hml := Nat.mod_lt x hpos
        rw [h0, mul_zero, zero_add] at hdm
        omega
      simp [h1, h2]
  have hpar1 : (1 : ℕ) % 2 ≠ 0 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hx1 hx2 hnd
    rw [passes_succ]
    simp only [weave, hpar1, decide_false, Bool.false_eq_true, ite_false]
    exact hspec1.vert_dvd x y hx1 hx2 (by rwa [hC1, ← hC2])
  · intro x y hy1 hy2 hnd
    rw [hR2] at hnd
    rw [passes_succ]
    simp only [weave, hd, hpar1, decide_false, Bool.false_eq_true, ite_false]
    have hh1 : (passes (2 ^ m) 1).horizontal x y = false :=
      hspec1.horz_dvd x y hy1 hy2 (by
        rw [show 2 ^ m / R 1 = 2 ^ m by unfold R; simp]
        intro ⟨q, hq⟩
        cases q with
        | zero => simp at hq; omega
        | succ q =>
          have : 2 ^ m ≤ 2 ^ m * (q + 1) := Nat.le_mul_of_pos_right _ (by omega)
          omega)
    have hmod : y % (2 * 2 ^ (m - 1)) ≠ 2 ^ (m - 1) := by
      rw [h2d, Nat.mod_eq_of_lt hy2]
      intro heq
      exact hnd (heq ▸ dvd_rfl)
    rw [hh1]
    simp [hmod]
  · intro x y1 y2 hx hy1 hy2 hdiv
    rw [passes_succ]
    simp only [weave, hpar1, decide_false, Bool.false_eq_true, ite_false]
    rcases hdiv with h0 | hdiv
    · omega
    exact hspec1.vert_y_const x y1 y2 hx hy1 hy2 (Or.inr (by rwa [hC1, ← hC2]))
  · intro x1 x2 y hx1 hx2 hy hdiv
    rw [hR2] at hdiv
    rw [passes_succ]
    simp only [weave, hd, hpar1, decide_false, Bool.false_eq_true, ite_false]
    have hh1 : (passes (2 ^ m) 1).horizontal x1 y = (passes (2 ^ m) 1).horizontal x2 y :=
      hspec1.horz_x_const x1 x2 y hx1 hx2 hy (by
        rw [show 2 ^ m / R 1 = 2 ^ m by unfold R; simp]
        rw [Nat.div_eq_of_lt hx1, Nat.div_eq_of_lt hx2])
    rw [hh1, hpen1 x1 y hx1 hy, hpen1 x2 y hx2 hy, hdiv]
    simp [hx1, hx2]
  · intro r hr i hi y hy
    rw [passes_succ]
    simp only [weave, hpar1, decide_false, Bool.false_eq_true, ite_false]
    exact hspec1.vert_pass r (by omega) i hi y hy
  · intro r hr i hi x hx
    have hr0 : r = 0 := by omega
    have hi0 : i = 0 := by subst hr0; simp [R] at hi; omega
    subst hr0; subst hi0
    rw [passes_succ]
    simp only [weave, hd, hpar1, decide_false, Bool.false_eq_true, ite_false]
    have hpos : 0 < 2 ^ (m - 1) := by positivity
    have hlt : 2 ^ (m - 1) < 2 ^ m := by omega
    have hmod : 2 ^ (m - 1) % (2 * 2 ^ (m - 1)) = 2 ^ (m - 1) := Nat.mod_eq_of_lt (by omega)
    have hh1 : (passes (2 ^ m) 1).horizontal x (2 ^ (m - 1)) = false := by
      rw [passes_succ]
      simp only [passes, weave, Nat.zero_mod, decide_true, ite_true, boundary, decide_eq_false_iff_not]
      omega
    simp only [Nat.mul_zero, zero_add, one_mul]
    rw [hh1, hpen1 x (2 ^ (m - 1)) hx hlt]
    simp [hpos, hlt, hmod, hx, M]

set_option maxHeartbeats 800000 in
private lemma passes_spec_even_step {m r : ℕ} (hr : 1 ≤ r) (hrm : r + 1 ≤ m)
    (hspec_prev : PassesSpec m (2 * r))
    (hspec_prev2 : PassesSpec m (2 * r - 1))
    (hspec_prev3 : PassesSpec m (2 * r - 2)) :
    PassesSpec m (2 * r + 1) := by
  set d := 2 ^ m / 2 ^ (r + 1) with hd_def
  have hd_pow : d = 2 ^ (m - (r + 1)) := two_pow_div_two_pow hrm
  have hd_pos : 0 < d := by rw [hd_pow]; positivity
  have h2d_eq : 2 * d = 2 ^ m / 2 ^ r := by
    rw [hd_pow, two_pow_div_two_pow (by omega : r ≤ m), ← pow_succ',
      show m - (r + 1) + 1 = m - r by omega]
  have h4d_eq : 4 * d = 2 ^ m / 2 ^ (r - 1) := by
    rw [hd_pow, two_pow_div_two_pow (by omega : r - 1 ≤ m),
      show 4 = 2 ^ 2 by norm_num, ← pow_add, show 2 + (m - (r + 1)) = m - (r - 1) by omega]
  have hC_prev : 2 ^ m / C (2 * r) = 2 * d := by
    unfold C; rw [show (2 * r + 1) / 2 = r by omega]; exact h2d_eq.symm
  have hC_cur : 2 ^ m / C (2 * r + 1) = d := by
    unfold C; rw [show (2 * r + 1 + 1) / 2 = r + 1 by omega]
  have hR_prev : 2 ^ m / R (2 * r) = 2 * d := by
    unfold R; rw [show (2 * r) / 2 = r by omega]; exact h2d_eq.symm
  have hR_cur : 2 ^ m / R (2 * r + 1) = 2 * d := by
    unfold R; rw [show (2 * r + 1) / 2 = r by omega]; exact h2d_eq.symm
  have hR_prev3 : 2 ^ m / R (2 * r - 2) = 4 * d := by
    unfold R; rw [show (2 * r - 2) / 2 = r - 1 by omega]; exact h4d_eq.symm
  have hpar : (2 * r) % 2 = 0 := by omega
  have hd_step : 2 ^ m / 2 ^ ((2 * r) / 2 + 1) = d := by
    rw [show (2 * r) / 2 + 1 = r + 1 by omega]
  have hpen_new : ∀ i < R (2 * r), ∀ y < 2 ^ m,
      penDown (fun j => (passes (2 ^ m) (2 * r)).horizontal ((2 * i + 1) * d) j) y =
        M (2 * r) i (y / (2 * d)) := by
    intro i hi y hy
    have hi_lt : i < 2 ^ r := by simpa [R, show 2 * r / 2 = r by omega] using hi
    have hmul_2r : 2 * 2 ^ r * d = 2 ^ m := by
      rw [hd_pow, show 2 * 2 ^ r = 2 ^ (r + 1) by rw [pow_succ'], ← pow_add,
        show r + 1 + (m - (r + 1)) = m by omega]
    have hx_lt : (2 * i + 1) * d < 2 ^ m := by
      have : (2 * i + 1) * d < 2 * 2 ^ r * d := Nat.mul_lt_mul_of_pos_right (by omega) hd_pos
      omega
    set x := (2 * i + 1) * d
    have hh_split : ∀ t, 1 ≤ t → t < 2 ^ m →
        (passes (2 ^ m) (2 * r)).horizontal x t =
          xor ((passes (2 ^ m) (2 * r - 2)).horizontal x t)
            (if t % (4 * d) = 2 * d then M (2 * r - 1) (t / (4 * d)) i else false) := by
      intro t ht1 ht2
      have h2r_eq : 2 * r = (2 * r - 1) + 1 := by omega
      have h2r1_eq : 2 * r - 1 = (2 * r - 2) + 1 := by omega
      have hpar1 : (2 * r - 1) % 2 ≠ 0 := by omega
      have hpar0 : (2 * r - 2) % 2 = 0 := by omega
      have hh_k1 : (passes (2 ^ m) (2 * r - 1)).horizontal x t = (passes (2 ^ m) (2 * r - 2)).horizontal x t := by
        conv_lhs => rw [h2r1_eq, passes_succ]
        simp [weave, hpar0]
      by_cases hmod : t % (4 * d) = 2 * d
      · simp only [hmod, ite_true]
        have hnd4 : ¬ (4 * d ∣ t) := by
          intro ⟨q, hq⟩
          have : t % (4 * d) = 0 := by rw [hq, Nat.mul_mod_right]
          omega
        have hhk0 : (passes (2 ^ m) (2 * r - 2)).horizontal x t = false :=
          hspec_prev3.horz_dvd x t (by omega) ht2 (by rwa [hR_prev3])
        rw [hhk0, Bool.false_xor]
        set u := t / (4 * d) with hu_def
        have hdm : 4 * d * u + t % (4 * d) = t := Nat.div_add_mod t (4 * d)
        rw [hmod] at hdm
        have ht_eq : t = (2 * u + 1) * (2 * d) := by
          have : 4 * d * u + 2 * d = (2 * u + 1) * (2 * d) := by ring
          omega
        have hu_lt : u < R (2 * (r - 1) + 1) := by
          have hR : R (2 * (r - 1) + 1) = 2 ^ (r - 1) := by
            unfold R; rw [show (2 * (r - 1) + 1) / 2 = r - 1 by omega]
          rw [hR]
          have hmul4 : 2 ^ (r - 1) * (4 * d) = 2 ^ m := by
            rw [h4d_eq, ← Nat.mul_div_assoc _ (Nat.pow_dvd_pow 2 (by omega : r - 1 ≤ m)),
              Nat.mul_div_cancel_left _ (by positivity)]
          by_contra hge
          have : 2 ^ m ≤ t := by
            calc 2 ^ m = 2 ^ (r - 1) * (4 * d) := hmul4.symm
              _ ≤ u * (4 * d) := Nat.mul_le_mul_right _ (by omega)
              _ ≤ t := by nlinarith
          omega
        have hhp := hspec_prev.horz_pass (r - 1) (by omega) u hu_lt x hx_lt
        have hd_rm1 : 2 ^ m / 2 ^ (r - 1 + 1) = 2 * d := by
          rw [show r - 1 + 1 = r by omega]; exact h2d_eq.symm
        rw [hd_rm1, ← ht_eq, show 2 * (r - 1) + 1 = 2 * r - 1 by omega] at hhp
        rw [hhp]
        have hxdiv : x / (2 * d) = i := by
          have : x = (2 * d) * i + d := by dsimp [x]; ring
          rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
        rw [hxdiv]
      · simp only [hmod, ite_false, Bool.xor_false]
        conv_lhs => rw [h2r_eq, passes_succ]
        have hd_k1 : 2 ^ m / 2 ^ ((2 * r - 1) / 2 + 1) = 2 * d := by
          rw [show (2 * r - 1) / 2 + 1 = r by omega]; exact h2d_eq.symm
        simp only [weave, hpar1, decide_false, Bool.false_eq_true, ite_false, hd_k1]
        rw [hh_k1]
        have hmod' : ¬ (t % (2 * (2 * d)) = 2 * d) := by
          rw [show 2 * (2 * d) = 4 * d by ring]; exact hmod
        simp [hmod']
    rw [penDown_eq_not_xorRange]
    have hxr_split : xorRange (fun t => (passes (2 ^ m) (2 * r)).horizontal x (t + 1)) y =
        xor (xorRange (fun t => (passes (2 ^ m) (2 * r - 2)).horizontal x (t + 1)) y)
          (xorRange (fun t => if (t + 1) % (4 * d) = 2 * d then M (2 * r - 1) ((t + 1) / (4 * d)) i else false) y) := by
      rw [← xorRange_xor]
      exact xorRange_congr fun t ht => hh_split (t + 1) (by omega) (by omega)
    rw [hxr_split]
    have hxr2 : xorRange (fun t => if (t + 1) % (4 * d) = 2 * d then M (2 * r - 1) ((t + 1) / (4 * d)) i else false) y =
        P (2 * r - 1) ((y / (2 * d)) / 2 + (y / (2 * d)) % 2) i := by
      unfold P
      exact xorRange_odd_mult (2 * d) (by omega)
        (fun t => if t % (4 * d) = 2 * d then M (2 * r - 1) (t / (4 * d)) i else false)
        (fun u => M (2 * r - 1) u i) (2 ^ m) y hy (fun t _ _ => by rw [show 2 * (2 * d) = 4 * d by omega])
    have hxr1 : (!(xorRange (fun t => (passes (2 ^ m) (2 * r - 2)).horizontal x (t + 1)) y)) =
        M (2 * (r - 1)) (i / 2) ((y / (2 * d)) / 2) := by
      set x' := (2 * (i / 2) + 1) * (2 * d)
      have hx'_lt : x' < 2 ^ m := by
        have hmul : 2 ^ r * (2 * d) = 2 ^ m := by
          rw [h2d_eq, ← Nat.mul_div_assoc _ (Nat.pow_dvd_pow 2 (by omega : r ≤ m)),
            Nat.mul_div_cancel_left _ (by positivity)]
        have h2r_even : 2 ^ r = 2 * 2 ^ (r - 1) := by rw [← pow_succ', Nat.sub_add_cancel hr]
        have : 2 * (i / 2) + 1 < 2 ^ r := by omega
        have : (2 * (i / 2) + 1) * (2 * d) < 2 ^ r * (2 * d) :=
          Nat.mul_lt_mul_of_pos_right this (by omega)
        omega
      have hxdiv4 : x / (4 * d) = x' / (4 * d) := by
        have h1 : x = (4 * d) * (i / 2) + (2 * (i % 2) + 1) * d := by
          dsimp [x]; have := Nat.div_add_mod i 2; nlinarith
        have h2 : x' = (4 * d) * (i / 2) + 2 * d := by dsimp [x']; ring
        have hr1 : (2 * (i % 2) + 1) * d < 4 * d := by
          have : i % 2 < 2 := Nat.mod_lt i (by omega)
          nlinarith
        have hr2div : (2 * d) / (4 * d) = 0 := Nat.div_eq_of_lt (by omega)
        have hr1div : ((2 * (i % 2) + 1) * d) / (4 * d) = 0 := Nat.div_eq_of_lt hr1
        have hl : x / (4 * d) = i / 2 := by
          calc x / (4 * d) = ((4 * d) * (i / 2) + (2 * (i % 2) + 1) * d) / (4 * d) := congrArg (· / (4 * d)) h1
            _ = i / 2 + ((2 * (i % 2) + 1) * d) / (4 * d) := Nat.mul_add_div (by omega) _ _
            _ = i / 2 := by rw [hr1div, add_zero]
        have hr2 : x' / (4 * d) = i / 2 := by
          calc x' / (4 * d) = ((4 * d) * (i / 2) + 2 * d) / (4 * d) := congrArg (· / (4 * d)) h2
            _ = i / 2 + (2 * d) / (4 * d) := Nat.mul_add_div (by omega) _ _
            _ = i / 2 := by rw [hr2div, add_zero]
        rw [hl, hr2]
      have hcongr_x : xorRange (fun t => (passes (2 ^ m) (2 * r - 2)).horizontal x (t + 1)) y =
          xorRange (fun t => (passes (2 ^ m) (2 * r - 2)).horizontal x' (t + 1)) y := by
        refine xorRange_congr fun t ht => ?_
        exact hspec_prev3.horz_x_const x x' (t + 1) hx_lt hx'_lt (by omega) (by rwa [hR_prev3])
      rw [hcongr_x, ← penDown_eq_not_xorRange]
      have hvk1 : (passes (2 ^ m) (2 * r - 1)).vertical x' y =
          penDown (fun j => (passes (2 ^ m) (2 * r - 2)).horizontal x' j) y := by
        have h2r1_eq : 2 * r - 1 = (2 * r - 2) + 1 := by omega
        have hpar0 : (2 * r - 2) % 2 = 0 := by omega
        have hd_k0 : 2 ^ m / 2 ^ ((2 * r - 2) / 2 + 1) = 2 * d := by
          rw [show (2 * r - 2) / 2 + 1 = r by omega]; exact h2d_eq.symm
        have hvk0 : (passes (2 ^ m) (2 * r - 2)).vertical x' y = false := by
          refine hspec_prev3.vert_dvd x' y (by dsimp [x']; positivity) hx'_lt ?_
          rw [show 2 ^ m / C (2 * r - 2) = 4 * d by
            unfold C; rw [show (2 * r - 2 + 1) / 2 = r - 1 by omega]; exact h4d_eq.symm]
          intro ⟨q, hq⟩
          have hmod : x' % (4 * d) = 0 := by rw [hq, Nat.mul_mod_right]
          have hmod2 : x' % (4 * d) = 2 * d := by
            have : x' = (4 * d) * (i / 2) + 2 * d := by dsimp [x']; ring
            rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          omega
        have hmod : x' % (2 * (2 * d)) = 2 * d := by
          have : x' = (2 * (2 * d)) * (i / 2) + 2 * d := by dsimp [x']; ring
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        conv_lhs => rw [h2r1_eq, passes_succ]
        simp only [weave, hpar0, decide_true, ite_true, hd_k0, hvk0, Bool.false_or]
        have hpos' : 0 < x' := by dsimp [x']; positivity
        simp [hpos', hx'_lt, hmod, hy]
      rw [← hvk1]
      have hvp := hspec_prev2.vert_pass (r - 1) (by omega) (i / 2) (by
        unfold R; rw [show 2 * (r - 1) / 2 = r - 1 by omega]
        have : 2 ^ r = 2 * 2 ^ (r - 1) := by rw [← pow_succ', Nat.sub_add_cancel hr]
        omega) y hy
      rw [show 2 ^ m / 2 ^ (r - 1 + 1) = 2 * d by rw [show r - 1 + 1 = r by omega]; exact h2d_eq.symm] at hvp
      rw [hvp, show 2 * (2 * d) = 2 * d * 2 by ring, ← Nat.div_div_eq_div_mul]
    rw [hxr2]
    have hbool : ∀ a b : Bool, (!(a ^^ b)) = ((!a) ^^ b) := by
      intro a b; cases a <;> cases b <;> rfl
    rw [hbool, hxr1]
    have h2r_sub : 2 * r = 2 * (r - 1) + 2 := by omega
    have h2r1_sub : 2 * r - 1 = 2 * (r - 1) + 1 := by omega
    conv_rhs => rw [h2r_sub]
    rw [h2r1_sub]
    simp only [M, P]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hx1 hx2 hnd
    rw [hC_cur] at hnd
    rw [passes_succ]
    simp only [weave, hpar, decide_true, ite_true, hd_step]
    have hv_prev : (passes (2 ^ m) (2 * r)).vertical x y = false :=
      hspec_prev.vert_dvd x y hx1 hx2 (by
        rw [hC_prev]; intro h2; exact hnd (dvd_trans (dvd_mul_left d 2) h2))
    have hmod : x % (2 * d) ≠ d := by
      intro heq
      have h1 := Nat.div_add_mod x (2 * d)
      exact hnd ⟨2 * (x / (2 * d)) + 1, by nlinarith⟩
    simp [hv_prev, hmod]
  · intro x y hy1 hy2 hnd
    rw [passes_succ]
    simp only [weave, hpar, decide_true, ite_true]
    exact hspec_prev.horz_dvd x y hy1 hy2 (by rwa [hR_prev, ← hR_cur])
  · intro x y1 y2 hx hy1 hy2 hdiv
    rcases hdiv with h0 | hdiv
    · omega
    rw [hC_cur] at hdiv
    rw [passes_succ]
    simp only [weave, hpar, decide_true, ite_true, hd_step]
    have hv_prev : (passes (2 ^ m) (2 * r)).vertical x y1 = (passes (2 ^ m) (2 * r)).vertical x y2 := by
      refine hspec_prev.vert_y_const x y1 y2 hx hy1 hy2 (Or.inr ?_)
      rw [hC_prev, show 2 * (2 * d) = (2 * d) * 2 by ring,
        ← Nat.div_div_eq_div_mul y1 (2 * d) 2, ← Nat.div_div_eq_div_mul y2 (2 * d) 2, hdiv]
    rw [hv_prev]
    have hpen_eq : penDown (fun j => (passes (2 ^ m) (2 * r)).horizontal x j) y1 =
        penDown (fun j => (passes (2 ^ m) (2 * r)).horizontal x j) y2 := by
      rw [penDown_eq_not_xorRange, penDown_eq_not_xorRange]
      congr 1
      exact xorRange_const_of_dvd (by omega : 0 < 2 * d)
        (fun t ht1 ht2 hnd => hspec_prev.horz_dvd x t (by omega) ht2 (by rwa [hR_prev]))
        hy1 hy2 hdiv
    rw [hpen_eq]
    simp [hy1, hy2]
  · intro x1 x2 y hx1 hx2 hy hdiv
    rw [passes_succ]
    simp only [weave, hpar, decide_true, ite_true]
    exact hspec_prev.horz_x_const x1 x2 y hx1 hx2 hy (by rwa [hR_prev, ← hR_cur])
  · intro r' hr' i hi y hy
    rw [passes_succ]
    simp only [weave, hpar, decide_true, ite_true, hd_step]
    by_cases heq : r' = r
    · subst r'
      rw [← hd_def]
      have hi_lt : i < 2 ^ r := by simpa [R, show 2 * r / 2 = r by omega] using hi
      have hmul_2r : 2 * 2 ^ r * d = 2 ^ m := by
        rw [hd_pow, show 2 * 2 ^ r = 2 ^ (r + 1) by rw [pow_succ'], ← pow_add,
          show r + 1 + (m - (r + 1)) = m by omega]
      have hx_lt : (2 * i + 1) * d < 2 ^ m := by
        have : (2 * i + 1) * d < 2 * 2 ^ r * d := Nat.mul_lt_mul_of_pos_right (by omega) hd_pos
        omega
      have hv_prev : (passes (2 ^ m) (2 * r)).vertical ((2 * i + 1) * d) y = false := by
        refine hspec_prev.vert_dvd _ y (by positivity) hx_lt ?_
        rw [hC_prev]
        intro ⟨q, hq⟩
        have h1 : ((2 * i + 1) * d) % (2 * d) = d := by
          rw [show (2 * i + 1) * d = (2 * d) * i + d by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have h2 : ((2 * i + 1) * d) % (2 * d) = 0 := by rw [hq, Nat.mul_mod_right]
        omega
      have hmod : ((2 * i + 1) * d) % (2 * d) = d := by
        rw [show (2 * i + 1) * d = (2 * d) * i + d by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hv_prev, Bool.false_or, hpen_new i hi y hy]
      have hpos : 0 < (2 * i + 1) * d := by positivity
      simp [hpos, hx_lt, hmod, hy]
    · have hr'_lt : r' < (2 * r + 1) / 2 := by omega
      have hv_prev := hspec_prev.vert_pass r' hr'_lt i hi y hy
      rw [hv_prev]
      have h2d_dvd : 2 * d ∣ (2 * i + 1) * (2 ^ m / 2 ^ (r' + 1)) := by
        have hdvd : 2 * d ∣ 2 ^ m / 2 ^ (r' + 1) := by
          rw [h2d_eq, two_pow_div_two_pow (by omega : r ≤ m), two_pow_div_two_pow (by omega : r' + 1 ≤ m)]
          exact Nat.pow_dvd_pow 2 (by omega)
        exact dvd_mul_of_dvd_right hdvd _
      have hmod : ¬ (((2 * i + 1) * (2 ^ m / 2 ^ (r' + 1))) % (2 * d) = d) := by
        obtain ⟨q, hq⟩ := h2d_dvd
        rw [hq, Nat.mul_mod_right]
        omega
      simp [hmod]
  · intro r' hr' i hi x hx
    rw [passes_succ]
    simp only [weave, hpar, decide_true, ite_true]
    exact hspec_prev.horz_pass r' (by omega) i hi x hx

set_option maxHeartbeats 800000 in
private lemma passes_spec_odd_step {m r : ℕ} (hr : 1 ≤ r) (hrm : r + 1 ≤ m)
    (hspec_prev : PassesSpec m (2 * r + 1))
    (hspec_prev2 : PassesSpec m (2 * r))
    (hspec_prev3 : PassesSpec m (2 * r - 1)) :
    PassesSpec m (2 * r + 2) := by
  set d := 2 ^ m / 2 ^ (r + 1) with hd_def
  have hd_pow : d = 2 ^ (m - (r + 1)) := two_pow_div_two_pow hrm
  have hd_pos : 0 < d := by rw [hd_pow]; positivity
  have h2d_eq : 2 * d = 2 ^ m / 2 ^ r := by
    rw [hd_pow, two_pow_div_two_pow (by omega : r ≤ m), ← pow_succ',
      show m - (r + 1) + 1 = m - r by omega]
  have h4d_eq : 4 * d = 2 ^ m / 2 ^ (r - 1) := by
    rw [hd_pow, two_pow_div_two_pow (by omega : r - 1 ≤ m),
      show 4 = 2 ^ 2 by norm_num, ← pow_add, show 2 + (m - (r + 1)) = m - (r - 1) by omega]
  have hC_prev : 2 ^ m / C (2 * r + 1) = d := by
    unfold C; rw [show (2 * r + 1 + 1) / 2 = r + 1 by omega]
  have hC_cur : 2 ^ m / C (2 * r + 2) = d := by
    unfold C; rw [show (2 * r + 2 + 1) / 2 = r + 1 by omega]
  have hR_prev : 2 ^ m / R (2 * r + 1) = 2 * d := by
    unfold R; rw [show (2 * r + 1) / 2 = r by omega]; exact h2d_eq.symm
  have hR_cur : 2 ^ m / R (2 * r + 2) = d := by
    unfold R; rw [show (2 * r + 2) / 2 = r + 1 by omega]
  have hC_prev3 : 2 ^ m / C (2 * r - 1) = 2 * d := by
    unfold C; rw [show (2 * r - 1 + 1) / 2 = r by omega]; exact h2d_eq.symm
  have hpar : (2 * r + 1) % 2 ≠ 0 := by omega
  have hd_step : 2 ^ m / 2 ^ ((2 * r + 1) / 2 + 1) = d := by
    rw [show (2 * r + 1) / 2 + 1 = r + 1 by omega]
  have hpen_new : ∀ i < R (2 * r + 1), ∀ x < 2 ^ m,
      penDown (fun t => (passes (2 ^ m) (2 * r + 1)).vertical t ((2 * i + 1) * d)) x =
        M (2 * r + 1) i (x / d) := by
    intro i hi x hx
    have hi_lt : i < 2 ^ r := by simpa [R, show (2 * r + 1) / 2 = r by omega] using hi
    have hmul_2r : 2 * 2 ^ r * d = 2 ^ m := by
      rw [hd_pow, show 2 * 2 ^ r = 2 ^ (r + 1) by rw [pow_succ'], ← pow_add,
        show r + 1 + (m - (r + 1)) = m by omega]
    have hy_lt : (2 * i + 1) * d < 2 ^ m := by
      have : (2 * i + 1) * d < 2 * 2 ^ r * d := Nat.mul_lt_mul_of_pos_right (by omega) hd_pos
      omega
    set y := (2 * i + 1) * d
    have hv_split : ∀ t, 1 ≤ t → t < 2 ^ m →
        (passes (2 ^ m) (2 * r + 1)).vertical t y =
          xor ((passes (2 ^ m) (2 * r - 1)).vertical t y)
            (if t % (2 * d) = d then M (2 * r) (t / (2 * d)) i else false) := by
      intro t ht1 ht2
      have h2r_eq : 2 * r = (2 * r - 1) + 1 := by omega
      have hpar1 : (2 * r) % 2 = 0 := by omega
      have hpar0 : (2 * r - 1) % 2 ≠ 0 := by omega
      have hv_k1 : (passes (2 ^ m) (2 * r)).vertical t y = (passes (2 ^ m) (2 * r - 1)).vertical t y := by
        conv_lhs => rw [h2r_eq, passes_succ]
        simp [weave, hpar0]
      by_cases hmod : t % (2 * d) = d
      · simp only [hmod, ite_true]
        have hnd2 : ¬ (2 * d ∣ t) := by
          intro ⟨q, hq⟩
          have : t % (2 * d) = 0 := by rw [hq, Nat.mul_mod_right]
          omega
        have hvk0 : (passes (2 ^ m) (2 * r - 1)).vertical t y = false :=
          hspec_prev3.vert_dvd t y (by omega) ht2 (by rwa [hC_prev3])
        rw [hvk0, Bool.false_xor]
        set u := t / (2 * d) with hu_def
        have hdm : 2 * d * u + t % (2 * d) = t := Nat.div_add_mod t (2 * d)
        rw [hmod] at hdm
        have ht_eq : t = (2 * u + 1) * d := by
          have : 2 * d * u + d = (2 * u + 1) * d := by ring
          omega
        have hu_lt : u < R (2 * r) := by
          have hR : R (2 * r) = 2 ^ r := by unfold R; rw [show 2 * r / 2 = r by omega]
          rw [hR]
          have hmul2 : 2 ^ r * (2 * d) = 2 ^ m := by
            rw [h2d_eq, ← Nat.mul_div_assoc _ (Nat.pow_dvd_pow 2 (by omega : r ≤ m)),
              Nat.mul_div_cancel_left _ (by positivity)]
          by_contra hge
          have : 2 ^ m ≤ t := by
            calc 2 ^ m = 2 ^ r * (2 * d) := hmul2.symm
              _ ≤ u * (2 * d) := Nat.mul_le_mul_right _ (by omega)
              _ ≤ t := by nlinarith
          omega
        have hvp := hspec_prev.vert_pass r (by omega) u hu_lt y hy_lt
        rw [← hd_def, ← ht_eq] at hvp
        rw [hvp]
        have hydiv : y / (2 * d) = i := by
          have : y = (2 * d) * i + d := by dsimp [y]; ring
          rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
        rw [hydiv]
      · simp only [hmod, ite_false, Bool.xor_false]
        rw [passes_succ]
        have hd_k1 : 2 ^ m / 2 ^ ((2 * r) / 2 + 1) = d := by
          rw [show (2 * r) / 2 + 1 = r + 1 by omega]
        simp only [weave, hpar1, decide_true, ite_true, hd_k1]
        rw [hv_k1]
        simp [hmod]
    rw [penDown_eq_not_xorRange]
    have hxr_split : xorRange (fun t => (passes (2 ^ m) (2 * r + 1)).vertical (t + 1) y) x =
        xor (xorRange (fun t => (passes (2 ^ m) (2 * r - 1)).vertical (t + 1) y) x)
          (xorRange (fun t => if (t + 1) % (2 * d) = d then M (2 * r) ((t + 1) / (2 * d)) i else false) x) := by
      rw [← xorRange_xor]
      exact xorRange_congr fun t ht => hv_split (t + 1) (by omega) (by omega)
    rw [hxr_split]
    have hxr2 : xorRange (fun t => if (t + 1) % (2 * d) = d then M (2 * r) ((t + 1) / (2 * d)) i else false) x =
        P (2 * r) ((x / d) / 2 + (x / d) % 2) i := by
      unfold P
      exact xorRange_odd_mult d hd_pos
        (fun t => if t % (2 * d) = d then M (2 * r) (t / (2 * d)) i else false)
        (fun u => M (2 * r) u i) (2 ^ m) x hx (fun t _ _ => rfl)
    have hxr1 : (!(xorRange (fun t => (passes (2 ^ m) (2 * r - 1)).vertical (t + 1) y) x)) =
        M (2 * (r - 1) + 1) (i / 2) ((x / d) / 2) := by
      set y' := (2 * (i / 2) + 1) * (2 * d)
      have hy'_lt : y' < 2 ^ m := by
        have hmul : 2 ^ r * (2 * d) = 2 ^ m := by
          rw [h2d_eq, ← Nat.mul_div_assoc _ (Nat.pow_dvd_pow 2 (by omega : r ≤ m)),
            Nat.mul_div_cancel_left _ (by positivity)]
        have h2r_even : 2 ^ r = 2 * 2 ^ (r - 1) := by rw [← pow_succ', Nat.sub_add_cancel hr]
        have : 2 * (i / 2) + 1 < 2 ^ r := by omega
        have : (2 * (i / 2) + 1) * (2 * d) < 2 ^ r * (2 * d) :=
          Nat.mul_lt_mul_of_pos_right this (by omega)
        omega
      have hydiv4 : y / (4 * d) = y' / (4 * d) := by
        have h1 : y = (4 * d) * (i / 2) + (2 * (i % 2) + 1) * d := by
          dsimp [y]; have := Nat.div_add_mod i 2; nlinarith
        have h2 : y' = (4 * d) * (i / 2) + 2 * d := by dsimp [y']; ring
        have hr1 : (2 * (i % 2) + 1) * d < 4 * d := by
          have : i % 2 < 2 := Nat.mod_lt i (by omega)
          nlinarith
        have hr2div : (2 * d) / (4 * d) = 0 := Nat.div_eq_of_lt (by omega)
        have hr1div : ((2 * (i % 2) + 1) * d) / (4 * d) = 0 := Nat.div_eq_of_lt hr1
        have hl : y / (4 * d) = i / 2 := by
          calc y / (4 * d) = ((4 * d) * (i / 2) + (2 * (i % 2) + 1) * d) / (4 * d) := congrArg (· / (4 * d)) h1
            _ = i / 2 + ((2 * (i % 2) + 1) * d) / (4 * d) := Nat.mul_add_div (by omega) _ _
            _ = i / 2 := by rw [hr1div, add_zero]
        have hr2 : y' / (4 * d) = i / 2 := by
          calc y' / (4 * d) = ((4 * d) * (i / 2) + 2 * d) / (4 * d) := congrArg (· / (4 * d)) h2
            _ = i / 2 + (2 * d) / (4 * d) := Nat.mul_add_div (by omega) _ _
            _ = i / 2 := by rw [hr2div, add_zero]
        rw [hl, hr2]
      have hcongr_y : xorRange (fun t => (passes (2 ^ m) (2 * r - 1)).vertical (t + 1) y) x =
          xorRange (fun t => (passes (2 ^ m) (2 * r - 1)).vertical (t + 1) y') x := by
        refine xorRange_congr fun t ht => ?_
        refine hspec_prev3.vert_y_const (t + 1) y y' (by omega) hy_lt hy'_lt (Or.inr ?_)
        rw [hC_prev3, show 2 * (2 * d) = 4 * d by omega]
        exact hydiv4
      rw [hcongr_y, ← penDown_eq_not_xorRange (fun t => (passes (2 ^ m) (2 * r - 1)).vertical t y') x]
      have hhk1 : (passes (2 ^ m) (2 * r)).horizontal x y' =
          penDown (fun t => (passes (2 ^ m) (2 * r - 1)).vertical t y') x := by
        have h2r_eq : 2 * r = (2 * r - 1) + 1 := by omega
        have hpar0 : (2 * r - 1) % 2 ≠ 0 := by omega
        have hd_k0 : 2 ^ m / 2 ^ ((2 * r - 1) / 2 + 1) = 2 * d := by
          rw [show (2 * r - 1) / 2 + 1 = r by omega]; exact h2d_eq.symm
        have hhk0 : (passes (2 ^ m) (2 * r - 1)).horizontal x y' = false := by
          refine hspec_prev3.horz_dvd x y' (by dsimp [y']; positivity) hy'_lt ?_
          rw [show 2 ^ m / R (2 * r - 1) = 4 * d by
            unfold R; rw [show (2 * r - 1) / 2 = r - 1 by omega]; exact h4d_eq.symm]
          intro ⟨q, hq⟩
          have hmod : y' % (4 * d) = 0 := by rw [hq, Nat.mul_mod_right]
          have hmod2 : y' % (4 * d) = 2 * d := by
            have : y' = (4 * d) * (i / 2) + 2 * d := by dsimp [y']; ring
            rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          omega
        have hmod : y' % (2 * (2 * d)) = 2 * d := by
          have : y' = (2 * (2 * d)) * (i / 2) + 2 * d := by dsimp [y']; ring
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        conv_lhs => rw [h2r_eq, passes_succ]
        simp only [weave, hpar0, decide_false, Bool.false_eq_true, ite_false, hd_k0, hhk0, Bool.false_or]
        have hpos' : 0 < y' := by dsimp [y']; positivity
        simp [hpos', hy'_lt, hmod, hx]
      rw [← hhk1]
      have hhp := hspec_prev2.horz_pass (r - 1) (by omega) (i / 2) (by
        unfold R; rw [show (2 * (r - 1) + 1) / 2 = r - 1 by omega]
        have : 2 ^ r = 2 * 2 ^ (r - 1) := by rw [← pow_succ', Nat.sub_add_cancel hr]
        omega) x hx
      rw [show 2 ^ m / 2 ^ (r - 1 + 1) = 2 * d by rw [show r - 1 + 1 = r by omega]; exact h2d_eq.symm] at hhp
      rw [hhp, show 2 * d = d * 2 by ring, ← Nat.div_div_eq_div_mul]
    rw [hxr2]
    have hbool : ∀ a b : Bool, (!(a ^^ b)) = ((!a) ^^ b) := by
      intro a b; cases a <;> cases b <;> rfl
    rw [hbool, hxr1]
    have h2r1_sub : 2 * r + 1 = (2 * (r - 1) + 1) + 2 := by omega
    have h2r_sub : 2 * r = (2 * (r - 1) + 1) + 1 := by omega
    conv_rhs => rw [h2r1_sub]
    rw [h2r_sub]
    simp only [M, P]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hx1 hx2 hnd
    rw [passes_succ]
    simp only [weave, hpar, decide_false, Bool.false_eq_true, ite_false]
    exact hspec_prev.vert_dvd x y hx1 hx2 (by rwa [hC_prev, ← hC_cur])
  · intro x y hy1 hy2 hnd
    rw [hR_cur] at hnd
    rw [passes_succ]
    simp only [weave, hpar, decide_false, Bool.false_eq_true, ite_false, hd_step]
    have hh_prev : (passes (2 ^ m) (2 * r + 1)).horizontal x y = false :=
      hspec_prev.horz_dvd x y hy1 hy2 (by
        rw [hR_prev]; intro h2; exact hnd (dvd_trans (dvd_mul_left d 2) h2))
    have hmod : y % (2 * d) ≠ d := by
      intro heq
      have h1 := Nat.div_add_mod y (2 * d)
      exact hnd ⟨2 * (y / (2 * d)) + 1, by nlinarith⟩
    simp [hh_prev, hmod]
  · intro x y1 y2 hx hy1 hy2 hdiv
    rw [passes_succ]
    simp only [weave, hpar, decide_false, Bool.false_eq_true, ite_false]
    rcases hdiv with h0 | hdiv
    · omega
    exact hspec_prev.vert_y_const x y1 y2 hx hy1 hy2 (Or.inr (by rwa [hC_prev, ← hC_cur]))
  · intro x1 x2 y hx1 hx2 hy hdiv
    rw [hR_cur] at hdiv
    rw [passes_succ]
    simp only [weave, hpar, decide_false, Bool.false_eq_true, ite_false, hd_step]
    have hh_prev : (passes (2 ^ m) (2 * r + 1)).horizontal x1 y = (passes (2 ^ m) (2 * r + 1)).horizontal x2 y := by
      refine hspec_prev.horz_x_const x1 x2 y hx1 hx2 hy ?_
      rw [hR_prev, show 2 * d = d * 2 by ring, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv]
    rw [hh_prev]
    have hpen_eq : penDown (fun t => (passes (2 ^ m) (2 * r + 1)).vertical t y) x1 =
        penDown (fun t => (passes (2 ^ m) (2 * r + 1)).vertical t y) x2 := by
      rw [penDown_eq_not_xorRange, penDown_eq_not_xorRange]
      congr 1
      exact xorRange_const_of_dvd hd_pos
        (fun t ht1 ht2 hnd => hspec_prev.vert_dvd t y (by omega) ht2 (by rwa [hC_prev]))
        hx1 hx2 hdiv
    rw [hpen_eq]
    simp [hx1, hx2]
  · intro r' hr' i hi y hy
    rw [passes_succ]
    simp only [weave, hpar, decide_false, Bool.false_eq_true, ite_false]
    exact hspec_prev.vert_pass r' (by omega) i hi y hy
  · intro r' hr' i hi x hx
    rw [passes_succ]
    simp only [weave, hpar, decide_false, Bool.false_eq_true, ite_false, hd_step]
    by_cases heq : r' = r
    · subst r'
      rw [← hd_def]
      have hi_lt : i < 2 ^ r := by simpa [R, show (2 * r + 1) / 2 = r by omega] using hi
      have hmul_2r : 2 * 2 ^ r * d = 2 ^ m := by
        rw [hd_pow, show 2 * 2 ^ r = 2 ^ (r + 1) by rw [pow_succ'], ← pow_add,
          show r + 1 + (m - (r + 1)) = m by omega]
      have hy_lt : (2 * i + 1) * d < 2 ^ m := by
        have : (2 * i + 1) * d < 2 * 2 ^ r * d := Nat.mul_lt_mul_of_pos_right (by omega) hd_pos
        omega
      have hh_prev : (passes (2 ^ m) (2 * r + 1)).horizontal x ((2 * i + 1) * d) = false := by
        refine hspec_prev.horz_dvd x _ (by positivity) hy_lt ?_
        rw [hR_prev]
        intro ⟨q, hq⟩
        have h1 : ((2 * i + 1) * d) % (2 * d) = d := by
          rw [show (2 * i + 1) * d = (2 * d) * i + d by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have h2 : ((2 * i + 1) * d) % (2 * d) = 0 := by rw [hq, Nat.mul_mod_right]
        omega
      have hmod : ((2 * i + 1) * d) % (2 * d) = d := by
        rw [show (2 * i + 1) * d = (2 * d) * i + d by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hh_prev, Bool.false_or, hpen_new i hi x hx]
      have hpos : 0 < (2 * i + 1) * d := by positivity
      simp [hpos, hy_lt, hmod, hx]
    · have hr'_lt : r' < (2 * r + 1) / 2 := by omega
      have hh_prev := hspec_prev.horz_pass r' hr'_lt i hi x hx
      rw [hh_prev]
      have h2d_dvd : 2 * d ∣ (2 * i + 1) * (2 ^ m / 2 ^ (r' + 1)) := by
        have hdvd : 2 * d ∣ 2 ^ m / 2 ^ (r' + 1) := by
          rw [h2d_eq, two_pow_div_two_pow (by omega : r ≤ m), two_pow_div_two_pow (by omega : r' + 1 ≤ m)]
          exact Nat.pow_dvd_pow 2 (by omega)
        exact dvd_mul_of_dvd_right hdvd _
      have hmod : ¬ (((2 * i + 1) * (2 ^ m / 2 ^ (r' + 1))) % (2 * d) = d) := by
        obtain ⟨q, hq⟩ := h2d_dvd
        rw [hq, Nat.mul_mod_right]
        omega
      simp [hmod]

private lemma passes_spec (m : ℕ) : ∀ n, (n + 1) / 2 ≤ m → PassesSpec m n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hm
    match n with
    | 0 => exact passes_spec_zero m
    | 1 => exact passes_spec_one (by omega)
    | 2 => exact passes_spec_two (by omega)
    | k + 3 =>
      rcases Nat.even_or_odd k with ⟨r0, hk⟩ | ⟨r0, hk⟩
      · have heq : k + 3 = 2 * (r0 + 1) + 1 := by omega
        rw [heq]
        exact passes_spec_even_step (by omega) (by omega)
          (ih (2 * (r0 + 1)) (by omega) (by omega))
          (ih (2 * (r0 + 1) - 1) (by omega) (by omega))
          (ih (2 * (r0 + 1) - 2) (by omega) (by omega))
      · have heq : k + 3 = 2 * (r0 + 1) + 2 := by omega
        rw [heq]
        exact passes_spec_odd_step (by omega) (by omega)
          (ih (2 * (r0 + 1) + 1) (by omega) (by omega))
          (ih (2 * (r0 + 1)) (by omega) (by omega))
          (ih (2 * (r0 + 1) - 1) (by omega) (by omega))

/-! ### Part 2c: Exact difference formula 2 * delta n = 2 * R n + cross n - odd n -/

private def L (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (R k), ∑ j ∈ Finset.range (C k), if M k i j then 1 else 0

private def odd (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (R k), if M k i (C k - 1) then 0 else 1

private def cross : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * cross n + L (n + 1)

private def geoCross (n : ℕ) : ℕ :=
  if n % 2 = 0 then
    ∑ i ∈ Finset.range (R n),
      ((Finset.Ico 1 (side (n + 1))).filter
        (fun y => (passes (side (n + 1)) n).horizontal (2 * i + 1) y = true)).card
  else
    ∑ i ∈ Finset.range (R n),
      ((Finset.Ico 1 (side (n + 1))).filter
        (fun x => (passes (side (n + 1)) n).vertical x (2 * i + 1) = true)).card

private lemma side_succ_eq_two_mul_R (n : ℕ) : side (n + 1) = 2 * R n := by
  unfold side R
  have h : (n + 1 + 1) / 2 = n / 2 + 1 := by omega
  rw [h, pow_succ']

private lemma side_succ_div_step (n : ℕ) : side (n + 1) / 2 ^ (n / 2 + 1) = 1 := by
  unfold side
  have h : (n + 1 + 1) / 2 = n / 2 + 1 := by omega
  rw [h, Nat.div_self (by positivity)]

private lemma two_mul_line_corners (f : ℕ → Bool) (s : ℕ) (hs : 1 ≤ s) (hf0 : f 0 = true) :
    2 * ((Finset.range s).filter (fun y => f y = true ∧ penDown f y = true)).card +
      (if penDown f (s - 1) then 0 else 1) =
    2 + ((Finset.Ico 1 s).filter (fun y => f y = true)).card := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  induction k with
  | zero =>
    have hpen0 : penDown f 0 = true := by unfold penDown; simp
    have hr1 : (Finset.range 1).filter (fun y => f y = true ∧ penDown f y = true) = {0} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · intro hy; omega
      · rintro rfl; exact ⟨by omega, hf0, hpen0⟩
    rw [hr1]
    simp [hpen0]
  | succ k ih =>
    simp only [Nat.add_sub_cancel] at ih ⊢
    have hrange : Finset.range (k + 2) = insert (k + 1) (Finset.range (k + 1)) :=
      Finset.range_add_one
    have hico : Finset.Ico 1 (k + 2) = insert (k + 1) (Finset.Ico 1 (k + 1)) := by
      ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot_r : k + 1 ∉ (Finset.range (k + 1)).filter (fun y => f y = true ∧ penDown f y = true) := by
      simp
    have hnot_i : k + 1 ∉ (Finset.Ico 1 (k + 1)).filter (fun y => f y = true) := by
      simp
    have hpen_eq : ∀ m, penDown f m = decide (((Finset.Ico 1 (m + 1)).filter (fun y => f y = true)).card % 2 = 0) := by
      intro m
      unfold penDown
      have heq : Finset.Icc 1 m = Finset.Ico 1 (m + 1) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [heq]
    rw [hrange, hico, Finset.filter_insert, Finset.filter_insert]
    cases hf : f (k + 1)
    · have hpen_same : penDown f (k + 1) = penDown f k := by
        rw [hpen_eq (k + 1), hpen_eq k, hico, Finset.filter_insert]
        simp [hf]
      simp [hpen_same, ih]
    · simp only [true_and, ite_true, Finset.card_insert_of_notMem hnot_i]
      set c := ((Finset.Ico 1 (k + 1)).filter (fun y => f y = true)).card
      have hpk : penDown f k = decide (c % 2 = 0) := hpen_eq k
      have hpk1 : penDown f (k + 1) = decide ((c + 1) % 2 = 0) := by
        rw [hpen_eq (k + 1), hico, Finset.filter_insert]
        simp [hf, Finset.card_insert_of_notMem hnot_i, c]
      rcases Nat.mod_two_eq_zero_or_one c with hc | hc
      · have hc1 : (c + 1) % 2 = 1 := by omega
        rw [hpk] at ih
        simp only [hc, decide_true, ite_true, add_zero] at ih
        rw [hpk1]
        simp [hc1]
        omega
      · have hc1 : (c + 1) % 2 = 0 := by omega
        rw [hpk] at ih
        simp only [hc, show (1 : ℕ) ≠ 0 by omega, decide_false, Bool.false_eq_true, ite_false] at ih
        rw [hpk1]
        simp only [hc1, decide_true, ite_true, add_zero, Finset.card_insert_of_notMem hnot_r]
        omega

private lemma sum_range_two_mul (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n), f i = ∑ a ∈ Finset.range n, (f (2 * a) + f (2 * a + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, add_assoc]

private lemma two_mul_delta_geo (n : ℕ) :
    2 * delta n = 2 * (R n : ℤ) + (geoCross n : ℤ) - (odd n : ℤ) := by
  unfold delta
  rw [a_eq_corners (n + 1), a_eq_corners_next n]
  unfold grid
  set s := side (n + 1) with hs_def
  have hs_pos : 1 ≤ s := by unfold s side; exact Nat.one_le_pow _ _ (by omega)
  have hs_eq : s = 2 * R n := side_succ_eq_two_mul_R n
  have hd1 : s / 2 ^ (n / 2 + 1) = 1 := side_succ_div_step n
  have hspec_next := passes_spec ((n + 2) / 2) (n + 1) (by omega)
  have hs_pow : s = 2 ^ ((n + 2) / 2) := rfl
  rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
  · -- n = 2 * r (even, upright = true)
    let r := n / 2
    have hn_eq : n = 2 * r := by omega
    have hs_double : s = 2 * side n := by
      unfold s side
      have : (n + 1 + 1) / 2 = (n + 1) / 2 + 1 := by omega
      rw [this, pow_succ']
    have hv_odd_zero : ∀ i y, (passes s n).vertical (2 * i + 1) y = false := by
      rw [hs_double]
      exact (passes_double n (side n) dvd_rfl).2.1
    have hcorners_split : corners s (passes s (n + 1)) = corners s (passes s n) +
        ∑ i ∈ Finset.range (R n),
          ((Finset.range s).filter (fun y =>
            (passes s n).horizontal (2 * i + 1) y = true ∧
            penDown (fun j => (passes s n).horizontal (2 * i + 1) j) y = true)).card := by
      unfold corners
      have hpart : (Finset.univ.filter (fun u : Fin s × Fin s =>
            (passes s (n + 1)).vertical u.1 u.2 = true ∧ (passes s (n + 1)).horizontal u.1 u.2 = true)) =
          (Finset.univ.filter (fun u : Fin s × Fin s =>
            (passes s n).vertical u.1 u.2 = true ∧ (passes s n).horizontal u.1 u.2 = true)) ∪
          (Finset.univ.filter (fun u : Fin s × Fin s =>
            (u.1 : ℕ) % 2 = 1 ∧ (passes s n).horizontal u.1 u.2 = true ∧
            penDown (fun j => (passes s n).horizontal u.1 j) u.2 = true)) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        rw [passes_succ]
        simp only [weave, hpar, decide_true, ite_true, hd1, mul_one, y.isLt, Bool.and_true]
        rcases Nat.mod_two_eq_zero_or_one (x : ℕ) with hx | hx
        · simp [hx]
        · have hvo : (passes s n).vertical x y = false := by
            rw [show (x : ℕ) = 2 * ((x : ℕ) / 2) + 1 by omega]
            exact hv_odd_zero _ _
          have hx1 : 0 < (x : ℕ) ∧ (x : ℕ) < s ∧ (x : ℕ) % 2 = 1 := ⟨by omega, x.isLt, hx⟩
          simp [hvo, hx, hx1, and_comm]
      have hdisj : Disjoint
          (Finset.univ.filter (fun u : Fin s × Fin s =>
            (passes s n).vertical u.1 u.2 = true ∧ (passes s n).horizontal u.1 u.2 = true))
          (Finset.univ.filter (fun u : Fin s × Fin s =>
            (u.1 : ℕ) % 2 = 1 ∧ (passes s n).horizontal u.1 u.2 = true ∧
            penDown (fun j => (passes s n).horizontal u.1 j) u.2 = true)) := by
        rw [Finset.disjoint_left]
        intro ⟨x, y⟩ h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        have hvo : (passes s n).vertical x y = false := by
          rw [show (x : ℕ) = 2 * ((x : ℕ) / 2) + 1 by omega]
          exact hv_odd_zero _ _
        rw [hvo] at h1
        exact Bool.noConfusion h1.1
      rw [hpart, Finset.card_union_of_disjoint hdisj]
      congr 1
      rw [← Finset.card_sigma]
      refine Finset.card_bij
        (fun u _ => (⟨(u.1 : ℕ) / 2, (u.2 : ℕ)⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_
      · intro ⟨x, y⟩ hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma,
          Finset.mem_range] at hu ⊢
        have hx : 2 * ((x : ℕ) / 2) + 1 = x := by omega
        refine ⟨by omega, y.isLt, ?_, ?_⟩
        · simpa [hx] using hu.2.1
        · simpa [hx] using hu.2.2
      · intro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        ext <;> dsimp <;> omega
      · intro ⟨i, y⟩ hy
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hy
        refine ⟨(⟨2 * i + 1, by rw [hs_eq]; omega⟩, ⟨y, hy.2.1⟩), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by omega, hy.2.2.1, hy.2.2.2⟩
        · simp only [Sigma.mk.inj_iff, heq_eq_eq]
          exact ⟨by omega, trivial⟩
    have hsum : ∑ i ∈ Finset.range (R n),
          (2 * ((Finset.range s).filter (fun y =>
            (passes s n).horizontal (2 * i + 1) y = true ∧
            penDown (fun j => (passes s n).horizontal (2 * i + 1) j) y = true)).card +
            (if penDown (fun j => (passes s n).horizontal (2 * i + 1) j) (s - 1) then 0 else 1)) =
        ∑ i ∈ Finset.range (R n),
          (2 + ((Finset.Ico 1 s).filter (fun y => (passes s n).horizontal (2 * i + 1) y = true)).card) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      exact two_mul_line_corners (fun y => (passes s n).horizontal (2 * i + 1) y) s hs_pos
        ((valid_passes s n).hbh (2 * i + 1) (by omega))
    have hodd_eq : ∑ i ∈ Finset.range (R n),
          (if penDown (fun j => (passes s n).horizontal (2 * i + 1) j) (s - 1) then 0 else 1) = odd n := by
      unfold odd
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hpen_M : penDown (fun j => (passes s n).horizontal (2 * i + 1) j) (s - 1) = M n i (C n - 1) := by
        have hv1 : (passes s (n + 1)).vertical (2 * i + 1) (s - 1) =
            penDown (fun j => (passes s n).horizontal (2 * i + 1) j) (s - 1) := by
          rw [passes_succ]
          simp only [weave, hpar, decide_true, ite_true, hd1, mul_one, hv_odd_zero, Bool.false_or]
          have h1 : 0 < 2 * i + 1 := by omega
          have h2 : 2 * i + 1 < s := by rw [hs_eq]; omega
          have h3 : (2 * i + 1) % 2 = 1 := by omega
          have h4 : s - 1 < s := by omega
          simp [h1, h2, h3, h4]
        rw [← hv1]
        have hvp := hspec_next.vert_pass r (by omega) i (by rwa [← hn_eq]) (s - 1) (by omega)
        have hd_r : 2 ^ ((n + 2) / 2) / 2 ^ (r + 1) = 1 := by
          rw [show (n + 2) / 2 = r + 1 by omega, Nat.div_self (by positivity)]
        rw [hd_r, mul_one, mul_one, ← hn_eq, ← hs_pow] at hvp
        rw [hvp]
        congr 1
        have hC : C n = R n := by unfold C R; rw [show (n + 1) / 2 = n / 2 by omega]
        omega
      rw [hpen_M]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hodd_eq, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm (R n) 2] at hsum
    have hgeo : ∑ i ∈ Finset.range (R n),
        ((Finset.Ico 1 s).filter (fun y => (passes s n).horizontal (2 * i + 1) y = true)).card = geoCross n := by
      unfold geoCross; simp [hpar, hs_def]
    rw [hgeo] at hsum
    omega
  · -- n = 2 * r + 1 (odd, upright = false)
    let r := n / 2
    have hn_eq : n = 2 * r + 1 := by omega
    have hs_double : s = 2 * side (2 * r) := by
      unfold s side
      have : (n + 1 + 1) / 2 = (2 * r + 1) / 2 + 1 := by omega
      rw [this, pow_succ']
    have hh_odd_zero : ∀ x i, (passes s n).horizontal x (2 * i + 1) = false := by
      intro x i
      have hstep : (passes s n).horizontal x (2 * i + 1) = (passes s (2 * r)).horizontal x (2 * i + 1) := by
        rw [hn_eq, passes_succ]
        simp [weave, show (2 * r) % 2 = 0 by omega]
      rw [hstep, hs_double]
      exact (passes_double (2 * r) (side (2 * r)) dvd_rfl).2.2.2 x i
    have hcorners_split : corners s (passes s (n + 1)) = corners s (passes s n) +
        ∑ i ∈ Finset.range (R n),
          ((Finset.range s).filter (fun x =>
            (passes s n).vertical x (2 * i + 1) = true ∧
            penDown (fun t => (passes s n).vertical t (2 * i + 1)) x = true)).card := by
      unfold corners
      have hpart : (Finset.univ.filter (fun u : Fin s × Fin s =>
            (passes s (n + 1)).vertical u.1 u.2 = true ∧ (passes s (n + 1)).horizontal u.1 u.2 = true)) =
          (Finset.univ.filter (fun u : Fin s × Fin s =>
            (passes s n).vertical u.1 u.2 = true ∧ (passes s n).horizontal u.1 u.2 = true)) ∪
          (Finset.univ.filter (fun u : Fin s × Fin s =>
            (u.2 : ℕ) % 2 = 1 ∧ (passes s n).vertical u.1 u.2 = true ∧
            penDown (fun t => (passes s n).vertical t u.2) u.1 = true)) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        rw [passes_succ]
        have hpar_ne : n % 2 ≠ 0 := by omega
        simp only [weave, hpar_ne, decide_false, Bool.false_eq_true, ite_false, hd1, mul_one,
          x.isLt, decide_true, Bool.and_true]
        rcases Nat.mod_two_eq_zero_or_one (y : ℕ) with hy | hy
        · simp [hy]
        · have hho : (passes s n).horizontal x y = false := by
            rw [show (y : ℕ) = 2 * ((y : ℕ) / 2) + 1 by omega]
            exact hh_odd_zero _ _
          have hy1 : 0 < (y : ℕ) ∧ (y : ℕ) < s ∧ (y : ℕ) % 2 = 1 := ⟨by omega, y.isLt, hy⟩
          simp [hho, hy, hy1]
      have hdisj : Disjoint
          (Finset.univ.filter (fun u : Fin s × Fin s =>
            (passes s n).vertical u.1 u.2 = true ∧ (passes s n).horizontal u.1 u.2 = true))
          (Finset.univ.filter (fun u : Fin s × Fin s =>
            (u.2 : ℕ) % 2 = 1 ∧ (passes s n).vertical u.1 u.2 = true ∧
            penDown (fun t => (passes s n).vertical t u.2) u.1 = true)) := by
        rw [Finset.disjoint_left]
        intro ⟨x, y⟩ h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        have hho : (passes s n).horizontal x y = false := by
          rw [show (y : ℕ) = 2 * ((y : ℕ) / 2) + 1 by omega]
          exact hh_odd_zero _ _
        rw [hho] at h1
        exact Bool.noConfusion h1.2
      rw [hpart, Finset.card_union_of_disjoint hdisj]
      congr 1
      rw [← Finset.card_sigma]
      refine Finset.card_bij
        (fun u _ => (⟨(u.2 : ℕ) / 2, (u.1 : ℕ)⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_
      · intro ⟨x, y⟩ hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma,
          Finset.mem_range] at hu ⊢
        have hy : 2 * ((y : ℕ) / 2) + 1 = y := by omega
        refine ⟨by omega, x.isLt, ?_, ?_⟩
        · simpa [hy] using hu.2.1
        · simpa [hy] using hu.2.2
      · intro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        ext <;> dsimp <;> omega
      · intro ⟨i, x⟩ hx
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hx
        refine ⟨(⟨x, hx.2.1⟩, ⟨2 * i + 1, by rw [hs_eq]; omega⟩), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by omega, hx.2.2.1, hx.2.2.2⟩
        · simp only [Sigma.mk.inj_iff, heq_eq_eq]
          exact ⟨by omega, trivial⟩
    have hsum : ∑ i ∈ Finset.range (R n),
          (2 * ((Finset.range s).filter (fun x =>
            (passes s n).vertical x (2 * i + 1) = true ∧
            penDown (fun t => (passes s n).vertical t (2 * i + 1)) x = true)).card +
            (if penDown (fun t => (passes s n).vertical t (2 * i + 1)) (s - 1) then 0 else 1)) =
        ∑ i ∈ Finset.range (R n),
          (2 + ((Finset.Ico 1 s).filter (fun x => (passes s n).vertical x (2 * i + 1) = true)).card) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      exact two_mul_line_corners (fun x => (passes s n).vertical x (2 * i + 1)) s hs_pos
        ((valid_passes s n).hbv (2 * i + 1) (by omega))
    have hodd_eq : ∑ i ∈ Finset.range (R n),
          (if penDown (fun t => (passes s n).vertical t (2 * i + 1)) (s - 1) then 0 else 1) = odd n := by
      unfold odd
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hpen_M : penDown (fun t => (passes s n).vertical t (2 * i + 1)) (s - 1) = M n i (C n - 1) := by
        have hh1 : (passes s (n + 1)).horizontal (s - 1) (2 * i + 1) =
            penDown (fun t => (passes s n).vertical t (2 * i + 1)) (s - 1) := by
          rw [passes_succ]
          have hpar_ne : n % 2 ≠ 0 := by omega
          simp only [weave, hpar_ne, decide_false, Bool.false_eq_true, ite_false, hd1, mul_one,
            hh_odd_zero, Bool.false_or]
          have h1 : 0 < 2 * i + 1 := by omega
          have h2 : 2 * i + 1 < s := by rw [hs_eq]; omega
          have h3 : (2 * i + 1) % 2 = 1 := by omega
          have h4 : s - 1 < s := by omega
          simp [h1, h2, h3, h4]
        rw [← hh1]
        have hhp := hspec_next.horz_pass r (by omega) i (by rwa [← hn_eq]) (s - 1) (by omega)
        have hd_r : 2 ^ ((n + 2) / 2) / 2 ^ (r + 1) = 1 := by
          rw [show (n + 2) / 2 = r + 1 by omega, Nat.div_self (by positivity)]
        rw [hd_r, mul_one, Nat.div_one, ← hn_eq, ← hs_pow] at hhp
        rw [hhp]
        congr 1
        have hC : C n = s := by unfold C s side; rw [show (n + 1 + 1) / 2 = (n + 1) / 2 by omega]
        omega
      rw [hpen_M]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hodd_eq, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm (R n) 2] at hsum
    have hgeo : ∑ i ∈ Finset.range (R n),
        ((Finset.Ico 1 s).filter (fun x => (passes s n).vertical x (2 * i + 1) = true)).card = geoCross n := by
      unfold geoCross; simp [hpar, hs_def]
    rw [hgeo] at hsum
    omega

private lemma geoCross_eq_cross (n : ℕ) : geoCross n = cross n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      unfold geoCross cross side R
      simp [passes, boundary]
    | 1 =>
      unfold geoCross cross
      have hspec1 := passes_spec 1 1 (by omega)
      have hv := hspec1.vert_pass 0 (by omega) 0 (by simp [R]) 1 (by omega)
      simp only [Nat.mul_zero, zero_add, one_mul, pow_one, Nat.div_self (by positivity : 0 < 2), M,
        decide_true] at hv
      have hico : Finset.Ico 1 2 = {1} := by decide
      have hfilt : (Finset.Ico 1 2).filter (fun x => (passes 2 1).vertical x 1 = true) = {1} := by
        rw [hico]
        ext x
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · intro h; exact h.1
        · rintro rfl; exact ⟨rfl, hv⟩
      rw [show side 2 = 2 by rfl, show R 1 = 1 by rfl]
      simp only [show ¬ ((1 : ℕ) % 2 = 0) by omega, ite_false, Finset.range_one,
        Finset.sum_singleton, Nat.mul_zero, zero_add, hfilt, Finset.card_singleton]
    | k + 2 =>
      rw [show cross (k + 2) = 2 * cross k + L (k + 1) from rfl, ← ih k (by omega)]
      set s' := side (k + 1) with hs'_def
      have hs_eq : side (k + 3) = 2 * s' := by
        unfold s' side
        have : (k + 3 + 1) / 2 = (k + 1 + 1) / 2 + 1 := by omega
        rw [this, pow_succ']
      have hR_eq : R (k + 2) = 2 * R k := R_add_two k
      rcases Nat.mod_two_eq_zero_or_one k with hpar | hpar
      · -- k = 2 * r (even)
        set r := k / 2
        have hk_eq : k = 2 * r := by omega
        have hpar2 : (k + 2) % 2 = 0 := by omega
        unfold geoCross
        simp only [hpar, hpar2, ite_true, hs_eq, hR_eq]
        have hspec2 := passes_spec (r + 2) (k + 2) (by omega)
        have hspec0 := passes_spec (r + 2) k (by omega)
        have hs2_pow : 2 * s' = 2 ^ (r + 2) := by
          unfold s' side; rw [show (k + 1 + 1) / 2 = r + 1 by omega, ← pow_succ']
        have hs'_eq : s' = 2 * side k := by
          unfold s' side; rw [show (k + 1 + 1) / 2 = (k + 1) / 2 + 1 by omega, pow_succ']
        have hsplit : ∀ i < 2 * R k,
            ((Finset.Ico 1 (2 * s')).filter (fun y => (passes (2 * s') (k + 2)).horizontal (2 * i + 1) y = true)).card =
            ((Finset.Ico 1 s').filter (fun u => (passes s' k).horizontal i u = true)).card +
            ((Finset.range (R (k + 1))).filter (fun v => M (k + 1) v i = true)).card := by
          intro i hi
          have hhi_lt : 2 * i + 1 < 2 * s' := by
            have := side_succ_eq_two_mul_R k; omega
          have hunion : (Finset.Ico 1 (2 * s')).filter (fun y => (passes (2 * s') (k + 2)).horizontal (2 * i + 1) y = true) =
              ((Finset.Ico 1 (2 * s')).filter (fun y => (passes (2 * s') k).horizontal (2 * i + 1) y = true)) ∪
              ((Finset.Ico 1 (2 * s')).filter (fun y => y % 4 = 2 ∧ M (k + 1) (y / 4) i = true)) := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union]
            constructor
            · rintro ⟨hy, hh⟩
              by_cases hm4 : y % 4 = 2
              · right
                refine ⟨hy, hm4, ?_⟩
                have hhp := hspec2.horz_pass r (by omega) (y / 4) (by
                  unfold R; rw [show (2 * r + 1) / 2 = r by omega]
                  have : 2 * s' = 4 * 2 ^ r := by
                    rw [hs2_pow, show r + 2 = 2 + r by omega, pow_add]; norm_num
                  omega) (2 * i + 1) (by omega)
                have hd_r : 2 ^ (r + 2) / 2 ^ (r + 1) = 2 := by
                  rw [two_pow_div_two_pow (by omega), show r + 2 - (r + 1) = 1 by omega, pow_one]
                rw [hd_r, show (2 * (y / 4) + 1) * 2 = y by omega, show 2 * r + 1 = k + 1 by omega,
                  show (2 * i + 1) / 2 = i by omega, ← hs2_pow] at hhp
                rwa [← hhp]
              · left
                refine ⟨hy, ?_⟩
                have hh1 : (passes (2 * s') (k + 2)).horizontal (2 * i + 1) y =
                    (passes (2 * s') k).horizontal (2 * i + 1) y := by
                  rw [passes_succ]
                  have hd_k1 : (2 * s') / 2 ^ ((k + 1) / 2 + 1) = 2 := by
                    rw [hs2_pow, show (k + 1) / 2 + 1 = r + 1 by omega, two_pow_div_two_pow (by omega),
                      show r + 2 - (r + 1) = 1 by omega, pow_one]
                  have hpar1 : (k + 1) % 2 ≠ 0 := by omega
                  simp only [weave, hpar1, decide_false, Bool.false_eq_true, ite_false, hd_k1]
                  have hne : ¬ (y % (2 * 2) = 2) := by omega
                  simp only [hne, and_false, decide_false, Bool.false_and, Bool.or_false]
                  rw [passes_succ]
                  simp [weave, hpar]
                rwa [← hh1]
            · rintro (⟨hy, hh⟩ | ⟨hy, hm4, hM⟩)
              · refine ⟨hy, ?_⟩
                rw [passes_succ]
                have hpar1 : (k + 1) % 2 ≠ 0 := by omega
                simp only [weave, hpar1, decide_false, Bool.false_eq_true, ite_false]
                have hh1 : (passes (2 * s') (k + 1)).horizontal (2 * i + 1) y = true := by
                  rw [passes_succ]; simp [weave, hpar, hh]
                simp [hh1]
              · refine ⟨hy, ?_⟩
                have hhp := hspec2.horz_pass r (by omega) (y / 4) (by
                  unfold R; rw [show (2 * r + 1) / 2 = r by omega]
                  have : 2 * s' = 4 * 2 ^ r := by
                    rw [hs2_pow, show r + 2 = 2 + r by omega, pow_add]; norm_num
                  omega) (2 * i + 1) (by omega)
                have hd_r : 2 ^ (r + 2) / 2 ^ (r + 1) = 2 := by
                  rw [two_pow_div_two_pow (by omega), show r + 2 - (r + 1) = 1 by omega, pow_one]
                rw [hd_r, show (2 * (y / 4) + 1) * 2 = y by omega, show 2 * r + 1 = k + 1 by omega,
                  show (2 * i + 1) / 2 = i by omega, ← hs2_pow] at hhp
                rw [hhp, hM]
          have hdisj : Disjoint
              ((Finset.Ico 1 (2 * s')).filter (fun y => (passes (2 * s') k).horizontal (2 * i + 1) y = true))
              ((Finset.Ico 1 (2 * s')).filter (fun y => y % 4 = 2 ∧ M (k + 1) (y / 4) i = true)) := by
            rw [Finset.disjoint_left]
            intro y h1 h2
            simp only [Finset.mem_filter, Finset.mem_Ico] at h1 h2
            have hfalse : (passes (2 * s') k).horizontal (2 * i + 1) y = false := by
              rw [hs2_pow]
              refine hspec0.horz_dvd (2 * i + 1) y (by omega) (by omega) ?_
              have hR4 : 2 ^ (r + 2) / R k = 4 := by
                unfold R; rw [show k / 2 = r by omega, two_pow_div_two_pow (by omega),
                  show r + 2 - r = 2 by omega]; norm_num
              rw [hR4]
              intro ⟨q, hq⟩; omega
            rw [hfalse] at h1
            exact Bool.noConfusion h1.2
          rw [hunion, Finset.card_union_of_disjoint hdisj]
          congr 1
          · have hdiv_k : 2 ^ ((k + 1) / 2) ∣ s' := by
              rw [hs'_eq]; exact dvd_mul_left _ _
            obtain ⟨_, _, hh_e, hh_o⟩ := passes_double k s' hdiv_k
            refine Finset.card_bij (fun y _ => y / 2) ?_ ?_ ?_
            · intro y hy
              simp only [Finset.mem_filter, Finset.mem_Ico] at hy ⊢
              have hyeven : y % 2 = 0 := by
                by_contra hodd
                have h1 : y = 2 * (y / 2) + 1 := by omega
                have hf := hh_o (2 * i + 1) (y / 2)
                rw [← h1, hy.2] at hf
                exact Bool.noConfusion hf
              refine ⟨⟨by omega, by omega⟩, ?_⟩
              have h1 : 2 * (y / 2) = y := by omega
              have he := hh_e (2 * i + 1) (y / 2)
              rw [h1, show (2 * i + 1) / 2 = i by omega, hy.2] at he
              exact he.symm
            · intro a ha b hb hab
              simp only [Finset.mem_filter, Finset.mem_Ico] at ha hb
              have hae : a % 2 = 0 := by
                by_contra hodd
                have hf := hh_o (2 * i + 1) (a / 2)
                rw [show 2 * (a / 2) + 1 = a by omega, ha.2] at hf
                exact Bool.noConfusion hf
              have hbe : b % 2 = 0 := by
                by_contra hodd
                have hf := hh_o (2 * i + 1) (b / 2)
                rw [show 2 * (b / 2) + 1 = b by omega, hb.2] at hf
                exact Bool.noConfusion hf
              omega
            · intro u hu
              simp only [Finset.mem_filter, Finset.mem_Ico] at hu
              refine ⟨2 * u, ?_, by omega⟩
              simp only [Finset.mem_filter, Finset.mem_Ico]
              refine ⟨⟨by omega, by omega⟩, ?_⟩
              have he := hh_e (2 * i + 1) u
              rw [show (2 * i + 1) / 2 = i by omega] at he
              rw [he, hu.2]
          · refine Finset.card_bij (fun y _ => y / 4) ?_ ?_ ?_
            · intro y hy
              simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hy ⊢
              have h4R : 4 * R (k + 1) = 2 * s' := by
                rw [hs2_pow]; unfold R; rw [show (k + 1) / 2 = r by omega,
                  show r + 2 = 2 + r by omega, pow_add]; norm_num
              exact ⟨by omega, hy.2.2⟩
            · intro a ha b hb hab
              simp only [Finset.mem_filter, Finset.mem_Ico] at ha hb
              omega
            · intro v hv
              simp only [Finset.mem_filter, Finset.mem_range] at hv
              have h4R : 4 * R (k + 1) = 2 * s' := by
                rw [hs2_pow]; unfold R; rw [show (k + 1) / 2 = r by omega,
                  show r + 2 = 2 + r by omega, pow_add]; norm_num
              refine ⟨4 * v + 2, ?_, by omega⟩
              simp only [Finset.mem_filter, Finset.mem_Ico]
              refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
              simpa [show (4 * v + 2) / 4 = v by omega] using hv.2
        rw [Finset.sum_congr rfl fun i hi => hsplit i (Finset.mem_range.mp hi), Finset.sum_add_distrib]
        congr 1
        · rw [sum_range_two_mul]
          have hpair : ∀ a < R k,
              ((Finset.Ico 1 s').filter (fun u => (passes s' k).horizontal (2 * a) u = true)).card =
              ((Finset.Ico 1 s').filter (fun u => (passes s' k).horizontal (2 * a + 1) u = true)).card := by
            intro a _
            congr 1; ext u
            simp only [Finset.mem_filter]
            have heq : (passes s' k).horizontal (2 * a) u = (passes s' k).horizontal (2 * a + 1) u := by
              rw [hs'_eq]
              obtain ⟨_, _, hh_e, hh_o⟩ := passes_double k (side k) dvd_rfl
              rcases Nat.mod_two_eq_zero_or_one u with hu | hu
              · rw [show u = 2 * (u / 2) by omega, hh_e, hh_e,
                  show 2 * a / 2 = a by omega, show (2 * a + 1) / 2 = a by omega]
              · rw [show u = 2 * (u / 2) + 1 by omega, hh_o, hh_o]
            simp [heq]
          rw [Finset.sum_congr rfl fun a ha => by rw [hpair a (Finset.mem_range.mp ha), ← two_mul]]
          rw [← Finset.mul_sum]
        · unfold L
          have hC : C (k + 1) = 2 * R k := C_succ k
          rw [hC, Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.card_filter]
      · -- k = 2 * r + 1 (odd)
        set r := k / 2
        have hk_eq : k = 2 * r + 1 := by omega
        have hpar2 : (k + 2) % 2 ≠ 0 := by omega
        have hpar_ne : k % 2 ≠ 0 := by omega
        unfold geoCross
        simp only [hpar_ne, hpar2, ite_false, hs_eq, hR_eq]
        have hspec3 := passes_spec (r + 2) (k + 2) (by omega)
        have hspec1 := passes_spec (r + 1) k (by omega)
        have hs2_pow : 2 * s' = 2 ^ (r + 2) := by
          unfold s' side; rw [show (k + 1 + 1) / 2 = r + 1 by omega, ← pow_succ']
        have hs'_pow : s' = 2 ^ (r + 1) := by
          unfold s' side; rw [show (k + 1 + 1) / 2 = r + 1 by omega]
        have hsplit : ∀ i < 2 * R k,
            ((Finset.Ico 1 (2 * s')).filter (fun x => (passes (2 * s') (k + 2)).vertical x (2 * i + 1) = true)).card =
            ((Finset.Ico 1 s').filter (fun t => (passes s' k).vertical t i = true)).card +
            ((Finset.range (R (k + 1))).filter (fun u => M (k + 1) u i = true)).card := by
          intro i hi
          have hhi_lt : 2 * i + 1 < 2 * s' := by
            have := side_succ_eq_two_mul_R k; omega
          have hunion : (Finset.Ico 1 (2 * s')).filter (fun x => (passes (2 * s') (k + 2)).vertical x (2 * i + 1) = true) =
              ((Finset.Ico 1 (2 * s')).filter (fun x => x % 2 = 0 ∧ (passes (2 * s') k).vertical x (2 * i + 1) = true)) ∪
              ((Finset.Ico 1 (2 * s')).filter (fun x => x % 2 = 1 ∧ M (k + 1) (x / 2) i = true)) := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union]
            constructor
            · rintro ⟨hx, hv⟩
              rcases Nat.mod_two_eq_zero_or_one x with hxm | hxm
              · left
                refine ⟨hx, hxm, ?_⟩
                have hv1 : (passes (2 * s') (k + 2)).vertical x (2 * i + 1) =
                    (passes (2 * s') k).vertical x (2 * i + 1) := by
                  rw [passes_succ]
                  have hpar1 : (k + 1) % 2 = 0 := by omega
                  have hd_k1 : (2 * s') / 2 ^ ((k + 1) / 2 + 1) = 1 := by
                    rw [hs2_pow, show (k + 1) / 2 + 1 = r + 2 by omega, Nat.div_self (by positivity)]
                  simp only [weave, hpar1, decide_true, ite_true, hd_k1, mul_one]
                  have hne : ¬ (x % 2 = 1) := by omega
                  simp only [hne, and_false, decide_false, Bool.false_and, Bool.or_false]
                  rw [passes_succ]
                  simp [weave, hpar_ne]
                rwa [← hv1]
              · right
                refine ⟨hx, hxm, ?_⟩
                have hvp := hspec3.vert_pass (r + 1) (by omega) (x / 2) (by
                  unfold R; rw [show 2 * (r + 1) / 2 = r + 1 by omega]
                  have : 2 * s' = 2 * 2 ^ (r + 1) := by rw [hs'_pow]
                  omega) (2 * i + 1) (by omega)
                have hd_r : 2 ^ (r + 2) / 2 ^ (r + 1 + 1) = 1 := by
                  rw [show r + 1 + 1 = r + 2 by omega, Nat.div_self (by positivity)]
                rw [hd_r, mul_one, mul_one, show 2 * (x / 2) + 1 = x by omega,
                  show 2 * (r + 1) = k + 1 by omega, show (2 * i + 1) / 2 = i by omega, ← hs2_pow] at hvp
                rwa [← hvp]
            · rintro (⟨hx, _, hv⟩ | ⟨hx, hxm, hM⟩)
              · refine ⟨hx, ?_⟩
                rw [passes_succ]
                have hpar1 : (k + 1) % 2 = 0 := by omega
                simp only [weave, hpar1, decide_true, ite_true]
                have hv1 : (passes (2 * s') (k + 1)).vertical x (2 * i + 1) = true := by
                  rw [passes_succ]; simp [weave, hpar_ne, hv]
                simp [hv1]
              · refine ⟨hx, ?_⟩
                have hvp := hspec3.vert_pass (r + 1) (by omega) (x / 2) (by
                  unfold R; rw [show 2 * (r + 1) / 2 = r + 1 by omega]
                  have : 2 * s' = 2 * 2 ^ (r + 1) := by rw [hs'_pow]
                  omega) (2 * i + 1) (by omega)
                have hd_r : 2 ^ (r + 2) / 2 ^ (r + 1 + 1) = 1 := by
                  rw [show r + 1 + 1 = r + 2 by omega, Nat.div_self (by positivity)]
                rw [hd_r, mul_one, mul_one, show 2 * (x / 2) + 1 = x by omega,
                  show 2 * (r + 1) = k + 1 by omega, show (2 * i + 1) / 2 = i by omega, ← hs2_pow] at hvp
                rw [hvp, hM]
          have hdisj : Disjoint
              ((Finset.Ico 1 (2 * s')).filter (fun x => x % 2 = 0 ∧ (passes (2 * s') k).vertical x (2 * i + 1) = true))
              ((Finset.Ico 1 (2 * s')).filter (fun x => x % 2 = 1 ∧ M (k + 1) (x / 2) i = true)) := by
            rw [Finset.disjoint_left]
            intro x h1 h2
            simp only [Finset.mem_filter] at h1 h2
            omega
          rw [hunion, Finset.card_union_of_disjoint hdisj]
          congr 1
          · have hdiv_k : 2 ^ ((k + 1) / 2) ∣ s' := by
              rw [hs'_pow]; exact Nat.pow_dvd_pow 2 (by omega)
            obtain ⟨hv_e, _, _, _⟩ := passes_double k s' hdiv_k
            refine Finset.card_bij (fun x _ => x / 2) ?_ ?_ ?_
            · intro x hx
              simp only [Finset.mem_filter, Finset.mem_Ico] at hx ⊢
              refine ⟨⟨by omega, by omega⟩, ?_⟩
              have he := hv_e (x / 2) (2 * i + 1)
              rw [show 2 * (x / 2) = x by omega, show (2 * i + 1) / 2 = i by omega, hx.2.2] at he
              exact he.symm
            · intro a ha b hb hab
              simp only [Finset.mem_filter, Finset.mem_Ico] at ha hb
              omega
            · intro t ht
              simp only [Finset.mem_filter, Finset.mem_Ico] at ht
              refine ⟨2 * t, ?_, by omega⟩
              simp only [Finset.mem_filter, Finset.mem_Ico]
              refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
              have he := hv_e t (2 * i + 1)
              rw [show (2 * i + 1) / 2 = i by omega] at he
              rw [he, ht.2]
          · refine Finset.card_bij (fun x _ => x / 2) ?_ ?_ ?_
            · intro x hx
              simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hx ⊢
              have h2R : 2 * R (k + 1) = 2 * s' := by
                rw [hs'_pow]; unfold R; rw [show (k + 1) / 2 = r + 1 by omega]
              exact ⟨by omega, hx.2.2⟩
            · intro a ha b hb hab
              simp only [Finset.mem_filter, Finset.mem_Ico] at ha hb
              omega
            · intro u hu
              simp only [Finset.mem_filter, Finset.mem_range] at hu
              have h2R : 2 * R (k + 1) = 2 * s' := by
                rw [hs'_pow]; unfold R; rw [show (k + 1) / 2 = r + 1 by omega]
              refine ⟨2 * u + 1, ?_, by omega⟩
              simp only [Finset.mem_filter, Finset.mem_Ico]
              refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
              simpa [show (2 * u + 1) / 2 = u by omega] using hu.2
        rw [Finset.sum_congr rfl fun i hi => hsplit i (Finset.mem_range.mp hi), Finset.sum_add_distrib]
        congr 1
        · rw [sum_range_two_mul]
          have hpair : ∀ a < R k,
              ((Finset.Ico 1 s').filter (fun t => (passes s' k).vertical t (2 * a) = true)).card =
              ((Finset.Ico 1 s').filter (fun t => (passes s' k).vertical t (2 * a + 1) = true)).card := by
            intro a ha
            congr 1; ext t
            simp only [Finset.mem_filter, Finset.mem_Ico]
            constructor <;> rintro ⟨ht, hv⟩ <;> refine ⟨ht, ?_⟩
            · have hcy := hspec1.vert_y_const t (2 * a) (2 * a + 1) (by rw [← hs'_pow]; omega)
                (by rw [← hs'_pow]; have := side_succ_eq_two_mul_R k; omega)
                (by rw [← hs'_pow]; have := side_succ_eq_two_mul_R k; omega) (Or.inr (by
                  have hC1 : 2 ^ (r + 1) / C k = 1 := by
                    unfold C; rw [show (k + 1) / 2 = r + 1 by omega, Nat.div_self (by positivity)]
                  rw [hC1, mul_one]; omega))
              rw [← hs'_pow] at hcy
              rwa [← hcy]
            · have hcy := hspec1.vert_y_const t (2 * a) (2 * a + 1) (by rw [← hs'_pow]; omega)
                (by rw [← hs'_pow]; have := side_succ_eq_two_mul_R k; omega)
                (by rw [← hs'_pow]; have := side_succ_eq_two_mul_R k; omega) (Or.inr (by
                  have hC1 : 2 ^ (r + 1) / C k = 1 := by
                    unfold C; rw [show (k + 1) / 2 = r + 1 by omega, Nat.div_self (by positivity)]
                  rw [hC1, mul_one]; omega))
              rw [← hs'_pow] at hcy
              rwa [hcy]
          rw [Finset.sum_congr rfl fun a ha => by rw [hpair a (Finset.mem_range.mp ha), ← two_mul]]
          rw [← Finset.mul_sum]
        · unfold L
          have hC : C (k + 1) = 2 * R k := C_succ k
          rw [hC, Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.card_filter]

private lemma two_mul_delta_eq (n : ℕ) :
    2 * delta n = 2 * (R n : ℤ) + (cross n : ℤ) - (odd n : ℤ) := by
  rw [two_mul_delta_geo, geoCross_eq_cross]

/-! ### Part 3: Unconditional P, Q transitions, col_xor, and Jacobsthal recurrence for odd -/

private lemma P_add_two_even (k r j : ℕ) : P (k + 2) (2 * r) (2 * j) = Q k r j := by
  unfold P Q
  have h1 : xorRange (fun t => M (k + 2) t (2 * j)) (2 * r) =
      xorRange (fun t => xor (M k (t / 2) j) (P (k + 1) j t)) (2 * r) :=
    xorRange_congr fun t _ => M_add_two_even k t j
  rw [h1, xorRange_xor, xorRange_div_two (fun a => M k a j) r, Bool.false_xor]
  change xorRange (fun t => xorRange (fun u => M (k + 1) u t) j) (2 * r) = _
  rw [xorRange_swap]
  refine xorRange_congr fun u _ => ?_
  rw [xorRange_two_mul]
  exact xorRange_congr fun a _ => M_succ_pair_xor k u a

private lemma P_add_two_pair_xor (k r j : ℕ) :
    xor (P (k + 2) (2 * r) (2 * j)) (P (k + 2) (2 * r) (2 * j + 1)) = P k r j := by
  unfold P
  rw [← xorRange_xor]
  have h1 : xorRange (fun t => xor (M (k + 2) t (2 * j)) (M (k + 2) t (2 * j + 1))) (2 * r) =
      xorRange (fun t => M (k + 1) j t) (2 * r) :=
    xorRange_congr fun t _ => M_succ_pair_xor (k + 1) t j
  rw [h1, xorRange_two_mul]
  exact xorRange_congr fun a _ => M_succ_pair_xor k j a

private lemma P_add_two_odd (k r j : ℕ) :
    P (k + 2) (2 * r) (2 * j + 1) = xor (Q k r j) (P k r j) := by
  have h1 := P_add_two_even k r j
  have h2 := P_add_two_pair_xor k r j
  rw [h1] at h2
  cases hq : Q k r j <;> cases hp : P (k + 2) (2 * r) (2 * j + 1) <;>
    simp_all

private lemma Q_add_two_even_even (k r i : ℕ) : Q (k + 2) (2 * r) (2 * i) = Q k r i := by
  unfold Q
  rw [xorRange_two_mul]
  exact xorRange_congr fun a _ => P_add_two_pair_xor k r a

private lemma Q_add_two_even_odd (k r i : ℕ) : Q (k + 2) (2 * r) (2 * i + 1) = false := by
  have hstep : Q (k + 2) (2 * r) (2 * i + 1) =
      xor (Q (k + 2) (2 * r) (2 * i)) (P (k + 2) (2 * r) (2 * i)) := rfl
  rw [hstep, Q_add_two_even_even, P_add_two_even, Bool.xor_self]

private lemma Q_add_two_odd_even (k r i : ℕ) :
    Q (k + 2) (2 * r + 1) (2 * i) = xor (Q k r i) (P (k + 1) i (2 * r)) := by
  unfold Q
  have hstep : ∀ a, P (k + 2) (2 * r + 1) a = xor (P (k + 2) (2 * r) a) (M (k + 2) (2 * r) a) :=
    fun _ => rfl
  rw [xorRange_congr (fun a _ => hstep a), xorRange_xor]
  change xor (Q (k + 2) (2 * r) (2 * i)) (xorRange (fun a => M (k + 2) (2 * r) a) (2 * i)) = _
  rw [Q_add_two_even_even, xorRange_two_mul]
  congr 1
  unfold P
  exact xorRange_congr fun b _ => M_succ_pair_xor (k + 1) (2 * r) b

private lemma Q_add_two_odd_odd (k r i : ℕ) : Q (k + 2) (2 * r + 1) (2 * i + 1) = M k r i := by
  have hstep : Q (k + 2) (2 * r + 1) (2 * i + 1) =
      xor (Q (k + 2) (2 * r + 1) (2 * i)) (P (k + 2) (2 * r + 1) (2 * i)) := rfl
  have hP : P (k + 2) (2 * r + 1) (2 * i) =
      xor (P (k + 2) (2 * r) (2 * i)) (M (k + 2) (2 * r) (2 * i)) := rfl
  rw [hstep, Q_add_two_odd_even, hP, P_add_two_even, M_add_two_even, show 2 * r / 2 = r by omega]
  cases Q k r i <;> cases P (k + 1) i (2 * r) <;> cases M k r i <;> rfl

private lemma col_xor_even (m : ℕ) :
    ∀ j < C (2 * m), P (2 * m) (R (2 * m)) j = decide (j = C (2 * m) - 1) := by
  induction m with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by simp [C] at hj; omega
    subst hj0
    decide
  | succ m ih =>
    have hQ : ∀ u < C (2 * m), Q (2 * m) (R (2 * m)) u = false := by
      intro u hu
      unfold Q
      have hcf : xorRange (fun a => P (2 * m) (R (2 * m)) a) u = xorRange (fun _ => false) u := by
        refine xorRange_congr fun a ha => ?_
        rw [ih a (by omega)]
        have : a ≠ C (2 * m) - 1 := by omega
        simp [this]
      rw [hcf, xorRange_const_false]
    have hR : R (2 * (m + 1)) = 2 * R (2 * m) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega]; exact R_add_two (2 * m)
    have hC : C (2 * (m + 1)) = 2 * C (2 * m) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega]; exact C_add_two (2 * m)
    have hCpos : 1 ≤ C (2 * m) := by unfold C; exact Nat.one_le_pow _ _ (by omega)
    intro j hj
    rw [hR, hC, show 2 * (m + 1) = 2 * m + 2 by omega]
    rw [hC] at hj
    rcases Nat.even_or_odd j with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · rw [show u + u = 2 * u by omega, P_add_two_even, hQ u (by omega)]
      have : 2 * u ≠ 2 * C (2 * m) - 1 := by omega
      simp [this]
    · rw [P_add_two_odd, hQ u (by omega), Bool.false_xor, ih u (by omega), decide_eq_decide]
      omega

private lemma col_xor_odd (m : ℕ) (hm : 1 ≤ m) :
    ∀ j < C (2 * m + 1),
      P (2 * m + 1) (R (2 * m + 1)) j =
        decide (j = R (2 * m + 1) - 1 ∨ j = R (2 * m + 1) ∨ j = C (2 * m + 1) - 1) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  clear hm
  induction m' with
  | zero =>
    intro j hj
    have hj4 : j < 4 := by
      have : C 3 = 4 := by unfold C; norm_num
      simpa [this] using hj
    interval_cases j <;> decide
  | succ m' ih =>
    set k := m' + 1
    have hRpos : 1 ≤ R (2 * k + 1) := by unfold R; exact Nat.one_le_pow _ _ (by omega)
    have hR2 : 2 ≤ R (2 * k + 1) := by
      unfold R; rw [show (2 * k + 1) / 2 = k by omega]
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have hCR : C (2 * k + 1) = 2 * R (2 * k + 1) := by
      unfold C R; rw [show (2 * k + 1 + 1) / 2 = (2 * k + 1) / 2 + 1 by omega, pow_succ']
    have hQ : ∀ u < C (2 * k + 1), Q (2 * k + 1) (R (2 * k + 1)) u = decide (u = R (2 * k + 1)) := by
      intro u hu
      unfold Q
      have hcongr : xorRange (fun a => P (2 * k + 1) (R (2 * k + 1)) a) u =
          xorRange (fun a => xor (decide (a = R (2 * k + 1) - 1)) (decide (a = R (2 * k + 1)))) u := by
        refine xorRange_congr fun a ha => ?_
        rw [ih a (by omega)]
        have hne : a ≠ C (2 * k + 1) - 1 := by omega
        by_cases h1 : a = R (2 * k + 1) - 1
        · have hne0 : R (2 * k + 1) - 1 ≠ R (2 * k + 1) := by omega
          simp [h1, hne0]
        · by_cases h2 : a = R (2 * k + 1)
          · have hne0 : R (2 * k + 1) ≠ R (2 * k + 1) - 1 := by omega
            simp [h2, hne0]
          · simp [h1, h2, hne]
      rw [hcongr, xorRange_xor, xorRange_decide_eq, xorRange_decide_eq]
      by_cases hu_eq : u = R (2 * k + 1)
      · subst hu_eq
        have h1 : R (2 * k + 1) - 1 < R (2 * k + 1) := by omega
        simp [h1]
      · by_cases hu_lt : u < R (2 * k + 1)
        · have h1 : ¬ (R (2 * k + 1) - 1 < u) := by omega
          have h2 : ¬ (R (2 * k + 1) < u) := by omega
          simp [hu_eq, h1, h2]
        · have h1 : R (2 * k + 1) - 1 < u := by omega
          have h2 : R (2 * k + 1) < u := by omega
          simp [hu_eq, h1, h2]
    have hR : R (2 * (k + 1) + 1) = 2 * R (2 * k + 1) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega]; exact R_add_two (2 * k + 1)
    have hC : C (2 * (k + 1) + 1) = 2 * C (2 * k + 1) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega]; exact C_add_two (2 * k + 1)
    intro j hj
    rw [hR, hC, show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega]
    rw [hC] at hj
    rcases Nat.even_or_odd j with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · rw [show u + u = 2 * u by omega, P_add_two_even, hQ u (by omega), decide_eq_decide]
      omega
    · rw [P_add_two_odd, hQ u (by omega), ih u (by omega)]
      by_cases h1 : u = R (2 * k + 1)
      · subst h1
        have hne1 : 2 * R (2 * k + 1) + 1 ≠ 2 * R (2 * k + 1) - 1 := by omega
        have hne2 : 2 * R (2 * k + 1) + 1 ≠ 2 * C (2 * k + 1) - 1 := by omega
        simp [hne1, hne2]
      · simp only [h1, decide_false, Bool.false_xor, false_or, decide_eq_decide]
        omega

private lemma M_last_odd (m : ℕ) :
    M (2 * m + 1) (R (2 * m + 1) - 1) (C (2 * m + 1) - 1) = decide (m % 2 = 1) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hR : R (2 * (m + 1) + 1) = 2 * R (2 * m + 1) := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega]; exact R_add_two (2 * m + 1)
    have hC : C (2 * (m + 1) + 1) = 2 * C (2 * m + 1) := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega]; exact C_add_two (2 * m + 1)
    have hRpos : 1 ≤ R (2 * m + 1) := by unfold R; exact Nat.one_le_pow _ _ (by omega)
    have hCpos : 1 ≤ C (2 * m + 1) := by unfold C; exact Nat.one_le_pow _ _ (by omega)
    rw [hC, show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega,
      show 2 * C (2 * m + 1) - 1 = 2 * (C (2 * m + 1) - 1) + 1 by omega, M_add_two_odd]
    rw [show (R ((2 * m + 1) + 2) - 1) / 2 = R (2 * m + 1) - 1 by rw [R_add_two]; omega,
      show (2 * m + 1) + 1 = 2 * (m + 1) by omega,
      show C (2 * m + 1) - 1 + 1 = R (2 * (m + 1)) by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, R_succ]; omega]
    have hC2 : C (2 * (m + 1)) = R ((2 * m + 1) + 2) := by
      rw [← R_succ]; rfl
    have hR2 : R ((2 * m + 1) + 2) = 2 * R (2 * m + 1) := R_add_two (2 * m + 1)
    rw [col_xor_even (m + 1) (R ((2 * m + 1) + 2) - 1) (by omega), hC2]
    simp only [decide_true, ih]
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · have : (m + 1) % 2 = 1 := by omega
      simp [hm, this]
    · have : (m + 1) % 2 = 0 := by omega
      simp [hm, this]

private lemma M_last_even (m : ℕ) (hm : 1 ≤ m) :
    M (2 * m) (R (2 * m) - 1) (C (2 * m) - 1) = decide (m % 2 = 1) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  clear hm
  induction m' with
  | zero => decide
  | succ m' ih =>
    set k := m' + 1
    have hRpos : 1 ≤ R (2 * k) := by unfold R; exact Nat.one_le_pow _ _ (by omega)
    have hCpos : 1 ≤ C (2 * k) := by unfold C; exact Nat.one_le_pow _ _ (by omega)
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, C_add_two (2 * k),
      show 2 * C (2 * k) - 1 = 2 * (C (2 * k) - 1) + 1 by omega, M_add_two_odd]
    rw [show (R (2 * k + 2) - 1) / 2 = R (2 * k) - 1 by rw [R_add_two]; omega,
      show C (2 * k) - 1 + 1 = R (2 * k + 1) by rw [R_succ]; omega]
    have hC2 : C (2 * k + 1) = R (2 * k + 2) := (R_succ (2 * k + 1)).symm
    have hR2 : R (2 * k + 2) = 2 * R (2 * k) := R_add_two (2 * k)
    rw [col_xor_odd k (by omega) (R (2 * k + 2) - 1) (by omega), hC2]
    simp only [or_true, decide_true, ih]
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · have : (k + 1) % 2 = 1 := by omega
      simp [hk, this]
    · have : (k + 1) % 2 = 0 := by omega
      simp [hk, this]

private lemma M_mid_even (m : ℕ) (hm : 1 ≤ m) :
    M (2 * m) (2 ^ (m - 1) - 1) (C (2 * m) - 1) = decide (m % 2 = 0) ∧
    M (2 * m) (2 ^ (m - 1)) (C (2 * m) - 1) = decide (m % 2 = 1) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  clear hm
  induction m' with
  | zero => decide
  | succ m' ih =>
    set k := m' + 1
    have h2pos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
    have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
    have hRk : R (2 * k + 1) = 2 ^ k := by unfold R; rw [show (2 * k + 1) / 2 = k by omega]
    have hCk : C (2 * k) = 2 ^ k := by unfold C; rw [show (2 * k + 1) / 2 = k by omega]
    have hC2k : C (2 * k + 1) = 2 * 2 ^ k := by
      unfold C; rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, pow_succ']
    have hdiv1 : (2 ^ k - 1) / 2 = 2 ^ (k - 1) - 1 := by omega
    have hdiv2 : 2 ^ k / 2 = 2 ^ (k - 1) := by omega
    constructor
    · rw [show k + 1 - 1 = k by omega, show 2 * (k + 1) = 2 * k + 2 by omega, C_add_two (2 * k),
        show 2 * C (2 * k) - 1 = 2 * (C (2 * k) - 1) + 1 by omega, M_add_two_odd, hdiv1,
        show C (2 * k) - 1 + 1 = R (2 * k + 1) by rw [R_succ]; omega]
      rw [col_xor_odd k (by omega) (2 ^ k - 1) (by omega), hRk]
      simp only [true_or, decide_true, ih.1]
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk
      · have : (k + 1) % 2 = 1 := by omega
        simp [hk, this]
      · have : (k + 1) % 2 = 0 := by omega
        simp [hk, this]
    · rw [show k + 1 - 1 = k by omega, show 2 * (k + 1) = 2 * k + 2 by omega, C_add_two (2 * k),
        show 2 * C (2 * k) - 1 = 2 * (C (2 * k) - 1) + 1 by omega, M_add_two_odd, hdiv2,
        show C (2 * k) - 1 + 1 = R (2 * k + 1) by rw [R_succ]; omega]
      rw [col_xor_odd k (by omega) (2 ^ k) (by omega), hRk]
      simp only [true_or, or_true, decide_true, ih.2]
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk
      · have : (k + 1) % 2 = 1 := by omega
        simp [hk, this]
      · have : (k + 1) % 2 = 0 := by omega
        simp [hk, this]

private lemma odd_step_odd (m : ℕ) :
    (odd (2 * m + 3) : ℤ) = 2 * (odd (2 * m + 1) : ℤ) + (if m % 2 = 1 then 1 else -1) := by
  unfold odd
  have hR : R (2 * m + 3) = 2 * R (2 * m + 1) := R_add_two (2 * m + 1)
  have hC : C (2 * m + 3) = 2 * C (2 * m + 1) := C_add_two (2 * m + 1)
  have hRpos : 1 ≤ R (2 * m + 1) := by unfold R; exact Nat.one_le_pow _ _ (by omega)
  have hCpos : 1 ≤ C (2 * m + 1) := by unfold C; exact Nat.one_le_pow _ _ (by omega)
  have hC_R : C (2 * m + 1) = R (2 * (m + 1)) := by rw [← R_succ]; rfl
  have hC2 : C (2 * (m + 1)) = 2 * R (2 * m + 1) := by rw [← hR, ← R_succ]; rfl
  have hterm : ∀ i < 2 * R (2 * m + 1),
      (if M (2 * m + 3) i (C (2 * m + 3) - 1) then (0 : ℤ) else 1) =
      (if M (2 * m + 1) (i / 2) (C (2 * m + 1) - 1) then (0 : ℤ) else 1) +
      (if i = 2 * R (2 * m + 1) - 1 then (if m % 2 = 1 then 1 else -1) else 0) := by
    intro i hi
    rw [show 2 * m + 3 = (2 * m + 1) + 2 by omega, hC,
      show 2 * C (2 * m + 1) - 1 = 2 * (C (2 * m + 1) - 1) + 1 by omega, M_add_two_odd,
      show C (2 * m + 1) - 1 + 1 = R (2 * (m + 1)) by omega,
      show (2 * m + 1) + 1 = 2 * (m + 1) by omega,
      col_xor_even (m + 1) i (by omega), hC2]
    by_cases heq : i = 2 * R (2 * m + 1) - 1
    · subst heq
      have hdiv : (2 * R (2 * m + 1) - 1) / 2 = R (2 * m + 1) - 1 := by omega
      rw [hdiv, M_last_odd m]
      rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm]
    · simp [heq]
  have hcast : ∀ s : Finset ℕ, ∀ f : ℕ → ℕ, ((∑ i ∈ s, f i : ℕ) : ℤ) = ∑ i ∈ s, (f i : ℤ) :=
    fun _ _ => Nat.cast_sum _ _
  rw [hR, hcast, hcast]
  have hcongr : ∑ i ∈ Finset.range (2 * R (2 * m + 1)),
        ((if M (2 * m + 3) i (C (2 * m + 3) - 1) then 0 else 1 : ℕ) : ℤ) =
      ∑ i ∈ Finset.range (2 * R (2 * m + 1)),
        ((if M (2 * m + 1) (i / 2) (C (2 * m + 1) - 1) then (0 : ℤ) else 1) +
         (if i = 2 * R (2 * m + 1) - 1 then (if m % 2 = 1 then 1 else -1) else 0)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have := hterm i (Finset.mem_range.mp hi)
    cases hM : M (2 * m + 3) i (C (2 * m + 3) - 1) <;> simpa [hM] using this
  rw [hcongr, Finset.sum_add_distrib]
  congr 1
  · have hdouble : ∀ (n : ℕ) (f : ℕ → ℤ),
        ∑ i ∈ Finset.range (2 * n), f (i / 2) = 2 * ∑ a ∈ Finset.range n, f a := by
      intro n f
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, ihn, show (2 * n + 1) / 2 = n by omega, show 2 * n / 2 = n by omega]
        ring
    rw [hdouble (R (2 * m + 1)) (fun a => if M (2 * m + 1) a (C (2 * m + 1) - 1) then (0 : ℤ) else 1)]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    cases M (2 * m + 1) a (C (2 * m + 1) - 1) <;> simp
  · rw [Finset.sum_ite_eq']
    have hmem : 2 * R (2 * m + 1) - 1 ∈ Finset.range (2 * R (2 * m + 1)) := by
      rw [Finset.mem_range]; omega
    simp [hmem]

private lemma odd_step_even (m : ℕ) (hm : 1 ≤ m) :
    (odd (2 * m + 2) : ℤ) = 2 * (odd (2 * m) : ℤ) + (if m % 2 = 1 then 1 else -1) := by
  unfold odd
  have hR : R (2 * m + 2) = 2 * R (2 * m) := R_add_two (2 * m)
  have hC : C (2 * m + 2) = 2 * C (2 * m) := C_add_two (2 * m)
  have hR_pow : R (2 * m) = 2 ^ m := by unfold R; rw [show 2 * m / 2 = m by omega]
  have hR1_pow : R (2 * m + 1) = 2 ^ m := by unfold R; rw [show (2 * m + 1) / 2 = m by omega]
  have hC1_pow : C (2 * m + 1) = 2 * 2 ^ m := by
    unfold C; rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega, pow_succ']
  have h2pos : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
  have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel hm]
  have hCpos : 1 ≤ C (2 * m) := by unfold C; exact Nat.one_le_pow _ _ (by omega)
  have hterm : ∀ i < 2 * R (2 * m),
      (if M (2 * m + 2) i (C (2 * m + 2) - 1) then (0 : ℤ) else 1) =
      (if M (2 * m) (i / 2) (C (2 * m) - 1) then (0 : ℤ) else 1) +
      (if i = 2 ^ m - 1 then (if m % 2 = 0 then 1 else -1) else 0) +
      (if i = 2 ^ m then (if m % 2 = 1 then 1 else -1) else 0) +
      (if i = 2 * 2 ^ m - 1 then (if m % 2 = 1 then 1 else -1) else 0) := by
    intro i hi
    rw [hC, show 2 * C (2 * m) - 1 = 2 * (C (2 * m) - 1) + 1 by omega, M_add_two_odd,
      show C (2 * m) - 1 + 1 = R (2 * m + 1) by rw [R_succ]; omega,
      col_xor_odd m hm i (by omega), hR1_pow, hC1_pow]
    by_cases h1 : i = 2 ^ m - 1
    · subst h1
      have hne2 : 2 ^ m - 1 ≠ 2 ^ m := by omega
      have hne3 : 2 ^ m - 1 ≠ 2 * 2 ^ m - 1 := by omega
      have hdiv : (2 ^ m - 1) / 2 = 2 ^ (m - 1) - 1 := by omega
      rw [hdiv, (M_mid_even m hm).1]
      rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2 <;> simp [hm2, hne2, hne3]
    · by_cases h2 : i = 2 ^ m
      · subst h2
        have hne3 : 2 ^ m ≠ 2 * 2 ^ m - 1 := by omega
        have hdiv : 2 ^ m / 2 = 2 ^ (m - 1) := by omega
        rw [hdiv, (M_mid_even m hm).2]
        rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2 <;> simp [hm2, h1, hne3]
      · by_cases h3 : i = 2 * 2 ^ m - 1
        · subst h3
          have hdiv : (2 * 2 ^ m - 1) / 2 = R (2 * m) - 1 := by omega
          rw [hdiv, M_last_even m hm]
          rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2 <;> simp [hm2, h1, h2]
        · simp [h1, h2, h3]
  have hcast : ∀ s : Finset ℕ, ∀ f : ℕ → ℕ, ((∑ i ∈ s, f i : ℕ) : ℤ) = ∑ i ∈ s, (f i : ℤ) :=
    fun _ _ => Nat.cast_sum _ _
  rw [hR, hcast, hcast]
  have hcongr : ∑ i ∈ Finset.range (2 * R (2 * m)),
        ((if M (2 * m + 2) i (C (2 * m + 2) - 1) then 0 else 1 : ℕ) : ℤ) =
      ∑ i ∈ Finset.range (2 * R (2 * m)),
        (((if M (2 * m) (i / 2) (C (2 * m) - 1) then (0 : ℤ) else 1) +
          (if i = 2 ^ m - 1 then (if m % 2 = 0 then 1 else -1) else 0) +
          (if i = 2 ^ m then (if m % 2 = 1 then 1 else -1) else 0)) +
          (if i = 2 * 2 ^ m - 1 then (if m % 2 = 1 then 1 else -1) else 0)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have := hterm i (Finset.mem_range.mp hi)
    cases hM : M (2 * m + 2) i (C (2 * m + 2) - 1) <;> simpa [hM] using this
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hdouble : ∀ (n : ℕ) (f : ℕ → ℤ),
      ∑ i ∈ Finset.range (2 * n), f (i / 2) = 2 * ∑ a ∈ Finset.range n, f a := by
    intro n f
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, ihn, show (2 * n + 1) / 2 = n by omega, show 2 * n / 2 = n by omega]
      ring
  rw [hdouble (R (2 * m)) (fun a => if M (2 * m) a (C (2 * m) - 1) then (0 : ℤ) else 1)]
  have hmain : ∑ a ∈ Finset.range (R (2 * m)), (if M (2 * m) a (C (2 * m) - 1) then (0 : ℤ) else 1) =
      ∑ a ∈ Finset.range (R (2 * m)), ((if M (2 * m) a (C (2 * m) - 1) then 0 else 1 : ℕ) : ℤ) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    cases M (2 * m) a (C (2 * m) - 1) <;> simp
  rw [hmain]
  have hm1 : 2 ^ m - 1 ∈ Finset.range (2 * R (2 * m)) := by rw [Finset.mem_range]; omega
  have hm2 : 2 ^ m ∈ Finset.range (2 * R (2 * m)) := by rw [Finset.mem_range]; omega
  have hm3 : 2 * 2 ^ m - 1 ∈ Finset.range (2 * R (2 * m)) := by rw [Finset.mem_range]; omega
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [hm1, hm2, hm3, ite_true]
  rcases Nat.mod_two_eq_zero_or_one m with hm_mod | hm_mod <;> simp [hm_mod]

private lemma odd_rec (n : ℕ) :
    (odd (n + 5) : ℤ) = (odd (n + 3) : ℤ) + 2 * (odd (n + 1) : ℤ) := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 := odd_step_odd m
    have h2 := odd_step_odd (m + 1)
    rw [show m + m + 5 = 2 * (m + 1) + 3 by omega,
      show m + m + 3 = 2 * m + 3 by omega,
      show m + m + 1 = 2 * m + 1 by omega]
    rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega] at h2
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · have hm1 : (m + 1) % 2 = 1 := by omega
      simp only [hm, hm1, show (0 : ℕ) ≠ 1 by omega, ite_false, ite_true] at h1 h2
      linarith
    · have hm1 : (m + 1) % 2 = 0 := by omega
      simp only [hm, hm1, show (0 : ℕ) ≠ 1 by omega, ite_false, ite_true] at h1 h2
      linarith
  · have h1 := odd_step_even (m + 1) (by omega)
    have h2 := odd_step_even (m + 2) (by omega)
    rw [show 2 * m + 1 + 5 = 2 * (m + 2) + 2 by omega,
      show 2 * m + 1 + 3 = 2 * (m + 1) + 2 by omega,
      show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
    rw [show 2 * (m + 2) + 2 = 2 * (m + 1) + 4 by omega, show 2 * (m + 2) = 2 * (m + 1) + 2 by omega] at h2
    rw [show 2 * (m + 1) + 4 = 2 * (m + 2) + 2 by omega] at h2
    rcases Nat.mod_two_eq_zero_or_one (m + 1) with hm | hm
    · have hm1 : (m + 2) % 2 = 1 := by omega
      simp only [hm, hm1, show (0 : ℕ) ≠ 1 by omega, ite_false, ite_true] at h1 h2
      linarith
    · have hm1 : (m + 2) % 2 = 0 := by omega
      simp only [hm, hm1, show (0 : ℕ) ≠ 1 by omega, ite_false, ite_true] at h1 h2
      linarith

/-! ### Part 4: 9-bit / 35-state substitution machine and degree-7 recurrence for L -/

private abbrev State := Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool

private def stateAt (k r i : ℕ) : State :=
  (M k r i, P k r i, Q k r i,
   M (k + 1) i (2 * r), M (k + 1) i (2 * r + 1),
   P (k + 1) i (2 * r), P (k + 1) i (2 * r + 1),
   Q (k + 1) i (2 * r), Q (k + 1) i (2 * r + 1))

private def stepState (st : State) : State × State :=
  let (m, p, q, a0, a1, b0, b1, q0, q1) := st
  ((a0, b0, q0, xor m b0, xor (xor m b0) a0, q, xor q p, q, false),
   (a1, b1, q1, xor m b1, xor (xor m b1) a1,
    xor (xor q m) b0, xor (xor (xor (xor q p) m) b0) a0, xor q b0, m))

private lemma stepState_stateAt (k r i : ℕ) :
    stepState (stateAt k r i) = (stateAt (k + 1) i (2 * r), stateAt (k + 1) i (2 * r + 1)) := by
  simp only [stepState, stateAt]
  have hM00 : M (k + 2) (2 * r) (2 * i) = xor (M k r i) (P (k + 1) i (2 * r)) := by
    rw [M_add_two_even, show 2 * r / 2 = r by omega]
  have hM01 : M (k + 2) (2 * r) (2 * i + 1) =
      xor (xor (M k r i) (P (k + 1) i (2 * r))) (M (k + 1) i (2 * r)) := by
    rw [M_add_two_odd, show 2 * r / 2 = r by omega]
    change xor (M k r i) (xor (P (k + 1) i (2 * r)) (M (k + 1) i (2 * r))) = _
    rw [Bool.xor_assoc]
  have hM10 : M (k + 2) (2 * r + 1) (2 * i) = xor (M k r i) (P (k + 1) i (2 * r + 1)) := by
    rw [M_add_two_even, show (2 * r + 1) / 2 = r by omega]
  have hM11 : M (k + 2) (2 * r + 1) (2 * i + 1) =
      xor (xor (M k r i) (P (k + 1) i (2 * r + 1))) (M (k + 1) i (2 * r + 1)) := by
    rw [M_add_two_odd, show (2 * r + 1) / 2 = r by omega]
    change xor (M k r i) (xor (P (k + 1) i (2 * r + 1)) (M (k + 1) i (2 * r + 1))) = _
    rw [Bool.xor_assoc]
  have hP00 : P (k + 2) (2 * r) (2 * i) = Q k r i := P_add_two_even k r i
  have hP01 : P (k + 2) (2 * r) (2 * i + 1) = xor (Q k r i) (P k r i) := P_add_two_odd k r i
  have hP10 : P (k + 2) (2 * r + 1) (2 * i) =
      xor (xor (Q k r i) (M k r i)) (P (k + 1) i (2 * r)) := by
    change xor (P (k + 2) (2 * r) (2 * i)) (M (k + 2) (2 * r) (2 * i)) = _
    rw [hP00, hM00, Bool.xor_assoc]
  have hP11 : P (k + 2) (2 * r + 1) (2 * i + 1) =
      xor (xor (xor (xor (Q k r i) (P k r i)) (M k r i)) (P (k + 1) i (2 * r))) (M (k + 1) i (2 * r)) := by
    change xor (P (k + 2) (2 * r) (2 * i + 1)) (M (k + 2) (2 * r) (2 * i + 1)) = _
    rw [hP01, hM01]
    cases Q k r i <;> cases P k r i <;> cases M k r i <;>
      cases P (k + 1) i (2 * r) <;> cases M (k + 1) i (2 * r) <;> rfl
  rw [hM00, hM01, hM10, hM11, hP00, hP01, hP10, hP11,
    Q_add_two_even_even, Q_add_two_even_odd, Q_add_two_odd_even, Q_add_two_odd_odd]

private def decode (s : Fin 35) : State :=
  match s.val with
  | 0 => (true, false, false, true, false, false, false, false, false)
  | 1 => (false, false, false, true, true, true, false, false, true)
  | 2 => (true, true, false, true, false, false, false, false, false)
  | 3 => (true, false, true, false, true, true, false, true, false)
  | 4 => (true, false, false, true, false, false, true, false, false)
  | 5 => (false, false, false, true, true, true, true, false, true)
  | 6 => (false, true, true, false, false, true, true, true, false)
  | 7 => (true, false, false, true, false, true, true, false, true)
  | 8 => (false, true, false, false, false, true, false, false, true)
  | 9 => (true, true, true, true, false, true, false, true, false)
  | 10 => (false, true, true, true, true, true, false, true, false)
  | 11 => (false, true, false, true, true, false, true, false, false)
  | 12 => (true, true, false, false, true, false, false, false, false)
  | 13 => (false, true, true, false, false, false, true, true, true)
  | 14 => (false, false, true, false, false, true, false, true, false)
  | 15 => (true, true, true, false, true, true, false, true, false)
  | 16 => (true, false, false, false, true, false, false, false, false)
  | 17 => (true, false, false, false, true, false, true, false, false)
  | 18 => (false, false, false, true, true, false, true, false, false)
  | 19 => (true, false, false, true, false, true, false, false, true)
  | 20 => (false, true, true, true, true, true, true, true, false)
  | 21 => (false, false, false, false, false, false, false, false, false)
  | 22 => (false, true, true, false, false, true, false, true, false)
  | 23 => (false, false, false, true, true, false, false, false, false)
  | 24 => (true, true, false, false, true, true, true, false, true)
  | 25 => (true, true, false, true, false, false, true, false, false)
  | 26 => (false, false, true, true, true, false, true, true, true)
  | 27 => (false, false, false, false, false, false, true, false, false)
  | 28 => (false, true, false, false, false, false, true, false, false)
  | 29 => (true, true, true, false, true, false, true, true, true)
  | 30 => (false, true, false, false, false, true, true, false, true)
  | 31 => (true, false, true, false, true, true, true, true, false)
  | 32 => (false, true, false, true, true, false, false, false, false)
  | 33 => (false, false, true, true, true, true, false, true, false)
  | _ => (true, true, true, true, false, true, true, true, false)

private def step0 (s : Fin 35) : Fin 35 :=
  match s.val with
  | 0 => 0 | 1 => 2 | 2 => 4 | 3 => 6 | 4 => 0 | 5 => 2 | 6 => 10 | 7 => 12
  | 8 => 11 | 9 => 15 | 10 => 9 | 11 => 17 | 12 => 18 | 13 => 14 | 14 => 20 | 15 => 22
  | 16 => 23 | 17 => 23 | 18 => 16 | 19 => 12 | 20 => 9 | 21 => 21 | 22 => 10 | 23 => 16
  | 24 => 28 | 25 => 4 | 26 => 31 | 27 => 21 | 28 => 27 | 29 => 33 | 30 => 11 | 31 => 6
  | 32 => 17 | 33 => 34 | _ => 15

private def step1 (s : Fin 35) : Fin 35 :=
  match s.val with
  | 0 => 1 | 1 => 3 | 2 => 5 | 3 => 7 | 4 => 8 | 5 => 9 | 6 => 11 | 7 => 13
  | 8 => 14 | 9 => 5 | 10 => 16 | 11 => 2 | 12 => 19 | 13 => 10 | 14 => 21 | 15 => 19
  | 16 => 7 | 17 => 24 | 18 => 25 | 19 => 26 | 20 => 2 | 21 => 21 | 22 => 27 | 23 => 17
  | 24 => 29 | 25 => 30 | 26 => 9 | 27 => 32 | 28 => 11 | 29 => 29 | 30 => 10 | 31 => 24
  | 32 => 16 | 33 => 17 | _ => 30

private def stateWt (st : State) : ℤ :=
  (if st.2.2.2.1 then 1 else 0) + (if st.2.2.2.2.1 then 1 else 0)

private def iterT : ℕ → Fin 35 → ℤ
  | 0, s => stateWt (decode s)
  | n + 1, s => iterT n (step0 s) + iterT n (step1 s)

private lemma iterT_succ (n : ℕ) (s : Fin 35) :
    iterT (n + 1) s = iterT n (step0 s) + iterT n (step1 s) := rfl

private def vecT : ℕ → List ℤ
  | 0 => (List.finRange 35).map (fun s => stateWt (decode s))
  | n + 1 =>
    let v := vecT n
    (List.finRange 35).map (fun s => v.getD (step0 s).val 0 + v.getD (step1 s).val 0)

private lemma map_finRange35_getD (f : Fin 35 → ℤ) (s : Fin 35) :
    ((List.finRange 35).map f).getD s.val 0 = f s := by
  fin_cases s <;> rfl

private lemma iterT_eq_vecT (n : ℕ) (s : Fin 35) :
    iterT n s = (vecT n).getD s.val 0 := by
  induction n generalizing s with
  | zero =>
    unfold iterT vecT
    exact (map_finRange35_getD (fun s => stateWt (decode s)) s).symm
  | succ n ih =>
    unfold iterT vecT
    rw [map_finRange35_getD, ih (step0 s), ih (step1 s)]

private lemma decode_step (s : Fin 35) :
    stepState (decode s) = (decode (step0 s), decode (step1 s)) := by
  fin_cases s <;> rfl

private lemma rec35_base (s : Fin 35) :
    iterT 7 s - iterT 6 s - 2 * iterT 5 s + 2 * iterT 4 s -
      4 * iterT 3 s + 4 * iterT 1 s - 4 * iterT 0 s = 0 := by
  simp only [iterT_eq_vecT]
  revert s; decide

private lemma rec35 (n : ℕ) (s : Fin 35) :
    iterT (n + 7) s - iterT (n + 6) s - 2 * iterT (n + 5) s + 2 * iterT (n + 4) s -
      4 * iterT (n + 3) s + 4 * iterT (n + 1) s - 4 * iterT n s = 0 := by
  induction n generalizing s with
  | zero => exact rec35_base s
  | succ n ih =>
    have h0 := ih (step0 s)
    have h1 := ih (step1 s)
    have e7 : iterT (n + 1 + 7) s = iterT (n + 7) (step0 s) + iterT (n + 7) (step1 s) := by
      rw [show n + 1 + 7 = (n + 7) + 1 by omega]; rfl
    have e6 : iterT (n + 1 + 6) s = iterT (n + 6) (step0 s) + iterT (n + 6) (step1 s) := by
      rw [show n + 1 + 6 = (n + 6) + 1 by omega]; rfl
    have e5 : iterT (n + 1 + 5) s = iterT (n + 5) (step0 s) + iterT (n + 5) (step1 s) := by
      rw [show n + 1 + 5 = (n + 5) + 1 by omega]; rfl
    have e4 : iterT (n + 1 + 4) s = iterT (n + 4) (step0 s) + iterT (n + 4) (step1 s) := by
      rw [show n + 1 + 4 = (n + 4) + 1 by omega]; rfl
    have e3 : iterT (n + 1 + 3) s = iterT (n + 3) (step0 s) + iterT (n + 3) (step1 s) := by
      rw [show n + 1 + 3 = (n + 3) + 1 by omega]; rfl
    have e1 : iterT (n + 1 + 1) s = iterT (n + 1) (step0 s) + iterT (n + 1) (step1 s) := rfl
    have e0 : iterT (n + 1) s = iterT n (step0 s) + iterT n (step1 s) := rfl
    rw [e7, e6, e5, e4, e3, e1, e0]
    linarith

private def subSum : ℕ → ℕ → ℕ → ℕ → ℤ
  | 0, k, r, i => stateWt (stateAt k r i)
  | n + 1, k, r, i => subSum n (k + 1) i (2 * r) + subSum n (k + 1) i (2 * r + 1)

private lemma subSum_eq_iterT (n : ℕ) :
    ∀ k r i (s : Fin 35), stateAt k r i = decode s → subSum n k r i = iterT n s := by
  induction n with
  | zero =>
    intro k r i s hs
    simp only [subSum, iterT, hs]
  | succ n ih =>
    intro k r i s hs
    have hstep := stepState_stateAt k r i
    rw [hs, decode_step s] at hstep
    have h0 : stateAt (k + 1) i (2 * r) = decode (step0 s) := (Prod.mk.inj hstep).1.symm
    have h1 : stateAt (k + 1) i (2 * r + 1) = decode (step1 s) := (Prod.mk.inj hstep).2.symm
    simp only [subSum, iterT, ih (k + 1) i (2 * r) (step0 s) h0, ih (k + 1) i (2 * r + 1) (step1 s) h1]

private lemma sum_subSum_eq_L (n : ℕ) :
    ∀ k, ∑ r ∈ Finset.range (R k), ∑ i ∈ Finset.range (C k), subSum n k r i = (L (k + n + 1) : ℤ) := by
  induction n with
  | zero =>
    intro k
    unfold L
    rw [Nat.add_zero, Finset.sum_comm, R_succ, C_succ, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.cast_sum]
    have h2 : ∀ m (f : ℕ → ℤ), ∑ j ∈ Finset.range (2 * m), f j =
        ∑ r ∈ Finset.range m, (f (2 * r) + f (2 * r + 1)) := by
      intro m f
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, ihm, add_assoc]
    rw [h2]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [subSum, stateWt, stateAt]
    by_cases h1 : M (k + 1) i (2 * r) = true <;>
      by_cases h2 : M (k + 1) i (2 * r + 1) = true <;> simp [h1, h2]
  | succ n ih =>
    intro k
    simp only [subSum]
    rw [Finset.sum_comm]
    have h2 : ∀ m (f : ℕ → ℤ), ∑ r ∈ Finset.range m, (f (2 * r) + f (2 * r + 1)) =
        ∑ j ∈ Finset.range (2 * m), f j := by
      intro m f
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, ihm, add_assoc]
    have hrew : ∑ i ∈ Finset.range (C k),
          ∑ r ∈ Finset.range (R k), (subSum n (k + 1) i (2 * r) + subSum n (k + 1) i (2 * r + 1)) =
        ∑ i ∈ Finset.range (R (k + 1)), ∑ j ∈ Finset.range (C (k + 1)), subSum n (k + 1) i j := by
      rw [R_succ, C_succ]
      exact Finset.sum_congr rfl fun i _ => h2 (R k) (fun j => subSum n (k + 1) i j)
    rw [hrew, ih (k + 1), show k + 1 + n + 1 = k + (n + 1) + 1 by omega]

private lemma L_succ_eq_iterT (n : ℕ) : (L (n + 1) : ℤ) = iterT n 0 := by
  have hsum := sum_subSum_eq_L n 0
  simp only [R_zero, C_zero, Finset.range_one, Finset.sum_singleton, zero_add] at hsum
  rw [← hsum]
  exact subSum_eq_iterT n 0 0 0 0 rfl

private lemma L_rec (n : ℕ) :
    (L (n + 8) : ℤ) - (L (n + 7) : ℤ) - 2 * (L (n + 6) : ℤ) + 2 * (L (n + 5) : ℤ) -
      4 * (L (n + 4) : ℤ) + 4 * (L (n + 2) : ℤ) - 4 * (L (n + 1) : ℤ) = 0 := by
  simp only [L_succ_eq_iterT]
  exact rec35 n 0

/-! ### Part 5: Initial values, order-11 recurrence for delta, and power series assembly -/

private lemma delta_rec (m : ℕ) :
    delta (m + 12) - delta (m + 11) - 3 * delta (m + 10) + 3 * delta (m + 9) -
      4 * delta (m + 8) + 12 * delta (m + 6) - 8 * delta (m + 5) +
      4 * delta (m + 4) + 4 * delta (m + 3) - 8 * delta (m + 2) + 8 * delta (m + 1) = 0 := by
  have hd1 := two_mul_delta_eq (m + 1)
  have hd2 := two_mul_delta_eq (m + 2)
  have hd3 := two_mul_delta_eq (m + 3)
  have hd4 := two_mul_delta_eq (m + 4)
  have hd5 := two_mul_delta_eq (m + 5)
  have hd6 := two_mul_delta_eq (m + 6)
  have hd7 := two_mul_delta_eq (m + 7)
  have hd8 := two_mul_delta_eq (m + 8)
  have hd9 := two_mul_delta_eq (m + 9)
  have hd10 := two_mul_delta_eq (m + 10)
  have hd11 := two_mul_delta_eq (m + 11)
  have hd12 := two_mul_delta_eq (m + 12)
  have hR3 : (R (m + 3) : ℤ) = 2 * R (m + 1) := by exact_mod_cast R_add_two (m + 1)
  have hR4 : (R (m + 4) : ℤ) = 2 * R (m + 2) := by exact_mod_cast R_add_two (m + 2)
  have hR5 : (R (m + 5) : ℤ) = 2 * R (m + 3) := by exact_mod_cast R_add_two (m + 3)
  have hR6 : (R (m + 6) : ℤ) = 2 * R (m + 4) := by exact_mod_cast R_add_two (m + 4)
  have hR7 : (R (m + 7) : ℤ) = 2 * R (m + 5) := by exact_mod_cast R_add_two (m + 5)
  have hR8 : (R (m + 8) : ℤ) = 2 * R (m + 6) := by exact_mod_cast R_add_two (m + 6)
  have hR9 : (R (m + 9) : ℤ) = 2 * R (m + 7) := by exact_mod_cast R_add_two (m + 7)
  have hR10 : (R (m + 10) : ℤ) = 2 * R (m + 8) := by exact_mod_cast R_add_two (m + 8)
  have hR11 : (R (m + 11) : ℤ) = 2 * R (m + 9) := by exact_mod_cast R_add_two (m + 9)
  have hR12 : (R (m + 12) : ℤ) = 2 * R (m + 10) := by exact_mod_cast R_add_two (m + 10)
  have hc3 : (cross (m + 3) : ℤ) = 2 * cross (m + 1) + L (m + 2) := by
    change ((2 * cross (m + 1) + L (m + 2) : ℕ) : ℤ) = _; push_cast; rfl
  have hc4 : (cross (m + 4) : ℤ) = 2 * cross (m + 2) + L (m + 3) := by
    change ((2 * cross (m + 2) + L (m + 3) : ℕ) : ℤ) = _; push_cast; rfl
  have hc5 : (cross (m + 5) : ℤ) = 2 * cross (m + 3) + L (m + 4) := by
    change ((2 * cross (m + 3) + L (m + 4) : ℕ) : ℤ) = _; push_cast; rfl
  have hc6 : (cross (m + 6) : ℤ) = 2 * cross (m + 4) + L (m + 5) := by
    change ((2 * cross (m + 4) + L (m + 5) : ℕ) : ℤ) = _; push_cast; rfl
  have hc7 : (cross (m + 7) : ℤ) = 2 * cross (m + 5) + L (m + 6) := by
    change ((2 * cross (m + 5) + L (m + 6) : ℕ) : ℤ) = _; push_cast; rfl
  have hc8 : (cross (m + 8) : ℤ) = 2 * cross (m + 6) + L (m + 7) := by
    change ((2 * cross (m + 6) + L (m + 7) : ℕ) : ℤ) = _; push_cast; rfl
  have hc9 : (cross (m + 9) : ℤ) = 2 * cross (m + 7) + L (m + 8) := by
    change ((2 * cross (m + 7) + L (m + 8) : ℕ) : ℤ) = _; push_cast; rfl
  have hc10 : (cross (m + 10) : ℤ) = 2 * cross (m + 8) + L (m + 9) := by
    change ((2 * cross (m + 8) + L (m + 9) : ℕ) : ℤ) = _; push_cast; rfl
  have hc11 : (cross (m + 11) : ℤ) = 2 * cross (m + 9) + L (m + 10) := by
    change ((2 * cross (m + 9) + L (m + 10) : ℕ) : ℤ) = _; push_cast; rfl
  have hc12 : (cross (m + 12) : ℤ) = 2 * cross (m + 10) + L (m + 11) := by
    change ((2 * cross (m + 10) + L (m + 11) : ℕ) : ℤ) = _; push_cast; rfl
  have ho5 := odd_rec m
  have ho6 := odd_rec (m + 1)
  have ho7 := odd_rec (m + 2)
  have ho8 := odd_rec (m + 3)
  have ho9 := odd_rec (m + 4)
  have ho10 := odd_rec (m + 5)
  have ho11 := odd_rec (m + 6)
  have ho12 := odd_rec (m + 7)
  have hL1 := L_rec (m + 1)
  have hL3 := L_rec (m + 3)
  linarith

private lemma odd_init :
    (odd 0 : ℤ) = 0 ∧ (odd 1 : ℤ) = 1 ∧ (odd 2 : ℤ) = 1 ∧ (odd 3 : ℤ) = 1 ∧ (odd 4 : ℤ) = 3 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

private lemma L_init :
    (L 1 : ℤ) = 1 ∧ (L 2 : ℤ) = 3 ∧ (L 3 : ℤ) = 5 ∧ (L 4 : ℤ) = 9 ∧ (L 5 : ℤ) = 17 ∧
    (L 6 : ℤ) = 37 ∧ (L 7 : ℤ) = 73 ∧ (L 8 : ℤ) = 141 ∧ (L 9 : ℤ) = 273 ∧ (L 10 : ℤ) = 541 := by
  simp only [L_succ_eq_iterT, iterT_eq_vecT]
  decide

private lemma delta_init :
    delta 0 = 1 ∧ delta 1 = 1 ∧ delta 2 = 2 ∧ delta 3 = 4 ∧ delta 4 = 6 ∧ delta 5 = 12 ∧
    delta 6 = 21 ∧ delta 7 = 43 ∧ delta 8 = 78 ∧ delta 9 = 156 ∧ delta 10 = 293 ∧ delta 11 = 583 := by
  obtain ⟨ho0, ho1, ho2, ho3, ho4⟩ := odd_init
  have ho5 : (odd 5 : ℤ) = 3 := by have := odd_rec 0; linarith
  have ho6 : (odd 6 : ℤ) = 5 := by have := odd_rec 1; linarith
  have ho7 : (odd 7 : ℤ) = 5 := by have := odd_rec 2; linarith
  have ho8 : (odd 8 : ℤ) = 11 := by have := odd_rec 3; linarith
  have ho9 : (odd 9 : ℤ) = 11 := by have := odd_rec 4; linarith
  have ho10 : (odd 10 : ℤ) = 21 := by have := odd_rec 5; linarith
  have ho11 : (odd 11 : ℤ) = 21 := by have := odd_rec 6; linarith
  obtain ⟨hL1, hL2, hL3, hL4, hL5, hL6, hL7, hL8, hL9, hL10⟩ := L_init
  have hc0 : (cross 0 : ℤ) = 0 := rfl
  have hc1 : (cross 1 : ℤ) = 1 := rfl
  have hc2 : (cross 2 : ℤ) = 1 := by
    have : (cross 2 : ℤ) = 2 * cross 0 + L 1 := by change ((2 * cross 0 + L 1 : ℕ) : ℤ) = _; push_cast; rfl
    linarith
  have hc3 : (cross 3 : ℤ) = 5 := by
    have : (cross 3 : ℤ) = 2 * cross 1 + L 2 := by change ((2 * cross 1 + L 2 : ℕ) : ℤ) = _; push_cast; rfl
    linarith
  have hc4 : (cross 4 : ℤ) = 7 := by
    have : (cross 4 : ℤ) = 2 * cross 2 + L 3 := by change ((2 * cross 2 + L 3 : ℕ) : ℤ) = _; push_cast; rfl
    linarith
  have hc5 : (cross 5 : ℤ) = 19 := by
    have : (cross 5 : ℤ) = 2 * cross 3 + L 4 := by change ((2 * cross 3 + L 4 : ℕ) : ℤ) = _; push_cast; rfl
    linarith
  have hc6 : (cross 6 : ℤ) = 31 := by
    have : (cross 6 : ℤ) = 2 * cross 4 + L 5 := by change ((2 * cross 4 + L 5 : ℕ) : ℤ) = _; push_cast; rfl
    linarith
  have hc7 : (cross 7 : ℤ) = 75 := by
    have : (cross 7 : ℤ) = 2 * cross 5 + L 6 := by change ((2 * cross 5 + L 6 : ℕ) : ℤ) = _; push_cast; rfl
    linarith
  have hc8 : (cross 8 : ℤ) = 135 := by
    have : (cross 8 : ℤ) = 2 * cross 6 + L 7 := by change ((2 * cross 6 + L 7 : ℕ) : ℤ) = _; push_cast; rfl
    linarith
  have hc9 : (cross 9 : ℤ) = 291 := by
    have : (cross 9 : ℤ) = 2 * cross 7 + L 8 := by change ((2 * cross 7 + L 8 : ℕ) : ℤ) = _; push_cast; rfl
    linarith
  have hc10 : (cross 10 : ℤ) = 543 := by
    have : (cross 10 : ℤ) = 2 * cross 8 + L 9 := by change ((2 * cross 8 + L 9 : ℕ) : ℤ) = _; push_cast; rfl
    linarith
  have hc11 : (cross 11 : ℤ) = 1123 := by
    have : (cross 11 : ℤ) = 2 * cross 9 + L 10 := by change ((2 * cross 9 + L 10 : ℕ) : ℤ) = _; push_cast; rfl
    linarith
  have hR : (R 0 : ℤ) = 1 ∧ (R 1 : ℤ) = 1 ∧ (R 2 : ℤ) = 2 ∧ (R 3 : ℤ) = 2 ∧
      (R 4 : ℤ) = 4 ∧ (R 5 : ℤ) = 4 ∧ (R 6 : ℤ) = 8 ∧ (R 7 : ℤ) = 8 ∧
      (R 8 : ℤ) = 16 ∧ (R 9 : ℤ) = 16 ∧ (R 10 : ℤ) = 32 ∧ (R 11 : ℤ) = 32 := by decide
  obtain ⟨hR0, hR1, hR2, hR3, hR4, hR5, hR6, hR7, hR8, hR9, hR10, hR11⟩ := hR
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := two_mul_delta_eq 0; linarith
  · have := two_mul_delta_eq 1; linarith
  · have := two_mul_delta_eq 2; linarith
  · have := two_mul_delta_eq 3; linarith
  · have := two_mul_delta_eq 4; linarith
  · have := two_mul_delta_eq 5; linarith
  · have := two_mul_delta_eq 6; linarith
  · have := two_mul_delta_eq 7; linarith
  · have := two_mul_delta_eq 8; linarith
  · have := two_mul_delta_eq 9; linarith
  · have := two_mul_delta_eq 10; linarith
  · have := two_mul_delta_eq 11; linarith

private lemma coeff_ofNat_mul_X_pow_mul (c : ℤ) (k n : ℕ) (p : ℤ⟦X⟧) :
    coeff n ((PowerSeries.C c * X ^ k) * p) = if k ≤ n then c * coeff (n - k) p else 0 := by
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> simp

private lemma coeff_ofNat_mul_X_pow (c : ℤ) (k n : ℕ) :
    coeff n (PowerSeries.C c * (X : ℤ⟦X⟧) ^ k) = if n = k then c else 0 := by
  rw [coeff_C_mul, coeff_X_pow]
  split_ifs <;> simp

private lemma main_proof :
    (X^2+1)*(2*X^2-1)*(4*X^7-4*X^6+4*X^4-2*X^3+2*X^2+X-1) *
      (mk delta : ℤ⟦X⟧) =
    4*X^11-8*X^10+4*X^9+4*X^8-8*X^7+7*X^6-4*X^5-5*X^4+2*X^3-2*X^2+1 := by
  have hpoly : ((X^2+1)*(2*X^2-1)*(4*X^7-4*X^6+4*X^4-2*X^3+2*X^2+X-1) : ℤ⟦X⟧) =
      PowerSeries.C 8 * X^11 - PowerSeries.C 8 * X^10 + PowerSeries.C 4 * X^9 +
      PowerSeries.C 4 * X^8 - PowerSeries.C 8 * X^7 + PowerSeries.C 12 * X^6 -
      PowerSeries.C 4 * X^4 + PowerSeries.C 3 * X^3 - PowerSeries.C 3 * X^2 -
      PowerSeries.C 1 * X^1 + 1 := by
    simp only [map_ofNat, map_one, pow_one, one_mul]
    ring
  have hrhs : (4*X^11-8*X^10+4*X^9+4*X^8-8*X^7+7*X^6-4*X^5-5*X^4+2*X^3-2*X^2+1 : ℤ⟦X⟧) =
      PowerSeries.C 4 * X^11 - PowerSeries.C 8 * X^10 + PowerSeries.C 4 * X^9 +
      PowerSeries.C 4 * X^8 - PowerSeries.C 8 * X^7 + PowerSeries.C 7 * X^6 -
      PowerSeries.C 4 * X^5 - PowerSeries.C 5 * X^4 + PowerSeries.C 2 * X^3 -
      PowerSeries.C 2 * X^2 + PowerSeries.C 1 * X^0 := by
    simp only [map_ofNat, map_one, pow_zero, mul_one]
  rw [hpoly, hrhs]
  ext n
  simp only [add_mul, sub_mul, one_mul, map_add, map_sub,
    coeff_ofNat_mul_X_pow_mul, coeff_ofNat_mul_X_pow, coeff_mk]
  obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10, hd11⟩ := delta_init
  match n with
  | 0 => simp [hd0]
  | 1 => simp [hd0, hd1]
  | 2 => simp [hd0, hd1, hd2]
  | 3 => simp [hd0, hd1, hd2, hd3]
  | 4 => simp [hd0, hd1, hd2, hd3, hd4]
  | 5 => simp [hd1, hd2, hd3, hd4, hd5]
  | 6 => simp [hd0, hd2, hd3, hd4, hd5, hd6]
  | 7 => simp [hd0, hd1, hd3, hd4, hd5, hd6, hd7]
  | 8 => simp [hd0, hd1, hd2, hd4, hd5, hd6, hd7, hd8]
  | 9 => simp [hd0, hd1, hd2, hd3, hd5, hd6, hd7, hd8, hd9]
  | 10 => simp [hd0, hd1, hd2, hd3, hd4, hd6, hd7, hd8, hd9, hd10]
  | 11 => simp [hd0, hd1, hd2, hd3, hd4, hd5, hd7, hd8, hd9, hd10, hd11]
  | m + 12 =>
    have hrec := delta_rec m
    have h11 : 11 ≤ m + 12 := by omega
    have h10 : 10 ≤ m + 12 := by omega
    have h9 : 9 ≤ m + 12 := by omega
    have h8 : 8 ≤ m + 12 := by omega
    have h7 : 7 ≤ m + 12 := by omega
    have h6 : 6 ≤ m + 12 := by omega
    have h4 : 4 ≤ m + 12 := by omega
    have h3 : 3 ≤ m + 12 := by omega
    have h2 : 2 ≤ m + 12 := by omega
    have h1 : 1 ≤ m + 12 := by omega
    simp only [h11, h10, h9, h8, h7, h6, h4, h3, h2, h1, ite_true,
      show m + 12 - 11 = m + 1 by omega,
      show m + 12 - 10 = m + 2 by omega,
      show m + 12 - 9 = m + 3 by omega,
      show m + 12 - 8 = m + 4 by omega,
      show m + 12 - 7 = m + 5 by omega,
      show m + 12 - 6 = m + 6 by omega,
      show m + 12 - 4 = m + 8 by omega,
      show m + 12 - 3 = m + 9 by omega,
      show m + 12 - 2 = m + 10 by omega,
      show m + 12 - 1 = m + 11 by omega,
      show m + 12 ≠ 11 by omega,
      show m + 12 ≠ 10 by omega,
      show m + 12 ≠ 9 by omega,
      show m + 12 ≠ 8 by omega,
      show m + 12 ≠ 7 by omega,
      show m + 12 ≠ 6 by omega,
      show m + 12 ≠ 5 by omega,
      show m + 12 ≠ 4 by omega,
      show m + 12 ≠ 3 by omega,
      show m + 12 ≠ 2 by omega,
      show m + 12 ≠ 0 by omega,
      ite_false]
    linarith

end OMA.P_oeis_a328079

theorem OMA.solution : type_of% @OMA.S_oeis_a328079.main :=
  OMA.P_oeis_a328079.main_proof

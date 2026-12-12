import OMAStatements.S_mo_420705

namespace OMA.P_mo_420705

open OMA.S_mo_420705

/-! ### Elementary inner-product space and integer lemmas -/

private theorem int_add_left_cancel {a b c : Int} (h : a + b = a + c) : b = c := by
  have h1 := congrArg (fun z : Int => -a + z) h
  rw [← Int.add_assoc, ← Int.add_assoc, Int.add_left_neg, Int.zero_add, Int.zero_add] at h1
  exact h1

private theorem int_nonneg_add_eq_zero {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 0) : a = 0 ∧ b = 0 := by
  have ha_le : a ≤ 0 := by
    have h1 : a + 0 ≤ a + b := Int.add_le_add_left hb a
    rw [Int.add_zero, hab] at h1
    exact h1
  have ha0 : a = 0 := Int.le_antisymm ha_le ha
  rw [ha0, Int.zero_add] at hab
  exact ⟨ha0, hab⟩

private theorem s_add_left_cancel (S : IntInnerSpace) {u v w : S.Vec}
    (h : S.add u v = S.add u w) : v = w := by
  have h1 := congrArg (S.add (S.neg u)) h
  rw [← S.add_assoc, ← S.add_assoc, S.add_left_neg, S.zero_add, S.zero_add] at h1
  exact h1

private theorem s_inner_add_right (S : IntInnerSpace) (u v w : S.Vec) :
    S.inner u (S.add v w) = S.inner u v + S.inner u w := by
  rw [S.inner_symm, S.inner_add_left, S.inner_symm v u, S.inner_symm w u]

private theorem s_inner_zero_left (S : IntInnerSpace) (u : S.Vec) :
    S.inner S.zero u = 0 := by
  apply int_add_left_cancel (a := S.inner S.zero u)
  rw [← S.inner_add_left, S.zero_add, Int.add_zero]

private theorem s_inner_zero_right (S : IntInnerSpace) (u : S.Vec) :
    S.inner u S.zero = 0 := by
  rw [S.inner_symm, s_inner_zero_left]

private theorem c_d_zero (C : IntInnerComplex) (k : Nat) :
    C.d k (C.Omega k).zero = (C.Omega (k + 1)).zero := by
  apply s_add_left_cancel (C.Omega (k + 1)) (u := C.d k (C.Omega k).zero)
  rw [← C.d_add, (C.Omega k).zero_add, (C.Omega (k + 1)).add_zero]

private theorem c_dAdj_zero (C : IntInnerComplex) (k : Nat) :
    C.dAdj k (C.Omega (k + 1)).zero = (C.Omega k).zero := by
  apply s_add_left_cancel (C.Omega k) (u := C.dAdj k (C.Omega (k + 1)).zero)
  rw [← C.dAdj_add, (C.Omega (k + 1)).zero_add, (C.Omega k).add_zero]

private theorem c_dAdj_comp_dAdj (C : IntInnerComplex) (k : Nat) (x : (C.Omega (k + 2)).Vec) :
    C.dAdj k (C.dAdj (k + 1) x) = (C.Omega k).zero := by
  apply ((C.Omega k).inner_eq_zero_iff _).mp
  rw [← C.adj k, ← C.adj (k + 1), C.d_comp_d k, s_inner_zero_left]

/-! ### Part 1: General `n`-form Hodge-Laplace identities -/

theorem part1_general_hodge (C : IntInnerComplex) (n : Nat) :
    (∀ x y : (C.Omega n).Vec,
      (C.Omega n).inner (hodgeLap C n x) y = (C.Omega n).inner x (hodgeLap C n y)) ∧
    (∀ x : (C.Omega 0).Vec,
      (C.Omega 0).inner x (hodgeLap C 0 x) = (C.Omega 1).inner (C.d 0 x) (C.d 0 x) ∧
      0 ≤ (C.Omega 0).inner x (hodgeLap C 0 x) ∧
      (hodgeLap C 0 x = (C.Omega 0).zero ↔ C.d 0 x = (C.Omega 1).zero)) ∧
    (∀ x : (C.Omega (n + 1)).Vec,
      (C.Omega (n + 1)).inner x (hodgeLap C (n + 1) x) =
        (C.Omega (n + 2)).inner (C.d (n + 1) x) (C.d (n + 1) x) +
        (C.Omega n).inner (C.dAdj n x) (C.dAdj n x) ∧
      0 ≤ (C.Omega (n + 1)).inner x (hodgeLap C (n + 1) x) ∧
      (hodgeLap C (n + 1) x = (C.Omega (n + 1)).zero ↔
        C.d (n + 1) x = (C.Omega (n + 2)).zero ∧ C.dAdj n x = (C.Omega n).zero)) ∧
    (∀ (a : (C.Omega n).Vec) (b : (C.Omega (n + 2)).Vec) (h : (C.Omega (n + 1)).Vec),
      hodgeLap C (n + 1) h = (C.Omega (n + 1)).zero →
      (C.Omega (n + 1)).inner (C.d n a) (C.dAdj (n + 1) b) = 0 ∧
      (C.Omega (n + 1)).inner (C.d n a) h = 0 ∧
      (C.Omega (n + 1)).inner (C.dAdj (n + 1) b) h = 0) ∧
    (∀ x : (C.Omega n).Vec, C.d n (hodgeLap C n x) = hodgeLap C (n + 1) (C.d n x)) ∧
    (∀ y : (C.Omega (n + 1)).Vec,
      C.dAdj n (hodgeLap C (n + 1) y) = hodgeLap C n (C.dAdj n y)) := by
  have hharm_succ : ∀ x : (C.Omega (n + 1)).Vec,
      (C.Omega (n + 1)).inner x (hodgeLap C (n + 1) x) =
        (C.Omega (n + 2)).inner (C.d (n + 1) x) (C.d (n + 1) x) +
        (C.Omega n).inner (C.dAdj n x) (C.dAdj n x) ∧
      0 ≤ (C.Omega (n + 1)).inner x (hodgeLap C (n + 1) x) ∧
      (hodgeLap C (n + 1) x = (C.Omega (n + 1)).zero ↔
        C.d (n + 1) x = (C.Omega (n + 2)).zero ∧ C.dAdj n x = (C.Omega n).zero) := by
    intro x
    have henergy :
        (C.Omega (n + 1)).inner x (hodgeLap C (n + 1) x) =
          (C.Omega (n + 2)).inner (C.d (n + 1) x) (C.d (n + 1) x) +
          (C.Omega n).inner (C.dAdj n x) (C.dAdj n x) := by
      unfold hodgeLap; dsimp only
      rw [s_inner_add_right, ← C.adj (n + 1), (C.Omega (n + 1)).inner_symm x (C.d n _),
        C.adj n, (C.Omega n).inner_symm]
    have hnn : 0 ≤ (C.Omega (n + 1)).inner x (hodgeLap C (n + 1) x) := by
      rw [henergy]
      exact Int.add_nonneg ((C.Omega (n + 2)).inner_nonneg _) ((C.Omega n).inner_nonneg _)
    refine ⟨henergy, hnn, ?_⟩
    constructor
    · intro hzero
      have h0 : (C.Omega (n + 1)).inner x (hodgeLap C (n + 1) x) = 0 := by
        rw [hzero, s_inner_zero_right]
      rw [henergy] at h0
      have ⟨hd, hda⟩ := int_nonneg_add_eq_zero
        ((C.Omega (n + 2)).inner_nonneg _) ((C.Omega n).inner_nonneg _) h0
      exact ⟨((C.Omega (n + 2)).inner_eq_zero_iff _).mp hd,
             ((C.Omega n).inner_eq_zero_iff _).mp hda⟩
    · intro ⟨hd, hda⟩
      unfold hodgeLap; dsimp only
      rw [hd, hda, c_dAdj_zero, c_d_zero, (C.Omega (n + 1)).zero_add]
  refine ⟨?_, ?_, hharm_succ, ?_, ?_, ?_⟩
  · -- Self-adjointness of `hodgeLap C n`
    intro x y
    cases n with
    | zero =>
      unfold hodgeLap; dsimp only
      rw [(C.Omega 0).inner_symm (C.dAdj 0 (C.d 0 x)) y, ← C.adj 0,
        (C.Omega 1).inner_symm (C.d 0 y) (C.d 0 x), C.adj 0]
    | succ k =>
      unfold hodgeLap; dsimp only
      rw [(C.Omega (k + 1)).inner_add_left, s_inner_add_right]
      congr 1
      · rw [(C.Omega (k + 1)).inner_symm (C.dAdj (k + 1) _) y, ← C.adj (k + 1),
          (C.Omega (k + 2)).inner_symm (C.d (k + 1) y) (C.d (k + 1) x), C.adj (k + 1)]
      · rw [C.adj k, (C.Omega k).inner_symm (C.dAdj k x) (C.dAdj k y), ← C.adj k,
          (C.Omega (k + 1)).inner_symm]
  · -- Degree 0 energy and harmonic characterization
    intro x
    have he0 : (C.Omega 0).inner x (hodgeLap C 0 x) =
        (C.Omega 1).inner (C.d 0 x) (C.d 0 x) := by
      unfold hodgeLap; dsimp only
      rw [← C.adj 0]
    refine ⟨he0, ?_, ?_⟩
    · rw [he0]; exact (C.Omega 1).inner_nonneg _
    · constructor
      · intro hz
        have h0 : (C.Omega 0).inner x (hodgeLap C 0 x) = 0 := by
          rw [hz, s_inner_zero_right]
        rw [he0] at h0
        exact ((C.Omega 1).inner_eq_zero_iff _).mp h0
      · intro hd0
        unfold hodgeLap; dsimp only
        rw [hd0, c_dAdj_zero]
  · -- Pairwise Hodge orthogonality
    intro a b h hh
    have ⟨hdh, hdah⟩ := (hharm_succ h).2.2.mp hh
    refine ⟨?_, ?_, ?_⟩
    · rw [← C.adj (n + 1), C.d_comp_d n, s_inner_zero_left]
    · rw [C.adj n, hdah, s_inner_zero_right]
    · rw [(C.Omega (n + 1)).inner_symm, ← C.adj (n + 1), hdh, s_inner_zero_left]
  · -- `d_n ∘ Δ_n = Δ_{n+1} ∘ d_n`
    intro x
    cases n with
    | zero =>
      unfold hodgeLap; dsimp only
      rw [C.d_comp_d 0, c_dAdj_zero, (C.Omega 1).zero_add]
    | succ k =>
      unfold hodgeLap; dsimp only
      rw [C.d_add, C.d_comp_d (k + 1), c_dAdj_zero, (C.Omega (k + 2)).zero_add,
        C.d_comp_d k, (C.Omega (k + 2)).add_zero]
  · -- `d_n† ∘ Δ_{n+1} = Δ_n ∘ d_n†`
    intro y
    cases n with
    | zero =>
      unfold hodgeLap; dsimp only
      rw [C.dAdj_add, c_dAdj_comp_dAdj C 0, (C.Omega 0).zero_add]
    | succ k =>
      unfold hodgeLap; dsimp only
      rw [C.dAdj_add, c_dAdj_comp_dAdj C (k + 1), (C.Omega (k + 1)).zero_add,
        c_dAdj_comp_dAdj C k, c_d_zero, (C.Omega (k + 1)).add_zero]

/-! ### Part 2: Explicit `n = 0, 1` local-difference formulas on `K_3` and `C_3` -/

private theorem int_add_four_swap (a b c d : Int) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Int.add_assoc, Int.add_assoc, ← Int.add_assoc b c d, Int.add_comm b c, Int.add_assoc c b d]

private theorem int_sub_sub_cancel (a b c : Int) :
    (b - a) + (c - b) + (a - c) = 0 := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  have h1 : (b + -a) + (c + -b) = c + -a := by
    rw [Int.add_comm b (-a), int_add_four_swap (-a) b c (-b),
      Int.add_comm (-a) c, Int.add_right_neg, Int.add_zero]
  rw [h1, Int.add_comm c (-a), int_add_four_swap (-a) c a (-c),
    Int.add_left_neg, Int.add_right_neg, Int.add_zero]

private theorem int_lap0_id (a b c : Int) :
    (a - c) - (b - a) = (a - b) + (a - c) := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
    Int.neg_add, Int.neg_neg, Int.add_comm (a + -c), Int.add_comm (-b) a]

private theorem int_lap1_up_id (a b c : Int) :
    a + b + c = a - (-c - b) := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.neg_neg,
    Int.add_comm c b, Int.add_assoc]

private theorem int_lap1_id_clean (a b c : Int) :
    (a + b + c) + ((a - b) - (c - a)) = 3 * a := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
    Int.neg_add, Int.neg_neg, Int.add_comm (-c) a, Int.add_assoc a b c]
  have hstep : (a + (b + c)) + ((a + -b) + (a + -c)) =
      (a + (a + a)) + ((b + -b) + (c + -c)) := by
    rw [int_add_four_swap a (-b) a (-c), int_add_four_swap a (b + c) (a + a) (-b + -c),
      int_add_four_swap b c (-b) (-c)]
  rw [hstep, Int.add_right_neg, Int.add_right_neg, Int.add_zero, Int.add_zero]
  have h2 : (2 : Int) * a = a + a := by
    change (1 + 1 : Int) * a = a + a
    rw [Int.add_mul, Int.one_mul]
  have h3 : (3 : Int) * a = a + (a + a) := by
    change (1 + 2 : Int) * a = a + (a + a)
    rw [Int.add_mul, Int.one_mul, h2]
  exact h3.symm

private theorem int_adj0_id (f0 f1 f2 a0 a1 a2 : Int) :
    (f1 - f0) * a0 + (f2 - f1) * a1 + (f0 - f2) * a2 =
      f0 * (a2 - a0) + f1 * (a0 - a1) + f2 * (a1 - a2) := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
    Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
    Int.add_mul, Int.add_mul, Int.add_mul,
    Int.mul_add, Int.mul_add, Int.mul_add,
    Int.neg_mul, Int.neg_mul, Int.neg_mul,
    Int.mul_neg, Int.mul_neg, Int.mul_neg]
  rw [Int.add_assoc (f1 * a0 + -(f0 * a0)),
    Int.add_comm (f2 * a1 + -(f1 * a1)) (f0 * a2 + -(f2 * a2))]
  -- Group as (f0 * a2 - f0 * a0) + (f1 * a0 - f1 * a1) + (f2 * a1 - f2 * a2)
  have h1 : (f1 * a0 + -(f0 * a0)) + ((f0 * a2 + -(f2 * a2)) + (f2 * a1 + -(f1 * a1))) =
      (f0 * a2 + -(f0 * a0)) + ((f1 * a0 + -(f1 * a1)) + (f2 * a1 + -(f2 * a2))) := by
    rw [int_add_four_swap (f0 * a2) (-(f2 * a2)) (f2 * a1) (-(f1 * a1)),
      Int.add_comm (-(f2 * a2)) (-(f1 * a1)),
      ← int_add_four_swap (f0 * a2) (-(f1 * a1)) (f2 * a1) (-(f2 * a2)),
      ← Int.add_assoc (f1 * a0 + -(f0 * a0)),
      int_add_four_swap (f1 * a0) (-(f0 * a0)) (f0 * a2) (-(f1 * a1)),
      Int.add_comm (f1 * a0) (f0 * a2),
      ← int_add_four_swap (f0 * a2) (-(f0 * a0)) (f1 * a0) (-(f1 * a1)),
      Int.add_assoc]
  rw [h1, ← Int.add_assoc]

private theorem int_mul_three_eq_zero {a : Int} (h : (3 : Int) * a = 0) : a = 0 := by
  cases Int.mul_eq_zero.mp h with
  | inl h3 => exact absurd h3 (by decide : (3 : Int) ≠ 0)
  | inr ha => exact ha

theorem part2_triangle_local_diff :
    (∀ f : Fin 3 → Int, triD1 (triD0 f) = 0) ∧
    (∀ (f α : Fin 3 → Int), vec3Inner (triD0 f) α = vec3Inner f (triD0Adj α)) ∧
    (∀ (α : Fin 3 → Int) (c : Int), triD1 α * c = vec3Inner α (triD1Adj c)) ∧
    (∀ f : Fin 3 → Int,
      triLap0 f 0 = (f 0 - f 1) + (f 0 - f 2) ∧
      triLap0 f 1 = (f 1 - f 0) + (f 1 - f 2) ∧
      triLap0 f 2 = (f 2 - f 0) + (f 2 - f 1)) ∧
    (∀ α : Fin 3 → Int,
      triLap1Up α 0 = α 0 - (-α 2 - α 1) ∧
      triLap1Up α 1 = α 1 - (-α 0 - α 2) ∧
      triLap1Up α 2 = α 2 - (-α 1 - α 0) ∧
      triLap1Down α 0 = triD0Adj α 1 - triD0Adj α 0 ∧
      triLap1Down α 1 = triD0Adj α 2 - triD0Adj α 1 ∧
      triLap1Down α 2 = triD0Adj α 0 - triD0Adj α 2) ∧
    (∀ (α : Fin 3 → Int) (e : Fin 3), triLap1 α e = 3 * α e) ∧
    (∀ α : Fin 3 → Int, triLap1 α = (fun _ => 0) ↔ α = (fun _ => 0)) ∧
    (∃ α : Fin 3 → Int, α ≠ (fun _ => 0) ∧ triLap1Down α = (fun _ => 0)) := by
  have hlap1 : ∀ (α : Fin 3 → Int) (e : Fin 3), triLap1 α e = 3 * α e := by
    intro α e
    rcases e with ⟨v, hv⟩
    cases v with
    | zero => exact int_lap1_id_clean (α 0) (α 1) (α 2)
    | succ v1 =>
      cases v1 with
      | zero =>
        change (α 0 + α 1 + α 2) + ((α 1 - α 2) - (α 0 - α 1)) = 3 * α 1
        have hrot : α 0 + α 1 + α 2 = α 1 + α 2 + α 0 := by
          rw [Int.add_assoc, Int.add_comm (α 0), Int.add_assoc]
        rw [hrot]
        exact int_lap1_id_clean (α 1) (α 2) (α 0)
      | succ v2 =>
        cases v2 with
        | zero =>
          change (α 0 + α 1 + α 2) + ((α 2 - α 0) - (α 1 - α 2)) = 3 * α 2
          have hrot : α 0 + α 1 + α 2 = α 2 + α 0 + α 1 := by
            rw [Int.add_comm (α 0 + α 1) (α 2), Int.add_assoc]
          rw [hrot]
          exact int_lap1_id_clean (α 2) (α 0) (α 1)
        | succ v3 =>
          exact absurd hv (Nat.not_lt.mpr (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le v3)))))
  refine ⟨?_, ?_, ?_, ?_, ?_, hlap1, ?_, ?_⟩
  · intro f
    exact int_sub_sub_cancel (f 0) (f 1) (f 2)
  · intro f α
    exact int_adj0_id (f 0) (f 1) (f 2) (α 0) (α 1) (α 2)
  · intro α c
    unfold triD1 vec3Inner triD1Adj
    rw [Int.add_mul, Int.add_mul]
  · intro f
    refine ⟨int_lap0_id (f 0) (f 1) (f 2),
      ?_,
      ?_⟩
    · change (f 1 - f 0) - (f 2 - f 1) = (f 1 - f 0) + (f 1 - f 2)
      rw [int_lap0_id (f 1) (f 2) (f 0), Int.add_comm]
    · change (f 2 - f 1) - (f 0 - f 2) = (f 2 - f 0) + (f 2 - f 1)
      exact int_lap0_id (f 2) (f 0) (f 1)
  · intro α
    refine ⟨int_lap1_up_id (α 0) (α 1) (α 2), ?_, ?_, rfl, rfl, rfl⟩
    · change α 0 + α 1 + α 2 = α 1 - (-α 0 - α 2)
      have hrot : α 0 + α 1 + α 2 = α 1 + α 2 + α 0 := by
        rw [Int.add_assoc, Int.add_comm (α 0), Int.add_assoc]
      rw [hrot]
      exact int_lap1_up_id (α 1) (α 2) (α 0)
    · change α 0 + α 1 + α 2 = α 2 - (-α 1 - α 0)
      have hrot : α 0 + α 1 + α 2 = α 2 + α 0 + α 1 := by
        rw [Int.add_comm (α 0 + α 1) (α 2), Int.add_assoc]
      rw [hrot]
      exact int_lap1_up_id (α 2) (α 0) (α 1)
  · intro α
    constructor
    · intro h
      funext e
      have he := congrFun h e
      rw [hlap1 α e] at he
      exact int_mul_three_eq_zero he
    · intro h
      subst h
      funext e
      rw [hlap1 _ e]
      rfl
  · refine ⟨fun _ => 1, ?_, ?_⟩
    · intro h
      have h0 : (1 : Int) = 0 := congrFun h 0
      exact absurd h0 (by decide : (1 : Int) ≠ 0)
    · funext e
      rcases e with ⟨v, hv⟩
      cases v with
      | zero => rfl
      | succ v1 =>
        cases v1 with
        | zero => rfl
        | succ v2 =>
          cases v2 with
          | zero => rfl
          | succ v3 =>
            exact absurd hv (Nat.not_lt.mpr (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le v3)))))

end OMA.P_mo_420705

theorem OMA.solution : type_of% @OMA.S_mo_420705.main :=
  ⟨OMA.P_mo_420705.part1_general_hodge, OMA.P_mo_420705.part2_triangle_local_diff⟩

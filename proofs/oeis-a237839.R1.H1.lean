import OMAReductions.R_oeis_a237839_R1

-- Step oeis-a237839.R1.H1: hypothesis H1 of reduction oeis-a237839.R1
-- Credit: @ToshikiShimizu
-- 方針: 各 n (4 ≤ n ≤ 104) に条件を満たす k を表 W で与える。例外の n = 5, 9, 25, 77, 104 には 1 個、
-- それ以外には異なる 2 個 (a(n) ≥ 2 なので a(n) ≠ 1)。T(k n) の値は、双子素数の個数を先頭から区間ごとに数える
-- 連鎖で検証した表 TC から引く。素数判定は試し割りの Bool 関数 isP で、Nat.Prime と同値であることを証明する。
-- 表の正しさはカーネル計算 (decide +kernel) で確認する。

namespace OMA.A237839H1

open OMA.S_oeis_a237839

/-- 試し割り: d, d+1, ... で d * d ≤ m の範囲に m の約数がなければ true。fuel は再帰の燃料。 -/
def noDiv (m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d => if m < d * d then true else if m % d = 0 then false else noDiv m fuel (d + 1)

/-- 計算可能な素数判定 (試し割り)。 -/
def isP (m : ℕ) : Bool := decide (2 ≤ m) && noDiv m m 2

theorem noDiv_sound {m : ℕ} (fuel : ℕ) : ∀ d, noDiv m fuel d = true →
    ∀ k, d ≤ k → k < d + fuel → k * k ≤ m → ¬ k ∣ m := by
  induction fuel with
  | zero => intro d _ k h1 h2; omega
  | succ f ih =>
    intro d h k hdk hk hkk hdiv
    simp only [noDiv] at h
    split_ifs at h with h1 h2
    · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · rcases Nat.eq_or_lt_of_le hdk with rfl | hlt
      · exact h2 (Nat.mod_eq_zero_of_dvd hdiv)
      · exact ih (d + 1) h k (by omega) (by omega) hkk hdiv

theorem noDiv_complete {m : ℕ} (hm : m.Prime) (fuel : ℕ) : ∀ d, 2 ≤ d → noDiv m fuel d = true := by
  induction fuel with
  | zero => intro d _; rfl
  | succ f ih =>
    intro d hd
    simp only [noDiv]
    split_ifs with h1 h2
    · rfl
    · exfalso
      rcases hm.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h2) with h | h
      · omega
      · have : m * 2 ≤ m * d := Nat.mul_le_mul_left m hd
        rw [h] at h1 this
        omega
    · exact ih (d + 1) (by omega)

theorem isP_iff (m : ℕ) : isP m = true ↔ m.Prime := by
  constructor
  · intro h
    simp only [isP, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h2, h⟩ := h
    by_contra hp
    have hmf := Nat.minFac_prime (show m ≠ 1 by omega)
    have hle : m.minFac * m.minFac ≤ m := by
      have := Nat.minFac_sq_le_self (by omega : 0 < m) hp
      simpa [sq] using this
    have hm' : m.minFac ≤ m := Nat.minFac_le (by omega)
    exact noDiv_sound m 2 h m.minFac hmf.two_le (by omega) hle (Nat.minFac_dvd m)
  · intro h
    simp only [isP, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h.two_le, noDiv_complete h m 2 le_rfl⟩

/-- p と p + 2 がともに素数か (計算可能版)。 -/
def twB (p : ℕ) : Bool := isP p && isP (p + 2)

theorem T_eq (x : ℕ) : T x = Nat.count (fun p => p.Prime ∧ (p + 2).Prime) (x + 1) := by
  rw [Nat.count_eq_card_filter_range]
  rfl

theorem cnt_step (x d : ℕ) : Nat.count (fun p => p.Prime ∧ (p + 2).Prime) (x + d) =
    Nat.count (fun p => p.Prime ∧ (p + 2).Prime) x + (List.range' x d).countP twB := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show x + (d + 1) = (x + d) + 1 by omega, Nat.count_succ, ih, List.range'_concat,
      List.countP_append, Nat.one_mul, Nat.add_assoc]
    congr 1
    by_cases hp : (x + d).Prime ∧ (x + d + 2).Prime
    · have : twB (x + d) = true := by simp only [twB, Bool.and_eq_true, isP_iff]; exact hp
      simp [hp, this]
    · have : twB (x + d) = false := by
        apply Bool.eq_false_iff.2
        intro h
        simp only [twB, Bool.and_eq_true, isP_iff] at h
        exact hp h
      simp [hp, this]

/-- 表 (y, 個数) の連鎖検証。 -/
def chainOk : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | _, _, [] => true
  | x, c, e :: rest => decide (x ≤ e.1) &&
      (c + (List.range' x (e.1 - x)).countP twB == e.2) && chainOk e.1 e.2 rest

theorem chainOk_sound : ∀ (L : List (ℕ × ℕ)) (x c : ℕ), chainOk x c L = true →
    Nat.count (fun p => p.Prime ∧ (p + 2).Prime) x = c →
    ∀ e ∈ L, Nat.count (fun p => p.Prime ∧ (p + 2).Prime) e.1 = e.2 := by
  intro L
  induction L with
  | nil => intro x c _ _ e he; simp at he
  | cons e rest ih =>
    intro x c h hx f hf
    simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨hle, hc⟩, hrest⟩ := h
    have he : Nat.count (fun p => p.Prime ∧ (p + 2).Prime) e.1 = e.2 := by
      have := cnt_step x (e.1 - x)
      rw [show x + (e.1 - x) = e.1 by omega, hx, hc] at this
      exact this
    rcases List.mem_cons.1 hf with rfl | hf
    · exact he
    · exact ih e.1 e.2 hrest he f hf

-- 双子素数の個数の表 (y, #{p < y | p と p + 2 が素数})。先頭から区間ごとに数えて連鎖的に検証する。
set_option maxRecDepth 100000 in
noncomputable def TC : List (ℕ × ℕ) :=
  [(12, 3),
  (13, 3),
  (14, 3),
  (15, 3),
  (16, 3),
  (17, 3),
  (30, 5),
  (31, 5),
  (32, 5),
  (33, 5),
  (34, 5),
  (35, 5),
  (36, 5),
  (37, 5),
  (38, 5),
  (39, 5),
  (40, 5),
  (41, 5),
  (139, 11),
  (141, 11),
  (142, 11),
  (143, 11),
  (145, 11),
  (146, 11),
  (147, 11),
  (148, 11),
  (149, 11),
  (241, 17),
  (243, 17),
  (244, 17),
  (245, 17),
  (246, 17),
  (247, 17),
  (248, 17),
  (249, 17),
  (250, 17),
  (251, 17),
  (253, 17),
  (254, 17),
  (256, 17),
  (257, 17),
  (259, 17),
  (261, 17),
  (262, 17),
  (265, 17),
  (266, 17),
  (267, 17),
  (268, 17),
  (269, 17),
  (645, 29),
  (646, 29),
  (647, 29),
  (649, 29),
  (650, 29),
  (651, 29),
  (652, 29),
  (657, 29),
  (658, 29),
  (659, 29),
  (1153, 41),
  (1156, 41),
  (1157, 41),
  (1158, 41),
  (1160, 41),
  (1161, 41),
  (1163, 41),
  (1165, 41),
  (1167, 41),
  (1171, 41),
  (1174, 41),
  (1177, 41),
  (1179, 41),
  (1181, 41),
  (1184, 41),
  (1185, 41),
  (1186, 41),
  (1189, 41),
  (1191, 41),
  (1197, 41),
  (1198, 41),
  (1201, 41),
  (1205, 41),
  (1207, 41),
  (1208, 41),
  (1210, 41),
  (1211, 41),
  (1213, 41),
  (1216, 41),
  (1217, 41),
  (1219, 41),
  (1223, 41),
  (1225, 41),
  (1937, 59),
  (1939, 59),
  (1941, 59),
  (2341, 71),
  (2353, 71),
  (2357, 71),
  (2367, 71),
  (2370, 71),
  (2371, 71),
  (2376, 71),
  (2377, 71),
  (3896, 101),
  (3901, 101),
  (3915, 101),
  (6364, 149),
  (6433, 149),
  (6449, 149)]

-- n = 4, ..., 104 の証人 (n, [(k, T(k n)), ...])。
set_option maxRecDepth 100000 in
noncomputable def W : List (ℕ × List (ℕ × ℕ)) :=
  [(4, [(3, 3), (4, 3)]),
  (5, [(3, 3)]),
  (6, [(2, 3), (5, 5)]),
  (7, [(2, 3), (5, 5)]),
  (8, [(2, 3), (4, 5)]),
  (9, [(4, 5)]),
  (10, [(3, 5), (4, 5)]),
  (11, [(1, 3), (3, 5)]),
  (12, [(1, 3), (3, 5)]),
  (13, [(1, 3), (3, 5)]),
  (14, [(1, 3), (10, 11)]),
  (15, [(1, 3), (2, 5)]),
  (16, [(1, 3), (2, 5)]),
  (17, [(2, 5), (15, 17)]),
  (18, [(2, 5), (8, 11)]),
  (19, [(2, 5), (13, 17)]),
  (20, [(2, 5), (7, 11)]),
  (21, [(7, 11), (12, 17)]),
  (22, [(11, 17), (12, 17)]),
  (23, [(6, 11), (11, 17)]),
  (24, [(6, 11), (10, 17)]),
  (25, [(10, 17)]),
  (26, [(10, 17), (25, 29)]),
  (27, [(9, 17), (24, 29)]),
  (28, [(5, 11), (9, 17)]),
  (29, [(1, 5), (5, 11)]),
  (30, [(1, 5), (8, 17)]),
  (31, [(1, 5), (8, 17)]),
  (32, [(1, 5), (8, 17)]),
  (33, [(1, 5), (8, 17)]),
  (34, [(1, 5), (19, 29)]),
  (35, [(1, 5), (4, 11)]),
  (36, [(1, 5), (4, 11)]),
  (37, [(1, 5), (4, 11)]),
  (38, [(1, 5), (7, 17)]),
  (39, [(1, 5), (30, 41)]),
  (40, [(1, 5), (6, 17)]),
  (41, [(6, 17), (16, 29)]),
  (42, [(6, 17), (28, 41)]),
  (43, [(6, 17), (15, 29)]),
  (44, [(6, 17), (27, 41)]),
  (45, [(26, 41), (27, 41)]),
  (46, [(3, 11), (14, 29)]),
  (47, [(3, 11), (14, 29)]),
  (48, [(3, 11), (5, 17)]),
  (49, [(3, 11), (5, 17)]),
  (50, [(5, 17), (13, 29)]),
  (51, [(5, 17), (23, 41)]),
  (52, [(5, 17), (23, 41)]),
  (53, [(5, 17), (22, 41)]),
  (54, [(12, 29), (22, 41)]),
  (55, [(21, 41), (22, 41)]),
  (56, [(21, 41), (42, 71)]),
  (57, [(21, 41), (34, 59)]),
  (58, [(20, 41), (21, 41)]),
  (59, [(11, 29), (20, 41)]),
  (60, [(4, 17), (20, 41)]),
  (61, [(4, 17), (19, 41)]),
  (62, [(4, 17), (19, 41)]),
  (63, [(4, 17), (19, 41)]),
  (64, [(4, 17), (18, 41)]),
  (65, [(4, 17), (10, 29)]),
  (66, [(4, 17), (18, 41)]),
  (67, [(4, 17), (18, 41)]),
  (68, [(17, 41), (18, 41)]),
  (69, [(2, 11), (17, 41)]),
  (70, [(2, 11), (17, 41)]),
  (71, [(2, 11), (17, 41)]),
  (72, [(2, 11), (9, 29)]),
  (73, [(2, 11), (9, 29)]),
  (74, [(2, 11), (16, 41)]),
  (75, [(16, 41), (52, 101)]),
  (76, [(16, 41), (31, 71)]),
  (77, [(15, 41)]),
  (78, [(15, 41), (30, 71)]),
  (79, [(15, 41), (30, 71)]),
  (80, [(3, 17), (15, 41)]),
  (81, [(3, 17), (8, 29)]),
  (82, [(3, 17), (8, 29)]),
  (83, [(3, 17), (14, 41)]),
  (84, [(3, 17), (14, 41)]),
  (85, [(3, 17), (14, 41)]),
  (86, [(3, 17), (14, 41)]),
  (87, [(3, 17), (14, 41)]),
  (88, [(3, 17), (22, 59)]),
  (89, [(3, 17), (13, 41)]),
  (90, [(13, 41), (26, 71)]),
  (91, [(13, 41), (26, 71)]),
  (92, [(7, 29), (13, 41)]),
  (93, [(7, 29), (13, 41)]),
  (94, [(7, 29), (13, 41)]),
  (95, [(25, 71), (41, 101)]),
  (96, [(12, 41), (67, 149)]),
  (97, [(12, 41), (20, 59)]),
  (98, [(12, 41), (24, 71)]),
  (99, [(12, 41), (24, 71)]),
  (100, [(12, 41), (39, 101)]),
  (101, [(12, 41), (63, 149)]),
  (102, [(12, 41), (19, 59)]),
  (103, [(23, 71), (38, 101)]),
  (104, [(62, 149)])]


theorem TC_ok : chainOk 0 0 TC = true := by decide +kernel

theorem T_of_mem {k n c : ℕ} (h : (k * n + 1, c) ∈ TC) : T (k * n) = c := by
  rw [T_eq]
  exact chainOk_sound TC 0 0 TC_ok (by simp) _ h

/-- k が n の良い添字であることの検査 (c = T(k n))。 -/
noncomputable def good (n k c : ℕ) : Bool :=
  decide (1 ≤ k) && decide (k ≤ n) && TC.contains (k * n + 1, c) && isP c && isP (c + 2)

theorem good_sound {n k c : ℕ} (h : good n k c = true) :
    k ∈ (Finset.Icc 1 n).filter (fun k => (T (k * n)).Prime ∧ (T (k * n) + 2).Prime) := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, hm⟩, hc⟩, hc2⟩ := h
  rw [Finset.mem_filter, Finset.mem_Icc, T_of_mem hm]
  exact ⟨⟨h1, h2⟩, (isP_iff c).1 hc, (isP_iff _).1 hc2⟩

/-- a(n) = 1 となりうる例外の n。 -/
def L : List ℕ := [5, 9, 25, 77, 104]

/-- 表の 1 行の検査。 -/
noncomputable def okAt (n : ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | [e] => L.contains n && good n e.1 e.2
  | e1 :: e2 :: _ => good n e1.1 e1.2 && good n e2.1 e2.2 && !(e1.1 == e2.1)

theorem W_fst : W.map Prod.fst = List.range' 4 101 := by decide +kernel

theorem W_ok : W.all (fun e => okAt e.1 e.2) = true := by decide +kernel

end OMA.A237839H1

open OMA.S_oeis_a237839 OMA.A237839H1 in
theorem OMA.solution : OMA.R_oeis_a237839_R1.H1 := by
  intro n hn hle
  have hmem : n ∈ W.map Prod.fst := by
    rw [W_fst, List.mem_range']
    exact ⟨n - 4, by omega, by omega⟩
  obtain ⟨⟨m, ws⟩, hw, hm⟩ := List.mem_map.1 hmem
  simp only at hm
  subst hm
  have hok : okAt m ws = true := List.all_eq_true.1 W_ok _ hw
  match ws, hok with
  | [], h => simp [okAt] at h
  | [e], h =>
    simp only [okAt, Bool.and_eq_true] at h
    obtain ⟨hc, hg⟩ := h
    have hpos : 0 < a m := Finset.card_pos.2 ⟨e.1, good_sound hg⟩
    refine ⟨hpos, fun _ => ?_⟩
    simp only [L, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hc
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hc
  | e1 :: e2 :: _, h =>
    simp only [okAt, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h
    obtain ⟨⟨h1, h2⟩, hne⟩ := h
    have hlt : 1 < a m := Finset.one_lt_card.2 ⟨e1.1, good_sound h1, e2.1, good_sound h2, hne⟩
    exact ⟨by omega, fun h => by omega⟩

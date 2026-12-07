import OMAStatements.S_oeis_a277153
import Mathlib

namespace OMA.P_oeis_a277153
open OMA.S_oeis_a277153

def PN : Nat := 0x441401015041041101005044040101105004054104104404014110100404414010150410411010050440401011050040541041044040141101004048441001048041141001044040481001055041041101005044040101105004054104104404014110100404414010150410411010050440401011050040541041044040141202044040141101004044140101504104110100504404010110500405410410440401411010040441401015041041101005044040101105004054104104404014110100404444000115101004044140101504104110100504404010110500405410410440401411010040484410010480411410010440484410010480404414010150410411010050440401011050040541041044040141101004048140101504104110100504404010110500405410410440401411010040441401015041041041041201005044040101105004054104104404014110100504404010120504450040541041044040141101004044140101504104110100504404010110500405410410440401411010040441401015041041101005048081101005044040101105004094104104404014110100404444000211141001044045540441401015041041101005044040101105004054104104404014110100404414010150410411010050440401021110000444444004114110101504104110100504404010121104004120104504004110101104004144115401015041041101005044040101105004054104104404014110100404414010150410411010050440401011050040541041044040141101004044140101504104110100504404010110500405410410440401411010040441401015041041101005044040101105004054104104404014110100404414010150410411010050440401011110000
def UN : Nat := 0x411020044480011210040
def PT i := (PN >>> (2 * i)) % 4
def U r := (UN >>> (2 * r)) % 4
def T i := if i < 2658 then PT i else if (i - 2658) % 44 = 43 then PT ((i - 2658) / 44) + 2 else U ((i - 2658) % 44)
def W i := if i < 2658 then PT i else if (i - 2658) % 44 = 43 then W ((i - 2658) / 44) + 2 else U ((i - 2658) % 44)
termination_by i
decreasing_by omega

def findD (m : ℕ) : ℕ → ℕ → Option ℕ | _, 0 => none | top, cnt + 1 => if T top != T (top + 7 * m) then some top else findD m (top - 1) cnt
def scan (m B : ℕ) : ℕ → ℕ → Bool
  | 0, prev => decide (B < prev)
  | f + 1, prev => if B < prev then true else match findD m (prev + 2 * m - 1) (2 * m) with | none => false | some i => scan m B f (i + 1)
def allM : ℕ → ℕ → Bool | 0, _ => true | f + 1, m => scan m (min 2657 (2701 - 2 * m)) 2660 0 && allM f (m + 1)
def eqr (m n : ℕ) : ℕ → Bool | 0 => true | k + 1 => (T (n - (k + 1)) == T (n - (k + 1) - 7 * m)) && eqr m n k
def findW (n c : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, m => (decide (9 * m ≤ n + 1) && (T (n - 7 * m) == c) && eqr m n (2 * m - 1)) || findW n c f (m + 1)
def allC (n : ℕ) : ℕ → Bool | 0 => true | c + 1 => findW n c ((n + 1) / 9) 1 && allC n c
def allN : ℕ → Bool | 0 => true | n + 1 => allC n (T n) && allN n
def V (r : ℕ) : Option ℕ := if r % 44 = 43 then none else some (U (r % 44))
def dm (a b : ℕ) : Bool := match V a, V b with | none, none => false | none, some y => decide (y < 2) | some x, none => decide (x < 2) | some x, some y => x != y
def de (a b : ℕ) : Bool := match V a, V b with | some x, some y => x == y | _, _ => false
def loc (r c : ℕ) : Bool := (V (r + 81) == some c && de (r + 87) (r + 80)) || (V (r + 74) == some c && de (r + 87) (r + 73) && de (r + 86) (r + 72) && de (r + 85) (r + 71))

lemma K1 : allM 1350 1 = true := by decide +kernel
lemma K3 : allN 2720 = true := by decide +kernel
lemma K2a : ((List.range 44).all fun d => d == 0 || (List.range 44).any fun r => dm r (r + d)) = true := by decide +kernel
lemma K2b : ((List.range 22).all fun m => (List.range 44).all fun ρ => m == 0 || (List.range (2 * m)).any fun j => dm (ρ + j) (ρ + j + 7 * m)) = true := by decide +kernel
lemma K4 : ((List.range 44).all fun r => if r = 43 then loc r 0 && loc r 1 else (List.range (U r)).all fun c => loc r c) = true := by decide +kernel

lemma W_lt {i} (h : i < 2658) : W i = PT i := by rw [W]; simp [h]
lemma W_sp q : W (2658 + 44 * q + 43) = W q + 2 := by
  rw [W]; simp only [show ¬ 2658 + 44 * q + 43 < 2658 by omega, show (2658 + 44 * q + 43 - 2658) % 44 = 43 by omega,
    show (2658 + 44 * q + 43 - 2658) / 44 = q by omega, if_true, if_false]
lemma W_ns {i} (h : 2658 ≤ i) (h2 : (i - 2658) % 44 ≠ 43) : W i = U ((i - 2658) % 44) := by rw [W]; simp only [show ¬ i < 2658 by omega, h2, if_false]

lemma W_eq_T i (hi : i < 119610) : W i = T i := by
  by_cases h : i < 2658; · rw [W_lt h]; simp [T, h]
  by_cases h2 : (i - 2658) % 44 = 43
  · obtain ⟨q, hq, rfl⟩ : ∃ q, q < 2658 ∧ i = 2658 + 44 * q + 43 := ⟨(i - 2658) / 44, by omega, by omega⟩
    rw [W_sp, W_lt hq]; unfold T
    simp only [show ¬ 2658 + 44 * q + 43 < 2658 by omega, show (2658 + 44 * q + 43 - 2658) % 44 = 43 by omega,
      show (2658 + 44 * q + 43 - 2658) / 44 = q by omega, if_true, if_false]
  · rw [W_ns (by omega) h2]; simp [T, h, h2]

lemma finW m s (hm : 0 < m) (h1 : s < 2658) (h2 : s + 2 * m ≤ 2701) : ∃ j < 2 * m, W (s + j) ≠ W (s + j + 7 * m) := by
  have fd : ∀ cnt top i, findD m top cnt = some i → i ≤ top ∧ top < i + cnt ∧ T i ≠ T (i + 7 * m) := fun cnt => by
    induction cnt with
    | zero => intro _ _ h; simp [findD] at h
    | succ cnt ih =>
      intro top i h; unfold findD at h; split_ifs at h with hc
      · obtain rfl : top = i := by simpa using h
        exact ⟨le_rfl, by omega, by simpa using hc⟩
      · obtain ⟨_, _, c⟩ := ih _ _ h; exact ⟨by omega, by omega, c⟩
  have sc : ∀ f B prev, scan m B f prev = true → ∀ s, prev ≤ s → s ≤ B → ∃ j < 2 * m, T (s + j) ≠ T (s + j + 7 * m) := fun f B => by
    induction f with
    | zero => intro prev h s _ _; simp [scan] at h; omega
    | succ f ih =>
      intro prev h s _ _; unfold scan at h; simp only [show ¬ B < prev by omega, if_false] at h
      cases hf : findD m (prev + 2 * m - 1) (2 * m) with
      | none => simp [hf] at h
      | some i =>
        rw [hf] at h; obtain ⟨_, _, c⟩ := fd _ _ _ hf
        if hs : s ≤ i then exact ⟨i - s, by omega, by rwa [show s + (i - s) = i by omega]⟩ else exact ih _ h s (by omega) (by omega)
  have am : ∀ f m0, allM f m0 = true → ∀ k, m0 ≤ k → k < m0 + f → k = m → ∀ s ≤ min 2657 (2701 - 2 * k), ∃ j < 2 * k, T (s + j) ≠ T (s + j + 7 * k) := fun f => by
    induction f with
    | zero => intro _ _ _ _ _; omega
    | succ f ih =>
      intro m0 h k _ _ he s hs; unfold allM at h; rw [Bool.and_eq_true] at h
      if hk : k = m0 then subst hk; subst he; exact sc _ _ _ h.1 s (Nat.zero_le _) hs else exact ih _ h.2 k (by omega) (by omega) he s hs
  obtain ⟨j, hj, h⟩ := am 1350 1 K1 m (by omega) (by omega) rfl s (le_min (by omega) (by omega))
  exact ⟨j, hj, by rwa [W_eq_T _ (by omega), W_eq_T _ (by omega)]⟩

def Wit (f : ℕ → ℕ) n c m := 0 < m ∧ 9 * m ≤ n + 1 ∧ f (n - 7 * m) = c ∧ ∀ j, 1 ≤ j → j < 2 * m → f (n - j) = f (n - j - 7 * m)

lemma W_some {i ρ x} (hi : 2658 ≤ i) (hρ : ρ % 44 = (i - 2658) % 44) (h : V ρ = some x) : W i = x := by
  unfold V at h; split_ifs at h with h1; rw [W_ns hi (by omega), ← hρ]; simpa using h
lemma W_none {i ρ} (hi : 2658 ≤ i) (hρ : ρ % 44 = (i - 2658) % 44) (h : V ρ = none) : 2 ≤ W i := by
  unfold V at h; split_ifs at h with h1; rw [show i = 2658 + 44 * ((i - 2658) / 44) + 43 by omega, W_sp]; omega

lemma dm_ok {i1 i2 a b} (h1 : 2658 ≤ i1) (h2 : 2658 ≤ i2) (ha : a % 44 = (i1 - 2658) % 44) (hb : b % 44 = (i2 - 2658) % 44) (h : dm a b = true) : W i1 ≠ W i2 := by
  unfold dm at h; cases hA : V a <;> cases hB : V b <;> rw [hA, hB] at h <;> simp at h
  · have := W_none h1 ha hA; have := W_some h2 hb hB; omega
  · have := W_none h2 hb hB; have := W_some h1 ha hA; omega
  · have := W_some h1 ha hA; have := W_some h2 hb hB; omega

lemma de_ok {i1 i2 a b} (h1 : 2658 ≤ i1) (h2 : 2658 ≤ i2) (ha : a % 44 = (i1 - 2658) % 44) (hb : b % 44 = (i2 - 2658) % 44) (h : de a b = true) : W i1 = W i2 := by
  unfold de at h; cases hA : V a <;> cases hB : V b <;> rw [hA, hB] at h <;> simp at h
  have := W_some h1 ha hA; have := W_some h2 hb hB; omega

lemma noPow : ∀ m, 0 < m → ∀ s, ∃ j < 2 * m, W (s + j) ≠ W (s + j + 7 * m) := fun m => by
  have c1 d (hd : d < 44) (hd0 : d ≠ 0) : ∃ r < 44, dm r (r + d) = true := by
    have h := List.all_eq_true.1 K2a d (List.mem_range.2 hd)
    simpa only [Bool.or_eq_true, beq_iff_eq, hd0, false_or, List.any_eq_true, List.mem_range] using h
  have c2 k ρ (hk : k < 22) (hk0 : k ≠ 0) (hρ : ρ < 44) : ∃ j < 2 * k, dm (ρ + j) (ρ + j + 7 * k) = true := by
    have h := List.all_eq_true.1 (List.all_eq_true.1 K2b k (List.mem_range.2 hk)) ρ (List.mem_range.2 hρ)
    simpa only [Bool.or_eq_true, beq_iff_eq, hk0, false_or, List.any_eq_true, List.mem_range] using h
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm s
    by_cases h44 : m % 44 = 0
    · obtain ⟨m', rfl⟩ : ∃ m', m = 44 * m' := ⟨m / 44, by omega⟩
      if hs : 2658 ≤ s then
        obtain ⟨j', hj', hne⟩ := ih m' (by omega) (by omega) ((s - 2658) / 44)
        refine ⟨2658 + 44 * ((s - 2658) / 44 + j') + 43 - s, by omega, ?_⟩
        rw [show s + (2658 + 44 * ((s - 2658) / 44 + j') + 43 - s) = 2658 + 44 * ((s - 2658) / 44 + j') + 43 by omega,
          show 2658 + 44 * ((s - 2658) / 44 + j') + 43 + 7 * (44 * m') = 2658 + 44 * ((s - 2658) / 44 + j' + 7 * m') + 43 by ring, W_sp, W_sp]; omega
      else if hs2 : 2658 ≤ s + 2 * (44 * m') then
        have h2657 : W 2657 = 1 := by rw [W_eq_T _ (by norm_num)]; decide +kernel
        exact ⟨2657 - s, by omega, by rw [show s + (2657 - s) = 2657 by omega, show 2657 + 7 * (44 * m') = 2658 + 44 * (7 * m' - 1) + 43 by omega, W_sp, h2657]; omega⟩
      else exact finW _ s hm (by omega) (by omega)
    · have hd : (7 * m) % 44 ≠ 0 := by omega
      if hs : 2658 ≤ s then
        if hb : 22 ≤ m then
          obtain ⟨r, _, hdm⟩ := c1 ((7 * m) % 44) (Nat.mod_lt _ (by decide)) hd
          exact ⟨(r + 44 - (s - 2658) % 44) % 44, by omega, dm_ok (by omega) (by omega) (by omega) (by omega) hdm⟩
        else
          obtain ⟨j, hj, hdm⟩ := c2 m ((s - 2658) % 44) (by omega) (by omega) (Nat.mod_lt _ (by decide))
          exact ⟨j, hj, dm_ok (by omega) (by omega) (by omega) (by omega) hdm⟩
      else if hs2 : 2658 + 44 ≤ s + 2 * m then
        obtain ⟨r, _, hdm⟩ := c1 ((7 * m) % 44) (Nat.mod_lt _ (by decide)) hd
        exact ⟨2658 - s + r, by omega, dm_ok (by omega) (by omega) (by omega) (by omega) hdm⟩
      else exact finW m s hm (by omega) (by omega)

set_option maxRecDepth 8000 in
lemma wit_all : ∀ n c, c < W n → ∃ m, Wit W n c m := by
  have eqr_ok m n : ∀ k, eqr m n k = true → ∀ j, 1 ≤ j → j ≤ k → T (n - j) = T (n - j - 7 * m) := fun k => by
    induction k with
    | zero => intro _ _ _ _; omega
    | succ k ih =>
      intro h j _ _; unfold eqr at h; rw [Bool.and_eq_true] at h
      if hj : j = k + 1 then subst hj; simpa using h.1 else exact ih h.2 j (by omega) (by omega)
  have fw_ok n c : ∀ f m, findW n c f m = true → 1 ≤ m → ∃ m', Wit T n c m' := fun f => by
    induction f with
    | zero => intro _ h; simp [findW] at h
    | succ f ih =>
      intro m h hm; unfold findW at h; rw [Bool.or_eq_true] at h; rcases h with h | h
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        exact ⟨m, hm, h.1.1, h.1.2, fun j h1 h2 => eqr_ok m n _ h.2 j h1 (by omega)⟩
      · exact ih _ h (by omega)
  have ac_ok n : ∀ k, allC n k = true → ∀ c < k, ∃ m, Wit T n c m := fun k => by
    induction k with
    | zero => intro _ _ _; omega
    | succ k ih =>
      intro h c _; unfold allC at h; rw [Bool.and_eq_true] at h
      if hk : c = k then subst hk; exact fw_ok n c _ _ h.1 le_rfl else exact ih h.2 c (by omega)
  have an_ok : ∀ N, allN N = true → ∀ n < N, ∀ c < T n, ∃ m, Wit T n c m := fun N => by
    induction N with
    | zero => intro _ _ _; omega
    | succ N ih =>
      intro h n _ c hc; unfold allN at h; rw [Bool.and_eq_true] at h
      if hk : n = N then subst hk; exact ac_ok n _ h.1 c hc else exact ih h.2 n (by omega) c hc
  have l_wit n c (hn : 2720 ≤ n) (h : loc ((n - 2658) % 44) c = true) : ∃ m, Wit W n c m := by
    unfold loc at h; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨hv, hd⟩ | ⟨⟨⟨hv, hd1⟩, hd2⟩, hd3⟩
    · exact ⟨1, by decide, by omega, W_some (by omega) (by omega) hv, fun j _ _ => by
        obtain rfl : j = 1 := by omega
        exact de_ok (by omega) (by omega) (by omega) (by omega) hd⟩
    · exact ⟨2, by decide, by omega, W_some (by omega) (by omega) hv, fun j _ _ => by
        rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl
        · exact de_ok (by omega) (by omega) (by omega) (by omega) hd1
        · exact de_ok (by omega) (by omega) (by omega) (by omega) hd2
        · exact de_ok (by omega) (by omega) (by omega) (by omega) hd3⟩
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c hc
    if hn : n < 2720 then
      rw [W_eq_T _ (by omega)] at hc
      obtain ⟨m, h0, h1, h2, h3⟩ := an_ok 2720 K3 n hn c hc
      exact ⟨m, h0, h1, by rwa [W_eq_T _ (by omega)], fun j h1' h2' => by rw [W_eq_T _ (by omega), W_eq_T _ (by omega)]; exact h3 j h1' h2'⟩
    else if hr : (n - 2658) % 44 = 43 then
      obtain ⟨q, rfl⟩ : ∃ q, n = 2658 + 44 * q + 43 := ⟨(n - 2658) / 44, by omega⟩
      rw [W_sp] at hc
      if hc2 : c < 2 then
        have h43 := List.all_eq_true.1 K4 43 (List.mem_range.2 (by decide)); simp only [if_true, Bool.and_eq_true] at h43
        exact l_wit _ c (by omega) (by rw [show (2658 + 44 * q + 43 - 2658) % 44 = 43 by omega]; rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl; exact h43.1; exact h43.2)
      else
        obtain ⟨m', h0, h1, h2, h3⟩ := ih q (by omega) (c - 2) (by omega)
        refine ⟨44 * m', by omega, by omega, by rw [show 2658 + 44 * q + 43 - 7 * (44 * m') = 2658 + 44 * (q - 7 * m') + 43 by omega, W_sp, h2]; omega, fun j _ _ => ?_⟩
        if hj : j % 44 = 0 then
          obtain ⟨j', rfl⟩ : ∃ j', j = 44 * j' := ⟨j / 44, by omega⟩
          rw [show 2658 + 44 * q + 43 - 44 * j' - 7 * (44 * m') = 2658 + 44 * (q - j' - 7 * m') + 43 by omega,
            show 2658 + 44 * q + 43 - 44 * j' = 2658 + 44 * (q - j') + 43 by omega, W_sp, W_sp, h3 j' (by omega) (by omega)]
        else
          rw [W_ns (by omega) (by omega), W_ns (by omega) (by omega), show (2658 + 44 * q + 43 - j - 7 * (44 * m') - 2658) % 44 = (2658 + 44 * q + 43 - j - 2658) % 44 by omega]
    else
      have hc' : c < U ((n - 2658) % 44) := by rwa [W_ns (by omega) hr] at hc
      have h4 := List.all_eq_true.1 K4 ((n - 2658) % 44) (List.mem_range.2 (Nat.mod_lt _ (by decide)))
      simp only [hr, if_false, List.all_eq_true, List.mem_range] at h4
      exact l_wit n c (by omega) (h4 c hc')

lemma a_eq n : a n = W n := by
  have glt m c i (h : i < m) : ((List.range m).map W ++ [c]).getD i 0 = W i := by rw [List.getD_append _ _ _ _ (by simpa using h)]; simp [List.getD_eq_getElem, h]
  have gn m c : ((List.range m).map W ++ [c]).getD m 0 = c := by rw [List.getD_append_right _ _ _ _ (by simp)]; simp
  have noH m : ¬ HasPow ((List.range m).map W ++ [W m]) := fun ⟨k, i, _, hlen, h⟩ => by
    simp only [List.length_append, List.length_map, List.length_range, List.length_singleton] at hlen
    obtain ⟨j, hj, hne⟩ := noPow k (by omega) i; have h' := h j hj
    have e t (ht : t < m + 1) : ((List.range m).map W ++ [W m]).getD t 0 = W t := if htm : t < m then glt m _ t htm else (show t = m by omega) ▸ gn ..
    rw [e _ (by omega), e _ (by omega)] at h'; exact hne h'
  have hasL m c (hc : c < W m) : HasPow ((List.range m).map W ++ [c]) := by
    obtain ⟨k, h0, h9, hw, hrun⟩ := wit_all m c hc
    refine ⟨k, m + 1 - 9 * k, h0, by simp; omega, fun j hj => ?_⟩
    rw [glt m c _ (by omega)]
    if hjl : j = 2 * k - 1 then rw [show m + 1 - 9 * k + j + 7 * k = m by omega, gn, show m + 1 - 9 * k + j = m - 7 * k by omega, hw]
    else rw [glt m c _ (by omega), show m + 1 - 9 * k + j + 7 * k = m - (2 * k - 1 - j) by omega, show m + 1 - 9 * k + j = m - (2 * k - 1 - j) - 7 * k by omega]; exact (hrun _ (by omega) (by omega)).symm
  have teq : ∀ m, terms m = (List.range m).map W := fun m => by
    induction m with
    | zero => simp [terms]
    | succ m ih =>
      have nx : next ((List.range m).map W) = W m := le_antisymm (Nat.sInf_le (noH m)) (le_csInf ⟨W m, noH m⟩ fun c hc => by_contra fun h => hc (hasL m c (by omega)))
      rw [terms, ih, nx, List.range_succ, List.map_append]; simp
  unfold a; rw [teq, List.range_succ, List.map_append]; simp

end OMA.P_oeis_a277153

theorem OMA.solution : type_of% @OMA.S_oeis_a277153.main := fun n => by
  rw [OMA.P_oeis_a277153.a_eq, OMA.P_oeis_a277153.a_eq, show 44 * n + 2701 = 2658 + 44 * n + 43 by omega, OMA.P_oeis_a277153.W_sp]

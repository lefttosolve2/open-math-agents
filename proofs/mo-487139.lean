import OMAStatements.S_mo_487139
import Mathlib

/-!
# mo-487139: the frog hopping puzzle, T(n) = 1 + n(K+1) - 2^K with K = ⌈log₂ n⌉

Upper bound: divide and conquer (`move_pile`), counted by the external path length of a balanced
binary tree (`extLen`).

Lower bound (`theta`): on a pond `[u, u + d]` with no frog behind `u` and at least `d - 1` frogs on `u`,
every complete play has at least `S + C d - d` moves (`S` = frogs before the goal,
`C n = n + ∑ⱼ (n - 2^j)`). Induction on `d`: cut the play at the smallest pad `r > u` that sends a frog
straight to the goal. Moves starting before `r` (truncated at `r`) form a play on `[u, r]`; moves starting at
`r` or later form a play on `[r, u + d]` once every frog that will cross into it is placed there from the
start. Every frog before `r` crosses the cut once, and only pad `u` jumps over it straight to the goal, which
pays the term `d - 1` in `C (a + b) ≤ C a + C b + (a + b) - 1`.
-/

open OMA.S_mo_487139

namespace Frog487139

/-! ## Upper bound -/

/-- Minimum external path length of a binary tree with `n` leaves (balanced split). -/
def extLen : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 => (n + 2) + extLen ((n + 2) / 2) + extLen ((n + 3) / 2)

lemma extLen_split (n : ℕ) (hn : 2 ≤ n) :
    extLen n = n + extLen (n / 2) + extLen ((n + 1) / 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [extLen]

/-- Closed form, with a flexible exponent so that powers of two are covered twice. -/
lemma extLen_closed : ∀ n K : ℕ, 1 ≤ n → n ≤ 2 ^ K → 2 ^ K ≤ 2 * n →
    extLen n + 2 ^ K = n * (K + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro K h1 hup hlo
    rcases Nat.lt_or_ge n 2 with hn | hn
    · obtain rfl : n = 1 := by omega
      have : 2 ^ K ≤ 2 := by omega
      rcases K with _ | _ | K
      · simp [extLen]
      · simp [extLen]
      · have : 2 ^ (K + 2) = 4 * 2 ^ K := by ring
        have : 1 ≤ 2 ^ K := Nat.one_le_two_pow
        omega
    · obtain ⟨J, rfl⟩ : ∃ J, K = J + 1 := by
        rcases K with _ | J
        · simp at hup; omega
        · exact ⟨J, rfl⟩
      have hP : 2 ^ (J + 1) = 2 * 2 ^ J := by ring
      have hlo' : 2 ^ J ≤ 2 * (n / 2) := by
        rcases J with _ | J
        · simp; omega
        · have : 2 ^ (J + 1) = 2 * 2 ^ J := by ring
          omega
      have ha := ih (n / 2) (by omega) J (by omega) (by omega) hlo'
      have hb := ih ((n + 1) / 2) (by omega) J (by omega) (by omega) (by omega)
      have hab : n / 2 + (n + 1) / 2 = n := by omega
      rw [extLen_split n hn]
      have key : n * (J + 1 + 1) = n + (n / 2) * (J + 1) + ((n + 1) / 2) * (J + 1) := by
        have e : n * (J + 1 + 1) = n + (n / 2 + (n + 1) / 2) * (J + 1) := by rw [hab]; ring
        rw [e]; ring
      rw [key, hP]
      linarith

lemma plays_append {N : ℕ} {p q r : Population} {L₁ L₂ : List (ℕ × ℕ)}
    (h₁ : Plays N p L₁ q) (h₂ : Plays N q L₂ r) : Plays N p (L₁ ++ L₂) r := by
  induction h₁ with
  | done => simpa using h₂
  | step hf hw hb _ ih => exact Plays.step hf hw hb (ih h₂)

/-- Extra frogs elsewhere never hurt: they only add capacity. -/
lemma plays_frame {N : ℕ} {p q : Population} {L : List (ℕ × ℕ)} (r : Population)
    (h : Plays N p L q) : Plays N (p + r) L (q + r) := by
  induction h with
  | done => exact Plays.done _
  | @step p q x y rest hf hw hb _ ih =>
    refine Plays.step hf (by simp only [Pi.add_apply]; omega) hb ?_
    have : hop (p + r) x y = hop p x y + r := by
      funext j
      simp only [hop, Pi.add_apply]
      split_ifs with h1 h2 <;> (try subst h1) <;> omega
    rw [this]; exact ih

/-- A pile of `m` frogs at `x` can be moved to `x + d` (for `1 ≤ d ≤ m + 1`)
in `m + 1 - d + extLen d` moves. -/
lemma move_pile : ∀ s m d x N : ℕ, m + d = s → 1 ≤ d → d ≤ m + 1 → x + d ≤ N →
    ∃ L : List (ℕ × ℕ), L.length = m + 1 - d + extLen d ∧
      Plays N (pile x m) L (pile (x + d) m) := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro m d x N hs hd hdm hN
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain rfl : d = 1 := by omega
      refine ⟨[], by simp [extLen], ?_⟩
      have : pile x 0 = pile (x + 1) 0 := by funext j; simp [pile]
      rw [this]; exact Plays.done _
    rcases Nat.lt_or_ge d (m + 1) with hlt | hge
    · -- send one frog straight to `x + d`, then move the remaining `m - 1`
      obtain ⟨L, hL, hP⟩ := ih (m - 1 + d) (by omega) (m - 1) d x N rfl hd (by omega) hN
      refine ⟨(x, x + d) :: L, by simp [hL]; omega, ?_⟩
      refine Plays.step (by omega) (by simp [pile]; omega) hN ?_
      have h1 : hop (pile x m) x (x + d) = pile x (m - 1) + pile (x + d) 1 := by
        funext j; simp only [hop, pile, Pi.add_apply]; split_ifs <;> omega
      have h2 : pile (x + d) m = pile (x + d) (m - 1) + pile (x + d) 1 := by
        funext j; simp only [pile, Pi.add_apply]; split_ifs <;> omega
      rw [h1, h2]; exact plays_frame _ hP
    · -- d = m + 1 ≥ 2: split the trip in two halves
      have hd2 : 2 ≤ d := by omega
      obtain ⟨L₁, hL₁, hP₁⟩ := ih (m + d / 2) (by omega) m (d / 2) x N rfl (by omega)
        (by omega) (by omega)
      obtain ⟨L₂, hL₂, hP₂⟩ := ih (m + (d + 1) / 2) (by omega) m ((d + 1) / 2) (x + d / 2) N
        rfl (by omega) (by omega) (by omega)
      have hx : x + d / 2 + (d + 1) / 2 = x + d := by omega
      rw [hx] at hP₂
      refine ⟨L₁ ++ L₂, ?_, plays_append hP₁ hP₂⟩
      rw [List.length_append, hL₁, hL₂, extLen_split d hd2]
      omega

theorem upper (n : ℕ) (hn : 0 < n) : conjecturedCount n ∈ counts n := by
  obtain ⟨L, hL, hP⟩ := move_pile (n + n) n n 0 n rfl hn (by omega) (by omega)
  refine ⟨L, ?_, by simpa using hP⟩
  have hup : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
  have hlo : 2 ^ Nat.clog 2 n ≤ 2 * n := by
    rcases Nat.lt_or_ge n 2 with h | h
    · obtain rfl : n = 1 := by omega
      simp
    · have h' := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h
      have hpos := Nat.clog_pos (b := 2) (by norm_num) h
      obtain ⟨K', hK'⟩ : ∃ K', Nat.clog 2 n = K' + 1 := ⟨Nat.clog 2 n - 1, by omega⟩
      rw [hK'] at h' ⊢
      simp only [Nat.pred_succ] at h'
      rw [pow_succ]; omega
  have hc := extLen_closed n _ hn hup hlo
  unfold conjecturedCount
  rw [hL]
  generalize n * (Nat.clog 2 n + 1) = A at hc ⊢
  omega

/-! ## Lower bound

Theorem Θ(d): on the pond `[u, u+d]`, if the rear pad `u` holds at least `d - 1` frogs and there are
no frogs behind `u`, then every play that brings all frogs to `u + d` has at least
`S (u+d) p + C d - d` moves, where `S g p` counts frogs strictly before `g`.
Proof: let `r` be the smallest pad `> u` that sends a frog to the goal; split the play into the
moves starting before `r` (truncated at `r`) and the moves starting at `≥ r`. -/

/-- Frogs on pads `< g`. -/
def S (g : ℕ) (p : Population) : ℕ := ∑ x ∈ Finset.range g, p x

/-- `T n M = ∑_{j<M} (n - 2^j)` (truncated subtraction). -/
def T (n M : ℕ) : ℕ := ∑ j ∈ Finset.range M, (n - 2 ^ j)

/-- The bound `C n = n + ∑_{j} (n - 2^j)^+`. -/
def Cb (n : ℕ) : ℕ := n + T n n

lemma T_stable (n K t : ℕ) (h : n ≤ 2 ^ K) : T n (K + t) = T n K := by
  unfold T
  rw [Finset.sum_range_add]
  have : ∑ x ∈ Finset.range t, (n - 2 ^ (K + x)) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    have : 2 ^ K ≤ 2 ^ (K + x) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  rw [this, add_zero]

lemma T_stable' (n K M : ℕ) (h : n ≤ 2 ^ K) (hM : K ≤ M) : T n M = T n K := by
  obtain ⟨t, rfl⟩ : ∃ t, M = K + t := ⟨M - K, by omega⟩
  exact T_stable n K t h

lemma T_exact (n : ℕ) : ∀ K : ℕ, (∀ j < K, 2 ^ j ≤ n) → T n K + 2 ^ K = K * n + 1 := by
  intro K
  induction K with
  | zero => intro _; simp [T]
  | succ K ih =>
    intro h
    have h1 := ih (fun j hj => h j (by omega))
    have h2 : 2 ^ K ≤ n := h K (by omega)
    have hs : T n (K + 1) = T n K + (n - 2 ^ K) := by
      unfold T; rw [Finset.sum_range_succ]
    rw [hs, pow_succ]
    have : (K + 1) * n = K * n + n := by ring
    rw [this]
    omega

lemma Cb_eq (n : ℕ) (hn : 1 ≤ n) : Cb n = conjecturedCount n := by
  set K := Nat.clog 2 n with hK
  have hup : n ≤ 2 ^ K := Nat.le_pow_clog (by norm_num) n
  have hlow : ∀ j < K, 2 ^ j ≤ n := by
    intro j hj
    rcases Nat.lt_or_ge n 2 with h | h
    · have : K = 0 := by rw [hK]; exact Nat.clog_of_right_le_one (by omega) 2
      omega
    · have h' := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h
      rw [← hK] at h'
      simp only [Nat.pred_eq_sub_one] at h'
      have : 2 ^ j ≤ 2 ^ (K - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  have e1 : T n n = T n K := by
    rw [← T_stable' n n (n + K) (Nat.lt_two_pow_self).le (by omega),
      T_stable' n K (n + K) hup (by omega)]
  have e2 := T_exact n K hlow
  unfold Cb conjecturedCount
  rw [e1, ← hK]
  have : n * (K + 1) = K * n + n := by ring
  rw [this]
  omega

lemma Cb_split (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) : Cb (a + b) ≤ Cb a + Cb b + (a + b) - 1 := by
  obtain ⟨k, hk⟩ : ∃ k, a + b = k + 1 := ⟨a + b - 1, by omega⟩
  have hTd : T (a + b) (a + b) = (a + b - 1) + ∑ j ∈ Finset.range k, (a + b - 2 ^ (j + 1)) := by
    unfold T; rw [hk, Finset.sum_range_succ']; simp; omega
  have hle : ∑ j ∈ Finset.range k, (a + b - 2 ^ (j + 1)) ≤ T a k + T b k := by
    unfold T; rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro j _
    rw [pow_succ]; omega
  have hTa : T a k = T a a := T_stable' a a k (Nat.lt_two_pow_self).le (by omega)
  have hTb : T b k = T b b := T_stable' b b k (Nat.lt_two_pow_self).le (by omega)
  unfold Cb
  omega

/-! ### Basic facts about plays -/

lemma hop_add_single (p : Population) (x y : ℕ) (hxy : x ≠ y) (hp : 1 ≤ p x) :
    hop p x y + Pi.single x 1 = p + Pi.single y 1 := by
  funext j
  simp only [hop, Pi.add_apply, Pi.single_apply]
  split_ifs <;> subst_vars <;> omega

lemma S_add (g : ℕ) (p q : Population) : S g (p + q) = S g p + S g q := by
  unfold S; simp [Finset.sum_add_distrib]

lemma S_single (g y : ℕ) : S g (Pi.single y 1) = if y < g then 1 else 0 := by
  unfold S
  rw [Finset.sum_pi_single']
  simp

lemma plays_moves {N : ℕ} {p q : Population} {L : List (ℕ × ℕ)} (h : Plays N p L q) :
    ∀ m ∈ L, m.1 < m.2 ∧ m.2 ≤ N := by
  induction h with
  | done => simp
  | step hf hw hb _ ih =>
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨hf, hb⟩
    · exact ih m hm

/-- Counting the moves that cross the cut in front of pad `r`. -/
lemma cross_count {N : ℕ} {p q : Population} {L : List (ℕ × ℕ)} (r : ℕ) (h : Plays N p L q) :
    L.countP (fun m => m.1 < r ∧ r ≤ m.2) + S r q = S r p := by
  induction h with
  | done => simp
  | @step p q x y rest hf hw hb _ ih =>
    have hp : 1 ≤ p x := by omega
    have e := congrArg (S r) (hop_add_single p x y (by omega) hp)
    rw [S_add, S_add, S_single, S_single] at e
    rw [List.countP_cons]
    simp only [Bool.decide_and] at ih
    by_cases h1 : x < r <;> rcases lt_or_ge y r with h2 | h2
    · have h2n : ¬ r ≤ y := by omega
      simp [h1, h2, h2n] at e ⊢; omega
    · have h2n : ¬ y < r := by omega
      simp [h1, h2, h2n] at e ⊢; omega
    · omega
    · have h2n : ¬ y < r := by omega
      simp [h1, h2, h2n] at e ⊢; omega

/-- No frog ever appears behind `u`, and every move starts at `≥ u`. -/
lemma moves_ge {N : ℕ} {p q : Population} {L : List (ℕ × ℕ)} (u : ℕ) (h : Plays N p L q) :
    (∀ x < u, p x = 0) → ∀ m ∈ L, u ≤ m.1 := by
  induction h with
  | done => simp
  | @step p q x y rest hf hw hb _ ih =>
    intro hz m hm
    have hxu : u ≤ x := by
      by_contra hc
      have := hz x (by omega)
      omega
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hxu
    · apply ih _ m hm
      intro j hj
      simp only [hop]
      rw [if_neg (by omega), if_neg (by omega)]
      exact hz j hj

/-- If nothing ever lands on `x`, every move out of `x` is bounded by the initial pile. -/
lemma move_le_initial {N : ℕ} {p q : Population} {L : List (ℕ × ℕ)} (x : ℕ) (h : Plays N p L q) :
    (∀ m ∈ L, m.2 ≠ x) → ∀ y, (x, y) ∈ L → y ≤ x + p x := by
  induction h with
  | done => simp
  | @step p q x' y' rest hf hw hb _ ih =>
    intro hn y hm
    rcases List.mem_cons.mp hm with he | hm
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact hw
    · have := ih (fun m hm' => hn m (List.mem_cons_of_mem _ hm')) y hm
      have hy' : y' ≠ x := hn (x', y') (by simp)
      have : hop p x' y' x ≤ p x := by
        simp only [hop]; split_ifs <;> omega
      omega

/-- Direct jumps from the rear pad `u` to `u + d` need a pile of at least `d`. -/
lemma direct_count {N : ℕ} {p q : Population} {L : List (ℕ × ℕ)} (u d : ℕ) (h : Plays N p L q) :
    (∀ m ∈ L, m.2 ≠ u) → L.countP (fun m => m = (u, u + d)) ≤ p u + 1 - d := by
  induction h with
  | done => simp
  | @step p q x y rest hf hw hb _ ih =>
    intro hn
    have ih' := ih (fun m hm => hn m (List.mem_cons_of_mem _ hm))
    have hyu : y ≠ u := hn (x, y) (by simp)
    rw [List.countP_cons]
    by_cases hx : x = u
    · subst hx
      have : hop p x y x = p x - 1 := by simp [hop]
      rw [this] at ih'
      by_cases hy : y = x + d
      · subst hy; simp; omega
      · have : ¬ ((x, y) = (x, x + d)) := by simp [hy]
        simp [this]; omega
    · have : hop p x y u = p u := by simp only [hop]; rw [if_neg (Ne.symm hx), if_neg (Ne.symm hyu)]
      rw [this] at ih'
      have : ¬ ((x, y) = (u, u + d)) := by simp [hx]
      simp [this]; omega

/-! ### Splitting a play at pad `r` -/

/-- Moves starting before `r`, with landings truncated at `r`. -/
def leftPart (r : ℕ) (L : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (L.filter (fun m => m.1 < r)).map (fun m => (m.1, min m.2 r))

/-- Moves starting at `r` or later. -/
def rightPart (r : ℕ) (L : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  L.filter (fun m => ¬ m.1 < r)

/-- Frogs that will arrive at pads `≥ r` by moves starting before `r`. -/
def arrF (r : ℕ) : List (ℕ × ℕ) → Population
  | [] => 0
  | m :: L => (if m.1 < r ∧ r ≤ m.2 then Pi.single m.2 1 else 0) + arrF r L

lemma left_proj {N : ℕ} {p q : Population} {L : List (ℕ × ℕ)} (r : ℕ) (h : Plays N p L q) :
    ∀ p' : Population, (∀ x < r, p' x = p x) →
      ∃ q', Plays r p' (leftPart r L) q' ∧ ∀ x < r, q' x = q x := by
  induction h with
  | done p =>
    intro p' hp'
    exact ⟨p', by simpa [leftPart] using Plays.done p', hp'⟩
  | @step p q x y rest hf hw hb _ ih =>
    intro p' hp'
    by_cases hx : x < r
    · obtain ⟨q', hP, hq⟩ := ih (hop p' x (min y r)) (by
        intro j hj
        have := hp' j hj
        have hpx := hp' x hx
        simp only [hop]
        split_ifs <;> subst_vars <;> omega)
      refine ⟨q', ?_, hq⟩
      have e : leftPart r ((x, y) :: rest) = (x, min y r) :: leftPart r rest := by
        simp [leftPart, hx]
      rw [e]
      have hpx := hp' x hx
      exact Plays.step (lt_min hf hx) (by omega) (min_le_right _ _) hP
    · obtain ⟨q', hP, hq⟩ := ih p' (by
        intro j hj
        simp only [hop]
        rw [if_neg (by omega), if_neg (by omega)]
        exact hp' j hj)
      have e : leftPart r ((x, y) :: rest) = leftPart r rest := by simp [leftPart, hx]
      rw [e]
      exact ⟨q', hP, hq⟩

lemma right_proj {N : ℕ} {p q : Population} {L : List (ℕ × ℕ)} (r : ℕ) (h : Plays N p L q) :
    ∀ p' : Population, (∀ z, r ≤ z → p' z = p z + arrF r L z) → (∀ z < r, p' z = 0) →
      ∃ q', Plays N p' (rightPart r L) q' ∧ (∀ z, r ≤ z → q' z = q z) ∧ (∀ z < r, q' z = 0) := by
  induction h with
  | done p =>
    intro p' h1 h2
    refine ⟨p', by simpa [rightPart] using Plays.done p', ?_, h2⟩
    intro z hz
    simpa [arrF] using h1 z hz
  | @step p q x y rest hf hw hb _ ih =>
    intro p' h1 h2
    by_cases hx : x < r
    · have e : rightPart r ((x, y) :: rest) = rightPart r rest := by simp [rightPart, hx]
      rw [e]
      apply ih p' _ h2
      intro z hz
      have := h1 z hz
      simp only [arrF, Pi.add_apply] at this
      simp only [hop]
      by_cases hy : r ≤ y
      · simp only [hx, hy, and_self, if_true, Pi.single_apply] at this
        split_ifs at this ⊢ <;> subst_vars <;> omega
      · simp only [hx, hy, and_false, if_false, Pi.zero_apply] at this
        split_ifs <;> subst_vars <;> omega
    · have e : rightPart r ((x, y) :: rest) = (x, y) :: rightPart r rest := by
        simp [rightPart, show r ≤ x by omega]
      rw [e]
      have hxr : r ≤ x := by omega
      have harr : arrF r ((x, y) :: rest) = arrF r rest := by simp [arrF, hx]
      rw [harr] at h1
      have hpx := h1 x hxr
      obtain ⟨q', hP, hq1, hq2⟩ := ih (hop p' x y) (by
        intro z hz
        have := h1 z hz
        simp only [hop]
        split_ifs <;> subst_vars <;> omega) (by
        intro z hz
        simp only [hop]
        rw [if_neg (by omega), if_neg (by omega)]
        exact h2 z hz)
      exact ⟨q', Plays.step hf (by omega) hb hP, hq1, hq2⟩

lemma S_arrF (r g : ℕ) (L : List (ℕ × ℕ)) :
    S g (arrF r L) = L.countP (fun m => m.1 < r ∧ r ≤ m.2 ∧ m.2 < g) := by
  induction L with
  | nil => simp [S, arrF]
  | cons m L ih =>
    simp only [arrF, S_add, List.countP_cons]
    rw [ih]
    by_cases h1 : m.1 < r ∧ r ≤ m.2
    · rw [if_pos h1, S_single]
      by_cases h2 : m.2 < g
      · simp [h1, h2]; omega
      · simp [h1, h2]
    · rw [if_neg h1]
      have : S g 0 = 0 := by simp [S]
      rw [this]
      have : ¬ (m.1 < r ∧ r ≤ m.2 ∧ m.2 < g) := fun h => h1 ⟨h.1, h.2.1⟩
      simp only [this, decide_false]
      simp

lemma S_restrict (r g : ℕ) (f : Population) (h : r ≤ g) :
    S g (fun z => if r ≤ z then f z else 0) + S r f = S g f := by
  unfold S
  rw [← Finset.sum_range_add_sum_Ico _ h, ← Finset.sum_range_add_sum_Ico (fun z => f z) h]
  have h1 : ∑ x ∈ Finset.range r, (if r ≤ x then f x else 0) = 0 := by
    apply Finset.sum_eq_zero; intro x hx
    rw [if_neg (by simp at hx; omega)]
  have h2 : ∑ x ∈ Finset.Ico r g, (if r ≤ x then f x else 0) = ∑ x ∈ Finset.Ico r g, f x := by
    apply Finset.sum_congr rfl; intro x hx
    rw [if_pos (by simp at hx; omega)]
  rw [h1, h2]; ring

lemma countP_split {α : Type*} (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] (l : List α) :
    l.countP (fun a => P a) = l.countP (fun a => P a ∧ Q a) + l.countP (fun a => P a ∧ ¬ Q a) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons]
    rw [ih]
    by_cases hp : P a <;> by_cases hq : Q a <;> simp [hp, hq] <;> omega

/-! ### The main induction -/

theorem theta : ∀ d u g : ℕ, ∀ p q : Population, ∀ L : List (ℕ × ℕ),
    g = u + d → 1 ≤ d → Plays g p L q → (∀ x < u, p x = 0) → (∀ x < g, q x = 0) →
    d - 1 ≤ p u → S g p + Cb d ≤ L.length + d := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro u g p q L hg hd hP hz hq hpu
  classical
  have hmoves := plays_moves hP
  have hge := moves_ge u hP hz
  have hSq : ∀ r, r ≤ g → S r q = 0 := fun r hr =>
    Finset.sum_eq_zero (fun x hx => hq x (by simp at hx; omega))
  have hcg := cross_count g hP
  rw [hSq g le_rfl] at hcg
  have hlen := List.countP_le_length (p := fun m : ℕ × ℕ => decide (m.1 < g ∧ g ≤ m.2)) (l := L)
  have hpuS : ∀ r, u < r → p u ≤ S r p := fun r hr =>
    Finset.single_le_sum (f := p) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hr)
  rcases Nat.lt_or_ge d 2 with hd1 | hd2
  · obtain rfl : d = 1 := by omega
    have : Cb 1 = 1 := by simp [Cb, T]
    rw [this]
    omega
  have hnu : ∀ m ∈ L, m.2 ≠ u := fun m hm => by
    have := hmoves m hm; have := hge m hm; omega
  have hdir := direct_count u d hP hnu
  rw [← hg] at hdir
  -- every frog arriving at `g` from before `r`... first find `r`
  have hex : ∃ x, u < x ∧ (x, g) ∈ L := by
    by_contra hne
    push Not at hne
    have hle : L.countP (fun m => m.1 < g ∧ g ≤ m.2) ≤ L.countP (fun m => m = (u, g)) := by
      apply List.countP_mono_left
      intro m hm hc
      simp only [decide_eq_true_eq] at hc ⊢
      have h1 := hmoves m hm
      have h2 := hge m hm
      have hm2 : m.2 = g := by omega
      rcases Nat.eq_or_lt_of_le h2 with h3 | h3
      · exact Prod.ext h3.symm hm2
      · exact absurd (show (m.1, g) ∈ L by rw [← hm2]; exact hm) (hne m.1 h3)
    have := hpuS g (by omega)
    omega
  let r := Nat.find hex
  have hr : u < r ∧ (r, g) ∈ L := Nat.find_spec hex
  have hrmin : ∀ x, u < x → x < r → (x, g) ∉ L := fun x h1 h2 h3 =>
    Nat.find_min hex h2 ⟨h1, h3⟩
  have hrg : r < g := (hmoves _ hr.2).1
  -- left part
  obtain ⟨qL, hPL, hqL⟩ := left_proj r hP (fun x => if x < r then p x else 0)
    (fun x hx => by simp [hx])
  have hleft := ih (r - u) (by omega) u r (fun x => if x < r then p x else 0) qL (leftPart r L)
    (by omega) (by omega) hPL (fun x hx => by simp [hz x hx])
    (fun x hx => by rw [hqL x hx]; exact hq x (by omega)) (by simp [hr.1]; omega)
  have hSL : S r (fun x => if x < r then p x else 0) = S r p := by
    unfold S; apply Finset.sum_congr rfl; intro x hx; simp at hx; simp [hx]
  rw [hSL] at hleft
  -- right part
  set pR : Population := fun z => if r ≤ z then (p + arrF r L) z else 0 with hpR
  obtain ⟨qR, hPR, hqR1, hqR2⟩ := right_proj r hP pR
    (fun z hz => by simp [hpR, hz]) (fun z hz => by simp [hpR, show ¬ r ≤ z by omega])
  have hRmoves := plays_moves hPR
  have hRge : ∀ m ∈ rightPart r L, r ≤ m.1 := fun m hm => by
    have := (List.mem_filter.mp hm).2; simp at this; omega
  have hpRr : g ≤ r + pR r := by
    apply move_le_initial r hPR
    · intro m hm; have := hRmoves m hm; have := hRge m hm; omega
    · exact List.mem_filter.mpr ⟨hr.2, by simp⟩
  have hright := ih (g - r) (by omega) r g pR qR (rightPart r L) (by omega) (by omega) hPR
    (fun x hx => by simp [hpR, show ¬ r ≤ x by omega])
    (fun x hx => by
      rcases Nat.lt_or_ge x r with h | h
      · exact hqR2 x h
      · rw [hqR1 x h]; exact hq x hx) (by omega)
  -- bookkeeping
  have hS := S_restrict r g (p + arrF r L) hrg.le
  rw [S_add, S_add, S_arrF, S_arrF] at hS
  have hzero : L.countP (fun m => m.1 < r ∧ r ≤ m.2 ∧ m.2 < r) = 0 := by
    rw [List.countP_eq_zero]; intro m _; simp
  rw [hzero] at hS
  have hcr := cross_count r hP
  rw [hSq r hrg.le] at hcr
  have hsp := countP_split (fun m : ℕ × ℕ => m.1 < r ∧ r ≤ m.2) (fun m => m.2 < g) L
  have hX : L.countP (fun m => m.1 < r ∧ r ≤ m.2 ∧ m.2 < g)
      = L.countP (fun m => (m.1 < r ∧ r ≤ m.2) ∧ m.2 < g) := by
    congr 1; funext m; simp [and_assoc]
  have hY : L.countP (fun m => (m.1 < r ∧ r ≤ m.2) ∧ ¬ m.2 < g)
      ≤ L.countP (fun m => m = (u, g)) := by
    apply List.countP_mono_left
    intro m hm hc
    simp only [decide_eq_true_eq] at hc ⊢
    have h1 := hmoves m hm
    have h2 := hge m hm
    have hm2 : m.2 = g := by omega
    rcases Nat.eq_or_lt_of_le h2 with h3 | h3
    · exact Prod.ext h3.symm hm2
    · exact absurd (show (m.1, g) ∈ L by rw [← hm2]; exact hm) (hrmin m.1 h3 hc.1.1)
  have hlenLR : L.length = (leftPart r L).length + (rightPart r L).length := by
    simp only [leftPart, rightPart, List.length_map, ← List.countP_eq_length_filter]
    have := List.length_eq_countP_add_countP (fun m : ℕ × ℕ => decide (m.1 < r)) (l := L)
    simpa using this
  have hsplit := Cb_split (r - u) (g - r) (by omega) (by omega)
  rw [show r - u + (g - r) = d by omega] at hsplit
  have hpur := hpuS r hr.1
  have hdir' : L.countP (fun m => m = (u, g)) ≤ p u + 1 - d := hdir
  have hSpR : S g pR = S g (fun z => if r ≤ z then (p + arrF r L) z else 0) := rfl
  omega

theorem lower (n : ℕ) (hn : 0 < n) : ∀ m ∈ counts n, conjecturedCount n ≤ m := by
  rintro m ⟨L, rfl, hP⟩
  have h := theta n 0 n (pile 0 n) (pile n n) L (by omega) hn hP (by simp)
    (fun x hx => by simp [pile]; omega) (by simp [pile])
  have hS : S n (pile 0 n) = n := by
    unfold S
    rw [Finset.sum_eq_single 0]
    · simp [pile]
    · intro b _ hb; simp [pile, hb]
    · intro h; simp at h; omega
  rw [hS, Cb_eq n hn] at h
  omega

end Frog487139

theorem OMA.solution : type_of% @OMA.S_mo_487139.main :=
  fun n hn => ⟨Frog487139.upper n hn, Frog487139.lower n hn⟩

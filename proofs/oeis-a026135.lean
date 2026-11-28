import OMAStatements.S_oeis_a026135
import Mathlib

namespace WK

/-- Centred trinomial coefficients: `T n k` is the coefficient of `x^k` in `(1/x + 1 + x)^n`. -/
def T : ℕ → ℤ → ℤ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k => T n (k - 1) + T n k + T n (k + 1)

theorem T_zero (k : ℤ) : T 0 k = if k = 0 then 1 else 0 := by
  rw [T]

theorem T_succ' (n n' : ℕ) (k km kp : ℤ) (hn : n' = n + 1) (hm : km = k - 1) (hp : kp = k + 1) :
    T n' k = T n km + T n k + T n kp := by
  subst hn hm hp
  rw [T]

theorem T_symm (n : ℕ) : ∀ k : ℤ, T n (-k) = T n k := by
  induction n with
  | zero =>
    intro k
    simp only [T_zero, neg_eq_zero]
  | succ n ih =>
    intro k
    rw [T_succ' n (n + 1) (-k) (-(k + 1)) (-(k - 1)) rfl (by ring) (by ring),
      T_succ' n (n + 1) k (k - 1) (k + 1) rfl rfl rfl, ih, ih, ih]
    ring

/-- The three-term relation in `k` (from `f' (1 + x + x^2) = n (1 + 2x) f`). -/
theorem R (n : ℕ) : ∀ k km kp : ℤ, km = k - 1 → kp = k + 1 →
    (k + n + 1) * T n kp + k * T n k + (k - n - 1) * T n km = 0 := by
  induction n with
  | zero =>
    intro k km kp hm hp
    subst hm hp
    simp only [T_zero]
    by_cases h0 : k = 0
    · subst h0
      simp
    · by_cases h1 : k = 1
      · subst h1
        simp
      · by_cases h2 : k = -1
        · subst h2
          simp
        · have a1 : ¬ (k + 1 = 0) := by omega
          have a2 : ¬ (k - 1 = 0) := by omega
          simp [h0, a1, a2]
  | succ n ih =>
    intro k km kp hm hp
    subst hm hp
    have e1 := T_succ' n (n + 1) (k + 1) k (k + 2) rfl (by ring) (by ring)
    have e2 := T_succ' n (n + 1) k (k - 1) (k + 1) rfl rfl rfl
    have e3 := T_succ' n (n + 1) (k - 1) (k - 2) k rfl (by ring) (by ring)
    have i1 := ih (k + 1) k (k + 2) (by ring) (by ring)
    have i2 := ih k (k - 1) (k + 1) rfl rfl
    have i3 := ih (k - 1) (k - 2) k (by ring) (by ring)
    push_cast
    linear_combination (k + n + 2) * e1 + k * e2 + (k - n - 2) * e3 + i1 + i2 + i3

/-- Walks `s 0 = a, …, s n = h` whose step into index `j` satisfies `P j (s (j-1)) (s j)`. -/
def GW (P : ℕ → ℤ → ℤ → Prop) (a : ℤ) (n : ℕ) (h : ℤ) : Set (Fin (n + 1) → ℤ) :=
  {s | s 0 = a ∧ s (Fin.last n) = h ∧ ∀ i : Fin n, P (i.val + 1) (s i.castSucc) (s i.succ)}

/-- Forget the last entry. -/
def ini (n : ℕ) (s : Fin (n + 2) → ℤ) : Fin (n + 1) → ℤ := fun i => s i.castSucc

/-- The walks ending at `x` that may be extended by a step to `h`. -/
def B (P : ℕ → ℤ → ℤ → Prop) (a : ℤ) (n : ℕ) (h x : ℤ) : Set (Fin (n + 1) → ℤ) :=
  {s | P (n + 1) x h ∧ s ∈ GW P a n x}

open Classical in
/-- `v` if `Q` holds, else `0`. -/
noncomputable def sel (Q : Prop) (v : ℤ) : ℤ := if Q then v else 0

theorem sel_pos {Q : Prop} (hQ : Q) (v : ℤ) : sel Q v = v := by
  unfold sel
  simp [hQ]

theorem sel_neg {Q : Prop} (hQ : ¬ Q) (v : ℤ) : sel Q v = 0 := by
  unfold sel
  simp [hQ]

theorem GW_zero_self (P : ℕ → ℤ → ℤ → Prop) (a : ℤ) : ((GW P a 0 a).ncard : ℤ) = 1 := by
  have : GW P a 0 a = {fun _ => a} := by
    ext s
    simp only [GW, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h0, -, -⟩
      funext i
      rw [Fin.fin_one_eq_zero i]
      exact h0
    · rintro rfl
      exact ⟨rfl, rfl, fun i => i.elim0⟩
  rw [this, Set.ncard_singleton]
  norm_num

theorem GW_zero_ne (P : ℕ → ℤ → ℤ → Prop) (a h : ℤ) (hh : h ≠ a) : ((GW P a 0 h).ncard : ℤ) = 0 := by
  have : GW P a 0 h = ∅ := by
    ext s
    simp only [GW, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h0, hl, -⟩
    apply hh
    rw [← hl, ← h0]
    rfl
  rw [this, Set.ncard_empty]
  norm_num

theorem GW_image (P : ℕ → ℤ → ℤ → Prop) (a : ℤ) (n : ℕ) (h : ℤ) :
    ini n '' GW P a (n + 1) h = {s | ∃ x, P (n + 1) x h ∧ s ∈ GW P a n x} := by
  ext s
  simp only [Set.mem_image, Set.mem_ofPred_eq, GW]
  constructor
  · rintro ⟨t, ⟨t0, tl, tP⟩, rfl⟩
    refine ⟨t (Fin.last n).castSucc, ?_, ?_, rfl, ?_⟩
    · simpa [tl] using tP (Fin.last n)
    · simpa [ini] using t0
    · intro i
      have h1 := tP i.castSucc
      rw [Fin.succ_castSucc] at h1
      simpa [ini] using h1
  · rintro ⟨x, hPx, s0, sl, sP⟩
    refine ⟨Fin.snoc (α := fun _ => ℤ) s h, ⟨?_, ?_, ?_⟩, ?_⟩
    · have e : (0 : Fin (n + 2)) = Fin.castSucc (0 : Fin (n + 1)) := rfl
      rw [e, Fin.snoc_castSucc]
      exact s0
    · exact Fin.snoc_last _ _
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [sl] using hPx
      · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        simpa using sP j
    · funext i
      simp [ini]

theorem GW_injOn (P : ℕ → ℤ → ℤ → Prop) (a : ℤ) (n : ℕ) (h : ℤ) :
    Set.InjOn (ini n) (GW P a (n + 1) h) := by
  rintro s ⟨-, hs, -⟩ t ⟨-, ht, -⟩ hst
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [hs, ht]
  · exact congrFun hst j

theorem GW_image3 (P : ℕ → ℤ → ℤ → Prop) (a : ℤ)
    (hP : ∀ j x y, P j x y → y = x - 1 ∨ y = x ∨ y = x + 1) (n : ℕ) (h : ℤ) :
    ini n '' GW P a (n + 1) h = B P a n h (h - 1) ∪ B P a n h h ∪ B P a n h (h + 1) := by
  rw [GW_image]
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_union, B]
  constructor
  · rintro ⟨x, hx, hs⟩
    rcases hP _ _ _ hx with e | e | e
    · have e' : x = h + 1 := by omega
      subst e'
      exact Or.inr ⟨hx, hs⟩
    · have e' : x = h := e.symm
      subst e'
      exact Or.inl (Or.inr ⟨hx, hs⟩)
    · have e' : x = h - 1 := by omega
      subst e'
      exact Or.inl (Or.inl ⟨hx, hs⟩)
  · rintro ((⟨hx, hs⟩ | ⟨hx, hs⟩) | ⟨hx, hs⟩)
    · exact ⟨_, hx, hs⟩
    · exact ⟨_, hx, hs⟩
    · exact ⟨_, hx, hs⟩

theorem GW_finite (P : ℕ → ℤ → ℤ → Prop) (a : ℤ)
    (hP : ∀ j x y, P j x y → y = x - 1 ∨ y = x ∨ y = x + 1) : ∀ (n : ℕ) (h : ℤ), (GW P a n h).Finite := by
  intro n
  induction n with
  | zero =>
    intro h
    refine (Set.finite_singleton (fun _ : Fin 1 => a)).subset ?_
    rintro s ⟨s0, -, -⟩
    rw [Set.mem_singleton_iff]
    funext i
    rw [Subsingleton.elim i 0]
    exact s0
  | succ n ih =>
    intro h
    refine Set.Finite.of_finite_image ?_ (GW_injOn P a n h)
    rw [GW_image3 P a hP n h]
    exact (((ih (h - 1)).subset (fun s hs => hs.2)).union ((ih h).subset (fun s hs => hs.2))).union
      ((ih (h + 1)).subset (fun s hs => hs.2))

theorem B_card (P : ℕ → ℤ → ℤ → Prop) (a : ℤ) (n : ℕ) (h x : ℤ) :
    ((B P a n h x).ncard : ℤ) = sel (P (n + 1) x h) ((GW P a n x).ncard : ℤ) := by
  by_cases hQ : P (n + 1) x h
  · rw [sel_pos hQ]
    have e : B P a n h x = GW P a n x := by
      ext s
      simp only [B, Set.mem_ofPred_eq]
      exact ⟨fun hh => hh.2, fun hh => ⟨hQ, hh⟩⟩
    rw [e]
  · rw [sel_neg hQ]
    have e : B P a n h x = ∅ := by
      ext s
      simp only [B, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hh => hQ hh.1
    rw [e, Set.ncard_empty]
    norm_num

/-- The transfer step: a walk of length `n + 1` is a walk of length `n` plus one allowed step. -/
theorem GW_succ (P : ℕ → ℤ → ℤ → Prop) (a : ℤ)
    (hP : ∀ j x y, P j x y → y = x - 1 ∨ y = x ∨ y = x + 1) (n : ℕ) (h : ℤ) :
    ((GW P a (n + 1) h).ncard : ℤ) =
      sel (P (n + 1) (h - 1) h) ((GW P a n (h - 1)).ncard : ℤ) + sel (P (n + 1) h h) ((GW P a n h).ncard : ℤ) +
        sel (P (n + 1) (h + 1) h) ((GW P a n (h + 1)).ncard : ℤ) := by
  rw [← Set.InjOn.ncard_image (GW_injOn P a n h), GW_image3 P a hP n h]
  have f1 : (B P a n h (h - 1)).Finite := (GW_finite P a hP n (h - 1)).subset (fun s hs => hs.2)
  have f2 : (B P a n h h).Finite := (GW_finite P a hP n h).subset (fun s hs => hs.2)
  have f3 : (B P a n h (h + 1)).Finite := (GW_finite P a hP n (h + 1)).subset (fun s hs => hs.2)
  have d12 : Disjoint (B P a n h (h - 1)) (B P a n h h) := by
    rw [Set.disjoint_left]
    rintro s ⟨-, -, hl, -⟩ ⟨-, -, hl', -⟩
    linarith
  have d3 : Disjoint (B P a n h (h - 1) ∪ B P a n h h) (B P a n h (h + 1)) := by
    rw [Set.disjoint_left]
    rintro s (⟨-, -, hl, -⟩ | ⟨-, -, hl, -⟩) ⟨-, -, hl', -⟩
    · linarith
    · linarith
  rw [Set.ncard_union_eq d3 (f1.union f2) f3, Set.ncard_union_eq d12 f1 f2]
  push_cast
  rw [B_card, B_card, B_card]

theorem GW_zero (P : ℕ → ℤ → ℤ → Prop) (a h : ℤ) : ((GW P a 0 h).ncard : ℤ) = T 0 (h - a) := by
  rw [T_zero]
  by_cases e : h = a
  · subst e
    rw [GW_zero_self]
    simp
  · have e' : ¬ (h - a = 0) := by omega
    rw [GW_zero_ne _ _ _ e, if_neg e']

/-- A walk on the natural numbers, read as an integer walk. -/
def up (n : ℕ) (s : Fin (n + 1) → ℕ) : Fin (n + 1) → ℤ := fun i => (s i : ℤ)

theorem up_inj (n : ℕ) : Function.Injective (up n) := by
  intro s t hst
  funext i
  have h := congrFun hst i
  simp only [up] at h
  omega

end WK

namespace A026135
open WK

/-- Steps `-1, 0, 1`, never below zero; the first step is not `0`. -/
def P3 : ℕ → ℤ → ℤ → Prop := fun j x y => 0 ≤ y ∧ (y = x - 1 ∨ y = x ∨ y = x + 1) ∧ (j = 1 → y ≠ x)

theorem hP3 : ∀ j x y, P3 j x y → y = x - 1 ∨ y = x ∨ y = x + 1 := fun _ _ _ h => h.2.1

/-- The reflection formula (walks from `0` and from `2`). -/
def G (n : ℕ) (h : ℤ) : ℤ := T n h - T n (h + 2) + T n (h - 2) - T n (h + 4)

theorem G_succ (n : ℕ) (h hm hp : ℤ) (e1 : hm = h - 1) (e2 : hp = h + 1) :
    G (n + 1) h = G n hm + G n h + G n hp := by
  subst e1 e2
  unfold G
  rw [T_succ' n (n + 1) h (h - 1) (h + 1) rfl rfl rfl,
    T_succ' n (n + 1) (h + 2) (h - 1 + 2) (h + 1 + 2) rfl (by ring) (by ring),
    T_succ' n (n + 1) (h - 2) (h - 1 - 2) (h + 1 - 2) rfl (by ring) (by ring),
    T_succ' n (n + 1) (h + 4) (h - 1 + 4) (h + 1 + 4) rfl (by ring) (by ring)]
  ring

theorem G_neg_one (n : ℕ) (x : ℤ) (hx : x = -1) : G n x = 0 := by
  subst hx
  unfold G
  rw [show (-1 : ℤ) + 2 = 1 by norm_num, show (-1 : ℤ) - 2 = -3 by norm_num, show (-1 : ℤ) + 4 = 3 by norm_num,
    T_symm n 1, T_symm n 3]
  ring

theorem cnt_eq : ∀ (m : ℕ) (h : ℤ), ((GW P3 1 (m + 1) h).ncard : ℤ) = if 0 ≤ h then G m h else 0 := by
  intro m
  induction m with
  | zero =>
    intro h
    rw [GW_succ P3 1 hP3 0 h, GW_zero, GW_zero, GW_zero]
    have q2 : ¬ P3 (0 + 1) h h := fun hq => hq.2.2 rfl rfl
    by_cases hh : 0 ≤ h
    · have q1 : P3 (0 + 1) (h - 1) h := by
        simp only [P3]
        omega
      have q3 : P3 (0 + 1) (h + 1) h := by
        simp only [P3]
        omega
      have a1 : ¬ (h + 2 = 0) := by omega
      have a2 : ¬ (h + 4 = 0) := by omega
      rw [sel_pos q1, sel_neg q2, sel_pos q3, if_pos hh]
      unfold G
      rw [show h - 1 - 1 = h - 2 by ring, show h + 1 - 1 = h by ring, T_zero (h + 2), T_zero (h + 4), if_neg a1, if_neg a2]
      ring
    · have q1 : ¬ P3 (0 + 1) (h - 1) h := by
        simp only [P3]
        omega
      have q3 : ¬ P3 (0 + 1) (h + 1) h := by
        simp only [P3]
        omega
      rw [sel_neg q1, sel_neg q2, sel_neg q3, if_neg hh]
      norm_num
  | succ m ih =>
    intro h
    rw [GW_succ P3 1 hP3 (m + 1) h, ih, ih, ih]
    by_cases hh : 0 ≤ h
    · have q1 : P3 (m + 1 + 1) (h - 1) h := by
        simp only [P3]
        omega
      have q2 : P3 (m + 1 + 1) h h := by
        simp [P3, hh]
      have q3 : P3 (m + 1 + 1) (h + 1) h := by
        simp only [P3]
        omega
      rw [sel_pos q1, sel_pos q2, sel_pos q3]
      by_cases h0 : h = 0
      · subst h0
        have c1 : ¬ ((0 : ℤ) ≤ 0 - 1) := by norm_num
        have c2 : (0 : ℤ) ≤ 0 + 1 := by norm_num
        rw [if_neg c1, if_pos hh, if_pos c2, if_pos hh, G_succ m 0 (0 - 1) (0 + 1) rfl rfl, G_neg_one m (0 - 1) (by norm_num)]
      · have c1 : 0 ≤ h - 1 := by omega
        have c2 : 0 ≤ h + 1 := by omega
        rw [if_pos c1, if_pos hh, if_pos c2, if_pos hh, G_succ m h (h - 1) (h + 1) rfl rfl]
    · have q1 : ¬ P3 (m + 1 + 1) (h - 1) h := by
        simp only [P3]
        omega
      have q2 : ¬ P3 (m + 1 + 1) h h := by
        simp only [P3]
        omega
      have q3 : ¬ P3 (m + 1 + 1) (h + 1) h := by
        simp only [P3]
        omega
      rw [sel_neg q1, sel_neg q2, sel_neg q3, if_neg hh]
      norm_num

/-- Walks from `1` whose end is at most `H`. -/
def S (n : ℕ) (H : ℤ) : Set (Fin (n + 1) → ℤ) :=
  {s | s 0 = 1 ∧ s (Fin.last n) ≤ H ∧ ∀ i : Fin n, P3 (i.val + 1) (s i.castSucc) (s i.succ)}

theorem S_zero (m : ℕ) : S (m + 1) 0 = GW P3 1 (m + 1) 0 := by
  ext s
  simp only [S, GW, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h0, hl, hP⟩
    have h1 := (hP (Fin.last m)).1
    rw [Fin.succ_last] at h1
    exact ⟨h0, le_antisymm hl h1, hP⟩
  · rintro ⟨h0, hl, hP⟩
    exact ⟨h0, le_of_eq hl, hP⟩

theorem S_succ (n : ℕ) (H : ℤ) : S n (H + 1) = S n H ∪ GW P3 1 n (H + 1) := by
  ext s
  simp only [S, GW, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨h0, hl, hP⟩
    by_cases e : s (Fin.last n) = H + 1
    · exact Or.inr ⟨h0, e, hP⟩
    · exact Or.inl ⟨h0, by omega, hP⟩
  · rintro (⟨h0, hl, hP⟩ | ⟨h0, hl, hP⟩)
    · exact ⟨h0, by omega, hP⟩
    · exact ⟨h0, by omega, hP⟩

/-- The number of walks ending at height at most `H` (the sum of `G m h` over `0 ≤ h ≤ H`, telescoped). -/
def C (m : ℕ) (H : ℤ) : ℤ :=
  T m 0 + T m 1 + (T m (-2) + T m (-1) + T m 0 + T m 1 + T m 2 + T m 3) - T m (H + 1) - T m (H + 2) -
    (T m (H - 1) + T m H + T m (H + 1) + T m (H + 2) + T m (H + 3) + T m (H + 4))

theorem C_zero (m : ℕ) : C m 0 = G m 0 := by
  unfold C G
  simp only [zero_add, zero_sub]
  ring

theorem C_succ (m : ℕ) (H : ℤ) : C m (H + 1) = C m H + G m (H + 1) := by
  unfold C G
  rw [show H + 1 + 1 = H + 2 by ring, show H + 1 + 2 = H + 3 by ring, show H + 1 + 3 = H + 4 by ring,
    show H + 1 + 4 = H + 5 by ring, show H + 1 - 1 = H by ring, show H + 1 - 2 = H - 1 by ring]
  ring

theorem S_card (m : ℕ) : ∀ H : ℕ, (S (m + 1) (H : ℤ)).Finite ∧ ((S (m + 1) (H : ℤ)).ncard : ℤ) = C m (H : ℤ) := by
  intro H
  induction H with
  | zero =>
    rw [Nat.cast_zero, S_zero]
    refine ⟨GW_finite P3 1 hP3 (m + 1) 0, ?_⟩
    rw [cnt_eq, if_pos (le_refl (0 : ℤ)), C_zero]
  | succ H ih =>
    obtain ⟨fin, card⟩ := ih
    have fG := GW_finite P3 1 hP3 (m + 1) ((H : ℤ) + 1)
    have dj : Disjoint (S (m + 1) (H : ℤ)) (GW P3 1 (m + 1) ((H : ℤ) + 1)) := by
      rw [Set.disjoint_left]
      rintro s ⟨-, hl, -⟩ ⟨-, hl', -⟩
      omega
    rw [Nat.cast_add, Nat.cast_one, S_succ]
    refine ⟨fin.union fG, ?_⟩
    rw [Set.ncard_union_eq dj fin fG, Nat.cast_add, card, cnt_eq, if_pos (show (0 : ℤ) ≤ (H : ℤ) + 1 by omega), C_succ]

theorem T_big (n : ℕ) : ∀ k : ℤ, (n : ℤ) < k → T n k = 0 := by
  induction n with
  | zero =>
    intro k hk
    have e : ¬ (k = 0) := by omega
    rw [T_zero, if_neg e]
  | succ n ih =>
    intro k hk
    rw [T_succ' n (n + 1) k (k - 1) (k + 1) rfl rfl rfl, ih (k - 1) (by omega), ih k (by omega), ih (k + 1) (by omega)]
    norm_num

theorem bound (n : ℕ) (t : Fin (n + 1) → ℤ) (t0 : t 0 = 1)
    (tP : ∀ i : Fin n, P3 (i.val + 1) (t i.castSucc) (t i.succ)) : ∀ i : Fin (n + 1), t i ≤ 1 + (i.val : ℤ) := by
  intro i
  induction i using Fin.induction with
  | zero =>
    rw [t0]
    simp
  | succ j ih =>
    have h := (tP j).2.1
    have e : (j.castSucc).val = j.val := rfl
    rw [e] at ih
    rw [Fin.val_succ]
    omega

theorem bridge (n : ℕ) : up n '' OMA.S_oeis_a026135.walks n = S n ((n : ℤ) + 1) := by
  ext t
  simp only [Set.mem_image, OMA.S_oeis_a026135.walks, Set.mem_ofPred_eq, S, P3]
  constructor
  · rintro ⟨s, ⟨h0, h1, hst⟩, rfl⟩
    have t0 : up n s 0 = 1 := by
      have h2 := h0 0 rfl
      simp [up, h2]
    have tP : ∀ i : Fin n, P3 (i.val + 1) (up n s i.castSucc) (up n s i.succ) := by
      intro i
      simp only [up, P3]
      by_cases hi : i.val = 0
      · have h2 := (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp (h1 i.castSucc i.succ (by simp) (by rw [Fin.val_succ]; omega))
        omega
      · have h2 := abs_le.mp (hst i.castSucc i.succ (by simp) (by rw [Fin.val_succ]; omega))
        omega
    have b := bound n (up n s) t0 tP (Fin.last n)
    rw [Fin.val_last] at b
    exact ⟨t0, by omega, tP⟩
  · rintro ⟨t0, tl, tP⟩
    have nn : ∀ i : Fin (n + 1), 0 ≤ t i := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [t0]
        norm_num
      · exact (tP j).1
    refine ⟨fun i => (t i).toNat, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro i hi
      have e : i = 0 := Fin.ext (by simpa using hi)
      subst e
      simp [t0]
    · intro i j hij hj1
      have hj := j.isLt
      have hi : i.val < n := by omega
      have e1 : i = Fin.castSucc ⟨i.val, hi⟩ := Fin.ext (by simp)
      have e2 : j = Fin.succ ⟨i.val, hi⟩ := Fin.ext (by simpa using hij)
      obtain ⟨-, h3, h4⟩ := tP ⟨i.val, hi⟩
      have h5 := h4 (by show i.val + 1 = 1; omega)
      rw [← e1, ← e2] at h3 h5
      simp only [Int.toNat_of_nonneg (nn j), Int.toNat_of_nonneg (nn i)]
      rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]
      omega
    · intro i j hij _
      have hj := j.isLt
      have hi : i.val < n := by omega
      have e1 : i = Fin.castSucc ⟨i.val, hi⟩ := Fin.ext (by simp)
      have e2 : j = Fin.succ ⟨i.val, hi⟩ := Fin.ext (by simpa using hij)
      have h1 := (tP ⟨i.val, hi⟩).2.1
      rw [← e1, ← e2] at h1
      simp only [Int.toNat_of_nonneg (nn j), Int.toNat_of_nonneg (nn i)]
      exact abs_le.mpr ⟨by omega, by omega⟩
    · funext i
      exact Int.toNat_of_nonneg (nn i)

theorem a_eq (m : ℕ) : OMA.S_oeis_a026135.a (m + 1) = 2 * T m 0 + 3 * T m 1 + 2 * T m 2 + T m 3 := by
  unfold OMA.S_oeis_a026135.a
  have e : (((m + 1 : ℕ) : ℤ) + 1) = (m : ℤ) + 2 := by
    push_cast
    ring
  have sc := (S_card m (m + 2)).2
  rw [show ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 by norm_num] at sc
  rw [← Set.ncard_image_of_injective _ (up_inj (m + 1)), bridge, e, sc]
  unfold C
  rw [T_big m ((m : ℤ) + 2 + 1) (by omega), T_big m ((m : ℤ) + 2 + 2) (by omega), T_big m ((m : ℤ) + 2 - 1) (by omega),
    T_big m ((m : ℤ) + 2) (by omega), T_big m ((m : ℤ) + 2 + 3) (by omega), T_big m ((m : ℤ) + 2 + 4) (by omega),
    T_symm m 2, T_symm m 1]
  ring

theorem a1 : OMA.S_oeis_a026135.a 1 = 2 := (a_eq 0).trans (by decide)

theorem a2 : OMA.S_oeis_a026135.a 2 = 5 := (a_eq 1).trans (by decide)

theorem a3 : OMA.S_oeis_a026135.a 3 = 14 := (a_eq 2).trans (by decide)

end A026135

theorem OMA.solution : type_of% @OMA.S_oeis_a026135.main := by
  intro n hn
  rcases Nat.lt_or_ge n 4 with hlt | hge
  · obtain rfl : n = 3 := by omega
    rw [show (3 : ℕ) - 1 = 2 from rfl, show (3 : ℕ) - 2 = 1 from rfl, A026135.a3, A026135.a2, A026135.a1]
    norm_num
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have s1 : m + 4 - 1 = m + 3 := by omega
  have s2 : m + 4 - 2 = m + 2 := by omega
  have s3 : m + 4 - 3 = m + 1 := by omega
  rw [s1, s2, s3]
  have a4 : OMA.S_oeis_a026135.a (m + 4) = 2 * WK.T (m + 3) 0 + 3 * WK.T (m + 3) 1 + 2 * WK.T (m + 3) 2 + WK.T (m + 3) 3 := A026135.a_eq (m + 3)
  have a3 : OMA.S_oeis_a026135.a (m + 3) = 2 * WK.T (m + 2) 0 + 3 * WK.T (m + 2) 1 + 2 * WK.T (m + 2) 2 + WK.T (m + 2) 3 := A026135.a_eq (m + 2)
  have a2 : OMA.S_oeis_a026135.a (m + 2) = 2 * WK.T (m + 1) 0 + 3 * WK.T (m + 1) 1 + 2 * WK.T (m + 1) 2 + WK.T (m + 1) 3 := A026135.a_eq (m + 1)
  have a1 : OMA.S_oeis_a026135.a (m + 1) = 2 * WK.T m 0 + 3 * WK.T m 1 + 2 * WK.T m 2 + WK.T m 3 := A026135.a_eq m
  rw [a4, a3, a2, a1]
  push_cast
  have p2_0 := WK.T_succ' (m + 2) (m + 3) (0:ℤ) (-1:ℤ) (1:ℤ) rfl (by norm_num) (by norm_num)
  have p2_1 := WK.T_succ' (m + 2) (m + 3) (1:ℤ) (0:ℤ) (2:ℤ) rfl (by norm_num) (by norm_num)
  have p2_2 := WK.T_succ' (m + 2) (m + 3) (2:ℤ) (1:ℤ) (3:ℤ) rfl (by norm_num) (by norm_num)
  have p2_3 := WK.T_succ' (m + 2) (m + 3) (3:ℤ) (2:ℤ) (4:ℤ) rfl (by norm_num) (by norm_num)
  have p1_n1 := WK.T_succ' (m + 1) (m + 2) (-1:ℤ) (-2:ℤ) (0:ℤ) rfl (by norm_num) (by norm_num)
  have p1_0 := WK.T_succ' (m + 1) (m + 2) (0:ℤ) (-1:ℤ) (1:ℤ) rfl (by norm_num) (by norm_num)
  have p1_1 := WK.T_succ' (m + 1) (m + 2) (1:ℤ) (0:ℤ) (2:ℤ) rfl (by norm_num) (by norm_num)
  have p1_2 := WK.T_succ' (m + 1) (m + 2) (2:ℤ) (1:ℤ) (3:ℤ) rfl (by norm_num) (by norm_num)
  have p1_3 := WK.T_succ' (m + 1) (m + 2) (3:ℤ) (2:ℤ) (4:ℤ) rfl (by norm_num) (by norm_num)
  have p1_4 := WK.T_succ' (m + 1) (m + 2) (4:ℤ) (3:ℤ) (5:ℤ) rfl (by norm_num) (by norm_num)
  have p0_n2 := WK.T_succ' m (m + 1) (-2:ℤ) (-3:ℤ) (-1:ℤ) rfl (by norm_num) (by norm_num)
  have p0_n1 := WK.T_succ' m (m + 1) (-1:ℤ) (-2:ℤ) (0:ℤ) rfl (by norm_num) (by norm_num)
  have p0_0 := WK.T_succ' m (m + 1) (0:ℤ) (-1:ℤ) (1:ℤ) rfl (by norm_num) (by norm_num)
  have p0_1 := WK.T_succ' m (m + 1) (1:ℤ) (0:ℤ) (2:ℤ) rfl (by norm_num) (by norm_num)
  have p0_2 := WK.T_succ' m (m + 1) (2:ℤ) (1:ℤ) (3:ℤ) rfl (by norm_num) (by norm_num)
  have p0_3 := WK.T_succ' m (m + 1) (3:ℤ) (2:ℤ) (4:ℤ) rfl (by norm_num) (by norm_num)
  have p0_4 := WK.T_succ' m (m + 1) (4:ℤ) (3:ℤ) (5:ℤ) rfl (by norm_num) (by norm_num)
  have p0_5 := WK.T_succ' m (m + 1) (5:ℤ) (4:ℤ) (6:ℤ) rfl (by norm_num) (by norm_num)
  have r_5 := WK.R m (5:ℤ) (4:ℤ) (6:ℤ) (by norm_num) (by norm_num)
  have r_4 := WK.R m (4:ℤ) (3:ℤ) (5:ℤ) (by norm_num) (by norm_num)
  have r_3 := WK.R m (3:ℤ) (2:ℤ) (4:ℤ) (by norm_num) (by norm_num)
  have r_2 := WK.R m (2:ℤ) (1:ℤ) (3:ℤ) (by norm_num) (by norm_num)
  have r_1 := WK.R m (1:ℤ) (0:ℤ) (2:ℤ) (by norm_num) (by norm_num)
  have r_0 := WK.R m (0:ℤ) (-1:ℤ) (1:ℤ) (by norm_num) (by norm_num)
  have r_n1 := WK.R m (-1:ℤ) (-2:ℤ) (0:ℤ) (by norm_num) (by norm_num)
  have r_n2 := WK.R m (-2:ℤ) (-3:ℤ) (-1:ℤ) (by norm_num) (by norm_num)
  have hD : ((m:ℤ)^2 + 5*(m:ℤ) + 6) ≠ 0 := by positivity
  refine (mul_eq_zero.mp ?_).resolve_left hD
  linear_combination (2*(m:ℤ)^3 + 22*(m:ℤ)^2 + 72*(m:ℤ) + 72) * p2_0 + (3*(m:ℤ)^3 + 33*(m:ℤ)^2 + 108*(m:ℤ) + 108) * p2_1 + (2*(m:ℤ)^3 + 22*(m:ℤ)^2 + 72*(m:ℤ) + 72) * p2_2 + ((m:ℤ)^3 + 11*(m:ℤ)^2 + 36*(m:ℤ) + 36) * p2_3 + (2*(m:ℤ)^3 + 22*(m:ℤ)^2 + 72*(m:ℤ) + 72) * p1_n1 + (-(m:ℤ)^3 - 5*(m:ℤ)^2 - 6*(m:ℤ)) * p1_0 + (-2*(m:ℤ)^3 - 13*(m:ℤ)^2 - 27*(m:ℤ) - 18) * p1_1 + (6*(m:ℤ)^2 + 30*(m:ℤ) + 36) * p1_2 + (3*(m:ℤ)^2 + 15*(m:ℤ) + 18) * p1_3 + ((m:ℤ)^3 + 11*(m:ℤ)^2 + 36*(m:ℤ) + 36) * p1_4 + (2*(m:ℤ)^3 + 22*(m:ℤ)^2 + 72*(m:ℤ) + 72) * p0_n2 + ((m:ℤ)^3 + 17*(m:ℤ)^2 + 66*(m:ℤ) + 72) * p0_n1 + (-3*(m:ℤ)^3 - 18*(m:ℤ)^2 - 33*(m:ℤ) - 18) * p0_0 + (-6*(m:ℤ)^3 - 45*(m:ℤ)^2 - 111*(m:ℤ) - 90) * p0_1 + (-4*(m:ℤ)^3 - 26*(m:ℤ)^2 - 54*(m:ℤ) - 36) * p0_2 + (9*(m:ℤ)^2 + 45*(m:ℤ) + 54) * p0_3 + ((m:ℤ)^3 + 14*(m:ℤ)^2 + 51*(m:ℤ) + 54) * p0_4 + ((m:ℤ)^3 + 11*(m:ℤ)^2 + 36*(m:ℤ) + 36) * p0_5 + ((m:ℤ)^2 + 5*(m:ℤ) + 6) * r_5 + (2*(m:ℤ)^2 + 10*(m:ℤ) + 12) * r_4 + (3*(m:ℤ)^2 + 15*(m:ℤ) + 18) * r_3 + (2*(m:ℤ)^2 + 4*(m:ℤ)) * r_2 + (-(m:ℤ)^2 - 19*(m:ℤ) - 36) * r_1 + (-2*(m:ℤ)^2 - 30*(m:ℤ) - 54) * r_0 + (-3*(m:ℤ)^2 - 29*(m:ℤ) - 48) * r_n1 + (-2*(m:ℤ)^2 - 16*(m:ℤ) - 24) * r_n2

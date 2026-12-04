import OMAReductions.R_oeis_a393032_R1

-- Step oeis-a393032.R1.H1: hypothesis H1 of reduction oeis-a393032.R1
-- Credit: @ehsanmok

-- Proof: every admissible way of writing n < 2^12 has exponents in 2..12, so it is found by an
-- exhaustive search (gen) proven complete; the kernel evaluates the search for n = 2879.

namespace OMA.A393032H1

open OMA.S_oeis_a393032

/-- try bases s, s+1, ... (while s^e ≤ rem) with exponent e, completing with g. -/
def sloop (e rem : ℕ) (g : ℕ → ℕ → List (List (ℕ × ℕ))) : ℕ → ℕ → List (List (ℕ × ℕ))
  | 0, _ => []
  | f + 1, s =>
    if s ^ e ≤ rem then ((g (rem - s ^ e) (s + 1)).map (List.cons (s, e))) ++ sloop e rem g f (s + 1)
    else []

/-- all lists with exponents in 2..k+1 (strictly decreasing), bases ≥ smin increasing, sum rem. -/
def gen : ℕ → ℕ → ℕ → List (List (ℕ × ℕ))
  | 0, rem, _ => if rem = 0 then [[]] else []
  | k + 1, rem, smin => gen k rem smin ++ sloop (k + 2) rem (gen k) (rem + 1) smin

def restr : List (ℕ × ℕ) → Bool
  | [] => true
  | [a] => a.1 != 1 || a.2 == 2
  | a :: b :: _ => a.1 != 1 || a.2 == b.2 + 1


theorem sloop_complete (e rem : ℕ) (g : ℕ → ℕ → List (List (ℕ × ℕ))) (s' : ℕ)
    (hs' : s' ^ e ≤ rem) (M : List (ℕ × ℕ)) (hM : M ∈ g (rem - s' ^ e) (s' + 1)) :
    ∀ f s, s ≤ s' → s' < s + f → (s', e) :: M ∈ sloop e rem g f s := by
  intro f
  induction f with
  | zero => intro s h1 h2; omega
  | succ f ih =>
    intro s h1 h2
    have hse : s ^ e ≤ rem := le_trans (Nat.pow_le_pow_left h1 e) hs'
    simp only [sloop, if_pos hse, List.mem_append, List.mem_map]
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · subst h; exact Or.inl ⟨M, hM, rfl⟩
    · exact Or.inr (ih (s + 1) (by omega) (by omega))

theorem gen_nil (k : ℕ) (smin : ℕ) : [] ∈ gen k 0 smin := by
  induction k with
  | zero => simp [gen]
  | succ k ih => simp only [gen, List.mem_append]; exact Or.inl ih

theorem gen_complete (k : ℕ) : ∀ (rem smin : ℕ) (L : List (ℕ × ℕ)),
    L.Pairwise (fun a b => a.1 < b.1 ∧ b.2 < a.2) →
    (∀ a ∈ L, smin ≤ a.1 ∧ 0 < a.1 ∧ 1 < a.2 ∧ a.2 ≤ k + 1) →
    (L.map (fun a => a.1 ^ a.2)).sum = rem → L ∈ gen k rem smin := by
  induction k with
  | zero =>
    intro rem smin L _ hL hs
    cases L with
    | nil => simp at hs; subst hs; simp [gen]
    | cons a M =>
      have := hL a (by simp); omega
  | succ k ih =>
    intro rem smin L hP hL hs
    cases L with
    | nil => simp at hs; subst hs; exact gen_nil _ _
    | cons a M =>
      simp only [gen, List.mem_append]
      have ha := hL a (by simp)
      rw [List.pairwise_cons] at hP
      rcases Nat.lt_or_ge a.2 (k + 2) with h | h
      · left
        apply ih rem smin (a :: M) (List.pairwise_cons.mpr hP) _ hs
        intro b hb
        have hb' := hL b hb
        simp only [List.mem_cons] at hb
        rcases hb with hb | hb
        · subst hb; omega
        · have := hP.1 b hb; omega
      · right
        have hae : a.2 = k + 2 := by omega
        obtain ⟨s, x⟩ := a
        simp only at hae ha
        subst hae
        simp only [List.map_cons, List.sum_cons] at hs
        have hsx : s ^ (k + 2) ≤ rem := by omega
        have hM : M ∈ gen k (rem - s ^ (k + 2)) (s + 1) := by
          apply ih _ _ M hP.2 _ (by omega)
          intro b hb
          have hb' := hL b (by simp [hb])
          have := hP.1 b hb
          simp only at this
          omega
        have hsle : s ≤ rem := le_trans (Nat.le_self_pow (by omega) s) hsx
        exact sloop_complete (k + 2) rem (gen k) s hsx M hM (rem + 1) smin ha.1 (by omega)

theorem restr_of_rep {n : ℕ} {L : List (ℕ × ℕ)} (h : Rep n L) : restr L = true := by
  obtain ⟨_, _, _, _, h5, h6⟩ := h
  match L, h5, h6 with
  | [], _, _ => rfl
  | [a], h5, _ =>
    obtain ⟨s, x⟩ := a
    by_cases hs : s = 1
    · subst hs; have := h5 x rfl; simp [restr, this]
    · simp [restr, hs]
  | a :: b :: M, _, h6 =>
    obtain ⟨s, x⟩ := a
    by_cases hs : s = 1
    · subst hs; have := h6 x b M rfl; simp [restr, this]
    · simp [restr, hs]

theorem exp_bound {n : ℕ} (hn : n < 2 ^ 12) {L : List (ℕ × ℕ)} (h : Rep n L) :
    ∀ a ∈ L, a.2 ≤ 12 := by
  obtain ⟨_, hP, hpos, hsum, h5, h6⟩ := h
  have big : ∀ a ∈ L, 2 ≤ a.1 → a.2 < 12 := by
    intro a ha h2
    have h1 : a.1 ^ a.2 ≤ n := by
      rw [← hsum]
      exact List.le_sum_of_mem (List.mem_map_of_mem ha)
    have h3 : 2 ^ a.2 ≤ a.1 ^ a.2 := Nat.pow_le_pow_left h2 _
    by_contra hc
    have : 2 ^ 12 ≤ 2 ^ a.2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  intro a ha
  rcases Nat.lt_or_ge a.1 2 with h2 | h2
  · have ha1 : a.1 = 1 := by have := (hpos a ha).1; omega
    obtain ⟨l1, l2, rfl⟩ := List.mem_iff_append.mp ha
    cases l1 with
    | cons c l1 =>
      exfalso
      have hc := (hpos c (by simp)).1
      rw [List.cons_append, List.pairwise_cons] at hP
      have := (hP.1 a (by simp)).1
      omega
    | nil =>
      obtain ⟨s, x⟩ := a
      simp only at ha1
      subst ha1
      cases l2 with
      | nil => have := h5 x rfl; simp; omega
      | cons b M =>
        have hx := h6 x b M rfl
        simp only [List.nil_append, List.pairwise_cons] at hP
        have hb := big b (by simp) (hP.1 b (by simp)).1
        simp; omega
  · have := big a ha h2; omega

theorem rep_mem_gen {n : ℕ} (hn : n < 2 ^ 12) {L : List (ℕ × ℕ)} (h : Rep n L) :
    L ∈ (gen 11 n 1).filter restr := by
  rw [List.mem_filter]
  refine ⟨?_, restr_of_rep h⟩
  have hb := exp_bound hn h
  obtain ⟨_, hP, hpos, hsum, _, _⟩ := h
  apply gen_complete 11 n 1 L hP _ hsum
  intro a ha
  have := hpos a ha
  have := hb a ha
  omega

theorem gen2879 : (gen 11 2879 1).filter restr =
    [[(3, 6), (5, 3), (45, 2)], [(1, 7), (2, 6), (4, 4), (13, 3), (19, 2)],
      [(2, 9), (3, 5), (5, 4), (7, 3), (34, 2)], [(1, 10), (2, 9), (3, 5), (6, 4), (7, 3), (22, 2)],
      [(2, 11), (3, 4), (5, 3), (25, 2)]] := by
  decide +kernel

theorem ways_eq : ways 2879 = 5 := by
  have hset : {L : List (ℕ × ℕ) | Rep 2879 L} =
      ↑(({[(3, 6), (5, 3), (45, 2)], [(1, 7), (2, 6), (4, 4), (13, 3), (19, 2)],
      [(2, 9), (3, 5), (5, 4), (7, 3), (34, 2)], [(1, 10), (2, 9), (3, 5), (6, 4), (7, 3), (22, 2)],
      [(2, 11), (3, 4), (5, 3), (25, 2)]} : Finset (List (ℕ × ℕ)))) := by
    ext L
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · intro h
      have := rep_mem_gen (by norm_num) h
      rw [gen2879] at this
      simpa using this
    · rintro (rfl | rfl | rfl | rfl | rfl) <;>
        refine ⟨by simp, by decide, by decide, by decide, ?_, ?_⟩ <;> intros <;> simp_all <;>
        (obtain ⟨h1, h2, -⟩ := ‹_ ∧ _›; subst h1 h2; rfl)
  unfold ways
  rw [hset, Set.ncard_coe_finset]
  decide


end OMA.A393032H1

theorem OMA.solution : OMA.R_oeis_a393032_R1.H1 := OMA.A393032H1.ways_eq

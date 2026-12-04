import OMAStatements.S_mo_365392

namespace OMA.X_mo_365392

open OMA.S_mo_365392

theorem chain_start {p s : ℕ} {ks : List ℕ} (h : GapChain p s ks) : p.Prime ∧ 3 ≤ p := by
  cases h with
  | single p hp ho => exact ⟨hp, ho⟩
  | step hp ho hk he hgap tail => exact ⟨hp, ho⟩

theorem chain_end {p s : ℕ} {ks : List ℕ} (h : GapChain p s ks) : s = p + 2 * ks.sum := by
  induction h with
  | single p hp ho => simp
  | step hp ho hk he hgap tail ih => rw [ih, he, List.sum_cons]; ring

theorem chain_pos {p s : ℕ} {ks : List ℕ} (h : GapChain p s ks) : ∀ k ∈ ks, 0 < k := by
  induction h with
  | single p hp ho => simp
  | step hp ho hk he hgap tail ih =>
    intro k hk'
    rcases List.mem_cons.1 hk' with h | h
    · rw [h]; exact hk
    · exact ih k h

theorem chain_twin {p s : ℕ} {ks : List ℕ} (h : GapChain p s ks) :
    1 ∈ ks → ∃ q, p ≤ q ∧ q.Prime ∧ (q + 2).Prime := by
  induction h with
  | single p hp ho => simp
  | @step p q s k ks hp ho hk he hgap tail ih =>
    intro h1
    by_cases hk1 : k = 1
    · refine ⟨p, le_rfl, hp, ?_⟩
      have := (chain_start tail).1
      rw [he, hk1] at this
      simpa using this
    · have : 1 ∈ ks := by
        rcases List.mem_cons.1 h1 with h | h
        · exact absurd h.symm hk1
        · exact h
      obtain ⟨x, hx, hxp, hx2⟩ := ih this
      exact ⟨x, by omega, hxp, hx2⟩

theorem w_ge (k : ℕ) (hk : 0 < k) : k + 1 ≤ gapWeight k := by
  unfold gapWeight
  have := Nat.add_two_le_nth_prime (k - 1)
  omega

theorem w_prime (k : ℕ) : (gapWeight k).Prime := Nat.prime_nth_prime _

theorem w_one : gapWeight 1 = 2 := by
  unfold gapWeight; simpa using Nat.nth_prime_zero_eq_two

theorem w_eq_two {k : ℕ} (hk : 0 < k) (h : gapWeight k = 2) : k = 1 := by
  unfold gapWeight at h
  rw [← Nat.nth_prime_zero_eq_two] at h
  have := Nat.nth_injective Nat.infinite_setOfPred_prime h
  omega

theorem w_big {b : ℕ} (hb : 3 ≤ b) : b + 2 ≤ gapWeight b := by
  unfold gapWeight
  by_contra hcon
  have h1 := Nat.add_two_le_nth_prime (b - 1)
  have hmono : Nat.nth Nat.Prime (b - 2) < Nat.nth Nat.Prime (b - 1) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (show b - 2 < b - 1 by omega)
  have h2 := Nat.add_two_le_nth_prime (b - 2)
  have e1 : Nat.nth Nat.Prime (b - 1) = b + 1 := by omega
  have e2 : Nat.nth Nat.Prime (b - 2) = b := by omega
  have p1 := Nat.prime_nth_prime (b - 1)
  have p2 := Nat.prime_nth_prime (b - 2)
  rw [e1] at p1
  rw [e2] at p2
  rcases p1.eq_two_or_odd with h | h <;> rcases p2.eq_two_or_odd with h' | h' <;> omega

theorem prod_ge (L : List ℕ) (hL : ∀ k ∈ L, 0 < k) (hlen : 2 ≤ L.length) :
    L.sum + 2 ≤ (L.map gapWeight).prod := by
  induction L with
  | nil => simp at hlen
  | cons a L ih =>
    have ha := hL a (List.mem_cons_self)
    have hL' : ∀ k ∈ L, 0 < k := fun k hk => hL k (List.mem_cons_of_mem _ hk)
    have hwa := w_ge a ha
    simp only [List.sum_cons, List.map_cons, List.prod_cons]
    rcases L with _ | ⟨b, L⟩
    · simp at hlen
    · rcases L with _ | ⟨c, L⟩
      · have hb := hL' b (List.mem_cons_self)
        have hwb := w_ge b hb
        simp only [List.sum_cons, List.sum_nil, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_nil, mul_one]
        nlinarith
      · have ih' := ih hL' (by simp)
        have : 0 < ((b :: c :: L).map gapWeight).prod := by
          apply List.prod_pos
          intro x hx
          obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
          exact (w_prime y).pos
        nlinarith

theorem r_small {ks : List ℕ} (hpos : ∀ k ∈ ks, 0 < k)
    (hprod : (ks.map gapWeight).prod = 2 * ks.sum) : ks.sum ≤ 3 ∧ 1 ∈ ks := by
  rcases ks with _ | ⟨a, ks⟩
  · simp at hprod
  · have ha := hpos a (List.mem_cons_self)
    rcases ks with _ | ⟨b, ks⟩
    · simp at hprod
      have hp := w_prime a
      rw [hprod] at hp
      have : a = 1 := by
        rcases hp.eq_two_or_odd with h | h
        · omega
        · omega
      subst this
      simp
    · have hb := hpos b (List.mem_cons_of_mem _ List.mem_cons_self)
      rcases ks with _ | ⟨c, ks⟩
      · simp at hprod
        have hwa := w_ge a ha
        have hwb := w_ge b hb
        have hab : a = 1 ∨ b = 1 := by
          by_contra hcon
          push Not at hcon
          have : 2 ≤ a := by omega
          have : 2 ≤ b := by omega
          nlinarith
        rcases hab with h | h
        · subst h
          rw [w_one] at hprod
          have hb3 : b ≤ 2 := by
            by_contra hcon
            have := w_big (b := b) (by omega)
            omega
          simp; omega
        · subst h
          rw [w_one] at hprod
          have ha3 : a ≤ 2 := by
            by_contra hcon
            have := w_big (b := a) (by omega)
            omega
          simp; omega
      · exfalso
        have hL : ∀ k ∈ b :: c :: ks, 0 < k := fun k hk => hpos k (List.mem_cons_of_mem _ hk)
        have h1 := prod_ge (b :: c :: ks) hL (by simp)
        have hwa := w_ge a ha
        rw [List.map_cons, List.prod_cons, List.sum_cons] at hprod
        set P := ((b :: c :: ks).map gapWeight).prod
        set T := (b :: c :: ks).sum
        have hT : 2 ≤ T := by
          have := hL b List.mem_cons_self
          have := hL c (List.mem_cons_of_mem _ List.mem_cons_self)
          simp only [T, List.sum_cons]; omega
        nlinarith

theorem X_main :
    (∀ N : ℕ, ∃ n ≥ N, FixedPoint n) ↔
    (∀ N : ℕ, ∃ p ≥ N, p.Prime ∧ (p + 2).Prime) := by
  constructor
  · intro h N
    obtain ⟨n, hn, h4, hnp, r, ks, hr, hch, hprod⟩ := h (N + 3)
    have hend := chain_end hch
    have hpos := chain_pos hch
    have hrpos : 0 < r := hr.1.1
    have hrle : r ≤ n := by
      have h0 := hr.1.2.1
      by_contra hcon
      have e : n - r = 0 := by omega
      rw [e] at h0
      exact Nat.not_prime_zero h0
    have hsum : ks.sum = r := by omega
    have := r_small hpos (by rw [hprod, hsum])
    obtain ⟨hr3, h1⟩ := this
    obtain ⟨q, hq, hqp, hq2⟩ := chain_twin hch h1
    exact ⟨q, by omega, hqp, hq2⟩
  · intro h N
    obtain ⟨p, hp, hpp, hp2⟩ := h (N + 3)
    have hp3 : 3 ≤ p := by
      rcases hpp.eq_two_or_odd with h2 | h2
      · subst h2; norm_num at hp2
      · have := hpp.two_le; omega
    have hodd : p % 2 = 1 := by
      rcases hpp.eq_two_or_odd with h2 | h2
      · omega
      · exact h2
    refine ⟨p + 1, by omega, by omega, ?_, 1, [1], ?_, ?_, ?_⟩
    · intro hpr
      rcases hpr.eq_two_or_odd with h2 | h2 <;> omega
    · refine ⟨⟨by norm_num, by simpa using hpp, by simpa [add_assoc] using hp2⟩, ?_⟩
      intro s hs
      exact hs.1
    · have e1 : p + 1 - 1 = p := by omega
      have e2 : p + 1 + 1 = p + 2 := by omega
      rw [e1, e2]
      refine GapChain.step hpp hp3 (by norm_num) (by ring) ?_ (GapChain.single _ hp2 (by omega))
      intro j hj1 hj2
      have : j = p + 1 := by omega
      subst this
      intro hpr
      rcases hpr.eq_two_or_odd with h2 | h2 <;> omega
    · simp [w_one]

end OMA.X_mo_365392

theorem OMA.solution : type_of% @OMA.S_mo_365392.main := OMA.X_mo_365392.X_main

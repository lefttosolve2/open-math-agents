import OMAStatements.S_mo_81919

namespace OMA.X_mo_81919
open OMA.S_mo_81919

def d1 (v w : ℤ × ℤ) : ℕ := (v.1 - w.1).natAbs + (v.2 - w.2).natAbs

theorem adj_iff (u v : ℤ × ℤ) : grid.Adj u v ↔ (u.1 - v.1).natAbs + (u.2 - v.2).natAbs = 1 := by
  simp only [grid, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · omega
  · intro h
    refine ⟨?_, Or.inl h⟩
    rintro rfl; simp at h

theorem walk_ge {v w : ℤ × ℤ} (p : grid.Walk v w) : d1 v w ≤ p.length := by
  induction p with
  | nil => simp [d1]
  | cons h p ih =>
    rw [adj_iff] at h
    simp only [SimpleGraph.Walk.length_cons, d1] at *
    omega

theorem walk_exists : ∀ k : ℕ, ∀ v w : ℤ × ℤ, d1 v w = k → ∃ p : grid.Walk v w, p.length = k := by
  intro k
  induction k with
  | zero =>
    intro v w h
    have : v = w := by simp only [d1] at h; ext <;> omega
    subst this; exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ k ih =>
    intro v w h
    have key : ∃ u : ℤ × ℤ, grid.Adj v u ∧ d1 u w = k := by
      simp only [d1] at h
      by_cases h1 : v.1 < w.1
      · exact ⟨(v.1 + 1, v.2), by rw [adj_iff]; dsimp only; omega, by simp only [d1]; omega⟩
      by_cases h2 : w.1 < v.1
      · exact ⟨(v.1 - 1, v.2), by rw [adj_iff]; dsimp only; omega, by simp only [d1]; omega⟩
      by_cases h3 : v.2 < w.2
      · exact ⟨(v.1, v.2 + 1), by rw [adj_iff]; dsimp only; omega, by simp only [d1]; omega⟩
      · exact ⟨(v.1, v.2 - 1), by rw [adj_iff]; dsimp only; omega, by simp only [d1]; omega⟩
    obtain ⟨u, hu, hd⟩ := key
    obtain ⟨p, hp⟩ := ih u w hd
    exact ⟨SimpleGraph.Walk.cons hu p, by simp [hp]⟩

theorem dist_eq (v w : ℤ × ℤ) : grid.dist v w = d1 v w := by
  obtain ⟨p, hp⟩ := walk_exists _ v w rfl
  apply le_antisymm
  · rw [← hp]; exact SimpleGraph.dist_le p
  · obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
    rw [← hq]; exact walk_ge q

def f (n : ℕ) (x : Fin 4 × Fin n) : ℤ × ℤ :=
  if x.1.val = 0 then ((n:ℤ) - x.2.val, x.2.val)
  else if x.1.val = 1 then (-(x.2.val:ℤ), (n:ℤ) - x.2.val)
  else if x.1.val = 2 then (-((n:ℤ) - x.2.val), -(x.2.val:ℤ))
  else ((x.2.val:ℤ), -((n:ℤ) - x.2.val))

theorem f_inj (n : ℕ) : Function.Injective (f n) := by
  rintro ⟨j, k⟩ ⟨j', k'⟩ h
  have := k.isLt; have := k'.isLt
  fin_cases j <;> fin_cases j' <;> simp [f, Prod.ext_iff, Fin.ext_iff] at h ⊢ <;> omega

theorem f_range (n : ℕ) (hn : 1 ≤ n) : Set.range (f n) = {z : ℤ × ℤ | z.1.natAbs + z.2.natAbs = n} := by
  ext ⟨a, b⟩
  simp only [Set.mem_range, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨j, k⟩, h⟩
    have := k.isLt
    fin_cases j <;> simp [f, Prod.ext_iff] at h <;> omega
  · intro h
    by_cases h1 : 0 < a ∧ 0 ≤ b
    · exact ⟨(0, ⟨b.natAbs, by omega⟩), by simp [f, Prod.ext_iff, abs_of_nonneg h1.2]; omega⟩
    by_cases h2 : a ≤ 0 ∧ 0 < b
    · exact ⟨(1, ⟨a.natAbs, by omega⟩), by simp [f, Prod.ext_iff, abs_of_nonpos h2.1]; omega⟩
    by_cases h3 : a < 0 ∧ b ≤ 0
    · exact ⟨(2, ⟨b.natAbs, by omega⟩), by simp [f, Prod.ext_iff, abs_of_nonpos h3.2]; omega⟩
    · have ha : 0 ≤ a := by omega
      exact ⟨(3, ⟨a.natAbs, by omega⟩), by simp [f, Prod.ext_iff, abs_of_nonneg ha]; omega⟩

end OMA.X_mo_81919

open OMA.S_mo_81919 OMA.X_mo_81919 in
theorem OMA.solution : type_of% @OMA.S_mo_81919.main := by
  refine ⟨⟨fun v w => (walk_exists _ v w rfl).choose.reachable⟩, fun v n hn => ?_⟩
  have hset : {w : ℤ × ℤ | grid.dist v w = n} = Set.range (fun x => v - f n x) := by
    ext w
    simp only [Set.mem_setOf_eq, dist_eq, d1]
    constructor
    · intro h
      have : v - w ∈ Set.range (f n) := by
        rw [f_range n hn]; simp only [Set.mem_setOf_eq, Prod.fst_sub, Prod.snd_sub]; exact h
      obtain ⟨x, hx⟩ := this
      exact ⟨x, by show v - f n x = w; rw [hx, sub_sub_cancel]⟩
    · rintro ⟨x, rfl⟩
      have : f n x ∈ Set.range (f n) := ⟨x, rfl⟩
      rw [f_range n hn] at this
      simpa using this
  rw [hset, Set.ncard_range_of_injective]
  · simp [Nat.card_eq_fintype_card]
  · intro x y h
    exact f_inj n (sub_right_injective h)

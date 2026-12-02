import OMAStatements.S_mo_81919
import Mathlib

/-! Graph distance in the grid is the ℓ¹ distance D: along a walk D changes by at most one per
step, and a greedy step towards the target lowers D by one. The sphere of radius n ≥ 1 is the
injective image of Fin 4 × Fin n under (k, i) ↦ v + (n-i, i), (-i, n-i), (i-n, -i), (i, i-n). -/

open OMA.S_mo_81919

namespace OMA.P_mo_81919

def D (u w : ℤ × ℤ) : ℕ := (u.1 - w.1).natAbs + (u.2 - w.2).natAbs

lemma adj_iff (u w : ℤ × ℤ) : grid.Adj u w ↔ D u w = 1 := by
  simp only [grid, SimpleGraph.fromRel_adj, D, ne_eq]
  constructor
  · rintro ⟨-, h | h⟩ <;> omega
  · intro h
    refine ⟨?_, Or.inl h⟩
    rintro rfl; simp at h

lemma lower {u w : ℤ × ℤ} (p : grid.Walk u w) : D u w ≤ p.length := by
  induction p with
  | nil => simp [D]
  | cons h p ih =>
    rw [adj_iff] at h
    simp only [SimpleGraph.Walk.length_cons]
    simp only [D] at *
    omega

lemma upper (k : ℕ) : ∀ u w : ℤ × ℤ, D u w = k → ∃ p : grid.Walk u w, p.length = k := by
  induction k with
  | zero =>
    intro u w h
    have : u = w := by
      simp only [D] at h
      ext <;> omega
    subst this
    exact ⟨.nil, rfl⟩
  | succ k ih =>
    intro u w h
    have step : ∃ x, D u x = 1 ∧ D x w = k := by
      simp only [D] at h ⊢
      by_cases h1 : u.1 < w.1
      · exact ⟨(u.1 + 1, u.2), by simp, by simp; omega⟩
      by_cases h2 : w.1 < u.1
      · exact ⟨(u.1 - 1, u.2), by simp, by simp; omega⟩
      by_cases h3 : u.2 < w.2
      · exact ⟨(u.1, u.2 + 1), by simp, by simp; omega⟩
      · exact ⟨(u.1, u.2 - 1), by simp, by simp; omega⟩
    obtain ⟨x, hx1, hx2⟩ := step
    obtain ⟨p, hp⟩ := ih x w hx2
    exact ⟨.cons ((adj_iff u x).2 hx1) p, by simp [hp]⟩

lemma conn : grid.Connected := by
  haveI : Nonempty (ℤ × ℤ) := ⟨(0, 0)⟩
  refine ⟨fun u w => ?_⟩
  obtain ⟨p, -⟩ := upper (D u w) u w rfl
  exact p.reachable

lemma dist_eq (u w : ℤ × ℤ) : grid.dist u w = D u w := by
  obtain ⟨p, hp⟩ := conn.exists_walk_length_eq_dist u w
  obtain ⟨q, hq⟩ := upper (D u w) u w rfl
  have := lower p
  have := SimpleGraph.dist_le q
  omega

def g (v : ℤ × ℤ) (n : ℕ) (x : Fin 4 × Fin n) : ℤ × ℤ :=
  let i : ℤ := (x.2 : ℕ)
  match x.1 with
  | 0 => (v.1 + (n - i), v.2 + i)
  | 1 => (v.1 - i, v.2 + (n - i))
  | 2 => (v.1 + (i - n), v.2 - i)
  | 3 => (v.1 + i, v.2 + (i - n))

lemma g_inj (v : ℤ × ℤ) (n : ℕ) : Function.Injective (g v n) := by
  rintro ⟨k, i⟩ ⟨k', i'⟩ h
  have hi := i.2
  have hi' := i'.2
  fin_cases k <;> fin_cases k' <;> simp [g, Prod.ext_iff] at h ⊢ <;> (try omega) <;>
    exact Fin.ext (by omega)

lemma range_g (v : ℤ × ℤ) (n : ℕ) (hn : 1 ≤ n) :
    Set.range (g v n) = {w | D v w = n} := by
  ext w
  simp only [Set.mem_range, Set.mem_setOf_eq, D]
  constructor
  · rintro ⟨⟨k, i⟩, rfl⟩
    have hi := i.2
    fin_cases k <;> simp [g] <;> omega
  · intro h
    by_cases q1 : v.1 < w.1 ∧ v.2 ≤ w.2
    · refine ⟨(0, ⟨(w.2 - v.2).toNat, by omega⟩), ?_⟩
      simp [g, Prod.ext_iff]; omega
    by_cases q2 : w.1 ≤ v.1 ∧ v.2 < w.2
    · refine ⟨(1, ⟨(v.1 - w.1).toNat, by omega⟩), ?_⟩
      simp [g, Prod.ext_iff]; omega
    by_cases q3 : w.1 < v.1 ∧ w.2 ≤ v.2
    · refine ⟨(2, ⟨(v.2 - w.2).toNat, by omega⟩), ?_⟩
      simp [g, Prod.ext_iff]; omega
    · refine ⟨(3, ⟨(w.1 - v.1).toNat, by omega⟩), ?_⟩
      simp [g, Prod.ext_iff]; omega

end OMA.P_mo_81919

open OMA.P_mo_81919 in
theorem OMA.solution : type_of% @OMA.S_mo_81919.main := by
  refine ⟨conn, fun v n hn => ?_⟩
  have : {w : ℤ × ℤ | grid.dist v w = n} = Set.range (g v n) := by
    rw [range_g v n hn]
    ext w
    simp [dist_eq]
  rw [this, Set.ncard_range_of_injective (g_inj v n)]
  simp [Nat.card_prod]

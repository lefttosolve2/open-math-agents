import OMAReductions.R_oeis_a117150_R1
import Mathlib

/-!
# A094077 is a bijection of the positive integers (H1 of `R_oeis_a117150_R1`)

Write `b k` for the last entry of `build k` (so `A094077 (k+1) = b k`).
We prove, by induction on `j`, an invariant of the list `L = build (2*j)`
(whose last entry `c` is a "least unused" term):
`L` has no duplicates, all entries are positive, every positive `m ≤ c` occurs in `L`,
every entry is `< c + (2*j+2)` (so the next, additive, term is new), and `j + 1 ≤ c`.
Since `build n` is the list of `b 0, …, b n`, injectivity, positivity and
surjectivity of `b` follow.
-/

open OMA.S_oeis_a117150

theorem a117150_length (n : ℕ) : (build n).length = n + 1 := by
  induction n with
  | zero => simp [build]
  | succ n ih =>
    show (step (build n)).length = _
    unfold step
    split_ifs <;> simp [ih]

theorem a117150_succ (n : ℕ) :
    build (n + 1) = build n ++ [(build (n + 1)).getLastD 0] := by
  show step (build n) = _ ++ [(step (build n)).getLastD 0]
  unfold step
  split_ifs <;> simp

theorem a117150_even (n : ℕ) (h : n % 2 = 0) :
    build (n + 1) = build n ++ [(build n).getLastD 0 + (n + 1 + 1)] := by
  show step (build n) = _
  unfold step
  rw [if_pos (by rw [a117150_length]; omega), a117150_length]

theorem a117150_odd (n : ℕ) (h : n % 2 = 1) :
    build (n + 1) = build n ++ [sInf {m : ℕ | 0 < m ∧ m ∉ build n}] := by
  show step (build n) = _
  unfold step
  rw [if_neg (by rw [a117150_length]; omega)]

theorem a117150_mex (L : List ℕ) :
    0 < sInf {m : ℕ | 0 < m ∧ m ∉ L} ∧ sInf {m : ℕ | 0 < m ∧ m ∉ L} ∉ L := by
  have hne : {m : ℕ | 0 < m ∧ m ∉ L}.Nonempty := by
    obtain ⟨a, ha, hb⟩ := (Set.Ioi_infinite (0 : ℕ)).exists_notMem_finset L.toFinset
    exact ⟨a, ha, by simpa using hb⟩
  exact Nat.sInf_mem hne

theorem a117150_mex_lt (L : List ℕ) (m : ℕ) (h0 : 0 < m)
    (h : m < sInf {m : ℕ | 0 < m ∧ m ∉ L}) : m ∈ L := by
  by_contra hc
  exact Nat.notMem_of_lt_sInf h ⟨h0, hc⟩

theorem a117150_inv (j : ℕ) :
    (build (2 * j)).Nodup ∧ (∀ x ∈ build (2 * j), 0 < x) ∧
    (∀ m, 0 < m → m ≤ (build (2 * j)).getLastD 0 → m ∈ build (2 * j)) ∧
    (∀ x ∈ build (2 * j), x < (build (2 * j)).getLastD 0 + (2 * j + 2)) ∧
    j + 1 ≤ (build (2 * j)).getLastD 0 := by
  induction j with
  | zero =>
    refine ⟨by simp [build], by simp [build], ?_, by simp [build], by simp [build]⟩
    intro m h0 h1
    simp [build] at h1 ⊢
    omega
  | succ j ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    have e1 := a117150_even (2 * j) (by omega)
    have e2 := a117150_odd (2 * j + 1) (by omega)
    obtain ⟨z0, zn⟩ := a117150_mex (build (2 * j + 1))
    have hlt := a117150_mex_lt (build (2 * j + 1))
    generalize sInf {m : ℕ | 0 < m ∧ m ∉ build (2 * j + 1)} = z at e2 z0 zn hlt
    rw [e1] at e2 zn hlt
    generalize (build (2 * j)).getLastD 0 = c at *
    generalize build (2 * j) = L at *
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, e2]
    have hcL : c ∈ L := h3 c (by omega) le_rfl
    simp only [List.mem_append, List.mem_singleton, not_or] at zn hlt
    have hcz : c < z := by
      rcases lt_trichotomy c z with h | h | h
      · exact h
      · exact absurd (h ▸ hcL) zn.1
      · exact absurd (h3 z z0 h.le) zn.1
    have hy : c + (2 * j + 1 + 1) ∉ L := fun h => by
      have := h4 _ h
      omega
    have hlast : (L ++ [c + (2 * j + 1 + 1)] ++ [z]).getLastD 0 = z := by simp
    rw [hlast]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine List.Nodup.append (List.Nodup.append h1 (List.nodup_singleton _) ?_)
        (List.nodup_singleton _) ?_
      · simpa using hy
      · intro x hx hxz
        simp only [List.mem_append, List.mem_singleton] at hx hxz
        subst hxz
        exact hx.elim zn.1 zn.2
    · intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with (hx | hx) | hx
      · exact h2 x hx
      · omega
      · omega
    · intro m hm hmz
      simp only [List.mem_append, List.mem_singleton]
      rcases Nat.lt_or_ge m z with h | h
      · exact Or.inl (hlt m hm h)
      · exact Or.inr (by omega)
    · intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with (hx | hx) | hx
      · have := h4 x hx
        omega
      · omega
      · omega
    · omega

theorem a117150_map (n : ℕ) :
    build n = (List.range (n + 1)).map (fun k => (build k).getLastD 0) := by
  induction n with
  | zero => simp [build]
  | succ n ih =>
    rw [List.range_succ, List.map_append, ← ih]
    exact a117150_succ n

theorem OMA.solution : OMA.R_oeis_a117150_R1.H1 := by
  have inj : ∀ a b, (build a).getLastD 0 = (build b).getLastD 0 → a = b := by
    intro a b h
    have hn := (a117150_inv (a + b)).1
    rw [a117150_map] at hn
    exact List.inj_on_of_nodup_map hn (by simp; omega) (by simp; omega) h
  have pos : ∀ k, 0 < (build k).getLastD 0 := by
    intro k
    apply (a117150_inv k).2.1
    rw [a117150_map (2 * k)]
    exact List.mem_map.2 ⟨k, by simp; omega, rfl⟩
  have surj : ∀ m, 0 < m → ∃ k, (build k).getLastD 0 = m := by
    intro m hm
    obtain ⟨_, _, h3, _, h5⟩ := a117150_inv m
    have hmem := h3 m hm (by omega)
    rw [a117150_map] at hmem
    obtain ⟨k, _, hk⟩ := List.mem_map.1 hmem
    exact ⟨k, hk⟩
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hn)
    exact pos k
  · intro n hn m hm h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hn)
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hm)
    rw [inj k l h]
  · intro m hm
    obtain ⟨k, hk⟩ := surj m hm
    exact ⟨k + 1, Nat.succ_pos k, hk⟩

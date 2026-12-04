import OMAStatements.S_mo_156128

-- Problem: Should I expect to see numbers this smooth? (maximal totative-count deviations for primorials)
-- Upstream: formal-conjectures statements/mo-156128.lean:0 (declaration OMA.S_mo_156128.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)
-- The function go scans x = 1, 2, ..., m once, carrying the running count of totatives and a flag
-- saying that every deviation so far is at most B; go_spec proves it computes cnt and the bound.
-- The five cases are then small kernel evaluations (the largest scans 2309 values).

namespace OMA.Mo156128

open OMA.S_mo_156128

def go (n : ℕ) (φ B : ℤ) : ℕ → ℕ × Bool
  | 0 => (0, true)
  | x + 1 =>
    match go n φ B x with
    | (c, ok) =>
      (c + (if Nat.Coprime (x + 1) n then 1 else 0),
        ok && decide ((n : ℤ) * ((c + (if Nat.Coprime (x + 1) n then 1 else 0) : ℕ) : ℤ) -
          ((x + 1 : ℕ) : ℤ) * φ ≤ B))

theorem cnt_succ (n m : ℕ) :
    cnt n (m + 1) = cnt n m + (if Nat.Coprime (m + 1) n then 1 else 0) := by
  unfold cnt
  have h : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext t
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [h, Finset.filter_insert]
  split_ifs with hc
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

theorem go_spec (n : ℕ) (φ B : ℤ) : ∀ m, (go n φ B m).1 = cnt n m ∧
    ((go n φ B m).2 = true ↔
      ∀ x ∈ Finset.Icc 1 m, (n : ℤ) * (cnt n x : ℤ) - (x : ℤ) * φ ≤ B) := by
  intro m
  induction m with
  | zero => simp [go, cnt]
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hgo : go n φ B (m + 1) =
        ((go n φ B m).1 + (if Nat.Coprime (m + 1) n then 1 else 0),
          (go n φ B m).2 && decide ((n : ℤ) *
            (((go n φ B m).1 + (if Nat.Coprime (m + 1) n then 1 else 0) : ℕ) : ℤ) -
            ((m + 1 : ℕ) : ℤ) * φ ≤ B)) := by
      rw [go]
    rw [hgo, ih1, ← cnt_succ]
    refine ⟨rfl, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, ih2]
    constructor
    · rintro ⟨h1, h2⟩ x hx
      rcases Nat.lt_or_ge x (m + 1) with hlt | hge
      · exact h1 x (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hx).1, by omega⟩)
      · have hxm : x = m + 1 := le_antisymm (Finset.mem_Icc.mp hx).2 hge
        subst hxm
        exact h2
    · intro h
      refine ⟨fun x hx => h x (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hx).1, by
        have := (Finset.mem_Icc.mp hx).2
        omega⟩), ?_⟩
      rcases Nat.eq_zero_or_pos (m + 1) with h0 | hpos
      · omega
      · exact h (m + 1) (Finset.mem_Icc.mpr ⟨hpos, le_rfl⟩)

theorem entry (P : ℕ) (φ B : ℤ) (x0 c0 : ℕ) (hφ : (Nat.totient P : ℤ) = φ)
    (h1 : (go P φ B (P - 1)).2 = true) (h2 : (go P φ B x0).1 = c0)
    (h3 : (P : ℤ) * (c0 : ℤ) - (x0 : ℤ) * φ = B) (h4 : 1 ≤ x0 ∧ x0 ≤ P - 1) :
    (∃ x ∈ Finset.Icc 1 (P - 1), dev P x = B) ∧
      ∀ x ∈ Finset.Icc 1 (P - 1), dev P x ≤ B := by
  constructor
  · refine ⟨x0, Finset.mem_Icc.mpr h4, ?_⟩
    unfold dev
    rw [hφ, ← (go_spec P φ B x0).1, h2]
    exact h3
  · intro x hx
    unfold dev
    rw [hφ]
    exact ((go_spec P φ B (P - 1)).2.mp h1) x hx

end OMA.Mo156128

open OMA.Mo156128 OMA.S_mo_156128 in
theorem OMA.solution : type_of% @OMA.S_mo_156128.main := by
  have p2 : primorial 2 = 2 := by decide +kernel
  have p3 : primorial 3 = 6 := by decide +kernel
  have p5 : primorial 5 = 30 := by decide +kernel
  have p7 : primorial 7 = 210 := by decide +kernel
  have p11 : primorial 11 = 2310 := by decide +kernel
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · rw [p2]
    exact entry 2 1 1 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by decide)
  · rw [p3]
    exact entry 6 2 4 1 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by decide)
  · rw [p5]
    exact entry 30 8 28 19 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by decide)
  · rw [p7]
    exact entry 210 48 318 199 47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by decide)
  · rw [p11]
    exact entry 2310 480 5820 113 26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by decide)

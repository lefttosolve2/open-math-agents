import OMAStatements.S_mo_427492
import Mathlib

open OMA.S_mo_427492

private theorem shortest_le {d : ℕ} {w : Lattice d → ℕ} (v : List (Lattice d)) :
    shortest w v.sum ≤ Cost w v := by
  classical
  exact Nat.find_min' (exists_cost w v.sum) ⟨v, rfl, rfl⟩

private theorem pick {d : ℕ} (w : Lattice d → ℕ) (x : Lattice d) :
    Attains w x (shortest w x) := by
  classical
  exact Nat.find_spec (exists_cost w x)

private theorem shortest_length {d : ℕ} {w : Lattice d → ℕ}
    (hw : ∀ x, w (-x) = w x) : IsLength (shortest w) := by
  have hneg (l : List (Lattice d)) :
      (l.map Neg.neg).sum = -l.sum ∧ Cost w (l.map Neg.neg) = Cost w l := by
    induction l with
    | nil => simp [Cost]
    | cons a l ih => rcases ih with ⟨h₁,h₂⟩; simp_all [Cost, add_comm]
  have hone (x : Lattice d) : shortest w (-x) ≤ shortest w x := by
    obtain ⟨l, hsum, hcost⟩ := pick w x
    have hh := shortest_le (w := w) (l.map Neg.neg)
    simpa only [(hneg l).1, (hneg l).2, hsum, hcost] using hh
  refine ⟨Nat.le_zero.mp (shortest_le (w := w) []), fun x => ?_, fun x y => ?_⟩
  · exact le_antisymm (hone x) (by simpa using hone (-x))
  · obtain ⟨l, hl, hcl⟩ := pick w x
    obtain ⟨r, hr, hcr⟩ := pick w y
    simpa [Cost, hl, hr, ← hcl, ← hcr] using shortest_le (w := w) (l ++ r)

private theorem length_eq {d : ℕ} {ℓ : Lattice d → ℕ} (hℓ : IsLength ℓ) :
    ℓ = shortest ℓ := by
  funext x
  apply le_antisymm
  · have h (l : List (Lattice d)) : ℓ l.sum ≤ Cost ℓ l := by
      induction l with
      | nil => simp [hℓ.1, Cost]
      | cons a l ih => exact (hℓ.2.2 a l.sum).trans (Nat.add_le_add_left ih _)
    obtain ⟨l, hl, hc⟩ := pick ℓ x
    simpa [hl, hc] using h l
  · simpa [Cost] using shortest_le (w := ℓ) [x]

private theorem finite_sublevels {d : ℕ} {w : Lattice d → ℕ}
    (hp : ∀ x ≠ 0, 0 < w x) (hf : ∀ n, {x | w x ≤ n}.Finite) :
    ∀ n, {x | shortest w x ≤ n}.Finite := by
  classical
  have reduce (l : List (Lattice d)) :
      ∃ l', l'.sum = l.sum ∧ Cost w l' ≤ Cost w l ∧ ∀ a ∈ l', a ≠ 0 := by
    induction l with
    | nil => exact ⟨[], rfl, le_rfl, by simp⟩
    | cons a l ih =>
      obtain ⟨l', hsum, hcost, hn⟩ := ih
      by_cases h : a = 0
      · exact ⟨l', by simp [h, hsum], hcost.trans (by simp [Cost]), hn⟩
      · exact ⟨a :: l', by simp [hsum], Nat.add_le_add_left hcost _, by
          intro x hx; rcases List.mem_cons.mp hx with rfl | hx
          · exact h
          · exact hn _ hx⟩
  have rep n x (h : shortest w x ≤ n) :
      ∃ l : List (Lattice d), l.sum = x ∧ Cost w l ≤ n ∧ ∀ a ∈ l, a ≠ 0 := by
    obtain ⟨l, hl, hc⟩ := pick w x
    obtain ⟨l', hl', hc', hn⟩ := reduce l
    exact ⟨l', hl'.trans hl, hc'.trans (hc ▸ h), hn⟩
  intro n
  induction n with
  | zero =>
    apply (Set.finite_singleton (0 : Lattice d)).subset
    intro x hx
    obtain ⟨l, hl, hc, hn⟩ := rep 0 x hx
    cases l with
    | nil => simpa using hl.symm
    | cons a l =>
      have hpos := hp a (hn a (by simp))
      have hcost : Cost w (a :: l) = w a + Cost w l := rfl
      omega
  | succ n ih =>
    let S := {x : Lattice d | w x ≤ n+1}
    let T := {x : Lattice d | shortest w x ≤ n}
    apply ((Set.finite_singleton (0 : Lattice d)).union
      (((hf (n+1)).prod ih).image (fun p : Lattice d × Lattice d => p.1 + p.2))).subset
    intro x hx
    obtain ⟨l, hl, hc, hn⟩ := rep (n+1) x hx
    cases l with
    | nil => exact Or.inl (by simpa using hl.symm)
    | cons a l =>
      have hpos := hp a (hn a (by simp))
      have hcost : Cost w (a :: l) = w a + Cost w l := rfl
      have hwl := shortest_le (w := w) l
      exact Or.inr ⟨(a, l.sum), ⟨(show a ∈ S from by dsimp [S]; omega),
        (show l.sum ∈ T from by dsimp [T]; omega)⟩, hl⟩

theorem OMA.solution : type_of% @OMA.S_mo_427492.main := by
  intro d
  constructor
  · intro ℓ
    exact ⟨fun h => ⟨ℓ, h.2.1, length_eq h⟩,
      by rintro ⟨w, hw, rfl⟩; exact shortest_length hw⟩
  · intro w hw
    constructor
    · intro hp
      have hℓ := shortest_length hw
      have hle (x : Lattice d) : shortest w x ≤ w x := by simpa [Cost] using shortest_le (w := w) [x]
      constructor
      · intro x hx
        by_contra! hz
        have hzero : ∀ n : ℕ, shortest w (n • x) = 0 := by
          intro n
          induction n with
          | zero => simpa using hℓ.1
          | succ n ih =>
            apply Nat.le_zero.mp
            rw [succ_nsmul]
            have hh := hℓ.2.2 (n • x) x
            rw [ih, zero_add] at hh
            exact hh.trans ((hle x).trans hz)
        have hf : Function.Injective (fun n : ℕ => n • x) := by
          obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
            by_contra! hh
            exact hx (funext hh)
          intro n m he
          have he' : (n : ℤ) * x i = (m : ℤ) * x i := by
            simpa [Pi.smul_apply, nsmul_eq_mul] using congrFun he i
          exact_mod_cast (mul_right_cancel₀ hi he')
        exact Set.infinite_range_of_injective hf ((hp 0).subset (by
          rintro _ ⟨n,rfl⟩; exact hzero n))
      · intro n
        apply (Set.finite_iUnion (fun i : Fin (n+1) => hp (i : ℕ))).subset
        intro x hx
        exact Set.mem_iUnion.mpr ⟨⟨shortest w x, by have := (hle x).trans hx; omega⟩, rfl⟩
    · rintro ⟨hp, hf⟩ n
      exact (finite_sublevels hp hf n).subset (fun _ h => le_of_eq h)

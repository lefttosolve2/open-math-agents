import OMAStatements.S_mo_469165

/-!
* For a set `T` of cells, the cells of `T` in row `i` form the rectangle `{i} × Tᵢ`, whose sum
  is at most `1`; summing over the `n` rows gives the bound `n`.
* For `n = 4` take `f = g / 2` with the sign matrix
  `g = (+ + - -; + - + -; - + - +; - - + +)`: all the `256` rectangle sums of `g` are between
  `-2` and `2`, the total is `0`, and the eight cells with `g = 1` have sum `8 / 2 = 4`.
* For `n = 4`, the six squares `{a, b} × {a, b}` contain every diagonal cell three times and
  every other cell once, so their sums add up to `2 tr f + (total sum) = 2 tr f`, which is
  at most `6`.
-/

open OMA.S_mo_469165

namespace MO469165

theorem row_sum {n : ℕ} (f : Fin n → Fin n → ℝ) (T : Finset (Fin n × Fin n)) (i : Fin n) :
    ∑ p ∈ T with p.1 = i, f p.1 p.2
      = rectangle f {i} (Finset.univ.filter (fun j => (i, j) ∈ T)) := by
  unfold rectangle
  rw [Finset.sum_singleton]
  refine Finset.sum_nbij' (fun p => p.2) (fun j => (i, j)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hp1, hp2⟩ := hp
    have hp2' : a = i := hp2
    subst hp2'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1⟩
  · intro j hj
    rw [Finset.mem_filter] at hj
    exact Finset.mem_filter.mpr ⟨hj.2, rfl⟩
  · rintro ⟨a, b⟩ hp
    rw [Finset.mem_filter] at hp
    have hp2' : a = i := hp.2
    subst hp2'
    rfl
  · intro j _
    rfl
  · rintro ⟨a, b⟩ hp
    rw [Finset.mem_filter] at hp
    have hp2' : a = i := hp.2
    subst hp2'
    rfl

theorem part1 (n : ℕ) (f : Fin n → Fin n → ℝ) (hf : admissible f)
    (T : Finset (Fin n × Fin n)) : (∑ p ∈ T, f p.1 p.2) ≤ n := by
  rw [← Finset.sum_fiberwise T Prod.fst (fun p => f p.1 p.2)]
  calc ∑ i : Fin n, ∑ p ∈ T with p.1 = i, f p.1 p.2
      ≤ ∑ _i : Fin n, (1 : ℝ) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [row_sum]
        exact (abs_le.mp (hf.2 _ _)).2
    _ = n := by simp

/-- The sign matrix. -/
def g : Fin 4 → Fin 4 → ℤ :=
  ![![1, 1, -1, -1], ![1, -1, 1, -1], ![-1, 1, -1, 1], ![-1, -1, 1, 1]]

/-- The example. -/
noncomputable def f₀ : Fin 4 → Fin 4 → ℝ := fun i j => (g i j : ℝ) / 2

/-- The cells where `g = 1`. -/
def T₀ : Finset (Fin 4 × Fin 4) := Finset.univ.filter (fun p => g p.1 p.2 = 1)

theorem g_rect : ∀ S T : Finset (Fin 4), |∑ i ∈ S, ∑ j ∈ T, g i j| ≤ 2 := by decide

theorem g_total : ∑ i : Fin 4, ∑ j : Fin 4, g i j = 0 := by decide

theorem g_T₀ : ∑ p ∈ T₀, g p.1 p.2 = 8 := by decide

theorem rect_f₀ (S T : Finset (Fin 4)) :
    rectangle f₀ S T = ((∑ i ∈ S, ∑ j ∈ T, g i j : ℤ) : ℝ) / 2 := by
  unfold rectangle f₀
  rw [Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Int.cast_sum, Finset.sum_div]

theorem f₀_admissible : admissible f₀ := by
  refine ⟨?_, fun S T => ?_⟩
  · rw [rect_f₀, g_total]
    simp
  · rw [rect_f₀, abs_div, abs_two, div_le_one (by norm_num)]
    exact_mod_cast g_rect S T

theorem f₀_T₀ : ∑ p ∈ T₀, f₀ p.1 p.2 = 4 := by
  have h : ∑ p ∈ T₀, f₀ p.1 p.2 = ((∑ p ∈ T₀, g p.1 p.2 : ℤ) : ℝ) / 2 := by
    unfold f₀
    rw [Int.cast_sum, Finset.sum_div]
  rw [h, g_T₀]
  norm_num

theorem rect_pair (f : Fin 4 → Fin 4 → ℝ) (a b : Fin 4) (hab : a ≠ b) :
    rectangle f {a, b} {a, b} = f a a + f a b + (f b a + f b b) := by
  unfold rectangle
  rw [Finset.sum_pair hab, Finset.sum_pair hab, Finset.sum_pair hab]

theorem part3 (f : Fin 4 → Fin 4 → ℝ) (hf : admissible f) : (∑ i, f i i) ≤ 3 := by
  obtain ⟨h0, hb⟩ := hf
  have p01 := (abs_le.mp (hb {0, 1} {0, 1})).2
  have p02 := (abs_le.mp (hb {0, 2} {0, 2})).2
  have p03 := (abs_le.mp (hb {0, 3} {0, 3})).2
  have p12 := (abs_le.mp (hb {1, 2} {1, 2})).2
  have p13 := (abs_le.mp (hb {1, 3} {1, 3})).2
  have p23 := (abs_le.mp (hb {2, 3} {2, 3})).2
  rw [rect_pair f _ _ (by decide)] at p01 p02 p03 p12 p13 p23
  simp only [rectangle, Fin.sum_univ_four] at h0
  rw [Fin.sum_univ_four]
  linarith

end MO469165

open MO469165 in
theorem OMA.solution : type_of% @OMA.S_mo_469165.main :=
  ⟨part1, ⟨f₀, T₀, f₀_admissible, f₀_T₀⟩, part3⟩

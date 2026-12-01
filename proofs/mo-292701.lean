import OMAStatements.S_mo_292701
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_292701.main := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  let v := padicValRat 2
  let H (x : ℚ) := x ^ 2 + 2
  have two : v 2 = 1 := padicValRat.self (by decide)
  have hp (x : ℚ) : 0 < H x := by dsimp [H]; positivity
  have hf (x : ℚ) (hx : x ≠ 0) : v (H x) = min (2 * v x) 1 := by
    simpa [v, H, two] using padicValRat.add_eq_min (p := 2) (hp x).ne' (pow_ne_zero 2 hx)
      (by norm_num) (by simp [v, two]; omega)
  have hb (x : ℚ) : v (H x) ≤ 1 := by
    by_cases hx : x = 0 <;> [simp [hx, H, two]; (rw [hf x hx]; exact min_le_right _ _)]
  let F (x y : ℚ) := H x * H y / 8
  have hl (x y : ℚ) : v (H (F x y)) = 2 * (v (H x) + v (H y) - 3) := by
    have h8 : v 8 = 3 := by
      rw [show (8 : ℚ) = 2 ^ 3 by norm_num]; simp [v, two, padicValRat.pow (p := 2) (2 : ℚ) 3]
    have hv : v (F x y) = v (H x) + v (H y) - 3 := by
      dsimp [v, F]
      rw [padicValRat.div (mul_pos (hp x) (hp y)).ne' (by norm_num),
        padicValRat.mul (hp x).ne' (hp y).ne']; exact congrArg _ h8
    rw [hf _ (div_pos (mul_pos (hp x) (hp y)) (by norm_num)).ne', hv,
      min_eq_left (by have := hb x; have := hb y; omega)]
  let col (x : ℚ) : Fin 3 := ⟨(v (H x) % 3).toNat, by omega⟩
  refine ⟨2, le_rfl, .C (1 / 8) * (.X 0 ^ 2 + 2) * (.X 1 ^ 2 + 2), col, ?_, fun a ha i he => ?_⟩
  · have h0 : v (H 0) = 1 := by simpa [H] using two
    have h1 : v (H 1) = 0 := by rw [hf 1 one_ne_zero]; simp [v]
    have h2 := hl 0 1
    intro i; fin_cases i
    · exact ⟨1, Fin.ext (by dsimp [col]; omega)⟩
    · exact ⟨0, Fin.ext (by dsimp [col]; omega)⟩
    · exact ⟨F 0 1, Fin.ext (by dsimp [col]; omega)⟩
  · have hne : (col (a 0)).1 ≠ (col (a 1)).1 := fun e => (by decide : (0 : Fin 2) ≠ 1) (ha (Fin.ext e))
    rw [show MvPolynomial.eval a (.C (1 / 8) * (.X 0 ^ 2 + 2) * (.X 1 ^ 2 + 2)) = F (a 0) (a 1) by
      simp [F, H]; ring] at he
    have := hl (a 0) (a 1); have := congrArg Fin.val he
    fin_cases i <;> dsimp [col] at * <;> omega

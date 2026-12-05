import OMAStatements.S_mo_480798
import Mathlib
open OMA.S_mo_480798
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_480798.main := by
  intro n hn x e s he hs hp hx w h hw hh K v u A B hA hB
  dsimp only
  have der (i a j : Fin n) : d i (fun z => (s z • e z) a j) x = s x * d i (fun z => e z a j) x + e x a j * d i s x := by
    unfold d
    change (fderiv ℝ (fun z => s z * e z a j) x) _ = _
    rw [fderiv_fun_mul (hs.differentiable (by simp)).differentiableAt ((he a j).differentiable (by simp)).differentiableAt]
    simp
  have simpSum (f g : Fin n → ℝ) (i j : Fin n) (t : ℝ) : (∑ b, (f b * (t * delta b j) - g b * (t * delta b i))) = f j * t - g i * t := by
    simp [delta, Finset.sum_sub_distrib, mul_ite]
  have eqn (i j a : Fin n) : s x * (h i a j - w i a j - (h j a i - w j a i)) = d j s x * delta a i - d i s x * delta a j := by
    have p := hw.2 i j a
    have q := hh.2 i j a
    rw [der i a j, der j a i] at q
    simp only [Matrix.smul_apply, smul_eq_mul, hx] at q
    rw [simpSum] at q
    simp only [hx] at p
    have r := simpSum (w i a) (w j a) i j 1
    simp only [one_mul, mul_one] at r
    rw [r] at p
    linear_combination q - s x * p
  have coeff (i a b : Fin n) : h i a b = w i a b + (delta i a * (d b s x / s x) - delta i b * (d a s x / s x)) := by
    have symmD (p q : Fin n) : delta p q = delta q p := by simp [delta, eq_comm]
    field_simp [ne_of_gt (hp x)]
    have p := eqn i b a
    have q := eqn b a i
    have r := eqn a i b
    rw [hh.1 b a i, hw.1 b a i] at p
    rw [hh.1 a i b, hw.1 a i b] at q
    rw [hh.1 i b a, hw.1 i b a] at r
    rw [symmD a i, symmD a b] at p
    rw [symmD b i] at r
    linarith only [p,q,r]
  have C (y : V n) (T : Mat n) : conn h y T = conn w y T + shift (fun i => d i s x / s x) y := by
    ext a b
    simp only [conn, shift, Matrix.add_apply, coeff, mul_add, mul_sub, ← mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
    simp [delta, mul_ite]
    <;> ring
  refine ⟨C v A, ?_⟩
  rw [bundleMetric, C v A, C u B]
  simp only [map_add, LinearMap.add_apply]
  ring

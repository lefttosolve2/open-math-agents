import OMAStatements.S_mo_143288
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Source: https://mathoverflow.net/questions/143288
-- Credit: @manolosake

open Matrix Finset OMA.S_mo_143288

namespace ShiftedWalk

variable {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ} {c : ℝ}

lemma scale_pair (d : Fin n → ℝ) (c : ℝ) (x y : Fin n → ℝ) :
    x ⬝ᵥ scale d c y = scale d c x ⬝ᵥ y := by
  apply sum_congr rfl
  intro i _
  simp only [scale, div_eq_mul_inv]
  ring

lemma symmetric (h : ∀ i j, W i j = W j i) (d : Fin n → ℝ) (c : ℝ)
    (b z : Fin n → ℝ) :
    b ⬝ᵥ precondition W d c z = z ⬝ᵥ precondition W d c b := by
  have ht : Wᵀ = W := Matrix.ext fun i j => h j i
  have hpair := dotProduct_transpose_mulVec W (scale d c b) (scale d c z)
  rw [ht] at hpair
  unfold precondition walk
  rw [dotProduct_add, dotProduct_add, scale_pair d c b z, dotProduct_comm _ z,
    scale_pair d c b (W *ᵥ _), scale_pair d c z (W *ᵥ _), hpair]

-- The signless Laplacian has quadratic form one half the sum of
-- W i j * (u i + u j)^2 over ordered pairs.
lemma signless (hs : ∀ i j, W i j = W j i) (hw : ∀ i j, 0 ≤ W i j)
    (hd : ∀ i, ∑ j, W i j = d i) (u : Fin n → ℝ) :
    0 ≤ (∑ i, d i * u i ^ 2) + u ⬝ᵥ W *ᵥ u := by
  have hrow : (∑ i, ∑ j, W i j * u i ^ 2) = ∑ i, d i * u i ^ 2 := by
    simp only [← sum_mul, hd]
  have hcol : (∑ i, ∑ j, W i j * u j ^ 2) = ∑ i, d i * u i ^ 2 := by
    rw [sum_comm]
    exact Eq.trans (sum_congr rfl fun i _ =>
      sum_congr rfl fun j _ => congrArg (fun a => a * u i ^ 2) (hs j i)) hrow
  have hp : 0 ≤ ∑ i, ∑ j, (W i j * u i ^ 2 + W i j * u j ^ 2 +
      2 * (u i * (W i j * u j))) := by
    apply sum_nonneg
    intro i _
    apply sum_nonneg
    intro j _
    have hv := mul_nonneg (hw i j) (sq_nonneg (u i + u j))
    linarith only [hv]
  simp only [sum_add_distrib, ← mul_sum] at hp
  rw [hrow, hcol] at hp
  unfold Matrix.mulVec dotProduct
  linarith only [hp]

lemma positive (hs : ∀ i j, W i j = W j i) (hw : ∀ i j, 0 ≤ W i j)
    (hd : ∀ i, ∑ j, W i j = d i) (hc : 0 < c) (hp : ∀ i, 0 < d i + c)
    (b : Fin n → ℝ) (hb : b ≠ 0) : 0 < b ⬝ᵥ precondition W d c b := by
  let u := scale d c b
  have henergy : b ⬝ᵥ u = (∑ i, d i * u i ^ 2) + ∑ i, c * u i ^ 2 := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have hi : u i * (d i + c) = b i := div_mul_cancel₀ _ (hp i).ne'
    calc
      b i * u i = (u i * (d i + c)) * u i := congrArg (· * u i) hi.symm
      _ = _ := by ring
  have hstrict : 0 < ∑ i, c * u i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
    have hu : u i ≠ 0 := div_ne_zero hi (hp i).ne'
    exact sum_pos' (fun j _ => mul_nonneg hc.le (sq_nonneg _))
      ⟨i, mem_univ i, mul_pos hc (sq_pos_of_ne_zero hu)⟩
  unfold precondition walk
  rw [dotProduct_add, scale_pair d c b (W *ᵥ _)]
  change 0 < b ⬝ᵥ u + u ⬝ᵥ W *ᵥ u
  linarith only [henergy, hstrict, signless hs hw hd u]

lemma walk_bound (hw : ∀ i j, 0 ≤ W i j) (hp : ∀ i, 0 < d i + c)
    {x y : Fin n → ℝ} (h : ∀ j, |x j| ≤ y j) (i : Fin n) :
    |walk W d c x i| ≤ walk W d c y i := by
  unfold walk scale Matrix.mulVec dotProduct
  rw [abs_div, abs_of_pos (hp i)]
  apply div_le_div_of_nonneg_right _ (hp i).le
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j _
  rw [abs_mul, abs_of_nonneg (hw i j)]
  exact mul_le_mul_of_nonneg_left (h j) (hw i j)

lemma walk_const (hd : ∀ i, ∑ j, W i j = d i) (c r : ℝ) (i : Fin n) :
    walk W d c (fun _ => r) i = d i / (d i + c) * r := by
  unfold walk scale Matrix.mulVec dotProduct
  rw [← sum_mul, hd]
  ring

end ShiftedWalk

open ShiftedWalk

theorem OMA.solution : type_of% @OMA.S_mo_143288.main := by
  intro n m S B D c Δ hc hΔ F W d hs hw hd hmax M T K θ
  have hdeg (i : Fin n) : 0 ≤ d i := by
    rw [← hd i]
    exact sum_nonneg fun j _ => hw i j
  have hp (i : Fin n) := add_pos_of_nonneg_of_pos (hdeg i) hc
  have hW (x : Fin n → ℝ) (i : Fin n) :
      (W *ᵥ x) i = (S *ᵥ (B *ᵥ (Sᵀ *ᵥ x))) i - F i i * x i := by
    change ((F - diagonal (fun j => F j j)) *ᵥ x) i = _
    rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal]
    unfold F
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have herror (x : Fin n → ℝ) : x - K (M x) = T (T x) := by
    have hscale : scale d c (M x) = x - T x := by
      funext i
      change M x i / (d i + c) = x i - (W *ᵥ x) i / (d i + c)
      rw [hW, eq_sub_iff_add_eq, ← add_div, div_eq_iff (hp i).ne']
      unfold M d
      ring
    have hsub : T (x - T x) = T x - T (T x) := by
      funext i
      simp only [T, walk, scale, Matrix.mulVec_sub, Pi.sub_apply, sub_div]
    change x - (scale d c (M x) + T (scale d c (M x))) = _
    rw [hscale, hsub]
    ext i
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  have hone : T (fun _ => 1) = (fun j => d j / (d j + c)) := by
    funext i
    exact (walk_const hd c 1 i).trans (mul_one _)
  have hbox (x : Fin n → ℝ) (hx : ∀ i, |x i| ≤ 1) (i : Fin n) :
      |x i - K (M x) i| ≤ θ i := by
    change |(x - K (M x)) i| ≤ _
    rw [herror]
    change |T (T x) i| ≤ T (fun j => d j / (d j + c)) i
    rw [← hone]
    exact walk_bound hw hp (walk_bound hw hp hx) i
  refine ⟨?_, symmetric hs d c, positive hs hw hd hc hp, herror, ?_, ?_, ?_⟩
  · intro b i u
    change u i + (W *ᵥ u) i / (d i + c) = _
    rw [hW]
  · intro i
    constructor
    · refine ⟨fun _ => 1, fun _ => (abs_one (α := ℝ)).le, ?_⟩
      have ht : 0 ≤ θ i :=
        (abs_nonneg _).trans (hbox (fun _ => 1) (fun _ => (abs_one (α := ℝ)).le) i)
      change θ i = |((fun _ : Fin n => (1 : ℝ)) - K (M (fun _ => 1))) i|
      rw [herror, hone]
      exact (abs_of_nonneg ht).symm
    · rintro e ⟨x, hx, rfl⟩
      exact hbox x hx i
  · intro i
    let r := Δ / (Δ + c)
    have hr : 0 ≤ r := div_nonneg hΔ (add_pos_of_nonneg_of_pos hΔ hc).le
    have hrat (j : Fin n) : d j / (d j + c) ≤ r := by
      apply (div_le_div_iff₀ (hp j) (add_pos_of_nonneg_of_pos hΔ hc)).mpr
      linarith only [mul_le_mul_of_nonneg_right (hmax j) hc.le]
    have hratio (j : Fin n) : |d j / (d j + c)| ≤ r := by
      rw [abs_of_nonneg (div_nonneg (hdeg j) (hp j).le)]
      exact hrat j
    calc
      θ i ≤ |θ i| := le_abs_self _
      _ ≤ walk W d c (fun _ => r) i := walk_bound hw hp hratio i
      _ = d i / (d i + c) * r := walk_const hd c r i
      _ ≤ r * r := mul_le_mul_of_nonneg_right (hrat i) hr
      _ = _ := (sq r).symm
  · have hpos := add_pos_of_nonneg_of_pos hΔ hc
    rw [sq_lt_one_iff_abs_lt_one, abs_of_nonneg (div_nonneg hΔ hpos.le)]
    exact (div_lt_one hpos).mpr (lt_add_of_pos_right _ hc)

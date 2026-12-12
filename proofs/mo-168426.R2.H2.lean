import OMAReductions.R_mo_168426_R2

-- Approximation by a constant on each consecutive interval.
-- Credit: @zggf-zggf
namespace TranslationCube.BlockApprox
open scoped BigOperators

private def idx (p B : ℕ) (x : ZMod p) := min (x.val / B) (p / B - 1)

/-- In the final block the remaining part of length less than B is attached
to the preceding block. When p < B there is only one block. -/
private theorem anchor_bounds {p B : ℕ} [NeZero p] (hB : 2 ≤ B) (x : ZMod p) :
    B * idx p B x ≤ x.val ∧ x.val - B * idx p B x < 2 * B := by
  have hpos : 0 < B := by omega
  have hx := ZMod.val_lt x
  have xv := Nat.mod_add_div x.val B
  have pv := Nat.mod_add_div p B
  have xm := Nat.mod_lt x.val hpos
  have pm := Nat.mod_lt p hpos
  have hle := Nat.mul_le_mul_left B (min_le_left (x.val / B) (p / B - 1))
  unfold idx
  constructor
  · omega
  · by_cases order : x.val / B ≤ p / B - 1
    · rw [min_eq_left order]
      omega
    · rw [min_eq_right (by omega)]
      by_cases small : p < B
      · rw [Nat.div_eq_of_lt small]
        simp only [Nat.zero_sub, Nat.mul_zero, Nat.sub_zero]
        omega
      · have dpos : 0 < p / B := Nat.div_pos (by omega) hpos
        have eq := congrArg (B * ·) (show p / B = (p / B - 1) + 1 by omega)
        rw [Nat.mul_add, Nat.mul_one] at eq
        omega

private theorem translated_sum {p : ℕ} [NeZero p] (h : ZMod p → ℝ) :
    (∑ x, h (x-1)) = ∑ x, h x := by
  apply Fintype.sum_bijective (fun x : ZMod p => x-1) _ _ _ (fun _ => rfl)
  constructor
  · intro x y he
    change x-1 = y-1 at he
    exact sub_left_inj.mp he
  · intro x
    exact ⟨x+1, add_sub_cancel_right x 1⟩

private def coeff : ℕ → ℝ
  | 0 => 0
  | j+1 => 2 * (1 + coeff j)

private theorem coeff_nonneg (j : ℕ) : 0 ≤ coeff j := by
  induction j with
  | zero => simp [coeff]
  | succ j h => rw [coeff]; linarith

private theorem shift_bound {p : ℕ} [NeZero p] (f : ZMod p → ℝ) (j : ℕ) :
    (∑ x, (f x-f (x-(j : ZMod p)))^2) ≤ coeff j * ∑ x, (f (x+1)-f x)^2 := by
  induction j with
  | zero => simp [coeff]
  | succ j ih =>
    have one : (∑ x, (f x-f (x-1))^2) = ∑ x, (f (x+1)-f x)^2 := by
      calc
        _ = ∑ x : ZMod p, (f ((x-1)+1)-f (x-1))^2 := by simp
        _ = _ := translated_sum (p := p) (fun x => (f (x+1)-f x)^2)
    have shifted := translated_sum (fun x => (f x-f (x-(j : ZMod p)))^2)
    calc
      _ ≤ ∑ x, 2*((f x-f (x-1))^2 + (f (x-1)-f ((x-1)-(j : ZMod p)))^2) := by
        apply Finset.sum_le_sum
        intro x _
        have step : x - ((j+1 : ℕ) : ZMod p) = (x-1)-(j : ZMod p) := by
          push_cast
          ring
        rw [step]
        nlinarith [sq_nonneg ((f x-f (x-1)) - (f (x-1)-f ((x-1)-(j : ZMod p))))]
      _ = 2*((∑ x, (f (x+1)-f x)^2) + (∑ x, (f x-f (x-(j : ZMod p)))^2)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, one, shifted]
      _ ≤ _ := by rw [coeff]; linarith only [ih]

private theorem center_decreases {p : ℕ} [NeZero p] (u : ZMod p → ℝ) (c : ℝ)
    (hc : (∑ x, u x) = (p : ℝ)*c) :
    (∑ x, (u x-c)^2) ≤ ∑ x, (u x)^2 := by
  calc
    _ = ∑ x, ((u x)^2 - (2*c)*u x + c^2) := by
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = (∑ x, (u x)^2) - (p : ℝ)*c^2 := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hc]
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      ring
    _ ≤ _ := sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

/-- The blockwise approximation estimate, including orders below the block
length. Its constants depend on the block length alone. -/
theorem block_approximation :
    ∀ B : ℕ, 2 ≤ B → ∃ D : ℝ, 0 < D ∧
      ∀ (p : ℕ) [Fact p.Prime], p % 3 = 2 →
      ∀ f : ZMod p → ℝ, (∑ x, f x) = 0 →
      ∃ g : ZMod p → ℝ, (∑ x, g x) = 0 ∧
        (∀ x y : ZMod p, min (x.val / B) (p / B - 1) =
          min (y.val / B) (p / B - 1) → g x = g y) ∧
        (∑ x, (f x-g x)^2) ≤ D*(∑ x, (f (x+1)-f x)^2) := by
  classical
  intro B hB
  let R := Finset.range (2*B)
  have pos : 0 ≤ ∑ j ∈ R, coeff j := Finset.sum_nonneg fun j _ => coeff_nonneg j
  refine ⟨1 + ∑ j ∈ R, coeff j, by linarith, ?_⟩
  intro p inst _ f hf
  let a (x : ZMod p) : ℕ := B * idx p B x
  let off (x : ZMod p) : ℕ := x.val - a x
  let v (x : ZMod p) : ℝ := f (a x : ZMod p)
  let u (x : ZMod p) : ℝ := f x - v x
  let c : ℝ := (∑ x, u x) / (p : ℝ)
  let g (x : ZMod p) : ℝ := v x + c
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hc : (∑ x, u x) = (p : ℝ)*c := by
    dsimp [c]
    field_simp
  have err (x : ZMod p) : x - (off x : ZMod p) = (a x : ZMod p) := by
    have hn : a x + off x = x.val := by
      have h : a x ≤ x.val := (anchor_bounds hB x).1
      unfold off
      omega
    have hz := congrArg (fun z : ℕ => (z : ZMod p)) hn
    simp only [Nat.cast_add, ZMod.natCast_zmod_val] at hz
    exact sub_eq_of_eq_add hz.symm
  have hu : (∑ x, u x) = (∑ x, f x) - ∑ x, v x := Finset.sum_sub_distrib f v
  have vbound : (∑ x, (u x)^2) ≤
      (∑ j ∈ R, coeff j) * ∑ x, (f (x+1)-f x)^2 := by
    calc
      _ ≤ ∑ x : ZMod p, ∑ j ∈ R, (f x - f (x-(j : ZMod p)))^2 := by
        apply Finset.sum_le_sum
        intro x _
        have hj : off x ∈ R := Finset.mem_range.mpr (anchor_bounds hB x).2
        have h := Finset.single_le_sum (f := fun j : ℕ => (f x - f (x-(j : ZMod p)))^2)
          (fun j _ => sq_nonneg _) hj
        simpa only [err, u, v] using h
      _ = ∑ j ∈ R, ∑ x : ZMod p, (f x - f (x-(j : ZMod p)))^2 := Finset.sum_comm
      _ ≤ ∑ j ∈ R, coeff j * ∑ x, (f (x+1)-f x)^2 :=
        Finset.sum_le_sum fun j _ => shift_bound f j
      _ = _ := by rw [Finset.sum_mul]
  refine ⟨g, ?_, ?_, ?_⟩
  · simp only [g, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul, ← hc]
    linarith only [hu,hf]
  · intro x y he
    change idx p B x = idx p B y at he
    simp only [g,v,a,he]
  · have eq (x : ZMod p) : f x - g x = u x - c := by dsimp [g,u]; ring
    simp only [eq]
    have energy : 0 ≤ ∑ x, (f (x+1)-f x)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h := center_decreases u c hc
    linarith only [h, vbound, energy]

end TranslationCube.BlockApprox

theorem OMA.solution : OMA.R_mo_168426_R2.H2 :=
  TranslationCube.BlockApprox.block_approximation

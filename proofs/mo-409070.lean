import OMAStatements.S_mo_409070

namespace MinorOrder34

abbrev Rect := Matrix (Fin 3) (Fin 4) ℝ

def minor (X : Rect) (u v : Fin 3) (i j : Fin 4) : ℝ :=
  X u i * X v j - X u j * X v i

def minor3 (X : Rect) (i j k : Fin 4) : ℝ :=
  X 0 i * minor X 1 2 j k - X 0 j * minor X 1 2 i k + X 0 k * minor X 1 2 i j

abbrev MinorKey := (Fin 3 × Fin 3) × (Fin 4 × Fin 4)

/-- The proposed increasing order of all eighteen absolute two-by-two minors. -/
def orderKeys : Fin 18 → MinorKey :=
  ![((0,1),(0,1)), ((0,1),(0,3)), ((0,1),(1,2)), ((0,1),(1,3)), ((0,1),(2,3)),
    ((0,2),(0,1)), ((0,2),(0,2)), ((0,2),(0,3)), ((0,2),(1,2)), ((0,2),(1,3)), ((0,2),(2,3)),
    ((1,2),(0,1)), ((1,2),(0,3)), ((1,2),(1,2)), ((1,2),(2,3)), ((1,2),(0,2)), ((1,2),(1,3)),
    ((0,1),(0,2))]

theorem every_key_ordered :
    ∀ k, (orderKeys k).1.1 < (orderKeys k).1.2 ∧ (orderKeys k).2.1 < (orderKeys k).2.2 := by
  decide

theorem keys_cover : ∀ (u v : Fin 3) (i j : Fin 4), u < v → i < j →
    ∃ k, orderKeys k = ((u,v),(i,j)) := by
  decide

theorem keys_injective : Function.Injective orderKeys := by
  intro i j
  exact (show ∀ i j : Fin 18, orderKeys i = orderKeys j → i=j by decide) i j

def orderValues (X : Rect) (k : Fin 18) : ℝ :=
  let e := orderKeys k
  minor X e.1.1 e.1.2 e.2.1 e.2.2

private theorem abs_mul_lt {a b c d : ℝ} (h₁ : |a| < |c|) (h₂ : |b| < |d|) :
    |a * b| < |c * d| := by
  rw [abs_mul, abs_mul]
  calc
    |a| * |b| ≤ |a| * |d| := mul_le_mul_of_nonneg_left h₂.le (abs_nonneg _)
    _ < |c| * |d| := mul_lt_mul_of_pos_right h₁ (lt_of_le_of_lt (abs_nonneg _) h₂)

private theorem dominant_sign {x y : ℝ} (h : |y| < |x|) : 0 < (x + y) * x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx] at h
    have hp : 0 < x := (abs_nonneg _).trans_lt h
    have hxy : 0 < x + y := by linarith only [neg_le_abs y, h]
    exact mul_pos hxy hp
  · rw [abs_of_neg hx] at h
    have hxy : x + y < 0 := by linarith only [le_abs_self y, h]
    exact mul_pos_of_neg_of_neg hxy hx

private theorem sum_product_pos {x y : ℝ} (hx : |x| < |x + y|) (hy : |y| < |x + y|) :
    0 < x * y := by
  have h₁ : 0 < x * (x + y) := by
    have h := dominant_sign (x := x+y) (y := -y) (by simpa [abs_neg] using hy)
    simpa using h
  have h₂ : 0 < y * (x + y) := by
    have h := dominant_sign (x := x+y) (y := -x) (by simpa [abs_neg] using hx)
    simpa [add_comm] using h
  by_contra! h
  have hprod : (x*(x+y))*(y*(x+y)) ≤ 0 := by
    rw [show (x*(x+y))*(y*(x+y)) = (x*y)*(x+y)^2 by ring]
    exact mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _)
  exact (not_lt_of_ge hprod) (mul_pos h₁ h₂)

/-- Some strict absolute order of the eighteen two-by-two minors of a
real three-by-four matrix cannot occur. -/
theorem obstruction (X : Rect) : ¬ StrictMono (fun k => |orderValues X k|) := by
  intro h
  let a := minor X 0 1
  let c := minor X 1 2
  let A := a 0 2
  let B := c 0 2
  have hBA : |B| < |A| := h (show (15 : Fin 18) < 17 by decide)
  have ha01 : |a 0 1| < |c 0 1| := h (show (0 : Fin 18) < 11 by decide)
  have ha12 : |a 1 2| < |c 1 2| := h (show (2 : Fin 18) < 13 by decide)
  have ha03 : |a 0 3| < |c 0 3| := h (show (1 : Fin 18) < 12 by decide)
  have ha23 : |a 2 3| < |c 2 3| := h (show (4 : Fin 18) < 14 by decide)
  have hc01 : |c 0 1| < |B| := h (show (11 : Fin 18) < 15 by decide)
  have hc03 : |c 0 3| < |B| := h (show (12 : Fin 18) < 15 by decide)
  have hc23 : |c 2 3| < |c 1 3| := h (show (14 : Fin 18) < 16 by decide)
  have hc12 : |c 1 2| < |c 1 3| := h (show (13 : Fin 18) < 16 by decide)
  have hPl : c 0 1*c 2 3+c 0 3*c 1 2 = B*c 1 3 := by
    dsimp [c,B,minor]
    ring
  have hc : 0 < (c 0 1*c 2 3)*(c 0 3*c 1 2) := by
    apply sum_product_pos <;> rw [hPl]
    · exact abs_mul_lt hc01 hc23
    · exact abs_mul_lt hc03 hc12
  let x := X 1 0
  let y := X 1 2
  let D := minor3 X 0 1 2
  let E := minor3 X 0 2 3
  have h₁ : x*D = -(A*c 0 1) + a 0 1*B := by
    dsimp [x,D,a,c,A,B,minor3,minor]
    ring
  have h₂ : y*D = A*c 1 2 + -(a 1 2*B) := by
    dsimp [y,D,a,c,A,B,minor3,minor]
    ring
  have h₃ : x*E = A*c 0 3 + -(a 0 3*B) := by
    dsimp [x,E,a,c,A,B,minor3,minor]
    ring
  have h₄ : y*E = A*c 2 3 + -(a 2 3*B) := by
    dsimp [y,E,a,c,A,B,minor3,minor]
    ring
  have hs₁ : 0 < (x*D)*(-(A*c 0 1)) := by
    rw [h₁]
    apply dominant_sign
    simpa only [abs_neg, mul_comm B, mul_comm A] using abs_mul_lt ha01 hBA
  have hs₂ : 0 < (y*D)*(A*c 1 2) := by
    rw [h₂]
    apply dominant_sign
    simpa only [abs_neg, mul_comm B, mul_comm A] using abs_mul_lt ha12 hBA
  have hs₃ : 0 < (x*E)*(A*c 0 3) := by
    rw [h₃]
    apply dominant_sign
    simpa only [abs_neg, mul_comm B, mul_comm A] using abs_mul_lt ha03 hBA
  have hs₄ : 0 < (y*E)*(A*c 2 3) := by
    rw [h₄]
    apply dominant_sign
    simpa only [abs_neg, mul_comm B, mul_comm A] using abs_mul_lt ha23 hBA
  have hpos := mul_pos (mul_pos hs₁ hs₂) (mul_pos hs₃ hs₄)
  have he :
      ((x*D)*(-(A*c 0 1)) * ((y*D)*(A*c 1 2))) *
        (((x*E)*(A*c 0 3)) * ((y*E)*(A*c 2 3))) =
      -((x*y*D*E)^2 * (A^4 * ((c 0 1*c 2 3)*(c 0 3*c 1 2)))) := by ring
  rw [he] at hpos
  have hn : 0 ≤ (x*y*D*E)^2 * (A^4 * ((c 0 1*c 2 3)*(c 0 3*c 1 2))) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity) hc.le)
  linarith only [hpos,hn]

end MinorOrder34

namespace MinorOrder34.OMAProof

open OMA.S_mo_409070

private abbrev Index := MinorIndex 3 4 2

private def keyOf (s : Index) : MinorKey :=
  ((s.1.1 0,s.1.1 1),(s.2.1 0,s.2.1 1))

private theorem keyOf_injective : Function.Injective keyOf := by
  intro a b h
  have h₁ := congrArg (fun k : MinorKey => k.1.1) h
  have h₂ := congrArg (fun k : MinorKey => k.1.2) h
  have h₃ := congrArg (fun k : MinorKey => k.2.1) h
  have h₄ := congrArg (fun k : MinorKey => k.2.2) h
  apply Prod.ext
  · apply Subtype.ext
    funext i
    fin_cases i
    · exact h₁
    · exact h₂
  · apply Subtype.ext
    funext i
    fin_cases i
    · exact h₃
    · exact h₄

private def orderedPair {n : ℕ} (a b : Fin n) (hab : a < b) :
    {f : Fin 2 → Fin n // StrictMono f} :=
  ⟨![a,b], by
    intro i j hij
    fin_cases i <;> fin_cases j
    · norm_num at hij
    · exact hab
    · norm_num at hij
    · norm_num at hij⟩

private def indexOf (k : Fin 18) : Index :=
  let e := orderKeys k
  let he := every_key_ordered k
  (orderedPair e.1.1 e.1.2 he.1, orderedPair e.2.1 e.2.2 he.2)

private theorem key_indexOf (k : Fin 18) : keyOf (indexOf k) = orderKeys k := rfl

private noncomputable def position (s : Index) : Fin 18 :=
  Classical.choose (keys_cover (s.1.1 0) (s.1.1 1) (s.2.1 0) (s.2.1 1)
    (s.1.2 (by decide)) (s.2.2 (by decide)))

private theorem orderKeys_position (s : Index) : orderKeys (position s) = keyOf s :=
  Classical.choose_spec (keys_cover (s.1.1 0) (s.1.1 1) (s.2.1 0) (s.2.1 1)
    (s.1.2 (by decide)) (s.2.2 (by decide)))

private theorem position_indexOf (k : Fin 18) : position (indexOf k) = k :=
  keys_injective ((orderKeys_position (indexOf k)).trans (key_indexOf k))

private noncomputable def rank (s : Index) : ℕ := (position s).val

private theorem rank_injective : Function.Injective rank := by
  intro a b h
  have hp : position a = position b := Fin.ext h
  apply keyOf_injective
  rw [← orderKeys_position a, ← orderKeys_position b, hp]

private theorem rank_indexOf (k : Fin 18) : rank (indexOf k) = k.val := by
  rw [rank, position_indexOf]

private theorem minorAbs_indexOf (X : Rect) (k : Fin 18) :
    minorAbs X (indexOf k) = |orderValues X k| := by
  rw [minorAbs, Matrix.det_fin_two]
  rfl

theorem disprove : ¬ (type_of% @OMA.S_mo_409070.main) := by
  intro h
  obtain ⟨X,hX⟩ := h 3 4 2 (by decide) (by decide) (by decide) rank rank_injective
  apply obstruction X
  intro i j hij
  have hr : rank (indexOf i) < rank (indexOf j) := by
    change i.val < j.val at hij
    simpa only [rank_indexOf] using hij
  simpa only [minorAbs_indexOf] using (hX (indexOf i) (indexOf j)).mp hr

end MinorOrder34.OMAProof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_409070.main) :=
  MinorOrder34.OMAProof.disprove

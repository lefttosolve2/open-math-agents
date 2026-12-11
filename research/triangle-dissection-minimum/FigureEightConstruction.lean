import OMAStatements.S_oeis_a290653

/-!
# The 15-tile perfect dissection

The coordinates below transcribe the first drawing in Figure 8 of Drápal and
Hämäläinen, *An enumeration of equilateral triangle dissections* (arXiv:0910.5199).
A signed side records both the integer length and orientation in a triangular
lattice basis. The horizontal sections of the pieces prove coverage, and the
ranges of three linear coordinates certify disjoint interiors and perfectness.
-/

open OMA.S_oeis_a290653

namespace Fig8

noncomputable section

def Pt (u v : ℝ) : Plane := !₂[u + v / 2, Real.sqrt 3 * v / 2]

def V (p : Plane) : ℝ := 2 * p 1 / Real.sqrt 3

def U (p : Plane) : ℝ := p 0 - V p / 2

def reg (a b d : ℝ) : Set Plane :=
  {p | if 0 ≤ d then a ≤ U p ∧ b ≤ V p ∧ U p + V p ≤ a + b + d
    else U p ≤ a ∧ V p ≤ b ∧ a + b + d ≤ U p + V p}

@[simp] theorem V_Pt (u v : ℝ) : V (Pt u v) = v := by
  change 2 * (Real.sqrt 3 * v / 2) / Real.sqrt 3 = v
  field_simp

@[simp] theorem U_Pt (u v : ℝ) : U (Pt u v) = u := by
  simp only [U, V_Pt]
  change u + v / 2 - v / 2 = u
  ring

@[simp] theorem Pt_U_V (p : Plane) : Pt (U p) (V p) = p := by
  ext i
  fin_cases i
  · change p 0 - V p / 2 + V p / 2 = p 0
    ring
  · change Real.sqrt 3 * (2 * p 1 / Real.sqrt 3) / 2 = p 1
    field_simp

@[simp] theorem V_add (p q : Plane) : V (p + q) = V p + V q := by
  simp [V, PiLp.add_apply]
  ring

@[simp] theorem U_add (p q : Plane) : U (p + q) = U p + U q := by
  simp [U, PiLp.add_apply]
  ring

@[simp] theorem V_smul (c : ℝ) (p : Plane) : V (c • p) = c * V p := by
  simp [V, PiLp.smul_apply]
  ring

@[simp] theorem U_smul (c : ℝ) (p : Plane) : U (c • p) = c * U p := by
  simp [U, PiLp.smul_apply]
  ring

theorem eq_of_U_V {p q : Plane} (hu : U p = U q) (hv : V p = V q) : p = q := by
  rw [← Pt_U_V p, hu, hv, Pt_U_V]

end
end Fig8

open OMA.S_oeis_a290653
namespace Fig8
noncomputable section

private theorem combine_lower {s t x y l : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) (hx : l ≤ x) (hy : l ≤ y) : l ≤ s*x+t*y := by
  calc
    l = s*l+t*l := by linear_combination -l*hst
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx hs) (mul_le_mul_of_nonneg_left hy ht)

private theorem combine_upper {s t x y l : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) (hx : x ≤ l) (hy : y ≤ l) : s*x+t*y ≤ l := by
  calc
    _ ≤ s*l+t*l := add_le_add (mul_le_mul_of_nonneg_left hx hs) (mul_le_mul_of_nonneg_left hy ht)
    _ = l := by linear_combination l*hst

theorem convex_reg (a b d : ℝ) : Convex ℝ (reg a b d) := by
  intro x hx y hy s t hs ht hst
  by_cases hd : 0 ≤ d
  · simp [reg, hd] at hx hy ⊢
    refine ⟨combine_lower hs ht hst hx.1 hy.1, combine_lower hs ht hst hx.2.1 hy.2.1, ?_⟩
    linarith [combine_upper hs ht hst hx.2.2 hy.2.2]
  · simp [reg, hd] at hx hy ⊢
    refine ⟨combine_upper hs ht hst hx.1 hy.1, combine_upper hs ht hst hx.2.1 hy.2.1, ?_⟩
    linarith [combine_lower hs ht hst hx.2.2 hy.2.2]

private theorem dist_Pt_sq (a b c d : ℝ) :
    dist (Pt a b) (Pt c d) ^ 2 = (a-c)^2+(a-c)*(b-d)+(b-d)^2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]
  change (a+b/2-(c+d/2))^2 + (Real.sqrt 3*b/2-Real.sqrt 3*d/2)^2 = _
  linear_combination ((b-d)^2/4) * Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)

private theorem dist_eq_abs {p q : Plane} {d : ℝ} (h : dist p q ^2 = d^2) :
    dist p q = |d| := by
  nlinarith [dist_nonneg (x:=p) (y:=q), abs_nonneg d, sq_abs d]

private theorem reg_eq_hull (a b d : ℝ) (hd : d ≠ 0) :
    reg a b d = convexHull ℝ {Pt a b, Pt (a+d) b, Pt a (b+d)} := by
  apply Set.Subset.antisymm
  · intro p hp
    let s := (U p-a)/d
    let t := (V p-b)/d
    have hs : 0 ≤ s ∧ 0 ≤ t ∧ s+t ≤ 1 := by
      by_cases h : 0 ≤ d
      · have hpos : 0 < d := lt_of_le_of_ne h (Ne.symm hd)
        simp [reg, h] at hp
        dsimp [s,t]
        rw [← add_div, div_le_iff₀ hpos]
        exact ⟨div_nonneg (by linarith [hp.1]) h, div_nonneg (by linarith [hp.2.1]) h,
          by linarith [hp.2.2]⟩
      · have hneg : d < 0 := lt_of_not_ge h
        simp [reg, h] at hp
        dsimp [s,t]
        rw [← add_div, div_le_iff_of_neg hneg]
        exact ⟨div_nonneg_of_nonpos (by linarith [hp.1]) hneg.le,
          div_nonneg_of_nonpos (by linarith [hp.2.1]) hneg.le,
          by linarith [hp.2.2]⟩
    apply mem_convexHull_of_exists_fintype ![1-s-t,s,t] ![Pt a b,Pt (a+d) b,Pt a (b+d)]
    · intro i
      fin_cases i <;> simp <;> linarith [hs.1, hs.2.1, hs.2.2]
    · simp [Fin.sum_univ_succ]
    · intro i
      fin_cases i <;> simp
    · simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.sum_univ_zero,
        add_zero]
      apply eq_of_U_V <;> simp [s,t] <;> field_simp <;> ring
  · apply convexHull_min _ (convex_reg a b d)
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    by_cases h : 0 ≤ d <;> rcases hp with rfl|rfl|rfl <;> simp [reg,h] <;> (try constructor) <;> linarith

theorem equilateral (a b d : ℝ) (hd : d ≠ 0) :
    IsEquilateralTriangle |d| (reg a b d) := by
  refine ⟨abs_pos.mpr hd,Pt a b,Pt (a+d) b,Pt a (b+d),?_,?_,?_,reg_eq_hull a b d hd⟩ <;>
    apply dist_eq_abs <;> rw [dist_Pt_sq] <;> ring

end
end Fig8

open Set OMA.S_oeis_a290653

namespace Fig8

private structure Bounds (s : Set Plane) (f : Plane → ℝ) (l h : ℝ) : Prop where
  bounded : ∀ p ∈ s, l ≤ f p ∧ f p ≤ h
  low : ∃ p ∈ s, f p = l
  high : ∃ p ∈ s, f p = h

private theorem vertices_mem (a b d : ℝ) :
    Pt a b ∈ reg a b d ∧ Pt (a+d) b ∈ reg a b d ∧ Pt a (b+d) ∈ reg a b d := by
  by_cases hd : 0 ≤ d <;> simp only [reg, Set.mem_ofPred_eq, hd, ↓reduceIte, U_Pt, V_Pt]
  all_goals repeat' apply And.intro
  all_goals linarith

private theorem axes_bounds (a b d : ℝ) :
    Bounds (reg a b d) U (a + min 0 d) (a + max 0 d) ∧
    Bounds (reg a b d) V (b + min 0 d) (b + max 0 d) ∧
    Bounds (reg a b d) (fun p => U p + V p) (a+b + min 0 d) (a+b + max 0 d) := by
  obtain ⟨hp, hq, hr⟩ := vertices_mem a b d
  by_cases hd : 0 ≤ d
  · simp only [min_eq_left hd, max_eq_right hd, add_zero]
    refine ⟨⟨?_, ⟨_, hp, by simp⟩, ⟨_, hq, by simp⟩⟩,
      ⟨?_, ⟨_, hp, by simp⟩, ⟨_, hr, by simp⟩⟩,
      ⟨?_, ⟨_, hp, by simp⟩, ⟨_, hq, by simp; ring⟩⟩⟩ <;>
      intro p hx <;> simp only [reg, Set.mem_ofPred_eq, if_pos hd] at hx <;>
      obtain ⟨h₁, h₂, h₃⟩ := hx <;> constructor <;> linarith
  · have hn := le_of_not_ge hd
    simp only [min_eq_right hn, max_eq_left hn, add_zero]
    refine ⟨⟨?_, ⟨_, hq, by simp⟩, ⟨_, hp, by simp⟩⟩,
      ⟨?_, ⟨_, hr, by simp⟩, ⟨_, hp, by simp⟩⟩,
      ⟨?_, ⟨_, hq, by simp; ring⟩, ⟨_, hp, by simp⟩⟩⟩ <;>
      intro p hx <;> simp only [reg, Set.mem_ofPred_eq, if_neg hd] at hx <;>
      obtain ⟨h₁, h₂, h₃⟩ := hx <;> constructor <;> linarith

private theorem disjoint_of_bounds {s t : Set Plane} {f : Plane → ℝ} {l h l' h' : ℝ}
    (hf : IsOpenMap f) (hs : Bounds s f l h) (ht : Bounds t f l' h') (hle : h ≤ l') :
    Disjoint (interior s) (interior t) := by
  refine Set.disjoint_left.mpr ?_
  intro p hps hpt
  have hsub : s ⊆ f ⁻¹' Iic h := fun x hx => (hs.bounded x hx).2
  have hi := hf.interior_preimage_subset_preimage_interior (interior_mono hsub hps)
  rw [interior_Iic] at hi
  exact (lt_of_lt_of_le (show f p < h from hi) hle).not_ge
    (ht.bounded p (interior_subset hpt)).1

private theorem open_axis (f : Plane → ℝ)
    (ha : ∀ x y, f (x + y) = f x + f y)
    (hm : ∀ (t : ℝ) x, f (t • x) = t * f x)
    (hs : Function.Surjective f) : IsOpenMap f := by
  let F : Plane →ₗ[ℝ] ℝ := { toFun := f, map_add' := ha, map_smul' := hm }
  exact F.isOpenMap_of_finiteDimensional hs

private theorem axis_open_maps : IsOpenMap U ∧ IsOpenMap V ∧
    IsOpenMap (fun p => U p + V p) := by
  refine ⟨open_axis _ (by simp) (by simp) (fun x => ⟨Pt x 0, by simp⟩),
    open_axis _ (by simp) (by simp) (fun y => ⟨Pt 0 y, by simp⟩),
    open_axis _ (by intros; simp; ring) (by intros; simp; ring)
      (fun x => ⟨Pt x 0, by simp⟩)⟩

/-- A separating line may be perpendicular to any of the three oblique coordinate gradients. -/
theorem reg_separated {a b d a' b' d' : ℝ}
    (h : a + max 0 d ≤ a' + min 0 d' ∨ a' + max 0 d' ≤ a + min 0 d ∨
         b + max 0 d ≤ b' + min 0 d' ∨ b' + max 0 d' ≤ b + min 0 d ∨
         a+b + max 0 d ≤ a'+b' + min 0 d' ∨ a'+b' + max 0 d' ≤ a+b + min 0 d) :
    Disjoint (interior (reg a b d)) (interior (reg a' b' d')) := by
  obtain ⟨ou, ov, ow⟩ := axis_open_maps
  obtain ⟨xu, xv, xw⟩ := axes_bounds a b d
  obtain ⟨yu, yv, yw⟩ := axes_bounds a' b' d'
  rcases h with h | h | h | h | h | h
  · exact disjoint_of_bounds ou xu yu h
  · exact (disjoint_of_bounds ou yu xu h).symm
  · exact disjoint_of_bounds ov xv yv h
  · exact (disjoint_of_bounds ov yv xv h).symm
  · exact disjoint_of_bounds ow xw yw h
  · exact (disjoint_of_bounds ow yw xw h).symm

private theorem translate_bounds {s t : Set Plane} {f : Plane → ℝ} {l h l' h' : ℝ}
    (v : Plane) (hadd : ∀ x, f (x+v) = f x + f v)
    (hs : Bounds s f l h) (ht : Bounds t f l' h') (he : t = (fun x => x+v) '' s) :
    l' = l + f v ∧ h' = h + f v := by
  have move (p : Plane) (hp : p ∈ s) : p+v ∈ t := he ▸ ⟨p, hp, rfl⟩
  obtain ⟨p, hp, hpl⟩ := hs.low
  obtain ⟨q, hq, hqh⟩ := hs.high
  obtain ⟨r, hr, hrl⟩ := ht.low
  obtain ⟨z, hz, hzh⟩ := ht.high
  rw [he] at hr hz
  obtain ⟨r,hr,rfl⟩ := hr
  obtain ⟨z,hz,rfl⟩ := hz
  have hl := (ht.bounded _ (move p hp)).1
  have hh := (ht.bounded _ (move q hq)).2
  have hrl' := (hs.bounded r hr).1
  have hzh' := (hs.bounded z hz).2
  rw [hadd] at hl hh hrl hzh
  constructor <;> linarith

/-- The three coordinate ranges determine the signed side under translation. -/
theorem reg_translate_signed_eq {a b d a' b' d' : ℝ} (v : Plane)
    (he : reg a' b' d' = (fun x => x+v) '' reg a b d) : d = d' := by
  obtain ⟨xu, xv, xw⟩ := axes_bounds a b d
  obtain ⟨yu, yv, yw⟩ := axes_bounds a' b' d'
  obtain ⟨lu, hu⟩ := translate_bounds v (by simp) xu yu he
  obtain ⟨lv, hv⟩ := translate_bounds v (by simp) xv yv he
  obtain ⟨lw, hw⟩ := translate_bounds v (by intros; simp; ring) xw yw he
  change a'+b'+ min 0 d' = a+b+ min 0 d + (U v + V v) at lw
  change a'+b'+ max 0 d' = a+b+ max 0 d + (U v + V v) at hw
  have e (t : ℝ) : min 0 t + max 0 t = t := by
    rcases le_total 0 t with ht | ht <;> simp [ht]
  linarith [e d, e d']

theorem reg_no_translate {a b d a' b' d' : ℝ} (h : d ≠ d') (v : Plane) :
    reg a' b' d' ≠ (fun x => x+v) '' reg a b d :=
  fun he => h (reg_translate_signed_eq v he)

end Fig8

namespace Fig8

structure Tile where
  a : ℤ
  b : ℤ
  d : ℤ
  deriving DecidableEq

def catalogue : Fin 15 → Tile :=
  ![⟨10, 20, 2⟩,
    ⟨12, 27, -7⟩,
    ⟨0, 19, 8⟩,
    ⟨5, 27, -5⟩,
    ⟨8, 22, -3⟩,
    ⟨8, 19, -8⟩,
    ⟨0, 0, 19⟩,
    ⟨10, 22, -2⟩,
    ⟨8, 11, 11⟩,
    ⟨19, 20, -9⟩,
    ⟨0, 27, 12⟩,
    ⟨12, 20, 7⟩,
    ⟨5, 22, 5⟩,
    ⟨19, 0, 20⟩,
    ⟨19, 11, -11⟩]

def inside (t : Tile) (x y : ℝ) : Prop :=
  if 0 ≤ t.d then (t.a : ℝ) ≤ x ∧ (t.b : ℝ) ≤ y ∧ x + y ≤ t.a + t.b + t.d
  else x ≤ (t.a : ℝ) ∧ y ≤ (t.b : ℝ) ∧ (t.a : ℝ) + t.b + t.d ≤ x + y

theorem signed_unique : Function.Injective (fun i => (catalogue i).d) := by
  intro i j
  revert i j
  decide

theorem signed_nonzero : ∀ i, (catalogue i).d ≠ 0 := by decide

theorem tile_subset (i : Fin 15) (x y : ℝ) (h : inside (catalogue i) x y) :
    0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 39 := by
  fin_cases i
  · change inside ⟨10,20,2⟩ x y at h
    norm_num [inside] at h
    rcases h with ⟨h₁, h₂, h₃⟩
    repeat' apply And.intro
    all_goals linarith
  · change inside ⟨12,27,-7⟩ x y at h
    norm_num [inside] at h
    rcases h with ⟨h₁, h₂, h₃⟩
    repeat' apply And.intro
    all_goals linarith
  · change inside ⟨0,19,8⟩ x y at h
    norm_num [inside] at h
    rcases h with ⟨h₁, h₂, h₃⟩
    repeat' apply And.intro
    all_goals linarith
  · change inside ⟨5,27,-5⟩ x y at h
    norm_num [inside] at h
    rcases h with ⟨h₁, h₂, h₃⟩
    repeat' apply And.intro
    all_goals linarith
  · change inside ⟨8,22,-3⟩ x y at h
    norm_num [inside] at h
    rcases h with ⟨h₁, h₂, h₃⟩
    repeat' apply And.intro
    all_goals linarith
  · change inside ⟨8,19,-8⟩ x y at h
    norm_num [inside] at h
    rcases h with ⟨h₁, h₂, h₃⟩
    repeat' apply And.intro
    all_goals linarith
  · change inside ⟨0,0,19⟩ x y at h
    norm_num [inside] at h
    rcases h with ⟨h₁, h₂, h₃⟩
    repeat' apply And.intro
    all_goals linarith
  · change inside ⟨10,22,-2⟩ x y at h
    norm_num [inside] at h
    rcases h with ⟨h₁, h₂, h₃⟩
    repeat' apply And.intro
    all_goals linarith
  · change inside ⟨8,11,11⟩ x y at h
    norm_num [inside] at h
    rcases h with ⟨h₁, h₂, h₃⟩
    repeat' apply And.intro
    all_goals linarith
  · change inside ⟨19,20,-9⟩ x y at h
    norm_num [inside] at h
    rcases h with ⟨h₁, h₂, h₃⟩
    repeat' apply And.intro
    all_goals linarith
  · change inside ⟨0,27,12⟩ x y at h
    norm_num [inside] at h
    rcases h with ⟨h₁, h₂, h₃⟩
    repeat' apply And.intro
    all_goals linarith
  · change inside ⟨12,20,7⟩ x y at h
    norm_num [inside] at h
    rcases h with ⟨h₁, h₂, h₃⟩
    repeat' apply And.intro
    all_goals linarith
  · change inside ⟨5,22,5⟩ x y at h
    norm_num [inside] at h
    rcases h with ⟨h₁, h₂, h₃⟩
    repeat' apply And.intro
    all_goals linarith
  · change inside ⟨19,0,20⟩ x y at h
    norm_num [inside] at h
    rcases h with ⟨h₁, h₂, h₃⟩
    repeat' apply And.intro
    all_goals linarith
  · change inside ⟨19,11,-11⟩ x y at h
    norm_num [inside] at h
    rcases h with ⟨h₁, h₂, h₃⟩
    repeat' apply And.intro
    all_goals linarith

theorem cover (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x + y ≤ 39) :
    ∃ i : Fin 15, inside (catalogue i) x y := by
  by_cases hY0 : y ≤ 11
  · by_cases hX0 : x + y ≤ 19
    · refine ⟨6, ?_⟩
      change inside ⟨0,0,19⟩ x y
      norm_num [inside]
      (repeat' apply And.intro) <;> linarith
    by_cases hX1 : x ≤ 19
    · refine ⟨14, ?_⟩
      change inside ⟨19,11,-11⟩ x y
      norm_num [inside]
      (repeat' apply And.intro) <;> linarith
    refine ⟨13, ?_⟩
    change inside ⟨19,0,20⟩ x y
    norm_num [inside]
    (repeat' apply And.intro) <;> linarith
  by_cases hY1 : y ≤ 19
  · by_cases hX0 : x + y ≤ 19
    · refine ⟨6, ?_⟩
      change inside ⟨0,0,19⟩ x y
      norm_num [inside]
      (repeat' apply And.intro) <;> linarith
    by_cases hX1 : x ≤ 8
    · refine ⟨5, ?_⟩
      change inside ⟨8,19,-8⟩ x y
      norm_num [inside]
      (repeat' apply And.intro) <;> linarith
    by_cases hX2 : x + y ≤ 30
    · refine ⟨8, ?_⟩
      change inside ⟨8,11,11⟩ x y
      norm_num [inside]
      (repeat' apply And.intro) <;> linarith
    by_cases hX3 : x ≤ 19
    · refine ⟨9, ?_⟩
      change inside ⟨19,20,-9⟩ x y
      norm_num [inside]
      (repeat' apply And.intro) <;> linarith
    refine ⟨13, ?_⟩
    change inside ⟨19,0,20⟩ x y
    norm_num [inside]
    (repeat' apply And.intro) <;> linarith
  by_cases hY2 : y ≤ 20
  · by_cases hX0 : x + y ≤ 27
    · refine ⟨2, ?_⟩
      change inside ⟨0,19,8⟩ x y
      norm_num [inside]
      (repeat' apply And.intro) <;> linarith
    by_cases hX1 : x ≤ 8
    · refine ⟨4, ?_⟩
      change inside ⟨8,22,-3⟩ x y
      norm_num [inside]
      (repeat' apply And.intro) <;> linarith
    by_cases hX2 : x + y ≤ 30
    · refine ⟨8, ?_⟩
      change inside ⟨8,11,11⟩ x y
      norm_num [inside]
      (repeat' apply And.intro) <;> linarith
    by_cases hX3 : x ≤ 19
    · refine ⟨9, ?_⟩
      change inside ⟨19,20,-9⟩ x y
      norm_num [inside]
      (repeat' apply And.intro) <;> linarith
    refine ⟨13, ?_⟩
    change inside ⟨19,0,20⟩ x y
    norm_num [inside]
    (repeat' apply And.intro) <;> linarith
  by_cases hY3 : y ≤ 22
  · by_cases hX0 : x + y ≤ 27
    · refine ⟨2, ?_⟩
      change inside ⟨0,19,8⟩ x y
      norm_num [inside]
      (repeat' apply And.intro) <;> linarith
    by_cases hX1 : x ≤ 8
    · refine ⟨4, ?_⟩
      change inside ⟨8,22,-3⟩ x y
      norm_num [inside]
      (repeat' apply And.intro) <;> linarith
    by_cases hX2 : x + y ≤ 30
    · refine ⟨8, ?_⟩
      change inside ⟨8,11,11⟩ x y
      norm_num [inside]
      (repeat' apply And.intro) <;> linarith
    by_cases hX3 : x ≤ 10
    · refine ⟨7, ?_⟩
      change inside ⟨10,22,-2⟩ x y
      norm_num [inside]
      (repeat' apply And.intro) <;> linarith
    by_cases hX4 : x + y ≤ 32
    · refine ⟨0, ?_⟩
      change inside ⟨10,20,2⟩ x y
      norm_num [inside]
      (repeat' apply And.intro) <;> linarith
    by_cases hX5 : x ≤ 12
    · refine ⟨1, ?_⟩
      change inside ⟨12,27,-7⟩ x y
      norm_num [inside]
      (repeat' apply And.intro) <;> linarith
    refine ⟨11, ?_⟩
    change inside ⟨12,20,7⟩ x y
    norm_num [inside]
    (repeat' apply And.intro) <;> linarith
  by_cases hY4 : y ≤ 27
  · by_cases hX0 : x + y ≤ 27
    · refine ⟨2, ?_⟩
      change inside ⟨0,19,8⟩ x y
      norm_num [inside]
      (repeat' apply And.intro) <;> linarith
    by_cases hX1 : x ≤ 5
    · refine ⟨3, ?_⟩
      change inside ⟨5,27,-5⟩ x y
      norm_num [inside]
      (repeat' apply And.intro) <;> linarith
    by_cases hX2 : x + y ≤ 32
    · refine ⟨12, ?_⟩
      change inside ⟨5,22,5⟩ x y
      norm_num [inside]
      (repeat' apply And.intro) <;> linarith
    by_cases hX3 : x ≤ 12
    · refine ⟨1, ?_⟩
      change inside ⟨12,27,-7⟩ x y
      norm_num [inside]
      (repeat' apply And.intro) <;> linarith
    refine ⟨11, ?_⟩
    change inside ⟨12,20,7⟩ x y
    norm_num [inside]
    (repeat' apply And.intro) <;> linarith
  refine ⟨10, ?_⟩
  change inside ⟨0,27,12⟩ x y
  norm_num [inside]
  (repeat' apply And.intro) <;> linarith
end Fig8

namespace Fig8

private def separated (x y : Tile) : Prop :=
  x.a + max 0 x.d ≤ y.a + min 0 y.d ∨ y.a + max 0 y.d ≤ x.a + min 0 x.d ∨
  x.b + max 0 x.d ≤ y.b + min 0 y.d ∨ y.b + max 0 y.d ≤ x.b + min 0 x.d ∨
  x.a + x.b + max 0 x.d ≤ y.a + y.b + min 0 y.d ∨
  y.a + y.b + max 0 y.d ≤ x.a + x.b + min 0 x.d

private instance (x y : Tile) : Decidable (separated x y) := by
  unfold separated
  infer_instance

private theorem all_separated : ∀ i j : Fin 15, i ≠ j → separated (catalogue i) (catalogue j) := by
  decide

theorem catalogue_disjoint (i j : Fin 15) (h : i ≠ j) :
    Disjoint (interior (reg (catalogue i).a (catalogue i).b (catalogue i).d))
      (interior (reg (catalogue j).a (catalogue j).b (catalogue j).d)) := by
  apply reg_separated
  have hsep := all_separated i j h
  unfold separated at hsep
  exact_mod_cast hsep

end Fig8

open OMA.S_oeis_a290653
namespace Fig8

private theorem region_mem (t : Tile) (p : Plane) :
    p ∈ reg t.a t.b t.d ↔ inside t (U p) (V p) := by
  simp [reg, inside]

theorem fifteen : HasPerfectDissection 15 := by
  refine ⟨39, reg 0 0 39, fun i => (catalogue i).d.natAbs,
    fun i => reg (catalogue i).a (catalogue i).b (catalogue i).d, ?_, ?_, ?_,
    catalogue_disjoint, ?_⟩
  · simpa using equilateral 0 0 39 (by norm_num)
  · intro i
    have hd : ((catalogue i).d : ℝ) ≠ 0 := by exact_mod_cast signed_nonzero i
    simpa using equilateral (catalogue i).a (catalogue i).b (catalogue i).d hd
  · ext p
    simp only [Set.mem_iUnion, region_mem]
    have outer : p ∈ reg 0 0 39 ↔ 0 ≤ U p ∧ 0 ≤ V p ∧ U p + V p ≤ 39 := by norm_num [reg]
    rw [outer]
    exact ⟨fun ⟨i, hi⟩ => tile_subset i _ _ hi, fun ⟨hx, hy, hs⟩ => cover _ _ hx hy hs⟩
  · intro i j hij v
    apply reg_no_translate _ v
    exact_mod_cast (fun h => hij (signed_unique h) : (catalogue i).d ≠ (catalogue j).d)

end Fig8

import OMAStatements.S_oeis_a046160
import Mathlib

-- Problem: A046160: Bends of spheres in Soddy's bowl of integers which are tangent to the unit sphere and a single 2-sphere.
-- Upstream: formal-conjectures statements/oeis-a046160.lean:0 (declaration OMA.S_oeis_a046160.main)
-- Credit: @Heroic297 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace SoddyBowlA046160

open OMA.S_oeis_a046160

/-! ### Part 1: Forward direction (gap descent and mod-3 invariants) -/

private theorem five_cases (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 :=
  (by decide : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) i

private def gap (j : Fin 5) : Column := fun i => if i = j then -1 else 1

private def colSum (c : Column) : ℤ := c 0 + c 1 + c 2 + c 3 + c 4

private def pair (a b : Column) : ℤ :=
  3 * (a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 + a 4 * b 4) - colSum a * colSum b

private theorem pair_reflect (a b : Column) (j : Fin 5) :
    pair (reflect a j) (reflect b j) = pair a b := by
  rcases five_cases j with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [pair, colSum, reflect, Function.update_apply, Fin.ext_iff] <;> ring

private theorem pair_after (a b : Column) (w : List (Fin 5)) :
    pair (columnAfter a w) (columnAfter b w) = pair a b := by
  induction w with
  | nil => rfl
  | cons j w ih => simpa only [columnAfter, pair_reflect] using ih

private theorem pair_gap (c : Column) (j : Fin 5) : pair (gap j) c = -6 * c j := by
  rcases five_cases j with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [pair, colSum, gap, Fin.ext_iff] <;> ring

private theorem fixed_gap_preserves_label (w : List (Fin 5)) (j : Fin 5) (c : Column)
    (h : columnAfter (gap j) w = gap j) : columnAfter c w j = c j := by
  have hp := pair_after (gap j) c w
  rw [h, pair_gap, pair_gap] at hp
  omega

private theorem column_linear (a b : Column) (p q : ℤ) (w : List (Fin 5)) :
    columnAfter (fun i => p * a i + q * b i) w =
      fun i => p * columnAfter a w i + q * columnAfter b w i := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    rw [columnAfter, ih, columnAfter, columnAfter]
    funext i
    simp only [reflect, Function.update_apply]
    split <;> ring

private def inverseBends : Column := fun i => if i = 0 ∨ i = 3 ∨ i = 4 then 1 else 0

private theorem outer_gap (w : List (Fin 5)) (i : Fin 5) :
    2 * columnAfter (gap 0) w i = columnAfter bends w i - columnAfter inverseBends w i := by
  have h₁ : (fun j => 2 * gap 0 j + 0 * gap 0 j) =
      fun j => 1 * bends j + (-1) * inverseBends j := by
    funext j
    rcases five_cases j with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [gap, bends, inverseBends, Fin.ext_iff]
  have hh := congrFun (congrArg (fun a => columnAfter a w) h₁) i
  simp only [column_linear] at hh
  simpa only [one_mul, zero_mul, add_zero, neg_one_mul, sub_eq_add_neg] using hh

private theorem north_gap (w : List (Fin 5)) (i : Fin 5) :
    columnAfter (gap 2) w i = columnAfter inverseBends w i + columnAfter weightedHeights w i := by
  have h₁ : gap 2 = fun j => 1 * inverseBends j + 1 * weightedHeights j := by
    funext j
    rcases five_cases j with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [gap, inverseBends, weightedHeights, Fin.ext_iff]
  have hh := congrFun (congrArg (fun a => columnAfter a w) h₁) i
  simp only [column_linear] at hh
  simpa only [one_mul] using hh

private theorem south_gap (w : List (Fin 5)) (i : Fin 5) :
    columnAfter (gap 1) w i = columnAfter inverseBends w i - columnAfter weightedHeights w i := by
  have h₁ : gap 1 = fun j => 1 * inverseBends j + (-1) * weightedHeights j := by
    funext j
    rcases five_cases j with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [gap, inverseBends, weightedHeights, Fin.ext_iff]
  have hh := congrFun (congrArg (fun a => columnAfter a w) h₁) i
  simp only [column_linear] at hh
  simpa only [one_mul, neg_one_mul, sub_eq_add_neg] using hh

private def GapOrbit : Prop := ∀ (w : List (Fin 5)) (j : Fin 5),
  columnAfter (gap j) w = gap j ∨ ∀ i, 0 < columnAfter (gap j) w i

private theorem gap_positive_of_changed_bend (h : GapOrbit) {w : List (Fin 5)} {j i : Fin 5}
    (hb : columnAfter bends w i ≠ bends j) : 0 < columnAfter (gap j) w i := by
  rcases h w j with fixed | positive
  · by_cases hij : i = j
    · subst i
      exact (hb (fixed_gap_preserves_label w j bends fixed)).elim
    · simp [fixed, gap, hij]
  · exact positive i

private theorem reflect_at (c : Column) (i : Fin 5) :
    reflect c i i = colSum c - 2 * c i := by simp [reflect, colSum]

private theorem reflect_off (c : Column) {i j : Fin 5} (h : j ≠ i) :
    reflect c i j = c j := by simp [reflect, h]

private theorem colSum_reflect (c : Column) (i : Fin 5) :
    colSum (reflect c i) = 2 * colSum c - 3 * c i := by
  rcases five_cases i with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [colSum, reflect, Function.update_apply, Fin.ext_iff] <;> ring

private theorem reflect_twice (c : Column) (i : Fin 5) :
    reflect (reflect c i) i = c := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [reflect_at, colSum_reflect]
    ring
  · simp only [reflect_off _ h]

private theorem reflect_braid (c : Column) {i j : Fin 5} (hij : i ≠ j) :
    reflect (reflect (reflect c i) j) i = reflect (reflect (reflect c j) i) j := by
  funext k
  by_cases hki : k = i
  · subst k
    simp only [reflect_at, reflect_off _ hij, reflect_off _ hij.symm, colSum_reflect]
    ring
  by_cases hkj : k = j
  · subst k
    simp only [reflect_at, reflect_off _ hij, reflect_off _ hij.symm, colSum_reflect]
    ring
  · simp only [reflect_off _ hki, reflect_off _ hkj]

private def Down (a b : Column) : Prop := ∃ i, b = reflect a i ∧ colSum b < colSum a

private theorem down_if (c : Column) (i : Fin 5) (h : colSum c < 3 * c i) :
    Down c (reflect c i) :=
  ⟨i, rfl, by rw [colSum_reflect]; omega⟩

private theorem down_after_distinct (a : Column) {i j : Fin 5} (hij : i ≠ j)
    (hi : colSum a < 3 * a i) (hj : colSum a < 3 * a j) :
    Down (reflect a i) (reflect (reflect a i) j) ∧
    Down (reflect (reflect a i) j) (reflect (reflect (reflect a i) j) i) := by
  constructor
  · apply down_if
    rw [colSum_reflect, reflect_off _ hij.symm]
    omega
  · apply down_if
    rw [colSum_reflect, colSum_reflect, reflect_off _ hij.symm, reflect_off _ hij, reflect_at]
    omega

private theorem down_locally_confluent {a b c : Column} (hab : Down a b) (hac : Down a c) :
    Relation.Join (Relation.ReflTransGen Down) b c := by
  obtain ⟨i, rfl, hi⟩ := hab
  obtain ⟨j, rfl, hj⟩ := hac
  by_cases h : i = j
  · subst j
    exact ⟨_, .refl, .refl⟩
  rw [colSum_reflect] at hi hj
  obtain ⟨hi₁, hi₂⟩ := down_after_distinct a h (by omega) (by omega)
  obtain ⟨hj₁, hj₂⟩ := down_after_distinct a (Ne.symm h) (by omega) (by omega)
  refine ⟨_, (.single hi₁ : Relation.ReflTransGen Down _ _).tail hi₂, ?_⟩
  rw [reflect_braid a h]
  exact (.single hj₁ : Relation.ReflTransGen Down _ _).tail hj₂

private def Admissible (c : Column) : Prop :=
  pair c c = 6 ∧ 0 < colSum c ∧ ∀ i, c i % 2 = 1

private theorem odd_sq_ge_one {n : ℤ} (h : n % 2 = 1) : 1 ≤ n ^ 2 := by
  have hn : n ≠ 0 := by omega
  have hs : n ^ 2 ≠ 0 := fun h0 => hn (sq_eq_zero_iff.mp h0)
  have hnneg := sq_nonneg n
  omega

private theorem sum_gap (j : Fin 5) : colSum (gap j) = 3 := by
  rcases five_cases j with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [colSum, gap, Fin.ext_iff]

private theorem gap_valid (j : Fin 5) : Admissible (gap j) := by
  refine ⟨?_, by rw [sum_gap]; decide, ?_⟩
  · rw [pair_gap]
    norm_num [gap]
  · intro i
    by_cases h : i = j <;> norm_num [gap, h]

private theorem admissible_reflect {c : Column} (h : Admissible c) (i : Fin 5) :
    Admissible (reflect c i) := by
  obtain ⟨hq, hs, hodd⟩ := h
  have hsumodd : colSum c % 2 = 1 := by
    have h0 := hodd 0
    have h1 := hodd 1
    have h2 := hodd 2
    have h3 := hodd 3
    have h4 := hodd 4
    unfold colSum
    omega
  refine ⟨(pair_reflect c c i).trans hq, ?_, ?_⟩
  · rw [colSum_reflect]
    by_contra! hn
    have hm : 0 ≤ (3 * c i - 2 * colSum c) * (3 * c i + 2 * colSum c) :=
      mul_nonneg (by omega) (by omega)
    have hle :
        c i ^ 2 + 4 ≤ c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2 + c 4 ^ 2 := by
      rcases five_cases i with rfl | rfl | rfl | rfl | rfl <;>
        nlinarith only [odd_sq_ge_one (hodd 0), odd_sq_ge_one (hodd 1),
          odd_sq_ge_one (hodd 2), odd_sq_ge_one (hodd 3), odd_sq_ge_one (hodd 4)]
    dsimp [pair] at hq
    nlinarith only [hm, hle, hq, sq_nonneg (colSum c)]
  · intro j
    by_cases hj : j = i
    · subst j
      rw [reflect_at]
      omega
    · rw [reflect_off _ hj]
      exact hodd j

private theorem down_valid {x y : Column} (hx : Admissible x) (hxy : Down x y) :
    Admissible y := by
  obtain ⟨i, rfl, _⟩ := hxy
  exact admissible_reflect hx i

private theorem down_measure {x y : Column} (hx : Admissible x) (hxy : Down x y) :
    (measure (fun c : Column => (colSum c).toNat)).rel y x := by
  change (colSum y).toNat < (colSum x).toNat
  obtain ⟨_, _, hlt⟩ := hxy
  exact (Int.toNat_lt_toNat hx.2.1).mpr hlt

private theorem down_confluent (x : Column) (hx : Admissible x) {y z : Column}
    (hxy : Relation.ReflTransGen Down x y) (hxz : Relation.ReflTransGen Down x z) :
    Relation.Join (Relation.ReflTransGen Down) y z := by
  revert y z
  revert hx
  induction x using (measure (fun c : Column => (colSum c).toNat)).wf.induction with
  | h x ih =>
    intro hx y z hxy hxz
    rcases hxy.cases_head with rfl | ⟨y', hy', hyy⟩
    · exact ⟨z, hxz, .refl⟩
    rcases hxz.cases_head with rfl | ⟨z', hz', hzz⟩
    · exact ⟨y, .refl, hxy⟩
    obtain ⟨d, hyd, hzd⟩ := down_locally_confluent hy' hz'
    obtain ⟨u, hyu, hdu⟩ := ih y' (down_measure hx hy') (down_valid hx hy') hyy hyd
    obtain ⟨v, hzv, huv⟩ := ih z' (down_measure hx hz') (down_valid hx hz') hzz (hzd.trans hdu)
    exact ⟨v, hyu.trans huv, hzv⟩

private theorem gap_terminal (j : Fin 5) (y : Column) : ¬ Down (gap j) y := by
  rintro ⟨i, rfl, hi⟩
  rw [colSum_reflect, sum_gap] at hi
  by_cases hij : i = j <;> norm_num [gap, hij] at hi

private theorem equal_sum_reflection (x : Column) (i : Fin 5)
    (h : colSum (reflect x i) = colSum x) : reflect x i = x := by
  rw [colSum_reflect] at h
  funext j
  by_cases hj : j = i
  · subst j
    rw [reflect_at]
    omega
  · exact reflect_off _ hj

private theorem gap_descends (j : Fin 5) (w : List (Fin 5)) :
    Admissible (columnAfter (gap j) w) ∧
      Relation.ReflTransGen Down (columnAfter (gap j) w) (gap j) := by
  induction w with
  | nil => exact ⟨gap_valid j, .refl⟩
  | cons i w ih =>
    obtain ⟨hadm, hpath⟩ := ih
    let x := columnAfter (gap j) w
    change Admissible (reflect x i) ∧ Relation.ReflTransGen Down (reflect x i) (gap j)
    refine ⟨admissible_reflect hadm i, ?_⟩
    rcases lt_trichotomy (colSum (reflect x i)) (colSum x) with hlo | heq | hhi
    · have hd : Down x (reflect x i) := ⟨i, rfl, hlo⟩
      obtain ⟨y, hxy, hjy⟩ := down_confluent x hadm (.single hd) hpath
      have hey : y = gap j := (Relation.reflTransGen_iff_eq (gap_terminal j)).mp hjy
      simpa only [hey] using hxy
    · rw [equal_sum_reflection x i heq]
      exact hpath
    · exact hpath.head ⟨i, (reflect_twice x i).symm, hhi⟩

private theorem rises_from_gap_or_positive (j : Fin 5) {x y : Column}
    (hxy : Down x y) (hy : y = gap j ∨ ∀ i, 0 < y i) : ∀ i, 0 < x i := by
  obtain ⟨i, ey, hsize⟩ := hxy
  have ex : x = reflect y i := by rw [ey, reflect_twice]
  have hxi : y i < x i := by
    calc
      y i = colSum x - 2 * x i := by rw [ey, reflect_at]
      _ < x i := by rw [ey, colSum_reflect] at hsize; omega
  rcases hy with hgap | hp
  · rw [hgap] at ex hsize
    have hij : i = j := by
      by_contra! hne
      rw [ex, colSum_reflect, sum_gap] at hsize
      norm_num [gap, hne] at hsize
    subst i
    intro k
    rw [ex]
    by_cases hk : k = j
    · subst k
      rw [reflect_at, sum_gap]
      norm_num [gap]
    · rw [reflect_off _ hk]
      simp [gap, hk]
  · intro k
    by_cases hk : k = i
    · subst k
      exact (hp i).trans hxi
    · rw [ex, reflect_off _ hk]
      exact hp k

private theorem gap_path_good (j : Fin 5) {x : Column}
    (hpath : Relation.ReflTransGen Down x (gap j)) :
    x = gap j ∨ ∀ i, 0 < x i := by
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl rfl
  | head step _ ih => exact Or.inr (rises_from_gap_or_positive j step ih)

private theorem gap_orbit : GapOrbit := fun w j => gap_path_good j (gap_descends j w).2

private theorem offPlane_two_or_gt_three {b : ℤ} (h : occursOffPlane b) : b = 2 ∨ 3 < b := by
  by_cases hb2 : b = 2
  · exact Or.inl hb2
  right
  obtain ⟨w, i, hb, hh⟩ := h
  have ho : 0 < columnAfter (gap 0) w i := by
    rcases gap_orbit w 0 with fixed | positive
    · by_cases hi : i = 0
      · subst i
        exact (hh ((fixed_gap_preserves_label w 0 weightedHeights fixed).trans (by decide))).elim
      · simp [fixed, gap, hi]
    · exact positive i
  have hn := gap_positive_of_changed_bend gap_orbit (w := w) (i := i) (j := 2) (by
    rw [hb, show bends 2 = 2 by decide]
    exact hb2)
  have hs := gap_positive_of_changed_bend gap_orbit (w := w) (i := i) (j := 1) (by
    rw [hb, show bends 1 = 2 by decide]
    exact hb2)
  have eo := outer_gap w i
  rw [hb] at eo
  have en := north_gap w i
  have es := south_gap w i
  omega

private theorem column_mod_three (c : Column) (hc : colSum c % 3 = 0)
    (w : List (Fin 5)) : ∀ i, columnAfter c w i % 3 = c i % 3 := by
  induction w with
  | nil => intro i; rfl
  | cons i w ih =>
    have hs : colSum (columnAfter c w) % 3 = 0 := by
      have h0 := ih 0
      have h1 := ih 1
      have h2 := ih 2
      have h3 := ih 3
      have h4 := ih 4
      unfold colSum at hc ⊢
      omega
    intro j
    simp only [columnAfter, reflect, Function.update_apply]
    by_cases hj : j = i
    · subst j
      rw [if_pos rfl]
      have hi := ih i
      unfold colSum at hs
      omega
    · rw [if_neg hj]
      exact ih j

private theorem forward_dir {b : ℤ} (h : occursOffPlane b) :
    0 < b ∧ b ≠ 3 ∧ (b % 3 = 0 ∨ b % 3 = 2) := by
  have h23 := offPlane_two_or_gt_three h
  refine ⟨by omega, by omega, ?_⟩
  obtain ⟨w, i, hb, _⟩ := h
  have hm := column_mod_three bends (by decide) w i
  rw [hb] at hm
  rcases five_cases i with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [bends, Fin.ext_iff] at hm <;> omega

/-! ### Part 2A: Modular conic solutions `x^2 + x*y + y^2 + 3 ≡ 0 (mod U)` -/

private theorem int_crt {m n : ℕ} (hcop : Nat.Coprime m n) (a b : ℤ) :
    ∃ z : ℤ, (m : ℤ) ∣ (z - a) ∧ (n : ℤ) ∣ (z - b) := by
  let u : ℤ := Nat.gcdA m n
  let v : ℤ := Nat.gcdB m n
  have hbez : (m : ℤ) * u + (n : ℤ) * v = 1 := by
    have h := Nat.gcd_eq_gcd_ab m n
    rw [hcop.gcd_eq_one] at h
    exact h.symm
  refine ⟨a * ((n : ℤ) * v) + b * ((m : ℤ) * u), ?_, ?_⟩
  · refine ⟨(b - a) * u, ?_⟩
    linear_combination a * hbez
  · refine ⟨(a - b) * v, ?_⟩
    linear_combination b * hbez

private theorem conic_mod_two_pow :
    ∀ k : ℕ, ∃ x : ℤ, ((2 : ℤ) ^ (k + 1)) ∣ (x ^ 2 + x + 4) ∧ x % 2 = 0
  | 0 => ⟨0, by norm_num, by omega⟩
  | k + 1 => by
    obtain ⟨x, ⟨q, hq⟩, hxeven⟩ := conic_mod_two_pow k
    have hpow_even : ((2 : ℤ) ^ (k + 1)) % 2 = 0 := by
      rw [pow_succ]
      omega
    by_cases hqe : q % 2 = 0
    · refine ⟨x, ⟨q / 2, ?_⟩, hxeven⟩
      have hq2 : q = 2 * (q / 2) := by omega
      calc x ^ 2 + x + 4 = (2 : ℤ) ^ (k + 1) * q := hq
        _ = (2 : ℤ) ^ (k + 1) * (2 * (q / 2)) := by rw [← hq2]
        _ = (2 : ℤ) ^ (k + 1 + 1) * (q / 2) := by rw [pow_succ]; ring
    · refine ⟨x + (2 : ℤ) ^ (k + 1), ?_, by omega⟩
      refine ⟨(q + 2 * x + 1 + (2 : ℤ) ^ (k + 1)) / 2, ?_⟩
      have hdiv : q + 2 * x + 1 + (2 : ℤ) ^ (k + 1) =
          2 * ((q + 2 * x + 1 + (2 : ℤ) ^ (k + 1)) / 2) := by omega
      have hcalc : (x + (2 : ℤ) ^ (k + 1)) ^ 2 + (x + (2 : ℤ) ^ (k + 1)) + 4 =
          (2 : ℤ) ^ (k + 1) * (q + 2 * x + 1 + (2 : ℤ) ^ (k + 1)) := by
        linear_combination hq
      calc (x + (2 : ℤ) ^ (k + 1)) ^ 2 + (x + (2 : ℤ) ^ (k + 1)) + 4
          = (2 : ℤ) ^ (k + 1) * (q + 2 * x + 1 + (2 : ℤ) ^ (k + 1)) := hcalc
        _ = (2 : ℤ) ^ (k + 1) * (2 * ((q + 2 * x + 1 + (2 : ℤ) ^ (k + 1)) / 2)) := by rw [← hdiv]
        _ = (2 : ℤ) ^ (k + 1 + 1) * ((q + 2 * x + 1 + (2 : ℤ) ^ (k + 1)) / 2) := by rw [pow_succ]; ring

private theorem card_image_quad_ge {p : ℕ} [Fact p.Prime] {a b : ZMod p} (hb : b ≠ 0) :
    p + 1 ≤ 2 * (Finset.univ.image (fun x : ZMod p => a + b * x ^ 2)).card := by
  let f : ZMod p → ZMod p := fun x => a + b * x ^ 2
  let img := Finset.univ.image f
  have ha_mem : a ∈ img := by
    refine Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, ?_⟩
    simp [f]
  have hfib_a : (Finset.univ.filter (fun x : ZMod p => f x = a)).card = 1 := by
    have hset : Finset.univ.filter (fun x : ZMod p => f x = a) = {0} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, f]
      constructor
      · intro h
        have hbx : b * x ^ 2 = 0 := by linear_combination h
        rcases mul_eq_zero.mp hbx with hb0 | hx0
        · exact (hb hb0).elim
        · exact sq_eq_zero_iff.mp hx0
      · intro h
        subst h
        ring
    rw [hset, Finset.card_singleton]
  have hfib_le : ∀ y ∈ img, (Finset.univ.filter (fun x : ZMod p => f x = y)).card ≤ 2 := by
    intro y hy
    obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp hy
    have hsub : Finset.univ.filter (fun x : ZMod p => f x = f x₀) ⊆ {x₀, -x₀} := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, f] at hx ⊢
      have hmul : b * (x - x₀) * (x + x₀) = 0 := by linear_combination hx
      rcases mul_eq_zero.mp hmul with h1 | h2
      · rcases mul_eq_zero.mp h1 with hb0 | h3
        · exact (hb hb0).elim
        · exact Or.inl (sub_eq_zero.mp h3)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hsum : Fintype.card (ZMod p) =
      ∑ y ∈ img, (Finset.univ.filter (fun x : ZMod p => f x = y)).card := by
    simpa [img] using (Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ)
      (t := img) (fun x hx => Finset.mem_image_of_mem f hx))
  rw [ZMod.card p] at hsum
  have hsplit := Finset.add_sum_erase img
    (fun y => (Finset.univ.filter (fun x : ZMod p => f x = y)).card) ha_mem
  have hbound : ∑ y ∈ img.erase a, (Finset.univ.filter (fun x : ZMod p => f x = y)).card ≤
      ∑ _y ∈ img.erase a, 2 :=
    Finset.sum_le_sum fun y hy => hfib_le y (Finset.mem_of_mem_erase hy)
  simp only [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem ha_mem] at hbound
  have hpos : 1 ≤ img.card := Finset.card_pos.mpr ⟨a, ha_mem⟩
  change p + 1 ≤ 2 * img.card
  omega

private theorem zmod_ne_zero_of_lt {p n : ℕ} [Fact p.Prime] (hn0 : 0 < n) (hnp : n < p) :
    (n : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ n := (ZMod.natCast_eq_zero_iff n p).mp h
  have hle : p ≤ n := Nat.le_of_dvd hn0 hdvd
  omega

private theorem conic_mod_odd_prime (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    ∃ A B : ZMod p, A ^ 2 + 3 * B ^ 2 + 12 = 0 ∧ B ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    have h4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
    omega
  have h2ne : (2 : ZMod p) ≠ 0 := by simpa using zmod_ne_zero_of_lt (p := p) (n := 2) (by omega) (by omega)
  have h3ne : (3 : ZMod p) ≠ 0 := by simpa using zmod_ne_zero_of_lt (p := p) (n := 3) (by omega) (by omega)
  by_cases hsq : ∃ A₀ : ZMod p, A₀ ^ 2 = -12
  · obtain ⟨A₀, hA₀⟩ := hsq
    have hA₀ne : A₀ ≠ 0 := by
      intro h0
      rw [h0] at hA₀
      have h12 : (12 : ZMod p) = 0 := by linear_combination hA₀
      have h34 : (3 : ZMod p) * ((2 : ZMod p) * (2 : ZMod p)) = 0 := by linear_combination h12
      rcases mul_eq_zero.mp h34 with h30 | h40
      · exact h3ne h30
      · rcases mul_eq_zero.mp h40 with h20 | h20 <;> exact h2ne h20
    refine ⟨-A₀ / 2, A₀ / 2, ?_, div_ne_zero hA₀ne h2ne⟩
    field_simp [h2ne]
    linear_combination 4 * hA₀
  · let S₁ := Finset.univ.image (fun A : ZMod p => (0 : ZMod p) + 1 * A ^ 2)
    let S₂ := Finset.univ.image (fun B : ZMod p => (-12 : ZMod p) + (-3) * B ^ 2)
    have hc1 : p + 1 ≤ 2 * S₁.card := card_image_quad_ge one_ne_zero
    have hc2 : p + 1 ≤ 2 * S₂.card := card_image_quad_ge (neg_ne_zero.mpr h3ne)
    have hunion : (S₁ ∪ S₂).card ≤ p := by
      simpa [ZMod.card p] using Finset.card_le_univ (S₁ ∪ S₂)
    have hinter_pos : 0 < (S₁ ∩ S₂).card := by
      have hcu := Finset.card_union_add_card_inter S₁ S₂
      omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hinter_pos
    obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
    obtain ⟨A, _, hA⟩ := Finset.mem_image.mp hz1
    obtain ⟨B, _, hB⟩ := Finset.mem_image.mp hz2
    have heq : A ^ 2 + 3 * B ^ 2 + 12 = 0 := by linear_combination hA - hB
    refine ⟨A, B, heq, ?_⟩
    intro hB0
    rw [hB0] at heq
    exact hsq ⟨A, by linear_combination heq⟩

private theorem lift_AB_odd_prime_pow (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    ∀ k : ℕ, ∃ A B : ℤ, ((p : ℤ) ^ (k + 1)) ∣ (A ^ 2 + 3 * B ^ 2 + 12) ∧ ¬ ((p : ℤ) ∣ B)
  | 0 => by
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨A, B, hAB, hBne⟩ := conic_mod_odd_prime p hp hp2 hp3
    refine ⟨(A.val : ℤ), (B.val : ℤ), ?_, ?_⟩
    · rw [pow_one]
      have hcast : (((A.val : ℤ) ^ 2 + 3 * (B.val : ℤ) ^ 2 + 12 : ℤ) : ZMod p) = 0 := by
        simpa [ZMod.natCast_zmod_val] using hAB
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hcast
    · intro hdvd
      have hcast : ((B.val : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
      rw [Int.cast_natCast, ZMod.natCast_zmod_val] at hcast
      exact hBne hcast
  | k + 1 => by
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨A, B, ⟨q, hq⟩, hBndvd⟩ := lift_AB_odd_prime_pow p hp hp2 hp3 k
    have hp5 : 5 ≤ p := by
      have := hp.two_le
      have h4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
      omega
    have h6B_ne : ((6 * B : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : (p : ℤ) ∣ (6 * B) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0
      have hprime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      rcases hprime_int.dvd_or_dvd hdvd with h6 | hB
      · have hnat : p ∣ 6 := Int.ofNat_dvd.mp h6
        obtain ⟨m, hm⟩ := hnat
        have h6ne : p ≠ 6 := fun h => by subst h; exact absurd hp (by decide)
        have hle : p ≤ 6 := Nat.le_of_dvd (by decide) ⟨m, hm⟩
        have : p = 5 := by omega
        subst this
        omega
      · exact hBndvd hB
    let cMod : ZMod p := (-(q : ZMod p)) * ((6 * B : ℤ) : ZMod p)⁻¹
    let c : ℤ := (cMod.val : ℤ)
    have hc : (p : ℤ) ∣ (q + 6 * B * c) := by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_
      simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, c, Int.cast_natCast,
        ZMod.natCast_zmod_val, cMod]
      rw [show (6 : ZMod p) * (B : ZMod p) = ((6 * B : ℤ) : ZMod p) by push_cast; rfl]
      rw [mul_left_comm, mul_inv_cancel₀ h6B_ne]
      ring
    obtain ⟨r, hr⟩ := hc
    let B' : ℤ := B + c * (p : ℤ) ^ (k + 1)
    refine ⟨A, B', ?_, ?_⟩
    · refine ⟨r + 3 * c ^ 2 * (p : ℤ) ^ k, ?_⟩
      have hcalc : A ^ 2 + 3 * B' ^ 2 + 12 =
          (p : ℤ) ^ (k + 1) * (q + 6 * B * c) + 3 * c ^ 2 * ((p : ℤ) ^ (k + 1)) ^ 2 := by
        dsimp [B']
        linear_combination hq
      rw [hcalc, hr]
      ring
    · intro hdvd
      apply hBndvd
      have hp_dvd : (p : ℤ) ∣ (c * (p : ℤ) ^ (k + 1)) := by
        refine dvd_mul_of_dvd_right ?_ c
        rw [pow_succ]
        exact dvd_mul_left _ _
      have hsub : (p : ℤ) ∣ (B' - c * (p : ℤ) ^ (k + 1)) := dvd_sub hdvd hp_dvd
      simpa [B'] using hsub

private theorem conic_mod_odd_prime_pow (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ x y : ℤ, ((p : ℤ) ^ k) ∣ (x ^ 2 + x * y + y ^ 2 + 3) ∧ ¬ ((p : ℤ) ∣ x) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨A, B, hAB, hBndvd⟩ := lift_AB_odd_prime_pow p hp hp2 hp3 k'
  have hp_odd : (p : ℤ) % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | hodd
    · exact (hp2 h2).elim
    · omega
  have hpow_odd_all : ∀ m : ℕ, ((p : ℤ) ^ (m + 1)) % 2 = 1 := fun m => by
    induction m with
    | zero => simpa using hp_odd
    | succ m ih =>
      rw [pow_succ, Int.mul_emod, ih, hp_odd]
      norm_num
  have hpow_odd : ((p : ℤ) ^ (k' + 1)) % 2 = 1 := hpow_odd_all k'
  let A' : ℤ := if (A - B) % 2 = 0 then A else A + (p : ℤ) ^ (k' + 1)
  have hA'_parity : (A' - B) % 2 = 0 := by
    dsimp [A']
    split_ifs with h
    · exact h
    · omega
  have hA'_congr : ((p : ℤ) ^ (k' + 1)) ∣ (A' - A) := by
    dsimp [A']
    split_ifs
    · simp
    · exact ⟨1, by ring⟩
  let x : ℤ := B
  let y : ℤ := (A' - B) / 2
  have h2y : 2 * y = A' - B := by dsimp [y]; omega
  have h4 : 4 * (x ^ 2 + x * y + y ^ 2 + 3) = A' ^ 2 + 3 * B ^ 2 + 12 := by
    dsimp [x]
    linear_combination (2 * y + B + A') * h2y
  have hdvd4 : ((p : ℤ) ^ (k' + 1)) ∣ (4 * (x ^ 2 + x * y + y ^ 2 + 3)) := by
    rw [h4]
    have hdiff : ((p : ℤ) ^ (k' + 1)) ∣ (A' ^ 2 - A ^ 2) := by
      rw [show A' ^ 2 - A ^ 2 = (A' - A) * (A' + A) by ring]
      exact dvd_mul_of_dvd_left hA'_congr _
    have hsum := dvd_add hAB hdiff
    rwa [show A ^ 2 + 3 * B ^ 2 + 12 + (A' ^ 2 - A ^ 2) = A' ^ 2 + 3 * B ^ 2 + 12 by ring] at hsum
  have hcop : IsCoprime ((p : ℤ) ^ (k' + 1)) 4 := by
    have hnat : Nat.Coprime (p ^ (k' + 1)) 4 := by
      have h2 : Nat.Coprime p 2 := (hp.coprime_iff_not_dvd).mpr (by
        intro h2
        have hle := Nat.le_of_dvd (by decide) h2
        have := hp.two_le
        omega)
      exact (h2.pow_left (k' + 1)).pow_right 2
    exact_mod_cast hnat.isCoprime
  refine ⟨x, y, hcop.dvd_of_dvd_mul_left hdvd4, hBndvd⟩

private theorem split_prime_pow (U p : ℕ) (hp : p.Prime) (hU : 0 < U) :
    ∃ k R : ℕ, 1 ≤ R ∧ U = p ^ k * R ∧ ¬ (p ∣ R) := by
  induction U using Nat.strongRecOn with
  | ind U ih =>
    by_cases h : p ∣ U
    · obtain ⟨m, hm⟩ := h
      have hm_pos : 0 < m := by
        by_contra h0
        have : m = 0 := by omega
        subst this
        omega
      have hm_lt : m < U := by
        have := hp.two_le
        nlinarith
      obtain ⟨k, R, hR1, hm_eq, hndvd⟩ := ih m hm_lt hm_pos
      refine ⟨k + 1, R, hR1, ?_, hndvd⟩
      rw [hm, hm_eq, pow_succ']
      ring
    · exact ⟨0, U, hU, by simp, h⟩

private theorem conic_congr_dvd {m : ℤ} {x₁ y₁ x₂ y₂ : ℤ}
    (hx : m ∣ (x₂ - x₁)) (hy : m ∣ (y₂ - y₁))
    (hf : m ∣ (x₁ ^ 2 + x₁ * y₁ + y₁ ^ 2 + 3)) :
    m ∣ (x₂ ^ 2 + x₂ * y₂ + y₂ ^ 2 + 3) := by
  have hdiff : (x₂ ^ 2 + x₂ * y₂ + y₂ ^ 2 + 3) - (x₁ ^ 2 + x₁ * y₁ + y₁ ^ 2 + 3) =
      (x₂ - x₁) * (x₂ + x₁ + y₂) + (y₂ - y₁) * (x₁ + y₂ + y₁) := by ring
  have hd : m ∣ ((x₂ ^ 2 + x₂ * y₂ + y₂ ^ 2 + 3) - (x₁ ^ 2 + x₁ * y₁ + y₁ ^ 2 + 3)) := by
    rw [hdiff]
    exact dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_left hy _)
  have hsum := dvd_add hf hd
  rwa [show x₁ ^ 2 + x₁ * y₁ + y₁ ^ 2 + 3 +
      (x₂ ^ 2 + x₂ * y₂ + y₂ ^ 2 + 3 - (x₁ ^ 2 + x₁ * y₁ + y₁ ^ 2 + 3)) =
      x₂ ^ 2 + x₂ * y₂ + y₂ ^ 2 + 3 by ring] at hsum

private theorem exists_conic_all :
    ∀ U : ℕ, 1 ≤ U → ¬ (3 ∣ U) →
      ∃ x y : ℤ, (U : ℤ) ∣ (x ^ 2 + x * y + y ^ 2 + 3) ∧
        (2 ∣ U → x % 2 = 0 ∧ y % 2 = 1) ∧
        (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ U → ¬ ((q : ℤ) ∣ x)) := by
  intro U
  induction U using Nat.strongRecOn with
  | ind U ih =>
    intro hU1 h3ndvd
    by_cases hUeq1 : U = 1
    · subst hUeq1
      refine ⟨0, 0, by simp, fun h => by omega, fun q hq _ hq1 => ?_⟩
      have := hq.two_le
      have := Nat.le_of_dvd (by decide) hq1
      omega
    · have hU2 : 2 ≤ U := by omega
      let p := U.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ U := Nat.minFac_dvd U
      have hp3 : p ≠ 3 := fun h => h3ndvd (h ▸ hp_dvd)
      obtain ⟨k, R, hR1, hUR, hpndvdR⟩ := split_prime_pow U p hp (by omega)
      have hk1 : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        subst hk0
        simp only [pow_zero, one_mul] at hUR
        rw [hUR] at hp_dvd
        exact hpndvdR hp_dvd
      have hcop : Nat.Coprime (p ^ k) R :=
        (hp.coprime_iff_not_dvd.mpr hpndvdR).pow_left k
      have hRlt : R < U := by
        have hpk2 : 2 ≤ p ^ k := by
          calc 2 ≤ p := hp.two_le
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk1
        nlinarith
      have h3ndvdR : ¬ (3 ∣ R) := fun h => h3ndvd (by rw [hUR]; exact dvd_mul_of_dvd_right h _)
      obtain ⟨x₂, y₂, hf₂, h2₂, hq₂⟩ := ih R hRlt hR1 h3ndvdR
      have hpk_sol : ∃ x₁ y₁ : ℤ, ((p : ℤ) ^ k) ∣ (x₁ ^ 2 + x₁ * y₁ + y₁ ^ 2 + 3) ∧
          (p = 2 → x₁ % 2 = 0 ∧ y₁ % 2 = 1) ∧
          (p ≠ 2 → ¬ ((p : ℤ) ∣ x₁)) := by
        by_cases hp2 : p = 2
        · obtain ⟨x₁, hx₁, hxeven⟩ := conic_mod_two_pow (k - 1)
          have hk' : k - 1 + 1 = k := by omega
          rw [hk'] at hx₁
          refine ⟨x₁, 1, ?_, fun _ => ⟨hxeven, by omega⟩, fun h => (h hp2).elim⟩
          rw [hp2]
          rwa [show x₁ ^ 2 + x₁ * 1 + 1 ^ 2 + 3 = x₁ ^ 2 + x₁ + 4 by ring]
        · obtain ⟨x₁, y₁, hxy₁, hndvd₁⟩ := conic_mod_odd_prime_pow p hp hp2 hp3 k hk1
          exact ⟨x₁, y₁, hxy₁, fun h => (hp2 h).elim, fun _ => hndvd₁⟩
      obtain ⟨x₁, y₁, hf₁, h2₁, hq₁⟩ := hpk_sol
      obtain ⟨x, hx₁, hx₂⟩ := int_crt hcop x₁ x₂
      obtain ⟨y, hy₁, hy₂⟩ := int_crt hcop y₁ y₂
      have hf_pk : ((p : ℤ) ^ k) ∣ (x ^ 2 + x * y + y ^ 2 + 3) := by
        refine conic_congr_dvd ?_ ?_ hf₁
        · exact_mod_cast hx₁
        · exact_mod_cast hy₁
      have hf_R : (R : ℤ) ∣ (x ^ 2 + x * y + y ^ 2 + 3) := conic_congr_dvd hx₂ hy₂ hf₂
      have hcopZ : IsCoprime ((p : ℤ) ^ k) (R : ℤ) := by exact_mod_cast hcop.isCoprime
      have hf_U : (U : ℤ) ∣ (x ^ 2 + x * y + y ^ 2 + 3) := by
        rw [hUR]
        push_cast
        exact hcopZ.mul_dvd hf_pk hf_R
      refine ⟨x, y, hf_U, ?_, ?_⟩
      · intro h2U
        by_cases hp2 : p = 2
        · have ⟨hx1e, hy1o⟩ := h2₁ hp2
          have h2pk : (2 : ℤ) ∣ ((p ^ k : ℕ) : ℤ) := by
            rw [hp2]
            push_cast
            have : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
              rw [← pow_succ', show k - 1 + 1 = k by omega]
            exact ⟨(2 : ℤ) ^ (k - 1), this⟩
          have hx2d := dvd_trans h2pk hx₁
          have hy2d := dvd_trans h2pk hy₁
          omega
        · have h2R : 2 ∣ R := by
            rw [hUR] at h2U
            rcases Nat.Prime.dvd_mul Nat.prime_two |>.mp h2U with h2pk | h2R
            · have h2p := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2pk
              have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p
              exact (hp2 this.symm).elim
            · exact h2R
          have ⟨hx2e, hy2o⟩ := h2₂ h2R
          have h2R' : (2 : ℤ) ∣ (R : ℤ) := by exact_mod_cast h2R
          have hx2d := dvd_trans h2R' hx₂
          have hy2d := dvd_trans h2R' hy₂
          omega
      · intro q hq hq2 hqU
        rw [hUR] at hqU
        rcases hq.dvd_mul.mp hqU with hqpk | hqR
        · have hqp := hq.dvd_of_dvd_pow hqpk
          have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
          have hqpkZ : (p : ℤ) ∣ ((p ^ k : ℕ) : ℤ) := by
            push_cast
            have : (p : ℤ) ^ k = p * (p : ℤ) ^ (k - 1) := by
              rw [← pow_succ', show k - 1 + 1 = k by omega]
            exact ⟨(p : ℤ) ^ (k - 1), this⟩
          have hxd := dvd_trans hqpkZ hx₁
          intro hqx
          rw [hqeq] at hqx hq2
          exact hq₁ hq2 (by
            have h := dvd_sub hqx hxd
            rwa [show x - (x - x₁) = x₁ by ring] at h)
        · have hqRZ : (q : ℤ) ∣ (R : ℤ) := by exact_mod_cast hqR
          have hxd := dvd_trans hqRZ hx₂
          intro hqx
          exact hq₂ q hq hq2 hqR (by
            have h := dvd_sub hqx hxd
            rwa [show x - (x - x₂) = x₂ by ring] at h)

private theorem no_neg_three_sq_mod_p (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 2)
    (z : ℤ) : ¬ ((p : ℤ) ∣ (z ^ 2 + 3)) := by
  have : Fact p.Prime := ⟨hp⟩
  intro hdvd
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    have h4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
    omega
  have h2ne : (2 : ZMod p) ≠ 0 := by simpa using zmod_ne_zero_of_lt (p := p) (n := 2) (by omega) (by omega)
  have h3ne : (3 : ZMod p) ≠ 0 := by simpa using zmod_ne_zero_of_lt (p := p) (n := 3) (by omega) (by omega)
  have hz : ((z : ZMod p) ^ 2 + 3) = 0 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
    simpa using h
  let ω : ZMod p := ((z : ZMod p) - 1) * (2 : ZMod p)⁻¹
  have hquad : ω ^ 2 + ω + 1 = 0 := by
    dsimp [ω]
    field_simp [h2ne]
    linear_combination hz
  have hcube : ω ^ 3 = 1 := by
    linear_combination (ω - 1) * hquad
  have hne1 : ω ≠ 1 := by
    intro h1
    rw [h1] at hquad
    exact h3ne (by linear_combination hquad)
  have hne0 : ω ≠ 0 := by
    intro h0
    rw [h0] at hcube
    norm_num at hcube
  let u : (ZMod p)ˣ := Units.mk0 ω hne0
  have hu3 : u ^ 3 = 1 := by
    ext
    simpa [u] using hcube
  have hu1 : u ≠ 1 := by
    intro h1
    apply hne1
    have := congrArg Units.val h1
    simpa [u] using this
  have hord_dvd3 : orderOf u ∣ 3 := orderOf_dvd_of_pow_eq_one hu3
  have hord_ne1 : orderOf u ≠ 1 := by
    intro h1
    exact hu1 (orderOf_eq_one_iff.mp h1)
  have hord3 : orderOf u = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp hord_dvd3 with h1 | h3
    · exact (hord_ne1 h1).elim
    · exact h3
  have hdvd_card : orderOf u ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
  rw [hord3, ZMod.card_units_eq_totient, Nat.totient_prime hp] at hdvd_card
  omega

private theorem exists_odd_prime_two_mod_three_or_even :
    ∀ m : ℕ, 1 ≤ m → m % 3 = 2 →
      (∃ p, p.Prime ∧ p ≠ 2 ∧ p % 3 = 2 ∧ p ∣ m) ∨ 2 ∣ m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm1 hm2
    have hm_ge2 : 2 ≤ m := by omega
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpdvd : p ∣ m := Nat.minFac_dvd m
    by_cases hp2 : p = 2
    · exact Or.inr (hp2 ▸ hpdvd)
    · by_cases hpm3 : p % 3 = 2
      · exact Or.inl ⟨p, hp, hp2, hpm3, hpdvd⟩
      · have hp1 : p % 3 = 1 := by
          have hne0 : p % 3 ≠ 0 := by
            intro h0
            have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
            have h3m : 3 ∣ m := dvd_trans h3p hpdvd
            omega
          omega
        obtain ⟨q, hq⟩ := hpdvd
        have hq1 : 1 ≤ q := by
          by_contra h0
          have : q = 0 := by omega
          subst this; omega
        have hqlt : q < m := by
          have := hp.two_le
          nlinarith
        have hq2 : q % 3 = 2 := by
          have : (p * q) % 3 = 2 := hq ▸ hm2
          have : (p % 3 * (q % 3)) % 3 = 2 := by simpa [Nat.mul_mod] using this
          rw [hp1] at this
          omega
        rcases ih q hqlt hq1 hq2 with ⟨r, hrp, hr2, hr3, hrq⟩ | h2q
        · exact Or.inl ⟨r, hrp, hr2, hr3, by rw [hq]; exact dvd_mul_of_dvd_right hrq p⟩
        · exact Or.inr (by rw [hq]; exact dvd_mul_of_dvd_right h2q p)

private theorem exists_conic_full (U : ℕ) (hU4 : 4 ≤ U) (h3 : ¬ (3 ∣ U)) :
    ∃ x y : ℤ, (U : ℤ) ∣ (x ^ 2 + x * y + y ^ 2 + 3) ∧
      x % 3 = (U : ℤ) % 3 ∧ y % 3 = 0 ∧
      (U % 3 = 2 → ¬ ((U : ℤ) ∣ x) ∧ ¬ ((U : ℤ) ∣ y) ∧ ¬ ((U : ℤ) ∣ (x + y))) := by
  obtain ⟨x₀, y₀, hf₀, h2₀, hq₀⟩ := exists_conic_all U (by omega) h3
  have hcop3 : Nat.Coprime U 3 := Nat.prime_three.coprime_iff_not_dvd.mpr h3 |>.symm
  obtain ⟨x, hxU, hx3⟩ := int_crt hcop3 x₀ ((U : ℤ) % 3)
  obtain ⟨y, hyU, hy3⟩ := int_crt hcop3 y₀ 0
  have hf : (U : ℤ) ∣ (x ^ 2 + x * y + y ^ 2 + 3) := conic_congr_dvd hxU hyU hf₀
  have hx3' : x % 3 = (U : ℤ) % 3 := by omega
  have hy3' : y % 3 = 0 := by omega
  refine ⟨x, y, hf, hx3', hy3', ?_⟩
  intro hU2
  have hU5 : 5 ≤ U := by omega
  by_cases h8 : 8 ∣ U
  · have hf8 : (8 : ℤ) ∣ (x ^ 2 + x * y + y ^ 2 + 3) := dvd_trans (by exact_mod_cast h8) hf
    have hno8 : ∀ z : ℤ, ¬ ((8 : ℤ) ∣ (z ^ 2 + 3)) := by
      intro z hz
      have hmod : (z % 8) ^ 2 % 8 = 5 := by
        have h1 : (z ^ 2 + 3) % 8 = 0 := Int.emod_eq_zero_of_dvd hz
        have h2 : z ^ 2 % 8 = (z % 8) ^ 2 % 8 := by rw [sq, sq, Int.mul_emod]
        omega
      have hlo : 0 ≤ z % 8 := Int.emod_nonneg z (by decide)
      have hhi : z % 8 < 8 := Int.emod_lt_of_pos z (by decide)
      interval_cases (z % 8) <;> norm_num at hmod
    have h8U : (8 : ℤ) ∣ (U : ℤ) := by exact_mod_cast h8
    refine ⟨?_, ?_, ?_⟩
    · intro hUx
      have h8x := dvd_trans h8U hUx
      apply hno8 y
      have hdiff : (8 : ℤ) ∣ (x * (x + y)) := dvd_mul_of_dvd_left h8x _
      have h := dvd_sub hf8 hdiff
      rwa [show x ^ 2 + x * y + y ^ 2 + 3 - x * (x + y) = y ^ 2 + 3 by ring] at h
    · intro hUy
      have h8y := dvd_trans h8U hUy
      apply hno8 x
      have hdiff : (8 : ℤ) ∣ (y * (x + y)) := dvd_mul_of_dvd_left h8y _
      have h := dvd_sub hf8 hdiff
      rwa [show x ^ 2 + x * y + y ^ 2 + 3 - y * (x + y) = x ^ 2 + 3 by ring] at h
    · intro hUxy
      have h8xy := dvd_trans h8U hUxy
      apply hno8 x
      have hdiff : (8 : ℤ) ∣ ((x + y) * y) := dvd_mul_of_dvd_left h8xy _
      have h := dvd_sub hf8 hdiff
      rwa [show x ^ 2 + x * y + y ^ 2 + 3 - (x + y) * y = x ^ 2 + 3 by ring] at h
  · by_cases hodd2 : ∃ p, p.Prime ∧ p ≠ 2 ∧ p % 3 = 2 ∧ p ∣ U
    · obtain ⟨p, hp, hp2, hp3, hpU⟩ := hodd2
      have hpUZ : (p : ℤ) ∣ (U : ℤ) := by exact_mod_cast hpU
      have hfp : (p : ℤ) ∣ (x ^ 2 + x * y + y ^ 2 + 3) := dvd_trans hpUZ hf
      refine ⟨?_, ?_, ?_⟩
      · intro hUx
        have hpx := dvd_trans hpUZ hUx
        apply no_neg_three_sq_mod_p p hp hp2 hp3 y
        have h := dvd_sub hfp (dvd_mul_of_dvd_left hpx (x + y))
        rwa [show x ^ 2 + x * y + y ^ 2 + 3 - x * (x + y) = y ^ 2 + 3 by ring] at h
      · intro hUy
        have hpy := dvd_trans hpUZ hUy
        apply no_neg_three_sq_mod_p p hp hp2 hp3 x
        have h := dvd_sub hfp (dvd_mul_of_dvd_left hpy (x + y))
        rwa [show x ^ 2 + x * y + y ^ 2 + 3 - y * (x + y) = x ^ 2 + 3 by ring] at h
      · intro hUxy
        have hpxy := dvd_trans hpUZ hUxy
        apply no_neg_three_sq_mod_p p hp hp2 hp3 x
        have h := dvd_sub hfp (dvd_mul_of_dvd_left hpxy y)
        rwa [show x ^ 2 + x * y + y ^ 2 + 3 - (x + y) * y = x ^ 2 + 3 by ring] at h
    · have h2U : 2 ∣ U := by
        rcases exists_odd_prime_two_mod_three_or_even U (by omega) hU2 with h | h
        · exact (hodd2 h).elim
        · exact h
      have hnot4 : ¬ (4 ∣ U) := by
        intro h4
        obtain ⟨m, hm⟩ := h4
        have hm1 : 1 ≤ m := by omega
        have hm2 : m % 3 = 2 := by omega
        rcases exists_odd_prime_two_mod_three_or_even m hm1 hm2 with ⟨p, hp, hp2, hp3, hpm⟩ | h2m
        · exact hodd2 ⟨p, hp, hp2, hp3, by rw [hm]; exact dvd_mul_of_dvd_right hpm 4⟩
        · obtain ⟨r, rfl⟩ := h2m
          exact h8 ⟨r, by omega⟩
      have ⟨m, hm⟩ := h2U
      have hm_odd : ¬ (2 ∣ m) := fun ⟨r, hr⟩ => hnot4 ⟨r, by omega⟩
      have hm_ge3 : 3 ≤ m := by omega
      let q := m.minFac
      have hq : q.Prime := Nat.minFac_prime (by omega)
      have hqm : q ∣ m := Nat.minFac_dvd m
      have hq2 : q ≠ 2 := fun h => hm_odd (h ▸ hqm)
      have hqU : q ∣ U := by rw [hm]; exact dvd_mul_of_dvd_right hqm 2
      have hqx0 : ¬ ((q : ℤ) ∣ x₀) := hq₀ q hq hq2 hqU
      have ⟨hx0e, hy0o⟩ := h2₀ h2U
      have h2UZ : (2 : ℤ) ∣ (U : ℤ) := by exact_mod_cast h2U
      have hqUZ : (q : ℤ) ∣ (U : ℤ) := by exact_mod_cast hqU
      have hx2d := dvd_trans h2UZ hxU
      have hy2d := dvd_trans h2UZ hyU
      have hxqd := dvd_trans hqUZ hxU
      refine ⟨?_, ?_, ?_⟩
      · intro hUx
        have hqx := dvd_trans hqUZ hUx
        exact hqx0 (by
          have h := dvd_sub hqx hxqd
          rwa [show x - (x - x₀) = x₀ by ring] at h)
      · intro hUy
        have h2y := dvd_trans h2UZ hUy
        omega
      · intro hUxy
        have h2xy := dvd_trans h2UZ hUxy
        omega

/-! ### Part 2B: 4-vector reflection subgroup fixing sphere 0 -/

private abbrev Vec4 := Fin 4 → ℤ

private theorem four_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
  (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i

private def sum4 (v : Vec4) : ℤ := v 0 + v 1 + v 2 + v 3

private def dot4 (a b : Vec4) : ℤ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3

private def B4 (a b : Vec4) : ℤ := sum4 a * sum4 b - 3 * dot4 a b

private def Q4 (v : Vec4) : ℤ := B4 v v

private def refl4 (v : Vec4) (i : Fin 4) : Vec4 :=
  Function.update v i (sum4 v - 2 * v i)

private def after4 (v : Vec4) : List (Fin 4) → Vec4
  | [] => v
  | i :: w => refl4 (after4 v w) i

private def u₀ : Vec4 := ![1, 1, 2, 2]
private def h₀ : Vec4 := ![1, -1, 0, 0]

private theorem B4_refl4 (a b : Vec4) (i : Fin 4) :
    B4 (refl4 a i) (refl4 b i) = B4 a b := by
  rcases four_cases i with rfl | rfl | rfl | rfl <;>
    norm_num [B4, sum4, dot4, refl4, Function.update_apply, Fin.ext_iff] <;> ring

private theorem B4_after4 (a b : Vec4) (w : List (Fin 4)) :
    B4 (after4 a w) (after4 b w) = B4 a b := by
  induction w with
  | nil => rfl
  | cons i w ih => simpa only [after4, B4_refl4] using ih

private theorem Q4_refl4 (v : Vec4) (i : Fin 4) : Q4 (refl4 v i) = Q4 v :=
  B4_refl4 v v i

private theorem Q4_after4 (v : Vec4) (w : List (Fin 4)) : Q4 (after4 v w) = Q4 v :=
  B4_after4 v v w

private theorem sum4_refl4 (v : Vec4) (i : Fin 4) :
    sum4 (refl4 v i) = 2 * sum4 v - 3 * v i := by
  rcases four_cases i with rfl | rfl | rfl | rfl <;>
    norm_num [sum4, refl4, Function.update_apply, Fin.ext_iff] <;> ring

private theorem refl4_twice (v : Vec4) (i : Fin 4) : refl4 (refl4 v i) i = v := by
  funext j
  rcases four_cases i with rfl | rfl | rfl | rfl <;>
    rcases four_cases j with rfl | rfl | rfl | rfl <;>
    norm_num [sum4, refl4, Function.update_apply, Fin.ext_iff] <;> ring

private theorem after4_append (v : Vec4) (w₁ w₂ : List (Fin 4)) :
    after4 v (w₁ ++ w₂) = after4 (after4 v w₂) w₁ := by
  induction w₁ with
  | nil => rfl
  | cons i w₁ ih => simp only [List.cons_append, after4, ih]

private theorem sum4_perm (v : Vec4) (σ : Equiv.Perm (Fin 4)) :
    sum4 (v ∘ σ) = sum4 v := by
  have h1 : sum4 (v ∘ σ) = ∑ i : Fin 4, v (σ i) := by
    simp [sum4, Fin.sum_univ_four]
  have h2 : sum4 v = ∑ i : Fin 4, v i := by
    simp [sum4, Fin.sum_univ_four]
  rw [h1, h2]
  exact Equiv.sum_comp σ v

private theorem dot4_perm (a b : Vec4) (σ : Equiv.Perm (Fin 4)) :
    dot4 (a ∘ σ) (b ∘ σ) = dot4 a b := by
  have h1 : dot4 (a ∘ σ) (b ∘ σ) = ∑ i : Fin 4, a (σ i) * b (σ i) := by
    simp [dot4, Fin.sum_univ_four]
  have h2 : dot4 a b = ∑ i : Fin 4, a i * b i := by
    simp [dot4, Fin.sum_univ_four]
  rw [h1, h2]
  exact Equiv.sum_comp σ (fun i => a i * b i)

private theorem Q4_perm (v : Vec4) (σ : Equiv.Perm (Fin 4)) : Q4 (v ∘ σ) = Q4 v := by
  dsimp [Q4, B4]
  rw [sum4_perm, dot4_perm]

private theorem refl4_comp_perm (v : Vec4) (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    refl4 (v ∘ σ) i = (refl4 v (σ i)) ∘ σ := by
  funext j
  simp only [refl4, Function.comp_apply, Function.update_apply]
  rw [sum4_perm]
  by_cases h : j = i
  · subst h; simp
  · have hσ : σ j ≠ σ i := fun heq => h (σ.injective heq)
    simp [h, hσ]

private theorem after4_comp_perm (v : Vec4) (σ : Equiv.Perm (Fin 4)) (w : List (Fin 4)) :
    after4 (v ∘ σ) w = (after4 v (w.map σ)) ∘ σ := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [after4, List.map_cons, ih, refl4_comp_perm]

private theorem after4_mod_three (v : Vec4) (hv : sum4 v % 3 = 0) (w : List (Fin 4)) :
    ∀ j, after4 v w j % 3 = v j % 3 := by
  induction w with
  | nil => intro j; rfl
  | cons i w ih =>
    have hs : sum4 (after4 v w) % 3 = 0 := by
      have h0 := ih 0; have h1 := ih 1; have h2 := ih 2; have h3 := ih 3
      unfold sum4 at hv ⊢
      omega
    intro j
    simp only [after4, refl4, Function.update_apply]
    by_cases hj : j = i
    · subst hj
      rw [if_pos rfl]
      have hi := ih j
      omega
    · rw [if_neg hj]
      exact ih j

private theorem sum4_refl4_pos {v : Vec4} (hq : Q4 v = 6) (hs : 0 < sum4 v) (i : Fin 4) :
    0 < sum4 (refl4 v i) := by
  rw [sum4_refl4]
  by_contra! hle
  have h3 : (sum4 v - v i) ^ 2 ≤ 3 * (dot4 v v - v i ^ 2) := by
    rcases four_cases i with rfl | rfl | rfl | rfl <;>
      dsimp [sum4, dot4] <;>
      nlinarith only [sq_nonneg (v 0 - v 1), sq_nonneg (v 0 - v 2), sq_nonneg (v 0 - v 3),
        sq_nonneg (v 1 - v 2), sq_nonneg (v 1 - v 3), sq_nonneg (v 2 - v 3)]
  dsimp [Q4, B4] at hq
  nlinarith only [hq, hs, hle, h3]

private theorem exists_sort_perm4 (v : Vec4) :
    ∃ σ : Equiv.Perm (Fin 4),
      v (σ 0) ≤ v (σ 1) ∧ v (σ 1) ≤ v (σ 2) ∧ v (σ 2) ≤ v (σ 3) := by
  let σ := Tuple.sort v
  have hmono : Monotone (v ∘ σ) := Tuple.monotone_sort v
  exact ⟨σ, hmono (by decide), hmono (by decide), hmono (by decide)⟩

private theorem terminal_root_eq_u0 {v : Vec4} (hq : Q4 v = 6) (_hs : 0 < sum4 v)
    (hmin : ∀ i : Fin 4, 3 * v i ≤ sum4 v) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ j : Fin 4, v (σ j) = u₀ j := by
  obtain ⟨σ, h01, h12, h23⟩ := exists_sort_perm4 v
  let a := v (σ 0)
  let b := v (σ 1)
  let c := v (σ 2)
  let d := v (σ 3)
  have hq' : (a + b + c + d) ^ 2 - 3 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) = 6 := by
    have h := Q4_perm v σ
    rw [hq] at h
    dsimp [Q4, B4, sum4, dot4] at h
    dsimp [a, b, c, d]
    linear_combination h
  have h3d : 3 * d ≤ a + b + c + d := by
    have := hmin (σ 3)
    rw [← sum4_perm v σ] at this
    simpa [sum4, a, b, c, d] using this
  let x := b - a
  let y := c - b
  let z := d - c
  let m := a - y - 2 * z
  have hx : 0 ≤ x := by dsimp [x]; omega
  have hy : 0 ≤ y := by dsimp [y]; omega
  have hz : 0 ≤ z := by dsimp [z]; omega
  have hm : 0 ≤ m := by dsimp [m, x, y, z]; omega
  have hid : 4 * m ^ 2 + 6 * m * x + 12 * m * y + 18 * m * z +
      6 * x * y + 12 * x * z + 6 * y ^ 2 + 24 * y * z + 18 * z ^ 2 = 6 := by
    dsimp [m, x, y, z]
    linear_combination hq'
  have hnn_mx : 0 ≤ m * x := mul_nonneg hm hx
  have hnn_my : 0 ≤ m * y := mul_nonneg hm hy
  have hnn_mz : 0 ≤ m * z := mul_nonneg hm hz
  have hnn_xy : 0 ≤ x * y := mul_nonneg hx hy
  have hnn_xz : 0 ≤ x * z := mul_nonneg hx hz
  have hnn_yz : 0 ≤ y * z := mul_nonneg hy hz
  have hz_sq : 18 * z ^ 2 ≤ 6 := by
    nlinarith only [hid, sq_nonneg m, sq_nonneg y, hnn_mx, hnn_my, hnn_mz, hnn_xy, hnn_xz, hnn_yz]
  have hz0 : z = 0 := by nlinarith only [hz, hz_sq]
  have hy_sq : 6 * y ^ 2 ≤ 6 := by
    nlinarith only [hid, sq_nonneg m, sq_nonneg z, hnn_mx, hnn_my, hnn_mz, hnn_xy, hnn_xz, hnn_yz]
  have hy_le : y ≤ 1 := by nlinarith only [hy, hy_sq]
  have hy1 : y = 1 := by
    rcases (by omega : y = 0 ∨ y = 1) with hy0 | hy1
    · rw [hz0, hy0] at hid
      have hm_sq : 4 * m ^ 2 ≤ 6 := by nlinarith only [hid, hnn_mx]
      have hm_le : m ≤ 1 := by nlinarith only [hm, hm_sq]
      rcases (by omega : m = 0 ∨ m = 1) with hm0 | hm1
      · rw [hm0] at hid; norm_num at hid
      · rw [hm1] at hid; omega
    · exact hy1
  rw [hz0, hy1] at hid
  have hm0 : m = 0 := by nlinarith only [hid, hm, hx, hnn_mx, sq_nonneg m]
  rw [hm0] at hid
  have hx0 : x = 0 := by omega
  have ha : a = 1 := by dsimp [m, x, y, z] at hm0 hx0 hy1 hz0; omega
  have hb : b = 1 := by dsimp [x] at hx0; omega
  have hc : c = 2 := by dsimp [y] at hy1; omega
  have hd : d = 2 := by dsimp [z] at hz0; omega
  refine ⟨σ, fun j => ?_⟩
  rcases four_cases j with rfl | rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc
  · exact hd

private theorem descent_to_u0 :
    ∀ n : ℕ, ∀ v : Vec4, Q4 v = 6 → 0 < sum4 v → (sum4 v).toNat = n →
      ∃ (w : List (Fin 4)) (σ : Equiv.Perm (Fin 4)), after4 u₀ w = v ∘ σ := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro v hq hs hn
    by_cases hstep : ∃ i : Fin 4, sum4 v < 3 * v i
    · obtain ⟨i, hi⟩ := hstep
      let v' := refl4 v i
      have hq' : Q4 v' = 6 := (Q4_refl4 v i).trans hq
      have hs' : 0 < sum4 v' := sum4_refl4_pos hq hs i
      have hlt : sum4 v' < sum4 v := by
        dsimp [v']; rw [sum4_refl4]; omega
      have hn' : (sum4 v').toNat < n := by
        rw [← hn]
        exact (Int.toNat_lt_toNat hs).mpr hlt
      obtain ⟨w, σ, hw⟩ := ih (sum4 v').toNat hn' v' hq' hs' rfl
      refine ⟨(σ⁻¹ i) :: w, σ, ?_⟩
      rw [after4, hw, refl4_comp_perm]
      have hσi : σ (σ⁻¹ i) = i := by simp
      rw [hσi]
      dsimp [v']
      rw [refl4_twice]
    · have hmin : ∀ i : Fin 4, 3 * v i ≤ sum4 v := fun i => by
        by_contra hlt
        exact hstep ⟨i, by omega⟩
      obtain ⟨σ, hσ⟩ := terminal_root_eq_u0 hq hs hmin
      refine ⟨[], σ, ?_⟩
      funext j
      exact (hσ j).symm

/-! ### Part 2C: Embedding into `Fin 5` and height non-vanishing -/

private theorem bridge_bends (w : List (Fin 4)) :
    columnAfter bends (w.map Fin.succ) 0 = -1 ∧
      ∀ j : Fin 4, columnAfter bends (w.map Fin.succ) j.succ = after4 u₀ w j + 1 := by
  induction w with
  | nil =>
    refine ⟨by decide, fun j => ?_⟩
    rcases four_cases j with rfl | rfl | rfl | rfl <;> decide
  | cons i w ih =>
    obtain ⟨h0, hsucc⟩ := ih
    simp only [List.map_cons, columnAfter, after4]
    have hsum : colSum (columnAfter bends (w.map Fin.succ)) = sum4 (after4 u₀ w) + 3 := by
      unfold colSum sum4
      have h1 := hsucc 0
      have h2 := hsucc 1
      have h3 := hsucc 2
      have h4 := hsucc 3
      change columnAfter bends (w.map Fin.succ) 0 +
        columnAfter bends (w.map Fin.succ) (0 : Fin 4).succ +
        columnAfter bends (w.map Fin.succ) (1 : Fin 4).succ +
        columnAfter bends (w.map Fin.succ) (2 : Fin 4).succ +
        columnAfter bends (w.map Fin.succ) (3 : Fin 4).succ = _
      omega
    refine ⟨?_, ?_⟩
    · rw [reflect_off _ (Fin.succ_ne_zero i).symm, h0]
    · intro j
      by_cases hj : j = i
      · subst hj
        rw [reflect_at, hsum, hsucc j]
        simp only [refl4, Function.update_self]
        omega
      · have hj' : j.succ ≠ i.succ := fun heq => hj (Fin.succ_injective _ heq)
        rw [reflect_off _ hj', hsucc j]
        simp only [refl4, Function.update_of_ne hj]

private theorem bridge_heights (w : List (Fin 4)) :
    columnAfter weightedHeights (w.map Fin.succ) 0 = 0 ∧
      ∀ j : Fin 4, columnAfter weightedHeights (w.map Fin.succ) j.succ = after4 h₀ w j := by
  induction w with
  | nil =>
    refine ⟨by decide, fun j => ?_⟩
    rcases four_cases j with rfl | rfl | rfl | rfl <;> decide
  | cons i w ih =>
    obtain ⟨h0, hsucc⟩ := ih
    simp only [List.map_cons, columnAfter, after4]
    have hsum : colSum (columnAfter weightedHeights (w.map Fin.succ)) = sum4 (after4 h₀ w) := by
      unfold colSum sum4
      have h1 := hsucc 0
      have h2 := hsucc 1
      have h3 := hsucc 2
      have h4 := hsucc 3
      change columnAfter weightedHeights (w.map Fin.succ) 0 +
        columnAfter weightedHeights (w.map Fin.succ) (0 : Fin 4).succ +
        columnAfter weightedHeights (w.map Fin.succ) (1 : Fin 4).succ +
        columnAfter weightedHeights (w.map Fin.succ) (2 : Fin 4).succ +
        columnAfter weightedHeights (w.map Fin.succ) (3 : Fin 4).succ = _
      omega
    refine ⟨?_, ?_⟩
    · rw [reflect_off _ (Fin.succ_ne_zero i).symm, h0]
    · intro j
      by_cases hj : j = i
      · subst hj
        rw [reflect_at, hsum, hsucc j]
        simp only [refl4, Function.update_self]
      · have hj' : j.succ ≠ i.succ := fun heq => hj (Fin.succ_injective _ heq)
        rw [reflect_off _ hj', hsucc j]
        simp only [refl4, Function.update_of_ne hj]

private theorem height_zero_forces_dvd {u : ℤ} {v' h : Vec4} {i₀ c : Fin 4}
    (hi₀ : i₀ = 2 ∧ c = 3 ∨ i₀ = 3 ∧ c = 2)
    (hv'i : v' i₀ = u)
    (hQ : Q4 h = -6)
    (hB : B4 v' h = 0)
    (h0m : h 0 % 3 = 1) (h1m : h 1 % 3 = 2) (hcm : h c % 3 = 0)
    (hzero : h i₀ = 0) :
    u ∣ (v' 0 - v' 1) ∨ u ∣ (v' 1 - v' c) ∨ u ∣ (v' c - v' 0) := by
  let k := h c
  let α := h 0 - k
  let β := h 1 - k
  have hQ_eq : α ^ 2 - α * β + β ^ 2 = 3 := by
    have h2 : 2 * (α ^ 2 - α * β + β ^ 2) = 6 := by
      rcases hi₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · dsimp [Q4, B4, sum4, dot4] at hQ
        rw [hzero] at hQ
        dsimp [α, β, k]
        linear_combination -hQ
      · dsimp [Q4, B4, sum4, dot4] at hQ
        rw [hzero] at hQ
        dsimp [α, β, k]
        linear_combination -hQ
    omega
  have hα_bd : -2 ≤ α ∧ α ≤ 2 := by
    have hsq : α ^ 2 ≤ 4 := by
      have : 3 * α ^ 2 ≤ 12 := by nlinarith only [hQ_eq, sq_nonneg (2 * β - α)]
      omega
    constructor <;> nlinarith only [hsq]
  have hβ_bd : -2 ≤ β ∧ β ≤ 2 := by
    have hsq : β ^ 2 ≤ 4 := by
      have : 3 * β ^ 2 ≤ 12 := by nlinarith only [hQ_eq, sq_nonneg (2 * α - β)]
      omega
    constructor <;> nlinarith only [hsq]
  have hαm : α % 3 = 1 := by dsimp [α, k]; omega
  have hβm : β % 3 = 2 := by dsimp [β, k]; omega
  have hcases : (α = 1 ∧ β = -1) ∨ (α = 1 ∧ β = 2) ∨ (α = -2 ∧ β = -1) := by
    rcases (by omega : α = -2 ∨ α = 1) with hα | hα <;>
    rcases (by omega : β = -1 ∨ β = 2) with hβ | hβ
    · exact Or.inr (Or.inr ⟨hα, hβ⟩)
    · rw [hα, hβ] at hQ_eq; norm_num at hQ_eq
    · exact Or.inl ⟨hα, hβ⟩
    · exact Or.inr (Or.inl ⟨hα, hβ⟩)
  rcases hcases with ⟨hα, hβ⟩ | ⟨hα, hβ⟩ | ⟨hα, hβ⟩
  · left
    refine ⟨k, ?_⟩
    have h0e : h 0 = k + 1 := by dsimp [α, k] at hα ⊢; omega
    have h1e : h 1 = k - 1 := by dsimp [β, k] at hβ ⊢; omega
    have h3 : 3 * (v' 0 - v' 1 - u * k) = 0 := by
      rcases hi₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (dsimp [B4, sum4, dot4] at hB; rw [h0e, h1e, hzero, hv'i] at hB; dsimp [k] at hB ⊢; linear_combination -hB)
    omega
  · right; left
    refine ⟨k + 1, ?_⟩
    have h0e : h 0 = k + 1 := by dsimp [α, k] at hα ⊢; omega
    have h1e : h 1 = k + 2 := by dsimp [β, k] at hβ ⊢; omega
    have h3 : 3 * (v' 1 - v' c - u * (k + 1)) = 0 := by
      rcases hi₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (dsimp [B4, sum4, dot4] at hB; rw [h0e, h1e, hzero, hv'i] at hB; dsimp [k] at hB ⊢; linear_combination -hB)
    omega
  · right; right
    refine ⟨k - 1, ?_⟩
    have h0e : h 0 = k - 2 := by dsimp [α, k] at hα ⊢; omega
    have h1e : h 1 = k - 1 := by dsimp [β, k] at hβ ⊢; omega
    have h3 : 3 * (v' c - v' 0 - u * (k - 1)) = 0 := by
      rcases hi₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (dsimp [B4, sum4, dot4] at hB; rw [h0e, h1e, hzero, hv'i] at hB; dsimp [k] at hB ⊢; linear_combination -hB)
    omega

private theorem reverse_dir {b : ℤ} (hb_pos : 0 < b) (hb3 : b ≠ 3)
    (hmod : b % 3 = 0 ∨ b % 3 = 2) : occursOffPlane b := by
  by_cases hb2 : b = 2
  · subst hb2
    exact ⟨[], 1, by decide, by decide⟩
  · have hb5 : 5 ≤ b := by omega
    let u : ℤ := b - 1
    let U : ℕ := u.toNat
    have hUu : (U : ℤ) = u := Int.toNat_of_nonneg (by omega)
    have hU4 : 4 ≤ U := by omega
    have h3ndvd : ¬ (3 ∣ U) := by omega
    obtain ⟨x, y, hconic, hx3, hy3, hndvd⟩ := exists_conic_full U hU4 h3ndvd
    rw [hUu] at hconic hx3
    obtain ⟨t, ht⟩ := hconic
    have hdiv3 : (t + u - 2 * x - y) % 3 = 0 := by
      have hut_mod : (u * t) % 3 = (x ^ 2 + x * y + y ^ 2 + 3) % 3 := by rw [← ht]
      have hu_mod : u % 3 = 1 ∨ u % 3 = 2 := by omega
      rcases hu_mod with hu1 | hu2
      · have hx1 : x % 3 = 1 := by omega
        have hsq : (x ^ 2 + x * y + y ^ 2 + 3) % 3 = 1 := by
          have : (x ^ 2) % 3 = 1 := by rw [sq, Int.mul_emod, hx1]; norm_num
          have : (x * y) % 3 = 0 := by rw [Int.mul_emod, hy3]; norm_num
          have : (y ^ 2) % 3 = 0 := by rw [sq, Int.mul_emod, hy3]; norm_num
          omega
        have : (u * t) % 3 = t % 3 := by rw [Int.mul_emod, hu1]; omega
        omega
      · have hx2 : x % 3 = 2 := by omega
        have hsq : (x ^ 2 + x * y + y ^ 2 + 3) % 3 = 1 := by
          have : (x ^ 2) % 3 = 1 := by rw [sq, Int.mul_emod, hx2]; norm_num
          have : (x * y) % 3 = 0 := by rw [Int.mul_emod, hy3]; norm_num
          have : (y ^ 2) % 3 = 0 := by rw [sq, Int.mul_emod, hy3]; norm_num
          omega
        have : (u * t) % 3 = (2 * (t % 3)) % 3 := by rw [Int.mul_emod, hu2]
        omega
    let u₂ : ℤ := (t + u - 2 * x - y) / 3
    have h3u₂ : 3 * u₂ = t + u - 2 * x - y := by dsimp [u₂]; omega
    let v : Vec4 := ![u, u₂, u₂ + x, u₂ + x + y]
    have hQv : Q4 v = 6 := by
      have h9 : 9 * (Q4 v - 6) = 0 := by
        dsimp [Q4, B4, sum4, dot4, v]
        have hsum_eq : u + u₂ + (u₂ + x) + (u₂ + x + y) = 2 * u + t := by omega
        have h3eq : 3 * u₂ + 2 * x + y = t + u := by omega
        linear_combination 9 * (2 * u + t + (u + u₂ + (u₂ + x) + (u₂ + x + y))) * hsum_eq -
          9 * (3 * u₂ + 2 * x + y + t + u) * h3eq - 18 * ht
      omega
    have ht_pos : 0 < t := by
      have h4pos : 0 < 4 * (x ^ 2 + x * y + y ^ 2 + 3) := by
        nlinarith [sq_nonneg (2 * x + y), sq_nonneg y]
      have : 0 < u * t := by linarith
      nlinarith
    have hsum_pos : 0 < sum4 v := by
      dsimp [sum4, v]
      omega
    obtain ⟨w, σ, hw⟩ := descent_to_u0 (sum4 v).toNat v hQv hsum_pos rfl
    let i₀ : Fin 4 := σ⁻¹ 0
    have hvi₀ : after4 u₀ w i₀ = u := by
      rw [hw]
      simp [i₀, v]
    refine ⟨w.map Fin.succ, i₀.succ, ?_, ?_⟩
    · rw [(bridge_bends w).2 i₀, hvi₀]
      dsimp [u]
      ring
    · rw [(bridge_heights w).2 i₀]
      have hu_mod3 : after4 u₀ w i₀ % 3 = u₀ i₀ % 3 :=
        after4_mod_three u₀ (by decide) w i₀
      have hh_mod3 : ∀ j, after4 h₀ w j % 3 = h₀ j % 3 :=
        after4_mod_three h₀ (by decide) w
      rw [hvi₀] at hu_mod3
      rcases (by omega : u % 3 = 1 ∨ u % 3 = 2) with hu1 | hu2
      · rw [hu1] at hu_mod3
        rcases four_cases i₀ with hi | hi | hi | hi <;>
          rw [hi] at hu_mod3 ⊢
        · have h1 := hh_mod3 0
          have h2 : h₀ 0 % 3 = 1 := by decide
          omega
        · have h1 := hh_mod3 1
          have h2 : h₀ 1 % 3 = 2 := by decide
          omega
        · exfalso
          have h2 : u₀ 2 % 3 = 2 := by decide
          omega
        · exfalso
          have h2 : u₀ 3 % 3 = 2 := by decide
          omega
      · rw [hu2] at hu_mod3
        have hi₀_23 : (i₀ = 2 ∧ (3 : Fin 4) = 3) ∨ (i₀ = 3 ∧ (2 : Fin 4) = 2) := by
          rcases four_cases i₀ with hi | hi | hi | hi
          · exfalso; rw [hi] at hu_mod3
            have : u₀ 0 % 3 = 1 := by decide
            omega
          · exfalso; rw [hi] at hu_mod3
            have : u₀ 1 % 3 = 1 := by decide
            omega
          · exact Or.inl ⟨hi, rfl⟩
          · exact Or.inr ⟨hi, rfl⟩
        intro hzero
        have hQh : Q4 (after4 h₀ w) = -6 := by
          rw [Q4_after4]; decide
        have hBvh : B4 (after4 u₀ w) (after4 h₀ w) = 0 := by
          rw [B4_after4]; decide
        have ⟨hndx, hndy, hndxy⟩ := hndvd (by omega)
        rw [hUu] at hndx hndy hndxy
        have hpair_ndvd : ∀ p q : Fin 4, p ≠ 0 → q ≠ 0 → p ≠ q → ¬ (u ∣ (v p - v q)) := by
          intro p q hp0 hq0 hpq hd
          rcases four_cases p with rfl | rfl | rfl | rfl
          · exact hp0 rfl
          · rcases four_cases q with rfl | rfl | rfl | rfl
            · exact hq0 rfl
            · exact hpq rfl
            · exact hndx (by simpa [v] using dvd_neg.mpr hd)
            · exact hndxy (by
                have h := dvd_neg.mpr hd
                rwa [show -(v 1 - v 3) = x + y by dsimp [v]; ring] at h)
          · rcases four_cases q with rfl | rfl | rfl | rfl
            · exact hq0 rfl
            · exact hndx (by rwa [show v 2 - v 1 = x by dsimp [v]; ring] at hd)
            · exact hpq rfl
            · exact hndy (by
                have h := dvd_neg.mpr hd
                rwa [show -(v 2 - v 3) = y by dsimp [v]; ring] at h)
          · rcases four_cases q with rfl | rfl | rfl | rfl
            · exact hq0 rfl
            · exact hndxy (by rwa [show v 3 - v 1 = x + y by dsimp [v]; ring] at hd)
            · exact hndy (by rwa [show v 3 - v 2 = y by dsimp [v]; ring] at hd)
            · exact hpq rfl
        have hne_i0 : ∀ a : Fin 4, a ≠ i₀ → σ a ≠ 0 := by
          intro a ha h0
          apply ha
          have : a = σ⁻¹ 0 := by rw [← h0]; simp
          exact this
        rcases hi₀_23 with ⟨hi2, _⟩ | ⟨hi3, _⟩
        · have hdvd := height_zero_forces_dvd (i₀ := i₀) (c := 3) (Or.inl ⟨hi2, rfl⟩)
            hvi₀ hQh hBvh (by simpa [h₀] using hh_mod3 0) (by simpa [h₀] using hh_mod3 1)
            (by simpa [h₀] using hh_mod3 3) hzero
          rw [hw] at hdvd
          simp only [Function.comp_apply] at hdvd
          rcases hdvd with h01 | h13 | h30
          · exact hpair_ndvd (σ 0) (σ 1) (hne_i0 0 (by omega)) (hne_i0 1 (by omega))
              (fun h => by have := σ.injective h; omega) h01
          · exact hpair_ndvd (σ 1) (σ 3) (hne_i0 1 (by omega)) (hne_i0 3 (by omega))
              (fun h => by have := σ.injective h; omega) h13
          · exact hpair_ndvd (σ 3) (σ 0) (hne_i0 3 (by omega)) (hne_i0 0 (by omega))
              (fun h => by have := σ.injective h; omega) h30
        · have hdvd := height_zero_forces_dvd (i₀ := i₀) (c := 2) (Or.inr ⟨hi3, rfl⟩)
            hvi₀ hQh hBvh (by simpa [h₀] using hh_mod3 0) (by simpa [h₀] using hh_mod3 1)
            (by simpa [h₀] using hh_mod3 2) hzero
          rw [hw] at hdvd
          simp only [Function.comp_apply] at hdvd
          rcases hdvd with h01 | h12 | h20
          · exact hpair_ndvd (σ 0) (σ 1) (hne_i0 0 (by omega)) (hne_i0 1 (by omega))
              (fun h => by have := σ.injective h; omega) h01
          · exact hpair_ndvd (σ 1) (σ 2) (hne_i0 1 (by omega)) (hne_i0 2 (by omega))
              (fun h => by have := σ.injective h; omega) h12
          · exact hpair_ndvd (σ 2) (σ 0) (hne_i0 2 (by omega)) (hne_i0 0 (by omega))
              (fun h => by have := σ.injective h; omega) h20

end SoddyBowlA046160

theorem OMA.solution : type_of% @OMA.S_oeis_a046160.main := by
  intro b
  exact ⟨SoddyBowlA046160.forward_dir, fun ⟨hp, h3, hm⟩ => SoddyBowlA046160.reverse_dir hp h3 hm⟩

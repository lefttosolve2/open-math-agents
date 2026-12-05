import OMAStatements.S_mo_221238

open OMA.S_mo_221238 Filter Finset Set
open scoped BigOperators Topology

namespace QuadraticBox

private def corner {ι : Type} (s : ι → Bool) (j : ι) : ℝ :=
  if s j then 2 else -2

private theorem corner_abs {ι : Type} (s : ι → Bool) (j : ι) : |corner s j| = 2 := by
  cases h : s j <;> norm_num [corner, h]

private theorem pair_le_horizontalSq {ι : Type} [Fintype ι] {j k : ι} (hjk : j ≠ k)
    (x a : ι → ℝ) : (x j-a j)^2+(x k-a k)^2 ≤ horizontalSq x a := by
  classical
  calc
    _ = ∑ i ∈ ({j,k} : Finset ι), (x i-a i)^2 := by simp [hjk]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sq_nonneg _)

private theorem close_corner_unique {ι : Type} [Fintype ι]
    (hι : 1 < Fintype.card ι) (a : ι → ℝ) (ha : ∀ j, |a j| < 2)
    (s₁ s₂ : ι → Bool) (h₁ : horizontalSq (corner s₁) a ≤ 4)
    (h₂ : horizontalSq (corner s₂) a ≤ 4) : s₁ = s₂ := by
  have close (s : ι → Bool) (hs : horizontalSq (corner s) a ≤ 4) (j : ι) :
      |corner s j-a j| < 2 := by
    obtain ⟨k, hkj⟩ := Fintype.exists_ne_of_one_lt_card hι j
    have hn : corner s k-a k ≠ 0 := by
      intro h
      have hcontra : |corner s k| < 2 := (sub_eq_zero.mp h).symm ▸ ha k
      rw [corner_abs] at hcontra
      exact (lt_irrefl _ hcontra)
    have hp := (pair_le_horizontalSq hkj.symm (corner s) a).trans hs
    have hk := sq_pos_of_ne_zero hn
    have hsquare : (corner s j-a j)^2 < 4 := by linarith
    exact (abs_lt).2 ⟨by nlinarith, by nlinarith⟩
  funext j
  have hleft := abs_lt.mp (close s₁ h₁ j)
  have hright := abs_lt.mp (close s₂ h₂ j)
  cases hs₁ : s₁ j <;> cases hs₂ : s₂ j <;>
    simp_all only [corner, Bool.false_eq_true, if_false, if_true, Bool.true_eq_false] <;> linarith

private theorem find_corner {ι κ β : Type} [Fintype ι] [Fintype κ] [Fintype β]
    (hι : 1 < Fintype.card ι) (hcard : Fintype.card κ < Fintype.card β)
    (a : κ → ι → ℝ) (ha : ∀ i j, |a i j| < 2)
    (face : β → ι → Bool) (hface : Function.Injective face) :
    ∃ s : β, ∀ i, 4 < horizontalSq (corner (face s)) (a i) := by
  classical
  by_contra! h
  choose row hrow using h
  have hinj : Function.Injective row := by
    intro s₁ s₂ hsame
    apply hface
    apply close_corner_unique hι (a (row s₁)) (ha (row s₁)) _ _ (hrow s₁)
    rw [hsame]
    exact hrow s₂
  exact hcard.not_ge (Fintype.card_le_of_injective _ hinj)

private theorem move_inside {ι κ : Type} [Fintype ι] [Finite κ]
    (s : ι → Bool) (a : κ → ι → ℝ) (hfar : ∀ i, 4 < horizontalSq (corner s) (a i)) :
    ∃ x : ι → ℝ, (∀ j, |x j| < 2) ∧ ∀ i, 4 < horizontalSq x (a i) := by
  have hnear (i : κ) : ∀ᶠ r in 𝓝 (1:ℝ),
      4 < horizontalSq (fun j => r*corner s j) (a i) := by
    have hc : Continuous (fun r : ℝ => horizontalSq (fun j => r*corner s j) (a i)) := by
      unfold horizontalSq
      apply continuous_finsetSum
      intro j _
      exact ((continuous_id.mul continuous_const).sub continuous_const).pow 2
    have h := hc.continuousAt.eventually_const_lt (show
        4 < horizontalSq (fun j => (1:ℝ)*corner s j) (a i) by simpa using hfar i)
    exact h
  have hnear' : ∀ᶠ r in 𝓝[<] (1:ℝ),
      ∀ i, 4 < horizontalSq (fun j => r*corner s j) (a i) :=
    (eventually_all.2 hnear).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ r in 𝓝[<] (1:ℝ), 0 < r :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0:ℝ) < 1))
  have hlt : ∀ᶠ r in 𝓝[<] (1:ℝ), r < 1 := self_mem_nhdsWithin
  obtain ⟨r, hr, hr', h⟩ := (hpos.and (hlt.and hnear')).exists
  refine ⟨fun j => r*corner s j, fun j => ?_, h⟩
  rw [abs_mul, abs_of_pos hr, corner_abs]
  linarith

private theorem more_corners (m : ℕ) (hm : 2 ≤ m) : m+1 < 2^m := by
  have h (n : ℕ) : n+3 < 2^(n+2) := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [show n+1+2=n+2+1 by omega, pow_succ]
      omega
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
  simpa only [Nat.add_comm 2 n, Nat.add_assoc] using h n

private theorem all_objectives (m k : ℕ) (hm : 2 ≤ m) (hk : k < 2^m)
    (a : Fin k → Fin m → ℝ) (b : Fin k → ℝ) (ha : ∀ i j, |a i j| < 2) :
    ∃ x : Fin m → ℝ, ∀ t : ℝ, 0 < t → t < 2 → feasible a b x t := by
  have hι : 1 < Fintype.card (Fin m) := by simp; omega
  have hcard : Fintype.card (Fin k) < Fintype.card (Fin m → Bool) := by
    simpa [Fintype.card_fun] using hk
  obtain ⟨s, hs⟩ := find_corner hι hcard a ha id Function.injective_id
  obtain ⟨x, hbox, hsep⟩ := move_inside s a hs
  exact ⟨x, fun t ht ht' => ⟨hbox, ht, ht', fun i =>
    (hsep i).le.trans (le_add_of_nonneg_right (sq_nonneg (t-b i)))⟩⟩

private theorem objective_projection (m : ℕ) (hm : 2 ≤ m)
    (a : Fin (m+1) → Fin m → ℝ) (b : Fin (m+1) → ℝ) (ha : ∀ i j, |a i j| < 2) :
    {t : ℝ | ∃ x, feasible a b x t} = Set.Ioo 0 2 ∧
    IsGLB {t : ℝ | ∃ x, feasible a b x t} 0 := by
  obtain ⟨x, hx⟩ := all_objectives m (m+1) hm (more_corners m hm) a b ha
  have h : {t : ℝ | ∃ x, feasible a b x t} = Set.Ioo 0 2 := by
    ext t
    constructor
    · rintro ⟨_, hy⟩
      exact ⟨hy.2.1, hy.2.2.1⟩
    · intro ht
      exact ⟨x, hx t ht.1 ht.2⟩
  refine ⟨h, ?_⟩
  rw [h]
  exact isGLB_Ioo (by norm_num)

private theorem boundary_rows (n : ℕ) (hn : 1 ≤ n)
    (a : Fin n → Option (Fin n) → ℝ) (b : Fin n → ℝ) (ha : ∀ i j, |a i j| < 2) :
    ∃ x : Option (Fin n) → ℝ, ∀ t : ℝ, 0 < t → t < 2 → feasible a b x t ∧
      4 ≤ horizontalSq x (fun _ => 0)+t^2 ∧
      4 ≤ horizontalSq x (fun j => if j = none then 2 else 0)+t^2 := by
  classical
  let face (s : Fin n → Bool) (j : Option (Fin n)) : Bool := j.elim false s
  have hface : Function.Injective face := by
    intro s₁ s₂ h
    funext j
    exact congrFun h (some j)
  have hα : 1 < Fintype.card (Option (Fin n)) := by simp; omega
  have hcard : Fintype.card (Fin n) < Fintype.card (Fin n → Bool) := by
    simpa [Fintype.card_fun] using n.lt_two_pow_self
  obtain ⟨s, hs⟩ := find_corner hα hcard a ha face hface
  let s' := face s
  let j₀ : Fin n := ⟨0, by omega⟩
  let z : Option (Fin n) → ℝ := fun _ => 0
  let e : Option (Fin n) → ℝ := fun j => if j = none then 2 else 0
  have hzero : 4 < horizontalSq (corner s') z := by
    have hne : (none : Option (Fin n)) ≠ some j₀ := by simp
    have hpair := pair_le_horizontalSq hne (corner s') z
    have h1 : (corner s' none-z none)^2 = 4 := by
      norm_num [corner, s', face, z]
    have h2 : (corner s' (some j₀)-z (some j₀))^2 = 4 := by
      cases h : s j₀ <;> norm_num [corner, s', face, z, h]
    rw [h1, h2] at hpair
    linarith
  have hboundary : 4 < horizontalSq (corner s') e := by
    have hsingle : (corner s' none-e none)^2 ≤ horizontalSq (corner s') e :=
      single_le_sum (f := fun j => (corner s' j-e j)^2)
        (fun j _ => sq_nonneg _) (mem_univ none)
    have h' : (corner s' none-e none)^2 = 16 := by
      norm_num [corner, s', face, e]
    rw [h'] at hsingle
    linarith
  let A : Option (Option (Fin n)) → Option (Fin n) → ℝ :=
    fun i => i.elim z (fun o => o.elim e a)
  have hA (i : Option (Option (Fin n))) : 4 < horizontalSq (corner s') (A i) := by
    rcases i with _ | (_ | i)
    · exact hzero
    · exact hboundary
    · exact hs i
  obtain ⟨x, hbox, hsep⟩ := move_inside s' A hA
  refine ⟨x, fun t ht ht' => ⟨⟨hbox, ht, ht', fun i => ?_⟩, ?_, ?_⟩⟩
  · exact (hsep (some (some i))).le.trans (le_add_of_nonneg_right (sq_nonneg (t-b i)))
  · exact (hsep none).le.trans (le_add_of_nonneg_right (sq_nonneg t))
  · exact (hsep (some none)).le.trans (le_add_of_nonneg_right (sq_nonneg t))

private theorem dimension_one (z t : ℝ) (hz : |z| < 2) (ht : 0 < t) (_ : t < 2) :
    4 ≤ (t-z)^2 ↔ z+2 ≤ t := by
  have hpos : -2 < t-z := by linarith [(abs_lt.mp hz).2]
  constructor
  · intro h
    by_contra! hh
    have hneg : t-z < 2 := by linarith
    nlinarith [mul_pos (show 0 < (t-z)+2 by linarith) (show 0 < 2-(t-z) by linarith)]
  · intro h
    nlinarith [mul_nonneg (show 0 ≤ (t-z)+2 by linarith) (show 0 ≤ (t-z)-2 by linarith)]

private theorem outside_interval (a b t x : ℝ) :
    4 ≤ (x-a)^2+(t-b)^2 ↔ x ≤ a-sliceRadius t b ∨ a+sliceRadius t b ≤ x := by
  let r := sliceRadius t b
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hs : r^2 = max 0 (4-(t-b)^2) := Real.sq_sqrt (le_max_left _ _)
  have h : 4 ≤ (x-a)^2+(t-b)^2 ↔ r^2 ≤ (x-a)^2 := by
    rw [hs, max_le_iff]
    exact ⟨fun h => ⟨sq_nonneg _, by linarith⟩, fun h => by linarith [h.2]⟩
  change 4 ≤ (x-a)^2+(t-b)^2 ↔ x ≤ a-r ∨ a+r ≤ x
  rw [h, sq_le_sq, abs_of_nonneg hr]
  constructor
  · intro hdist
    by_cases hl : x ≤ a-r
    · exact Or.inl hl
    right
    by_contra! hu
    exact hdist.not_gt (abs_lt.2 ⟨by linarith, by linarith⟩)
  · intro hx
    by_contra! hbad
    obtain ⟨hl, hu⟩ := abs_lt.mp hbad
    rcases hx with hx | hx <;> linarith

private theorem between_in_box (p q : ℝ) :
    (∃ x : ℝ, |x| < 2 ∧ p ≤ x ∧ x ≤ q) ↔ p ≤ q ∧ p < 2 ∧ -2 < q := by
  constructor
  · rintro ⟨x, hx, hpx, hxq⟩
    exact ⟨hpx.trans hxq, hpx.trans_lt (abs_lt.mp hx).2, (abs_lt.mp hx).1.trans_le hxq⟩
  · rintro ⟨hpq, hp, hq⟩
    by_cases hq' : q < 2
    · exact ⟨q, abs_lt.2 ⟨hq, hq'⟩, hpq, le_rfl⟩
    by_cases hp' : -2 < p
    · exact ⟨p, abs_lt.2 ⟨hp', hp⟩, le_rfl, hpq⟩
    exact ⟨0, by norm_num, by linarith, by linarith⟩

private theorem dimension_two_general (a₀ b₀ a₁ b₁ t : ℝ) :
    let l₀ := a₀-sliceRadius t b₀
    let r₀ := a₀+sliceRadius t b₀
    let l₁ := a₁-sliceRadius t b₁
    let r₁ := a₁+sliceRadius t b₁
    (∃ x : ℝ, |x| < 2 ∧ 4 ≤ (x-a₀)^2+(t-b₀)^2 ∧ 4 ≤ (x-a₁)^2+(t-b₁)^2) ↔
    (-2 < min l₀ l₁) ∨ (r₀ ≤ l₁ ∧ r₀ < 2 ∧ -2 < l₁) ∨
      (r₁ ≤ l₀ ∧ r₁ < 2 ∧ -2 < l₀) ∨ (max r₀ r₁ < 2) := by
  intro l₀ r₀ l₁ r₁
  constructor
  · rintro ⟨x, hx, h₀, h₁⟩
    rcases (outside_interval a₀ b₀ t x).mp h₀ with hl₀ | hr₀ <;>
      rcases (outside_interval a₁ b₁ t x).mp h₁ with hl₁ | hr₁
    · exact Or.inl ((abs_lt.mp hx).1.trans_le (le_min hl₀ hl₁))
    · exact Or.inr (Or.inr (Or.inl ((between_in_box r₁ l₀).mp ⟨x, hx, hr₁, hl₀⟩)))
    · exact Or.inr (Or.inl ((between_in_box r₀ l₁).mp ⟨x, hx, hr₀, hl₁⟩))
    · exact Or.inr (Or.inr (Or.inr ((max_le hr₀ hr₁).trans_lt (abs_lt.mp hx).2)))
  · rintro (h | h | h | h)
    · obtain ⟨x, hx, _, hmin⟩ := (between_in_box (-2) (min l₀ l₁)).mpr ⟨h.le, by norm_num, h⟩
      exact ⟨x, hx, (outside_interval _ _ _ _).mpr (Or.inl (hmin.trans (min_le_left _ _))),
        (outside_interval _ _ _ _).mpr (Or.inl (hmin.trans (min_le_right _ _)))⟩
    · obtain ⟨x, hx, h₀, h₁⟩ := (between_in_box r₀ l₁).mpr h
      exact ⟨x, hx, (outside_interval _ _ _ _).mpr (Or.inr h₀),
        (outside_interval _ _ _ _).mpr (Or.inl h₁)⟩
    · obtain ⟨x, hx, h₁, h₀⟩ := (between_in_box r₁ l₀).mpr h
      exact ⟨x, hx, (outside_interval _ _ _ _).mpr (Or.inl h₀),
        (outside_interval _ _ _ _).mpr (Or.inr h₁)⟩
    · obtain ⟨x, hx, hmax, _⟩ := (between_in_box (max r₀ r₁) 2).mpr ⟨h.le, h, by norm_num⟩
      exact ⟨x, hx, (outside_interval _ _ _ _).mpr (Or.inr ((le_max_left _ _).trans hmax)),
        (outside_interval _ _ _ _).mpr (Or.inr ((le_max_right _ _).trans hmax))⟩

private theorem dimension_two (t : ℝ) (ht : 0 < t) (ht' : t < 2) :
    ((∃ x : ℝ, |x| < 2 ∧ 4 ≤ (x+(1/2:ℝ))^2+t^2 ∧ 4 ≤ (x-(1/2:ℝ))^2+t^2)
      ↔ Real.sqrt 7/2 < t) := by
  have hs : (Real.sqrt 7)^2 = 7 := Real.sq_sqrt (by norm_num)
  have hs₀ : 0 ≤ Real.sqrt 7 := Real.sqrt_nonneg _
  constructor
  · rintro ⟨x, hx, hleft, hright⟩
    have hx := abs_lt.mp hx
    have htsq : 7/4 < t^2 := by
      rcases le_or_gt 0 x with h | h
      · have h' : (x-(1/2:ℝ))^2 < 9/4 := by
          nlinarith [mul_pos (show 0 < 2-x by linarith) (show 0 < x+1 by linarith)]
        linarith
      · have h' : (x+(1/2:ℝ))^2 < 9/4 := by
          nlinarith [mul_pos (show 0 < x+2 by linarith) (show 0 < 1-x by linarith)]
        linarith
    by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ Real.sqrt 7/2-t by linarith)
      (show 0 ≤ Real.sqrt 7/2+t by positivity)]
  · intro h
    have htsq : 7/4 < t^2 := by
      nlinarith [mul_pos (show 0 < t-Real.sqrt 7/2 by linarith)
        (show 0 < t+Real.sqrt 7/2 by positivity)]
    let r := Real.sqrt (4-t^2)
    have hr₀ : 0 ≤ r := Real.sqrt_nonneg _
    have hfour := mul_pos (show 0 < 2-t by linarith) (show 0 < 2+t by positivity)
    have hr : r^2 = 4-t^2 := Real.sq_sqrt (by nlinarith)
    have hr' : r < 3/2 := by
      by_contra! hr'
      nlinarith [mul_nonneg (show 0 ≤ r-3/2 by linarith) (show 0 ≤ r+3/2 by positivity)]
    refine ⟨1/2+r, abs_lt.2 ⟨by linarith, by linarith⟩, ?_, ?_⟩ <;> nlinarith

end QuadraticBox

theorem OMA.solution : type_of% @OMA.S_mo_221238.main :=
  ⟨QuadraticBox.all_objectives, QuadraticBox.objective_projection, QuadraticBox.boundary_rows,
    QuadraticBox.dimension_one, QuadraticBox.dimension_two_general, QuadraticBox.dimension_two⟩

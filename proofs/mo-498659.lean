import OMAStatements.S_mo_498659

-- Complete each segment with at least two grid points to a line modulo three.
namespace OMA.Mo498659

open Finset

abbrev Grid (k : ℕ) := Fin k → ZMod 3
abbrev Space (k : ℕ) := Fin k → ℝ

def coord (a : ZMod 3) : ℝ := a.val
def point {k : ℕ} (a : Grid k) : Space k := fun i => coord (a i)

theorem residue_cases (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  have hb := ZMod.val_lt a
  have ha := (ZMod.natCast_zmod_val a).symm
  rcases (show a.val = 0 ∨ a.val = 1 ∨ a.val = 2 by omega) with h | h | h
  · exact Or.inl (by simpa only [h, Nat.cast_zero] using ha)
  · exact Or.inr (Or.inl (by simpa only [h, Nat.cast_one] using ha))
  · exact Or.inr (Or.inr (by simpa only [h, Nat.cast_ofNat] using ha))

@[simp] theorem coord_zero : coord 0 = 0 := by simp [coord]
@[simp] theorem coord_one : coord 1 = 1 := by exact Nat.cast_one
@[simp] theorem coord_two : coord 2 = 2 := rfl

theorem coord_injective : Function.Injective coord := by
  intro a b h
  change (a.val : ℝ) = (b.val : ℝ) at h
  have hval : a.val = b.val := by exact_mod_cast h
  simpa only [ZMod.natCast_zmod_val] using congrArg (fun x : ℕ => (x : ZMod 3)) hval

theorem point_injective {k : ℕ} : Function.Injective (point (k := k)) :=
  fun _ _ h => funext fun i => coord_injective (congrFun h i)

noncomputable def hits {k : ℕ} (u v : Space k) : Finset (Grid k) := by
  classical
  exact univ.filter (fun a => point a ∈ segment ℝ u v)

@[simp] theorem mem_hits {k : ℕ} {u v : Space k} {a : Grid k} :
    a ∈ hits u v ↔ point a ∈ segment ℝ u v := by
  classical
  simp [hits]

theorem param {k : ℕ} {u v x : Space k} (h : x ∈ segment ℝ u v) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ i, x i = u i + t * (v i - u i) := by
  rw [segment_eq_image] at h
  rcases h with ⟨t, ⟨ht₀, ht₁⟩, ht⟩
  refine ⟨t, ht₀, ht₁, fun i => ?_⟩
  have hi := congrFun ht i
  change (1-t) * u i + t * v i = x i at hi
  linarith

theorem oriented {k : ℕ} {u v x y : Space k} (a b : ℝ) (ha : 0 ≤ a)
    (hb : b ≤ 1) (hab : a < b) (hx : ∀ i, x i = u i + a * (v i - u i))
    (hy : ∀ i, y i = u i + b * (v i - u i)) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧
      (∀ i, u i = x i - s * (y i - x i)) ∧
      (∀ i, v i = y i + t * (y i - x i)) := by
  have h : 0 < b - a := sub_pos.mpr hab
  refine ⟨a / (b-a), (1-b) / (b-a), div_nonneg ha h.le,
    div_nonneg (sub_nonneg.mpr hb) h.le, ?_, ?_⟩
  · intro i
    rw [hx i, hy i]
    field_simp
    ring
  · intro i
    rw [hx i, hy i]
    field_simp
    ring

theorem order_pair {k : ℕ} {u v : Space k} {a b : Grid k}
    (ha : a ∈ hits u v) (hb : b ∈ hits u v) (hne : a ≠ b) :
    ∃ x y : Grid k, x ∈ hits u v ∧ y ∈ hits u v ∧ x ≠ y ∧
      ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧
        (∀ i, u i = coord (x i) - s * (coord (y i) - coord (x i))) ∧
        (∀ i, v i = coord (y i) + t * (coord (y i) - coord (x i))) := by
  obtain ⟨α, hα₀, hα₁, hα⟩ := param (mem_hits.mp ha)
  obtain ⟨β, hβ₀, hβ₁, hβ⟩ := param (mem_hits.mp hb)
  rcases lt_trichotomy α β with h | h | h
  · exact ⟨a, b, ha, hb, hne, oriented α β hα₀ hβ₁ h hα hβ⟩
  · exact (hne (point_injective (funext (fun i => by rw [hα i, hβ i, h])))).elim
  · exact ⟨b, a, hb, ha, hne.symm, oriented β α hβ₀ hα₁ h hβ hα⟩

theorem vary {k : ℕ} {a b : Grid k} (h : a ≠ b) : ∃ i, a i ≠ b i := by
  contrapose! h
  exact funext h

noncomputable def completion {k : ℕ} (a b : Grid k) : Finset (Grid k) :=
  univ.image fun t : ZMod 3 => a + t • (b-a)

theorem mem_completion {k : ℕ} {a b x : Grid k} :
    x ∈ completion a b ↔ ∃ t : ZMod 3, ∀ i, x i = a i + t * (b i - a i) := by
  simp only [completion, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, fun _ => rfl⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, funext fun i => (ht i).symm⟩

theorem completion_card {k : ℕ} {a b : Grid k} (h : a ≠ b) :
    (completion a b).card = 3 := by
  obtain ⟨i, hi⟩ := vary h
  rw [completion, card_image_of_injective]
  · simp [ZMod.card]
  · intro s t hst
    have h₁ : a i + s * (b i - a i) = a i + t * (b i - a i) := congrFun hst i
    exact mul_right_cancel₀ (sub_ne_zero.mpr hi.symm) (add_left_cancel h₁)

theorem left_completion {k : ℕ} (a b : Grid k) : a ∈ completion a b :=
  mem_completion.mpr ⟨0, by simp⟩

theorem right_completion {k : ℕ} (a b : Grid k) : b ∈ completion a b :=
  mem_completion.mpr ⟨1, by intro i; ring⟩

def integerCoord (a : ZMod 3) : ℤ := a.val

@[simp] theorem integerCoord_real (a : ZMod 3) : (integerCoord a : ℝ) = coord a := by
  simp [integerCoord, coord]

@[simp] theorem integerCoord_mod (a : ZMod 3) : (integerCoord a : ZMod 3) = a := by
  simp [integerCoord]

theorem completion_of_minors {k : ℕ} {a b x : Grid k} {i : Fin k}
    (hi : a i ≠ b i)
    (h : ∀ j, (x j - a j) * (b i - a i) = (x i - a i) * (b j - a j)) :
    x ∈ completion a b := by
  have hn : b i - a i ≠ 0 := sub_ne_zero.mpr hi.symm
  refine mem_completion.mpr ⟨(x i - a i) / (b i - a i), fun j => ?_⟩
  apply (mul_right_cancel₀ hn)
  field_simp
  linear_combination h j

theorem completion_of_real_minors {k : ℕ} {a b x : Grid k} (hne : a ≠ b)
    (h : ∀ i j, (coord (x j) - coord (a j)) * (coord (b i) - coord (a i)) =
      (coord (x i) - coord (a i)) * (coord (b j) - coord (a j))) :
    x ∈ completion a b := by
  obtain ⟨i, hi⟩ := vary hne
  apply completion_of_minors hi
  intro j
  have hz : (integerCoord (x j) - integerCoord (a j)) *
      (integerCoord (b i) - integerCoord (a i)) =
      (integerCoord (x i) - integerCoord (a i)) *
      (integerCoord (b j) - integerCoord (a j)) := by
    exact_mod_cast (show
      ((integerCoord (x j) : ℝ) - (integerCoord (a j) : ℝ)) *
        ((integerCoord (b i) : ℝ) - (integerCoord (a i) : ℝ)) =
      ((integerCoord (x i) : ℝ) - (integerCoord (a i) : ℝ)) *
        ((integerCoord (b j) : ℝ) - (integerCoord (a j) : ℝ)) by simpa using h i j)
  simpa using congrArg (Int.castRingHom (ZMod 3)) hz

theorem hits_subset_completion {k : ℕ} {u v : Space k} {a b : Grid k}
    (ha : a ∈ hits u v) (hb : b ∈ hits u v) (hne : a ≠ b) :
    hits u v ⊆ completion a b := by
  intro x hx
  obtain ⟨α, _, _, hα⟩ := param (mem_hits.mp ha)
  obtain ⟨β, _, _, hβ⟩ := param (mem_hits.mp hb)
  obtain ⟨γ, _, _, hγ⟩ := param (mem_hits.mp hx)
  apply completion_of_real_minors hne
  intro i j
  change (point x j - point a j) * (point b i - point a i) =
    (point x i - point a i) * (point b j - point a j)
  rw [hα i, hα j, hβ i, hβ j, hγ i, hγ j]
  ring

-- These certificates cover the two-coordinate turns whose determinant
-- vanishes modulo three but is nonzero over the integers.
abbrev Square := Fin 3 × Fin 3

def difference (a b : Square) : ℤ × ℤ :=
  ((a.1.val : ℤ) - b.1.val, (a.2.val : ℤ) - b.2.val)

def det (d e : ℤ × ℤ) : ℤ := d.1 * e.2 - d.2 * e.1

abbrev badTurn (a b c f : Square) : Prop :=
  let d := difference b a
  let e := difference f c
  let q := difference a c
  let D := det d e
  let L := det q e
  let M := det q d
  D ≠ 0 → D % 3 = 0 → 0 ≤ D * L → 0 ≤ D * M → L = 0 ∧ M = 0

theorem badTurn_00 : ∀ b c f : Square, badTurn (0, 0) b c f := by decide

theorem badTurn_01 : ∀ b c f : Square, badTurn (0, 1) b c f := by decide

theorem badTurn_02 : ∀ b c f : Square, badTurn (0, 2) b c f := by decide

theorem badTurn_10 : ∀ b c f : Square, badTurn (1, 0) b c f := by decide

theorem badTurn_11 : ∀ b c f : Square, badTurn (1, 1) b c f := by decide

theorem badTurn_12 : ∀ b c f : Square, badTurn (1, 2) b c f := by decide

theorem badTurn_20 : ∀ b c f : Square, badTurn (2, 0) b c f := by decide

theorem badTurn_21 : ∀ b c f : Square, badTurn (2, 1) b c f := by decide

theorem badTurn_22 : ∀ b c f : Square, badTurn (2, 2) b c f := by decide

theorem badTurn_all (a b c f : Square) : badTurn a b c f := by
  rcases a with ⟨a₀, a₁⟩
  fin_cases a₀ <;> fin_cases a₁
  · exact badTurn_00 b c f
  · exact badTurn_01 b c f
  · exact badTurn_02 b c f
  · exact badTurn_10 b c f
  · exact badTurn_11 b c f
  · exact badTurn_12 b c f
  · exact badTurn_20 b c f
  · exact badTurn_21 b c f
  · exact badTurn_22 b c f

theorem completion_intersects {k : ℕ} {a b c f : Grid k} {v : Space k} {s t : ℝ}
    (hab : a ≠ b) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h1 : ∀ i, v i = coord (a i) - s * (coord (b i) - coord (a i)))
    (h2 : ∀ i, v i = coord (c i) - t * (coord (f i) - coord (c i))) :
    (completion a b ∩ completion c f).Nonempty := by
  let d (i : Fin k) := integerCoord (b i) - integerCoord (a i)
  let e (i : Fin k) := integerCoord (f i) - integerCoord (c i)
  let q (i : Fin k) := integerCoord (a i) - integerCoord (c i)
  let D i j := det (d i, d j) (e i, e j)
  let L i j := det (q i, q j) (e i, e j)
  let M i j := det (q i, q j) (d i, d j)
  have hr (i : Fin k) : (q i : ℝ) = s * (d i : ℝ) - t * (e i : ℝ) := by
    simp [q, d, e]
    linarith [h1 i, h2 i]
  have hl (i j : Fin k) : (L i j : ℝ) = s * (D i j : ℝ) := by
    dsimp [L, D, det]
    push_cast
    rw [hr i, hr j]
    ring
  have hm (i j : Fin k) : (M i j : ℝ) = t * (D i j : ℝ) := by
    dsimp [M, D, det]
    push_cast
    rw [hr i, hr j]
    ring
  by_cases hn : ∃ i j, (D i j : ZMod 3) ≠ 0
  · obtain ⟨i, j, hj⟩ := hn
    let δ : ZMod 3 := D i j
    let l₀ : ZMod 3 := L i j
    let m₀ : ZMod 3 := M i j
    let x : Grid k := fun a₀ => a a₀ - (l₀ / δ) * (b a₀ - a a₀)
    have hx (l : Fin k) : x l = c l + (-(m₀ / δ)) * (f l - c l) := by
      have hz : D i j * q l = L i j * d l - M i j * e l := by
        exact_mod_cast (show (D i j : ℝ) * (q l : ℝ) =
          (L i j : ℝ) * (d l : ℝ) - (M i j : ℝ) * (e l : ℝ) by
          rw [hl, hm, hr]
          ring)
      have hzmod : δ * (a l - c l) = l₀ * (b l - a l) - m₀ * (f l - c l) := by
        simpa [q, d, e] using congrArg (fun z : ℤ => (z : ZMod 3)) hz
      dsimp [x]
      field_simp [show δ ≠ 0 from hj]
      linear_combination hzmod
    refine ⟨x, mem_inter.mpr ⟨?_, mem_completion.mpr ⟨-(m₀ / δ), hx⟩⟩⟩
    exact mem_completion.mpr ⟨-(l₀ / δ), fun l => by dsimp [x]; ring⟩
  · push Not at hn
    by_cases hp : ∃ i j, D i j ≠ 0
    · obtain ⟨i, j, hij⟩ := hp
      let square (a : Grid k) : Square :=
        (⟨(a i).val, ZMod.val_lt _⟩, ⟨(a j).val, ZMod.val_lt _⟩)
      have hD : D i j % 3 = 0 := Int.emod_eq_zero_of_dvd
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (hn i j))
      have hL : 0 ≤ D i j * L i j := by
        exact_mod_cast (show 0 ≤ (D i j : ℝ) * (L i j : ℝ) by
          rw [hl]
          nlinarith [mul_nonneg hs (sq_nonneg (D i j : ℝ))])
      have hM : 0 ≤ D i j * M i j := by
        exact_mod_cast (show 0 ≤ (D i j : ℝ) * (M i j : ℝ) by
          rw [hm]
          nlinarith [mul_nonneg ht (sq_nonneg (D i j : ℝ))])
      obtain ⟨hL0, hM0⟩ := badTurn_all (square a) (square b) (square c) (square f)
        hij hD hL hM
      change L i j = 0 at hL0
      change M i j = 0 at hM0
      have hDr : (D i j : ℝ) ≠ 0 := by exact_mod_cast hij
      have hs0 : s = 0 := (mul_eq_zero.mp (by simpa [hL0] using (hl i j).symm)).resolve_right hDr
      have ht0 : t = 0 := (mul_eq_zero.mp (by simpa [hM0] using (hm i j).symm)).resolve_right hDr
      have heq : a = c := by
        apply point_injective
        funext l
        simpa [hs0, ht0, point] using (h1 l).symm.trans (h2 l)
      exact ⟨c, mem_inter.mpr ⟨by rw [← heq]; exact left_completion a b, left_completion c f⟩⟩
    · push Not at hp
      refine ⟨c, mem_inter.mpr ⟨completion_of_real_minors hab ?_, left_completion c f⟩⟩
      intro i j
      have hDr : (d i : ℝ) * (e j : ℝ) - (d j : ℝ) * (e i : ℝ) = 0 := by
        exact_mod_cast hp i j
      have hq : (q i : ℝ) * (d j : ℝ) = (q j : ℝ) * (d i : ℝ) := by
        rw [hr i, hr j]
        linear_combination t * hDr
      have hq' : (q j : ℝ) * (d i : ℝ) = (q i : ℝ) * (d j : ℝ) := hq.symm
      simp [d, q] at hq'
      linear_combination -hq'

theorem completion_subset {k : ℕ} {a b x y : Grid k}
    (hx : x ∈ completion a b) (hy : y ∈ completion a b) :
    completion x y ⊆ completion a b := by
  intro w hw
  obtain ⟨s, hs⟩ := mem_completion.mp hx
  obtain ⟨t, ht⟩ := mem_completion.mp hy
  obtain ⟨r, hr⟩ := mem_completion.mp hw
  refine mem_completion.mpr ⟨s + r * (t-s), fun i => ?_⟩
  rw [hr i, hs i, ht i]
  ring

-- An interior start forces the first grid point of the first rich segment
-- to be the center. Its other grid point controls the following turn.
theorem first_center_coord {x y : ZMod 3} {u s : ℝ} (hs : 0 ≤ s)
    (hu : 0 < u ∧ u < 2) (h : u = coord x - s * (coord y - coord x)) :
    x = 1 := by
  rcases residue_cases x with rfl | rfl | rfl
  all_goals rcases residue_cases y with rfl | rfl | rfl
  all_goals simp only [coord_zero, coord_one, coord_two] at h
  all_goals first | rfl | exfalso; linarith [hu.1, hu.2]

theorem coord_injective_on_hits {k : ℕ} {u v : Space k} {i : Fin k}
    (hi : u i ≠ v i) {a b : Grid k} (ha : a ∈ hits u v) (hb : b ∈ hits u v)
    (h : a i = b i) : a = b := by
  obtain ⟨s, _, _, hs⟩ := param (mem_hits.mp ha)
  obtain ⟨t, _, _, ht⟩ := param (mem_hits.mp hb)
  have he : point a i = point b i := congrArg coord h
  rw [hs i, ht i] at he
  have hst := mul_right_cancel₀ (sub_ne_zero.mpr hi.symm) (add_left_cancel he)
  apply point_injective
  exact funext fun j => by rw [hs j, ht j, hst]

theorem hits_subset_first_pair {k : ℕ} {u v : Space k} {x y : Grid k}
    (hx : x ∈ hits u v) (hy : y ∈ hits u v) (hne : x ≠ y)
    (hu : ∀ i, 0 < u i ∧ u i < 2) (hc : ∀ i, x i = 1)
    {t : ℝ} (ht : 0 ≤ t)
    (hv : ∀ i, v i = coord (y i) + t * (coord (y i) - coord (x i))) :
    hits u v ⊆ {x, y} := by
  obtain ⟨i, hi⟩ := vary hne
  have hyi : y i ≠ 1 := by simpa only [hc i, ne_eq, eq_comm] using hi
  have hvi := hv i
  rw [hc i, coord_one] at hvi
  have hui := hu i
  intro a ha
  obtain ⟨r, hr₀, hr₁, hr⟩ := param (mem_hits.mp ha)
  have hri := hr i
  change coord (a i) = _ at hri
  have key (ha' : a i = x i ∨ a i = y i) (huv : u i ≠ v i) :
      a ∈ ({x, y} : Finset (Grid k)) := by
    rcases ha' with h | h
    · simp [coord_injective_on_hits huv ha hx h]
    · simp [coord_injective_on_hits huv ha hy h]
  rcases residue_cases (y i) with hy₀ | hy₁ | hy₂
  · have hv₀ : v i ≤ 0 := by simp only [hy₀, coord_zero] at hvi; linarith
    have huv : u i ≠ v i := ne_of_gt (hv₀.trans_lt hui.1)
    have hlt : coord (a i) < 2 := by
      have hm := mul_nonpos_of_nonneg_of_nonpos hr₀ (sub_nonpos.mpr (le_of_lt (hv₀.trans_lt hui.1)))
      linarith [hui.2]
    apply key _ huv
    rcases residue_cases (a i) with h₀ | h₁ | h₂
    · exact Or.inr (h₀.trans hy₀.symm)
    · exact Or.inl (h₁.trans (hc i).symm)
    · simp [h₂] at hlt
  · exact (hyi hy₁).elim
  · have hv₂ : 2 ≤ v i := by simp only [hy₂, coord_two] at hvi; linarith
    have huv : u i ≠ v i := ne_of_lt (hui.2.trans_le hv₂)
    have hpos : 0 < coord (a i) := by
      have hm := mul_nonneg hr₀ (sub_nonneg.mpr (le_of_lt (hui.2.trans_le hv₂)))
      linarith [hui.1]
    apply key _ huv
    rcases residue_cases (a i) with h₀ | h₁ | h₂
    · simp [h₀] at hpos
    · exact Or.inl (h₁.trans (hc i).symm)
    · exact Or.inr (h₂.trans hy₂.symm)

theorem corner_coordinate {y a b : ZMod 3} {T s : ℝ} (hT : 1 < T) (hs : 0 < s)
    (h : 1 + T * (coord y - 1) = coord a - s * (coord b - coord a)) :
    (y = 1 ∧ a = 1 ∧ b = 1) ∨
    (T = s ∧ a = 1 ∧ b = 2 - y) ∨
    (T = 1+s ∧ a = y ∧ b = 1) ∨
    (T = 1+2*s ∧ a = y ∧ b = 2 - y) := by
  rcases residue_cases y with rfl | rfl | rfl
  all_goals rcases residue_cases a with rfl | rfl | rfl
  all_goals rcases residue_cases b with rfl | rfl | rfl
  all_goals simp only [coord_zero, coord_one, coord_two] at h
  all_goals first
    | exact False.elim (by linarith)
    | exact Or.inl ⟨rfl, rfl, rfl⟩
    | exact Or.inr (Or.inl ⟨by linarith, rfl, rfl⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨by linarith, rfl, rfl⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨by linarith, rfl, rfl⟩))

theorem corner_completion {k : ℕ} {x y a b : Grid k} (hc : ∀ i, x i = 1)
    (hne : x ≠ y) {T s : ℝ} (hT : 1 < T) (hs : 0 ≤ s)
    (h : ∀ i, 1 + T * (coord (y i) - 1) = coord (a i) - s * (coord (b i) - coord (a i))) :
    a ∈ completion x y ∧ b ∈ completion x y := by
  obtain ⟨i, hi⟩ := vary hne
  rw [hc i] at hi
  have hs' : 0 < s := by
    by_contra! hn
    have h₀ : s = 0 := le_antisymm hn hs
    have hi' := h i
    rw [h₀, zero_mul, sub_zero] at hi'
    rcases residue_cases (y i) with hy | hy | hy
    · rcases residue_cases (a i) with ha | ha | ha <;>
        simp only [hy, ha, coord_zero, coord_one, coord_two] at hi' <;> linarith
    · exact hi hy.symm
    · rcases residue_cases (a i) with ha | ha | ha <;>
        simp only [hy, ha, coord_zero, coord_one, coord_two] at hi' <;> linarith
  have hc' := fun j => corner_coordinate hT hs' (h j)
  have patterns : T = s ∨ T = 1+s ∨ T = 1+2*s := by
    rcases hc' i with h₁ | h₂ | h₃ | h₄
    · exact (hi h₁.1.symm).elim
    · exact Or.inl h₂.1
    · exact Or.inr (Or.inl h₃.1)
    · exact Or.inr (Or.inr h₄.1)
  rcases patterns with hTs | hTs | hTs
  · refine ⟨mem_completion.mpr ⟨0, ?_⟩, mem_completion.mpr ⟨-1, ?_⟩⟩
    · intro j
      rw [hc j]
      rcases hc' j with ⟨_, ha, _⟩ | ⟨_, ha, _⟩ | hn | hn
      · simpa using ha
      · simpa using ha
      · exfalso; linarith [hn.1]
      · exfalso; linarith [hn.1]
    · intro j
      rw [hc j]
      rcases hc' j with ⟨hy, _, hb⟩ | ⟨_, _, hb⟩ | hn | hn
      · simp [hy, hb]
      · rw [hb]; ring
      · exfalso; linarith [hn.1]
      · exfalso; linarith [hn.1]
  · refine ⟨mem_completion.mpr ⟨1, ?_⟩, mem_completion.mpr ⟨0, ?_⟩⟩
    · intro j
      rw [hc j]
      rcases hc' j with ⟨hy, ha, _⟩ | hn | ⟨_, ha, _⟩ | hn
      · simp [hy, ha]
      · exfalso; linarith [hn.1]
      · rw [ha]; ring
      · exfalso; linarith [hn.1]
    · intro j
      rw [hc j]
      rcases hc' j with ⟨_, _, hb⟩ | hn | ⟨_, _, hb⟩ | hn
      · simpa using hb
      · exfalso; linarith [hn.1]
      · simpa using hb
      · exfalso; linarith [hn.1]
  · refine ⟨mem_completion.mpr ⟨1, ?_⟩, mem_completion.mpr ⟨-1, ?_⟩⟩
    · intro j
      rw [hc j]
      rcases hc' j with ⟨hy, ha, _⟩ | hn | hn | ⟨_, ha, _⟩
      · simp [hy, ha]
      · exfalso; linarith [hn.1]
      · exfalso; linarith [hn.1]
      · rw [ha]; ring
    · intro j
      rw [hc j]
      rcases hc' j with ⟨hy, _, hb⟩ | hn | hn | ⟨_, _, hb⟩
      · simp [hy, hb]
      · exfalso; linarith [hn.1]
      · exfalso; linarith [hn.1]
      · rw [hb]; ring
noncomputable def completedHits {k : ℕ} (u v : Space k) : Finset (Grid k) :=
  (hits u v).biUnion fun a => ((hits u v).erase a).biUnion (completion a)

theorem completedHits_eq {k : ℕ} {u v : Space k} {a b : Grid k}
    (ha : a ∈ hits u v) (hb : b ∈ hits u v) (hne : a ≠ b) :
    completedHits u v = completion a b := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨c, hc, hd⟩ := mem_biUnion.mp hx
    obtain ⟨d, hd, hx⟩ := mem_biUnion.mp hd
    have h := hits_subset_completion ha hb hne
    exact completion_subset (h hc) (h (mem_of_mem_erase hd)) hx
  · intro x hx
    exact mem_biUnion.mpr ⟨a, ha, mem_biUnion.mpr ⟨b, mem_erase.mpr ⟨hne.symm, hb⟩, hx⟩⟩

theorem rich_completion {k : ℕ} {u v : Space k} (h : 1 < (hits u v).card) :
    hits u v ⊆ completedHits u v ∧ (completedHits u v).card = 3 := by
  obtain ⟨a, ha, b, hb, hne⟩ := one_lt_card.mp h
  rw [completedHits_eq ha hb hne]
  exact ⟨hits_subset_completion ha hb hne, completion_card hne⟩

theorem ordered_rich {k : ℕ} {u v : Space k} (h : 1 < (hits u v).card) :
    ∃ x y : Grid k, x ∈ hits u v ∧ y ∈ hits u v ∧ x ≠ y ∧
      ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧
        (∀ i, u i = coord (x i) - s * (coord (y i) - coord (x i))) ∧
        (∀ i, v i = coord (y i) + t * (coord (y i) - coord (x i))) := by
  obtain ⟨a, ha, b, hb, hne⟩ := one_lt_card.mp h
  exact order_pair ha hb hne

theorem adjacent_completion {k : ℕ} {u v w : Space k}
    (h₀ : 1 < (hits u v).card) (h₁ : 1 < (hits v w).card) :
    (completedHits u v ∩ completedHits v w).Nonempty := by
  obtain ⟨a, b, ha, hb, hab, s, t, hs, ht, hu, hv⟩ := ordered_rich h₀
  obtain ⟨c, d, hc, hd, hcd, r, q, hr, hq, hv', hw⟩ := ordered_rich h₁
  rw [completedHits_eq hb ha hab.symm, completedHits_eq hc hd hcd]
  apply completion_intersects hab.symm ht hr _ hv'
  intro i
  linarith [hv i]

theorem first_pair_intersects {k : ℕ} {v w : Space k} {x y : Grid k}
    (hxy : x ≠ y) (hc : ∀ i, x i = 1)
    {t : ℝ} (ht : 0 ≤ t) (hv : ∀ i, v i = coord (y i) + t * (coord (y i) - coord (x i)))
    (hrich : 1 < (hits v w).card) : y ∈ completedHits v w := by
  by_cases h₀ : t = 0
  · have hv' : point y = v := funext fun i => by simpa [point, h₀] using (hv i).symm
    apply (rich_completion hrich).1
    rw [mem_hits, hv']
    exact left_mem_segment ℝ v w
  · obtain ⟨a, b, ha, hb, hab, s, r, hs, hr, hv', hw⟩ := ordered_rich hrich
    have hT : 1 < 1 + t := by linarith [lt_of_le_of_ne ht (Ne.symm h₀)]
    have h (i : Fin k) :
        1 + (1 + t) * (coord (y i) - 1) = coord (a i) - s * (coord (b i) - coord (a i)) := by
      have hi := hv i
      rw [hc i, coord_one] at hi
      rw [← hv' i, hi]
      ring
    obtain ⟨h₁, h₂⟩ := corner_completion hc hxy hT hs h
    rw [completedHits_eq ha hb hab, eq_of_subset_of_card_le (completion_subset h₁ h₂)
      (by rw [completion_card hxy, completion_card hab])]
    exact right_completion x y

def chainUnion {α : Type*} [DecidableEq α] (s : ℕ → Finset α) : ℕ → Finset α
  | 0 => ∅
  | n+1 => chainUnion s n ∪ s n

theorem mem_chainUnion {α : Type*} [DecidableEq α] {s : ℕ → Finset α} {a : α} {n : ℕ} :
    a ∈ chainUnion s n ↔ ∃ j < n, a ∈ s j := by
  induction n with
  | zero => simp [chainUnion]
  | succ n ih =>
    rw [chainUnion, mem_union, ih]
    constructor
    · rintro (⟨j, hj, ha⟩ | ha)
      · exact ⟨j, by omega, ha⟩
      · exact ⟨n, by omega, ha⟩
    · rintro ⟨j, hj, ha⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
      · exact Or.inl ⟨j, h, ha⟩
      · exact Or.inr ha

theorem chainUnion_split {α : Type*} [DecidableEq α] (s : ℕ → Finset α) (n m : ℕ) :
    chainUnion s (n+m) = chainUnion s n ∪ chainUnion (fun j => s (n+j)) m := by
  induction m with
  | zero => simp [chainUnion]
  | succ m ih => rw [Nat.add_succ, chainUnion, chainUnion, ih, union_assoc]

theorem card_union_of_inter {α : Type*} [DecidableEq α] {s t : Finset α}
    (h : (s ∩ t).Nonempty) : (s ∪ t).card + 1 ≤ s.card + t.card := by
  have h₁ := card_pos.mpr h
  have h₂ := card_union_add_card_inter s t
  omega

theorem chainUnion_bound {α : Type*} [DecidableEq α] (s : ℕ → Finset α) (n : ℕ)
    (hcard : ∀ j < n, (s j).card = 3)
    (hadj : ∀ j, j+1 < n → (s j ∩ s (j+1)).Nonempty) :
    (chainUnion s n).card ≤ 2*n+1 := by
  induction n with
  | zero => simp [chainUnion]
  | succ n ih =>
    cases n with
    | zero => simp [chainUnion, hcard 0 (by omega)]
    | succ n =>
      have hprev := ih (fun j hj => hcard j (by omega)) (fun j hj => hadj j (by omega))
      obtain ⟨a, ha⟩ := hadj n (by omega)
      obtain ⟨ha₁, ha₂⟩ := mem_inter.mp ha
      have h := card_union_of_inter (s := chainUnion s (n+1)) (t := s (n+1))
        ⟨a, mem_inter.mpr ⟨mem_chainUnion.mpr ⟨n, by omega, ha₁⟩, ha₂⟩⟩
      rw [hcard (n+1) (by omega)] at h
      rw [chainUnion]
      omega

noncomputable abbrev actual {k : ℕ} (p : ℕ → Space k) (j : ℕ) := hits (p j) (p (j+1))
noncomputable abbrev complete {k : ℕ} (p : ℕ → Space k) (j : ℕ) := completedHits (p j) (p (j+1))

theorem actual_subset_complete {k n : ℕ} (p : ℕ → Space k)
    (h : ∀ j < n, 1 < (actual p j).card) :
    chainUnion (actual p) n ⊆ chainUnion (complete p) n := by
  intro a ha
  obtain ⟨j, hj, ha⟩ := mem_chainUnion.mp ha
  exact mem_chainUnion.mpr ⟨j, hj, (rich_completion (h j hj)).1 ha⟩

theorem rich_bound {k n : ℕ} (p : ℕ → Space k)
    (h : ∀ j < n, 1 < (actual p j).card) :
    (chainUnion (complete p) n).card ≤ 2*n+1 :=
  chainUnion_bound (complete p) n (fun j hj => (rich_completion (h j hj)).2)
    (fun j hj => adjacent_completion (h j (by omega)) (h (j+1) hj))

theorem rich_interior_bound {k n : ℕ} (p : ℕ → Space k)
    (h : ∀ j < n, 1 < (actual p j).card) (hstart : ∀ i, 0 < p 0 i ∧ p 0 i < 2) :
    (chainUnion (actual p) n).card ≤ 2*n := by
  cases n with
  | zero => simp [chainUnion]
  | succ n =>
    obtain ⟨x, y, hx, hy, hxy, s, t, hs, ht, hu, hv⟩ := ordered_rich (h 0 (by omega))
    have hc (i : Fin k) := first_center_coord hs (hstart i) (hu i)
    have hfirst : (actual p 0).card ≤ 2 :=
      (card_le_card (hits_subset_first_pair hx hy hxy hstart hc ht hv)).trans
        (by simp [hxy])
    cases n with
    | zero => simpa [chainUnion] using hfirst
    | succ m =>
      let tail (j : ℕ) := p (1+j)
      have htail (j : ℕ) (hj : j < m+1) : 1 < (actual tail j).card := by
        exact h (1+j) (by omega)
      let U := chainUnion (complete tail) (m+1)
      have hb : U.card ≤ 2*(m+1)+1 := rich_bound tail htail
      have hyU : y ∈ U := mem_chainUnion.mpr ⟨0, by omega,
        first_pair_intersects hxy hc ht hv (h 1 (by omega))⟩
      have hinter := card_union_of_inter (s := actual p 0) (t := U)
        ⟨y, mem_inter.mpr ⟨hy, hyU⟩⟩
      have hsub : chainUnion (actual p) (m+1+1) ⊆ actual p 0 ∪ U := by
        rw [show m+1+1 = 1+(m+1) by omega, chainUnion_split, chainUnion, chainUnion, empty_union]
        exact union_subset_union Subset.rfl (actual_subset_complete tail htail)
      have hcard := card_le_card hsub
      omega

-- Split at a segment with at most one grid point. The initial part
-- retains the interior-start improvement when that hypothesis holds.
theorem capacity {k : ℕ} (n : ℕ) (p : ℕ → Space k) :
    (chainUnion (actual p) n).card ≤ 2*n+1 ∧
      ((∀ i, 0 < p 0 i ∧ p 0 i < 2) → (chainUnion (actual p) n).card ≤ 2*n) := by
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases h : ∀ j < n, 1 < (actual p j).card
    · exact ⟨(card_le_card (actual_subset_complete p h)).trans (rich_bound p h),
        rich_interior_bound p h⟩
    · push Not at h
      obtain ⟨j, hj, hw⟩ := h
      let tail (i : ℕ) := p (j+1+i)
      let m := n-(j+1)
      have hn : n = j+1+m := by dsimp [m]; omega
      have hm : m < n := by dsimp [m]; omega
      have htail := (ih m hm tail).1
      obtain ⟨hl, hl'⟩ := ih j hj p
      have hsplit : chainUnion (actual p) n =
          (chainUnion (actual p) j ∪ actual p j) ∪ chainUnion (actual tail) m := by
        calc
          _ = chainUnion (actual p) (j+1+m) := congrArg _ hn
          _ = _ := chainUnion_split (actual p) (j+1) m
      rw [hsplit]
      have hsum := card_union_le (chainUnion (actual p) j ∪ actual p j)
        (chainUnion (actual tail) m)
      have hsum' := card_union_le (chainUnion (actual p) j) (actual p j)
      refine ⟨by omega, fun hi => ?_⟩
      have hp := hl' hi
      omega

end OMA.Mo498659

open OMA.Mo498659

theorem OMA.solution : type_of% @OMA.S_mo_498659.main := by
  intro k _hk p
  let n := (3^k-1)/2
  change Fin (n+1) → Space k at p
  intro _hne hcover hstart
  let q (j : ℕ) := p ⟨j % (n+1), Nat.mod_lt _ (by omega)⟩
  have hq (j : Fin (n+1)) : q j = p j := by
    apply congrArg p
    exact Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have hfull : chainUnion (actual q) n = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro a
    have hgrid (i : Fin k) : point a i = 0 ∨ point a i = 1 ∨ point a i = 2 := by
      rcases residue_cases (a i) with h | h | h <;> simp [point, h]
    obtain ⟨j, hj⟩ := hcover (point a) hgrid
    change Fin n at j
    exact mem_chainUnion.mpr ⟨j, j.isLt, mem_hits.mpr (by
      change point a ∈ segment ℝ (q j.castSucc) (q j.succ)
      rwa [hq j.castSucc, hq j.succ])⟩
  have hq₀ : q 0 = p 0 := by
    apply congrArg p
    apply Fin.ext
    simp
  have hbound := (capacity n q).2 (by rwa [hq₀])
  rw [hfull, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hbound
  have hpos : 0 < 3^k := by positivity
  dsimp [n] at hbound
  omega


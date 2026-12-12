import OMAStatements.S_mo_446704

/-!
For distinct triangle areas on a circle, bound the number of pairs of ordered triangles
of equal area. Split the pairs according to whether the two triangles share a vertex.
-/

namespace OMA.R_mo_446704_R3

open OMA.S_mo_446704 (area areas)
open scoped BigOperators

private abbrev Point := ℝ × ℝ
private abbrev Triangle := (Point × Point) × Point

private noncomputable def triangles (P : Finset Point) : Finset Triangle := by
  classical
  exact ((P ×ˢ P) ×ˢ P).filter fun t =>
    t.1.1 ≠ t.1.2 ∧ t.1.1 ≠ t.2 ∧ t.1.2 ≠ t.2

private noncomputable def triangleArea (t : Triangle) : ℝ :=
  area t.1.1 t.1.2 t.2

private def vertices (t : Triangle) : Set Point := {t.1.1, t.1.2, t.2}

private noncomputable def collisions (P : Finset Point) : Finset (Triangle × Triangle) := by
  classical
  exact (triangles P ×ˢ triangles P).filter fun tu => triangleArea tu.1 = triangleArea tu.2

private theorem card_triangles (P : Finset Point) :
    (triangles P).card = P.card * (P.card - 1) * (P.card - 2) := by
  classical
  let extend (b : Point × Point) : Finset Triangle := {b} ×ˢ ((P.erase b.1).erase b.2)
  have htriangles : triangles P = P.offDiag.biUnion extend := by
    ext ⟨⟨x, y⟩, z⟩
    simp only [triangles, extend, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
      Finset.mem_offDiag, Finset.mem_singleton, Finset.mem_erase]
    constructor
    · rintro ⟨⟨⟨hx, hy⟩, hz⟩, hxy, hxz, hyz⟩
      exact ⟨(x, y), ⟨hx, hy, hxy⟩, rfl, hyz.symm, hxz.symm, hz⟩
    · rintro ⟨_, ⟨hx, hy, hxy⟩, rfl, hzy, hzx, hz⟩
      exact ⟨⟨⟨hx, hy⟩, hz⟩, hxy, hzx.symm, hzy.symm⟩
  have hdisjoint : (P.offDiag : Set (Point × Point)).PairwiseDisjoint extend := by
    intro b _ c _ hbc
    apply Finset.disjoint_left.mpr
    intro t hb hc
    have htb : t.1 = b := Finset.mem_singleton.mp (Finset.mem_product.mp hb).1
    have htc : t.1 = c := Finset.mem_singleton.mp (Finset.mem_product.mp hc).1
    exact hbc (htb.symm.trans htc)
  rw [htriangles, Finset.card_biUnion hdisjoint, Finset.sum_const_nat]
  · rw [Finset.offDiag_card, ← Nat.mul_sub_one]
  · intro b hb
    obtain ⟨hx, hy, hxy⟩ := Finset.mem_offDiag.mp hb
    have hy' : b.2 ∈ P.erase b.1 := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
    change ({b} ×ˢ ((P.erase b.1).erase b.2)).card = P.card - 2
    rw [Finset.card_product, Finset.card_singleton, one_mul,
      Finset.card_erase_of_mem hy', Finset.card_erase_of_mem hx, Nat.sub_sub]

private theorem areas_eq_image (P : Finset Point) :
    areas P = ↑((triangles P).image triangleArea) := by
  classical
  ext a
  change a ∈ areas P ↔ a ∈ (triangles P).image triangleArea
  constructor
  · rintro ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz, rfl⟩
    exact Finset.mem_image.mpr ⟨((x, y), z), by simp [triangles, hx, hy, hz, hxy, hxz, hyz], rfl⟩
  · intro ha
    obtain ⟨⟨⟨x, y⟩, z⟩, ht, rfl⟩ := Finset.mem_image.mp ha
    change ((x, y), z) ∈ triangles P at ht
    have ht' : ((x ∈ P ∧ y ∈ P) ∧ z ∈ P) ∧ (x ≠ y ∧ x ≠ z ∧ y ≠ z) := by
      simpa only [triangles, Finset.mem_filter, Finset.mem_product] using ht
    exact ⟨x, ht'.1.1.1, y, ht'.1.1.2, z, ht'.1.2, ht'.2.1, ht'.2.2.1, ht'.2.2.2, rfl⟩

private theorem card_triangles_sq_le (P : Finset Point) :
    (triangles P).card ^ 2 ≤ (areas P).ncard * (collisions P).card := by
  classical
  let T := triangles P
  let A := T.image triangleArea
  let fiber (a : ℝ) := T.filter fun t => triangleArea t = a
  have htri : T.card = ∑ a ∈ A, (fiber a).card :=
    Finset.card_eq_sum_card_image triangleArea T
  have hmap : (collisions P : Set (Triangle × Triangle)).MapsTo
      (fun tu => triangleArea tu.1) ↑A := by
    intro tu htu
    have ht : tu.1 ∈ T := (Finset.mem_product.mp (Finset.mem_filter.mp htu).1).1
    exact Finset.mem_image_of_mem triangleArea ht
  have hcollision : (collisions P).card = ∑ a ∈ A, (fiber a).card ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    apply Finset.sum_congr rfl
    intro a _
    have hfiber : ((collisions P).filter fun tu => triangleArea tu.1 = a) =
        fiber a ×ˢ fiber a := by
      ext tu
      simp only [collisions, fiber, T, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨ht, hu⟩, htu⟩, ha⟩
        exact ⟨⟨ht, ha⟩, hu, htu.symm.trans ha⟩
      · rintro ⟨⟨ht, ha⟩, hu, hb⟩
        exact ⟨⟨⟨ht, hu⟩, ha.trans hb.symm⟩, ha⟩
    rw [hfiber, Finset.card_product, pow_two]
  have harea : (areas P).ncard = A.card := by rw [areas_eq_image, Set.ncard_coe_finset]
  rw [harea, hcollision]
  change T.card ^ 2 ≤ A.card * ∑ a ∈ A, (fiber a).card ^ 2
  rw [htri]
  exact sq_sum_le_card_mul_sum_sq

/-- A uniform quartic bound for equal-area pairs of ordered triangles sharing a vertex. -/
def H1 : Prop := by
  classical
  exact ∃ C : ℝ, 0 < C ∧ ∀ P : Finset (ℝ × ℝ),
    (∀ p ∈ P, p.1 ^ 2 + p.2 ^ 2 = 1) →
    ((collisions P).filter (fun tu => ¬ Disjoint (vertices tu.1) (vertices tu.2))).card ≤
      C * (P.card : ℝ) ^ 4

/-- A uniform quartic bound for equal-area pairs of vertex-disjoint ordered triangles. -/
def H2 : Prop := by
  classical
  exact ∃ C : ℝ, 0 < C ∧ ∀ P : Finset (ℝ × ℝ),
    (∀ p ∈ P, p.1 ^ 2 + p.2 ^ 2 = 1) →
    ((collisions P).filter (fun tu => Disjoint (vertices tu.1) (vertices tu.2))).card ≤
      C * (P.card : ℝ) ^ 4

theorem main : H1 → H2 → type_of% @OMA.S_mo_446704.main := by
  classical
  rintro ⟨C₁, hC₁, h₁⟩ ⟨C₂, hC₂, h₂⟩
  let C := C₁ + C₂
  have hC : 0 < C := add_pos hC₁ hC₂
  refine ⟨1 / (81 * C), by positivity, ?_⟩
  intro P hn hcircle
  let n : ℝ := P.card
  have hn' : 3 ≤ n := by
    dsimp [n]
    exact_mod_cast hn
  have hcount : n ^ 3 ≤ 9 * ((triangles P).card : ℝ) := by
    rw [card_triangles, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ P.card),
      Nat.cast_sub (by omega : 2 ≤ P.card), Nat.cast_one, Nat.cast_ofNat]
    change n ^ 3 ≤ 9 * (n * (n - 1) * (n - 2))
    have hb : n ≤ 3 * (n - 1) := by linarith
    have hc : n ≤ 3 * (n - 2) := by linarith
    calc
      n ^ 3 = n * n * n := by ring
      _ ≤ n * (3 * (n - 1)) * (3 * (n - 2)) := by
        gcongr
        exact mul_nonneg (by linarith) (by linarith)
      _ = _ := by ring
  have heq := Finset.card_filter_add_card_filter_not
    (s := collisions P) (p := fun tu => Disjoint (vertices tu.1) (vertices tu.2))
  have heq' : (((collisions P).filter (fun tu => Disjoint (vertices tu.1) (vertices tu.2))).card : ℝ) +
      (((collisions P).filter (fun tu => ¬ Disjoint (vertices tu.1) (vertices tu.2))).card : ℝ) =
        (collisions P).card := by exact_mod_cast heq
  have henergy : ((collisions P).card : ℝ) ≤ C * n ^ 4 := by
    rw [← heq']
    dsimp [C, n]
    rw [add_mul, add_comm (C₁ * (P.card : ℝ) ^ 4)]
    exact add_le_add (h₂ P hcircle) (h₁ P hcircle)
  have hcs : ((triangles P).card : ℝ) ^ 2 ≤ ((areas P).ncard : ℝ) * (collisions P).card := by
    exact_mod_cast card_triangles_sq_le P
  have hbound : n ^ 6 ≤ 81 * ((areas P).ncard : ℝ) * (C * n ^ 4) := calc
    n ^ 6 = (n ^ 3) ^ 2 := by ring
    _ ≤ (9 * ((triangles P).card : ℝ)) ^ 2 := by gcongr
    _ = 81 * ((triangles P).card : ℝ) ^ 2 := by ring
    _ ≤ 81 * (((areas P).ncard : ℝ) * (collisions P).card) := by gcongr
    _ ≤ 81 * (((areas P).ncard : ℝ) * (C * n ^ 4)) := by gcongr
    _ = _ := by ring
  have hn4 : 0 < n ^ 4 := pow_pos (by linarith) _
  have hn2 : n ^ 2 ≤ (areas P).ncard * (81 * C) := by
    apply le_of_mul_le_mul_right ?_ hn4
    calc
      n ^ 2 * n ^ 4 = n ^ 6 := by ring
      _ ≤ 81 * ((areas P).ncard : ℝ) * (C * n ^ 4) := hbound
      _ = _ := by ring
  change 1 / (81 * C) * n ^ 2 ≤ (areas P).ncard
  rw [one_div, inv_mul_eq_div]
  exact (div_le_iff₀ (by positivity)).2 hn2

end OMA.R_mo_446704_R3

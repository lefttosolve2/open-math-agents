import OMAStatements.S_mo_81109

/-!
Proof of the coherence criterion and the six-point non-coherent triangulation:
1. A triangulation is coherent iff it admits a strictly convex piecewise linear support
   function on the cone over its vertices: the forward direction takes the pointwise
   supremum of the affine supports, while the backward direction evaluates the convex
   support function at the homogeneous ray of each vertex.
2. The six-point configuration triangulates the triangle with vertices `(4, 0)`, `(0, 4)`,
   `(0, 0)` into seven triangles, verified via explicit linear-inequality descriptions
   of each triangle and pairwise intersection checks.
3. Three cyclic affine dependencies among the six points yield three strict inequalities
   whose sum contradicts linearity, showing the triangulation is not coherent.
-/

namespace MO81109Proof

open OMA.S_mo_81109
open scoped BigOperators

lemma convex_cone {n : ℕ} (A : Fin n → Point) : Convex ℝ (cone A Finset.univ) := by
  rintro x ⟨c, hc, rfl⟩ y ⟨d, hd, rfl⟩ a b ha hb _
  refine ⟨fun i => a * c i + b * d i,
    fun i => add_nonneg (mul_nonneg ha (hc i)) (mul_nonneg hb (hd i)), ?_⟩
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_smul, mul_smul, mul_smul]

lemma part1 {n : ℕ} (A : Fin n → Point) (T : Finset (Finset (Fin n)))
    (hT : Triangulates A T) : Coherent A T ↔ HasConvexSupport A T := by
  constructor
  · rintro ⟨h, hcoh⟩
    by_cases hne : T.Nonempty
    · classical
      let l : Finset (Fin n) → (HomogeneousPoint →ₗ[ℝ] ℝ) := fun S =>
        if hS : S ∈ T then Classical.choose (hcoh S hS) else 0
      have hl_eq : ∀ S ∈ T, ∀ i ∈ S, l S (ray (A i)) = h i := by
        intro S hS
        simp only [l, dif_pos hS]
        exact (Classical.choose_spec (hcoh S hS)).1
      have hl_lt : ∀ S ∈ T, ∀ i ∉ S, l S (ray (A i)) < h i := by
        intro S hS
        simp only [l, dif_pos hS]
        exact (Classical.choose_spec (hcoh S hS)).2
      let H : HomogeneousPoint → ℝ := fun v => T.sup' hne (fun S => l S v)
      refine ⟨H, ⟨convex_cone A, ?_⟩, ?_⟩
      · intro x _ y _ a b ha hb _
        rw [smul_eq_mul, smul_eq_mul]
        refine Finset.sup'_le hne _ fun S hS => ?_
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have hx : l S x ≤ H x := Finset.le_sup' (fun U => l U x) hS
        have hy : l S y ≤ H y := Finset.le_sup' (fun U => l U y) hS
        nlinarith
      · intro S hS
        refine ⟨l S, ?_, ?_⟩
        · rintro v ⟨c, hc, rfl⟩
          refine le_antisymm ?_ (Finset.le_sup' (fun U => l U _) hS)
          refine Finset.sup'_le hne _ fun U hU => ?_
          rw [map_sum, map_sum]
          refine Finset.sum_le_sum fun i hi => ?_
          rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          refine mul_le_mul_of_nonneg_left ?_ (hc i)
          rw [hl_eq S hS i hi]
          by_cases hiU : i ∈ U
          · exact le_of_eq (hl_eq U hU i hiU)
          · exact le_of_lt (hl_lt U hU i hiU)
        · intro i hiS
          obtain ⟨U, hU, hiU⟩ := hT.2.1 i
          have h1 : l S (ray (A i)) < h i := hl_lt S hS i hiS
          have h2 : h i = l U (ray (A i)) := (hl_eq U hU i hiU).symm
          have h3 : l U (ray (A i)) ≤ H (ray (A i)) := Finset.le_sup' (fun W => l W _) hU
          linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      refine ⟨fun _ => 0, ⟨convex_cone A, fun _ _ _ _ _ _ _ _ _ => by simp⟩, fun S hS => ?_⟩
      simp at hS
  · rintro ⟨H, _, hsup⟩
    refine ⟨fun i => H (ray (A i)), fun S hS => ?_⟩
    obtain ⟨l, hcone, hlt⟩ := hsup S hS
    refine ⟨l, fun i hi => ?_, fun i hi => hlt i hi⟩
    have hmem : ray (A i) ∈ cone A S := by
      refine ⟨fun j => if j = i then 1 else 0, fun j => by dsimp; split_ifs <;> norm_num, ?_⟩
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · intro hi'; exact absurd hi hi'
    exact (hcone _ hmem).symm

lemma part3 : ¬ Coherent points triangles := by
  rintro ⟨h, hcoh⟩
  have h0 : ({0, 1, 4} : Finset (Fin 6)) ∈ triangles := by simp [triangles]
  have h1 : ({0, 2, 3} : Finset (Fin 6)) ∈ triangles := by simp [triangles]
  have h3 : ({1, 2, 5} : Finset (Fin 6)) ∈ triangles := by simp [triangles]
  obtain ⟨l0, hl0_eq, hl0_lt⟩ := hcoh {0, 1, 4} h0
  obtain ⟨l1, hl1_eq, hl1_lt⟩ := hcoh {0, 2, 3} h1
  obtain ⟨l3, hl3_eq, hl3_lt⟩ := hcoh {1, 2, 5} h3
  have e0 : ray (points 1) + (4 : ℝ) • ray (points 3) =
      ray (points 0) + (4 : ℝ) • ray (points 4) := by
    ext k; fin_cases k <;> (simp [ray, points]; try norm_num)
  have e3 : ray (points 2) + (4 : ℝ) • ray (points 4) =
      ray (points 1) + (4 : ℝ) • ray (points 5) := by
    ext k; fin_cases k <;> (simp [ray, points]; try norm_num)
  have e1 : ray (points 0) + (4 : ℝ) • ray (points 5) =
      ray (points 2) + (4 : ℝ) • ray (points 3) := by
    ext k; fin_cases k <;> (simp [ray, points]; try norm_num)
  have i0 : h 0 + 4 * h 4 < h 1 + 4 * h 3 := by
    have ha := congrArg l0 e0
    simp only [map_add, map_smul, smul_eq_mul] at ha
    have h0_0 : l0 (ray (points 0)) = h 0 := hl0_eq 0 (by simp)
    have h0_1 : l0 (ray (points 1)) = h 1 := hl0_eq 1 (by simp)
    have h0_4 : l0 (ray (points 4)) = h 4 := hl0_eq 4 (by simp)
    have h0_3 : l0 (ray (points 3)) < h 3 := hl0_lt 3 (by simp)
    linarith
  have i3 : h 1 + 4 * h 5 < h 2 + 4 * h 4 := by
    have ha := congrArg l3 e3
    simp only [map_add, map_smul, smul_eq_mul] at ha
    have h3_1 : l3 (ray (points 1)) = h 1 := hl3_eq 1 (by simp)
    have h3_2 : l3 (ray (points 2)) = h 2 := hl3_eq 2 (by simp)
    have h3_5 : l3 (ray (points 5)) = h 5 := hl3_eq 5 (by simp)
    have h3_4 : l3 (ray (points 4)) < h 4 := hl3_lt 4 (by simp)
    linarith
  have i1 : h 2 + 4 * h 3 < h 0 + 4 * h 5 := by
    have ha := congrArg l1 e1
    simp only [map_add, map_smul, smul_eq_mul] at ha
    have h1_0 : l1 (ray (points 0)) = h 0 := hl1_eq 0 (by simp)
    have h1_2 : l1 (ray (points 2)) = h 2 := hl1_eq 2 (by simp)
    have h1_3 : l1 (ray (points 3)) = h 3 := hl1_eq 3 (by simp)
    have h1_5 : l1 (ray (points 5)) < h 5 := hl1_lt 5 (by simp)
    linarith
  linarith

lemma affineIndep_triple {n : ℕ} (A : Fin n → Point) (i j k : Fin n)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hdet : ((A j).1 - (A i).1) * ((A k).2 - (A i).2) -
      ((A j).2 - (A i).2) * ((A k).1 - (A i).1) ≠ 0) :
    AffineIndependent ℝ (fun x : ({i, j, k} : Finset (Fin n)) => A x) := by
  let xi : ({i, j, k} : Finset (Fin n)) := ⟨i, Finset.mem_insert_self _ _⟩
  rw [affineIndependent_iff_linearIndependent_vsub (k := ℝ)
    (fun x : ({i, j, k} : Finset (Fin n)) => A x) xi]
  rw [Fintype.linearIndependent_iff]
  intro g hg x
  let xj : {x : ({i, j, k} : Finset (Fin n)) // x ≠ xi} :=
    ⟨⟨j, by simp⟩, by simp [xi, hij.symm]⟩
  let xk : {x : ({i, j, k} : Finset (Fin n)) // x ≠ xi} :=
    ⟨⟨k, by simp⟩, by simp [xi, hik.symm]⟩
  have huniv : (Finset.univ : Finset {x : ({i, j, k} : Finset (Fin n)) // x ≠ xi}) =
      {xj, xk} := by
    ext ⟨⟨y, hy⟩, hyi⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
      true_iff] at hy ⊢
    rcases hy with rfl | rfl | rfl
    · exact absurd rfl hyi
    · left; rfl
    · right; rfl
  have hxne : xj ≠ xk := by
    intro h
    exact hjk (congrArg (fun z => z.1.1) h)
  rw [huniv, Finset.sum_pair hxne] at hg
  have h1 := congrArg Prod.fst hg
  have h2 := congrArg Prod.snd hg
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_zero,
    Prod.snd_zero, vsub_eq_sub, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at h1 h2
  have hgj : g xj = 0 := by
    have hmul : (((A j).1 - (A i).1) * ((A k).2 - (A i).2) -
        ((A j).2 - (A i).2) * ((A k).1 - (A i).1)) * g xj = 0 := by
      linear_combination ((A k).2 - (A i).2) * h1 - ((A k).1 - (A i).1) * h2
    exact (mul_eq_zero.mp hmul).resolve_left hdet
  have hgk : g xk = 0 := by
    have hmul : (((A j).1 - (A i).1) * ((A k).2 - (A i).2) -
        ((A j).2 - (A i).2) * ((A k).1 - (A i).1)) * g xk = 0 := by
      linear_combination -((A j).2 - (A i).2) * h1 + ((A j).1 - (A i).1) * h2
    exact (mul_eq_zero.mp hmul).resolve_left hdet
  have hxmem : x ∈ ({xj, xk} : Finset _) := by rw [← huniv]; exact Finset.mem_univ x
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem
  rcases hxmem with rfl | rfl
  · exact hgj
  · exact hgk

lemma mem_face_empty {n : ℕ} (A : Fin n → Point) : face A ∅ = ∅ := by
  simp [face]

lemma mem_face_singleton {n : ℕ} (A : Fin n → Point) (i : Fin n) (p : Point) :
    p ∈ face A {i} ↔ p = A i := by
  simp [face]

lemma mem_face_pair {n : ℕ} (A : Fin n → Point) (i j : Fin n) (p : Point) :
    p ∈ face A {i, j} ↔ ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β = 1 ∧
      p = (α * (A i).1 + β * (A j).1, α * (A i).2 + β * (A j).2) := by
  constructor
  · intro hp
    let C : Set Point := {q | ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β = 1 ∧
      q = (α * (A i).1 + β * (A j).1, α * (A i).2 + β * (A j).2)}
    have hsub : A '' (({i, j} : Finset (Fin n)) : Set (Fin n)) ⊆ C := by
      rintro q ⟨x, hx, rfl⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ⟨1, 0, zero_le_one, le_rfl, by norm_num, by ext <;> simp⟩
      · exact ⟨0, 1, le_rfl, zero_le_one, by norm_num, by ext <;> simp⟩
    have hconv : Convex ℝ C := by
      rintro x ⟨α₁, β₁, hα₁, hβ₁, h1, rfl⟩ y ⟨α₂, β₂, hα₂, hβ₂, h2, rfl⟩ a b ha hb hab
      refine ⟨a * α₁ + b * α₂, a * β₁ + b * β₂, by positivity, by positivity,
        by linear_combination a * h1 + b * h2 + hab, ?_⟩
      ext <;> simp <;> linarith
    exact convexHull_min hsub hconv hp
  · rintro ⟨α, β, hα, hβ, hab, rfl⟩
    have hi : A i ∈ face A {i, j} := subset_convexHull ℝ _ ⟨i, by simp, rfl⟩
    have hj : A j ∈ face A {i, j} := subset_convexHull ℝ _ ⟨j, by simp, rfl⟩
    have hmem := convex_convexHull ℝ (A '' (({i, j} : Finset (Fin n)) : Set (Fin n)))
      hi hj hα hβ hab
    change _ ∈ convexHull ℝ (A '' (({i, j} : Finset (Fin n)) : Set (Fin n)))
    convert hmem using 1
    ext <;> simp

lemma mem_face_triple {n : ℕ} (A : Fin n → Point) (i j k : Fin n) (p : Point) :
    p ∈ face A {i, j, k} ↔ ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
      p = (α * (A i).1 + β * (A j).1 + γ * (A k).1,
        α * (A i).2 + β * (A j).2 + γ * (A k).2) := by
  constructor
  · intro hp
    let C : Set Point := {q | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
      q = (α * (A i).1 + β * (A j).1 + γ * (A k).1,
        α * (A i).2 + β * (A j).2 + γ * (A k).2)}
    have hsub : A '' (({i, j, k} : Finset (Fin n)) : Set (Fin n)) ⊆ C := by
      rintro q ⟨x, hx, rfl⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, by ext <;> simp⟩
      · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, by ext <;> simp⟩
      · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by ext <;> simp⟩
    have hconv : Convex ℝ C := by
      rintro x ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, h1, rfl⟩
        y ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, h2, rfl⟩ a b ha hb hab
      refine ⟨a * α₁ + b * α₂, a * β₁ + b * β₂, a * γ₁ + b * γ₂,
        by positivity, by positivity, by positivity,
        by linear_combination a * h1 + b * h2 + hab, ?_⟩
      ext <;> simp <;> linarith
    exact convexHull_min hsub hconv hp
  · rintro ⟨α, β, γ, hα, hβ, hγ, hab, rfl⟩
    have hi : A i ∈ face A {i, j, k} := subset_convexHull ℝ _ ⟨i, by simp, rfl⟩
    have hj : A j ∈ face A {i, j, k} := subset_convexHull ℝ _ ⟨j, by simp, rfl⟩
    have hk : A k ∈ face A {i, j, k} := subset_convexHull ℝ _ ⟨k, by simp, rfl⟩
    have hc := convex_convexHull ℝ (A '' (({i, j, k} : Finset (Fin n)) : Set (Fin n)))
    by_cases h0 : α + β = 0
    · have ha0 : α = 0 := by linarith
      have hb0 : β = 0 := by linarith
      have hc1 : γ = 1 := by linarith
      subst ha0; subst hb0; subst hc1
      simpa using hk
    · have hpos : 0 < α + β := lt_of_le_of_ne (by linarith) (Ne.symm h0)
      let q : Point := (α / (α + β)) • A i + (β / (α + β)) • A j
      have hq : q ∈ face A {i, j, k} :=
        hc hi hj (div_nonneg hα hpos.le) (div_nonneg hβ hpos.le) (by field_simp)
      have hmem := hc hq hk hpos.le hγ hab
      change (α * (A i).1 + β * (A j).1 + γ * (A k).1,
        α * (A i).2 + β * (A j).2 + γ * (A k).2) ∈
          convexHull ℝ (A '' (({i, j, k} : Finset (Fin n)) : Set (Fin n)))
      have hpt : (α * (A i).1 + β * (A j).1 + γ * (A k).1,
          α * (A i).2 + β * (A j).2 + γ * (A k).2) = (α + β) • q + γ • A k := by
        ext <;> simp only [q, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        · field_simp [hpos.ne']
        · field_simp [hpos.ne']
      rw [hpt]
      exact hmem

lemma mem_T0 (p : Point) :
    p ∈ face points {0, 1, 4} ↔ 4 ≤ 2 * p.1 + p.2 ∧ 8 ≤ 2 * p.1 + 3 * p.2 ∧ p.1 + p.2 ≤ 4 := by
  rw [mem_face_triple]
  constructor
  · rintro ⟨α, β, γ, hα, hβ, hγ, hab, rfl⟩
    simp [points]; constructor <;> [linarith; constructor <;> linarith]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(2 * p.1 + p.2 - 4) / 4, (2 * p.1 + 3 * p.2 - 8) / 4, 4 - p.1 - p.2,
      by linarith, by linarith, by linarith, by linarith, ?_⟩
    ext <;> simp [points] <;> linarith

lemma mem_T1 (p : Point) :
    p ∈ face points {0, 2, 3} ↔ 2 * p.2 ≤ p.1 ∧ p.1 + 2 * p.2 ≤ 4 ∧ 0 ≤ p.2 := by
  rw [mem_face_triple]
  constructor
  · rintro ⟨α, β, γ, hα, hβ, hγ, hab, rfl⟩
    simp [points]; constructor <;> [linarith; constructor <;> linarith]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(p.1 - 2 * p.2) / 4, (4 - p.1 - 2 * p.2) / 4, p.2,
      by linarith, by linarith, h3, by linarith, ?_⟩
    ext <;> simp [points] <;> linarith

lemma mem_T2 (p : Point) :
    p ∈ face points {0, 3, 4} ↔ 3 ≤ p.1 + p.2 ∧ 2 * p.1 + 3 * p.2 ≤ 8 ∧ 4 ≤ p.1 + 2 * p.2 := by
  rw [mem_face_triple]
  constructor
  · rintro ⟨α, β, γ, hα, hβ, hγ, hab, rfl⟩
    simp [points]; constructor <;> [linarith; constructor <;> linarith]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨p.1 + p.2 - 3, 8 - 2 * p.1 - 3 * p.2, p.1 + 2 * p.2 - 4,
      by linarith, by linarith, by linarith, by linarith, ?_⟩
    ext <;> simp [points] <;> linarith

lemma mem_T3 (p : Point) :
    p ∈ face points {1, 2, 5} ↔ p.1 ≤ p.2 ∧ 3 * p.1 + p.2 ≤ 4 ∧ 0 ≤ p.1 := by
  rw [mem_face_triple]
  constructor
  · rintro ⟨α, β, γ, hα, hβ, hγ, hab, rfl⟩
    simp [points]; constructor <;> [linarith; constructor <;> linarith]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(p.2 - p.1) / 4, (4 - 3 * p.1 - p.2) / 4, p.1,
      by linarith, by linarith, h3, by linarith, ?_⟩
    ext <;> simp [points] <;> linarith

lemma mem_T4 (p : Point) :
    p ∈ face points {1, 4, 5} ↔ p.1 ≤ 1 ∧ 4 ≤ 3 * p.1 + p.2 ∧ 2 * p.1 + p.2 ≤ 4 := by
  rw [mem_face_triple]
  constructor
  · rintro ⟨α, β, γ, hα, hβ, hγ, hab, rfl⟩
    simp [points]; constructor <;> [linarith; constructor <;> linarith]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨1 - p.1, 3 * p.1 + p.2 - 4, 4 - 2 * p.1 - p.2,
      by linarith, by linarith, by linarith, by linarith, ?_⟩
    ext <;> simp [points] <;> linarith

lemma mem_T5 (p : Point) :
    p ∈ face points {2, 3, 5} ↔ p.2 ≤ 1 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 2 * p.2 := by
  rw [mem_face_triple]
  constructor
  · rintro ⟨α, β, γ, hα, hβ, hγ, hab, rfl⟩
    simp [points]; constructor <;> [linarith; constructor <;> linarith]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨1 - p.2, p.1 - p.2, 2 * p.2 - p.1,
      by linarith, by linarith, by linarith, by linarith, ?_⟩
    ext <;> simp [points] <;> linarith

lemma mem_T6 (p : Point) :
    p ∈ face points {3, 4, 5} ↔ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 + p.2 ≤ 3 := by
  rw [mem_face_triple]
  constructor
  · rintro ⟨α, β, γ, hα, hβ, hγ, hab, rfl⟩
    simp [points]; constructor <;> [linarith; constructor <;> linarith]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨p.1 - 1, p.2 - 1, 3 - p.1 - p.2,
      by linarith, by linarith, by linarith, by linarith, ?_⟩
    ext <;> simp [points] <;> linarith

lemma hull_points_eq :
    convexHull ℝ (Set.range points) = {p : Point | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 4} := by
  ext p
  constructor
  · intro hp
    let C : Set Point := {q : Point | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 4}
    have hsub : Set.range points ⊆ C := by
      rintro q ⟨i, rfl⟩
      fin_cases i <;> simp [C, points] <;> norm_num
    have hconv : Convex ℝ C := by
      rintro x ⟨hx1, hx2, hx3⟩ y ⟨hy1, hy2, hy3⟩ a b ha hb hab
      refine ⟨by simp; positivity, by simp; positivity, ?_⟩
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      nlinarith
    exact convexHull_min hsub hconv hp
  · rintro ⟨h1, h2, h3⟩
    have hp : p ∈ face points {0, 1, 2} := by
      rw [mem_face_triple]
      refine ⟨p.1 / 4, p.2 / 4, (4 - p.1 - p.2) / 4,
        by linarith, by linarith, by linarith, by linarith, ?_⟩
      ext <;> simp [points] <;> linarith
    exact convexHull_mono (Set.image_subset_range _ _) hp

lemma face_inter_subset_of_inter {S U : Finset (Fin 6)}
    (h : face points S ∩ face points U ⊆ face points (S ∩ U)) :
    face points S ∩ face points U = face points (S ∩ U) := by
  refine le_antisymm h (Set.subset_inter ?_ ?_)
  · exact convexHull_mono (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_left))
  · exact convexHull_mono (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_right))

lemma part2 : Triangulates points triangles := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [points] at hij ⊢
  · intro i
    fin_cases i
    · exact ⟨{0, 1, 4}, by simp [triangles], by simp⟩
    · exact ⟨{0, 1, 4}, by simp [triangles], by simp⟩
    · exact ⟨{0, 2, 3}, by simp [triangles], by simp⟩
    · exact ⟨{0, 2, 3}, by simp [triangles], by simp⟩
    · exact ⟨{0, 1, 4}, by simp [triangles], by simp⟩
    · exact ⟨{1, 2, 5}, by simp [triangles], by simp⟩
  · intro S hS
    simp only [triangles, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by decide, affineIndep_triple points 0 1 4 (by decide) (by decide) (by decide) ?_⟩
      simp [points]; norm_num
    · refine ⟨by decide, affineIndep_triple points 0 2 3 (by decide) (by decide) (by decide) ?_⟩
      simp [points]
    · refine ⟨by decide, affineIndep_triple points 0 3 4 (by decide) (by decide) (by decide) ?_⟩
      simp [points]; norm_num
    · refine ⟨by decide, affineIndep_triple points 1 2 5 (by decide) (by decide) (by decide) ?_⟩
      simp [points]
    · refine ⟨by decide, affineIndep_triple points 1 4 5 (by decide) (by decide) (by decide) ?_⟩
      simp [points]; norm_num
    · refine ⟨by decide, affineIndep_triple points 2 3 5 (by decide) (by decide) (by decide) ?_⟩
      simp [points]; norm_num
    · refine ⟨by decide, affineIndep_triple points 3 4 5 (by decide) (by decide) (by decide) ?_⟩
      simp [points]; norm_num
  · rw [hull_points_eq]
    ext p
    simp only [Set.mem_iUnion, exists_prop, triangles, Finset.mem_insert, Finset.mem_singleton,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨S, rfl | rfl | rfl | rfl | rfl | rfl | rfl, hp⟩
      · rw [mem_T0] at hp; exact ⟨by linarith, by linarith, by linarith⟩
      · rw [mem_T1] at hp; exact ⟨by linarith, by linarith, by linarith⟩
      · rw [mem_T2] at hp; exact ⟨by linarith, by linarith, by linarith⟩
      · rw [mem_T3] at hp; exact ⟨by linarith, by linarith, by linarith⟩
      · rw [mem_T4] at hp; exact ⟨by linarith, by linarith, by linarith⟩
      · rw [mem_T5] at hp; exact ⟨by linarith, by linarith, by linarith⟩
      · rw [mem_T6] at hp; exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      by_cases hsum : 3 ≤ p.1 + p.2
      · by_cases ha : 4 ≤ 2 * p.1 + p.2
        · by_cases hb : 8 ≤ 2 * p.1 + 3 * p.2
          · exact ⟨{0, 1, 4}, Or.inl rfl, (mem_T0 p).mpr ⟨ha, hb, h3⟩⟩
          · by_cases hc : 4 ≤ p.1 + 2 * p.2
            · exact ⟨{0, 3, 4}, Or.inr (Or.inr (Or.inl rfl)),
                (mem_T2 p).mpr ⟨hsum, by linarith, hc⟩⟩
            · exact ⟨{0, 2, 3}, Or.inr (Or.inl rfl),
                (mem_T1 p).mpr ⟨by linarith, by linarith, h2⟩⟩
        · by_cases hd : p.1 ≤ 1
          · by_cases he : 4 ≤ 3 * p.1 + p.2
            · exact ⟨{1, 4, 5}, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
                (mem_T4 p).mpr ⟨hd, he, by linarith⟩⟩
            · exact ⟨{1, 2, 5}, Or.inr (Or.inr (Or.inr (Or.inl rfl))),
                (mem_T3 p).mpr ⟨by linarith, by linarith, h1⟩⟩
          · by_cases hf : 1 ≤ p.2
            · exact ⟨{3, 4, 5}, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))),
                (mem_T6 p).mpr ⟨by linarith, hf, by linarith⟩⟩
            · exact ⟨{2, 3, 5}, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
                (mem_T5 p).mpr ⟨by linarith, by linarith, by linarith⟩⟩
      · by_cases hg : p.1 ≤ p.2
        · by_cases hh : 3 * p.1 + p.2 ≤ 4
          · exact ⟨{1, 2, 5}, Or.inr (Or.inr (Or.inr (Or.inl rfl))),
              (mem_T3 p).mpr ⟨hg, hh, h1⟩⟩
          · by_cases hd : p.1 ≤ 1
            · exact ⟨{1, 4, 5}, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
                (mem_T4 p).mpr ⟨hd, by linarith, by linarith⟩⟩
            · exact ⟨{3, 4, 5}, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))),
                (mem_T6 p).mpr ⟨by linarith, by linarith, by linarith⟩⟩
        · by_cases hi : 2 * p.2 ≤ p.1
          · exact ⟨{0, 2, 3}, Or.inr (Or.inl rfl),
              (mem_T1 p).mpr ⟨hi, by linarith, h2⟩⟩
          · by_cases hj : p.2 ≤ 1
            · exact ⟨{2, 3, 5}, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
                (mem_T5 p).mpr ⟨hj, by linarith, by linarith⟩⟩
            · exact ⟨{3, 4, 5}, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))),
                (mem_T6 p).mpr ⟨by linarith, by linarith, by linarith⟩⟩
  · have hsymm : ∀ S U : Finset (Fin 6),
        face points S ∩ face points U = face points (S ∩ U) →
        face points U ∩ face points S = face points (U ∩ S) := by
      intro S U h
      rw [Set.inter_comm, Finset.inter_comm]
      exact h
    have h01 : face points {0, 1, 4} ∩ face points {0, 2, 3} =
        face points ({0, 1, 4} ∩ {0, 2, 3}) := by
      refine face_inter_subset_of_inter ?_
      intro p ⟨hA, hB⟩
      rw [mem_T0] at hA; rw [mem_T1] at hB
      have hi : ({0, 1, 4} ∩ {0, 2, 3} : Finset (Fin 6)) = {0} := by decide
      rw [hi, mem_face_singleton]
      ext <;> simp [points] <;> linarith
    have h02 : face points {0, 1, 4} ∩ face points {0, 3, 4} =
        face points ({0, 1, 4} ∩ {0, 3, 4}) := by
      refine face_inter_subset_of_inter ?_
      intro p ⟨hA, hB⟩
      rw [mem_T0] at hA; rw [mem_T2] at hB
      have hi : ({0, 1, 4} ∩ {0, 3, 4} : Finset (Fin 6)) = {0, 4} := by decide
      rw [hi, mem_face_pair]
      refine ⟨(p.1 - 1) / 3, (4 - p.1) / 3, by linarith, by linarith, by linarith, ?_⟩
      ext <;> simp [points] <;> linarith
    have h03 : face points {0, 1, 4} ∩ face points {1, 2, 5} =
        face points ({0, 1, 4} ∩ {1, 2, 5}) := by
      refine face_inter_subset_of_inter ?_
      intro p ⟨hA, hB⟩
      rw [mem_T0] at hA; rw [mem_T3] at hB
      have hi : ({0, 1, 4} ∩ {1, 2, 5} : Finset (Fin 6)) = {1} := by decide
      rw [hi, mem_face_singleton]
      ext <;> simp [points] <;> linarith
    have h04 : face points {0, 1, 4} ∩ face points {1, 4, 5} =
        face points ({0, 1, 4} ∩ {1, 4, 5}) := by
      refine face_inter_subset_of_inter ?_
      intro p ⟨hA, hB⟩
      rw [mem_T0] at hA; rw [mem_T4] at hB
      have hi : ({0, 1, 4} ∩ {1, 4, 5} : Finset (Fin 6)) = {1, 4} := by decide
      rw [hi, mem_face_pair]
      refine ⟨1 - p.1, p.1, by linarith, by linarith, by linarith, ?_⟩
      ext <;> simp [points] <;> linarith
    have h05 : face points {0, 1, 4} ∩ face points {2, 3, 5} =
        face points ({0, 1, 4} ∩ {2, 3, 5}) := by
      refine face_inter_subset_of_inter ?_
      intro p ⟨hA, hB⟩
      rw [mem_T0] at hA; rw [mem_T5] at hB
      linarith
    have h06 : face points {0, 1, 4} ∩ face points {3, 4, 5} =
        face points ({0, 1, 4} ∩ {3, 4, 5}) := by
      refine face_inter_subset_of_inter ?_
      intro p ⟨hA, hB⟩
      rw [mem_T0] at hA; rw [mem_T6] at hB
      have hi : ({0, 1, 4} ∩ {3, 4, 5} : Finset (Fin 6)) = {4} := by decide
      rw [hi, mem_face_singleton]
      ext <;> simp [points] <;> linarith
    have h12 : face points {0, 2, 3} ∩ face points {0, 3, 4} =
        face points ({0, 2, 3} ∩ {0, 3, 4}) := by
      refine face_inter_subset_of_inter ?_
      intro p ⟨hA, hB⟩
      rw [mem_T1] at hA; rw [mem_T2] at hB
      have hi : ({0, 2, 3} ∩ {0, 3, 4} : Finset (Fin 6)) = {0, 3} := by decide
      rw [hi, mem_face_pair]
      refine ⟨1 - p.2, p.2, by linarith, by linarith, by linarith, ?_⟩
      ext <;> simp [points] <;> linarith
    have h13 : face points {0, 2, 3} ∩ face points {1, 2, 5} =
        face points ({0, 2, 3} ∩ {1, 2, 5}) := by
      refine face_inter_subset_of_inter ?_
      intro p ⟨hA, hB⟩
      rw [mem_T1] at hA; rw [mem_T3] at hB
      have hi : ({0, 2, 3} ∩ {1, 2, 5} : Finset (Fin 6)) = {2} := by decide
      rw [hi, mem_face_singleton]
      ext <;> simp [points] <;> linarith
    have h14 : face points {0, 2, 3} ∩ face points {1, 4, 5} =
        face points ({0, 2, 3} ∩ {1, 4, 5}) := by
      refine face_inter_subset_of_inter ?_
      intro p ⟨hA, hB⟩
      rw [mem_T1] at hA; rw [mem_T4] at hB
      linarith
    have h15 : face points {0, 2, 3} ∩ face points {2, 3, 5} =
        face points ({0, 2, 3} ∩ {2, 3, 5}) := by
      refine face_inter_subset_of_inter ?_
      intro p ⟨hA, hB⟩
      rw [mem_T1] at hA; rw [mem_T5] at hB
      have hi : ({0, 2, 3} ∩ {2, 3, 5} : Finset (Fin 6)) = {2, 3} := by decide
      rw [hi, mem_face_pair]
      refine ⟨1 - p.2, p.2, by linarith, by linarith, by linarith, ?_⟩
      ext <;> simp [points] <;> linarith
    have h16 : face points {0, 2, 3} ∩ face points {3, 4, 5} =
        face points ({0, 2, 3} ∩ {3, 4, 5}) := by
      refine face_inter_subset_of_inter ?_
      intro p ⟨hA, hB⟩
      rw [mem_T1] at hA; rw [mem_T6] at hB
      have hi : ({0, 2, 3} ∩ {3, 4, 5} : Finset (Fin 6)) = {3} := by decide
      rw [hi, mem_face_singleton]
      ext <;> simp [points] <;> linarith
    have h23 : face points {0, 3, 4} ∩ face points {1, 2, 5} =
        face points ({0, 3, 4} ∩ {1, 2, 5}) := by
      refine face_inter_subset_of_inter ?_
      intro p ⟨hA, hB⟩
      rw [mem_T2] at hA; rw [mem_T3] at hB
      linarith
    have h24 : face points {0, 3, 4} ∩ face points {1, 4, 5} =
        face points ({0, 3, 4} ∩ {1, 4, 5}) := by
      refine face_inter_subset_of_inter ?_
      intro p ⟨hA, hB⟩
      rw [mem_T2] at hA; rw [mem_T4] at hB
      have hi : ({0, 3, 4} ∩ {1, 4, 5} : Finset (Fin 6)) = {4} := by decide
      rw [hi, mem_face_singleton]
      ext <;> simp [points] <;> linarith
    have h25 : face points {0, 3, 4} ∩ face points {2, 3, 5} =
        face points ({0, 3, 4} ∩ {2, 3, 5}) := by
      refine face_inter_subset_of_inter ?_
      intro p ⟨hA, hB⟩
      rw [mem_T2] at hA; rw [mem_T5] at hB
      have hi : ({0, 3, 4} ∩ {2, 3, 5} : Finset (Fin 6)) = {3} := by decide
      rw [hi, mem_face_singleton]
      ext <;> simp [points] <;> linarith
    have h26 : face points {0, 3, 4} ∩ face points {3, 4, 5} =
        face points ({0, 3, 4} ∩ {3, 4, 5}) := by
      refine face_inter_subset_of_inter ?_
      intro p ⟨hA, hB⟩
      rw [mem_T2] at hA; rw [mem_T6] at hB
      have hi : ({0, 3, 4} ∩ {3, 4, 5} : Finset (Fin 6)) = {3, 4} := by decide
      rw [hi, mem_face_pair]
      refine ⟨p.1 - 1, p.2 - 1, by linarith, by linarith, by linarith, ?_⟩
      ext <;> simp [points] <;> linarith
    have h34 : face points {1, 2, 5} ∩ face points {1, 4, 5} =
        face points ({1, 2, 5} ∩ {1, 4, 5}) := by
      refine face_inter_subset_of_inter ?_
      intro p ⟨hA, hB⟩
      rw [mem_T3] at hA; rw [mem_T4] at hB
      have hi : ({1, 2, 5} ∩ {1, 4, 5} : Finset (Fin 6)) = {1, 5} := by decide
      rw [hi, mem_face_pair]
      refine ⟨(p.2 - 1) / 3, p.1, by linarith, by linarith, by linarith, ?_⟩
      ext <;> simp [points] <;> linarith
    have h35 : face points {1, 2, 5} ∩ face points {2, 3, 5} =
        face points ({1, 2, 5} ∩ {2, 3, 5}) := by
      refine face_inter_subset_of_inter ?_
      intro p ⟨hA, hB⟩
      rw [mem_T3] at hA; rw [mem_T5] at hB
      have hi : ({1, 2, 5} ∩ {2, 3, 5} : Finset (Fin 6)) = {2, 5} := by decide
      rw [hi, mem_face_pair]
      refine ⟨1 - p.1, p.1, by linarith, by linarith, by linarith, ?_⟩
      ext <;> simp [points] <;> linarith
    have h36 : face points {1, 2, 5} ∩ face points {3, 4, 5} =
        face points ({1, 2, 5} ∩ {3, 4, 5}) := by
      refine face_inter_subset_of_inter ?_
      intro p ⟨hA, hB⟩
      rw [mem_T3] at hA; rw [mem_T6] at hB
      have hi : ({1, 2, 5} ∩ {3, 4, 5} : Finset (Fin 6)) = {5} := by decide
      rw [hi, mem_face_singleton]
      ext <;> simp [points] <;> linarith
    have h45 : face points {1, 4, 5} ∩ face points {2, 3, 5} =
        face points ({1, 4, 5} ∩ {2, 3, 5}) := by
      refine face_inter_subset_of_inter ?_
      intro p ⟨hA, hB⟩
      rw [mem_T4] at hA; rw [mem_T5] at hB
      have hi : ({1, 4, 5} ∩ {2, 3, 5} : Finset (Fin 6)) = {5} := by decide
      rw [hi, mem_face_singleton]
      ext <;> simp [points] <;> linarith
    have h46 : face points {1, 4, 5} ∩ face points {3, 4, 5} =
        face points ({1, 4, 5} ∩ {3, 4, 5}) := by
      refine face_inter_subset_of_inter ?_
      intro p ⟨hA, hB⟩
      rw [mem_T4] at hA; rw [mem_T6] at hB
      have hi : ({1, 4, 5} ∩ {3, 4, 5} : Finset (Fin 6)) = {4, 5} := by decide
      rw [hi, mem_face_pair]
      refine ⟨p.2 - 1, 2 - p.2, by linarith, by linarith, by linarith, ?_⟩
      ext <;> simp [points] <;> linarith
    have h56 : face points {2, 3, 5} ∩ face points {3, 4, 5} =
        face points ({2, 3, 5} ∩ {3, 4, 5}) := by
      refine face_inter_subset_of_inter ?_
      intro p ⟨hA, hB⟩
      rw [mem_T5] at hA; rw [mem_T6] at hB
      have hi : ({2, 3, 5} ∩ {3, 4, 5} : Finset (Fin 6)) = {3, 5} := by decide
      rw [hi, mem_face_pair]
      refine ⟨p.1 - 1, 2 - p.1, by linarith, by linarith, by linarith, ?_⟩
      ext <;> simp [points] <;> linarith
    intro S hS U hU
    simp only [triangles, Finset.mem_insert, Finset.mem_singleton] at hS hU
    rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hU with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · exact h01
    · exact h02
    · exact h03
    · exact h04
    · exact h05
    · exact h06
    · exact hsymm _ _ h01
    · simp
    · exact h12
    · exact h13
    · exact h14
    · exact h15
    · exact h16
    · exact hsymm _ _ h02
    · exact hsymm _ _ h12
    · simp
    · exact h23
    · exact h24
    · exact h25
    · exact h26
    · exact hsymm _ _ h03
    · exact hsymm _ _ h13
    · exact hsymm _ _ h23
    · simp
    · exact h34
    · exact h35
    · exact h36
    · exact hsymm _ _ h04
    · exact hsymm _ _ h14
    · exact hsymm _ _ h24
    · exact hsymm _ _ h34
    · simp
    · exact h45
    · exact h46
    · exact hsymm _ _ h05
    · exact hsymm _ _ h15
    · exact hsymm _ _ h25
    · exact hsymm _ _ h35
    · exact hsymm _ _ h45
    · simp
    · exact h56
    · exact hsymm _ _ h06
    · exact hsymm _ _ h16
    · exact hsymm _ _ h26
    · exact hsymm _ _ h36
    · exact hsymm _ _ h46
    · exact hsymm _ _ h56
    · simp

end MO81109Proof

theorem OMA.solution : type_of% @OMA.S_mo_81109.main :=
  ⟨fun _ A T hT => MO81109Proof.part1 A T hT,
    MO81109Proof.part2, MO81109Proof.part3⟩

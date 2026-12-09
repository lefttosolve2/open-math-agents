import FourCore

open Set AffineMap OMA.S_oeis_a290653

namespace TriLower

def FaceTouch (b : AffineBasis (Fin 3) ℝ Plane) (T : Set Plane) (i : Fin 3) :=
  ∃ p ∈ T, b.coord i p = 0

def FaceContact (b : AffineBasis (Fin 3) ℝ Plane) (T : Set Plane) (i : Fin 3) :=
  ∃ x ∈ T, ∃ y ∈ T, b.coord i x = 0 ∧ b.coord i y = 0 ∧ x ≠ y

private theorem in_rest (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (ht : ∀ i, 0 < t i) (K : Set Plane)
    (cov : convexHull ℝ (range b) ⊆ (⋃ i, homothety (b i) (t i) '' convexHull ℝ (range b)) ∪ K)
    (p : Plane) (lo : ∀ i, 0 ≤ b.coord i p) (hi : ∀ i, b.coord i p < 1-t i) : p ∈ K := by
  rcases cov (by rwa [b.convexHull_eq_nonneg_coord]) with h | h
  · obtain ⟨n,hn⟩ := mem_iUnion.mp h
    exact ((hi n).not_ge (corner_lower b n (ht n).le hn)).elim
  · exact h

/-- Every outer side meets the remainder, even when the two endpoint triangles exactly fill it. -/
theorem touch_remainder (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (ht : ∀ i, 0 < t i) (h1 : ∀ i, t i < 1) (K : Set Plane) (hc : IsClosed K)
    (cov : convexHull ℝ (range b) ⊆ (⋃ i, homothety (b i) (t i) '' convexHull ℝ (range b)) ∪ K)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hpair : t j + t k ≤ 1) : FaceTouch b K i := by
  let x := lineMap (b j) (b k) (t j)
  have cx (n : Fin 3) : b.coord n x =
      (1-t j) * (if n = j then 1 else 0) + t j * (if n = k then 1 else 0) := by
    simp [x, apply_lineMap, lineMap_apply_ring, b.coord_apply]
  let P (u : ℝ) := lineMap x (b i) u
  have cp (n : Fin 3) (u : ℝ) : b.coord n (P u) =
      (1-u) * b.coord n x + u * (if n=i then 1 else 0) := by
    simp [P, apply_lineMap, lineMap_apply_ring, b.coord_apply]
  have hmem : Ioo 0 (1-t i) ⊆ P ⁻¹' K := by
    intro u hu
    have hu' : 0 < 1-u := by linarith [ht i,hu.2]
    have un : ∀ n : Fin 3, n = i ∨ n = j ∨ n = k := fun n => by omega
    have lo (n : Fin 3) : 0 ≤ b.coord n (P u) := by
      rw [cp,cx]
      rcases un n with H | H | H <;> subst n
      · simpa [hij,hik] using hu.1.le
      · simpa [hjk,Ne.symm hij] using mul_nonneg hu'.le (sub_nonneg.mpr (h1 j).le)
      · simpa [Ne.symm hjk,Ne.symm hik] using mul_nonneg hu'.le (ht j).le
    have hi (n : Fin 3) : b.coord n (P u) < 1-t n := by
      rw [cp,cx]
      rcases un n with H | H | H <;> subst n
      · simpa [hij,hik] using hu.2
      · simp [hjk,Ne.symm hij]
        nlinarith [mul_pos hu.1 (sub_pos.mpr (h1 j))]
      · simp [Ne.symm hjk,Ne.symm hik]
        nlinarith [mul_pos hu.1 (ht j)]
    exact in_rest b t ht K cov _ lo hi
  have hp : Continuous P := by dsimp [P]; fun_prop
  have hcl := closure_minimal hmem (hc.preimage hp)
  rw [closure_Ioo (ne_of_lt (sub_pos.mpr (h1 i)))] at hcl
  have hx : x ∈ K := by
    have hh := hcl (show (0 : ℝ) ∈ Icc 0 (1-t i) from ⟨le_rfl, sub_nonneg.mpr (h1 i).le⟩)
    simpa [P] using hh
  exact ⟨x,hx, by simp [cx,hij,hik]⟩

/-- A genuine boundary gap covered by two tiles has a nontrivial contact with at least one of them. -/
theorem gap_two_remainders (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (ht : ∀ i, 0 < t i) (h1 : ∀ i, t i < 1) (U V : Set Plane)
    (cov : convexHull ℝ (range b) ⊆ (⋃ i, homothety (b i) (t i) '' convexHull ℝ (range b)) ∪ (U ∪ V))
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hgap : t j + t k < 1) : FaceContact b U i ∨ FaceContact b V i := by
  let p (s : ℝ) := lineMap (b j) (b k) s
  have c (n : Fin 3) (s : ℝ) : b.coord n (p s) =
      (1-s) * (if n = j then 1 else 0) + s * (if n = k then 1 else 0) := by
    simp [p, apply_lineMap, lineMap_apply_ring, b.coord_apply]
  have mem (s : ℝ) (hl : t j < s) (hr : s < 1-t k) : p s ∈ U ∪ V := by
    apply in_rest b t ht _ cov
    · intro n
      rw [c]
      have := ht j
      have := ht k
      split_ifs <;> linarith
    · intro n
      rw [c]
      by_cases hj : n = j
      · subst n; simp [hjk]; linarith
      by_cases hk : n = k
      · subst n; simp [Ne.symm hjk]; linarith
      simpa [hj,hk] using (sub_pos.mpr (h1 n))
  have inj : Function.Injective p := by
    intro s u h
    have he := congrArg (b.coord k) h
    simpa [c,Ne.symm hjk] using he
  let mid := (t j+(1-t k))/2
  let l := (t j+mid)/2
  let r := (mid+1-t k)/2
  have a : t j < l := by dsimp [l,mid]; linarith
  have d : l < mid := by dsimp [l,mid]; linarith
  have e : mid < r := by dsimp [r,mid]; linarith
  have z : r < 1-t k := by dsimp [r,mid]; linarith
  have con {D : Set Plane} {u v : ℝ} (hl : u < v) (hu : p u ∈ D) (hv : p v ∈ D) :
      FaceContact b D i := ⟨_,hu,_,hv,by simp [c,hij,hik],by simp [c,hij,hik],inj.ne hl.ne⟩
  rcases mem l a ((d.trans e).trans z) with x | x <;>
    rcases mem mid (a.trans d) (e.trans z) with y | y <;>
    rcases mem r ((a.trans d).trans e) z with z | z <;>
    first | exact Or.inl (con d x y) | exact Or.inr (con d x y)
          | exact Or.inl (con e y z) | exact Or.inr (con e y z)
          | exact Or.inl (con (d.trans e) x z) | exact Or.inr (con (d.trans e) x z)

end TriLower

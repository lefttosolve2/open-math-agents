import OMAReductions.R_Erdos91_erdos_91_R3

-- Step Erdos91.erdos_91.R3.H1: hypothesis H1 of reduction Erdos91.erdos_91.R3
-- Credit: @manolosake
-- H1 := ∀ᶠ n : ℕ in atTop, 2*minimalDistinctDistances ℝ² n < n-2

/-!
# An elementary strict half bound for distinct distances

Use the classical square lattice, but count a specific family of repeated
lengths instead of using the asymptotic count of sums of two squares.
The identity (5u)² + (5v)² = (4u - 3v)² + (3u + 4v)² supplies a whole
rectangle of redundant vectors. A residue class keeps their replacements
outside the deleted rectangle, even after sorting the coordinates.
-/

open Finset Filter

private def triangle (k : ℕ) : Finset (ℕ × ℕ) :=
  ((range k) ×ˢ (range k)).filter fun p => p.2 ≤ p.1

private lemma in_triangle {k x y : ℕ} :
    (x,y) ∈ triangle k ↔ x < k ∧ y ≤ x := by
  simp only [triangle, mem_filter, mem_product, mem_range]
  omega

private lemma triangle_count (k : ℕ) :
    2 * (triangle k).card = k * (k+1) := by
  have hc : (triangle k).card = ∑ i ∈ range k, (i+1) := by
    rw [triangle, card_filter, sum_product]
    apply sum_congr rfl
    intro i hi
    change (∑ j ∈ range k, if j ≤ i then 1 else 0) = i+1
    rw [← card_filter]
    have he : (range k).filter (fun j => j ≤ i) = range (i+1) := by
      ext j
      simp only [mem_filter, mem_range]
      have := mem_range.mp hi
      omega
    rw [he, card_range]
  rw [hc]
  clear hc
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add 2, ih]
    ring

private def redundant (r : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (5 * (10*r + 5*p.1 + 1), 5 * (5*p.2))

private def holes (r : ℕ) : Finset (ℕ × ℕ) :=
  ((range r) ×ˢ (range r)).image (redundant r)

private lemma holes_count (r : ℕ) : (holes r).card = r*r := by
  have hinj : Function.Injective (redundant r) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    simp only [redundant, Prod.mk.injEq] at he ⊢
    omega
  rw [holes, card_image_of_injective _ hinj, card_product, card_range]

private lemma holes_subset {k r : ℕ} (h : 100*r ≤ k) : holes r ⊆ triangle k := by
  intro z hz
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hz
  simp only [mem_product,mem_range] at hab
  rw [redundant, in_triangle]
  omega

private def sqLen (v : ℕ × ℕ) := v.1 ^ 2 + v.2 ^ 2

private lemma sorted_pair {x y k : ℕ} (hx : x < k) (hy : y < k) :
    (max x y, min x y) ∈ triangle k ∧
    sqLen (max x y, min x y) = x^2+y^2 := by
  rw [in_triangle]
  constructor
  · omega
  · rcases le_total x y with h|h
    · simp [sqLen, max_eq_right h, min_eq_left h, add_comm]
    · simp [sqLen, max_eq_left h, min_eq_right h]

private lemma keep_length {k r : ℕ} (h : 100*r ≤ k) (p : ℕ × ℕ) (hp : p ∈ triangle k) :
    ∃ q ∈ triangle k \ holes r, sqLen q = sqLen p := by
  by_cases hd : p ∈ holes r
  · obtain ⟨⟨a,b⟩, hab, rfl⟩ := mem_image.mp hd
    simp only [mem_product, mem_range] at hab
    let u := 10*r + 5*a + 1
    let v := 5*b
    let x := 4*u - 3*v
    let y := 3*u + 4*v
    obtain ⟨ht,he⟩ := sorted_pair (x := x) (y := y) (k := k) (by omega) (by omega)
    have keep : (max x y, min x y) ∉ holes r := by
      intro bad
      obtain ⟨⟨c,d⟩,_,eq⟩ := mem_image.mp bad
      simp only [redundant, Prod.mk.injEq] at eq
      omega
    refine ⟨_, mem_sdiff.mpr ⟨ht,keep⟩, he.trans ?_⟩
    change x^2+y^2 = (5*u)^2+(5*v)^2
    have ex : x + 3*v = 4*u := by omega
    have ee := congrArg (fun t : ℕ => t^2) ex
    have ef := congrArg (fun t : ℕ => t*v) ex
    change x^2+(3*u+4*v)^2 = _
    nlinarith only [ee, ef]
  · exact ⟨p, mem_sdiff.mpr ⟨hp,hd⟩,rfl⟩

private noncomputable def gridPt (p : ℕ × ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)]

private lemma grid_inj : Function.Injective gridPt := by
  intro x y h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  simp [gridPt] at h0 h1
  exact Prod.ext h0 h1

private def gap (a b : ℕ) := (a-b)+(b-a)

private lemma gap_sq (a b : ℕ) : (gap a b : ℝ)^2 = ((a : ℝ) - (b : ℝ))^2 := by
  unfold gap
  rcases le_total b a with h|h
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h]
    ring

private lemma grid_sq (a b : ℕ × ℕ) :
    dist (gridPt a) (gridPt b) ^ 2 =
      ((gap a.1 b.1 : ℝ)^2 + (gap a.2 b.2 : ℝ)^2) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, gap_sq, gap_sq]
  simp [gridPt,Real.dist_eq,sq_abs]

private lemma count_grid {k r n : ℕ} (h : 100*r ≤ k) (hn : n ≤ k*k) :
    minimalDistinctDistances (EuclideanSpace ℝ (Fin 2)) n ≤
      (triangle k \ holes r).card := by
  classical
  let grid := ((range k) ×ˢ (range k)).image gridPt
  have hgrid : grid.card = k*k := by
    unfold grid
    rw [card_image_of_injective _ grid_inj, card_product, card_range]
  obtain ⟨A,hA,hnA⟩ := exists_subset_card_eq (hn.trans hgrid.ge)
  refine le_trans (b := distinctDistances A) (Nat.sInf_le ⟨A, hnA, rfl⟩) ?_
  let radius := fun p : ℕ × ℕ => Real.sqrt (sqLen p)
  refine le_trans (b := ((triangle k \ holes r).image radius).card) (card_le_card ?_) card_image_le
  intro l hl
  obtain ⟨⟨x,y⟩, hxy, rfl⟩ := mem_image.mp hl
  obtain ⟨hx,hy,_⟩ := mem_offDiag.mp hxy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp (hA hx)
  obtain ⟨b,hb,rfl⟩ := mem_image.mp (hA hy)
  simp only [mem_product,mem_range] at ha hb
  obtain ⟨ht,he⟩ := sorted_pair (k := k) (x := gap a.1 b.1) (y := gap a.2 b.2)
    (by unfold gap; omega) (by unfold gap; omega)
  obtain ⟨q,hq,eq⟩ := keep_length h _ ht
  refine mem_image.mpr ⟨q,hq,?_⟩
  change Real.sqrt (sqLen q) = dist (gridPt a) (gridPt b)
  rw [eq, he, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, ← grid_sq, Real.sqrt_sq dist_nonneg]

theorem OMA.solution : OMA.R_Erdos91_erdos_91_R3.H1 := by
  filter_upwards [eventually_ge_atTop (100000 * 100000 : ℕ)] with n hn
  let k := n.sqrt + 1
  let r := k/100
  have hkr : 100*r ≤ k := Nat.mul_div_le k 100
  have hs := Nat.le_sqrt.mpr hn
  have hr : 1000 ≤ r := by omega
  have hk : k ≤ 100*r + 99 := by omega
  have hcount := count_grid (n := n) hkr (Nat.lt_succ_sqrt n).le
  have hcard := card_sdiff_add_card_eq_card (holes_subset hkr)
  rw [holes_count] at hcard
  have ht := triangle_count k
  have hsq := Nat.sqrt_le n
  have hsave : 3*k + 2 < 2*(r*r) := by nlinarith [Nat.mul_le_mul_right r hr]
  have hb : k*(k+1) + 2 < n + 2 * (r*r) := by
    dsimp only [k] at hsave ⊢
    nlinarith
  omega

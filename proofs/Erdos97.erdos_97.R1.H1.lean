import OMAReductions.R_Erdos97_erdos_97_R1

-- Credit: @Oceanswave
/-! Planar similarity normalization (`p₀ ↦ (0, 0)`, `q₁ ↦ (1, 0)`), `n ≥ 5`, and barycentric
`ConvexIndep` unpacking bridge (`Erdos97.erdos_97.R1.H1`). -/

open EuclideanGeometry
open scoped Classical

private lemma dist_sq_eq_coords (p q : ℝ²) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

theorem OMA.solution : OMA.R_Erdos97_erdos_97_R1.H1 := by
  intro h2 A hAne hconv h4
  obtain ⟨p₀, hp₀⟩ := hAne
  obtain ⟨r₀, hr₀_pos, hr₀_card⟩ := h4 p₀ hp₀
  let S₀ := A.filter fun q => dist p₀ q = r₀
  have hS₀_card : 4 ≤ S₀.card := hr₀_card
  have hp₀_notMem : p₀ ∉ S₀ := by
    simp only [S₀, Finset.mem_filter, dist_self, not_and]
    intro _ h0
    linarith
  have hS₀_sub : S₀ ⊆ A.erase p₀ := by
    intro q hq
    rw [Finset.mem_erase]
    have hq' := Finset.mem_filter.mp hq
    refine ⟨?_, hq'.1⟩
    rintro rfl
    exact hp₀_notMem hq
  have hn5 : 5 ≤ A.card := by
    have h1 : S₀.card ≤ (A.erase p₀).card := Finset.card_le_card hS₀_sub
    have h2' : (A.erase p₀).card + 1 = A.card := Finset.card_erase_add_one hp₀
    omega
  have hS₀_ne : S₀.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨q₁, hq₁_S₀⟩ := hS₀_ne
  have hq₁_A : q₁ ∈ A := (Finset.mem_filter.mp hq₁_S₀).1
  have hq₁_dist : dist p₀ q₁ = r₀ := (Finset.mem_filter.mp hq₁_S₀).2
  have hq₁_ne : q₁ ≠ p₀ := fun h => hp₀_notMem (h ▸ hq₁_S₀)
  let n := A.card
  let A_rest := (A.erase p₀).erase q₁
  have hq₁_erase : q₁ ∈ A.erase p₀ := Finset.mem_erase.mpr ⟨hq₁_ne, hq₁_A⟩
  have hrest_card : A_rest.card = n - 2 := by
    have h1 : (A.erase p₀).card + 1 = n := Finset.card_erase_add_one hp₀
    have h2' : A_rest.card + 1 = (A.erase p₀).card := Finset.card_erase_add_one hq₁_erase
    omega
  let eRest : Fin (n - 2) ≃ A_rest := (Fintype.equivFinOfCardEq (by simpa using hrest_card)).symm
  let P : Fin n → ℝ² := fun i =>
    if h0 : i.1 = 0 then p₀
    else if h1 : i.1 = 1 then q₁
    else (eRest ⟨i.1 - 2, by omega⟩).1
  have hP0 : P ⟨0, by omega⟩ = p₀ := by simp [P]
  have hP1 : P ⟨1, by omega⟩ = q₁ := by simp [P]
  have hP_mem : ∀ i : Fin n, P i ∈ A := by
    intro i
    dsimp only [P]
    split_ifs with h0 h1
    · exact hp₀
    · exact hq₁_A
    · have hm := (eRest ⟨i.1 - 2, by omega⟩).2
      exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)
  have hP_inj : Function.Injective P := by
    intro i j hij
    have hmem_rest : ∀ (k : Fin n) (hk0 : k.1 ≠ 0) (hk1 : k.1 ≠ 1),
        P k ∈ A_rest := by
      intro k hk0 hk1
      simp only [P, hk0, hk1, ↓reduceDIte]
      exact (eRest ⟨k.1 - 2, by omega⟩).2
    have hP_eq0 : ∀ (k : Fin n), k.1 = 0 → P k = p₀ := fun k hk => by simp [P, hk]
    have hP_eq1 : ∀ (k : Fin n), k.1 = 1 → P k = q₁ := fun k hk => by
      simp [P, hk]
    by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
    · exact Fin.ext (by omega)
    · by_cases hj1 : j.1 = 1
      · rw [hP_eq0 i hi0, hP_eq1 j hj1] at hij
        exact (hq₁_ne hij.symm).elim
      · have hmr := hmem_rest j hj0 hj1
        rw [hP_eq0 i hi0] at hij
        rw [← hij] at hmr
        exact ((Finset.mem_erase.mp (Finset.mem_of_mem_erase hmr)).1 rfl).elim
    · by_cases hi1 : i.1 = 1
      · rw [hP_eq1 i hi1, hP_eq0 j hj0] at hij
        exact (hq₁_ne hij).elim
      · have hmr := hmem_rest i hi0 hi1
        rw [hP_eq0 j hj0] at hij
        rw [hij] at hmr
        exact ((Finset.mem_erase.mp (Finset.mem_of_mem_erase hmr)).1 rfl).elim
    · by_cases hi1 : i.1 = 1 <;> by_cases hj1 : j.1 = 1
      · exact Fin.ext (by omega)
      · have hmr := hmem_rest j hj0 hj1
        rw [hP_eq1 i hi1] at hij
        rw [← hij] at hmr
        exact ((Finset.mem_erase.mp hmr).1 rfl).elim
      · have hmr := hmem_rest i hi0 hi1
        rw [hP_eq1 j hj1] at hij
        rw [hij] at hmr
        exact ((Finset.mem_erase.mp hmr).1 rfl).elim
      · simp only [P, hi0, hi1, hj0, hj1, ↓reduceDIte] at hij
        have heq := eRest.injective (Subtype.ext hij)
        have hval : i.1 - 2 = j.1 - 2 := congrArg Fin.val heq
        exact Fin.ext (by omega)
  have hP_image : Finset.univ.image P = A := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      exact hP_mem i
    · rw [Finset.card_image_of_injective _ hP_inj, Finset.card_univ, Fintype.card_fin]
  -- Unit vector u = (q₁ - p₀) / r₀
  let u₀ : ℝ := (q₁ 0 - p₀ 0) / r₀
  let u₁ : ℝ := (q₁ 1 - p₀ 1) / r₀
  have hu_norm : u₀ ^ 2 + u₁ ^ 2 = 1 := by
    have hsq := dist_sq_eq_coords p₀ q₁
    rw [hq₁_dist] at hsq
    have hr0 : r₀ ≠ 0 := hr₀_pos.ne'
    dsimp only [u₀, u₁]
    field_simp
    nlinarith
  -- Similarity-normalized coordinates: R ((P i - p₀) / r₀)
  let x : Fin n → ℝ := fun i => u₀ * ((P i 0 - p₀ 0) / r₀) + u₁ * ((P i 1 - p₀ 1) / r₀)
  let y : Fin n → ℝ := fun i => -u₁ * ((P i 0 - p₀ 0) / r₀) + u₀ * ((P i 1 - p₀ 1) / r₀)
  have hdist_xy : ∀ i j : Fin n,
      (x i - x j) ^ 2 + (y i - y j) ^ 2 = (dist (P i) (P j) / r₀) ^ 2 := by
    intro i j
    have hsq := dist_sq_eq_coords (P i) (P j)
    have hr0 : r₀ ≠ 0 := hr₀_pos.ne'
    dsimp only [x, y]
    rw [div_pow, hsq]
    have hpoly :
        (u₀ * ((P i 0 - p₀ 0) / r₀) + u₁ * ((P i 1 - p₀ 1) / r₀) -
            (u₀ * ((P j 0 - p₀ 0) / r₀) + u₁ * ((P j 1 - p₀ 1) / r₀))) ^ 2 +
        (-u₁ * ((P i 0 - p₀ 0) / r₀) + u₀ * ((P i 1 - p₀ 1) / r₀) -
            (-u₁ * ((P j 0 - p₀ 0) / r₀) + u₀ * ((P j 1 - p₀ 1) / r₀))) ^ 2 =
        (u₀ ^ 2 + u₁ ^ 2) * (((P i 0 - P j 0) ^ 2 + (P i 1 - P j 1) ^ 2) / r₀ ^ 2) := by
      field_simp
      ring
    rw [hpoly, hu_norm, one_mul]
  let r : Fin n → ℝ := fun i =>
    if i.1 = 0 then r₀ else Classical.choose (h4 (P i) (hP_mem i))
  have hr_pos : ∀ i : Fin n, 0 < r i := by
    intro i
    dsimp only [r]
    split_ifs
    · exact hr₀_pos
    · exact (Classical.choose_spec (h4 (P i) (hP_mem i))).1
  have hr_card : ∀ i : Fin n, 4 ≤ (A.filter fun q => dist (P i) q = r i).card := by
    intro i
    dsimp only [r]
    split_ifs with h0
    · have hPi : P i = p₀ := by simp [P, h0]
      rw [hPi]; exact hr₀_card
    · exact (Classical.choose_spec (h4 (P i) (hP_mem i))).2
  let s : Fin n → ℝ := fun i => (r i / r₀) ^ 2
  have hx0 : x ⟨0, by omega⟩ = 0 := by simp [x, hP0]
  have hy0 : y ⟨0, by omega⟩ = 0 := by simp [y, hP0]
  have hx1 : x ⟨1, by omega⟩ = 1 := by
    dsimp only [x]
    rw [hP1]
    change u₀ * u₀ + u₁ * u₁ = 1
    nlinarith
  have hy1 : y ⟨1, by omega⟩ = 0 := by
    dsimp only [y]
    rw [hP1]
    change -u₁ * u₀ + u₀ * u₁ = 0
    ring
  have hs0 : s ⟨0, by omega⟩ = 1 := by
    dsimp only [s, r]
    simp [div_self hr₀_pos.ne']
  have hs_pos : ∀ i : Fin n, 0 < s i := fun i => sq_pos_of_pos (div_pos (hr_pos i) hr₀_pos)
  have hxy_inj : ∀ i j : Fin n, i ≠ j → x i ≠ x j ∨ y i ≠ y j := by
    intro i j hij
    by_contra h
    push Not at h
    have hsq := hdist_xy i j
    rw [h.1, h.2, sub_self, sub_self] at hsq
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hsq
    have hdz : dist (P i) (P j) / r₀ = 0 := sq_eq_zero_iff.mp hsq.symm
    have hdist0 : dist (P i) (P j) = 0 := (div_eq_zero_iff.mp hdz).resolve_right hr₀_pos.ne'
    exact hij (hP_inj (dist_eq_zero.mp hdist0))
  have hxy_conv : ∀ i : Fin n, ∀ w : Fin n → ℝ, (∀ j, 0 ≤ w j) → (∑ j, w j = 1) → w i = 0 →
      ∑ j, w j * x j ≠ x i ∨ ∑ j, w j * y j ≠ y i := by
    intro i w hw_nn hw_sum hwi
    by_contra h
    push Not at h
    -- Recover P i = ∑ j, w j • P j via inverse similarity
    have hrec0 : ∀ j : Fin n, P j 0 = p₀ 0 + r₀ * (u₀ * x j - u₁ * y j) := by
      intro j
      have hr0 : r₀ ≠ 0 := hr₀_pos.ne'
      dsimp only [x, y]
      have hpoly : r₀ * (u₀ * (u₀ * ((P j 0 - p₀ 0) / r₀) + u₁ * ((P j 1 - p₀ 1) / r₀)) -
          u₁ * (-u₁ * ((P j 0 - p₀ 0) / r₀) + u₀ * ((P j 1 - p₀ 1) / r₀))) =
          (u₀ ^ 2 + u₁ ^ 2) * (P j 0 - p₀ 0) := by
        field_simp
        ring
      rw [hpoly, hu_norm, one_mul]
      ring
    have hrec1 : ∀ j : Fin n, P j 1 = p₀ 1 + r₀ * (u₁ * x j + u₀ * y j) := by
      intro j
      have hr0 : r₀ ≠ 0 := hr₀_pos.ne'
      dsimp only [x, y]
      have hpoly : r₀ * (u₁ * (u₀ * ((P j 0 - p₀ 0) / r₀) + u₁ * ((P j 1 - p₀ 1) / r₀)) +
          u₀ * (-u₁ * ((P j 0 - p₀ 0) / r₀) + u₀ * ((P j 1 - p₀ 1) / r₀))) =
          (u₀ ^ 2 + u₁ ^ 2) * (P j 1 - p₀ 1) := by
        field_simp
        ring
      rw [hpoly, hu_norm, one_mul]
      ring
    have hsum_coord : ∀ (s : Finset (Fin n)) (c : Fin 2),
        (∑ j ∈ s, w j • P j) c = ∑ j ∈ s, w j * P j c := by
      intro s c
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [ih]
    have hsum_P : ∑ j : Fin n, w j • P j = P i := by
      ext c
      rw [hsum_coord Finset.univ c]
      fin_cases c
      · calc
          ∑ j : Fin n, w j * P j 0
              = ∑ j : Fin n, (w j * p₀ 0 + r₀ * u₀ * (w j * x j) - r₀ * u₁ * (w j * y j)) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [hrec0 j]; ring
          _ = (∑ j : Fin n, w j) * p₀ 0 + r₀ * u₀ * (∑ j : Fin n, w j * x j) -
                r₀ * u₁ * (∑ j : Fin n, w j * y j) := by
                simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
                  ← Finset.mul_sum]
          _ = P i 0 := by rw [hw_sum, h.1, h.2, hrec0 i]; ring
      · calc
          ∑ j : Fin n, w j * P j 1
              = ∑ j : Fin n, (w j * p₀ 1 + r₀ * u₁ * (w j * x j) + r₀ * u₀ * (w j * y j)) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [hrec1 j]; ring
          _ = (∑ j : Fin n, w j) * p₀ 1 + r₀ * u₁ * (∑ j : Fin n, w j * x j) +
                r₀ * u₀ * (∑ j : Fin n, w j * y j) := by
                simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
          _ = P i 1 := by rw [hw_sum, h.1, h.2, hrec1 i]; ring
    have hsum_erase : ∑ j ∈ Finset.univ.erase i, w j = 1 := by
      rw [← Finset.add_sum_erase Finset.univ w (Finset.mem_univ i), hwi, zero_add] at hw_sum
      exact hw_sum
    have hcomb_erase : ∑ j ∈ Finset.univ.erase i, w j • P j = P i := by
      rw [← Finset.add_sum_erase Finset.univ (fun j => w j • P j) (Finset.mem_univ i), hwi,
        zero_smul, zero_add] at hsum_P
      exact hsum_P
    have hmem_hull : P i ∈ convexHull ℝ ((A : Set ℝ²) \ {P i}) := by
      have hmem : ∑ j ∈ Finset.univ.erase i, w j • P j ∈ convexHull ℝ ((A : Set ℝ²) \ {P i}) := by
        refine (convex_convexHull ℝ ((A : Set ℝ²) \ {P i})).sum_mem (fun j _ => hw_nn j) hsum_erase ?_
        intro j hj
        refine subset_convexHull ℝ _ ?_
        refine ⟨Finset.mem_coe.mpr (hP_mem j), ?_⟩
        simp only [Set.mem_singleton_iff]
        exact fun heq => (Finset.mem_erase.mp hj).1 (hP_inj heq)
      rwa [hcomb_erase] at hmem
    exact hconv (P i) (Finset.mem_coe.mpr (hP_mem i)) hmem_hull
  refine h2 n hn5 x y s hx0 hy0 hx1 hy1 hs0 hs_pos hxy_inj hxy_conv ?_
  intro i
  have hcard_eq : (Finset.univ.filter fun j : Fin n => (x i - x j) ^ 2 + (y i - y j) ^ 2 = s i).card =
      (A.filter fun q => dist (P i) q = r i).card := by
    have hfilt : (Finset.univ.filter fun j : Fin n =>
          (x i - x j) ^ 2 + (y i - y j) ^ 2 = s i).image P =
        A.filter fun q => dist (P i) q = r i := by
      ext q
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩
        refine ⟨hP_mem j, ?_⟩
        rw [hdist_xy i j] at hj
        have h1 : dist (P i) (P j) / r₀ = r i / r₀ := by
          have ha : 0 ≤ dist (P i) (P j) / r₀ := div_nonneg dist_nonneg hr₀_pos.le
          have hb : 0 ≤ r i / r₀ := div_nonneg (hr_pos i).le hr₀_pos.le
          nlinarith
        exact (div_left_inj' hr₀_pos.ne').mp h1
      · rintro ⟨hqA, hqdist⟩
        rw [← hP_image] at hqA
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hqA
        exact ⟨j, by rw [hdist_xy i j, hqdist], rfl⟩
    rw [← hfilt, Finset.card_image_of_injective _ hP_inj]
  rw [hcard_eq]
  exact hr_card i

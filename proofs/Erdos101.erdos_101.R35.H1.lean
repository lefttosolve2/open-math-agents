import OMAReductions.R_Erdos101_erdos_101_R35

private lemma r35_lineMap_coord (p q : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap p q r) i = (1 - r) * p i + r * q i := by
  rw [AffineMap.lineMap_apply_module]
  simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R35.H1 := by
  classical
  intro S B hB
  let badY : Finset ℝ := (S ×ˢ S).image (fun pq => (pq.1 1 + pq.2 1) / 2)
  obtain ⟨y₀, hy₀⟩ := Infinite.exists_notMem_finset badY
  let badX : Finset ℝ := (S ×ˢ S).image (fun pq =>
    ((pq.1 0 ^ 2 + (pq.1 1 - y₀) ^ 2) - (pq.2 0 ^ 2 + (pq.2 1 - y₀) ^ 2)) /
      (2 * (pq.1 0 - pq.2 0)))
  obtain ⟨x₀, hx₀⟩ := Infinite.exists_notMem_finset badX
  let o : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then x₀ else y₀)
  have ho0 : o 0 = x₀ := rfl
  have ho1 : o 1 = y₀ := rfl
  have hinj : Set.InjOn (fun p : EuclideanSpace ℝ (Fin 2) => (p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2)
      (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro p hp q hq heq
    dsimp only at heq
    rw [ho0, ho1] at heq
    by_contra hne
    by_cases h0 : p 0 = q 0
    · have h1ne : p 1 ≠ q 1 := by
        intro h1; apply hne; ext i; fin_cases i
        · simpa using h0
        · simpa using h1
      have hsq : (p 1 - y₀) ^ 2 = (q 1 - y₀) ^ 2 := by rw [h0] at heq; linarith
      have hy : y₀ = (p 1 + q 1) / 2 := by
        have hfac : (p 1 - q 1) * (p 1 + q 1 - 2 * y₀) = 0 := by linarith
        have := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr h1ne)
        linarith
      apply hy₀
      rw [hy]
      exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩
    · have hden : 2 * (p 0 - q 0) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr h0)
      have hx : x₀ = ((p 0 ^ 2 + (p 1 - y₀) ^ 2) - (q 0 ^ 2 + (q 1 - y₀) ^ 2)) /
          (2 * (p 0 - q 0)) := by
        field_simp [hden]; linarith
      apply hx₀
      rw [hx]
      exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩
  have hex_pq : ∀ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
      ∃ pq : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        L ∈ B → pq.1 ≠ pq.2 ∧ L = affineSpan ℝ ({pq.1, pq.2} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro L
    by_cases hL : L ∈ B
    · rcases (hB L hL).1 with ⟨p, _, q, _, hpq, hLeq⟩
      exact ⟨(p, q), fun _ => ⟨hpq, hLeq.symm⟩⟩
    · exact ⟨(0, 0), fun h => absurd h hL⟩
  choose pq hpq using hex_pq
  let A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) → ℝ := fun L => -((pq L).2 1 - (pq L).1 1)
  let Bc : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) → ℝ := fun L => (pq L).2 0 - (pq L).1 0
  let C : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) → ℝ :=
    fun L => A L * ((pq L).1 0 - o 0) + Bc L * ((pq L).1 1 - o 1)
  refine ⟨o, A, Bc, C, hinj, fun L hL => ?_⟩
  obtain ⟨hne, hLeq⟩ := hpq L hL
  set p := (pq L).1
  set q := (pq L).2
  have hpos : 0 < A L ^ 2 + Bc L ^ 2 := by
    by_contra hle; push_neg at hle
    have h0 : p 0 = q 0 := by
      dsimp only [A, Bc] at hle; dsimp only [p, q]
      nlinarith only [hle, sq_nonneg ((pq L).2 0 - (pq L).1 0), sq_nonneg ((pq L).2 1 - (pq L).1 1)]
    have h1 : p 1 = q 1 := by
      dsimp only [A, Bc] at hle; dsimp only [p, q]
      nlinarith only [hle, sq_nonneg ((pq L).2 0 - (pq L).1 0), sq_nonneg ((pq L).2 1 - (pq L).1 1)]
    apply hne; ext i; fin_cases i
    · simpa using h0
    · simpa using h1
  have hmem : ∀ x : EuclideanSpace ℝ (Fin 2),
      x ∈ L ↔ A L * (x 0 - o 0) + Bc L * (x 1 - o 1) = C L := by
    intro x
    rw [hLeq, mem_affineSpan_pair_iff_exists_lineMap_eq]
    constructor
    · rintro ⟨r, rfl⟩
      rw [r35_lineMap_coord, r35_lineMap_coord]
      rw [← hLeq]; dsimp only [A, Bc, C, p, q]; ring
    · intro heq
      have hD : (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 ≠ 0 := by
        dsimp only [A, Bc] at hpos; dsimp only [p, q]; linarith
      set t := ((x 0 - p 0) * (q 0 - p 0) + (x 1 - p 1) * (q 1 - p 1)) /
        ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2)
      have hdet : (x 0 - p 0) * (q 1 - p 1) - (x 1 - p 1) * (q 0 - p 0) = 0 := by
        rw [← hLeq] at heq; dsimp only [C, A, Bc] at heq; dsimp only [p, q]; linarith
      refine ⟨t, ?_⟩
      have h0 : (AffineMap.lineMap p q t) 0 = x 0 := by
        rw [r35_lineMap_coord]; dsimp only [t]; field_simp [hD]; linear_combination -(q 1 - p 1) * hdet
      have h1 : (AffineMap.lineMap p q t) 1 = x 1 := by
        rw [r35_lineMap_coord]; dsimp only [t]; field_simp [hD]; linear_combination (q 0 - p 0) * hdet
      ext i; fin_cases i
      · simpa using h0
      · simpa using h1
  have hinjL : Set.InjOn (fun x : EuclideanSpace ℝ (Fin 2) => Bc L * (x 0 - o 0) - A L * (x 1 - o 1))
      (L : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro x hx y hy hτ
    have hxC := (hmem x).mp hx
    have hyC := (hmem y).mp hy
    have h0 : x 0 = y 0 := by
      have hm : (A L ^ 2 + Bc L ^ 2) * (x 0 - y 0) = 0 := by
        linear_combination A L * (hxC - hyC) + Bc L * hτ
      linarith [(mul_eq_zero.mp hm).resolve_left hpos.ne']
    have h1 : x 1 = y 1 := by
      have hm : (A L ^ 2 + Bc L ^ 2) * (x 1 - y 1) = 0 := by
        linear_combination Bc L * (hxC - hyC) - A L * hτ
      linarith [(mul_eq_zero.mp hm).resolve_left hpos.ne']
    ext i; fin_cases i
    · simpa using h0
    · simpa using h1
  refine ⟨hpos, hmem, hinjL, fun x hx => ?_⟩
  have hxC := (hmem x).mp hx
  rw [← hxC]
  ring

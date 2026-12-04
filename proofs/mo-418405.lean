import OMAStatements.S_mo_418405

namespace OMA.X_mo_418405

open Matrix Finset OMA.S_mo_418405

variable {K : Type*} [Field K] [CharZero K]

private noncomputable def mono {n : ℕ} (x : Fin n → K) (e : Fin n → ℕ) : K :=
  ∏ i, x i ^ e i

private theorem scalar_cell (w x y : K) (r : ℕ) :
    PowerSeries.coeff r (cell w x y) =
      ∑ h : Fin (r+1), cellWeight w r h.val * x^h.val * y^(r-h.val) := by
  rw [cell, PowerSeries.coeff_rescale, PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one,
    neg_pow, add_pow]
  rw [Fin.sum_univ_eq_sum_range (fun h => cellWeight w r h * x^h * y^(r-h))]
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro h hh
  unfold cellWeight
  ring

private theorem mono_split {m n : ℕ} (x : Fin m → K) (y : Fin n → K)
    {d : ℕ} (a : Atom m n d) :
    (∏ i : Grid m n, x i.1 ^ (a.2 i).val) = mono x (rowDegree a) ∧
    (∏ i : Grid m n, y i.2 ^ (a.1.val i - (a.2 i).val)) = mono y (colDegree a) := by
  constructor
  · simp only [mono, rowDegree, Fintype.prod_prod_type, ← Finset.prod_pow_eq_pow_sum]
  · simp only [mono, colDegree, Fintype.prod_prod_type, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_comm

private theorem coeff_atoms {m n : ℕ} (d : ℕ) (w : K) (x : Fin m → K) (y : Fin n → K) :
    productCoeff d w x y =
      ∑ a : Atom m n d, weight w a * mono x (rowDegree a) * mono y (colDegree a) := by
  classical
  rw [productCoeff, PowerSeries.coeff_prod, ← Finset.sum_attach, ← Finset.univ_eq_attach,
    Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro g hg
  simp_rw [scalar_cell]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro h hh
  let a : Atom m n d := ⟨g,h⟩
  change (∏ i : Grid m n, cellWeight w (a.1.val i) (a.2 i).val *
    x i.1 ^ (a.2 i).val * y i.2 ^ (a.1.val i - (a.2 i).val)) = _
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, (mono_split x y a).1,
    (mono_split x y a).2]
  rfl

private theorem coeff_perm {m n : ℕ} (d : ℕ) (w : K) (x : Fin m → K) (y : Fin n → K)
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    productCoeff d w (x ∘ σ) (y ∘ τ) = productCoeff d w x y := by
  unfold productCoeff
  congr 1
  exact (Equiv.prodCongr σ τ).prod_comp (fun i : Grid m n => cell w (x i.1) (y i.2))

private theorem alt_expansion {n : ℕ} (x : Fin n → K) (e : Fin n → ℕ) :
    alternant x e = ∑ σ : Equiv.Perm (Fin n), sgn σ * mono (x ∘ σ) e := by
  simp [alternant, Matrix.det_apply, Units.smul_def, sgn, mono]

private theorem mono_shift {n : ℕ} (x : Fin n → K) (e : Fin n → ℕ) :
    mono x (shifted e) = mono x stair * mono x e := by
  simp only [mono, shifted, stair, pow_add, Finset.prod_mul_distrib]

private theorem alt_shift_expansion {n : ℕ} (x : Fin n → K) (e : Fin n → ℕ) :
    alternant x (shifted e) =
      ∑ σ : Equiv.Perm (Fin n), (sgn σ * mono (x ∘ σ) stair) * mono (x ∘ σ) e := by
  simp_rw [alt_expansion, mono_shift, mul_assoc]

private theorem alt_atoms {m n : ℕ} (d : ℕ) (w : K) (x : Fin m → K) (y : Fin n → K) :
    (∑ a : Atom m n d, weight w a * alternant x (shifted (rowDegree a)) *
      alternant y (shifted (colDegree a))) =
    productCoeff d w x y * alternant x stair * alternant y stair := by
  classical
  let f : Equiv.Perm (Fin m) → K := fun σ => sgn σ * mono (x ∘ σ) stair
  let g : Equiv.Perm (Fin n) → K := fun τ => sgn τ * mono (y ∘ τ) stair
  let h (a : Atom m n d) (τ : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin m)) :=
    weight w a * (f σ * mono (x ∘ σ) (rowDegree a)) * (g τ * mono (y ∘ τ) (colDegree a))
  have reorder : (∑ a, ∑ τ, ∑ σ, h a τ σ) = ∑ τ, ∑ σ, ∑ a, h a τ σ := by
    calc
      _ = ∑ τ, ∑ a, ∑ σ, h a τ σ :=
        Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      _ = _ := Finset.sum_congr rfl fun τ _ =>
        Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
  calc
    _ = ∑ τ, ∑ σ, f σ * g τ * productCoeff d w x y := by
      simp_rw [alt_shift_expansion, Finset.mul_sum, Finset.sum_mul]
      change (∑ a, ∑ τ, ∑ σ, h a τ σ) = _
      rw [reorder]
      refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ => ?_
      calc
        _ = f σ * g τ * ∑ a : Atom m n d, weight w a * mono (x ∘ σ) (rowDegree a) *
              mono (y ∘ τ) (colDegree a) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by dsimp [h]; ring
        _ = _ := by rw [← coeff_atoms, coeff_perm]
    _ = _ := by
      rw [alt_expansion x stair, alt_expansion y stair]
      simp only [Finset.sum_mul, Finset.mul_sum]
      change (∑ τ, ∑ σ, f σ * g τ * productCoeff d w x y) =
        ∑ τ, ∑ σ, productCoeff d w x y * f σ * g τ
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem alt_zero {n : ℕ} (x : Fin n → K) (e : Fin n → ℕ)
    (h : ¬ Function.Injective e) : alternant x e = 0 := by
  have hh : ∃ i j, e i = e j ∧ i ≠ j := by
    by_contra! h'
    exact h h'
  obtain ⟨i,j,hij,hne⟩ := hh
  unfold alternant
  exact Matrix.det_zero_of_column_eq hne fun k => by simp [hij]

private theorem alt_sorted {n : ℕ} (x : Fin n → K) (e : Fin n → ℕ) :
    alternant x e = sortSign e * alternant x (sorted e) := by
  simpa [alternant, sorted, sortSign, sgn, Matrix.submatrix, Function.comp_def] using
    Matrix.det_permute' (Tuple.sort e).symm (Matrix.of (fun i j => x i ^ sorted e j))

private theorem sorted_strict {n : ℕ} {e : Fin n → ℕ} (h : Function.Injective e) :
    StrictMono (sorted e) :=
  (Tuple.monotone_sort e).strictMono_of_injective (h.comp (Tuple.sort e).injective)

private theorem label_strict {m n d : ℕ} {l : Label m n} (hl : l ∈ labels m n d) :
    StrictMono l.1 ∧ StrictMono l.2 := by
  classical
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hl
  have hreg := (Finset.mem_filter.mp ha).2
  exact ⟨sorted_strict hreg.1, sorted_strict hreg.2⟩

private theorem label_group {m n d : ℕ} (w : K) (x : Fin m → K) (y : Fin n → K) :
    ∑ a ∈ terms m n d, signedWeight w a * schur x (label a).1 * schur y (label a).2 =
      ∑ l ∈ labels m n d, schurCoeff d w l * schur x l.1 * schur y l.2 := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (fun a ha =>
    Finset.mem_image_of_mem label ha : ∀ a ∈ terms m n d, label a ∈ labels m n d)]
  exact Finset.sum_congr rfl fun l hl => by
    simp only [schurCoeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [(Finset.mem_filter.mp ha).2]

private theorem formula {m n : ℕ} (d : ℕ) (w : K) (x : Fin m → K) (y : Fin n → K)
    (hx : alternant x stair ≠ 0) (hy : alternant y stair ≠ 0) :
    productCoeff d w x y = ∑ l ∈ labels m n d, schurCoeff d w l * schur x l.1 * schur y l.2 := by
  classical
  let f : Atom m n d → K := fun a =>
    weight w a * (alternant x (shifted (rowDegree a)) / alternant x stair) *
      (alternant y (shifted (colDegree a)) / alternant y stair)
  calc
    _ = ∑ a, f a := by
      rw [← (div_eq_iff (mul_ne_zero hx hy)).mpr
        (show (∑ a, f a) * (alternant x stair * alternant y stair) = productCoeff d w x y *
          (alternant x stair * alternant y stair) by
          rw [Finset.sum_mul, ← mul_assoc, ← alt_atoms]
          refine Finset.sum_congr rfl fun _ _ => ?_
          dsimp [f]
          field_simp)]
      field_simp
    _ = ∑ a ∈ terms m n d, signedWeight w a * schur x (label a).1 * schur y (label a).2 := by
      rw [terms, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : regular a
      · simp only [if_pos ha, f, signedWeight, schur, label]
        rw [alt_sorted x, alt_sorted y]
        ring
      · rw [if_neg ha]
        rw [regular, not_and_or] at ha
        rcases ha with ha | ha
        · simp [f, alt_zero x _ ha]
        · simp [f, alt_zero y _ ha]
    _ = _ := label_group w x y

private theorem alt_stair_ne {n : ℕ} {x : Fin n → K} (hx : Function.Injective x) :
    alternant x stair ≠ 0 :=
  Matrix.det_vandermonde_ne_zero_iff.mpr hx

private theorem variable_injective (m n : ℕ) :
    Function.Injective (variableAt (m := m) (n := n)) :=
  (IsFractionRing.injective (CoordinateRing m n) (CoordinateField m n)).comp MvPolynomial.X_injective

private theorem map_schurCoeff {K' : Type*} [Field K'] [CharZero K']
    (g : K →+* K') {m n : ℕ} (d : ℕ) (w : K) (l : Label m n) :
    g (schurCoeff d w l) = schurCoeff d (g w) l := by
  classical
  simp only [schurCoeff, map_sum, signedWeight, weight, map_mul, map_prod, cellWeight,
    map_pow, map_neg, map_one, Ring.map_choose, map_natCast, sortSign, sgn, map_intCast]

theorem result : type_of% @OMA.S_mo_418405.main := by
  intro m n d w
  refine ⟨fun l hl => label_strict hl, ?_⟩
  have hx := alt_stair_ne ((variable_injective m n).comp Sum.inl_injective)
  have hy := alt_stair_ne ((variable_injective m n).comp Sum.inr_injective)
  rw [formula d _ (xvar m n) (yvar m n) hx hy]
  simp_rw [map_schurCoeff]

end OMA.X_mo_418405

theorem OMA.solution : type_of% @OMA.S_mo_418405.main := OMA.X_mo_418405.result

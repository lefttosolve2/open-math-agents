import OMAStatements.S_mo_418405

-- Problem: mo-418405 (statement written in this run, statements/mo-418405.lean)
-- Credit: @julianibarz

namespace OMA.S_mo_418405
open Finset Matrix
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]

-- Expand each cell and collect its two exponents into row and column degrees.
lemma local_cell (w x y : K) (r : ℕ) :
    PowerSeries.coeff r (cell w x y) =
      ∑ h : Fin (r+1), cellWeight w r h.val * x^h.val * y^(r-h.val) := by
  simp only [cell, PowerSeries.coeff_rescale, PowerSeries.binomialSeries, PowerSeries.coeff_mk]
  calc
    _ = ((-1:K)^r * Ring.choose (-w) r) * (x+y)^r := by rw [neg_pow]; ring
    _ = _ := by
      rw [add_pow, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro h hh
      unfold cellWeight
      ring

noncomputable def atomMono {m n d : ℕ} (x : Fin m → K) (y : Fin n → K) (a : Atom m n d) : K :=
  (∏ i, x i ^ rowDegree a i) * ∏ j, y j ^ colDegree a j

lemma atom_grid_prod {m n d : ℕ} (w : K) (x : Fin m → K) (y : Fin n → K) (a : Atom m n d) :
    (∏ i : Grid m n, cellWeight w (a.1.val i) (a.2 i).val * x i.1^(a.2 i).val *
        y i.2^(a.1.val i - (a.2 i).val)) = weight w a * atomMono x y a := by
  have hx : (∏ i : Grid m n, x i.1^(a.2 i).val) = ∏ i, x i ^ rowDegree a i := by
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact Finset.prod_pow_eq_pow_sum Finset.univ (fun j : Fin n => (a.2 (i,j)).val) (x i)
  have hy : (∏ i : Grid m n, y i.2^(a.1.val i - (a.2 i).val)) = ∏ j, y j ^ colDegree a j := by
    rw [Fintype.prod_prod_type, Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact Finset.prod_pow_eq_pow_sum Finset.univ
      (fun i : Fin m => a.1.val (i,j) - (a.2 (i,j)).val) (y j)
  simp only [Finset.prod_mul_distrib, hx, hy, weight, atomMono, mul_assoc]

lemma grid_expand {m n d : ℕ} (w : K) (x : Fin m → K) (y : Fin n → K)
    (k : ↥(degreeGrids m n d)) :
    (∏ i : Grid m n, PowerSeries.coeff (k.val i) (cell w (x i.1) (y i.2))) =
      ∑ h : (i : Grid m n) → Fin (k.val i + 1), weight w ⟨k,h⟩ * atomMono x y ⟨k,h⟩ := by
  simp only [local_cell]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun h _ => atom_grid_prod w x y ⟨k,h⟩

lemma local_coeff {m n : ℕ} (d : ℕ) (w : K) (x : Fin m → K) (y : Fin n → K) :
    productCoeff d w x y = ∑ a : Atom m n d, weight w a * atomMono x y a := by
  classical
  rw [productCoeff, PowerSeries.coeff_prod, Fintype.sum_sigma]
  change (∑ k ∈ degreeGrids m n d, ∏ i : Grid m n,
    PowerSeries.coeff (k i) (cell w (x i.1) (y i.2))) = _
  rw [← Finset.sum_attach]
  exact Finset.sum_congr rfl fun k _ => grid_expand w x y k

-- Permuting cells transports both the degree allocation and the binomial splits.
def permDegrees {m n d : ℕ} (e : Equiv.Perm (Grid m n)) :
    Equiv.Perm (↥(degreeGrids m n d)) :=
  (Finsupp.domCongr e.symm).toEquiv.subtypeEquiv fun k => by
    simp only [degreeGrids, Finset.mem_finsuppAntidiag, Finset.subset_univ, and_true]
    change (∑ i, k i) = d ↔ (∑ i, (Finsupp.domCongr e.symm k) i) = d
    simp only [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Equiv.symm_symm,
      Equiv.sum_comp]

lemma permDegrees_apply {m n d : ℕ} (e : Equiv.Perm (Grid m n))
    (k : ↥(degreeGrids m n d)) (i : Grid m n) :
    (permDegrees e k).val i = k.val (e i) :=
  Finsupp.equivMapDomain_apply e.symm k.val i

def permAtoms {m n d : ℕ} (e : Equiv.Perm (Grid m n)) : Equiv.Perm (Atom m n d) :=
  Equiv.sigmaCongr (permDegrees e) fun k =>
    (Equiv.piCongrLeft' (fun i => Fin (k.val i + 1)) e.symm).trans
      (Equiv.piCongrRight fun i => finCongr (congrArg (· + 1) (permDegrees_apply e k i).symm))

lemma permAtoms_split {m n d : ℕ} (e : Equiv.Perm (Grid m n))
    (a : Atom m n d) (i : Grid m n) :
    ((permAtoms e a).2 i).val = (a.2 (e i)).val := by
  rcases a with ⟨k, h⟩
  change ((finCongr (congrArg (· + 1) (permDegrees_apply e k i).symm))
    (h (e.symm.symm i))).val = (h (e i)).val
  simp [finCongr]

lemma permAtoms_degree {m n d : ℕ} (e : Equiv.Perm (Grid m n))
    (a : Atom m n d) (i : Grid m n) :
    (permAtoms e a).1.val i = a.1.val (e i) :=
  permDegrees_apply e a.1 i

lemma permAtoms_weight {m n d : ℕ} (w : K) (e : Equiv.Perm (Grid m n))
    (a : Atom m n d) : weight w (permAtoms e a) = weight w a := by
  unfold weight
  simp_rw [permAtoms_degree, permAtoms_split]
  exact Equiv.prod_comp e (fun i => cellWeight w (a.1.val i) (a.2 i).val)

lemma permAtoms_row {m n d : ℕ} (s : Equiv.Perm (Fin m)) (t : Equiv.Perm (Fin n))
    (a : Atom m n d) (i : Fin m) :
    rowDegree (permAtoms (Equiv.prodCongr s t) a) i = rowDegree a (s i) := by
  unfold rowDegree
  simp_rw [permAtoms_split]
  exact Equiv.sum_comp t (fun j => (a.2 (s i,j)).val)

lemma permAtoms_col {m n d : ℕ} (s : Equiv.Perm (Fin m)) (t : Equiv.Perm (Fin n))
    (a : Atom m n d) (j : Fin n) :
    colDegree (permAtoms (Equiv.prodCongr s t) a) j = colDegree a (t j) := by
  unfold colDegree
  simp_rw [permAtoms_degree, permAtoms_split]
  exact Equiv.sum_comp s (fun i => a.1.val (i,t j) - (a.2 (i,t j)).val)

noncomputable def permMono {n : ℕ} (x : Fin n → K) (s : Equiv.Perm (Fin n)) (e : Fin n → ℕ) : K :=
  ∏ i, x (s i) ^ e i

lemma expand_alternant {n : ℕ} (x : Fin n → K) (e : Fin n → ℕ) :
    alternant x e = ∑ s : Equiv.Perm (Fin n), sgn s * permMono x s e := by
  rw [alternant, Matrix.det_apply']
  rfl

lemma perm_factor {m n d : ℕ} (x : Fin m → K) (y : Fin n → K)
    (s : Equiv.Perm (Fin m)) (t : Equiv.Perm (Fin n)) (a : Atom m n d) :
    permMono x s (shifted (rowDegree (permAtoms (Equiv.prodCongr s t) a))) *
      permMono y t (shifted (colDegree (permAtoms (Equiv.prodCongr s t) a))) =
      atomMono x y a * (permMono x s stair * permMono y t stair) := by
  have hx :
      permMono x s (shifted (rowDegree (permAtoms (Equiv.prodCongr s t) a))) =
        permMono x s stair * ∏ i, x i ^ rowDegree a i := by
    simp only [permMono, shifted, pow_add, Finset.prod_mul_distrib, permAtoms_row, stair]
    rw [Equiv.prod_comp s (fun i => x i ^ rowDegree a i)]
  have hy :
      permMono y t (shifted (colDegree (permAtoms (Equiv.prodCongr s t) a))) =
        permMono y t stair * ∏ j, y j ^ colDegree a j := by
    simp only [permMono, shifted, pow_add, Finset.prod_mul_distrib, permAtoms_col, stair]
    rw [Equiv.prod_comp t (fun j => y j ^ colDegree a j)]
  rw [hx, hy, atomMono]
  ring

lemma sum_rotate {A B C R : Type*} [Fintype A] [Fintype B] [Fintype C] [AddCommMonoid R]
    (f : A → B → C → R) : (∑ a, ∑ b, ∑ c, f a b c) = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

-- Reindex the allocations for each pair of determinant permutations.
lemma permuted_sum {m n : ℕ} (d : ℕ) (w : K) (x : Fin m → K) (y : Fin n → K)
    (s : Equiv.Perm (Fin m)) (t : Equiv.Perm (Fin n)) :
    (∑ a : Atom m n d,
      weight w a * (sgn s * permMono x s (shifted (rowDegree a))) *
        (sgn t * permMono y t (shifted (colDegree a)))) =
    ∑ a : Atom m n d,
      weight w a * atomMono x y a * (sgn s * permMono x s stair) * (sgn t * permMono y t stair) := by
  symm
  refine Fintype.sum_equiv (permAtoms (Equiv.prodCongr s t)) _ _ fun a => ?_
  rw [permAtoms_weight]
  have h := perm_factor x y s t a
  calc
    _ = weight w a * (sgn s * sgn t) * (atomMono x y a * (permMono x s stair * permMono y t stair)) := by ring
    _ = _ := by rw [← h]; ring

lemma determinant_factor {m n : ℕ} (d : ℕ) (w : K) (x : Fin m → K) (y : Fin n → K) :
    (∑ a : Atom m n d, weight w a * alternant x (shifted (rowDegree a)) *
      alternant y (shifted (colDegree a))) =
    (∑ a : Atom m n d, weight w a * atomMono x y a) * alternant x stair * alternant y stair := by
  simp only [expand_alternant, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [sum_rotate]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact Finset.sum_congr rfl fun s _ => permuted_sum d w x y s t

-- Repeated exponents give zero. The remaining exponents can be sorted with a sign.
lemma sorted_alt {n : ℕ} (x : Fin n → K) (e : Fin n → ℕ) :
    alternant x e = sortSign e * alternant x (sorted e) := by
  unfold sortSign sgn alternant
  rw [← Matrix.det_permute']
  congr 1
  ext i j
  simp [sorted]

lemma alt_zero {n : ℕ} (x : Fin n → K) {e : Fin n → ℕ}
    (he : ¬ Function.Injective e) : alternant x e = 0 := by
  classical
  unfold Function.Injective at he
  push Not at he
  obtain ⟨i, j, hij, hne⟩ := he
  exact Matrix.det_zero_of_column_eq hne (fun k => by simp [hij])

lemma strict_labels {m n d : ℕ} (l : Label m n) (hl : l ∈ labels m n d) :
    StrictMono l.1 ∧ StrictMono l.2 := by
  classical
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hl
  have hreg := (Finset.mem_filter.mp ha).2
  exact ⟨(Tuple.monotone_sort _).strictMono_of_injective
      (hreg.1.comp (Tuple.sort _).injective),
    (Tuple.monotone_sort _).strictMono_of_injective
      (hreg.2.comp (Tuple.sort _).injective)⟩

lemma label_fibers {m n d : ℕ} (f : Atom m n d → K) :
    (∑ l ∈ labels m n d, ∑ a ∈ (terms m n d).filter (fun a => label a = l), f a) =
      ∑ a ∈ terms m n d, f a := by
  unfold labels
  exact Finset.sum_fiberwise_of_maps_to
    (fun i hi => Finset.mem_image.mpr ⟨i, hi, rfl⟩) f

lemma regular_sum {m n d : ℕ} (w : K) (x : Fin m → K) (y : Fin n → K) :
    (∑ a ∈ terms m n d, weight w a * alternant x (shifted (rowDegree a)) *
        alternant y (shifted (colDegree a))) =
      ∑ a : Atom m n d, weight w a * alternant x (shifted (rowDegree a)) *
        alternant y (shifted (colDegree a)) := by
  refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
  have h : ¬ regular a := by
    classical
    intro hr
    exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
  unfold regular at h
  rcases not_and_or.mp h with h | h
  · simp [alt_zero x h]
  · simp [alt_zero y h]

lemma collect_alternants {m n : ℕ} (d : ℕ) (w : K) (x : Fin m → K) (y : Fin n → K) :
    (∑ l ∈ labels m n d, schurCoeff d w l * alternant x l.1 * alternant y l.2) =
      ∑ a : Atom m n d, weight w a * alternant x (shifted (rowDegree a)) *
        alternant y (shifted (colDegree a)) := by
  let f (a : Atom m n d) :=
    weight w a * alternant x (shifted (rowDegree a)) * alternant y (shifted (colDegree a))
  calc
    _ = ∑ l ∈ labels m n d, ∑ a ∈ (terms m n d).filter (fun a => label a = l), f a := by
      simp only [schurCoeff, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun a ha => ?_
      rw [← (mem_filter.mp ha).2]
      dsimp [f, label, signedWeight]
      rw [sorted_alt x (shifted (rowDegree a)), sorted_alt y (shifted (colDegree a))]
      ring
    _ = ∑ a ∈ terms m n d, f a := label_fibers f
    _ = ∑ a : Atom m n d, f a := regular_sum w x y

lemma map_schurCoeff {L : Type*} [Field L] [CharZero L] (g : K →+* L)
    {m n : ℕ} (d : ℕ) (w : K) (l : Label m n) :
    g (schurCoeff d w l) = schurCoeff d (g w) l := by
  simp [schurCoeff, signedWeight, weight, cellWeight, sortSign, sgn, Ring.map_choose]

lemma stair_ne_zero {n : ℕ} {x : Fin n → K} (hx : Function.Injective x) :
    alternant x stair ≠ 0 := by
  change (Matrix.vandermonde x).det ≠ 0
  exact Matrix.det_vandermonde_ne_zero_iff.mpr hx

end OMA.S_mo_418405

open OMA.S_mo_418405
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_418405.main := by
  classical
  intro m n d w
  refine ⟨fun l hl => strict_labels l hl, ?_⟩
  let g : ℂ →+* CoordinateField m n := algebraMap ℂ (CoordinateField m n)
  let x := xvar m n
  let y := yvar m n
  have hv : Function.Injective (@variableAt m n) :=
    (IsFractionRing.injective (CoordinateRing m n) (CoordinateField m n)).comp
      MvPolynomial.X_injective
  have hx : alternant x stair ≠ 0 := stair_ne_zero (fun _ _ h => Sum.inl.inj (hv h))
  have hy : alternant y stair ≠ 0 := stair_ne_zero (fun _ _ h => Sum.inr.inj (hv h))
  calc
    productCoeff d (g w) x y =
        (∑ l ∈ labels m n d, schurCoeff d (g w) l * alternant x l.1 * alternant y l.2) /
          alternant y stair / alternant x stair := by
      rw [collect_alternants, determinant_factor, ← local_coeff,
        mul_div_cancel_right₀ _ hy, mul_div_cancel_right₀ _ hx]
    _ = ∑ l ∈ labels m n d, g (schurCoeff d w l) * schur x l.1 * schur y l.2 := by
      simp only [Finset.sum_div, map_schurCoeff g, schur]
      exact Finset.sum_congr rfl fun l _ => by ring

import OMAStatements.S_mo_226616

namespace OMA.Slot11.SphericalCloud

open scoped BigOperators
open MvPolynomial
open OMA.S_mo_226616

abbrev Point := Fin 4 → ℝ
abbrev Label := Fin 15
abbrev SmallInt := ↥(Finset.Icc (-4 : ℤ) 4)
abbrev Coefficients := Fin 3 → Label → SmallInt
abbrev Variable := Label × Fin 3
abbrev Poly := MvPolynomial Variable ℝ

noncomputable section

def coeff (A : Coefficients) (i : Fin 3) (j : Label) : ℝ := (A i j).val

def good (A : Coefficients) : Prop :=
  ∃ e : Fin 3 ↪ Label, (Matrix.of fun i j => coeff A i (e j)).det ≠ 0

def radiusSquared (x : Variable → ℝ) (j : Label) : ℝ :=
  ∑ k, x (j, k) ^ 2

def denominator (x : Variable → ℝ) (j : Label) : ℝ :=
  1 + radiusSquared x j

lemma denominator_pos (x : Variable → ℝ) (j : Label) : 0 < denominator x j := by
  unfold denominator radiusSquared
  positivity

def spherePoint (x : Variable → ℝ) (j : Label) : Point :=
  Fin.lastCases ((1 - radiusSquared x j) / denominator x j)
    (fun k => 2 * x (j, k) / denominator x j)

@[simp] lemma spherePoint_castSucc (x : Variable → ℝ) (j : Label) (k : Fin 3) :
    spherePoint x j k.castSucc = 2 * x (j, k) / denominator x j := by
  simp [spherePoint]

lemma spherePoint_unit (x : Variable → ℝ) (j : Label) :
    ∑ k, spherePoint x j k ^ 2 = 1 := by
  have hd := ne_of_gt (denominator_pos x j)
  rw [Fin.sum_univ_castSucc]
  simp only [spherePoint, Fin.lastCases_castSucc, Fin.lastCases_last, div_pow, mul_pow]
  rw [← Finset.sum_div, ← Finset.mul_sum, ← radiusSquared, ← add_div]
  apply (div_eq_iff (pow_ne_zero 2 hd)).mpr
  unfold denominator
  ring

def weighted (q : Label → Point) (A : Coefficients) (i : Fin 3) : Point :=
  ∑ j, coeff A i j • q j

def firstThree (q : Label → Point) (A : Coefficients) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i k => weighted q A i k.castSucc

def denomPoly (j : Label) : Poly :=
  1 + ∑ k, X (j, k) ^ 2

def numeratorPoly (A : Coefficients) : Matrix (Fin 3) (Fin 3) Poly :=
  Matrix.of fun i k =>
    ∑ j, C (coeff A i j) * (2 * X (j, k)) * ∏ r ∈ Finset.univ.erase j, denomPoly r

def guardPoly (A : Coefficients) : Poly := (numeratorPoly A).det

lemma eval_denomPoly (x : Variable → ℝ) (j : Label) :
    MvPolynomial.eval x (denomPoly j) = denominator x j := by
  simp [denomPoly, denominator, radiusSquared]

def denomTotal (x : Variable → ℝ) : ℝ := ∏ j, denominator x j

lemma denomTotal_pos (x : Variable → ℝ) : 0 < denomTotal x :=
  Finset.prod_pos fun j _ => denominator_pos x j

lemma eval_numerator (x : Variable → ℝ) (A : Coefficients) :
    (numeratorPoly A).map (MvPolynomial.eval x) = denomTotal x • firstThree (spherePoint x) A := by
  ext i k
  simp only [numeratorPoly, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul, eval_C,
    map_ofNat, eval_X, map_prod, eval_denomPoly, Matrix.smul_apply, smul_eq_mul,
    firstThree, weighted, Finset.sum_apply, Pi.smul_apply, spherePoint_castSucc]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h₀ : denominator x j ≠ 0 := ne_of_gt (denominator_pos x j)
  have h : (∏ r ∈ Finset.univ.erase j, denominator x r) * denominator x j = denomTotal x :=
    Finset.prod_erase_mul _ _ (Finset.mem_univ _)
  rw [← h]
  field_simp

lemma eval_guard (x : Variable → ℝ) (A : Coefficients) :
    MvPolynomial.eval x (guardPoly A) = denomTotal x ^ 3 *
      (firstThree (spherePoint x) A).det := by
  rw [guardPoly, RingHom.map_det]
  change ((numeratorPoly A).map (MvPolynomial.eval x)).det = _
  rw [eval_numerator, Matrix.det_smul]
  rfl

def basisParameters (e : Fin 3 ↪ Label) (v : Variable) : ℝ :=
  if e v.2 = v.1 then 1 else 0

lemma spherePoint_basisParameters (e : Fin 3 ↪ Label) (j : Label) (k : Fin 3) :
    spherePoint (basisParameters e) j k.castSucc = if e k = j then 1 else 0 := by
  rw [spherePoint_castSucc]
  by_cases h : e k = j
  · rw [if_pos h]
    have hrad : radiusSquared (basisParameters e) j = 1 := by
      unfold radiusSquared
      rw [Finset.sum_eq_single k]
      · simp [basisParameters, h]
      · intro l _ hl
        have hnot : e l ≠ j := fun hh => hl (e.injective (hh.trans h.symm))
        simp [basisParameters, hnot]
      · simp
    norm_num [basisParameters, h, denominator, hrad]
  · simp [basisParameters, h]

lemma firstThree_basisParameters (A : Coefficients) (e : Fin 3 ↪ Label) :
    firstThree (spherePoint (basisParameters e)) A = Matrix.of (fun i j => coeff A i (e j)) := by
  ext i k
  simp only [firstThree, weighted, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    spherePoint_basisParameters, mul_ite, mul_one, mul_zero]
  simp

lemma guardPoly_ne_zero (A : Coefficients) (h : good A) : guardPoly A ≠ 0 := by
  obtain ⟨e, he⟩ := h
  intro hp
  have hev := eval_guard (basisParameters e) A
  rw [hp, map_zero, firstThree_basisParameters] at hev
  exact (mul_ne_zero (pow_ne_zero 3 (ne_of_gt (denomTotal_pos _))) he) hev.symm

lemma exists_simultaneous_nonzero {ι : Type*} (tests : Finset ι) (f : ι → Poly)
    (h : ∀ i ∈ tests, f i ≠ 0) : ∃ x : Variable → ℝ, ∀ i ∈ tests, MvPolynomial.eval x (f i) ≠ 0 := by
  classical
  let product := ∏ A ∈ tests, f A
  have hprod : product ≠ 0 := Finset.prod_ne_zero_iff.mpr h
  have hx : ∃ x : Variable → ℝ, MvPolynomial.eval x product ≠ 0 := by
    by_contra! hall
    apply hprod
    apply MvPolynomial.funext
    intro x
    simp [hall x]
  obtain ⟨x, hx⟩ := hx
  refine ⟨x, fun A hA hz => hx ?_⟩
  rw [show product = (∏ B ∈ tests.erase A, f B) * f A from
    (Finset.prod_erase_mul _ _ hA).symm, map_mul, hz, mul_zero]

lemma exists_simultaneous_nonzero_on {ι : Type*} [Fintype ι] (p : ι → Prop) (f : ι → Poly)
    (h : ∀ i, p i → f i ≠ 0) : ∃ x : Variable → ℝ, ∀ i, p i → MvPolynomial.eval x (f i) ≠ 0 := by
  classical
  let s := (Finset.univ : Finset ι).filter p
  obtain ⟨x, hx⟩ := exists_simultaneous_nonzero s f (fun i hi => h i (Finset.mem_filter.mp hi).2)
  exact ⟨x, fun i hi => hx i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)⟩

theorem exists_generic_unit_cloud :
    ∃ q : Label → Point, (∀ j, ∑ k, q j k ^ 2 = 1) ∧
      ∀ A : Coefficients, good A → (firstThree q A).det ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_simultaneous_nonzero_on good guardPoly guardPoly_ne_zero
  refine ⟨spherePoint x, spherePoint_unit x, ?_⟩
  intro A hA hdet
  apply hx A hA
  simp [eval_guard, hdet]

def restrictFirst : Point →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v k := v k.castSucc
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma three_relations_impossible {q : Label → Point} {A : Coefficients}
    (hdet : (firstThree q A).det ≠ 0) (p : Point →ₗ[ℝ] ℂ)
    (hsurj : Function.Surjective p) (hz : ∀ i, p (weighted q A i) = 0) : False := by
  have hl : LinearIndependent ℝ (fun i => weighted q A i) :=
    (Matrix.linearIndependent_rows_of_det_ne_zero hdet).of_comp restrictFirst
  let inKer (i : Fin 3) : p.ker := ⟨weighted q A i, LinearMap.mem_ker.mpr (hz i)⟩
  have hli : LinearIndependent ℝ inKer := hl.of_comp p.ker.subtype
  have hdim := hli.fintype_card_le_finrank
  have hrank := p.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Complex.finrank_real_complex,
    Module.finrank_fin_fun] at hrank
  simp only [Fintype.card_fin] at hdim
  omega

lemma regularRing_mean {center : ℂ} {s : Finset ℂ} (h : RegularRing center s) :
    s.Nonempty ∧ s.card ≤ 4 ∧ (∑ z ∈ s, z) = s.card • center := by
  classical
  rcases h with rfl | ⟨n, hn, hmax, u, hu, rfl⟩
  · simp
  let ζ := Complex.exp (2 * Real.pi * Complex.I / n)
  let f (i : Fin n) := center + u * ζ ^ i.val
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n (by omega)
  have hinj : Function.Injective f := by
    intro i j h
    apply Fin.ext
    have hp := mul_left_cancel₀ hu (add_left_cancel h)
    exact hζ.pow_inj i.isLt j.isLt hp
  let verts := (Finset.univ : Finset (Fin n)).image f
  change verts.Nonempty ∧ verts.card ≤ 4 ∧ (∑ z ∈ verts, z) = verts.card • center
  refine ⟨Finset.Nonempty.image ?_ _, ?_, ?_⟩
  · exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  · simpa [verts, Finset.card_image_of_injective _ hinj] using hmax
  · dsimp only [verts]
    rw [Finset.sum_image hinj.injOn, Finset.card_image_of_injective _ hinj]
    have hsum : (∑ i : Fin n, ζ ^ i.val) = 0 := by
      simpa only [Fin.sum_univ_eq_sum_range] using hζ.geom_sum_eq_zero (by omega)
    calc
      (∑ i : Fin n, f i) = (∑ _ : Fin n, center) + u * (∑ i : Fin n, ζ ^ i.val) := by
        unfold f
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = _ := by simp [hsum]

def smallOf (v : ℤ) (hv : -4 ≤ v ∧ v ≤ 4) : SmallInt :=
  ⟨v, Finset.mem_Icc.mpr hv⟩

def indicator (i j : Label) : ℤ := if i = j then 1 else 0

def coincidenceRows (lost kept : Fin 3 → Label) : Coefficients := fun i j =>
  smallOf (indicator j (lost i) - indicator j (kept i)) (by
    unfold indicator
    split <;> split <;> omega)

lemma coincidenceRows_good (lost : Fin 3 ↪ Label) (kept : Fin 3 → Label)
    (hdis : ∀ i k, kept i ≠ lost k) : good (coincidenceRows lost kept) := by
  refine ⟨lost, ?_⟩
  have h : (Matrix.of fun i k => coeff (coincidenceRows lost kept) i (lost k)) =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i k
    by_cases h : i = k
    · subst k
      simp [coeff, coincidenceRows, smallOf, indicator, (hdis i i).symm]
    · simp [coeff, coincidenceRows, smallOf, indicator, (hdis i k).symm, h, Ne.symm h]
  rw [h, Matrix.det_one]
  norm_num

lemma coincidenceRows_map (q : Label → Point) (p : Point →ₗ[ℝ] ℂ) (lost kept : Fin 3 → Label)
    (h : ∀ i, p (q (lost i)) = p (q (kept i))) :
    ∀ i, p (weighted q (coincidenceRows lost kept) i) = 0 := by
  classical
  intro i
  simp only [weighted, coeff, coincidenceRows, smallOf, Int.cast_sub, sub_smul,
    Finset.sum_sub_distrib, indicator, Int.cast_ite, Int.cast_zero, Int.cast_one, ite_smul,
    one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true, map_sub]
  exact sub_eq_zero.mpr (h i)

def blockRows (b : Fin 4 → Finset Label) (hsize : ∀ i, (b i).card ≤ 4) : Coefficients :=
  fun i j => smallOf
    ((if j ∈ b i.succ then ((b 0).card : ℤ) else 0) -
      (if j ∈ b 0 then ((b i.succ).card : ℤ) else 0)) (by
    have h₀ := hsize 0
    have h₁ := hsize i.succ
    split <;> split <;> omega)

lemma blockRows_good (b : Fin 4 → Finset Label) (hsize : ∀ i, (b i).card ≤ 4)
    (hn : ∀ i, (b i).Nonempty) (hdis : ∀ i k, i ≠ k → Disjoint (b i) (b k)) :
    good (blockRows b hsize) := by
  classical
  choose v hv using hn
  let e : Fin 3 ↪ Label := ⟨fun i => v i.succ, by
    intro i k h
    by_contra hn
    have hi : i.succ ≠ k.succ := fun hh => hn (Fin.succ_inj.mp hh)
    change v i.succ = v k.succ at h
    exact Finset.disjoint_left.mp (hdis i.succ k.succ hi) (hv i.succ) (by rw [h]; exact hv k.succ)⟩
  refine ⟨e, ?_⟩
  have h0 (k : Fin 3) : v k.succ ∉ b 0 :=
    fun h => Finset.disjoint_left.mp (hdis k.succ 0 k.succ_ne_zero) (hv k.succ) h
  have hmat : (Matrix.of fun i k => coeff (blockRows b hsize) i (e k)) =
      Matrix.diagonal (fun _ : Fin 3 => ((b 0).card : ℝ)) := by
    ext i k
    change coeff (blockRows b hsize) i (v k.succ) = Matrix.diagonal (fun _ : Fin 3 => ((b 0).card : ℝ)) i k
    by_cases h : i = k
    · subst k
      simp [coeff, blockRows, smallOf, hv, h0]
    · have hnot : v k.succ ∉ b i.succ := fun hk =>
        Finset.disjoint_left.mp (hdis k.succ i.succ (fun hh => h (Fin.succ_inj.mp hh).symm))
          (hv k.succ) hk
      simp [coeff, blockRows, smallOf, hnot, h0, h]
  rw [hmat, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ =>
    Nat.cast_ne_zero.mpr (Finset.Nonempty.card_ne_zero ⟨v 0, hv 0⟩)

lemma sum_indicator_smul (s : Finset Label) (a : ℝ) (v : Label → ℂ) :
    (∑ j, (if j ∈ s then a else 0) • v j) = a • ∑ j ∈ s, v j := by
  simp only [ite_smul, zero_smul, Finset.smul_sum]
  rw [← Finset.sum_filter]
  simp

lemma blockRows_map (q : Label → Point) (p : Point →ₗ[ℝ] ℂ) (c : ℂ)
    (b : Fin 4 → Finset Label) (hsize : ∀ i, (b i).card ≤ 4)
    (hb : ∀ i, (∑ j ∈ b i, p (q j)) = (b i).card • c) :
    ∀ i, p (weighted q (blockRows b hsize) i) = 0 := by
  intro i
  simp only [weighted, coeff, blockRows, smallOf, Int.cast_sub, Int.cast_ite, Int.cast_zero,
    Int.cast_natCast, sub_smul, Finset.sum_sub_distrib]
  simp only [map_sub, map_sum, map_smul, sum_indicator_smul, hb]
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, mul_comm, sub_self]

lemma pick_finite {α : Type*} (s : Finset α) (n : ℕ) (h : n ≤ s.card) :
    Nonempty (Fin n ↪ s) := Function.Embedding.nonempty_of_card_le (by simpa using h)

lemma ringPartition_impossible (q : Label → Point) (p : Point →ₗ[ℝ] ℂ)
    (hsurj : Function.Surjective p)
    (hdet : ∀ A : Coefficients, good A → (firstThree q A).det ≠ 0) (c : ℂ) :
    ¬ ringPartition (Finset.univ.image (p ∘ q)) c := by
  classical
  let y := p ∘ q
  let image := Finset.univ.image y
  have hasRep (z : image) : ∃ j, y j = z.val := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp z.property
    exact ⟨j, hj⟩
  choose rep hrep using hasRep
  have hrepi : Function.Injective rep := fun z w h => Subtype.ext <| by rw [← hrep z, ← hrep w, h]
  let retained : Finset Label := Finset.univ.image rep
  have hcard : retained.card = image.card := by
    simp [retained, Finset.card_image_of_injective _ hrepi]
  let lost := (Finset.univ : Finset Label) \ retained
  have hlostCard : lost.card = 15 - image.card := by
    rw [show lost.card = (Finset.univ : Finset Label).card - retained.card from
      Finset.card_sdiff_of_subset (Finset.subset_univ _), hcard]
    simp
  by_cases hlarge : 3 ≤ lost.card
  · obtain ⟨d⟩ := pick_finite lost 3 hlarge
    let d' : Fin 3 ↪ Label := ⟨fun i => (d i).val, fun _ _ h => d.injective (Subtype.ext h)⟩
    let r (i : Fin 3) : Label := rep ⟨y (d' i), Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
    have hdis (i k : Fin 3) : r i ≠ d' k := by
      intro h
      have hd : d' k ∉ retained := (Finset.mem_sdiff.mp (d k).property).2
      apply hd
      rw [← h]
      exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    have heq (i : Fin 3) : p (q (d' i)) = p (q (r i)) := by
      change y (d' i) = y (r i)
      exact (hrep ⟨y (d' i), Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩).symm
    intro _
    exact three_relations_impossible (hdet _ (coincidenceRows_good d' r hdis)) p hsurj
      (coincidenceRows_map q p d' r heq)
  rintro ⟨rings, hdis, hcover, hreg⟩
  change rings.biUnion id = image at hcover
  have hm (s : Finset ℂ) (hs : s ∈ rings) := regularRing_mean (hreg s hs)
  have hcount : 13 ≤ image.card := by omega
  have hbound : image.card ≤ rings.card * 4 := by
    rw [← hcover]
    exact Finset.card_biUnion_le_card_mul _ _ _ fun s hs => (hm s hs).2.1
  have hfour : 4 ≤ rings.card := by omega
  obtain ⟨selected⟩ := pick_finite rings 4 hfour
  let pick (z : ℂ) : Label := if hz : z ∈ image then rep ⟨z, hz⟩ else 0
  have hpick {z : ℂ} (hz : z ∈ image) : y (pick z) = z := by
    simp only [pick, dif_pos hz]
    exact hrep _
  have hmem (i : Fin 4) {z : ℂ} (hz : z ∈ (selected i).val) : z ∈ image := by
    rw [← hcover]
    exact Finset.mem_biUnion.mpr ⟨_, (selected i).property, hz⟩
  have hinj (i : Fin 4) : Set.InjOn pick ((selected i).val : Set ℂ) := by
    intro z hz w hw h
    rw [← hpick (hmem i hz), ← hpick (hmem i hw), h]
  let b (i : Fin 4) := (selected i).val.image pick
  have hbn (i : Fin 4) : (b i).Nonempty := (hm _ (selected i).property).1.image _
  have hbcard (i : Fin 4) : (b i).card = (selected i).val.card :=
    Finset.card_image_of_injOn (hinj i)
  have hbsize (i : Fin 4) : (b i).card ≤ 4 := by rw [hbcard]; exact (hm _ (selected i).property).2.1
  have hbdis (i k : Fin 4) (hne : i ≠ k) : Disjoint (b i) (b k) := by
    apply Finset.disjoint_left.mpr
    intro j hj hk
    obtain ⟨z, hz, hj⟩ := Finset.mem_image.mp hj
    obtain ⟨w, hw, hk⟩ := Finset.mem_image.mp hk
    have hz' := hpick (hmem i hz)
    have hw' := hpick (hmem k hw)
    rw [hj, ← hk, hw'] at hz'
    have hv : (selected i).val ≠ (selected k).val := fun h => hne (selected.injective (Subtype.ext h))
    exact Finset.disjoint_left.mp (hdis _ (selected i).property _ (selected k).property hv) hz (hz' ▸ hw)
  have hbmean (i : Fin 4) : (∑ j ∈ b i, p (q j)) = (b i).card • c := by
    rw [hbcard]
    change (∑ j ∈ (selected i).val.image pick, y j) = _
    rw [Finset.sum_image (hinj i)]
    rw [← (hm _ (selected i).property).2.2]
    exact Finset.sum_congr rfl fun z hz => hpick (hmem i hz)
  exact three_relations_impossible (hdet _ (blockRows_good b hbsize hbn hbdis)) p hsurj
    (blockRows_map q p c b hbsize hbmean)

def separationRows (a b c : Label) : Coefficients := fun i j =>
  smallOf (if i = 0 then indicator j a - indicator j b else
    if i = 1 then indicator j b else indicator j c) (by
      have hb (x : Label) : 0 ≤ indicator j x ∧ indicator j x ≤ 1 := by
        unfold indicator
        split <;> omega
      have ha := hb a
      have hb' := hb b
      have hc := hb c
      by_cases h0 : i = 0
      · simp only [if_pos h0]
        omega
      · simp only [if_neg h0]
        split <;> omega)

lemma separationRows_good {a b c : Label} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    good (separationRows a b c) := by
  let e : Fin 3 ↪ Label := ⟨![a, b, c], by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all⟩
  refine ⟨e, ?_⟩
  have hmatrix : (Matrix.of fun i j => coeff (separationRows a b c) i (e j)) =
      (!![1, -1, 0; 0, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j
    · change ((indicator a a - indicator a b : ℤ) : ℝ) = 1
      norm_num [indicator, hab]
    · change ((indicator b a - indicator b b : ℤ) : ℝ) = -1
      norm_num [indicator, Ne.symm hab]
    · change ((indicator c a - indicator c b : ℤ) : ℝ) = 0
      norm_num [indicator, Ne.symm hac, Ne.symm hbc]
    · change (indicator a b : ℝ) = 0
      norm_num [indicator, hab]
    · change (indicator b b : ℝ) = 1
      norm_num [indicator]
    · change (indicator c b : ℝ) = 0
      norm_num [indicator, Ne.symm hbc]
    · change (indicator a c : ℝ) = 0
      norm_num [indicator, hac]
    · change (indicator b c : ℝ) = 0
      norm_num [indicator, hbc]
    · change (indicator c c : ℝ) = 1
      norm_num [indicator]
  rw [hmatrix, Matrix.det_fin_three]
  change (1 * 1 * 1 - 1 * 0 * 0 - (-1) * 0 * 1 + (-1) * 0 * 0 + 0 * 0 * 0 - 0 * 1 * 0 : ℝ) ≠ 0
  norm_num

lemma generic_cloud_injective (q : Label → Point)
    (hdet : ∀ A : Coefficients, good A → (firstThree q A).det ≠ 0) : Function.Injective q := by
  classical
  intro a b heq
  by_contra hn
  have hs : ((Finset.univ : Finset Label) \ {a, b}).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hn]
    decide
  obtain ⟨c, hc⟩ := hs
  have hac : a ≠ c := fun h => (Finset.mem_sdiff.mp hc).2 (h ▸ Finset.mem_insert_self _ _)
  have hbc : b ≠ c := fun h => (Finset.mem_sdiff.mp hc).2 (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  let A := separationRows a b c
  apply hdet A (separationRows_good hn hac hbc)
  have hrow : weighted q A 0 = q a - q b := by
    unfold A
    simp only [weighted, coeff, separationRows, smallOf, if_true, Int.cast_sub,
      indicator, Int.cast_ite, Int.cast_zero, Int.cast_one, sub_smul, Finset.sum_sub_distrib,
      ite_smul, zero_smul, one_smul, Finset.sum_ite_eq', Finset.mem_univ]
  apply Matrix.det_eq_zero_of_row_eq_zero 0
  intro k
  simp [firstThree, hrow, heq]

theorem exists_unit_cloud_without_ring_projection :
    ∃ q : Label → Point, Function.Injective q ∧ (∀ j, ∑ k, q j k ^ 2 = 1) ∧
      ∀ (p : Point →ₗ[ℝ] ℂ), Function.Surjective p → ∀ c : ℂ,
        ¬ ringPartition (Finset.univ.image (p ∘ q)) c := by
  obtain ⟨q, hunit, hdet⟩ := exists_generic_unit_cloud
  exact ⟨q, generic_cloud_injective q hdet, hunit, fun p hp c => ringPartition_impossible q p hp hdet c⟩

def toQuaternion : Point ≃ₗ[ℝ] Quaternion ℝ :=
  (WithLp.linearEquiv 2 ℝ Point).symm.trans Quaternion.linearIsometryEquivTuple.symm.toLinearEquiv

lemma normSq_toQuaternion (v : Point) : Quaternion.normSq (toQuaternion v) = ∑ k, v k ^ 2 := by
  rw [Quaternion.normSq_def', Fin.sum_univ_four]
  rfl

lemma orthogonalView_surjective (W : Submodule ℝ Ambient) (hW : Module.finrank ℝ W = 2)
    (R : Ambient ≃ₗᵢ[ℝ] Ambient) : Function.Surjective (orthogonalView W hW R) := by
  have hp : Function.Surjective W.orthogonalProjectionOnto := fun w =>
    ⟨w.val, W.orthogonalProjectionOnto_mem_subspace_eq_self w⟩
  exact (planeComplexIsometry W hW).surjective.comp
    (hp.comp (R.surjective.comp Quaternion.linearIsometryEquivTuple.surjective))

theorem exists_quaternion_cloud_without_projected_rings :
    ∃ q : Label → Quaternion ℝ, Function.Injective q ∧ (∀ i, Quaternion.normSq (q i) = 1) ∧
      ∀ (p : Quaternion ℝ →ₗ[ℝ] ℂ), Function.Surjective p → ∀ c : ℂ,
        ¬ ringPartition (Finset.univ.image (p ∘ q)) c := by
  obtain ⟨q, hq, hu, hp⟩ := exists_unit_cloud_without_ring_projection
  refine ⟨toQuaternion ∘ q, toQuaternion.injective.comp hq, ?_, ?_⟩
  · intro i
    exact (normSq_toQuaternion (q i)).trans (hu i)
  · intro p hsurj c
    exact hp (p.comp toQuaternion.toLinearMap) (hsurj.comp toQuaternion.surjective) c

end

end OMA.Slot11.SphericalCloud

open OMA.S_mo_226616 OMA.Slot11.SphericalCloud in
theorem OMA.solution : type_of% @OMA.S_mo_226616.main := by
  obtain ⟨q, hq, hu, hno⟩ := exists_quaternion_cloud_without_projected_rings
  refine ⟨q, hq, hu, ?_⟩
  intro W hW R c
  exact hno (orthogonalView W hW R) (orthogonalView_surjective W hW R) c

import OMAStatements.S_mo_418328
import Mathlib

-- Problem: MathOverflow 418328, Lindstrom-Gessel-Viennot from properties of the exterior power.
-- Upstream: statements/mo-418328.lean (declaration OMA.S_mo_418328.main)
-- Credit: @timlantin (AI-assisted: proof found and formalized with Claude Code)
--
-- Proof idea.
-- (1) Cauchy-Binet, proved here from multilinearity of the determinant, makes `compound`
--     multiplicative.  With E i the i-th row of A one has E i * E a = 0 for a ≤ i, hence
--     (1 - A) * (F 0 * ... * F (n-1)) = 1 for F i = 1 + E i, so (1 - A)⁻¹ is the product.
-- (2) The matrix W u v = sum of pathWeight over the vertex sets with least element u and
--     greatest element v satisfies (1 - A) * W = 1 (remove the first vertex of a path), so
--     W = (1 - A)⁻¹.  Expanding the minor of W over permutations and path families gives the
--     signed sum over ALL path families; the families that are not vertex-disjoint cancel by the
--     Lindstrom-Gessel-Viennot involution: take the smallest vertex v lying on two paths, pick
--     two paths through v, and exchange their parts above v.

namespace OMA.P418328
open OMA.S_mo_418328
open scoped BigOperators

/-! ### Cauchy-Binet and multiplicativity of `compound` -/

lemma mem_iff_emb {n k : ℕ} (u : KSubset n k) (τ : Equiv.Perm (Fin k)) (x : Fin n) :
    x ∈ u.1 ↔ ∃ i, u.1.orderEmbOfFin u.2 (τ i) = x := by
  constructor
  · intro hx
    have : x ∈ Set.range (u.1.orderEmbOfFin u.2) := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨j, hj⟩ := this
    exact ⟨τ.symm j, by simp [hj]⟩
  · rintro ⟨i, rfl⟩
    exact Finset.orderEmbOfFin_mem _ _ _

theorem cauchy_binet {R : Type*} [CommRing R] {n k : ℕ}
    (X : Matrix (Fin k) (Fin n) R) (Y : Matrix (Fin n) (Fin k) R) :
    (X * Y).det = ∑ u : KSubset n k,
      (X.submatrix id (u.1.orderEmbOfFin u.2)).det *
        (Y.submatrix (u.1.orderEmbOfFin u.2) id).det := by
  classical
  set g : (Fin k → Fin n) → R := fun f => (∏ i, X i (f i)) * (Y.submatrix f id).det with hg
  have h1 : (X * Y) = fun i => ∑ j, X i j • Y j := by
    ext i l
    simp [Matrix.mul_apply, Finset.sum_apply]
  have e : ∀ M : Matrix (Fin k) (Fin k) R, M.det =
      (Matrix.detRowAlternating (R := R) (n := Fin k)).toMultilinearMap M := fun _ => rfl
  have hA : (X * Y).det = ∑ f : Fin k → Fin n, g f := by
    have e2 : (X * Y).det = (Matrix.detRowAlternating (R := R) (n := Fin k)).toMultilinearMap
        (fun i => ∑ j, X i j • Y j) := by
      rw [h1]; rfl
    refine e2.trans ?_
    rw [MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]
    rfl
  have hB : ∀ f : Fin k → Fin n, g f ≠ 0 → Function.Injective f := by
    intro f hf i j hij
    by_contra hne
    apply hf
    have : (Y.submatrix f id).det = 0 := by
      apply Matrix.det_zero_of_row_eq hne
      funext l
      simp [Matrix.submatrix_apply, hij]
    rw [hg]; simp only; rw [this, mul_zero]
  have hC : ∀ u : KSubset n k,
      (X.submatrix id (u.1.orderEmbOfFin u.2)).det *
        (Y.submatrix (u.1.orderEmbOfFin u.2) id).det =
      ∑ τ : Equiv.Perm (Fin k), g (fun i => u.1.orderEmbOfFin u.2 (τ i)) := by
    intro u
    rw [← Matrix.det_transpose, Matrix.det_apply', Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have h2 : (Y.submatrix (fun i => u.1.orderEmbOfFin u.2 (τ i)) id).det =
        ((Equiv.Perm.sign τ : ℤ) : R) * (Y.submatrix (u.1.orderEmbOfFin u.2) id).det := by
      rw [← Matrix.det_permute]; rfl
    rw [hg]; simp only; rw [h2]
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id]
    ring
  rw [hA, Finset.sum_congr rfl (fun u _ => hC u), ← Fintype.sum_prod_type']
  symm
  refine Finset.sum_bij_ne_zero
    (fun p _ _ => fun i => p.1.1.orderEmbOfFin p.1.2 (p.2 i)) (fun _ _ _ => Finset.mem_univ _)
    ?_ ?_ (fun _ _ _ => rfl)
  · rintro ⟨u, τ⟩ _ _ ⟨u', τ'⟩ _ _ hf
    simp only at hf
    have huu : u = u' := by
      apply Subtype.ext
      ext x
      rw [mem_iff_emb u τ, mem_iff_emb u' τ']
      constructor
      · rintro ⟨i, hi⟩; exact ⟨i, by rw [← hi]; exact (congrFun hf i).symm⟩
      · rintro ⟨i, hi⟩; exact ⟨i, by rw [← hi]; exact (congrFun hf i)⟩
    subst huu
    have : τ = τ' := by
      ext i
      have := (u.1.orderEmbOfFin u.2).injective (congrFun hf i)
      rw [this]
    rw [this]
  · intro b _ hb
    have hinj := hB b hb
    have hcard : (Finset.univ.image b).card = k := by
      rw [Finset.card_image_of_injective _ hinj]; simp
    have hex : ∀ i, ∃ j, (Finset.univ.image b).orderEmbOfFin hcard j = b i := by
      intro i
      have : b i ∈ Set.range ((Finset.univ.image b).orderEmbOfFin hcard) := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_coe.mpr (Finset.mem_image_of_mem b (Finset.mem_univ i))
      exact this
    choose τf hτf using hex
    have hτinj : Function.Injective τf := by
      intro i j hij
      apply hinj
      rw [← hτf i, ← hτf j, hij]
    refine ⟨(⟨Finset.univ.image b, hcard⟩,
      Equiv.ofBijective τf (Finite.injective_iff_bijective.mp hτinj)), Finset.mem_univ _, ?_, ?_⟩
    · have : (fun i => (Finset.univ.image b).orderEmbOfFin hcard (τf i)) = b := funext hτf
      simp only [Equiv.ofBijective_apply]
      rw [this]; exact hb
    · simp only [Equiv.ofBijective_apply]
      exact funext hτf

lemma compound_mul {R : Type*} [CommRing R] {n k : ℕ} (M N : Matrix (Fin n) (Fin n) R) :
    compound (k := k) (M * N) = compound M * compound N := by
  ext s t
  rw [Matrix.mul_apply]
  show ((M * N).submatrix _ _).det = ∑ u : KSubset n k, (M.submatrix _ _).det * (N.submatrix _ _).det
  have : (M * N).submatrix (s.1.orderEmbOfFin s.2) (t.1.orderEmbOfFin t.2) =
      M.submatrix (s.1.orderEmbOfFin s.2) id * N.submatrix id (t.1.orderEmbOfFin t.2) := by
    ext i j
    simp [Matrix.mul_apply]
  rw [this, cauchy_binet]
  rfl

lemma compound_one {R : Type*} [CommRing R] {n k : ℕ} :
    compound (k := k) (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext s t
  rw [Matrix.one_apply]
  show ((1 : Matrix (Fin n) (Fin n) R).submatrix _ _).det = _
  by_cases h : s = t
  · subst h
    rw [if_pos rfl, Matrix.submatrix_one _ (s.1.orderEmbOfFin s.2).injective, Matrix.det_one]
  · rw [if_neg h]
    have : ∃ x ∈ s.1, x ∉ t.1 := by
      by_contra hc
      push Not at hc
      exact h (Subtype.ext (Finset.eq_of_subset_of_card_le hc (by rw [s.2, t.2])))
    obtain ⟨x, hxs, hxt⟩ := this
    have : x ∈ Set.range (s.1.orderEmbOfFin s.2) := by
      rw [Finset.range_orderEmbOfFin]; exact hxs
    obtain ⟨i, hi⟩ := this
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    rw [Matrix.submatrix_apply, Matrix.one_apply, if_neg]
    rw [hi]
    intro e
    exact hxt (e ▸ Finset.orderEmbOfFin_mem _ _ j)

lemma compound_list_prod {R : Type*} [CommRing R] {n k : ℕ} :
    ∀ L : List (Matrix (Fin n) (Fin n) R),
      compound (k := k) L.prod = (L.map (compound (k := k))).prod
  | [] => by simp [compound_one]
  | M :: L => by
    rw [List.prod_cons, compound_mul, compound_list_prod L, List.map_cons, List.prod_cons]

/-! ### The product of the row factors is the inverse of `1 - A` -/

def E {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of (fun u v => if u = i then A u v else 0)

lemma E_mul_E {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (hA : ∀ i j, j ≤ i → A i j = 0) {i a : Fin n} (h : a ≤ i) : E A i * E A a = 0 := by
  ext u v
  simp only [Matrix.mul_apply, E, Matrix.of_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro x _
  by_cases h1 : u = i
  · by_cases h2 : x = a
    · subst h1; subst h2; simp [hA _ _ h]
    · simp [h2]
  · simp [h1]

lemma sum_mul_E {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (hA : ∀ i j, j ≤ i → A i j = 0) (a : Fin n) :
    ∀ L : List (Fin n), (∀ i ∈ L, a < i) → (L.map (E A)).sum * E A a = 0
  | [], _ => by simp
  | b :: L, h => by
    rw [List.map_cons, List.sum_cons, add_mul, E_mul_E A hA (le_of_lt (h b (by simp))), zero_add]
    exact sum_mul_E A hA a L (fun i hi => h i (by simp [hi]))

lemma list_prod {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (hA : ∀ i j, j ≤ i → A i j = 0) :
    ∀ L : List (Fin n), L.Pairwise (· < ·) →
      (1 - (L.map (E A)).sum) * (L.map (rowFactor A)).prod = 1
  | [], _ => by simp
  | a :: L, h => by
    rw [List.pairwise_cons] at h
    have ih := list_prod A hA L h.2
    have h1 := sum_mul_E A hA a L h.1
    have e2 := E_mul_E A hA (le_refl a)
    have hF : rowFactor A a = 1 + E A a := rfl
    have h2 : (1 - (E A a + (L.map (E A)).sum)) * rowFactor A a = 1 - (L.map (E A)).sum := by
      rw [hF]
      calc (1 - (E A a + (L.map (E A)).sum)) * (1 + E A a)
          = 1 - (L.map (E A)).sum - E A a * E A a - (L.map (E A)).sum * E A a := by noncomm_ring
        _ = 1 - (L.map (E A)).sum := by rw [e2, h1]; simp
    rw [List.map_cons, List.sum_cons, List.map_cons, List.prod_cons, ← mul_assoc, h2, ih]

lemma one_sub_mul_prod {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (hA : ∀ i j, j ≤ i → A i j = 0) :
    (1 - A) * (List.ofFn (rowFactor A)).prod = 1 := by
  have h := list_prod A hA (List.finRange n) (List.pairwise_lt_finRange n)
  have hs : ((List.finRange n).map (E A)).sum = A := by
    rw [← List.ofFn_eq_map, List.sum_ofFn]
    ext u v
    simp [Matrix.sum_apply, E]
  rw [hs, ← List.ofFn_eq_map] at h
  exact h

/-! ### Path expansion of the inverse -/

lemma pw_singleton {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (u : Fin n) :
    pathWeight A {u} = 1 := by
  unfold pathWeight
  apply Finset.prod_eq_one
  intro e he
  exfalso
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at he
  exact absurd he.2.1 (by rw [he.1.1, he.1.2]; exact lt_irrefl _)

lemma pw_insert {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (u x : Fin n) (S : Finset (Fin n)) (hux : u < x) (hS : IsLeast (↑S : Set (Fin n)) x) :
    pathWeight A (insert u S) = A u x * pathWeight A S := by
  classical
  have hxS : x ∈ S := hS.1
  have hle : ∀ y ∈ S, x ≤ y := fun y hy => hS.2 hy
  unfold pathWeight
  have hnot : (u, x) ∉ (S ×ˢ S).filter (fun e : Fin n × Fin n =>
      e.1 < e.2 ∧ ¬ ∃ v ∈ S, e.1 < v ∧ v < e.2) := by
    intro hmem
    simp only [Finset.mem_filter, Finset.mem_product] at hmem
    exact absurd (hle u hmem.1.1) (not_le.mpr hux)
  have key := Finset.prod_insert (f := fun e : Fin n × Fin n => A e.1 e.2) hnot
  simp only at key
  rw [← key]
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨ha, hb⟩, hab, hno⟩
    have hbS : b ∈ S := by
      rcases hb with hb | hb
      · exfalso
        rw [hb] at hab
        rcases ha with ha | ha
        · rw [ha] at hab; exact lt_irrefl _ hab
        · exact absurd (lt_of_le_of_lt (hle a ha) hab) (not_lt.mpr hux.le)
      · exact hb
    rcases ha with ha | ha
    · left
      refine ⟨ha, ?_⟩
      by_contra hne
      rw [ha] at hno
      exact hno ⟨x, Or.inr hxS, hux, lt_of_le_of_ne (hle b hbS) (Ne.symm hne)⟩
    · right
      exact ⟨⟨ha, hbS⟩, hab, fun ⟨v, hv, h1, h2⟩ => hno ⟨v, Or.inr hv, h1, h2⟩⟩
  · rintro (⟨ha, hb⟩ | ⟨⟨ha, hb⟩, hab, hno⟩)
    · rw [ha, hb]
      refine ⟨⟨Or.inl rfl, Or.inr hxS⟩, hux, ?_⟩
      rintro ⟨v, hv | hv, h1, h2⟩
      · rw [hv] at h1; exact lt_irrefl _ h1
      · exact not_lt.mpr (hle v hv) h2
    · refine ⟨⟨Or.inr ha, Or.inr hb⟩, hab, ?_⟩
      rintro ⟨v, hv | hv, h1, h2⟩
      · rw [hv] at h1
        exact absurd (lt_of_le_of_lt (hle a ha) h1) (not_lt.mpr hux.le)
      · exact hno ⟨v, hv, h1, h2⟩

open Classical in
/-- Sum of the weights of all paths from `u` to `v`. -/
noncomputable def Wt {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (u v : Fin n) : R :=
  ∑ S : Finset (Fin n),
    if IsLeast (↑S : Set (Fin n)) u ∧ IsGreatest (↑S : Set (Fin n)) v then pathWeight A S else 0

lemma glue_first {n : ℕ} (u x v : Fin n) (S : Finset (Fin n)) (hux : u < x)
    (hS : IsLeast (↑S : Set (Fin n)) x) :
    IsLeast (↑(insert u S) : Set (Fin n)) u ∧
      (IsGreatest (↑(insert u S) : Set (Fin n)) v ↔ IsGreatest (↑S : Set (Fin n)) v) := by
  have hxS : x ∈ S := hS.1
  have hle : ∀ y ∈ S, x ≤ y := fun y hy => hS.2 hy
  refine ⟨⟨Finset.mem_coe.mpr (Finset.mem_insert_self _ _), fun y hy => ?_⟩, ?_, ?_⟩
  · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with h | h
    · exact h.ge
    · exact hux.le.trans (hle y h)
  · intro hg
    have hv : v ∈ insert u S := hg.1
    have hub : ∀ y ∈ insert u S, y ≤ v := fun y hy => hg.2 hy
    refine ⟨?_, fun y hy => hub y (Finset.mem_insert_of_mem hy)⟩
    rcases Finset.mem_insert.mp hv with h | h
    · exfalso
      have := hub x (Finset.mem_insert_of_mem hxS)
      rw [h] at this
      exact absurd this (not_le.mpr hux)
    · exact h
  · intro hg
    have hv : v ∈ S := hg.1
    have hub : ∀ y ∈ S, y ≤ v := fun y hy => hg.2 hy
    refine ⟨Finset.mem_coe.mpr (Finset.mem_insert_of_mem hv), fun y hy => ?_⟩
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with h | h
    · rw [h]; exact hux.le.trans (hle v hv)
    · exact hub y h

lemma Wt_rec {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (hA : ∀ i j, j ≤ i → A i j = 0) (u v : Fin n) :
    Wt A u v = (if u = v then 1 else 0) + ∑ x, A u x * Wt A x v := by
  classical
  set f : Finset (Fin n) → R := fun S =>
    if IsLeast (↑S : Set (Fin n)) u ∧ IsGreatest (↑S : Set (Fin n)) v then pathWeight A S else 0
    with hf
  set h : Fin n × Finset (Fin n) → R := fun p => A u p.1 *
    (if IsLeast (↑p.2 : Set (Fin n)) p.1 ∧ IsGreatest (↑p.2 : Set (Fin n)) v
      then pathWeight A p.2 else 0) with hh
  have hval : ∀ (x : Fin n) (S : Finset (Fin n)), u < x → IsLeast (↑S : Set (Fin n)) x →
      h (x, S) = f (insert u S) := by
    intro x S hux hS
    obtain ⟨g1, g2⟩ := glue_first u x v S hux hS
    rw [hh, hf]
    simp only
    by_cases hg : IsGreatest (↑S : Set (Fin n)) v
    · rw [if_pos ⟨hS, hg⟩, if_pos ⟨g1, g2.mpr hg⟩, pw_insert A u x S hux hS]
    · rw [if_neg (fun hc => hg hc.2), if_neg (fun hc => hg (g2.mp hc.2)), mul_zero]
  have hfacts : ∀ p : Fin n × Finset (Fin n), h p ≠ 0 →
      u < p.1 ∧ IsLeast (↑p.2 : Set (Fin n)) p.1 := by
    intro p hp
    have h1 : A u p.1 ≠ 0 := left_ne_zero_of_mul hp
    have h2 := right_ne_zero_of_mul hp
    refine ⟨not_le.mp (fun hle => h1 (hA _ _ hle)), ?_⟩
    by_contra hc
    exact h2 (if_neg (fun hc' => hc hc'.1))
  have hsingle : f {u} = if u = v then 1 else 0 := by
    simp only [hf]
    by_cases huv : u = v
    · subst huv
      rw [if_pos rfl, if_pos, pw_singleton]
      rw [Finset.coe_singleton]
      exact ⟨isLeast_singleton, isGreatest_singleton⟩
    · rw [if_neg huv, if_neg]
      rintro ⟨-, hg⟩
      have : v ∈ ({u} : Finset (Fin n)) := hg.1
      exact huv (Finset.mem_singleton.mp this).symm
  have hsum : ∑ x, A u x * Wt A x v = ∑ p : Fin n × Finset (Fin n), h p := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold Wt
    rw [Finset.mul_sum]
  have hW : Wt A u v = ∑ S, f S := rfl
  rw [hW, hsum, ← Finset.add_sum_erase Finset.univ f (Finset.mem_univ {u}), hsingle]
  congr 1
  symm
  refine Finset.sum_bij_ne_zero (fun p _ _ => insert u p.2) ?_ ?_ ?_ ?_
  · intro p _ hp
    obtain ⟨hux, hS⟩ := hfacts p hp
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    intro heq
    have hx : p.1 ∈ insert u p.2 := Finset.mem_insert_of_mem hS.1
    rw [heq, Finset.mem_singleton] at hx
    exact absurd hx (ne_of_gt hux)
  · intro p _ hp q _ hq heq
    obtain ⟨hux, hS⟩ := hfacts p hp
    obtain ⟨hux', hS'⟩ := hfacts q hq
    have hu1 : u ∉ p.2 := fun hmem => absurd (hS.2 hmem) (not_le.mpr hux)
    have hu2 : u ∉ q.2 := fun hmem => absurd (hS'.2 hmem) (not_le.mpr hux')
    have h2 : p.2 = q.2 := by
      rw [← Finset.erase_insert hu1, ← Finset.erase_insert hu2]
      rw [heq]
    have h1 : p.1 = q.1 := by
      rw [← h2] at hS'
      exact hS.unique hS'
    exact Prod.ext h1 h2
  · intro S hS hfS
    rw [Finset.mem_erase] at hS
    have hc : IsLeast (↑S : Set (Fin n)) u ∧ IsGreatest (↑S : Set (Fin n)) v := by
      by_contra hc
      exact hfS (if_neg hc)
    have huS : u ∈ S := hc.1.1
    have hle : ∀ y ∈ S, u ≤ y := fun y hy => hc.1.2 hy
    have hne : (S.erase u).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      apply hS.1
      ext y
      rw [Finset.mem_singleton]
      constructor
      · intro hy
        by_contra hyu
        have : y ∈ S.erase u := Finset.mem_erase.mpr ⟨hyu, hy⟩
        rw [he] at this
        exact absurd this (Finset.notMem_empty _)
      · intro hy; rw [hy]; exact huS
    have hmin : IsLeast (↑(S.erase u) : Set (Fin n)) ((S.erase u).min' hne) :=
      ⟨Finset.mem_coe.mpr (Finset.min'_mem _ hne), fun y hy => Finset.min'_le _ y hy⟩
    have hux : u < (S.erase u).min' hne := by
      have hm := Finset.mem_erase.mp (Finset.min'_mem _ hne)
      exact lt_of_le_of_ne (hle _ hm.2) (Ne.symm hm.1)
    have hv := hval _ _ hux hmin
    rw [Finset.insert_erase huS] at hv
    refine ⟨((S.erase u).min' hne, S.erase u), Finset.mem_univ _, ?_, ?_⟩
    · rw [hv]; exact hfS
    · exact Finset.insert_erase huS
  · intro p _ hp
    obtain ⟨hux, hS⟩ := hfacts p hp
    exact hval p.1 p.2 hux hS

lemma inv_eq_W {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (hA : ∀ i j, j ≤ i → A i j = 0) : (1 - A)⁻¹ = Matrix.of (Wt A) := by
  apply Matrix.inv_eq_right_inv
  ext u v
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.of_apply]
  rw [Wt_rec A hA u v]
  ring

/-! ### Splitting a path weight at a vertex -/

open Classical in
noncomputable def lo {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (v : Fin n) (S : Finset (Fin n)) : R :=
  ∏ e ∈ ((S ×ˢ S).filter (fun e : Fin n × Fin n =>
    e.1 < e.2 ∧ ¬ ∃ w ∈ S, e.1 < w ∧ w < e.2)).filter (fun e => e.2 ≤ v), A e.1 e.2

open Classical in
noncomputable def hi {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (v : Fin n) (S : Finset (Fin n)) : R :=
  ∏ e ∈ ((S ×ˢ S).filter (fun e : Fin n × Fin n =>
    e.1 < e.2 ∧ ¬ ∃ w ∈ S, e.1 < w ∧ w < e.2)).filter (fun e => ¬ e.2 ≤ v), A e.1 e.2

lemma pw_split {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (v : Fin n) (S : Finset (Fin n)) : pathWeight A S = lo A v S * hi A v S := by
  classical
  unfold pathWeight lo hi
  rw [Finset.prod_filter_mul_prod_filter_not]

lemma lo_aux {n : ℕ} (v : Fin n) (S S' : Finset (Fin n))
    (h : ∀ x, x ≤ v → (x ∈ S ↔ x ∈ S')) (a b : Fin n) :
    (((a ∈ S ∧ b ∈ S) ∧ a < b ∧ ¬ ∃ w ∈ S, a < w ∧ w < b) ∧ b ≤ v) →
    (((a ∈ S' ∧ b ∈ S') ∧ a < b ∧ ¬ ∃ w ∈ S', a < w ∧ w < b) ∧ b ≤ v) := by
  rintro ⟨⟨⟨ha, hb⟩, hab, hno⟩, hbv⟩
  refine ⟨⟨⟨(h a (hab.le.trans hbv)).mp ha, (h b hbv).mp hb⟩, hab, ?_⟩, hbv⟩
  rintro ⟨w, hw, h1, h2⟩
  exact hno ⟨w, (h w (h2.le.trans hbv)).mpr hw, h1, h2⟩

lemma lo_congr {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (v : Fin n) (S S' : Finset (Fin n)) (h : ∀ x, x ≤ v → (x ∈ S ↔ x ∈ S')) :
    lo A v S = lo A v S' := by
  unfold lo
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_product]
  exact ⟨lo_aux v S S' h a b, lo_aux v S' S (fun x hx => (h x hx).symm) a b⟩

lemma hi_aux {n : ℕ} (v : Fin n) (S S' : Finset (Fin n)) (hvS : v ∈ S)
    (h : ∀ x, v ≤ x → (x ∈ S ↔ x ∈ S')) (a b : Fin n) :
    (((a ∈ S ∧ b ∈ S) ∧ a < b ∧ ¬ ∃ w ∈ S, a < w ∧ w < b) ∧ ¬ b ≤ v) →
    (((a ∈ S' ∧ b ∈ S') ∧ a < b ∧ ¬ ∃ w ∈ S', a < w ∧ w < b) ∧ ¬ b ≤ v) := by
  rintro ⟨⟨⟨ha, hb⟩, hab, hno⟩, hbv⟩
  have hva : v ≤ a := by
    by_contra hc
    exact hno ⟨v, hvS, not_le.mp hc, not_le.mp hbv⟩
  refine ⟨⟨⟨(h a hva).mp ha, (h b (not_le.mp hbv).le).mp hb⟩, hab, ?_⟩, hbv⟩
  rintro ⟨w, hw, h1, h2⟩
  exact hno ⟨w, (h w (hva.trans h1.le)).mpr hw, h1, h2⟩

lemma hi_congr {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (v : Fin n) (S S' : Finset (Fin n)) (hvS : v ∈ S) (hvS' : v ∈ S')
    (h : ∀ x, v ≤ x → (x ∈ S ↔ x ∈ S')) :
    hi A v S = hi A v S' := by
  unfold hi
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_product]
  exact ⟨hi_aux v S S' hvS h a b, hi_aux v S' S hvS' (fun x hx => (h x hx).symm) a b⟩

/-! ### The tail-swapping involution -/

open Classical in
/-- Vertices lying on at least two paths. -/
noncomputable def bad {n k : ℕ} (P : Fin k → Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun x => ∃ i j, i ≠ j ∧ x ∈ P i ∧ x ∈ P j)

/-- At or below the first bad vertex. -/
def low {n k : ℕ} (P : Fin k → Finset (Fin n)) : Fin n → Prop :=
  fun x => ∀ y ∈ bad P, x ≤ y

open Classical in
/-- Indices of the paths through the first bad vertex. -/
noncomputable def idx {n k : ℕ} (P : Fin k → Finset (Fin n)) : Finset (Fin k) :=
  Finset.univ.filter (fun l => ∃ x ∈ bad P, low P x ∧ x ∈ P l)

open Classical in
noncomputable def tauOf {k : ℕ} (I : Finset (Fin k)) : Equiv.Perm (Fin k) :=
  if h : ∃ p : Fin k × Fin k, p.1 ≠ p.2 ∧ p.1 ∈ I ∧ p.2 ∈ I then
    Equiv.swap (Classical.choose h).1 (Classical.choose h).2
  else 1

open Classical in
noncomputable def swapP {n k : ℕ} (P : Fin k → Finset (Fin n)) : Fin k → Finset (Fin n) :=
  fun l => (P l).filter (low P) ∪ (P (tauOf (idx P) l)).filter (fun x => ¬ low P x)

lemma tauOf_mul_self {k : ℕ} (I : Finset (Fin k)) : tauOf I * tauOf I = 1 := by
  unfold tauOf
  split_ifs
  · exact Equiv.swap_mul_self _ _
  · exact one_mul 1

lemma tauOf_invol {k : ℕ} (I : Finset (Fin k)) (l : Fin k) : tauOf I (tauOf I l) = l := by
  have := congrArg (fun π : Equiv.Perm (Fin k) => π l) (tauOf_mul_self I)
  simpa using this

lemma mem_swapP_low {n k : ℕ} (P : Fin k → Finset (Fin n)) {x : Fin n} (h : low P x)
    (l : Fin k) : x ∈ swapP P l ↔ x ∈ P l := by
  simp [swapP, h]

lemma mem_swapP_high {n k : ℕ} (P : Fin k → Finset (Fin n)) {x : Fin n} (h : ¬ low P x)
    (l : Fin k) : x ∈ swapP P l ↔ x ∈ P (tauOf (idx P) l) := by
  simp [swapP, h]

lemma bad_swapP {n k : ℕ} (P : Fin k → Finset (Fin n)) : bad (swapP P) = bad P := by
  ext x
  simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : low P x
  · simp only [mem_swapP_low P h]
  · simp only [mem_swapP_high P h]
    constructor
    · rintro ⟨i, j, hij, hi, hj⟩
      exact ⟨_, _, fun e => hij ((tauOf (idx P)).injective e), hi, hj⟩
    · rintro ⟨i, j, hij, hi, hj⟩
      exact ⟨tauOf (idx P) i, tauOf (idx P) j, fun e => hij ((tauOf (idx P)).injective e),
        by rw [tauOf_invol]; exact hi, by rw [tauOf_invol]; exact hj⟩

lemma low_swapP {n k : ℕ} (P : Fin k → Finset (Fin n)) : low (swapP P) = low P := by
  show (fun x => ∀ y ∈ bad (swapP P), x ≤ y) = _
  rw [bad_swapP]
  rfl

lemma idx_swapP {n k : ℕ} (P : Fin k → Finset (Fin n)) : idx (swapP P) = idx P := by
  ext l
  simp only [idx, Finset.mem_filter, Finset.mem_univ, true_and, bad_swapP, low_swapP]
  constructor
  · rintro ⟨x, hx, hl, hm⟩
    exact ⟨x, hx, hl, (mem_swapP_low P hl l).mp hm⟩
  · rintro ⟨x, hx, hl, hm⟩
    exact ⟨x, hx, hl, (mem_swapP_low P hl l).mpr hm⟩

lemma swapP_swapP {n k : ℕ} (P : Fin k → Finset (Fin n)) : swapP (swapP P) = P := by
  funext l
  ext x
  by_cases h : low P x
  · rw [mem_swapP_low (swapP P) (by rw [low_swapP]; exact h), mem_swapP_low P h]
  · rw [mem_swapP_high (swapP P) (by rw [low_swapP]; exact h), idx_swapP,
      mem_swapP_high P h, tauOf_invol]

def Ends {n k : ℕ} (a b : Fin k → Fin n) (σ : Equiv.Perm (Fin k))
    (P : Fin k → Finset (Fin n)) : Prop :=
  ∀ i, IsLeast (↑(P i) : Set (Fin n)) (a i) ∧ IsGreatest (↑(P i) : Set (Fin n)) (b (σ i))

def Disj {n k : ℕ} (P : Fin k → Finset (Fin n)) : Prop :=
  ∀ i j, i ≠ j → Disjoint (P i) (P j)

lemma first_bad {n k : ℕ} (P : Fin k → Finset (Fin n)) (hD : ¬ Disj P) :
    ∃ (v : Fin n) (i j : Fin k), i ≠ j ∧ tauOf (idx P) = Equiv.swap i j ∧ v ∈ P i ∧ v ∈ P j ∧
      ∀ x, low P x ↔ x ≤ v := by
  classical
  unfold Disj at hD
  push Not at hD
  obtain ⟨i0, j0, hne0, hnd⟩ := hD
  obtain ⟨x0, hx1, hx2⟩ := Finset.not_disjoint_iff.mp hnd
  have hB : (bad P).Nonempty :=
    ⟨x0, by unfold bad; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i0, j0, hne0, hx1, hx2⟩⟩
  have hv : (bad P).min' hB ∈ bad P := Finset.min'_mem _ hB
  have hlow : ∀ x, low P x ↔ x ≤ (bad P).min' hB := by
    intro x
    exact ⟨fun h => h _ hv, fun h y hy => le_trans h (Finset.min'_le _ y hy)⟩
  have hv' := hv
  unfold bad at hv'
  rw [Finset.mem_filter] at hv'
  obtain ⟨-, i1, j1, hne1, hi1, hj1⟩ := hv'
  have hmemidx : ∀ l, (bad P).min' hB ∈ P l → l ∈ idx P := by
    intro l hl
    unfold idx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hv, (hlow _).mpr le_rfl, hl⟩
  have hidxmem : ∀ l, l ∈ idx P → (bad P).min' hB ∈ P l := by
    intro l hl
    unfold idx at hl
    rw [Finset.mem_filter] at hl
    obtain ⟨-, x, hx, hxl, hxm⟩ := hl
    have : x = (bad P).min' hB := le_antisymm ((hlow x).mp hxl) (Finset.min'_le _ x hx)
    rw [← this]; exact hxm
  have hex : ∃ p : Fin k × Fin k, p.1 ≠ p.2 ∧ p.1 ∈ idx P ∧ p.2 ∈ idx P :=
    ⟨(i1, j1), hne1, hmemidx i1 hi1, hmemidx j1 hj1⟩
  have hspec := Classical.choose_spec hex
  refine ⟨(bad P).min' hB, (Classical.choose hex).1, (Classical.choose hex).2, hspec.1, ?_,
    hidxmem _ hspec.2.1, hidxmem _ hspec.2.2, hlow⟩
  unfold tauOf
  rw [dif_pos hex]

lemma ends_glue {n : ℕ} (S T S' : Finset (Fin n)) (v a g : Fin n)
    (hmem : ∀ x, x ∈ S' ↔ (x ≤ v ∧ x ∈ S) ∨ (v < x ∧ x ∈ T)) (hS : v ∈ S) (hT : v ∈ T)
    (h1 : IsLeast (↑S : Set (Fin n)) a) (h2 : IsGreatest (↑T : Set (Fin n)) g) :
    IsLeast (↑S' : Set (Fin n)) a ∧ IsGreatest (↑S' : Set (Fin n)) g := by
  have h1m : a ∈ S := h1.1
  have h1b : ∀ y ∈ S, a ≤ y := fun y hy => h1.2 hy
  have h2m : g ∈ T := h2.1
  have h2b : ∀ y ∈ T, y ≤ g := fun y hy => h2.2 hy
  refine ⟨⟨Finset.mem_coe.mpr ((hmem a).mpr (Or.inl ⟨h1b v hS, h1m⟩)), fun y hy => ?_⟩,
    ⟨Finset.mem_coe.mpr ?_, fun y hy => ?_⟩⟩
  · rcases (hmem y).mp (Finset.mem_coe.mp hy) with ⟨_, h⟩ | ⟨h, _⟩
    · exact h1b y h
    · exact (h1b v hS).trans h.le
  · rcases le_or_gt g v with h | h
    · have hgv : g = v := le_antisymm h (h2b v hT)
      exact (hmem g).mpr (Or.inl ⟨h, hgv ▸ hS⟩)
    · exact (hmem g).mpr (Or.inr ⟨h, h2m⟩)
  · rcases (hmem y).mp (Finset.mem_coe.mp hy) with ⟨h, _⟩ | ⟨_, h⟩
    · exact h.trans (h2b v hT)
    · exact h2b y h

lemma swap_key {R : Type*} [CommRing R] {n k : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (a b : Fin k → Fin n) (σ : Equiv.Perm (Fin k)) (P : Fin k → Finset (Fin n))
    (hE : Ends a b σ P) (hD : ¬ Disj P) :
    ∃ i j, i ≠ j ∧ tauOf (idx P) = Equiv.swap i j ∧
      Ends a b (σ * tauOf (idx P)) (swapP P) ∧ ¬ Disj (swapP P) ∧
      ∏ l, pathWeight A (swapP P l) = ∏ l, pathWeight A (P l) := by
  obtain ⟨v, i, j, hij, hτ, hvi, hvj, hlow⟩ := first_bad P hD
  refine ⟨i, j, hij, hτ, ?_, ?_, ?_⟩
  all_goals
    have hmemL : ∀ l x, x ≤ v → (x ∈ swapP P l ↔ x ∈ P l) :=
      fun l x hx => mem_swapP_low P ((hlow x).mpr hx) l
    have hmemH : ∀ l x, v < x → (x ∈ swapP P l ↔ x ∈ P (Equiv.swap i j l)) := by
      intro l x hx
      rw [mem_swapP_high P (fun h => not_lt.mpr ((hlow x).mp h) hx) l, hτ]
    have hfix : ∀ l, Equiv.swap i j l = l → swapP P l = P l := by
      intro l hl
      ext x
      rcases le_or_gt x v with hx | hx
      · exact hmemL l x hx
      · rw [hmemH l x hx, hl]
    have hcase : ∀ l, Equiv.swap i j l = l ∨ (v ∈ P l ∧ v ∈ P (Equiv.swap i j l)) := by
      intro l
      by_cases h1 : l = i
      · right; rw [h1, Equiv.swap_apply_left]; exact ⟨hvi, hvj⟩
      by_cases h2 : l = j
      · right; rw [h2, Equiv.swap_apply_right]; exact ⟨hvj, hvi⟩
      left; exact Equiv.swap_apply_of_ne_of_ne h1 h2
  · intro l
    rw [hτ]
    show IsLeast (↑(swapP P l) : Set (Fin n)) (a l) ∧
      IsGreatest (↑(swapP P l) : Set (Fin n)) (b (σ (Equiv.swap i j l)))
    rcases hcase l with h | ⟨h1, h2⟩
    · rw [hfix l h, h]; exact hE l
    · refine ends_glue (P l) (P (Equiv.swap i j l)) (swapP P l) v _ _ (fun x => ?_) h1 h2
        (hE l).1 (hE (Equiv.swap i j l)).2
      rcases le_or_gt x v with hx | hx
      · rw [hmemL l x hx]
        constructor
        · intro h; exact Or.inl ⟨hx, h⟩
        · rintro (⟨_, h⟩ | ⟨h, _⟩)
          · exact h
          · exact absurd hx (not_le.mpr h)
      · rw [hmemH l x hx]
        constructor
        · intro h; exact Or.inr ⟨hx, h⟩
        · rintro (⟨h, _⟩ | ⟨_, h⟩)
          · exact absurd hx (not_lt.mpr h)
          · exact h
  · intro hd
    exact Finset.disjoint_left.mp (hd i j hij) ((hmemL i v le_rfl).mpr hvi)
      ((hmemL j v le_rfl).mpr hvj)
  · have hlo : ∀ l, lo A v (swapP P l) = lo A v (P l) :=
      fun l => lo_congr A v _ _ (fun x hx => hmemL l x hx)
    have hhi : ∀ l, hi A v (swapP P l) = hi A v (P (Equiv.swap i j l)) := by
      intro l
      rcases hcase l with h | ⟨h1, h2⟩
      · rw [hfix l h, h]
      · apply hi_congr A v _ _ ((hmemL l v le_rfl).mpr h1) h2
        intro x hx
        rcases eq_or_lt_of_le hx with hxv | hxv
        · rw [← hxv]
          exact ⟨fun _ => h2, fun _ => (hmemL l v le_rfl).mpr h1⟩
        · exact hmemH l x hxv
    calc ∏ l, pathWeight A (swapP P l)
        = ∏ l, (lo A v (swapP P l) * hi A v (swapP P l)) :=
          Finset.prod_congr rfl fun l _ => pw_split A v _
      _ = ∏ l, (lo A v (P l) * hi A v (P (Equiv.swap i j l))) :=
          Finset.prod_congr rfl fun l _ => by rw [hlo, hhi]
      _ = (∏ l, lo A v (P l)) * ∏ l, hi A v (P (Equiv.swap i j l)) := Finset.prod_mul_distrib
      _ = (∏ l, lo A v (P l)) * ∏ l, hi A v (P l) := by
          rw [Equiv.prod_comp (Equiv.swap i j) (fun l => hi A v (P l))]
      _ = ∏ l, pathWeight A (P l) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun l _ => (pw_split A v _).symm

open Classical in
lemma invol_sum {R : Type*} [CommRing R] {n k : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (a b : Fin k → Fin n) :
    ∑ p : Equiv.Perm (Fin k) × (Fin k → Finset (Fin n)),
      ((Equiv.Perm.sign p.1 : ℤ) : R) *
        (if Ends a b p.1 p.2 ∧ ¬ Disj p.2 then ∏ i, pathWeight A (p.2 i) else 0) = 0 := by
  apply Finset.sum_ninvolution (fun p => (p.1 * tauOf (idx p.2), swapP p.2))
  · rintro ⟨σ, P⟩
    simp only
    by_cases h : Ends a b σ P ∧ ¬ Disj P
    · obtain ⟨i, j, hij, hτ, hE', hD', hw⟩ := swap_key A a b σ P h.1 h.2
      rw [if_pos h, if_pos ⟨hE', hD'⟩, hw, hτ, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij]
      simp
    · have h' : ¬ (Ends a b (σ * tauOf (idx P)) (swapP P) ∧ ¬ Disj (swapP P)) := by
        intro h2
        obtain ⟨i, j, hij, hτ, hE', hD', hw⟩ := swap_key A a b _ _ h2.1 h2.2
        apply h
        rw [swapP_swapP] at hD'
        rw [swapP_swapP, idx_swapP, mul_assoc, tauOf_mul_self, mul_one] at hE'
        exact ⟨hE', hD'⟩
      rw [if_neg h, if_neg h']
      simp
  · rintro ⟨σ, P⟩ hne heq
    simp only at hne heq
    have h : Ends a b σ P ∧ ¬ Disj P := by
      by_contra h
      exact hne (by rw [if_neg h, mul_zero])
    obtain ⟨i, j, hij, hτ, -⟩ := swap_key A a b σ P h.1 h.2
    have h1 : σ * tauOf (idx P) = σ := (Prod.mk.injEq _ _ _ _ ▸ heq).1
    rw [hτ] at h1
    have h2 := congrArg (fun π : Equiv.Perm (Fin k) => π i) h1
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left] at h2
    exact hij (σ.injective h2).symm
  · intro p
    exact Finset.mem_univ _
  · rintro ⟨σ, P⟩
    simp only
    rw [idx_swapP, swapP_swapP, mul_assoc, tauOf_mul_self, mul_one]

open Classical in
lemma det_expand {R : Type*} [CommRing R] {n k : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (a b : Fin k → Fin n) :
    ((Matrix.of (Wt A)).submatrix a b).det =
      ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : R) *
        ∑ P : Fin k → Finset (Fin n),
          if Ends a b σ P then ∏ i, pathWeight A (P i) else 0 := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  show ∏ i, Wt A (a i) (b (σ i)) = _
  unfold Wt
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun P _ => ?_
  by_cases hE : Ends a b σ P
  · rw [if_pos hE]
    exact Finset.prod_congr rfl fun i _ => if_pos (hE i)
  · rw [if_neg hE]
    have hE' : ¬ ∀ i, IsLeast (↑(P i) : Set (Fin n)) (a i) ∧
        IsGreatest (↑(P i) : Set (Fin n)) (b (σ i)) := hE
    obtain ⟨i, hi⟩ := not_forall.mp hE'
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

open Classical in
lemma disjoint_expand {R : Type*} [CommRing R] {n k : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (a b : Fin k → Fin n) :
    ((Matrix.of (Wt A)).submatrix a b).det =
      ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : R) *
        ∑ P : Fin k → Finset (Fin n),
          if Ends a b σ P ∧ Disj P then ∏ i, pathWeight A (P i) else 0 := by
  rw [det_expand, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  have hterm : ∀ σ : Equiv.Perm (Fin k),
      (((Equiv.Perm.sign σ : ℤ) : R) *
        ∑ P : Fin k → Finset (Fin n), if Ends a b σ P then ∏ i, pathWeight A (P i) else 0) -
      ((Equiv.Perm.sign σ : ℤ) : R) *
        ∑ P : Fin k → Finset (Fin n),
          (if Ends a b σ P ∧ Disj P then ∏ i, pathWeight A (P i) else 0) =
      ∑ P : Fin k → Finset (Fin n), ((Equiv.Perm.sign σ : ℤ) : R) *
        (if Ends a b σ P ∧ ¬ Disj P then ∏ i, pathWeight A (P i) else 0) := by
    intro σ
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    congr 1
    by_cases hE : Ends a b σ P <;> by_cases hD : Disj P <;> simp [hE, hD]
  rw [Finset.sum_congr rfl (fun σ _ => hterm σ), ← Fintype.sum_prod_type']
  exact invol_sum A a b

end OMA.P418328

theorem OMA.solution : type_of% @OMA.S_mo_418328.main := by
  intro R _ n k A hA
  have hinv : (1 - A)⁻¹ = (List.ofFn (OMA.S_mo_418328.rowFactor A)).prod :=
    Matrix.inv_eq_right_inv (OMA.P418328.one_sub_mul_prod A hA)
  have hfac : (List.ofFn (fun i => OMA.S_mo_418328.compound (k := k)
      (OMA.S_mo_418328.rowFactor A i))).prod =
      OMA.S_mo_418328.compound (k := k) ((1 - A)⁻¹) := by
    rw [hinv, OMA.P418328.compound_list_prod, List.map_ofFn]
    rfl
  intro factors
  have hfac' : factors = OMA.S_mo_418328.compound (k := k) ((1 - A)⁻¹) := hfac
  refine ⟨hfac'.symm, ?_⟩
  intro s t
  rw [hfac', OMA.P418328.inv_eq_W A hA]
  show ((Matrix.of (OMA.P418328.Wt A)).submatrix _ _).det = _
  rw [OMA.P418328.disjoint_expand]
  unfold OMA.S_mo_418328.disjointPathSum
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun P _ => ?_
  by_cases h : OMA.P418328.Ends (s.1.orderEmbOfFin s.2) (t.1.orderEmbOfFin t.2) σ P ∧
      OMA.P418328.Disj P
  · rw [if_pos h]; exact (if_pos h).symm
  · rw [if_neg h]; exact (if_neg h).symm

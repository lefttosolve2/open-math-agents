import OMAStatements.S_mo_282050

open scoped BigOperators Matrix

namespace ProjectiveAux

open OMA.S_mo_282050

def rows {R : Type} (p : Labels → Coord → R) (a b c : Labels) : Matrix Coord Coord R :=
  ![p a, p b, p c]

noncomputable def bracket {R : Type} [CommRing R] (p : Labels → Coord → R)
    (a b c : Labels) : R :=
  (rows p a b c).det

noncomputable def genericLifts (i : Labels) (j : Coord) : CoordinatePolynomial :=
  MvPolynomial.X (i, j)

noncomputable def crossNum {R : Type} [CommRing R] (p : Labels → Coord → R)
    (t : Fin 5 → Labels) : R :=
  bracket p (t 0) (t 1) (t 3) * bracket p (t 0) (t 2) (t 4)

noncomputable def crossDen {R : Type} [CommRing R] (p : Labels → Coord → R)
    (t : Fin 5 → Labels) : R :=
  bracket p (t 0) (t 2) (t 3) * bracket p (t 0) (t 1) (t 4)

noncomputable def crossDifference {R : Type} [CommRing R] (p : Labels → Coord → R)
    (σ : Equiv.Perm Labels) (t : Fin 5 → Labels) : R :=
  crossNum p t * crossDen p (σ ∘ t) - crossDen p t * crossNum p (σ ∘ t)

lemma eval_bracket (p : Lifts) (a b c : Labels) :
    MvPolynomial.eval (fun ij => p ij.1 ij.2) (bracket genericLifts a b c) =
      bracket p a b c := by
  unfold bracket
  rw [RingHom.map_det]
  congr 1
  ext i j
  change MvPolynomial.eval (fun ij => p ij.1 ij.2) (rows genericLifts a b c i j) =
    rows p a b c i j
  fin_cases i <;> simp [rows, genericLifts]

lemma eval_cross (p : Lifts) (σ : Equiv.Perm Labels) (t : Fin 5 → Labels) :
    MvPolynomial.eval (fun ij => p ij.1 ij.2) (crossDifference genericLifts σ t) =
      crossDifference p σ t := by
  simp [crossDifference, crossNum, crossDen, eval_bracket]

noncomputable def moment (i : Labels) : Coord → ℂ :=
  ![1, (i.val : ℂ), (i.val : ℂ) ^ 2]

lemma bracket_moment (a b c : Labels) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    bracket moment a b c ≠ 0 := by
  have val_cast {i j : Labels} (hne : i ≠ j) : (i.val : ℂ) ≠ (j.val : ℂ) := by
    intro h
    exact hne (Fin.ext (by exact_mod_cast h))
  have he :
      bracket moment a b c =
        ((b.val : ℂ) - a.val) * ((c.val : ℂ) - a.val) * ((c.val : ℂ) - b.val) := by
    unfold bracket
    rw [Matrix.det_fin_three]
    simp [rows, moment]
    ring
  rw [he]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (val_cast hab.symm))
    (sub_ne_zero.mpr (val_cast hac.symm))) (sub_ne_zero.mpr (val_cast hbc.symm))

lemma bracket_generic_ne (a b c : Labels) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    bracket genericLifts a b c ≠ 0 := by
  intro he
  have h := eval_bracket moment a b c
  rw [he, map_zero] at h
  exact bracket_moment a b c hab hac hbc h.symm

lemma cross_generic_ne (σ : Equiv.Perm Labels) (t : Fin 5 → Labels)
    (ht : Function.Injective t) (hnot : ∀ i, σ (t i) ≠ t 4) :
    crossDifference genericLifts σ t ≠ 0 := by
  let p : Lifts := fun j => if j = t 4 then moment (t 2) else moment j
  have hn {i j : Fin 5} (h : i ≠ j) : t i ≠ t j := fun he => h (ht he)
  have h0 : p (t 0) = moment (t 0) := if_neg (hn (by decide))
  have h1 : p (t 1) = moment (t 1) := if_neg (hn (by decide))
  have h2 : p (t 2) = moment (t 2) := if_neg (hn (by decide))
  have h3 : p (t 3) = moment (t 3) := if_neg (hn (by decide))
  have h4 : p (t 4) = moment (t 2) := if_pos rfl
  have hs (i : Fin 5) : p (σ (t i)) = moment (σ (t i)) := if_neg (hnot i)
  have hpair {i j : Fin 5} (h : i ≠ j) : σ (t i) ≠ σ (t j) :=
    fun he => hn h (σ.injective he)
  have hz : crossNum p t = 0 := by
    have hdup : rows p (t 0) (t 2) (t 4) 1 = rows p (t 0) (t 2) (t 4) 2 := by
      simpa [rows] using h2.trans h4.symm
    rw [crossNum, bracket, bracket, Matrix.det_zero_of_row_eq (by decide : (1 : Coord) ≠ 2) hdup,
      mul_zero]
  have hd : crossDen p t ≠ 0 := by
    unfold crossDen bracket rows
    rw [h0, h1, h2, h3, h4]
    exact mul_ne_zero (bracket_moment _ _ _ (hn (by decide)) (hn (by decide)) (hn (by decide)))
      (bracket_moment _ _ _ (hn (by decide)) (hn (by decide)) (hn (by decide)))
  have hs' : crossNum p (σ ∘ t) ≠ 0 := by
    unfold crossNum bracket rows
    simp only [Function.comp_apply, hs]
    exact mul_ne_zero (bracket_moment _ _ _ (hpair (by decide)) (hpair (by decide)) (hpair (by decide)))
      (bracket_moment _ _ _ (hpair (by decide)) (hpair (by decide)) (hpair (by decide)))
  intro he
  have h := eval_cross p σ t
  rw [he, map_zero, crossDifference, hz, zero_mul, zero_sub] at h
  exact (neg_ne_zero.mpr (mul_ne_zero hd hs')) h.symm

noncomputable def triples : Finset (Labels × Labels × Labels) := by
  classical
  exact Finset.univ.filter fun w => w.1 ≠ w.2.1 ∧ w.1 ≠ w.2.2 ∧ w.2.1 ≠ w.2.2

noncomputable def comparisons : Finset (Equiv.Perm Labels × (Fin 5 → Labels)) :=
  (Set.toFinite {w : Equiv.Perm Labels × (Fin 5 → Labels) |
    Function.Injective w.2 ∧ ∀ i, w.1 (w.2 i) ≠ w.2 4}).toFinset

lemma mem_comparisons (σ : Equiv.Perm Labels) (t : Fin 5 → Labels) :
    (σ, t) ∈ comparisons ↔ Function.Injective t ∧ ∀ i, σ (t i) ≠ t 4 := by
  simp [comparisons]

noncomputable def testPolynomial : CoordinatePolynomial :=
  (∏ w ∈ triples, bracket genericLifts w.1 w.2.1 w.2.2) *
    (∏ w ∈ comparisons, crossDifference genericLifts w.1 w.2)

lemma test_ne : testPolynomial ≠ 0 := by
  unfold testPolynomial
  apply mul_ne_zero
  · apply Finset.prod_ne_zero_iff.2
    rintro ⟨a, b, c⟩ hw
    have hn : a ≠ b ∧ a ≠ c ∧ b ≠ c := (Finset.mem_filter.mp hw).2
    exact bracket_generic_ne a b c hn.1 hn.2.1 hn.2.2
  · apply Finset.prod_ne_zero_iff.2
    rintro ⟨σ, t⟩ hw
    have hh := (mem_comparisons σ t).mp hw
    exact cross_generic_ne σ t hh.1 hh.2

lemma evaluated_factors (p : Lifts) (hp : MvPolynomial.eval (fun ij => p ij.1 ij.2) testPolynomial ≠ 0) :
    (∀ a b c : Labels, a ≠ b → a ≠ c → b ≠ c → bracket p a b c ≠ 0) ∧
    (∀ (σ : Equiv.Perm Labels) (t : Fin 5 → Labels), Function.Injective t →
      (∀ i, σ (t i) ≠ t 4) → crossDifference p σ t ≠ 0) := by
  simp only [testPolynomial, map_mul, map_prod, eval_bracket, eval_cross, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff] at hp
  constructor
  · intro a b c hab hac hbc
    exact hp.1 (a, b, c) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hab, hac, hbc⟩)
  · intro σ t ht hnot
    exact hp.2 (σ, t) ((mem_comparisons σ t).2 ⟨ht, hnot⟩)

lemma choose_tuple (e z : Labels) (hne : e ≠ z) :
    ∃ t : Fin 5 → Labels, Function.Injective t ∧ t 4 = e ∧ ∀ i, t i ≠ z := by
  classical
  let S := ((Finset.univ : Finset Labels).erase e).erase z
  have hS : S.card = 5 := by
    dsimp only [S]
    rw [Finset.card_erase_of_mem (by simp [hne.symm]), Finset.card_erase_of_mem (Finset.mem_univ e)]
    decide
  obtain ⟨T, hsub, hcard⟩ := Finset.exists_subset_card_eq (s := S) (n := 4) (by omega)
  let b : Fin 4 ≃ {x // x ∈ T} := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
  have b_avoid (i : Fin 4) : (b i).val ≠ e ∧ (b i).val ≠ z := by
    have hm := hsub (b i).property
    exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1, (Finset.mem_erase.mp hm).1⟩
  let t : Fin 5 → Labels := Fin.lastCases e (fun i => (b i).val)
  have t_last : t (Fin.last 4) = e := Fin.lastCases_last
  have t_cast (i : Fin 4) : t i.castSucc = (b i).val := by simp [t]
  refine ⟨t, ?_, t_last, ?_⟩
  · intro i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · simp
    · intro h
      rw [t_last, t_cast] at h
      exact ((b_avoid _).1 h.symm).elim
    · intro h
      rw [t_cast, t_last] at h
      exact ((b_avoid _).1 h).elim
    · intro h
      simp only [t, Fin.lastCases_castSucc] at h
      exact congrArg Fin.castSucc (b.injective (Subtype.ext h))
  · intro i
    induction i using Fin.lastCases
    · rw [t_last]
      exact hne
    · rw [t_cast]
      exact (b_avoid _).2

lemma bracket_action {p : Lifts} {A : Matrix Coord Coord ℂ} {σ : Equiv.Perm Labels}
    {u : Labels → ℂ} (h : ∀ i, p i ᵥ* A = u i • p (σ i)) (a b c : Labels) :
    bracket p a b c * A.det = (u a * u b * u c) * bracket (p ∘ σ) a b c := by
  have he : rows p a b c * A =
      Matrix.diagonal ![u a, u b, u c] * rows (p ∘ σ) a b c := by
    ext i j
    rw [Matrix.diagonal_mul]
    change (rows p a b c i ᵥ* A) j = _
    fin_cases i
    · exact congrFun (h a) j
    · exact congrFun (h b) j
    · exact congrFun (h c) j
  have hdet := congrArg Matrix.det he
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_three] at hdet
  exact hdet

lemma bracket_comp (p : Lifts) (σ : Equiv.Perm Labels) (a b c : Labels) :
    bracket (p ∘ σ) a b c = bracket p (σ a) (σ b) (σ c) := rfl

lemma cross_invariant {p : Lifts} {A : Matrix Coord Coord ℂ} {σ : Equiv.Perm Labels}
    {u : Labels → ℂ} (h : ∀ i, p i ᵥ* A = u i • p (σ i)) (hA : A.det ≠ 0) (t : Fin 5 → Labels) :
    crossDifference p σ t = 0 := by
  let v := u (t 0) ^ 2 * u (t 1) * u (t 2) * u (t 3) * u (t 4)
  have hNum : crossNum p t * A.det ^ 2 = v * crossNum p (σ ∘ t) := by
    unfold crossNum v
    rw [show bracket p (t 0) (t 1) (t 3) * bracket p (t 0) (t 2) (t 4) * A.det ^ 2 =
      (bracket p (t 0) (t 1) (t 3) * A.det) * (bracket p (t 0) (t 2) (t 4) * A.det) by ring,
      bracket_action h, bracket_action h]
    simp only [Function.comp_apply, bracket_comp]
    ring
  have hDen : crossDen p t * A.det ^ 2 = v * crossDen p (σ ∘ t) := by
    unfold crossDen v
    rw [show bracket p (t 0) (t 2) (t 3) * bracket p (t 0) (t 1) (t 4) * A.det ^ 2 =
      (bracket p (t 0) (t 2) (t 3) * A.det) * (bracket p (t 0) (t 1) (t 4) * A.det) by ring,
      bracket_action h, bracket_action h]
    simp only [Function.comp_apply, bracket_comp]
    ring
  have hz : crossDifference p σ t * A.det ^ 2 = 0 := by
    unfold crossDifference
    linear_combination crossDen p (σ ∘ t) * hNum - crossNum p (σ ∘ t) * hDen
  exact (mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ hA)

lemma scalar_of_fixed {p : Lifts} {A : Matrix Coord Coord ℂ} {u : Labels → ℂ}
    (h : ∀ i, p i ᵥ* A = u i • p i) (hu : ∀ i, u i ≠ 0)
    (hbr : ∀ a b c : Labels, a ≠ b → a ≠ c → b ≠ c → bracket p a b c ≠ 0) :
    A = u 0 • (1 : Matrix Coord Coord ℂ) := by
  have det_formula (a b c : Labels) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      A.det = u a * u b * u c := by
    have he := bracket_action (σ := Equiv.refl _) h a b c
    change bracket p a b c * A.det = (u a * u b * u c) * bracket p a b c at he
    exact mul_left_cancel₀ (hbr a b c hab hac hbc) (by simpa [mul_comm] using he)
  have h013 := det_formula 0 1 3 (by decide) (by decide) (by decide)
  have h023 := det_formula 0 2 3 (by decide) (by decide) (by decide)
  have h123 := det_formula 1 2 3 (by decide) (by decide) (by decide)
  have h10 : u 1 = u 0 := by
    apply mul_right_cancel₀ (mul_ne_zero (hu 2) (hu 3))
    linear_combination h023 - h123
  have h20 : u 2 = u 0 := by
    apply mul_right_cancel₀ (mul_ne_zero (hu 1) (hu 3))
    linear_combination h013 - h123
  let T := rows p 0 1 2
  have hT : IsUnit T.det := isUnit_iff_ne_zero.2 (hbr 0 1 2 (by decide) (by decide) (by decide))
  have hprod : T * A = T * (u 0 • (1 : Matrix Coord Coord ℂ)) := by
    rw [Matrix.mul_smul, Matrix.mul_one]
    ext i j
    change (T i ᵥ* A) j = (u 0 • T i) j
    fin_cases i
    · exact congrFun (h 0) j
    · exact congrFun ((h 1).trans (congrArg (fun c : ℂ => c • p 1) h10)) j
    · exact congrFun ((h 2).trans (congrArg (fun c : ℂ => c • p 2) h20)) j
  have hcancel := congrArg (fun M : Matrix Coord Coord ℂ => T⁻¹ * M) hprod
  simpa only [Matrix.nonsing_inv_mul_cancel_left T _ hT] using hcancel

end ProjectiveAux

theorem OMA.solution : type_of% @OMA.S_mo_282050.main := by
  open OMA.S_mo_282050 ProjectiveAux in
  refine ⟨testPolynomial, test_ne, ?_, ?_⟩
  · by_contra! h
    apply test_ne
    apply MvPolynomial.funext
    intro x
    simpa using h (fun i j => x (i, j))
  · intro p hp
    have ⟨hbr, hc⟩ := evaluated_factors p hp
    have hpne (i : Labels) : p i ≠ 0 := by
      intro hz
      have hrow (j k : Labels) : bracket p i j k = 0 := by
        apply Matrix.det_eq_zero_of_row_eq_zero 0
        intro l
        simpa [rows] using congrFun hz l
      by_cases h0 : i = 0
      · subst i
        exact hbr 0 1 2 (by decide) (by decide) (by decide) (hrow 1 2)
      by_cases h1 : i = 1
      · subst i
        exact hbr 1 0 2 (by decide) (by decide) (by decide) (hrow 0 2)
      exact hbr i 0 1 h0 h1 (by decide) (hrow 0 1)
    refine ⟨hpne, ?_⟩
    rintro g ⟨σ, hs⟩
    let A := (LinearMap.toMatrix' g.toLinearMap).transpose
    have hAv (v : Coord → ℂ) : v ᵥ* A = g.toLinearMap v := by
      dsimp only [A]
      rw [Matrix.vecMul_transpose, LinearMap.toMatrix'_mulVec]
    have hA : A.det ≠ 0 := by
      dsimp only [A]
      rw [Matrix.det_transpose, LinearMap.det_toMatrix']
      exact g.isUnit_det'.ne_zero
    have hmatch (i : Labels) : ∃ c : ℂ, c ≠ 0 ∧ p i ᵥ* A = c • p (σ i) := by
      have hi := hs i
      rw [projectiveAction, Projectivization.map_mk] at hi
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp hi
      refine ⟨c, c.ne_zero, (hAv _).trans ?_⟩
      simpa only [Units.smul_def] using hc.symm
    choose u hu h using hmatch
    have hid : σ = Equiv.refl Labels := by
      apply Equiv.ext
      intro e
      by_contra he
      have hne : e ≠ σ.symm e := by
        intro hh
        apply he
        simpa only [Equiv.apply_symm_apply, Equiv.refl_apply] using congrArg σ hh
      obtain ⟨t, ht, hte, htz⟩ := choose_tuple e (σ.symm e) hne
      have hnot (i : Fin 5) : σ (t i) ≠ t 4 := by
        rw [hte]
        intro hh
        exact htz i ((Equiv.eq_symm_apply σ).2 hh)
      exact hc σ t ht hnot (cross_invariant h hA t)
    subst σ
    have hscalar := scalar_of_fixed h hu hbr
    intro x
    rw [← Projectivization.mk_rep x, projectiveAction, Projectivization.map_mk]
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
    refine ⟨u 0, ?_⟩
    rw [← hAv, hscalar, Matrix.vecMul_smul, Matrix.vecMul_one]

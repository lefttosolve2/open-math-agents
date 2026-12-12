import OMAStatements.S_mo_330161

open OMA.S_mo_330161
open scoped Cardinal BigOperators

namespace OMA.TriangulatedEdgeLengths

private lemma plane_rotation (a b : ℝ) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ -s * a + c * b = 0 := by
  by_cases h : a ^ 2 + b ^ 2 = 0
  · have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact ⟨1, 0, by norm_num, by simp [hb]⟩
  · have hpos : 0 < a ^ 2 + b ^ 2 :=
      lt_of_le_of_ne (add_nonneg (sq_nonneg a) (sq_nonneg b)) (Ne.symm h)
    let d := Real.sqrt (a ^ 2 + b ^ 2)
    have hd : d ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    have hsq : d ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hpos.le
    refine ⟨a / d, b / d, ?_, ?_⟩
    · rw [div_pow, div_pow, ← add_div, ← hsq, div_self (pow_ne_zero _ hd)]
    · field_simp [hd]
      ring

private def rotZ (c s : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![c * u 0 + s * u 1, -s * u 0 + c * u 1, u 2]

private def rotY (c s : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![c * u 0 + s * u 2, u 1, -s * u 0 + c * u 2]

private def rotX (c s : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 0, c * u 1 + s * u 2, -s * u 1 + c * u 2]

private lemma dist_rotZ (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (u v : Fin 3 → ℝ) :
    squaredDistance (rotZ c s u) (rotZ c s v) = squaredDistance u v := by
  simp [squaredDistance, Fin.sum_univ_three, rotZ]
  linear_combination ((u 0 - v 0)^2 + (u 1 - v 1)^2) * h

private lemma dist_rotY (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (u v : Fin 3 → ℝ) :
    squaredDistance (rotY c s u) (rotY c s v) = squaredDistance u v := by
  simp [squaredDistance, Fin.sum_univ_three, rotY]
  linear_combination ((u 0 - v 0)^2 + (u 2 - v 2)^2) * h

private lemma dist_rotX (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (u v : Fin 3 → ℝ) :
    squaredDistance (rotX c s u) (rotX c s v) = squaredDistance u v := by
  simp [squaredDistance, Fin.sum_univ_three, rotX]
  linear_combination ((u 1 - v 1)^2 + (u 2 - v 2)^2) * h

private lemma normalizePlacement {n : ℕ} (p : Vertex n → Fin 3 → ℝ) :
    ∃ x : Parameter n → ℝ, ∀ i j,
      squaredDistance (placement x i) (placement x j) = squaredDistance (p i) (p j) := by
  let t (i : Vertex n) (j : Fin 3) := p i j - p (.inl 0) j
  obtain ⟨a, b, hab, hz⟩ := plane_rotation (t (.inl 1) 0) (t (.inl 1) 1)
  let q (i : Vertex n) := rotZ a b (t i)
  obtain ⟨c, d, hcd, hy⟩ := plane_rotation (q (.inl 1) 0) (q (.inl 1) 2)
  let r (i : Vertex n) := rotY c d (q i)
  obtain ⟨e, f, hef, hx⟩ := plane_rotation (r (.inl 2) 1) (r (.inl 2) 2)
  let w (i : Vertex n) := rotX e f (r i)
  have h₁ : r (.inl 1) 1 = 0 := by simpa [r, q, rotY, rotZ] using hz
  have h₂ : r (.inl 1) 2 = 0 := by simpa [r, rotY] using hy
  let x : Parameter n → ℝ
    | .inl _ => w (.inl 1) 0
    | .inr (.inl i) => w (.inl 2) i.castSucc
    | .inr (.inr (i, j)) => w (.inr i) j
  have hw : ∀ i, placement x i = w i := by
    intro i
    rcases i with i | i
    · funext j
      fin_cases i <;> fin_cases j
      · simp [placement, x, w, r, q, t, rotX, rotY, rotZ]
      · simp [placement, x, w, r, q, t, rotX, rotY, rotZ]
      · simp [placement, x, w, r, q, t, rotX, rotY, rotZ]
      · rfl
      · simp [placement, x, w, rotX, h₁, h₂]
      · simp [placement, x, w, rotX, h₁, h₂]
      · rfl
      · rfl
      · simpa [placement, x, w, rotX] using hx.symm
    · rfl
  refine ⟨x, fun i j => ?_⟩
  rw [hw, hw]
  change squaredDistance (rotX e f (r i)) (rotX e f (r j)) = _
  rw [dist_rotX e f hef]
  change squaredDistance (rotY c d (q i)) (rotY c d (q j)) = _
  rw [dist_rotY c d hcd]
  change squaredDistance (rotZ a b (t i)) (rotZ a b (t j)) = _
  rw [dist_rotZ a b hab]
  unfold squaredDistance
  apply Finset.sum_congr rfl
  intro k _
  dsimp [t]
  ring

private lemma eval_edgePolynomial {R : Type*} [CommRing R] {K : Type*} [CommRing K]
    [Algebra R K] {n : ℕ} {E : Type*} (u v : E → Vertex n)
    (x : Parameter n → K) (i : E) :
    MvPolynomial.aeval x (edgePolynomial (R := R) u v i) =
      squaredDistance (placement x (u i)) (placement x (v i)) := by
  have hp (j : Vertex n) (k : Fin 3) :
      MvPolynomial.aeval x (placement
        (MvPolynomial.X : Parameter n → MvPolynomial (Parameter n) R) j k) =
        placement x j k := by
    rcases j with j | j
    · fin_cases j <;> fin_cases k <;> simp [placement]
    · simp [placement]
  simp only [edgePolynomial, squaredDistance, map_sum, map_pow, map_sub, hp]

private lemma eval_substitute {R : Type*} [CommRing R] {K : Type*} [CommRing K]
    [Algebra R K] {n : ℕ} {E : Type*} (F : E → MvPolynomial (Parameter n) R)
    (P : MvPolynomial E R) (x : Parameter n → K) :
    MvPolynomial.aeval x (MvPolynomial.aeval F P) =
      MvPolynomial.aeval (fun i => MvPolynomial.aeval x (F i)) P := by
  have h : (MvPolynomial.aeval x).comp (MvPolynomial.aeval F) =
      MvPolynomial.aeval (fun i => MvPolynomial.aeval x (F i)) := by
    ext i
    simp
  rw [← AlgHom.comp_apply, h]

private lemma max_independent {n : ℕ} {E : Type} [Fintype E]
    (F : E → MvPolynomial (Parameter n) ℚ) :
    ∃ s : Finset E, s.card ≤ 3 * n + 3 ∧
      AlgebraicIndependent ℚ (fun i : ↥s => F i.val) ∧
      ∀ e ∉ s, ∃ P : MvPolynomial (Option ↥s) ℚ, P ≠ 0 ∧
        MvPolynomial.aeval (withEdge (s := s) F e) P = 0 := by
  classical
  let S : Finset (Finset E) := Finset.univ.filter
    (fun s => AlgebraicIndependent ℚ (fun i : ↥s => F i.val))
  have hS : S.Nonempty := by
    refine ⟨∅, ?_⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    let _ : IsEmpty ↥(∅ : Finset E) := ⟨fun i => Finset.notMem_empty i.val i.property⟩
    rw [algebraicIndependent_iff_injective_aeval, MvPolynomial.aeval_injective_iff_of_isEmpty]
    exact FaithfulSMul.algebraMap_injective ℚ _
  obtain ⟨s, hs, hmax⟩ := S.exists_max_image Finset.card hS
  have hbase : AlgebraicIndependent ℚ (fun i : ↥s => F i.val) :=
    (Finset.mem_filter.mp hs).2
  have hc := hbase.cardinalMk_le_trdeg
  rw [MvPolynomial.trdeg_of_isDomain] at hc
  have hc' : s.card ≤ Fintype.card (Parameter n) := by
    simp only [Cardinal.lift_id, Cardinal.mk_fintype, Fintype.card_coe] at hc
    exact_mod_cast hc
  have hnum : Fintype.card (Parameter n) = 3 * n + 3 := by
    simp
    omega
  refine ⟨s, hnum ▸ hc', hbase, ?_⟩
  intro e he
  let G := withEdge (s := s) F e
  have hdep : ¬ AlgebraicIndependent ℚ G := by
    intro hind
    let j (i : ↥(insert e s)) : Option ↥s :=
      if h : i.val ∈ s then some ⟨i.val, h⟩ else none
    have hj (i : ↥(insert e s)) : withEdge (s := s) id e (j i) = i.val := by
      have hi := Finset.mem_insert.mp i.property
      by_cases h : i.val ∈ s
      · simp [j, h, withEdge]
      · rw [show j i = none by simp only [j, dif_neg h]]
        exact (hi.resolve_right h).symm
    have hinj : Function.Injective j := by
      intro a b hab
      apply Subtype.ext
      rw [← hj a, ← hj b, hab]
    have hcomp : G ∘ j = fun i : ↥(insert e s) => F i.val := by
      funext i
      rw [← hj i]
      cases h : j i <;> simp [G, withEdge, h]
    have hi : AlgebraicIndependent ℚ (fun i : ↥(insert e s) => F i.val) :=
      hcomp ▸ hind.comp j hinj
    have hle := hmax (insert e s) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    rw [Finset.card_insert_of_notMem he] at hle
    omega
  change ¬ Function.Injective (MvPolynomial.aeval G) at hdep
  unfold Function.Injective at hdep
  push Not at hdep
  obtain ⟨P, Q, hPQ, hne⟩ := hdep
  refine ⟨P - Q, sub_ne_zero.mpr hne, ?_⟩
  change MvPolynomial.aeval G (P - Q) = 0
  rw [map_sub, hPQ, sub_self]

private lemma columnExponent_apply {E : Type*} [Fintype E] {D : ℕ}
    (a : Columns E D) (i : E) : columnExponent a i = (a i).val := by
  exact congrFun
    ((Finsupp.equivFunOnFinite : (E →₀ ℕ) ≃ (E → ℕ)).apply_symm_apply
      (fun j => (a j).val)) i

private lemma columnExponent_injective {E : Type*} [Fintype E] {D : ℕ} :
    Function.Injective (columnExponent : Columns E D → E →₀ ℕ) := by
  intro a b h
  funext i
  apply Fin.ext
  simpa only [columnExponent_apply] using congrArg (fun d : E →₀ ℕ => d i) h

private lemma doubled_injective {E : Type*} [Fintype E] {D : ℕ} :
    Function.Injective (fun a : Columns E D => columnExponent a + columnExponent a) := by
  intro a b h
  apply columnExponent_injective
  ext i
  have hi := congrArg (fun d : E →₀ ℕ => d i) h
  simp only [Finsupp.add_apply] at hi
  omega

private lemma coeff_fromColumns {E I : Type*} [Fintype I] (f : I → E →₀ ℕ)
    (hf : Function.Injective f) (c : I → ℚ) (a : I) :
    MvPolynomial.coeff (f a) (polynomialFromColumns f c) = c a := by
  classical
  rw [polynomialFromColumns, MvPolynomial.coeff_sum, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hf.ne hb]
  · simp

private lemma coefficientMatrix_iff {E A : Type*} [Fintype E]
    (F : E → MvPolynomial A ℚ) (D : ℕ) (c : Columns E D → ℚ) :
    Matrix.mulVec (coefficientMatrix F D) c = 0 ↔
      MvPolynomial.aeval F (squaredEquation c) = 0 := by
  classical
  let Fcol (a : Columns E D) := MvPolynomial.aeval F
    (MvPolynomial.monomial (columnExponent a) (1 : ℚ))
  have hcoeff (r : A →₀ ℕ) :
      MvPolynomial.coeff r (MvPolynomial.aeval F (squaredEquation c)) =
        ∑ a, MvPolynomial.coeff r (Fcol a) * c a := by
    rw [squaredEquation, polynomialFromColumns, map_sum, MvPolynomial.coeff_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [show MvPolynomial.monomial (columnExponent a) (c a) =
      MvPolynomial.C (c a) * MvPolynomial.monomial (columnExponent a) (1 : ℚ) by
        rw [MvPolynomial.C_mul_monomial, mul_one]]
    rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul]
    exact mul_comm (c a) (MvPolynomial.coeff r (Fcol a))
  have hrow (r : ↥(coefficientRows F D)) :
      Matrix.mulVec (coefficientMatrix F D) c r =
        MvPolynomial.coeff r.val (MvPolynomial.aeval F (squaredEquation c)) :=
    (hcoeff r.val).symm
  constructor
  · intro h
    apply MvPolynomial.ext
    intro r
    rw [MvPolynomial.coeff_zero]
    by_cases hr : r ∈ coefficientRows F D
    · exact (hrow ⟨r, hr⟩).symm.trans (congrFun h ⟨r, hr⟩)
    · rw [hcoeff]
      apply Finset.sum_eq_zero
      intro a ha
      have hnot : r ∉ (Fcol a).support := fun hs =>
        hr (Finset.mem_biUnion.mpr ⟨a, ha, hs⟩)
      rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]
  · intro h
    funext r
    rw [hrow, h, MvPolynomial.coeff_zero]
    rfl

private lemma eval_lengthEquation {E : Type*} [Fintype E] {D : ℕ}
    (c : Columns E D → ℚ) (l : E → ℝ) :
    MvPolynomial.aeval l (lengthEquation c) =
      MvPolynomial.aeval (fun i => l i ^ 2) (squaredEquation c) := by
  rw [lengthEquation, squaredEquation, polynomialFromColumns, polynomialFromColumns,
    map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hs : (columnExponent a + columnExponent a).support = (columnExponent a).support := by
    ext i
    simp [Finsupp.add_apply]
  simp only [MvPolynomial.aeval_monomial, Finsupp.prod, hs]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [Finsupp.add_apply, ← pow_mul]
  congr 1
  omega

private lemma edgeLength_sq {n : ℕ} {E : Type*} (u v : E → Vertex n)
    (p : Vertex n → Fin 3 → ℝ) (i : E) :
    edgeLength u v p i ^ 2 = squaredDistance (p (u i)) (p (v i)) :=
  Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg (p (u i) j - p (v i) j))

private lemma verify_lengthEquation {n : ℕ} {E : Type*} [Fintype E]
    {D : ℕ} (c : Columns E D → ℚ) (u v : E → Vertex n)
    (h : MvPolynomial.aeval (edgePolynomial (R := ℚ) u v) (squaredEquation c) = 0)
    (p : Vertex n → Fin 3 → ℝ) :
    MvPolynomial.aeval (edgeLength u v p) (lengthEquation c) = 0 := by
  obtain ⟨x, hx⟩ := normalizePlacement p
  have he := congrArg (MvPolynomial.aeval (R := ℚ) x) h
  rw [eval_substitute, map_zero] at he
  rw [eval_lengthEquation]
  simpa only [eval_edgePolynomial, hx, edgeLength_sq] using he

private noncomputable def supportBound {E : Type*} (P : MvPolynomial E ℚ) : ℕ :=
  P.support.sup fun a => a.support.sup a

private lemma column_of_mem_support {E : Type*} [Fintype E]
    (P : MvPolynomial E ℚ) {D : ℕ} (hD : supportBound P ≤ D) {a : E →₀ ℕ}
    (ha : a ∈ P.support) : ∃ i : Columns E D, columnExponent i = a := by
  have hb (e : E) : a e ≤ D := by
    by_cases hm : e ∈ a.support
    · exact (Finset.le_sup (f := a) hm).trans
        ((Finset.le_sup (f := fun b : E →₀ ℕ => b.support.sup b) ha).trans hD)
    · rw [Finsupp.notMem_support_iff.mp hm]
      exact Nat.zero_le _
  let i : Columns E D := fun e => ⟨a e, Nat.lt_succ_of_le (hb e)⟩
  exact ⟨i, Finsupp.ext (columnExponent_apply i)⟩

private lemma squaredEquation_of_coeff {E : Type*} [Fintype E]
    (P : MvPolynomial E ℚ) (D : ℕ) (hD : supportBound P ≤ D) :
    squaredEquation (D := D) (fun i => MvPolynomial.coeff (columnExponent i) P) = P := by
  classical
  apply MvPolynomial.ext
  intro a
  by_cases ha : ∃ i : Columns E D, columnExponent i = a
  · obtain ⟨i, rfl⟩ := ha
    exact coeff_fromColumns _ columnExponent_injective _ i
  · rw [MvPolynomial.notMem_support_iff.mp (fun hm => ha (column_of_mem_support P hD hm))]
    rw [squaredEquation, polynomialFromColumns, MvPolynomial.coeff_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [MvPolynomial.coeff_monomial, if_neg (fun hi => ha ⟨i, hi⟩)]

private lemma exists_pivot_coefficient {J A : Type*}
    (G : Option J → MvPolynomial A ℚ)
    (hind : AlgebraicIndependent ℚ (G ∘ some))
    (P : MvPolynomial (Option J) ℚ) (hP : P ≠ 0) (hzero : MvPolynomial.aeval G P = 0) :
    ∃ a : Option J →₀ ℕ, a none ≠ 0 ∧ MvPolynomial.coeff a P ≠ 0 := by
  classical
  by_contra! h
  have hp (a : Option J →₀ ℕ) (ha : a ∈ P.support) : a none = 0 := by
    by_contra hne
    exact MvPolynomial.mem_support_iff.mp ha (h a hne)
  have hs : Function.Injective (some : J → Option J) := fun _ _ h => Option.some.inj h
  let cut (a : Option J →₀ ℕ) := Finsupp.comapDomain some a hs.injOn
  have hcut (a : Option J →₀ ℕ) (ha : a ∈ P.support) : (cut a).mapDomain some = a := by
    apply Finsupp.ext
    intro i
    cases i with
    | none => rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp), hp a ha]
    | some i => rw [Finsupp.mapDomain_apply hs]; rfl
  let Q := ∑ a ∈ P.support, MvPolynomial.monomial (cut a) (MvPolynomial.coeff a P)
  have hQ : MvPolynomial.rename some Q = P := by
    rw [← MvPolynomial.support_sum_monomial_coeff P]
    unfold Q
    simp only [map_sum, MvPolynomial.rename_monomial]
    apply Finset.sum_congr rfl
    intro a ha
    rw [hcut a ha]
  rw [← hQ, MvPolynomial.aeval_rename] at hzero
  exact hP (by rw [← hQ, hind.eq_zero_of_aeval_eq_zero Q hzero, map_zero])

end OMA.TriangulatedEdgeLengths

open OMA.TriangulatedEdgeLengths

theorem OMA.solution : type_of% @OMA.S_mo_330161.main := by
  classical
  intro n g m t u v hfaces heuler
  refine ⟨?_, ?_, ?_⟩
  · intro P
    let F := edgePolynomial (R := ℝ) u v
    change MvPolynomial.aeval F P = 0 ↔ _
    constructor
    · intro h p
      obtain ⟨x, hx⟩ := normalizePlacement p
      have he := congrArg (MvPolynomial.aeval x) h
      rw [eval_substitute, map_zero] at he
      simpa only [F, eval_edgePolynomial, hx, MvPolynomial.aeval_eq_eval] using he
    · intro h
      apply MvPolynomial.funext
      intro x
      change MvPolynomial.aeval x (MvPolynomial.aeval F P) = MvPolynomial.aeval x 0
      rw [eval_substitute, map_zero]
      simpa only [F, eval_edgePolynomial, MvPolynomial.aeval_eq_eval] using h (placement x)
  · intro E _ a b D c
    let F := edgePolynomial (R := ℚ) a b
    have hk := coefficientMatrix_iff F D c
    refine ⟨hk, fun h hc => ⟨?_, verify_lengthEquation c a b (hk.mp h)⟩⟩
    intro he
    apply hc
    funext i
    have hh := congrArg (MvPolynomial.coeff (columnExponent i + columnExponent i)) he
    rwa [lengthEquation, coeff_fromColumns _ doubled_injective, MvPolynomial.coeff_zero] at hh
  · let F := edgePolynomial (R := ℚ) u v
    obtain ⟨s, hs, hind, hdep⟩ := max_independent F
    have hcount : 6 * g ≤ (Finset.univ \ s).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    let T := Finset.univ \ s
    have hdep' (i : ↥T) := hdep i.val (Finset.mem_sdiff.mp i.property).2
    choose P hP hzero using hdep'
    let D := (Finset.univ : Finset ↥T).sup fun i => supportBound (P i)
    refine ⟨s, hcount, hind, D, ?_⟩
    intro e he
    let i : ↥T := ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, he⟩⟩
    let G := withEdge (s := s) F e
    have hpzero : MvPolynomial.aeval G (P i) = 0 := hzero i
    have hbase : AlgebraicIndependent ℚ (G ∘ some) := hind
    obtain ⟨a, ha, hac⟩ := exists_pivot_coefficient G hbase (P i) (hP i) hpzero
    have hD : supportBound (P i) ≤ D :=
      Finset.le_sup (f := fun j : ↥T => supportBound (P j)) (Finset.mem_univ i)
    let c (j : Columns (Option ↥s) D) := MvPolynomial.coeff (columnExponent j) (P i)
    have hc : squaredEquation c = P i := squaredEquation_of_coeff (P i) D hD
    obtain ⟨j, hj⟩ := column_of_mem_support (P i) hD (MvPolynomial.mem_support_iff.mpr hac)
    have hjc : MvPolynomial.coeff (a + a) (lengthEquation c) ≠ 0 := by
      simpa only [lengthEquation, ← hj, coeff_fromColumns _ doubled_injective, c] using hac
    have hkernel := (coefficientMatrix_iff G D c).mpr (by rw [hc]; exact hpzero)
    have hnonzero : lengthEquation c ≠ 0 := fun h =>
      hjc (by rw [h, MvPolynomial.coeff_zero])
    refine ⟨c, hkernel, hnonzero, ⟨a + a, ?_, hjc⟩, ?_⟩
    · simp only [Finsupp.add_apply]
      omega
    · intro p
      let u' := withEdge (s := s) u e
      let v' := withEdge (s := s) v e
      have hF : edgePolynomial (R := ℚ) u' v' = G := by
        funext k
        cases k <;> rfl
      have hL : edgeLength u' v' p = withEdge (edgeLength u v p) e := by
        funext k
        cases k <;> rfl
      rw [← hL]
      apply verify_lengthEquation c u' v'
      rw [hF, hc]
      exact hpzero

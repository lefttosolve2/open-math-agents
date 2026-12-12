import OMAStatements.S_mo_293431

open MvPowerSeries Finsupp
open MvPowerSeries.WithPiTopology
open scoped MvPowerSeries.WithPiTopology

namespace OMA.S_mo_293431

noncomputable section

private def substOf {V W : Type} [Finite V] (a : V → PS W)
    (h : ∀ i, constantCoeff (a i) = 0) : PS V →ₐ[ℚ] PS W :=
  substAlgHom (hasSubst_of_constantCoeff_zero h)

private theorem substOf_X {V W : Type} [Finite V] (a : V → PS W) (h) (i : V) :
    substOf a h (X i) = a i := substAlgHom_X _ _

private theorem substOf_comp {U V W : Type} [Finite U] [Finite V]
    (a : U → PS V) (b : V → PS W) (ha) (hb) :
    (substOf b hb).comp (substOf a ha) =
      substOf (fun i => substOf b hb (a i))
        (fun i => by
          simpa only [substOf, substAlgHom_apply] using
            constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hb) hb (ha i)) := by
  unfold substOf
  exact substAlgHom_comp_substAlgHom _ _

private theorem rename_subst {V W : Type} [Finite V] (e : V ↪ W) :
    rename (R := ℚ) e = substOf (fun i => X (e i)) (fun _ => constantCoeff_X _) := by
  ext1 p
  simp only [substOf, substAlgHom_apply]
  change rename e p = subst (X ∘ e) p
  exact rename_eq_subst (f := e) p

private theorem kill_subst {V W : Type} [Finite W] (e : V ↪ W) :
    ∃ h : ∀ i, constantCoeff (killCompl (R := ℚ) e (X i)) = 0,
      killCompl e = substOf (fun i => killCompl e (X i)) h := by
  have h : ∀ i, constantCoeff (killCompl (R := ℚ) e (X i)) = 0 := by
    intro i
    change coeff 0 (killCompl e (X i)) = 0
    rw [coeff_killCompl, embDomain_zero]
    simp
  refine ⟨h, ?_⟩
  let : UniformSpace ℚ := ⊥
  let : DiscreteUniformity ℚ := ⟨rfl⟩
  have hc : Continuous (killCompl (R := ℚ) e) := by
    apply continuous_pi
    intro i
    exact continuous_coeff ℚ (embDomain e i)
  ext1 p
  rw [substOf, ← DFunLike.congr_fun (aeval_unique hc) p]
  exact congrFun (substAlgHom_eq_aeval _) p |>.symm

private theorem subst_comp_eq {U V W Z : Type} [Finite U] [Finite V] [Finite W]
    (a : U → PS V) (b : V → PS Z) (c : U → PS W) (d : W → PS Z)
    (ha) (hb) (hc) (hd) (h : ∀ i, substOf b hb (a i) = substOf d hd (c i)) :
    (substOf b hb).comp (substOf a ha) = (substOf d hd).comp (substOf c hc) := by
  rw [substOf_comp, substOf_comp]
  ext1 p
  simp only [substOf, substAlgHom_apply]
  apply congrArg (fun a => subst (R := ℚ) a p)
  funext i
  simpa only [substOf, substAlgHom_apply] using h i

private theorem dvd_X_iff_kill {V W : Type} (e : V ↪ W) (s : W)
    (he : ∀ i, i ∈ Set.range e ↔ i ≠ s) (p : PS W) :
    X s ∣ p ↔ killCompl (R := ℚ) e p = 0 := by
  classical
  rw [X_dvd_iff]
  constructor
  · intro h
    ext d
    rw [coeff_killCompl, map_zero]
    apply h
    exact embDomain_of_notMem_range _ _ _ (by simp [he])
  · intro h d hd
    have hr : d ∈ Set.range (embDomain e) := by
      rw [mem_range_embDomain_iff]
      intro i hi
      rw [he]
      rintro rfl
      exact (Finsupp.mem_support_iff.mp hi) hd
    obtain ⟨d, rfl⟩ := hr
    simpa [coeff_killCompl] using congrArg (coeff d) h

private theorem range_some {V : Type} (i : Option V) :
    i ∈ Set.range (someEmb V) ↔ i ≠ none := by
  cases i with
  | none => simp [someEmb, Set.mem_range]
  | some i => exact ⟨fun _ => by simp, fun _ => ⟨i, rfl⟩⟩

private theorem variable_ne_zero {V : Type} (i : V) : (X i : PS V) ≠ 0 := by
  intro h
  have h₁ := congrArg (coeff (single i 1)) h
  simp at h₁

private theorem prime_of_kill {V W : Type} (e : V ↪ W) (s : W)
    (he : ∀ i, i ∈ Set.range e ↔ i ≠ s) : Prime (X s : PS W) := by
  refine ⟨by exact variable_ne_zero s, ?_, ?_⟩
  · intro hu
    have h := hu.map (killCompl (R := ℚ) e).toMonoidHom
    have hz : killCompl (R := ℚ) e (X s) = 0 :=
      killCompl_X_eq_zero (by simp [he])
    change IsUnit (killCompl (R := ℚ) e (X s)) at h
    rw [hz] at h
    exact not_isUnit_zero h
  · intro a b
    simp only [dvd_X_iff_kill e s he, map_mul, mul_eq_zero, imp_self]

private def headChange {V : Type} [Finite V] (p : PS (Option V))
    (hp : constantCoeff p = 0) : PS (Option V) →ₐ[ℚ] PS (Option V) :=
  substOf (fun i => i.elim p (fun j => X (some j))) (fun i => by cases i <;> simp [hp])

@[simp] private theorem headChange_none {V : Type} [Finite V] (p : PS (Option V)) (hp) :
    headChange p hp (X none) = p := by simp [headChange, substOf_X]

@[simp] private theorem headChange_some {V : Type} [Finite V] (p : PS (Option V)) (hp) (i : V) :
    headChange p hp (X (some i)) = X (some i) := by simp [headChange, substOf_X]

private theorem headChange_kill {V : Type} [Finite V] (p : PS (Option V)) (hp)
    (h : X none ∣ p) (u : PS (Option V)) :
    killCompl (someEmb V) (headChange p hp u) = killCompl (someEmb V) u := by
  have hz := (dvd_X_iff_kill _ _ range_some _).mp h
  have ⟨hK, eK⟩ := kill_subst (someEmb V)
  have hcomp : (killCompl (R := ℚ) (someEmb V)).comp (headChange p hp) =
      killCompl (someEmb V) := by
    rw [eK]
    unfold headChange
    rw [substOf_comp]
    ext1 v
    simp only [substOf, substAlgHom_apply]
    congr 1
    funext i
    have hsub (a : PS (Option V)) :
        subst (fun i => killCompl (R := ℚ) (someEmb V) (X i)) a =
          killCompl (someEmb V) a := by
      simpa only [substOf, substAlgHom_apply] using (DFunLike.congr_fun eK a).symm
    rw [hsub]
    cases i with
    | none =>
      change killCompl (someEmb V) p = killCompl (someEmb V) (X none)
      rw [hz, killCompl_X_eq_zero (by exact mt (range_some none).mp (by simp))]
    | some i => rfl
  exact DFunLike.congr_fun hcomp u

private theorem headChange_inj {V : Type} [Finite V] (p : PS (Option V)) (hp)
    (h : X none ∣ p) (hnz : p ≠ 0) : Function.Injective (headChange p hp) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  have hd : ∀ n : ℕ, (X none : PS (Option V)) ^ n ∣ u := by
    intro n
    induction n generalizing u with
    | zero => simp
    | succ n ih =>
      have hx : X none ∣ u := (dvd_X_iff_kill _ _ range_some _).mpr (by
        rw [← headChange_kill p hp h, hu, map_zero])
      obtain ⟨v, rfl⟩ := hx
      rw [map_mul, headChange_none, mul_eq_zero, or_iff_right hnz] at hu
      simpa [pow_succ, mul_comm] using mul_dvd_mul_left (X none) (ih v hu)
  ext d
  simpa using X_pow_dvd_iff.mp (hd (d none + 1)) d (Nat.lt_succ_self _)

private theorem headChange_reflect {V : Type} [Finite V] (c : PS (Option V))
    (hc : ¬ (X none : PS (Option V)) ∣ c) (n : ℕ) (u : PS (Option V)) :
    (X none : PS (Option V)) ^ n ∣ headChange (X none * c) (by simp) u →
      (X none : PS (Option V)) ^ n ∣ u := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    let p : PS (Option V) := X none
    let H := headChange (p * c) (by simp [p])
    change p ^ (n + 1) ∣ H u → p ^ (n + 1) ∣ u
    intro h
    have hp : Prime p := prime_of_kill (someEmb V) none range_some
    have hk : p ∣ p * c := dvd_mul_right _ _
    have hx : p ∣ u := (dvd_X_iff_kill _ _ range_some _).mpr (by
      rw [← headChange_kill (p * c) (by simp [p]) hk]
      exact (dvd_X_iff_kill _ _ range_some _).mp
        ((dvd_pow_self p (Nat.succ_ne_zero n)).trans h))
    obtain ⟨v, rfl⟩ := hx
    rw [map_mul, show H p = p * c from headChange_none _ _, mul_assoc, pow_succ'] at h
    have h' : p ^ n ∣ c * H v := (mul_dvd_mul_iff_left hp.ne_zero).mp h
    have removeFactor (k : ℕ) (w : PS (Option V)) :
        p ^ k ∣ c * w → p ^ k ∣ w := by
      induction k generalizing w with
      | zero => simp
      | succ k ih =>
        intro h
        have hw : p ∣ w :=
          (hp.dvd_or_dvd ((dvd_pow_self p (Nat.succ_ne_zero k)).trans h)).resolve_left hc
        obtain ⟨w', rfl⟩ := hw
        rw [show c * (p * w') = p * (c * w') by ring, pow_succ'] at h
        rw [pow_succ']
        exact mul_dvd_mul_left p (ih w' ((mul_dvd_mul_iff_left hp.ne_zero).mp h))
    have h'' : p ^ n ∣ H v := removeFactor n (H v) h'

    simpa [pow_succ, mul_comm] using mul_dvd_mul_left p (ih v h'')

private def eraseSecond {V : Type} : Option V ↪ Option (Option V) :=
  ⟨fun i => i.map some, by
    intro a b h
    cases a <;> cases b <;> simp_all⟩

private theorem range_eraseSecond {V : Type} (i : Option (Option V)) :
    i ∈ Set.range (eraseSecond : Option V ↪ _) ↔ i ≠ some none := by
  rcases i with _ | (_ | i)
  · exact ⟨fun _ => by simp, fun _ => ⟨none, rfl⟩⟩
  · constructor
    · rintro ⟨(_ | i), hi⟩ <;> cases hi
    · simp
  · exact ⟨fun _ => by simp, fun _ => ⟨some i, rfl⟩⟩

/-- On the coefficient ring, elimination substitutes t(t-y) for x. -/
private abbrev phi (k : ℕ) : PS (Coeff k) →ₐ[ℚ] PS (Coeff k) :=
  headChange (x * (x - y)) (by simp)

private abbrev squareHead {V : Type} [Finite V] : PS (Option V) →ₐ[ℚ] PS (Option V) :=
  headChange (X none ^ 2) (by simp)

private theorem squareHead_inj {V : Type} [Finite V] :
    Function.Injective (squareHead : PS (Option V) →ₐ[ℚ] PS (Option V)) :=
  headChange_inj _ _ (dvd_pow_self _ (by decide)) (pow_ne_zero _ (variable_ne_zero _))

private theorem phi_inj (k : ℕ) : Function.Injective (phi k) :=
  headChange_inj _ _ (dvd_mul_right _ _) (mul_ne_zero (variable_ne_zero _) (sub_ne_zero.mpr
    (fun h => by have := X_inj.mp h; contradiction)))

private theorem phi_reflect_head (k n : ℕ) (u : PS (Coeff k)) :
    (x : PS (Coeff k)) ^ n ∣ phi k u → x ^ n ∣ u := by
  apply headChange_reflect
  rw [dvd_X_iff_kill (someEmb (Option (Fin k))) none range_some, map_sub]
  have hx : killCompl (R := ℚ) (someEmb (Option (Fin k))) (X none) = 0 :=
    killCompl_X_eq_zero (by exact mt (range_some none).mp (by simp))
  rw [hx, show killCompl (R := ℚ) (someEmb (Option (Fin k))) y =
    X (none : Option (Fin k)) from killCompl_X (e := someEmb (Option (Fin k))) none, zero_sub]
  exact neg_ne_zero.mpr (variable_ne_zero _)

private theorem phi_reflect_second (k : ℕ) (u : PS (Coeff k)) :
    (y : PS (Coeff k)) ∣ phi k u → y ∣ u := by
  let e : Option (Fin k) ↪ Coeff k := eraseSecond
  have he : ∀ i, i ∈ Set.range e ↔ i ≠ some none := range_eraseSecond
  let K := killCompl (R := ℚ) e
  have hKx : K x = X none := killCompl_X (e := e) none
  have hKy : K y = 0 := killCompl_X_eq_zero (by simp [he])
  have hKz (z : Fin k) : K (X (some (some z))) = X (some z) := killCompl_X (e := e) (some z)
  have hcomp : K.comp (phi k) = squareHead.comp K := by
    obtain ⟨hK, eK⟩ := kill_subst e
    dsimp only [K]
    rw [eK]
    unfold phi squareHead headChange
    apply subst_comp_eq
    intro i
    rw [← eK]
    rcases i with _ | (_ | i)
    · change K (x * (x - y)) = squareHead (K x)
      rw [map_mul, map_sub, hKx, hKy, sub_zero, headChange_none, pow_two]
    · change K y = squareHead (K y)
      rw [hKy, map_zero]
    · change K (X (some (some i))) = squareHead (K (X (some (some i))))
      rw [hKz, headChange_some]
  intro h
  have hzero : K (phi k u) = 0 := (dvd_X_iff_kill e _ he _).mp h
  apply (dvd_X_iff_kill e _ he _).mpr
  apply squareHead_inj
  rw [map_zero]
  exact (DFunLike.congr_fun hcomp u) ▸ hzero

@[simp] private theorem someEmb_apply {V : Type} (v : V) : someEmb V v = some v := rfl

private def sectionEmb (k : ℕ) : Coeff k ↪ Ambient k := eraseSecond

@[simp] private theorem section_x (k : ℕ) :
    rename (R := ℚ) (sectionEmb k) x = t := rename_X _ _

@[simp] private theorem section_y (k : ℕ) :
    rename (R := ℚ) (sectionEmb k) y = includeCoeff k y := by
  rw [includeCoeff, rename_X, rename_X]
  rfl

private def eliminate (k : ℕ) : PS (Ambient k) →ₐ[ℚ] PS (Coeff k) :=
  substOf (fun i => i.elim (X none) (fun j => j.elim (x * (x - y)) (fun v => X (some v))))
    (fun i => by rcases i with _ | (_ | i) <;> simp)

@[simp] private theorem eliminate_t (k : ℕ) : eliminate k t = x := by
  simp [eliminate, substOf_X]

@[simp] private theorem eliminate_coeffVar (k : ℕ) (i : Coeff k) :
    eliminate k (includeCoeff k (X i)) = phi k (X i) := by
  rw [includeCoeff, rename_X, someEmb_apply]
  cases i <;> simp [eliminate, substOf_X]

private theorem eliminate_includeCoeff (k : ℕ) :
    (eliminate k).comp (includeCoeff k) = phi k := by
  unfold includeCoeff
  rw [rename_subst]
  unfold eliminate
  rw [substOf_comp]
  unfold phi headChange
  ext1 u
  simp only [substOf, substAlgHom_apply]
  congr 1
  funext i
  rw [someEmb_apply, subst_X (hasSubst_of_constantCoeff_zero _)]
  · cases i <;> rfl
  · intro j
    rcases j with _ | (_ | j) <;> simp

private def eliminateSpecial : PS (Option Unit) →ₐ[ℚ] PS (Option Empty) :=
  substOf (fun i => i.elim (X none) (fun _ => X none ^ 2))
    (fun i => by cases i <;> simp)

private theorem eliminateSpecial_coeff :
    (eliminateSpecial.comp (rename (R := ℚ) (someEmb Unit))) =
      (squareHead (V := Empty)).comp (rename (R := ℚ) (⟨fun _ => none,
        fun _ _ _ => Subsingleton.elim _ _⟩ : Unit ↪ Option Empty)) := by
  rw [rename_subst, rename_subst]
  unfold eliminateSpecial squareHead headChange
  apply subst_comp_eq
  intro i
  rw [substOf_X, substOf_X, someEmb_apply]
  rfl

private theorem gSeries_eq : gSeries = (X none : PS (Option Unit)) ^ 2 - X (some ()) := by
  simp [gSeries, g]

private theorem fSeries_eq (k : ℕ) :
    fSeries k = t ^ 2 - includeCoeff k y * t - includeCoeff k x := by
  simp [fSeries, f]

private theorem eliminate_fSeries (k : ℕ) : eliminate k (fSeries k) = 0 := by
  rw [fSeries_eq]
  simp
  ring

private theorem eliminateSpecial_gSeries : eliminateSpecial gSeries = 0 := by
  rw [gSeries_eq]
  simp [eliminateSpecial, substOf_X]

private theorem coeff_injects {U V W : Type}
    (j : PS U →ₐ[ℚ] PS V) (e : PS V →ₐ[ℚ] PS W) (F : PS V)
    (hF : e F = 0) (hj : Function.Injective (e.comp j)) :
    Function.Injective ((Ideal.Quotient.mk (Ideal.span {F})).comp j.toRingHom) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  have ha' : j a ∈ Ideal.span {F} := Ideal.Quotient.eq_zero_iff_mem.mp ha
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp ha'
  apply hj
  simp [hb, hF]

private theorem specialize_x (k : ℕ) : specializeCoeff k x = X () :=
  killCompl_X (e := keepX k) ()

private theorem specialize_y (k : ℕ) : specializeCoeff k y = 0 :=
  killCompl_X_eq_zero (by simp [Set.mem_range, keepX])

private theorem specialize_t (k : ℕ) : specialize k t = X none :=
  killCompl_X (e := keepTX k) none

private theorem specialize_include_x (k : ℕ) : specialize k (includeCoeff k x) = X (some ()) := by
  rw [includeCoeff, rename_X]
  exact killCompl_X (e := keepTX k) (some ())

private theorem specialize_include_y (k : ℕ) : specialize k (includeCoeff k y) = 0 := by
  rw [includeCoeff, rename_X]
  exact killCompl_X_eq_zero (by
    rintro ⟨i, hi⟩
    cases i <;> cases hi)

private theorem specialize_fSeries (k : ℕ) : specialize k (fSeries k) = gSeries := by
  simp [fSeries_eq, gSeries_eq, specialize_t, specialize_include_x, specialize_include_y]

private theorem polynomial_simplifications (k : ℕ) :
    g.Monic ∧ g.natDegree = 2 ∧ g.coeff 0 = -X () ∧ g.coeff 1 = 0 ∧
    (f k).Monic ∧ (f k).natDegree = 2 ∧ (f k).map (specializeCoeff k).toRingHom = g := by
  have hd : (Polynomial.C (y : PS (Coeff k)) * Polynomial.X).degree < 2 := by
    exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _) (by decide)
  have hF : (f k).Monic := by
    unfold f
    rw [sub_sub]
    exact Polynomial.monic_X_pow_sub (lt_of_le_of_lt
      (Polynomial.degree_add_le _ _) (max_lt hd (lt_of_le_of_lt Polynomial.degree_C_le (by decide))))
  refine ⟨Polynomial.monic_X_pow_sub_C _ (by decide), Polynomial.natDegree_X_pow_sub_C,
    ?_, ?_, hF, ?_, ?_⟩
  · simp [g, Polynomial.coeff_X_pow]
  · simp [g, Polynomial.coeff_X_pow]
  · apply le_antisymm
    · unfold f
      exact (Polynomial.natDegree_sub_le _ _).trans
        (max_le ((Polynomial.natDegree_sub_le _ _).trans
          (max_le (by simp) ((Polynomial.natDegree_mul_le).trans (by simp))))
          (by simp))
    · apply Polynomial.le_natDegree_of_ne_zero
      simp [f, Polynomial.coeff_X_pow, Polynomial.coeff_mul_X]
  · simp [f, g, specialize_y, specialize_x]

private theorem polynomial_irreducibles (k : ℕ) : Irreducible g ∧ Irreducible (f k) := by
  obtain ⟨hg, hdg, hg0, hg1, hf, hdf, hfg⟩ := polynomial_simplifications k
  have hgirr : Irreducible g := by
    by_contra hn
    obtain ⟨a, b, h0, h1⟩ := (hg.not_irreducible_iff_exists_add_mul_eq_coeff hdg).mp hn
    rw [hg0] at h0
    rw [hg1, eq_comm, add_eq_zero_iff_eq_neg] at h1
    subst a
    rw [neg_mul, neg_inj] at h0
    let e : Empty ↪ Unit := ⟨Empty.elim, fun i _ _ => i.elim⟩
    have hp : Prime (X () : PS Unit) := prime_of_kill e () (by
      intro i
      cases i
      simp [Set.mem_range])
    have hpa : (X () : PS Unit) ∣ b := by
      have : (X () : PS Unit) ∣ b * b := h0 ▸ dvd_refl _
      exact (hp.dvd_or_dvd this).elim id id
    have ht : (X () : PS Unit) ^ 2 ∣ X () := by
      simpa only [pow_two, ← h0] using mul_dvd_mul hpa hpa
    have := X_pow_dvd_iff.mp ht (single () 1) (by simp)
    simp at this
  refine ⟨hgirr, ?_⟩
  by_contra hn
  obtain ⟨a, b, h0, h1⟩ := (hf.not_irreducible_iff_exists_add_mul_eq_coeff hdf).mp hn
  apply ((hg.not_irreducible_iff_exists_add_mul_eq_coeff hdg).mpr ?_) hgirr
  refine ⟨specializeCoeff k a, specializeCoeff k b, ?_, ?_⟩
  · rw [← hfg, Polynomial.coeff_map, h0, map_mul]
    rfl
  · rw [← hfg, Polynomial.coeff_map, h1, map_add]
    rfl

/-- These exponents select the coefficients of the homogeneous generators. -/
private def exponent (k a b n : ℕ) (i : Fin (n + 1)) : Coeff k →₀ ℕ :=
  single none (a + i) + single (some none) (b + (n - i))

private def generator (k a b n : ℕ) (i : Fin (n + 1)) : PS (Coeff k) :=
  x ^ (a + i.val) * y ^ (b + (n - i.val))

private theorem generator_eq_monomial (k a b n : ℕ) (i : Fin (n + 1)) :
    generator k a b n i = monomial (exponent k a b n i) 1 := by
  simp [generator, exponent, X_pow_eq, monomial_mul_monomial]

private def familyIdeal (k a b n : ℕ) : Ideal (PS (Coeff k)) :=
  Ideal.span (Set.range (generator k a b n))

private theorem mixed_mem (k a b n : ℕ) :
    x ^ a * y ^ b * (x - y) ^ n ∈ familyIdeal k a b n := by
  induction n generalizing a b with
  | zero =>
    simpa [generator, familyIdeal] using
      (Ideal.subset_span (s := Set.range (generator k a b 0)) ⟨0, rfl⟩ :
        generator k a b 0 0 ∈ familyIdeal k a b 0)
  | succ n ih =>
    have h₁ : familyIdeal k (a + 1) b n ≤ familyIdeal k a b (n + 1) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      apply Ideal.subset_span
      refine ⟨i.succ, ?_⟩
      unfold generator
      simp only [Fin.val_succ]
      congr 2 <;> omega
    have h₂ : familyIdeal k a (b + 1) n ≤ familyIdeal k a b (n + 1) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      apply Ideal.subset_span
      refine ⟨i.castSucc, ?_⟩
      unfold generator
      simp only [Fin.val_castSucc]
      have hi := i.isLt
      congr 2
      omega
    have he : (x : PS (Coeff k)) ^ a * y ^ b * (x - y) ^ (n + 1) =
        x ^ (a + 1) * y ^ b * (x - y) ^ n - x ^ a * y ^ (b + 1) * (x - y) ^ n := by
      simp only [pow_succ _ n, pow_succ _ a, pow_succ _ b]
      ring
    rw [he]
    exact Ideal.sub_mem _ (h₁ (ih (a + 1) b)) (h₂ (ih a (b + 1)))

private theorem exponents_le (k a b n : ℕ) (i j : Fin (n + 1)) :
    exponent k a b n i ≤ exponent k a b n j ↔ i = j := by
  constructor
  · intro h
    have h₁ := h none
    have h₂ := h (some none)
    simp [exponent] at h₁ h₂
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    omega
  · rintro rfl
    exact le_rfl

private def coords (k a b n : ℕ) (u : PS (Coeff k)) : Fin (n + 1) → ℚ :=
  fun i => coeff (exponent k a b n i) u

private theorem coords_zero (k a b n : ℕ) : coords k a b n 0 = 0 := by
  funext i
  simp [coords]

private theorem coords_add (k a b n : ℕ) (u v : PS (Coeff k)) :
    coords k a b n (u + v) = coords k a b n u + coords k a b n v := by
  funext i
  simp [coords]

private theorem coords_smul (k a b n : ℕ) (u : PS (Coeff k))
    (hu : u ∈ familyIdeal k a b n) (r : PS (Coeff k)) :
    coords k a b n (r * u) = constantCoeff r • coords k a b n u := by
  classical
  revert r
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i, rfl⟩ := hu
    intro r
    funext j
    rw [mul_comm r, generator_eq_monomial]
    simp only [coords, coeff_monomial_mul, exponents_le, Pi.smul_apply, coeff_monomial]
    by_cases h : i = j
    · subst j
      simp [coeff_zero_eq_constantCoeff_apply]
    · have hn : exponent k a b n j ≠ exponent k a b n i := fun h' =>
        h ((exponents_le k a b n j i).mp h'.le).symm
      simp [h, hn]
  | zero =>
    intro r
    rw [mul_zero, coords_zero, smul_zero]
  | add u v _ _ hu hv =>
    intro r
    rw [mul_add, coords_add, coords_add, hu r, hv r, smul_add]
  | smul c u _ hu =>
    intro r
    have h1 := hu (r * c)
    have h2 := hu c
    rw [smul_eq_mul, ← mul_assoc, h1, h2, map_mul, mul_smul]

/-- The chosen coefficients send any generating set onto a spanning family of vectors. -/
private theorem family_card (k a b n : ℕ) (S : Finset (PS (Coeff k)))
    (hS : Ideal.span (S : Set (PS (Coeff k))) = familyIdeal k a b n) :
    n + 1 ≤ S.card := by
  classical
  let v : S → (Fin (n + 1) → ℚ) := fun s => coords k a b n s.val
  let M := Submodule.span ℚ (Set.range v)
  have hM (u : PS (Coeff k)) (hu : u ∈ familyIdeal k a b n) : coords k a b n u ∈ M := by
    rw [← hS] at hu
    induction hu using Submodule.span_induction with
    | mem u hu => exact Submodule.subset_span ⟨⟨u, hu⟩, rfl⟩
    | zero =>
      have h0 : coords k a b n 0 = 0 := by ext i; simp [coords]
      rw [h0]
      exact M.zero_mem
    | add u v _ _ hu hv =>
      have ha : coords k a b n (u + v) = coords k a b n u + coords k a b n v := by
        ext i
        simp [coords]
      rw [ha]
      exact M.add_mem hu hv
    | smul r u hu hu' =>
      rw [smul_eq_mul, coords_smul k a b n u (hS ▸ hu)]
      exact M.smul_mem _ hu'
  have htop : M = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun ℚ (Fin (n + 1))).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have he : coords k a b n (generator k a b n i) = Pi.basisFun ℚ (Fin (n + 1)) i := by
      funext j
      rw [generator_eq_monomial]
      simp only [coords, coeff_monomial, Pi.basisFun_apply, Pi.single_apply]
      by_cases h : i = j
      · subst j
        simp
      · have hn : exponent k a b n j ≠ exponent k a b n i := fun h' =>
          h ((exponents_le k a b n j i).mp h'.le).symm
        simp [Ne.symm h, hn]
    rw [← he]
    exact hM _ (Ideal.subset_span ⟨i, rfl⟩)
  have h := finrank_le_of_span_eq_top htop
  simpa [Module.finrank_pi] using h

private def liftIdeal (k n : ℕ) : Ideal (PS (Ambient k)) :=
  Ideal.span {fSeries k} ⊔ (familyIdeal k n 1 n).map (rename (sectionEmb k)).toRingHom

private theorem f_mem (k n : ℕ) : fSeries k ∈ liftIdeal k n :=
  (show Ideal.span {fSeries k} ≤ liftIdeal k n from le_sup_left) (Ideal.subset_span (by simp))

private theorem eliminate_image (k n : ℕ) :
    (liftIdeal k n).map (eliminate k).toRingHom = familyIdeal k n 1 n := by
  rw [liftIdeal, Ideal.map_sup, Ideal.map_span, Set.image_singleton,
    show (eliminate k).toRingHom (fSeries k) = 0 from eliminate_fSeries k, Ideal.span_singleton_zero, bot_sup_eq, familyIdeal, Ideal.map_span,
    Ideal.map_span]
  congr 1
  rw [Set.image_image, ← Set.range_comp]
  congr 1
  funext i
  change eliminate k (rename (sectionEmb k) (generator k n 1 n i)) = generator k n 1 n i
  simp only [generator, map_mul, map_pow, section_x, section_y, eliminate_t,
    eliminate_coeffVar, headChange_some]

private theorem example_specializes (k n : ℕ) :
    (liftIdeal k n).map (specialize k).toRingHom = Ideal.span {gSeries} := by
  rw [liftIdeal, Ideal.map_sup, Ideal.map_span, Set.image_singleton,
    show (specialize k).toRingHom (fSeries k) = gSeries from specialize_fSeries k, familyIdeal, Ideal.map_span, Ideal.map_span]
  apply sup_eq_left.mpr
  apply Ideal.span_le.mpr
  rintro _ ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩
  change specialize k (rename (sectionEmb k) (generator k n 1 n i)) ∈ Ideal.span {gSeries}
  simp only [generator, map_mul, map_pow, section_y, specialize_include_y,
    zero_pow (by omega : 1 + (n - i.val) ≠ 0), mul_zero, Ideal.zero_mem]

private theorem example_contracts (k n : ℕ) :
    (liftIdeal k n).comap (includeCoeff k).toRingHom = Ideal.span {y * x ^ n} := by
  apply le_antisymm
  · intro u hu
    have hmem : phi k u ∈ familyIdeal k n 1 n := by
      rw [← eliminate_image]
      exact (DFunLike.congr_fun (eliminate_includeCoeff k).symm u) ▸
        Ideal.mem_map_of_mem (eliminate k).toRingHom hu
    have hX : (x : PS (Coeff k)) ^ n ∣ phi k u := by
      apply Ideal.mem_span_singleton.mp
      apply Ideal.span_le.mpr _ hmem
      rintro _ ⟨i, rfl⟩
      apply Ideal.mem_span_singleton.mpr
      exact (pow_dvd_pow x (by omega : n ≤ n + i.val)).trans (dvd_mul_right _ _)
    have hY : (y : PS (Coeff k)) ∣ phi k u := by
      apply Ideal.mem_span_singleton.mp
      apply Ideal.span_le.mpr _ hmem
      rintro _ ⟨i, rfl⟩
      apply Ideal.mem_span_singleton.mpr
      exact (dvd_pow_self y (by omega : 1 + (n - i.val) ≠ 0)).trans (dvd_mul_left _ _)
    obtain ⟨v, rfl⟩ := phi_reflect_head k n u hX
    have hy := phi_reflect_second k _ hY
    let e : Option (Fin k) ↪ Coeff k := eraseSecond
    have he : ∀ i, i ∈ Set.range e ↔ i ≠ some none := range_eraseSecond
    have hky := (dvd_X_iff_kill e _ he _).mp hy
    have hkx : killCompl (R := ℚ) e x = X none := killCompl_X (e := e) none
    rw [map_mul, map_pow, hkx, mul_eq_zero] at hky
    obtain ⟨w, rfl⟩ := (dvd_X_iff_kill e _ he _).mpr
      (hky.resolve_left (pow_ne_zero _ (variable_ne_zero _)))
    exact Ideal.mem_span_singleton.mpr ⟨w, by ring⟩
  · apply Ideal.span_le.mpr
    rintro _ (rfl : _ = _)
    let J := liftIdeal k n
    let q := Ideal.Quotient.mk J
    change includeCoeff k (y * x ^ n) ∈ J
    have hq : q (fSeries k) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (f_mem k n)
    rw [fSeries_eq, map_sub, map_sub, map_pow, map_mul, sub_eq_zero] at hq
    have hrel : q (includeCoeff k x) = q t * (q t - q (includeCoeff k y)) := by
      rw [← hq]
      ring
    let L := rename (R := ℚ) (sectionEmb k)
    have hx : L x = t := section_x k
    have hy : L y = includeCoeff k y := section_y k
    have hv : L (x ^ n * y ^ 1 * (x - y) ^ n) ∈ J :=
      (show (familyIdeal k n 1 n).map L.toRingHom ≤ J from le_sup_right)
        (Ideal.mem_map_of_mem L.toRingHom (mixed_mem k n 1 n))
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hv' : q (L (x ^ n * y ^ 1 * (x - y) ^ n)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hv
    change q (includeCoeff k (y * x ^ n)) = 0
    simp only [map_mul, map_pow, hrel, mul_pow]
    simp only [map_mul, map_pow, pow_one, map_sub, hx, hy] at hv'
    simpa only [mul_assoc, mul_left_comm] using hv'

end

end OMA.S_mo_293431

open OMA.S_mo_293431

theorem OMA.solution : type_of% @OMA.S_mo_293431.main := by
  classical
  have h := polynomial_simplifications 0
  refine ⟨h.1, (polynomial_irreducibles 0).1,
    coeff_injects _ _ _ eliminateSpecial_gSeries ?_, ?_⟩
  · rw [eliminateSpecial_coeff]
    exact squareHead_inj.comp (rename_injective _)
  · intro k
    obtain ⟨_, _, _, _, hf, _, hfg⟩ := polynomial_simplifications k
    refine ⟨hf, (polynomial_irreducibles k).2, hfg,
      coeff_injects _ _ _ (eliminate_fSeries k) (by
        rw [eliminate_includeCoeff]
        exact phi_inj k), ?_⟩
    intro n
    refine ⟨liftIdeal k n, f_mem k n, example_specializes k n, example_contracts k n, ?_⟩
    intro S hS
    let T := S.image (eliminate k)
    have hT : Ideal.span (T : Set (PS (Coeff k))) = familyIdeal k n 1 n := by
      rw [← eliminate_image, ← hS, Ideal.map_span]
      simp [T]
    exact (family_card k n 1 n T hT).trans Finset.card_image_le

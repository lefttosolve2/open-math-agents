import OMAStatements.S_mo_212537

namespace OMAGD

open Polynomial

theorem goingDown {R S : Type*} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    [IsIntegrallyClosed R] [Algebra R S] [Algebra.IsIntegral R S] [Module.IsTorsionFree R S]
    (p' : Ideal R) [p'.IsPrime] (P : Ideal S) [P.IsPrime]
    (h : p' ≤ P.comap (algebraMap R S)) :
    ∃ P' : Ideal S, P' ≤ P ∧ P'.IsPrime ∧ P'.comap (algebraMap R S) = p' := by
  let T : Submonoid S :=
    { carrier := {x | ∃ r ∉ p', ∃ s ∉ P, x = algebraMap R S r * s}
      mul_mem' := by
        rintro _ _ ⟨r, hr, s, hs, rfl⟩ ⟨r', hr', s', hs', rfl⟩
        refine ⟨r * r', fun h => ?_, s * s', fun h => ?_, by rw [map_mul]; ring⟩
        · rcases Ideal.IsPrime.mem_or_mem ‹_› h with h | h <;> contradiction
        · rcases Ideal.IsPrime.mem_or_mem ‹_› h with h | h <;> contradiction
      one_mem' := ⟨1, fun h => (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).2 h),
        1, fun h => (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).2 h), by simp⟩ }
  have hdisj : Disjoint ((p'.map (algebraMap R S) : Ideal S) : Set S) T := by
    rw [Set.disjoint_left]
    rintro y hy ⟨r, hr, s, hs, rfl⟩
    obtain ⟨f, hfm, hf0, hfc⟩ := Polynomial.exists_monic_aeval_eq_zero_forall_mem_of_mem_map hy
    have hr0 : r ≠ 0 := fun h0 => hr (h0 ▸ p'.zero_mem)
    have hsint : IsIntegral R s := Algebra.IsIntegral.isIntegral s
    have hy' : algebraMap R S r * s = r • s := (Algebra.smul_def r s).symm
    rw [hy'] at hf0
    have hyint : IsIntegral R (r • s) := Algebra.IsIntegral.isIntegral _
    have hdvd := minpoly.isIntegrallyClosed_dvd hyint hf0
    have hmin := IsIntegrallyClosed.minpoly_smul hr0 hsint
    have hcoef : ∀ i < (minpoly R s).natDegree, (minpoly R s).coeff i ∈ p' := by
      intro i hi
      have h1 := Polynomial.coeff_mem_radical_span_coeff_of_dvd f (minpoly R (r • s)) hfm
        (minpoly.monic hyint) hdvd i ?_
      · rw [hmin, Polynomial.coeff_scaleRoots] at h1
        have h2 : Ideal.span {x | ∃ i < f.natDegree, f.coeff i = x} ≤ p' := by
          rw [Ideal.span_le]
          rintro _ ⟨j, hj, rfl⟩
          exact hfc j (ne_of_lt hj)
        have h3 := Ideal.radical_mono h2 h1
        rw [Ideal.IsPrime.radical ‹_›] at h3
        rcases Ideal.IsPrime.mem_or_mem ‹_› h3 with h4 | h4
        · exact h4
        · exact absurd (Ideal.IsPrime.mem_of_pow_mem ‹_› _ h4) hr
      · rw [hmin]
        intro heq
        rw [Polynomial.natDegree_scaleRoots] at heq
        omega
    apply hs
    have hm := minpoly.monic hsint
    have ha := minpoly.aeval R s
    rw [hm.as_sum] at ha
    simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C] at ha
    have hsum : ∑ i ∈ Finset.range (minpoly R s).natDegree,
        algebraMap R S ((minpoly R s).coeff i) * s ^ i ∈ P := by
      apply Ideal.sum_mem
      intro i hi
      exact Ideal.mul_mem_right _ _ (h (hcoef i (Finset.mem_range.1 hi)))
    have : s ^ (minpoly R s).natDegree ∈ P := by
      have := eq_neg_of_add_eq_zero_left ha
      rw [this]; exact P.neg_mem hsum
    exact Ideal.IsPrime.mem_of_pow_mem ‹_› _ this
  obtain ⟨P', hP', hle, hd⟩ := Ideal.exists_le_prime_disjoint _ T hdisj
  refine ⟨P', ?_, hP', ?_⟩
  · intro x hx
    by_contra hxP
    refine Set.disjoint_left.1 hd hx ⟨1, fun h1 => ?_, x, hxP, by simp⟩
    exact (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).2 h1)
  · apply le_antisymm
    · intro r hr
      by_contra hrp
      refine Set.disjoint_left.1 hd hr ⟨r, hrp, 1, fun h1 => ?_, by simp⟩
      exact (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).2 h1)
    · exact Ideal.map_le_iff_le_comap.1 hle


theorem dim_eq_of_integral {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] (hinj : Function.Injective (algebraMap R S)) :
    ringKrullDim R = ringKrullDim S := by
  apply le_antisymm
  · unfold ringKrullDim Order.krullDim
    apply iSup_le
    intro l
    obtain ⟨Q, -, hQ, hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := S)
      l.head.asIdeal ⊥ (by
        rw [Ideal.comap_bot_of_injective _ hinj]; exact bot_le)
    have : Q.LiesOver l.head.asIdeal := ⟨hQc.symm⟩
    obtain ⟨L, hL, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l Q
    rw [← hL]
    exact le_iSup (fun p : LTSeries (PrimeSpectrum S) => (p.length : WithBot ℕ∞)) L
  · exact Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S))
      (fun a b hab => by
        show (PrimeSpectrum.comap (algebraMap R S) a).asIdeal < (PrimeSpectrum.comap (algebraMap R S) b).asIdeal
        exact Ideal.IsIntegral.comap_lt_comap (R := R) hab)


theorem height_maximal_mvPoly (k : Type*) [Field k] :
    ∀ (n : ℕ) (M : Ideal (MvPolynomial (Fin n) k)), M.IsMaximal → M.height = n := by
  intro n
  induction n with
  | zero =>
    intro M hM
    let e : MvPolynomial (Fin 0) k ≃+* k := (MvPolynomial.isEmptyRingEquiv k (Fin 0))
    have h1 : (M.map e).IsMaximal := Ideal.map_isMaximal_of_equiv e
    have h2 : M.map e = ⊥ := by
      rcases Ideal.eq_bot_or_top (M.map e) with h | h
      · exact h
      · exact absurd h h1.ne_top
    rw [← RingEquiv.height_map e M, h2, Ideal.height_bot]
    rfl
  | succ n ih =>
    intro M hM
    let e : MvPolynomial (Fin (n+1)) k ≃+* Polynomial (MvPolynomial (Fin n) k) :=
      (MvPolynomial.finSuccEquiv k n).toRingEquiv
    have h1 : (M.map e).IsMaximal := Ideal.map_isMaximal_of_equiv e
    have h2 : ((M.map e).comap (Polynomial.C)).IsMaximal :=
      Polynomial.isMaximal_comap_C_of_isJacobsonRing (M.map e)
    have : (M.map e).LiesOver ((M.map e).comap (Polynomial.C)) := ⟨rfl⟩
    rw [← RingEquiv.height_map e M,
      Polynomial.height_eq_height_add_one ((M.map e).comap (Polynomial.C)) (M.map e),
      ih _ h2]
    push_cast; rfl


theorem dim_mvPoly (k : Type*) [Field k] (n : ℕ) :
    ringKrullDim (MvPolynomial (Fin n) k) = n := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp

theorem dim_quot_mvPoly (k : Type*) [Field k] (n : ℕ) (f : MvPolynomial (Fin n) k)
    (hf0 : f ≠ 0) (hfu : ¬ IsUnit f) :
    ringKrullDim (MvPolynomial (Fin n) k ⧸ Ideal.span {f}) + 1 = n := by
  apply le_antisymm
  · rw [← dim_mvPoly k n]
    exact ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hf0)
  · obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (Ideal.span {f})
      (by rwa [Ne, Ideal.span_singleton_eq_top])
    have h1 := Ideal.height_le_ringKrullDim_quotient_add_one (p := M)
      (hle (Ideal.mem_span_singleton_self f))
    rw [height_maximal_mvPoly k n M hM] at h1
    exact_mod_cast h1


theorem dim_eq_of_integral' {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : f.IsIntegral) (hinj : Function.Injective f) :
    ringKrullDim R = ringKrullDim S := by
  let := f.toAlgebra
  have : Algebra.IsIntegral R S := ⟨hf⟩
  exact dim_eq_of_integral hinj

theorem KL (k : Type*) [Field k] (D : Type*) [CommRing D] [IsDomain D] [Algebra k D]
    [Algebra.FiniteType k D] (Q : Ideal D) [hQp : Q.IsPrime] (hQ : Q ≠ ⊥)
    (hsat : ∀ Q' : Ideal D, Q'.IsPrime → Q' ≤ Q → Q' = ⊥ ∨ Q' = Q) :
    ringKrullDim (D ⧸ Q) + 1 = ringKrullDim D := by
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k D
  let A := MvPolynomial (Fin s) k
  let : Algebra A D := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral A D := ⟨hint⟩
  have : Module.IsTorsionFree A D := Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  have hdD : ringKrullDim D = s := by
    rw [← dim_eq_of_integral' (g : A →+* D) hint hinj, dim_mvPoly]
  let q : Ideal A := Q.comap (algebraMap A D)
  have hq0 : q ≠ ⊥ := by
    obtain ⟨x, hxQ, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ
    exact Ideal.comap_ne_bot_of_integral_mem hx0 hxQ (Algebra.IsIntegral.isIntegral x)
  have hqsat : ∀ q' : Ideal A, q'.IsPrime → q' ≤ q → q' ≠ ⊥ → q' = q := by
    intro q' hq' hle hne
    obtain ⟨Q', hQ'le, hQ'p, hQ'c⟩ := goingDown q' Q hle
    rcases hsat Q' hQ'p hQ'le with h | h
    · exfalso; apply hne
      rw [← hQ'c, h]
      exact Ideal.comap_bot_of_injective _ hinj
    · rw [← hQ'c, h]
  obtain ⟨f, hfq, hfp⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot (Ideal.comap_isPrime _ Q) hq0
  have hspan : Ideal.span {f} = q := by
    apply hqsat
    · exact (Ideal.span_singleton_prime hfp.ne_zero).2 hfp
    · rwa [Ideal.span_singleton_le_iff_mem]
    · rw [Ne, Ideal.span_singleton_eq_bot]; exact hfp.ne_zero
  have hdq : ringKrullDim (A ⧸ q) + 1 = s := by
    rw [← hspan]; exact dim_quot_mvPoly k s f hfp.ne_zero hfp.not_isUnit
  have hdQ : ringKrullDim (A ⧸ q) = ringKrullDim (D ⧸ Q) :=
    dim_eq_of_integral' (Ideal.quotientMap Q (algebraMap A D) le_rfl)
      (RingHom.IsIntegral.quotient (f := algebraMap A D) hint) Ideal.quotientMap_injective
  rw [← hdQ, hdq, hdD]


theorem dim_fin (k : Type*) [Field k] (D : Type*) [CommRing D] [IsDomain D] [Algebra k D]
    [Algebra.FiniteType k D] : ∃ n : ℕ, ringKrullDim D = n := by
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k D
  exact ⟨s, by rw [← dim_eq_of_integral' (g : MvPolynomial (Fin s) k →+* D) hint hinj, dim_mvPoly]⟩

theorem dim_lt (A : Type*) [CommRing A] (P Q : Ideal A) [P.IsPrime] [Q.IsPrime] (h : P < Q) :
    ringKrullDim (A ⧸ Q) + 1 ≤ ringKrullDim (A ⧸ P) := by
  obtain ⟨x, hxQ, hxP⟩ := SetLike.exists_of_lt h
  have hx : Ideal.Quotient.mk P x ∈ nonZeroDivisors (A ⧸ P) := by
    apply mem_nonZeroDivisors_of_ne_zero
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hx
  have h2 : ringKrullDim (A ⧸ Q) ≤ ringKrullDim ((A ⧸ P) ⧸ Ideal.span {Ideal.Quotient.mk P x}) := by
    have hle : Ideal.span {Ideal.Quotient.mk P x} ≤ Q.map (Ideal.Quotient.mk P) := by
      rw [Ideal.span_singleton_le_iff_mem]; exact Ideal.mem_map_of_mem _ hxQ
    calc ringKrullDim (A ⧸ Q) = ringKrullDim ((A ⧸ P) ⧸ Q.map (Ideal.Quotient.mk P)) :=
          (ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE h.le)).symm
      _ ≤ _ := ringKrullDim_le_of_surjective (Ideal.Quotient.factor hle)
          (Ideal.Quotient.factor_surjective hle)
  calc ringKrullDim (A ⧸ Q) + 1 ≤ ringKrullDim ((A ⧸ P) ⧸ Ideal.span {Ideal.Quotient.mk P x}) + 1 := by
        gcongr
    _ ≤ _ := h1

theorem dstep (k : Type*) [Field k] (A : Type*) [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (P Q : Ideal A) [hP : P.IsPrime] [hQ : Q.IsPrime] (hPQ : P < Q)
    (hsat : ∀ R : Ideal A, R.IsPrime → P ≤ R → R ≤ Q → R = P ∨ R = Q) :
    ringKrullDim (A ⧸ Q) + 1 = ringKrullDim (A ⧸ P) := by
  let D := A ⧸ P
  let Q' : Ideal D := Q.map (Ideal.Quotient.mk P)
  have hsurj : Function.Surjective (Ideal.Quotient.mk P) := Ideal.Quotient.mk_surjective
  have hQ' : Q'.IsPrime := Ideal.map_isPrime_of_surjective hsurj (by
    rw [Ideal.mk_ker]; exact hPQ.le)
  have hcomap : Q'.comap (Ideal.Quotient.mk P) = Q := by
    rw [Ideal.comap_map_of_surjective _ hsurj, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
    exact sup_eq_left.2 hPQ.le
  have hQ'0 : Q' ≠ ⊥ := by
    intro h0
    apply (lt_irrefl P)
    calc P < Q := hPQ
      _ = Q'.comap (Ideal.Quotient.mk P) := hcomap.symm
      _ = P := by rw [h0, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  have key := KL k D Q' hQ'0 (by
    intro R hR hRle
    have hRp : (R.comap (Ideal.Quotient.mk P)).IsPrime := Ideal.comap_isPrime _ R
    have h1 : P ≤ R.comap (Ideal.Quotient.mk P) := by
      intro a ha
      simp [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 ha]
    have h2 : R.comap (Ideal.Quotient.mk P) ≤ Q := by
      rw [← hcomap]; exact Ideal.comap_mono hRle
    rcases hsat _ hRp h1 h2 with h | h
    · left
      rw [← Ideal.map_comap_of_surjective _ hsurj R, h, Ideal.map_quotient_self]
    · right
      rw [← Ideal.map_comap_of_surjective _ hsurj R, h])
  rw [← key, ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hPQ.le)]


theorem chain_card {α : Type*} [PartialOrder α] (p q : α) (hpq : p ≤ q) (f : α → ℕ)
    (hmono : ∀ x y, p ≤ x → x < y → y ≤ q → f y < f x)
    (hcov : ∀ x y, p ≤ x → x < y → y ≤ q → (∀ z, x < z → z < y → False) → f x = f y + 1)
    (c : Set (Set.Icc p q)) (hc : IsMaxChain (· ≤ ·) c) :
    c.encard = ((f p - f q + 1 : ℕ) : ℕ∞) := by
  classical
  let g : Set.Icc p q → ℕ := fun x => f x.1
  have hm : ∀ x y : Set.Icc p q, x < y → g y < g x := fun x y h =>
    hmono x.1 y.1 x.2.1 h y.2.2
  let pp : Set.Icc p q := ⟨p, le_rfl, hpq⟩
  let qq : Set.Icc p q := ⟨q, hpq, le_rfl⟩
  have hle : ∀ x : Set.Icc p q, g x ≤ f p ∧ f q ≤ g x := by
    intro x
    constructor
    · rcases eq_or_lt_of_le x.2.1 with h | h
      · simp [g, ← h]
      · exact (hm pp x h).le
    · rcases eq_or_lt_of_le x.2.2 with h | h
      · simp [g, h]
      · exact (hm x qq h).le
  have hcmp : ∀ x ∈ c, ∀ y ∈ c, x = y ∨ x < y ∨ y < x := by
    intro x hx y hy
    by_cases hxy : x = y
    · exact Or.inl hxy
    · rcases hc.1 hx hy hxy with h | h
      · exact Or.inr (Or.inl (lt_of_le_of_ne h hxy))
      · exact Or.inr (Or.inr (lt_of_le_of_ne h (Ne.symm hxy)))
  have hinj : Set.InjOn g c := by
    intro x hx y hy hxy
    rcases hcmp x hx y hy with h | h | h
    · exact h
    · exact absurd hxy (ne_of_gt (hm x y h))
    · exact absurd hxy (ne_of_lt (hm y x h))
  have hins : ∀ z : Set.Icc p q, (∀ w ∈ c, z ≠ w → z ≤ w ∨ w ≤ z) → z ∈ c := by
    intro z hz
    have := hc.2 (hc.1.insert hz) (Set.subset_insert z c)
    rw [this]; exact Set.mem_insert z c
  have hpc : pp ∈ c := hins pp (fun w _ _ => Or.inl w.2.1)
  have hqc : qq ∈ c := hins qq (fun w _ _ => Or.inr w.2.2)
  have himage : g '' c = Set.Icc (f q) (f p) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, -, rfl⟩
      exact ⟨(hle x).2, (hle x).1⟩
    · intro k hk
      by_contra hkn
      have hkp : k < f p := lt_of_le_of_ne hk.2 (fun h => hkn ⟨pp, hpc, h.symm⟩)
      have hkq : f q < k := lt_of_le_of_ne hk.1 (fun h => hkn ⟨qq, hqc, h⟩)
      have hex : ∃ m, ∃ x ∈ c, g x = m ∧ k < m := ⟨f p, pp, hpc, rfl, hkp⟩
      obtain ⟨x, hxc, hxa, hxk⟩ := Nat.find_spec hex
      let P' : ℕ → Prop := fun m => ∃ y ∈ c, g y = m ∧ m < k
      have hPq : P' (f q) := ⟨qq, hqc, rfl, hkq⟩
      obtain ⟨y, hyc, hyb, hyk⟩ := Nat.findGreatest_spec (P := P') hkq.le hPq
      have hamin : ∀ w ∈ c, k < g w → Nat.find hex ≤ g w := fun w hw hwk =>
        Nat.find_min' hex ⟨w, hw, rfl, hwk⟩
      have hbmax : ∀ w ∈ c, g w < k → g w ≤ Nat.findGreatest P' k := fun w hw hwk =>
        Nat.le_findGreatest hwk.le ⟨w, hw, rfl, hwk⟩
      have hgk : ∀ w ∈ c, g w ≠ k := fun w hw h => hkn ⟨w, hw, h⟩
      have hxy : x < y := by
        rcases hcmp x hxc y hyc with h | h | h
        · subst h; omega
        · exact h
        · have := hm y x h; omega
      have := hcov x.1 y.1 x.2.1 hxy y.2.2 (by
        intro z hxz hzy
        let zz : Set.Icc p q := ⟨z, le_trans x.2.1 hxz.le, le_trans hzy.le y.2.2⟩
        have hxz' : x < zz := hxz
        have hzy' : zz < y := hzy
        have hzc : zz ∈ c := by
          apply hins
          intro w hw _
          rcases lt_or_gt_of_ne (hgk w hw) with hwk | hwk
          · have h1 := hbmax w hw hwk
            rcases hcmp w hw y hyc with h | h | h
            · subst h; exact Or.inl hzy'.le
            · have := hm w y h; omega
            · exact Or.inl (hzy'.trans h).le
          · have h1 := hamin w hw hwk
            rcases hcmp w hw x hxc with h | h | h
            · subst h; exact Or.inr hxz'.le
            · exact Or.inr (h.trans hxz').le
            · have := hm x w h; omega
        have h1 := hm x zz hxz'
        have h2 := hm zz y hzy'
        rcases lt_or_gt_of_ne (hgk zz hzc) with hwk | hwk
        · have := hbmax zz hzc hwk; omega
        · have := hamin zz hzc hwk; omega)
      change g x = g y + 1 at this
      omega
  rw [← hinj.encard_image, himage, ← Finset.coe_Icc, Set.encard_coe_eq_coe_finsetCard,
    Nat.card_Icc]
  have : f q ≤ f p := (hle pp).2
  congr 1
  omega


theorem catenary_of_fg (k : Type) [Field k] (A : Type) [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] : OMA.S_mo_212537.IsCatenary A := by
  intro p q hpq
  let F : PrimeSpectrum A → ℕ := fun P => Classical.choose (dim_fin k (A ⧸ P.asIdeal))
  have hF : ∀ P : PrimeSpectrum A, ((F P : ℕ) : WithBot ℕ∞) = ringKrullDim (A ⧸ P.asIdeal) :=
    fun P => (Classical.choose_spec (dim_fin k (A ⧸ P.asIdeal))).symm
  refine ⟨F p - F q + 1, fun c hc => chain_card p q hpq F ?_ ?_ c hc⟩
  · intro x y _ hxy _
    have h := dim_lt A x.asIdeal y.asIdeal hxy
    rw [← hF, ← hF] at h
    have : F y + 1 ≤ F x := by exact_mod_cast h
    omega
  · intro x y _ hxy _ hz
    have h := dstep k A x.asIdeal y.asIdeal hxy (by
      intro R hR hxR hRy
      by_contra hne
      push Not at hne
      exact hz ⟨R, hR⟩ (lt_of_le_of_ne hxR (fun h => hne.1 (by rw [h])))
        (lt_of_le_of_ne hRy (fun h => hne.2 (by rw [← h]))))
    rw [← hF, ← hF] at h
    exact_mod_cast h.symm

theorem ucQ : OMA.S_mo_212537.IsUniversallyCatenary ℚ :=
  ⟨inferInstance, fun A _ _ _ => catenary_of_fg ℚ A⟩

end OMAGD


namespace OMACE

open AddMonoidAlgebra

noncomputable section

abbrev V := Fin 3 → ℚ

def sv (v : V) : ℝ := (v 1 : ℝ) + Real.sqrt 2 * (v 2 : ℝ)

def memM (v : V) : Prop := (v 0 = 0 ∧ 0 ≤ v 1 ∧ 0 ≤ v 2) ∨ (0 < v 0 ∧ 0 ≤ sv v)

theorem sv_add (v w : V) : sv (v + w) = sv v + sv w := by
  simp only [sv, Pi.add_apply, Rat.cast_add]; ring

theorem sv_sub (v w : V) : sv (v - w) = sv v - sv w := by
  simp only [sv, Pi.sub_apply, Rat.cast_sub]; ring

theorem sv_nsmul (n : ℕ) (v : V) : sv (n • v) = n * sv v := by
  simp only [sv, Pi.smul_apply, nsmul_eq_mul, Rat.cast_mul, Rat.cast_natCast]; ring

theorem memM_nonneg {v : V} (h : memM v) : 0 ≤ v 0 ∧ 0 ≤ sv v := by
  rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1⟩
  · refine ⟨h0.ge, ?_⟩
    unfold sv
    have : (0:ℝ) ≤ v 1 := by exact_mod_cast h1
    have : (0:ℝ) ≤ v 2 := by exact_mod_cast h2
    positivity
  · exact ⟨h0.le, h1⟩

theorem sv_eq_zero {v : V} (h : sv v = 0) : v 1 = 0 ∧ v 2 = 0 := by
  unfold sv at h
  by_cases h2 : v 2 = 0
  · refine ⟨?_, h2⟩
    rw [h2] at h; simpa using h
  · exfalso
    have hs : Real.sqrt 2 = ((-(v 1) / v 2 : ℚ) : ℝ) := by
      have : (v 2 : ℝ) ≠ 0 := by exact_mod_cast h2
      push_cast
      field_simp
      linarith
    exact irrational_sqrt_two.ne_rat _ hs

def M : AddSubmonoid V where
  carrier := {v | memM v}
  add_mem' := by
    intro a b ha hb
    have ha' := memM_nonneg ha
    have hb' := memM_nonneg hb
    show memM (a + b)
    rcases ha with ⟨a0, a1, a2⟩ | ⟨a0, a1⟩ <;> rcases hb with ⟨b0, b1, b2⟩ | ⟨b0, b1⟩
    · left; simp only [Pi.add_apply]; refine ⟨by rw [a0, b0]; simp, by linarith, by linarith⟩
    · right; simp only [Pi.add_apply]; refine ⟨by linarith, by rw [sv_add]; linarith⟩
    · right; simp only [Pi.add_apply]; refine ⟨by linarith, by rw [sv_add]; linarith⟩
    · right; simp only [Pi.add_apply]; refine ⟨by linarith, by rw [sv_add]; linarith⟩
  zero_mem' := Or.inl ⟨rfl, le_rfl, le_rfl⟩

abbrev A := AddMonoidAlgebra ℚ M
abbrev B := AddMonoidAlgebra ℚ V

structure IsFace (F : V → Prop) : Prop where
  zero : F 0
  add : ∀ x y : M, F ((x : V) + y) ↔ F x ∧ F y

open Classical in
def chi (F : V → Prop) (hF : IsFace F) : Multiplicative M →* B where
  toFun m := if F (m.toAdd : V) then single (m.toAdd : V) 1 else 0
  map_one' := by
    simp [hF.zero]
    rfl
  map_mul' x y := by
    simp only [toAdd_mul, AddSubmonoid.coe_add]
    by_cases hx : F (x.toAdd : V) <;> by_cases hy : F (y.toAdd : V)
    · rw [if_pos ((hF.add _ _).2 ⟨hx, hy⟩), if_pos hx, if_pos hy, single_mul_single, mul_one]
    · rw [if_neg (fun h => hy ((hF.add _ _).1 h).2), if_neg hy, mul_zero]
    · rw [if_neg (fun h => hx ((hF.add _ _).1 h).1), if_neg hx, zero_mul]
    · rw [if_neg (fun h => hx ((hF.add _ _).1 h).1), if_neg hx, zero_mul]

def psi (F : V → Prop) (hF : IsFace F) : A →ₐ[ℚ] B := AddMonoidAlgebra.lift ℚ B M (chi F hF)

def I (F : V → Prop) (hF : IsFace F) : Ideal A := RingHom.ker (psi F hF)

theorem I_prime (F : V → Prop) (hF : IsFace F) : (I F hF).IsPrime := RingHom.ker_isPrime _

theorem mem_I (F : V → Prop) (hF : IsFace F) (f : A) :
    f ∈ I F hF ↔ ∀ m : M, F m → f.coeff m = 0 := by
  classical
  unfold I
  rw [RingHom.mem_ker]
  unfold psi
  rw [lift_apply]
  constructor
  · intro h m hm
    have := congrArg (fun x : B => x.coeff (m : V)) h
    simp only [coeff_finsuppSum, coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at this
    rw [Finsupp.sum, Finsupp.finsetSum_apply, Finset.sum_eq_single m] at this
    · have e : (f.coeff m • (single (m:V) (1:ℚ) : B)) = single (m:V) (f.coeff m) := by
        rw [smul_single, smul_eq_mul, mul_one]
      simp only [chi, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, if_pos hm] at this
      rwa [e, coeff_single, Finsupp.single_eq_same] at this
    · intro b _ hb
      simp only [chi, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
      have hb' : (b : V) ≠ m := fun h => hb (Subtype.ext h)
      split_ifs
      · have e : (f.coeff b • (single (b:V) (1:ℚ) : B)) = single (b:V) (f.coeff b) := by
          rw [smul_single, smul_eq_mul, mul_one]
        rw [e, coeff_single, Finsupp.single_apply, if_neg hb']
      · simp
    · intro hm'
      simp [Finsupp.notMem_support_iff.1 hm']
  · intro h
    rw [Finsupp.sum]
    apply Finset.sum_eq_zero
    intro m _
    simp only [chi, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
    split_ifs with hm
    · rw [h m hm, zero_smul]
    · rw [smul_zero]


def X (m : M) : A := single m 1

theorem X_add (a b : M) : X (a + b) = X a * X b := by
  simp [X, single_mul_single]

theorem X_pow (m : M) (n : ℕ) : X m ^ n = X (n • m) := by
  induction n with
  | zero => simp [X]; rfl
  | succ n ih => rw [pow_succ, ih, ← X_add, succ_nsmul]

theorem coeff_X (m m' : M) : (X m).coeff m' = if m = m' then 1 else 0 := by
  classical
  simp [X, coeff_single, Finsupp.single_apply]

theorem X_mem_I (F : V → Prop) (hF : IsFace F) (m : M) : X m ∈ I F hF ↔ ¬ F m := by
  rw [mem_I]
  constructor
  · intro h hm
    have := h m hm
    rw [coeff_X, if_pos rfl] at this
    exact one_ne_zero this
  · intro h m' hm'
    rw [coeff_X, if_neg]
    rintro rfl
    exact h hm'

theorem expand (f : A) : f = ∑ m ∈ f.coeff.support, f.coeff m • X m := by
  have := lift_unique (AlgHom.id ℚ A) f
  simpa [X, Finsupp.sum] using this

theorem coeff_sum_X (s : Finset M) (c : M → ℚ) (τ : M → M) (m : M) :
    (∑ x ∈ s, c x • X (τ x)).coeff m = ∑ x ∈ s, if τ x = m then c x else 0 := by
  classical
  rw [coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro x _
  simp only [X, smul_single, smul_eq_mul, mul_one, coeff_single, Finsupp.single_apply]

theorem I_le_of (F : V → Prop) (hF : IsFace F) (p : Ideal A)
    (h : ∀ m : M, ¬ F m → X m ∈ p) : I F hF ≤ p := by
  intro f hf
  rw [mem_I] at hf
  rw [expand f]
  apply Ideal.sum_mem
  intro m hm
  by_cases hFm : F m
  · rw [hf m hFm, zero_smul]; exact p.zero_mem
  · rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ (h m hFm)

theorem I_anti (F F' : V → Prop) (hF : IsFace F) (hF' : IsFace F') (h : ∀ v, F v → F' v) :
    I F' hF' ≤ I F hF := by
  intro f hf
  rw [mem_I] at hf ⊢
  exact fun m hm => hf m (h _ hm)

theorem arch (p : Ideal A) [hp : p.IsPrime] (w m t : M) (n : ℕ) (hw : X w ∈ p)
    (ht : (t : V) = n • (m : V) - w) : X m ∈ p := by
  apply hp.mem_of_pow_mem n
  rw [X_pow]
  have : n • m = w + t := by
    apply Subtype.ext
    simp only [AddSubmonoid.coe_add, AddSubmonoidClass.coe_nsmul, ht]
    abel
  rw [this, X_add]
  exact Ideal.mul_mem_right _ _ hw

theorem factor (p : Ideal A) [hp : p.IsPrime] (f : A) (hf : f ∈ p) (w e : M) (hXe : X e ∉ p)
    (τ : M → M) (hτ : ∀ m ∈ f.coeff.support, (τ m : V) = m + e - w)
    (F : V → Prop) (hF : IsFace F) (hpF : p ≤ I F hF) (m0 : M) (hm0 : m0 ∈ f.coeff.support)
    (hFm0 : F (τ m0)) : X w ∈ p := by
  classical
  let u : A := ∑ m ∈ f.coeff.support, f.coeff m • X (τ m)
  have hfu : f * X e = X w * u := by
    conv_lhs => rw [expand f]
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [smul_mul_assoc, mul_smul_comm, ← X_add, ← X_add]
    congr 2
    apply Subtype.ext
    simp only [AddSubmonoid.coe_add, hτ m hm]
    abel
  have hu : u ∉ p := by
    intro hu
    have := (mem_I F hF u).1 (hpF hu) (τ m0) hFm0
    rw [coeff_sum_X, Finset.sum_eq_single m0] at this
    · rw [if_pos rfl] at this
      exact (Finsupp.mem_support_iff.1 hm0) this
    · intro b hb hbm
      rw [if_neg]
      intro h
      apply hbm
      apply Subtype.ext
      have h1 := hτ b hb
      have h2 := hτ m0 hm0
      rw [h] at h1
      have : (b : V) + e - w = m0 + e - w := h1.symm.trans h2
      simpa using this
    · intro h; exact absurd hm0 h
  have : X w * u ∈ p := by rw [← hfu]; exact Ideal.mul_mem_right _ _ hf
  rcases hp.mem_or_mem this with h | h
  · exact h
  · exact absurd h hu

end

end OMACE

namespace OMACE

open AddMonoidAlgebra

noncomputable section

theorem memM_zero {v : V} (h : memM v) (h0 : v 0 = 0) : 0 ≤ v 1 ∧ 0 ≤ v 2 := by
  rcases h with ⟨_, h1, h2⟩ | ⟨h0', _⟩
  · exact ⟨h1, h2⟩
  · rw [h0] at h0'; exact absurd h0' (lt_irrefl _)

theorem memM_of_sv0 {v : V} (h : sv v = 0) (h0 : 0 ≤ v 0) : memM v := by
  obtain ⟨h1, h2⟩ := sv_eq_zero h
  rcases eq_or_lt_of_le h0 with h0 | h0
  · left; exact ⟨h0.symm, h1.ge, h2.ge⟩
  · right; exact ⟨h0, h.ge⟩

theorem memM' (m : M) : memM (m : V) := m.2

def Ftop : V → Prop := fun _ => True
def FX : V → Prop := fun v => v 0 = 0
def F2 : V → Prop := fun v => v 0 = 0 ∧ v 1 = 0
def F1 : V → Prop := fun v => sv v = 0
def F0 : V → Prop := fun v => v 0 = 0 ∧ sv v = 0

theorem hFtop : IsFace Ftop := ⟨trivial, fun _ _ => by simp [Ftop]⟩

theorem hFX : IsFace FX := ⟨rfl, fun x y => by
  have hx := memM_nonneg (memM' x); have hy := memM_nonneg (memM' y)
  simp only [FX, AddSubmonoid.coe_add, Pi.add_apply]
  constructor
  · intro h; constructor <;> linarith
  · rintro ⟨h1, h2⟩; rw [h1, h2]; simp⟩

theorem hF1 : IsFace F1 := ⟨by simp [F1, sv], fun x y => by
  have hx := memM_nonneg (memM' x); have hy := memM_nonneg (memM' y)
  simp only [F1, AddSubmonoid.coe_add, sv_add]
  constructor
  · intro h; constructor <;> linarith
  · rintro ⟨h1, h2⟩; rw [h1, h2]; simp⟩

theorem hF0 : IsFace F0 := ⟨by simp [F0, sv], fun x y => by
  have hx := memM_nonneg (memM' x); have hy := memM_nonneg (memM' y)
  simp only [F0, AddSubmonoid.coe_add, sv_add, Pi.add_apply]
  constructor
  · rintro ⟨h, h'⟩; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; rw [h1, h2, h3, h4]; simp⟩

theorem hF2 : IsFace F2 := ⟨by simp [F2], fun x y => by
  have hx := memM_nonneg (memM' x); have hy := memM_nonneg (memM' y)
  simp only [F2, AddSubmonoid.coe_add, Pi.add_apply]
  constructor
  · rintro ⟨h, h'⟩
    have a0 : (x : V) 0 = 0 := by linarith
    have b0 : (y : V) 0 = 0 := by linarith
    have ha := memM_zero (memM' x) a0
    have hb := memM_zero (memM' y) b0
    refine ⟨⟨a0, ?_⟩, b0, ?_⟩ <;> linarith
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; rw [h1, h2, h3, h4]; simp⟩

theorem factor2 (p : Ideal A) [hp : p.IsPrime] (s : Finset M) (c : M → ℚ)
    (hg : ∑ m ∈ s, c m • X m ∈ p) (w e : M) (hXe : X e ∉ p)
    (hs : ∀ m ∈ s, (m : V) + e - w ∈ M)
    (F : V → Prop) (hF : IsFace F) (hpF : p ≤ I F hF) (m0 : M) (hm0 : m0 ∈ s)
    (hc : c m0 ≠ 0) (hFm0 : F ((m0 : V) + e - w)) : X w ∈ p := by
  classical
  let τ : M → M := fun m => if h : (m : V) + e - w ∈ M then ⟨_, h⟩ else 0
  have hτ : ∀ m ∈ s, (τ m : V) = m + e - w := by
    intro m hm; simp only [τ, dif_pos (hs m hm)]
  let u : A := ∑ m ∈ s, c m • X (τ m)
  have hfu : (∑ m ∈ s, c m • X m) * X e = X w * u := by
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [smul_mul_assoc, mul_smul_comm, ← X_add, ← X_add]
    congr 2
    apply Subtype.ext
    simp only [AddSubmonoid.coe_add, hτ m hm]
    abel
  have hu : u ∉ p := by
    intro hu
    have := (mem_I F hF u).1 (hpF hu) (τ m0) (by rw [hτ m0 hm0]; exact hFm0)
    rw [coeff_sum_X, Finset.sum_eq_single m0] at this
    · rw [if_pos rfl] at this
      exact hc this
    · intro b hb hbm
      rw [if_neg]
      intro h
      apply hbm
      apply Subtype.ext
      have h1 := hτ b hb
      have h2 := hτ m0 hm0
      rw [h] at h1
      have : (b : V) + e - w = m0 + e - w := h1.symm.trans h2
      simpa using this
    · intro h; exact absurd hm0 h
  have : X w * u ∈ p := by rw [← hfu]; exact Ideal.mul_mem_right _ _ hg
  rcases hp.mem_or_mem this with h | h
  · exact h
  · exact absurd h hu

end

end OMACE
namespace OMACE

open AddMonoidAlgebra

noncomputable section

def vec (a b c : ℚ) : V := ![a, b, c]

@[simp] theorem vec0 (a b c : ℚ) : vec a b c 0 = a := rfl
@[simp] theorem vec1 (a b c : ℚ) : vec a b c 1 = b := rfl
@[simp] theorem vec2 (a b c : ℚ) : vec a b c 2 = c := rfl
theorem sv_vec (a : ℚ) : sv (vec a 0 0) = 0 := by simp [sv]

theorem e1_mem : vec 1 0 0 ∈ M := Or.inr ⟨by simp [vec], by simp [sv, vec]⟩

def e1 : M := ⟨vec 1 0 0, e1_mem⟩

theorem X_notMem_of_F (Q : Ideal A) (F : V → Prop) (hF : IsFace F) (hQ : Q ≤ I F hF)
    (m : M) (hm : F m) : X m ∉ Q := fun h => (X_mem_I F hF m).1 (hQ h) hm

theorem lemma_b (Q : Ideal A) [hQ : Q.IsPrime] (h1 : Q ≤ I F1 hF1) (h2 : ¬ Q ≤ I Ftop hFtop) :
    I F1 hF1 ≤ Q := by
  classical
  obtain ⟨f, hfQ, hfn⟩ := Set.not_subset.1 h2
  have hfn' : ∃ m : M, f.coeff m ≠ 0 := by
    by_contra hc; push Not at hc
    exact hfn ((mem_I _ _ f).2 (fun m _ => hc m))
  obtain ⟨mm, hmm⟩ := hfn'
  have hne : f.coeff.support.Nonempty := ⟨mm, Finsupp.mem_support_iff.2 hmm⟩
  obtain ⟨m0, hm0s, hmin⟩ := Finset.exists_min_image f.coeff.support (fun m : M => sv m) hne
  have hc0 : f.coeff m0 ≠ 0 := Finsupp.mem_support_iff.1 hm0s
  have hs0 : 0 < sv (m0 : V) := by
    rcases eq_or_lt_of_le (memM_nonneg (memM' m0)).2 with h | h
    · exact absurd ((mem_I _ _ f).1 (h1 hfQ) m0 h.symm) hc0
    · exact h
  have hm00 := (memM_nonneg (memM' m0)).1
  let T : ℚ := (m0 : V) 0 + 1
  have he : vec 2 0 0 ∈ M := Or.inr ⟨by simp [vec], by simp [sv, vec]⟩
  let e : M := ⟨vec 2 0 0, he⟩
  have hwv : (m0 : V) + vec 2 0 0 - vec T 0 0 ∈ M := by
    refine Or.inr ⟨?_, ?_⟩
    · simp only [Pi.sub_apply, Pi.add_apply, vec0, T]; linarith
    · rw [sv_sub, sv_add, sv_vec, sv_vec]; linarith
  let w : M := ⟨_, hwv⟩
  have hXw : X w ∈ Q := by
    refine factor2 Q f.coeff.support f.coeff ?_ w e ?_ ?_ F1 hF1 h1 m0 hm0s hc0 ?_
    · have := expand f; rw [← this]; exact hfQ
    · exact X_notMem_of_F Q F1 hF1 h1 e (sv_vec 2)
    · intro m hm
      have hm1 := hmin m hm
      have hmn := memM_nonneg (memM' m)
      refine Or.inr ⟨?_, ?_⟩
      · simp only [w, e, Pi.sub_apply, Pi.add_apply, vec0, T]; linarith
      · simp only [w, e]; simp only [sv_sub, sv_add, sv_vec]; linarith
    · simp only [F1, w, e]; simp only [sv_sub, sv_add, sv_vec]; ring
  have hsw : sv (w : V) = sv (m0 : V) := by
    simp only [w]; rw [sv_sub, sv_add, sv_vec, sv_vec]; ring
  have hw0 : (w : V) 0 = 1 := by simp only [w, Pi.sub_apply, Pi.add_apply, vec0, T]; ring
  apply I_le_of
  intro m hm
  have hsm : 0 < sv (m : V) := lt_of_le_of_ne (memM_nonneg (memM' m)).2 (Ne.symm hm)
  have hmn := memM_nonneg (memM' m)
  obtain ⟨N, hN⟩ := exists_nat_ge (sv (m0 : V) / sv (m : V))
  have hN' : sv (m0 : V) ≤ N * sv (m : V) := by
    rwa [div_le_iff₀ hsm] at hN
  let m' : M := m + e1
  have ht : ((N + 2 : ℕ) • (m' : V) - w) ∈ M := by
    refine Or.inr ⟨?_, ?_⟩
    · rw [Pi.sub_apply, Pi.smul_apply, hw0, nsmul_eq_mul]
      simp only [m', e1, AddSubmonoid.coe_add, Pi.add_apply, vec0]
      have hc : ((N + 2 : ℕ) : ℚ) ≥ 2 := by norm_cast; omega
      nlinarith
    · rw [sv_sub, sv_nsmul, hsw]
      simp only [m', e1, AddSubmonoid.coe_add, sv_add, sv_vec]
      have hc : ((N + 2 : ℕ) : ℝ) = (N : ℝ) + 2 := by push_cast; ring
      rw [hc]; nlinarith
  have hXm' : X m' ∈ Q := arch Q w m' ⟨_, ht⟩ (N + 2) hXw rfl
  rw [X_add] at hXm'
  rcases hQ.mem_or_mem hXm' with h | h
  · exact h
  · exact absurd h (X_notMem_of_F Q F1 hF1 h1 e1 (sv_vec 1))

end

end OMACE
namespace OMACE

open AddMonoidAlgebra

noncomputable section

theorem X_zero : X 0 = 1 := rfl

theorem sub_mem_of_sv0 (a b : V) (ha : sv a = 0) (hb : sv b = 0) (h : b 0 ≤ a 0) :
    a - b ∈ M := memM_of_sv0 (by rw [sv_sub, ha, hb]; ring) (by simp only [Pi.sub_apply]; linarith)

theorem lemma_a (Q : Ideal A) [hQ : Q.IsPrime] (h0 : Q ≤ I F0 hF0) (h1 : I F1 hF1 ≤ Q)
    (h2 : ¬ Q ≤ I F1 hF1) : I F0 hF0 ≤ Q := by
  classical
  obtain ⟨f, hfQ, hfn⟩ := Set.not_subset.1 h2
  have hfn' : ∃ m : M, F1 m ∧ f.coeff m ≠ 0 := by
    by_contra hc; push Not at hc
    exact hfn ((mem_I _ _ f).2 (fun m hm => hc m hm))
  obtain ⟨mm, hmmF, hmm⟩ := hfn'
  let s := f.coeff.support.filter (fun m : M => F1 m)
  have hne : s.Nonempty := ⟨mm, Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hmm, hmmF⟩⟩
  obtain ⟨m0, hm0s, hmin⟩ := Finset.exists_min_image s (fun m : M => (m : V) 0) hne
  have hm0s' := Finset.mem_filter.1 hm0s
  have hc0 : f.coeff m0 ≠ 0 := Finsupp.mem_support_iff.1 hm0s'.1
  have ht0 : 0 < (m0 : V) 0 := by
    rcases eq_or_lt_of_le (memM_nonneg (memM' m0)).1 with h | h
    · exact absurd ((mem_I _ _ f).1 (h0 hfQ) m0 ⟨h.symm, hm0s'.2⟩) hc0
    · exact h
  have hg : ∑ m ∈ s, f.coeff m • X m ∈ Q := by
    have hsplit := Finset.sum_filter_add_sum_filter_not f.coeff.support (fun m : M => F1 m)
      (fun m => f.coeff m • X m)
    rw [← expand f] at hsplit
    have hh : ∑ m ∈ f.coeff.support.filter (fun m : M => ¬ F1 m), f.coeff m • X m ∈ Q := by
      apply Ideal.sum_mem
      intro m hm
      rw [Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ (h1 ((X_mem_I _ _ m).2 (Finset.mem_filter.1 hm).2))
    have : ∑ m ∈ s, f.coeff m • X m = f - ∑ m ∈ f.coeff.support.filter (fun m : M => ¬ F1 m),
        f.coeff m • X m := eq_sub_of_add_eq hsplit
    rw [this]; exact Q.sub_mem hfQ hh
  have hXw : X m0 ∈ Q := by
    refine factor2 Q s f.coeff hg m0 0 (by rw [X_zero]; exact (Ideal.ne_top_iff_one Q).1 hQ.ne_top)
      ?_ F0 hF0 h0 m0 hm0s hc0 ?_
    · intro m hm
      have hm' := Finset.mem_filter.1 hm
      simpa using sub_mem_of_sv0 m m0 hm'.2 hm0s'.2 (hmin m hm)
    · simp [F0, sv]
  apply I_le_of
  intro m hm
  by_cases hF : F1 m
  · have hpos : 0 < (m : V) 0 := lt_of_le_of_ne (memM_nonneg (memM' m)).1
      (fun h => hm ⟨h.symm, hF⟩)
    obtain ⟨N, hN⟩ := exists_nat_ge ((m0 : V) 0 / (m : V) 0)
    have hN' : (m0 : V) 0 ≤ N * (m : V) 0 := by rwa [div_le_iff₀ hpos] at hN
    have ht := sub_mem_of_sv0 (N • (m : V)) m0 (by rw [sv_nsmul, hF]; ring) hm0s'.2
      (by rw [Pi.smul_apply, nsmul_eq_mul]; exact hN')
    exact arch Q m0 m ⟨_, ht⟩ N hXw rfl
  · exact h1 ((X_mem_I _ _ m).2 hF)

end

end OMACE
namespace OMACE

open AddMonoidAlgebra

noncomputable section

def pr (F : V → Prop) (hF : IsFace F) : PrimeSpectrum A := ⟨I F hF, I_prime F hF⟩

theorem I_lt (F F' : V → Prop) (hF : IsFace F) (hF' : IsFace F') (h : ∀ v, F' v → F v)
    (m : M) (hm : F m) (hm' : ¬ F' m) : pr F hF < pr F' hF' := by
  refine lt_of_le_not_ge (I_anti F' F hF' hF h) ?_
  intro hle
  exact (X_mem_I F hF m).1 (hle ((X_mem_I F' hF' m).2 hm')) hm

theorem mkM (a b c : ℚ) (h : memM (vec a b c)) : ∃ m : M, (m : V) = vec a b c := ⟨⟨_, h⟩, rfl⟩

theorem lt_0X : pr Ftop hFtop < pr FX hFX := by
  obtain ⟨m, hm⟩ := mkM 1 0 0 e1_mem
  exact I_lt _ _ _ _ (fun _ _ => trivial) m trivial (by simp [FX, hm])

theorem lt_X2 : pr FX hFX < pr F2 hF2 := by
  obtain ⟨m, hm⟩ := mkM 0 1 0 (Or.inl ⟨rfl, by simp, by simp⟩)
  exact I_lt _ _ _ _ (fun v h => h.1) m (by simp [FX, hm]) (by simp [F2, hm])

theorem lt_2m : pr F2 hF2 < pr F0 hF0 := by
  obtain ⟨m, hm⟩ := mkM 0 0 1 (Or.inl ⟨rfl, by simp, by simp⟩)
  refine I_lt _ _ _ _ (fun v h => ⟨h.1, (sv_eq_zero h.2).1⟩) m (by simp [F2, hm]) ?_
  simp [F0, hm, sv]

theorem lt_01 : pr Ftop hFtop < pr F1 hF1 := by
  obtain ⟨m, hm⟩ := mkM 0 1 0 (Or.inl ⟨rfl, by simp, by simp⟩)
  exact I_lt _ _ _ _ (fun _ _ => trivial) m trivial (by simp [F1, hm, sv])

theorem lt_1m : pr F1 hF1 < pr F0 hF0 := by
  obtain ⟨m, hm⟩ := mkM 1 0 0 e1_mem
  exact I_lt _ _ _ _ (fun v h => h.2) m (by simp [F1, hm, sv]) (by simp [F0, hm])

theorem chain3 {α : Type*} [PartialOrder α] (a b c : α) (h1 : a ≤ b) (h2 : b ≤ c) :
    IsChain (· ≤ ·) ({a, b, c} : Set α) := by
  intro x hx y hy _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  have h3 := h1.trans h2
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | exact Or.inl le_rfl | exact Or.inl (by assumption) | exact Or.inr (by assumption)

theorem chain4 {α : Type*} [PartialOrder α] (a b c d : α) (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d) :
    IsChain (· ≤ ·) ({a, b, c, d} : Set α) := by
  intro x hx y hy _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  have h4 := h1.trans h2
  have h5 := h2.trans h3
  have h6 := h4.trans h3
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    first | exact Or.inl le_rfl | exact Or.inl (by assumption) | exact Or.inr (by assumption)

end

end OMACE

open OMACE in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_212537.main) := by
  intro h
  have hle : pr Ftop hFtop ≤ pr F0 hF0 := (lt_01.trans lt_1m).le
  obtain ⟨n, hn⟩ := h ℚ OMAGD.ucQ 3 OMACE.M (pr Ftop hFtop) (pr F0 hF0) hle
  let a : Set.Icc (pr Ftop hFtop) (pr F0 hF0) := ⟨_, le_rfl, hle⟩
  let z : Set.Icc (pr Ftop hFtop) (pr F0 hF0) := ⟨_, hle, le_rfl⟩
  let b : Set.Icc (pr Ftop hFtop) (pr F0 hF0) := ⟨_, lt_01.le, lt_1m.le⟩
  let x1 : Set.Icc (pr Ftop hFtop) (pr F0 hF0) := ⟨_, lt_0X.le, (lt_X2.trans lt_2m).le⟩
  let x2 : Set.Icc (pr Ftop hFtop) (pr F0 hF0) := ⟨_, (lt_0X.trans lt_X2).le, lt_2m.le⟩
  have hab : a < b := lt_01
  have hbz : b < z := lt_1m
  have haz : a < z := hab.trans hbz
  have ha1 : a < x1 := lt_0X
  have h12 : x1 < x2 := lt_X2
  have h2z : x2 < z := lt_2m
  have ha2 := ha1.trans h12
  have h1z := h12.trans h2z
  -- short maximal chain
  have hmax : IsMaxChain (· ≤ ·) ({a, b, z} : Set _) := by
    constructor
    · exact chain3 a b z hab.le hbz.le
    · intro t ht hsub
      apply Set.Subset.antisymm hsub
      intro x hx
      have hbt : b ∈ t := hsub (by simp)
      by_cases hxb : x = b
      · rw [hxb]; simp
      rcases ht hx hbt hxb with hxb' | hxb'
      · by_cases hxa : x.1.asIdeal ≤ I Ftop hFtop
        · have : x = a := le_antisymm hxa x.2.1
          rw [this]; simp
        · have := lemma_b x.1.asIdeal hxb' hxa
          exact absurd (le_antisymm hxb' this) hxb
      · by_cases hx1 : x.1.asIdeal ≤ I F1 hF1
        · exact absurd (le_antisymm (show x ≤ b from hx1) hxb') hxb
        · have := lemma_a x.1.asIdeal x.2.2 hxb' hx1
          have : x = z := le_antisymm x.2.2 this
          rw [this]; simp
  have h3 : ({a, b, z} : Set _).encard = 3 :=
    Set.encard_eq_three.2 ⟨a, b, z, hab.ne, haz.ne, hbz.ne, rfl⟩
  have hn3 : (n : ℕ∞) = 3 := (hn _ hmax).symm.trans h3
  -- long chain
  have hch : IsChain (· ≤ ·) ({a, x1, x2, z} : Set _) :=
    chain4 a x1 x2 z ha1.le h12.le h2z.le
  obtain ⟨c, hc, hsub⟩ := hch.exists_maxChain
  have h4 : ({a, x1, x2, z} : Set _).encard = 4 := by
    rw [Set.encard_insert_of_notMem, Set.encard_eq_three.2 ⟨x1, x2, z, h12.ne, h1z.ne, h2z.ne, rfl⟩]
    · rfl
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨ha1.ne, ha2.ne, haz.ne⟩
  have := Set.encard_le_encard hsub
  rw [h4, hn c hc, hn3] at this
  exact absurd this (by decide)

import OMAStatements.S_mo_325174
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.RingHom.FiniteType
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic


-- Crux. For every field k, every n : ℕ with 2 ≤ n, and every K : ℕ with 1 ≤ K,
-- there exists an ideal I of A = MvPolynomial (Fin (K * (K + 1) + (n - 2))) k
-- such that I.IsPrime, I.height = (n : ℕ), and
-- ((K : ℕ) : WithBot ℕ∞) ≤ OMA.S_mo_325174.maxBlowupFiberDim A I.
-- Use a generic K by K+1 matrix. The rank-deficient locus contains every
-- zero-row locus, so every monomial of a vanishing polynomial meets every row.
-- At t times a matrix consisting of the identity and one free column, a
-- maximal minor specializes to t^K, and the replaced-column minors give the
-- free column coordinates after division and reduction modulo t.

open OMA.S_mo_325174
open scoped nonZeroDivisors
open MvPolynomial

noncomputable section

private def chartElt {A : Type*} [CommRing A] [IsDomain A] {I : Ideal A}
    {a b : A} (hb : b ∈ I) : blowupChart A I a :=
  ⟨algebraMap A (FractionRing A) b / algebraMap A (FractionRing A) a,
    Algebra.subset_adjoin ⟨b, hb, rfl⟩⟩

private theorem chartElt_mul {A : Type*} [CommRing A] [IsDomain A] {I : Ideal A}
    {a b : A} (ha : a ≠ 0) (hb : b ∈ I) :
    algebraMap A (blowupChart A I a) a * chartElt (a := a) hb =
      algebraMap A (blowupChart A I a) b := by
  apply Subtype.ext
  change algebraMap A (FractionRing A) a *
    (algebraMap A (FractionRing A) b / algebraMap A (FractionRing A) a) = _
  have hn := (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).2 ha
  change _ = algebraMap A (FractionRing A) b
  rw [mul_comm, div_mul_cancel₀ _ hn]

private def chartExtend {A B : Type*} [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] {I : Ideal A} {a : A} (ha : a ≠ 0)
    (f : A →+* B) (hfa : f a ≠ 0) (hdiv : ∀ b ∈ I, f a ∣ f b) :
    {g : blowupChart A I a →+* B // ∀ b, g (algebraMap A (blowupChart A I a) b) = f b} := by
  let L := Localization.Away a
  let i : L →+* FractionRing A :=
    IsLocalization.Away.lift a (isUnit_iff_ne_zero.mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).2 ha))
  let j : L →+* FractionRing B :=
    IsLocalization.Away.lift a (g := (algebraMap B (FractionRing B)).comp f)
      (isUnit_iff_ne_zero.mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective B (FractionRing B))).2 hfa :
        algebraMap B (FractionRing B) (f a) ≠ 0))
  have hi : ∀ b : A, i (algebraMap A L b) = algebraMap A (FractionRing A) b :=
    IsLocalization.Away.lift_eq a _
  have hj : ∀ b : A, j (algebraMap A L b) = algebraMap B (FractionRing B) (f b) :=
    IsLocalization.Away.lift_eq a _
  have h_inj : Function.Injective i := by
    apply (injective_iff_map_eq_zero i).2
    intro x hx
    obtain ⟨⟨b, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers a) x
    have hxb : i (algebraMap A L b) = 0 := by
      rw [← hs, map_mul, hx, zero_mul]
    rw [hi, map_eq_zero_iff _ (IsFractionRing.injective A (FractionRing A))] at hxb
    apply (IsLocalization.map_units L s).mul_left_cancel
    rw [mul_comm _ x, hs, hxb, map_zero, mul_zero]
  let S := (algebraMap B (FractionRing B)).range
  let T : Subring L := S.comap j
  let e : T ≃+* (T.map i : Subring (FractionRing A)) :=
    RingEquiv.ofBijective ((i.comp T.subtype).codRestrict (T.map i)
      (fun x => ⟨x, x.property, rfl⟩))
      ⟨fun _ _ h => Subtype.ext (h_inj (congrArg Subtype.val h)), by
        rintro ⟨_, x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩⟩
  let eB : B ≃+* S := RingEquiv.ofBijective ((algebraMap B (FractionRing B)).codRestrict S
    (fun b => ⟨b, rfl⟩))
    ⟨fun _ _ h => IsFractionRing.injective B (FractionRing B) (congrArg Subtype.val h), by
      rintro ⟨_, b, rfl⟩
      exact ⟨b, rfl⟩⟩
  have hc : (blowupChart A I a).toSubring ≤ T.map i := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨b, hb, rfl⟩ := hy
      let z : L := algebraMap A L b * IsLocalization.Away.invSelf a
      have hz : algebraMap A L a * z = algebraMap A L b := by
        dsimp [z]
        rw [mul_left_comm, IsLocalization.Away.mul_invSelf, mul_one]
      have hiz : i z = algebraMap A (FractionRing A) b / algebraMap A (FractionRing A) a := by
        apply (eq_div_iff ((map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).2 ha)).2
        rw [mul_comm, ← hi, ← map_mul, hz, hi]
      obtain ⟨c, hc⟩ := hdiv b hb
      have hjz : j z = algebraMap B (FractionRing B) c := by
        apply mul_left_cancel₀ (a := algebraMap B (FractionRing B) (f a))
          ((map_ne_zero_iff _ (IsFractionRing.injective B (FractionRing B))).2 hfa)
        rw [← hj, ← map_mul, hz, hj, hc, map_mul, hj]
      exact ⟨z, ⟨c, hjz.symm⟩, hiz⟩
    | algebraMap b => exact ⟨algebraMap A L b, ⟨f b, (hj b).symm⟩, hi b⟩
    | add x y _ _ hx hy => exact (T.map i).add_mem hx hy
    | mul x y _ _ hx hy => exact (T.map i).mul_mem hx hy
  let j' : T →+* S := (j.comp T.subtype).codRestrict S (fun x => x.property)
  refine ⟨eB.symm.toRingHom.comp (j'.comp (e.symm.toRingHom.comp (Subring.inclusion hc))),
    fun b => ?_⟩
  change eB.symm (j' (e.symm (Subring.inclusion hc
    (algebraMap A (blowupChart A I a) b)))) = _
  apply (RingEquiv.symm_apply_eq eB).2
  let p : T := ⟨algebraMap A L b, ⟨f b, (hj b).symm⟩⟩
  have hp : e.symm (Subring.inclusion hc (algebraMap A (blowupChart A I a) b)) = p := by
    apply (RingEquiv.symm_apply_eq e).2
    apply Subtype.ext
    exact (hi b).symm
  rw [hp]
  exact Subtype.ext (hj b)

private theorem lowerChart {k A σ : Type} [Field k] [CommRing A] [IsDomain A]
    [Finite σ] {I m : Ideal A} {a : A} (ha : a ≠ 0)
    (f : A →+* Polynomial (MvPolynomial σ k)) (l : ℕ)
    (hfa : f a = Polynomial.X ^ l)
    (hb : ∀ b ∈ I, Polynomial.X ^ l ∣ f b)
    (hzero : ∀ x ∈ m, Polynomial.eval 0 (f x) = 0)
    (hs : ∀ c : k, ∃ x, f x = Polynomial.C (MvPolynomial.C c))
    (hv : ∀ v : σ, ∃ b ∈ I, f b = Polynomial.X ^ l * Polynomial.C (MvPolynomial.X v)) :
    ((Nat.card σ : ℕ) : WithBot ℕ∞) ≤ chartFiberDim A I m a := by
  let h : blowupChart A I a →+* Polynomial (MvPolynomial σ k) :=
    (chartExtend ha f (hfa ▸ pow_ne_zero _ Polynomial.X_ne_zero)
      (fun b hb' => hfa ▸ hb b hb')).1
  have hbase : ∀ b, h (algebraMap A (blowupChart A I a) b) = f b :=
    (chartExtend ha f _ _).2
  let g := (Polynomial.evalRingHom (0 : MvPolynomial σ k)).comp h
  have hC : ∀ c : k, C c ∈ g.range := by
    intro c
    obtain ⟨x, hx⟩ := hs c
    refine ⟨algebraMap A (blowupChart A I a) x, ?_⟩
    simp [g, hbase, hx]
  have hX : ∀ v : σ, X v ∈ g.range := by
    intro v
    obtain ⟨b, hb', he⟩ := hv v
    have hh := congrArg h (chartElt_mul ha hb')
    change h (_ * _) = h _ at hh
    rw [map_mul, hbase, hbase, hfa, he] at hh
    have he' := mul_left_cancel₀ (pow_ne_zero l Polynomial.X_ne_zero) hh
    exact ⟨chartElt (a := a) hb', by simp [g, he']⟩
  have hg : Function.Surjective g := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => exact hC c
    | add p q hp hq => exact g.range.add_mem hp hq
    | mul_X p v hp => exact g.range.mul_mem hp (hX v)
  let m' := Ideal.map (algebraMap A (blowupChart A I a)) m
  have hker : m' ≤ RingHom.ker g := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    change g (algebraMap A (blowupChart A I a) x) = 0
    simpa [g, hbase] using hzero x hx
  let q : ((blowupChart A I a) ⧸ m') →+* MvPolynomial σ k := Ideal.Quotient.lift m' g hker
  have hq : Function.Surjective q := Ideal.Quotient.lift_surjective_of_surjective m' hker hg
  have hh := ringKrullDim_le_of_surjective (R := (blowupChart A I a) ⧸ m')
    (S := MvPolynomial σ k) q hq
  simpa [chartFiberDim, m', ringKrullDim_eq_zero_of_field] using hh

private theorem dimFromSucc {x : WithBot ℕ∞} {r : ℕ}
    (h : x + 1 ≤ (r : WithBot ℕ∞)) :
    x ≤ ((r - 1 : ℕ) : WithBot ℕ∞) := by
  cases r with
  | zero =>
    have hx := (ENat.WithBot.add_one_le_zero_iff x).mp (by simpa using h)
    simp [hx]
  | succ r =>
    apply ENat.WithBot.lt_add_one_iff.mp
    simpa [Nat.cast_succ] using (ENat.WithBot.add_one_le_natCast_iff.mp h)

private theorem localBound (A : Type) [CommRing A] [IsDomain A]
    (I m : Ideal A) [m.IsMaximal] (r : ℕ) (hl : IsLocallyGeneratedBy A I m r) :
    blowupFiberDim A I m ≤ ((r - 1 : ℕ) : WithBot ℕ∞) := by
  classical
  obtain ⟨s, hs, hsI, hspan⟩ := hl
  refine iSup_le fun a => iSup_le fun haI => iSup_le fun ha => ?_
  let D := blowupChart A I a
  let J := Ideal.map (algebraMap A D) m
  let Q := D ⧸ J
  let q : D →+* Q := Ideal.Quotient.mk J
  let E := A ⧸ m
  let pi : A →+* E := Ideal.Quotient.mk m
  letI : Field E := Ideal.Quotient.field m
  let ρ : E →+* Q := Ideal.Quotient.lift m (q.comp (algebraMap A D)) (by
    intro x hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx))
  letI : Algebra E Q := @RingHom.toAlgebra E Q (Ideal.Quotient.commSemiring m) (Ideal.Quotient.commSemiring J) ρ
  let v : s → D := fun i => chartElt (a := a) (hsI i.property)
  let f : MvPolynomial s E →ₐ[E] Q := aeval fun i => q (v i)
  have hρ : ∀ u : A, algebraMap E Q (pi u) = q (algebraMap A D u) := fun _ => rfl
  have hgen : ∀ b (hb : b ∈ I), ∃ p : MvPolynomial s E,
      f p = q (chartElt (a := a) hb) ∧ constantCoeff p = 0 := by
    intro b hb
    obtain ⟨u, hu, huv⟩ := hspan b hb
    have hrange : Set.range (fun i : s => (i : A)) = (s : Set A) := by ext; simp
    rw [← hrange, Ideal.mem_span_range_iff_exists_fun] at huv
    obtain ⟨c, hc⟩ := huv
    let M := algebraMap A D
    have hc' : ∑ i : s, M (c i) * v i = M u * chartElt (a := a) hb := by
      apply mul_left_cancel₀ (a := M a)
      · intro h
        exact ha ((map_eq_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mp
          (congrArg Subtype.val h))
      rw [Finset.mul_sum, mul_left_comm _ (M u), chartElt_mul ha hb, ← map_mul]
      calc
        _ = ∑ i : s, M (c i * (i : A)) := by
          apply Finset.sum_congr rfl
          intro i _
          have hvi : M a * v i = M (i : A) := chartElt_mul ha (hsI i.property)
          rw [mul_left_comm, hvi, ← map_mul]
        _ = _ := by rw [← map_sum, hc]
    have hq := congrArg q hc'
    simp only [map_sum, map_mul] at hq
    change (∑ i : s, q (algebraMap A D (c i)) * q (v i)) =
      q (algebraMap A D u) * q (chartElt (a := a) hb) at hq
    simp_rw [← hρ] at hq
    have hu' : pi u ≠ 0 := fun hz => hu (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    refine ⟨C ((pi u)⁻¹) * ∑ i : s, C (pi (c i)) * X i, ?_, by simp⟩
    simp only [map_mul, map_sum, aeval_C, aeval_X, f]
    change algebraMap E Q ((pi u)⁻¹) *
      (∑ i : s, algebraMap E Q (pi (c i)) * q (v i)) = _
    rw [hq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hu', map_one, one_mul]
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hb := b.property
    generalize he : b.val = z at hb
    subst z
    have h : ∀ z (hz : z ∈ blowupChart A I a),
        q ⟨z, hz⟩ ∈ f.range := by
      intro z hz
      induction hz using Algebra.adjoin_induction with
      | mem z hz =>
        obtain ⟨c, hc, rfl⟩ := hz
        obtain ⟨p, hp, _⟩ := hgen c hc
        exact ⟨p, hp⟩
      | algebraMap u => exact ⟨C (pi u), (aeval_C _ _).trans (hρ u)⟩
      | add z w hz hw hz' hw' => exact f.range.add_mem hz' hw'
      | mul z w hz hw hz' hw' => exact f.range.mul_mem hz' hw'
    exact h b.val hb
  obtain ⟨p, hp, hp0⟩ := hgen a haI
  have hp1 : chartElt (a := a) haI = 1 := by
    apply Subtype.ext
    exact div_self ((map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).2 ha)
  have hpne : 1 - p ≠ 0 := by
    intro hz
    have hc := congrArg constantCoeff hz
    simpa [hp0] using hc
  have hpq : f (1 - p) = 0 := by rw [map_sub, map_one, hp, hp1, map_one, sub_self]
  have hd := ringKrullDim_succ_le_of_surjective (R := MvPolynomial s E) (S := Q)
    f.toRingHom hf (mem_nonZeroDivisors_iff_ne_zero.mpr hpne) hpq
  have hdim : ringKrullDim Q + 1 ≤ (r : WithBot ℕ∞) := by
    apply hd.trans
    simpa [ringKrullDim_eq_zero_of_field] using
      (show (s.card : WithBot ℕ∞) ≤ r by exact_mod_cast hs)
  exact dimFromSucc hdim

private theorem localObstruction (A : Type) [CommRing A] [IsDomain A]
    (I m : Ideal A) [m.IsMaximal] (r : ℕ)
    (hh : (r : WithBot ℕ∞) ≤ blowupFiberDim A I m) :
    ¬ IsLocallyGeneratedBy A I m r := by
  intro hl
  cases r with
  | zero =>
    obtain ⟨s, hz, _, hspan⟩ := hl
    have hs : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hz)
    have hI : I = ⊥ := by
      refine eq_bot_iff.mpr fun b hb => ?_
      obtain ⟨u, hu, hub⟩ := hspan b hb
      have hu0 : u ≠ 0 := fun h => hu (h ▸ m.zero_mem)
      simp [hs, hu0] at hub
      simpa using hub
    have hz' : blowupFiberDim A I m = ⊥ := by
      simp [blowupFiberDim, hI, Ideal.mem_bot]
    simpa [hz'] using hh
  | succ r =>
    have h := hh.trans (localBound A I m _ hl)
    have hn : ¬ (r + 1 : ℕ) ≤ r := by omega
    exact hn (by exact_mod_cast h)

private theorem ufdBound (A : Type) [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] (I : Ideal A) [I.IsPrime] (hI : I.height = 1) :
    maxBlowupFiberDim A I ≤ (0 : WithBot ℕ∞) := by
  classical
  haveI : I.IsPrincipal := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hI
  obtain ⟨a, ha⟩ := Submodule.IsPrincipal.principal I
  have ha' : I = Ideal.span ({a} : Set A) := ha
  refine iSup_le fun m => iSup_le fun hm => ?_
  haveI : m.IsMaximal := hm
  have h : IsLocallyGeneratedBy A I m 1 := by
    refine ⟨{a}, by simp, ?_, ?_⟩
    · intro b hb
      rw [ha']
      exact Ideal.subset_span (by simpa using hb)
    · intro b hb
      refine ⟨1, hm.ne_top ∘ (Ideal.eq_top_iff_one m).mpr, ?_⟩
      simpa [← ha'] using hb
  simpa using localBound A I m 1 h

private theorem integralDim {R S : Type} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] [FaithfulSMul R S] :
    ringKrullDim S = ringKrullDim R := by
  apply le_antisymm
  · exact Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S))
      (fun p q h => Ideal.IsIntegral.comap_lt_comap h)
  · change Order.krullDim (PrimeSpectrum R) ≤ _
    unfold Order.krullDim
    refine iSup_le fun l => ?_
    obtain ⟨P, _, hP, hP'⟩ := Ideal.exists_ideal_over_prime_of_isIntegral l.head.asIdeal
      (⊥ : Ideal S) (by simp [← RingHom.ker_eq_comap_bot])
    letI : P.IsPrime := hP
    letI : P.LiesOver l.head.asIdeal := ⟨hP'.symm⟩
    obtain ⟨L, hL, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
    rw [← hL]
    exact le_sSup ⟨L, rfl⟩

private theorem trdegIntegral (k R S : Type) [Field k]
    [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
    [FaithfulSMul R S] [Algebra.IsAlgebraic R S] :
    Algebra.trdeg k S = Algebra.trdeg k R := by
  rw [← trdeg_add_eq k R (A := S), (trdeg_eq_zero (R := R) (A := S)), add_zero]

private theorem dimFiniteType (k A : Type) [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] :
    ∃ d : ℕ, ringKrullDim A = (d : WithBot ℕ∞) ∧ Algebra.trdeg k A = (d : Cardinal) := by
  obtain ⟨d, f, hfi, hf⟩ := exists_integral_inj_algHom_of_fg k A
  let R := MvPolynomial (Fin d) k
  letI : Algebra R A := f.toRingHom.toAlgebra
  letI : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  letI : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).2 hfi
  letI : Algebra.IsIntegral R A := ⟨hf⟩
  letI : Algebra.IsAlgebraic R A := Algebra.IsIntegral.isAlgebraic
  refine ⟨d, ?_, ?_⟩
  · rw [integralDim (R := R), MvPolynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin]
  · rw [trdegIntegral k R A, MvPolynomial.trdeg_of_isDomain]
    simp

private theorem dimMono (k R S : Type) [Field k] [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [Algebra k R] [Algebra k S]
    [Algebra.FiniteType k R] [Algebra.FiniteType k S]
    (f : R →ₐ[k] S) (hf : Function.Injective f) : ringKrullDim R ≤ ringKrullDim S := by
  obtain ⟨r, hr, htr⟩ := dimFiniteType k R
  obtain ⟨s, hs, hts⟩ := dimFiniteType k S
  have hh := trdeg_le_of_injective f hf
  rw [htr, hts] at hh
  rw [hr, hs]
  exact_mod_cast (show r ≤ s by exact_mod_cast hh)

private theorem chartFiniteType (A : Type) [CommRing A] [IsDomain A]
    [IsNoetherianRing A] (I : Ideal A) {a : A} (ha : a ≠ 0) :
    Algebra.FiniteType A (blowupChart A I a) := by
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
  have hs' : Ideal.span (s : Set A) = I := hs
  let g : s → FractionRing A := fun i =>
    algebraMap A (FractionRing A) (i : A) / algebraMap A (FractionRing A) a
  have he : blowupChart A I a = Algebra.adjoin A (Set.range g) := by
    apply le_antisymm
    · apply Algebra.adjoin_le
      rintro _ ⟨b, hb, rfl⟩
      have hr : Set.range (fun i : s => (i : A)) = (s : Set A) := by ext x; exact ⟨fun ⟨i, hi⟩ => hi ▸ i.property, fun h => ⟨⟨x, h⟩, rfl⟩⟩
      have hb' : b ∈ Ideal.span (Set.range (fun i : s => (i : A))) := by
        rwa [hr, hs']
      obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hb'
      have heq : algebraMap A (FractionRing A) b / algebraMap A (FractionRing A) a =
          ∑ i : s, algebraMap A (FractionRing A) (c i) * g i := by
        simp only [g, ← mul_div_assoc, ← map_mul]
        simp only [div_eq_mul_inv]
        rw [← Finset.sum_mul, ← map_sum, hc]
      rw [heq]
      exact Subalgebra.sum_mem _ fun i hi => Subalgebra.mul_mem _
        (Subalgebra.algebraMap_mem _ (c i)) (Algebra.subset_adjoin (Set.mem_range_self i))
    · apply Algebra.adjoin_le
      rintro _ ⟨i, rfl⟩
      exact Algebra.subset_adjoin ⟨_, hs' ▸ Ideal.subset_span i.property, rfl⟩
  rw [he]
  exact Algebra.FiniteType.adjoin_of_finite (Set.finite_range g)

private theorem chartDim (k A : Type) [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] (I : Ideal A) {a : A} (ha : a ≠ 0) :
    ringKrullDim (blowupChart A I a) ≤ ringKrullDim A := by
  let L := FractionRing A
  let D := blowupChart A I a
  let Dk := D.restrictScalars k
  letI alg : Algebra k D := Subalgebra.algebra Dk
  letI : @IsScalarTower k A D _ _ alg.toSMul := IsScalarTower.of_algebraMap_eq'
    (R := k) (S := A) (A := D) rfl
  letI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  letI : Algebra.FiniteType A D := chartFiniteType A I ha
  letI : Algebra.FiniteType k D := Algebra.FiniteType.trans (R := k) (S := A)
    (inferInstance : Algebra.FiniteType k A) (inferInstance : Algebra.FiniteType A D)
  have htr : Algebra.trdeg k D ≤ Algebra.trdeg k L :=
    trdeg_le_of_injective Dk.val Subtype.val_injective
  letI : Algebra.IsAlgebraic A L := IsLocalization.isAlgebraic L A⁰
  rw [trdegIntegral k A L] at htr
  obtain ⟨j, hj, ht⟩ := dimFiniteType k D
  obtain ⟨d, hd, ht'⟩ := dimFiniteType k A
  rw [ht, ht'] at htr
  rw [show ringKrullDim (blowupChart A I a) = _ from hj, hd]
  exact_mod_cast (show j ≤ d by exact_mod_cast htr)

private theorem quotientUpper (A D : Type) [CommRing A] [CommRing D] [IsDomain D]
    [Algebra A D] (hinj : Function.Injective (algebraMap A D))
    (m : Ideal A) (hm0 : m ≠ ⊥) (d : ℕ)
    (hd : ringKrullDim D ≤ (d : WithBot ℕ∞)) :
    ringKrullDim (D ⧸ Ideal.map (algebraMap A D) m) ≤ ((d - 1 : ℕ) : WithBot ℕ∞) := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show (m : Submodule A A) ≠ ⊥ from hm0)
  let J : Ideal D := Ideal.map (algebraMap A D) m
  have hxD : algebraMap A D x ≠ 0 := (map_ne_zero_iff _ hinj).mpr hx0
  have hkill : Ideal.Quotient.mk J (algebraMap A D x) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem (algebraMap A D) hx)
  have hnz : algebraMap A D x ∈ D⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr hxD
  have hh : ringKrullDim (D ⧸ J) + 1 ≤ ringKrullDim D :=
    ringKrullDim_succ_le_of_surjective (Ideal.Quotient.mk J)
      (Ideal.Quotient.mk_surjective (I := J)) hnz hkill
  exact dimFromSucc (hh.trans hd)

private theorem chartUpper (A : Type) [CommRing A] [IsDomain A]
    (I m : Ideal A) (hm0 : m ≠ ⊥) (a : A) (d : ℕ)
    (hd : ringKrullDim (blowupChart A I a) ≤ (d : WithBot ℕ∞)) :
    chartFiberDim A I m a ≤ ((d - 1 : ℕ) : WithBot ℕ∞) := by
  let D := blowupChart A I a
  have hinj : Function.Injective (algebraMap A D) := by
    intro b c h
    apply IsFractionRing.injective A (FractionRing A)
    exact congrArg (fun z : D => (z : FractionRing A)) h
  exact quotientUpper A D hinj m hm0 d hd

private theorem upper (k A : Type) [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] (d : ℕ) (hd : ringKrullDim A = (d : WithBot ℕ∞))
    (I : Ideal A) [I.IsPrime] (hI : I ≠ ⊥) :
    maxBlowupFiberDim A I ≤ ((d - 1 : ℕ) : WithBot ℕ∞) := by
  unfold maxBlowupFiberDim blowupFiberDim
  refine iSup_le fun (m : Ideal A) => iSup_le fun hm => iSup_le fun (a : A) =>
    iSup_le fun _ => iSup_le fun ha => ?_
  have hm0 : m ≠ ⊥ := by
    intro h
    subst m
    exact hI ((hm.eq_of_le (show I ≠ ⊤ from Ideal.IsPrime.ne_top') bot_le).symm)
  apply chartUpper A I m hm0 a d
  rw [← hd]
  exact chartDim k A I ha

private theorem addChartLower {A : Type} [CommRing A] [IsDomain A]
    {I m : Ideal A} {a : A} (hm : m.IsMaximal) (haI : a ∈ I) (ha : a ≠ 0) :
    chartFiberDim A I m a ≤ maxBlowupFiberDim A I := by
  unfold maxBlowupFiberDim blowupFiberDim
  exact le_iSup_of_le m (le_iSup_of_le hm (le_iSup_of_le a
    (le_iSup_of_le haI (le_iSup_of_le ha le_rfl))))

private def zeroVars {k σ : Type} [Field k] (P : σ → Prop) [DecidablePred P] :
    MvPolynomial σ k →ₐ[k] MvPolynomial σ k :=
  aeval fun i => if P i then 0 else X i

private theorem zeroVars_ker {k σ : Type} [Field k] (P : σ → Prop) [DecidablePred P] :
    RingHom.ker (zeroVars (k := k) P) = Ideal.span (X '' {i | P i}) := by
  let I : Ideal (MvPolynomial σ k) := Ideal.span (X '' {i | P i})
  apply le_antisymm
  · let f : MvPolynomial σ k →ₐ[k] (MvPolynomial σ k ⧸ I) := Ideal.Quotient.mkₐ k I
    have h : f.comp (zeroVars P) = f := by
      apply MvPolynomial.algHom_ext
      intro i
      by_cases hi : P i
      · simpa [zeroVars, hi, f] using (Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.subset_span ⟨i, hi, rfl⟩ : X i ∈ I)).symm
      · simp [zeroVars, hi]
    intro b hb
    have he := DFunLike.congr_fun h b
    change f ((zeroVars P) b) = f b at he
    rw [RingHom.mem_ker.mp hb, map_zero] at he
    exact Ideal.Quotient.eq_zero_iff_mem.mp he.symm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact RingHom.mem_ker.mpr (by simp [zeroVars, show P i from hi])

private theorem originKer (k σ : Type) [Field k] :
    Ideal.span (Set.range (X : σ → MvPolynomial σ k)) =
      RingHom.ker (constantCoeff : MvPolynomial σ k →+* k) := by
  have h : (zeroVars (k := k) (fun _ : σ => True)).toRingHom =
      (C : k →+* MvPolynomial σ k).comp constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [zeroVars]
    · intro i
      simp [zeroVars]
  have h' := zeroVars_ker (k := k) (fun _ : σ => True)
  rw [show X '' {i : σ | True} = Set.range (X : σ → MvPolynomial σ k) by ext; simp] at h'
  rw [← h']
  change RingHom.ker (zeroVars (k := k) (fun _ : σ => True)).toRingHom = _
  rw [h]
  ext p
  simp [RingHom.mem_ker, C_eq_zero]

private theorem originHeight (k : Type) [Field k] (d : ℕ) :
    (Ideal.span (Set.range (X : Fin d → MvPolynomial (Fin d) k))).height = (d : ℕ) := by
  classical
  let A := MvPolynomial (Fin d) k
  let P : ℕ → PrimeSpectrum A := fun j =>
    ⟨RingHom.ker (zeroVars (k := k) (fun i : Fin d => i.val < j)), RingHom.ker_isPrime _⟩
  let I : Ideal A := Ideal.span (Set.range X)
  have hP : (P d).asIdeal = I := by
    change RingHom.ker (zeroVars (k := k) (fun i : Fin d => i.val < d)) = _
    rw [zeroVars_ker]
    congr 1
    ext x
    simp
  haveI : I.IsPrime := hP ▸ (P d).isPrime
  change I.height = _
  apply le_antisymm
  · have h := Ideal.height_le_ringKrullDim_of_isPrime (I := I)
    have he : ringKrullDim A = (d : WithBot ℕ∞) := by simp [A, ringKrullDim_eq_zero_of_field]
    rw [he] at h
    exact WithBot.coe_le_coe.mp h
  · have hz : StrictMono (fun j : Fin (d+1) => P j.val) := by
      intro i j hij
      change i.val < j.val at hij
      apply lt_of_le_of_ne
      · change (P i.val).asIdeal ≤ (P j.val).asIdeal
        change RingHom.ker (zeroVars (k := k) (fun a : Fin d => a.val < i.val)) ≤
          RingHom.ker (zeroVars (k := k) (fun a : Fin d => a.val < j.val))
        rw [zeroVars_ker, zeroVars_ker]
        exact Ideal.span_mono (Set.image_mono (fun a ha => lt_trans ha hij))
      · intro he
        have hi : i.val < d := by omega
        let v : Fin d := ⟨i.val, hi⟩
        have hmem : X v ∈ (P j.val).asIdeal := RingHom.mem_ker.mpr (by simp [zeroVars, v, hij])
        have hnmem : X v ∉ (P i.val).asIdeal := fun hz =>
          X_ne_zero (R := k) v (by
            change X v ∈ RingHom.ker (zeroVars (k := k) (fun a : Fin d => a.val < i.val)) at hz
            simpa [zeroVars, v] using RingHom.mem_ker.mp hz)
        apply hnmem
        change P i.val = P j.val at he
        rwa [he]
    let ss : LTSeries (PrimeSpectrum A) :=
      ⟨d, (fun j => P j.val), fun j => hz (Fin.castSucc_lt_succ (i := j))⟩
    have h := Order.length_le_height_last (p := ss)
    change (d : ℕ∞) ≤ Order.height (P d) at h
    rw [← (P d).height_eq_orderHeight] at h
    exact hP ▸ h

private theorem origin (k : Type) [Field k] (d : ℕ) (hd : 1 ≤ d) :
    let A := MvPolynomial (Fin d) k
    let I : Ideal A := Ideal.span (Set.range (X : Fin d → A))
    ringKrullDim A = (d : ℕ) ∧ I.IsPrime ∧ I.height = (d : ℕ) ∧
      maxBlowupFiberDim A I = ((d - 1 : ℕ) : WithBot ℕ∞) := by
  classical
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  let A := MvPolynomial (Fin (q+1)) k
  let I : Ideal A := Ideal.span (Set.range X)
  have hdim : ringKrullDim A = (q+1 : ℕ) := by
    simp [A, ringKrullDim_eq_zero_of_field]
  have hker : I = RingHom.ker (constantCoeff : A →+* k) := originKer k (Fin (q+1))
  haveI hm : I.IsMaximal := hker ▸ (RingHom.ker_isMaximal_of_surjective constantCoeff
    (fun c : k => ⟨C c, by simp⟩))
  let a : A := X 0
  have haI : a ∈ I := Ideal.subset_span (Set.mem_range_self 0)
  have ha : a ≠ 0 := X_ne_zero 0
  have hI : I ≠ ⊥ := fun h => ha (by simpa [h, Ideal.mem_bot] using haI)
  refine ⟨hdim, inferInstance, originHeight k _, le_antisymm (upper k A _ hdim I hI) ?_⟩
  let B := MvPolynomial (Fin q) k
  let f : A →ₐ[k] Polynomial B :=
    aeval (Fin.cases Polynomial.X (fun v => Polynomial.X * Polynomial.C (X v)))
  have hf0 : f (X 0) = Polynomial.X := aeval_X _ _
  have hfS : ∀ i : Fin q, f (X i.succ) = Polynomial.X * Polynomial.C (X i) :=
    fun i => aeval_X _ _
  have hb : ∀ b ∈ I, Polynomial.X ^ 1 ∣ f b := by
    have hj : I ≤ Ideal.comap f.toRingHom (Ideal.span {Polynomial.X ^ 1}) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change f (X i) ∈ Ideal.span _
      rw [Ideal.mem_span_singleton]
      refine Fin.cases ?_ (fun v => ?_) i
      · rw [hf0, pow_one]
      · rw [hfS, pow_one]
        exact dvd_mul_right _ _
    exact fun b h => Ideal.mem_span_singleton.mp (hj h)
  have hzero : ∀ b ∈ I, Polynomial.eval 0 (f b) = 0 := by
    intro b h
    obtain ⟨c, hc⟩ := hb b h
    rw [hc]
    simp
  have hs : ∀ c : k, ∃ b, f b = Polynomial.C (C c) := by
    intro c
    exact ⟨C c, by change (aeval _ : A →ₐ[k] Polynomial B) (C c) = _; rw [aeval_C]; rfl⟩
  have hv : ∀ v : Fin q, ∃ b ∈ I, f b = Polynomial.X ^ 1 * Polynomial.C (X v) := by
    intro v
    exact ⟨X v.succ, Ideal.subset_span (Set.mem_range_self v.succ), by rw [hfS, pow_one]⟩
  have hh := lowerChart (I := I) (m := I) ha f.toRingHom 1 (by rw [pow_one]; exact hf0) hb hzero hs hv
  exact (by simpa using hh : (q : WithBot ℕ∞) ≤ chartFiberDim A I I a).trans
    (addChartLower hm haI ha)

private theorem heightMaxPoly (k : Type) [Field k] (d : ℕ) :
    ∀ (m : Ideal (MvPolynomial (Fin d) k)), m.IsMaximal → m.height = (d : ℕ) := by
  induction d with
  | zero =>
    intro m hm
    let e := (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).toRingEquiv
    rw [← e.height_map m, Ideal.eq_bot_of_prime (Ideal.map e m), Ideal.height_bot]
    rfl
  | succ d ih =>
    intro m hm
    let R := MvPolynomial (Fin d) k
    let e := (MvPolynomial.finSuccEquiv k d).toRingEquiv
    let M : Ideal (Polynomial R) := m.map e
    haveI : M.IsMaximal := Ideal.map_isMaximal_of_equiv e
    let p : Ideal R := M.comap Polynomial.C
    have hp : p.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing M
    haveI : M.LiesOver p := ⟨rfl⟩
    rw [← e.height_map m, show m.map e = M from rfl, Polynomial.height_eq_height_add_one p M,
      ih p hp, Nat.cast_succ]

private theorem heightMaxFiniteType (k A : Type) [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] (m : Ideal A) [m.IsMaximal] :
    (m.height : WithBot ℕ∞) = ringKrullDim A := by
  obtain ⟨d, f, hfi, hf⟩ := exists_integral_inj_algHom_of_fg k A
  let R := MvPolynomial (Fin d) k
  letI : Algebra R A := f.toRingHom.toAlgebra
  letI : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).2 hfi
  letI : Algebra.IsIntegral R A := ⟨hf⟩
  let p : Ideal R := m.comap (algebraMap R A)
  have hp : p.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal m
  let P : PrimeSpectrum R := ⟨p, hp.isPrime⟩
  let Q : PrimeSpectrum A := ⟨m, inferInstance⟩
  have hhe : m.height = p.height := by
    change Q.asIdeal.height = P.asIdeal.height
    rw [Q.height_eq_orderHeight, P.height_eq_orderHeight]
    apply le_antisymm
    · exact Order.height_le_height_apply_of_strictMono (PrimeSpectrum.comap (algebraMap R A))
        (fun _ _ h => Ideal.IsIntegral.comap_lt_comap h) Q
    · rw [Order.height_eq_iSup_last_eq P]
      refine iSup_le fun l => iSup_le fun hl => ?_
      haveI : m.LiesOver l.last.asIdeal := ⟨by rw [hl]⟩
      obtain ⟨L, hlen, hlast, _⟩ := Ideal.exists_ltSeries_of_hasGoingDown l m
      rw [← hlen]
      change (L.length : ℕ∞) ≤ Order.height (⟨m, inferInstance⟩ : PrimeSpectrum A)
      rw [← hlast]
      exact Order.length_le_height_last
  rw [hhe, heightMaxPoly k d p hp, integralDim (R := R)]
  simp [R, ringKrullDim_eq_zero_of_field]

private theorem trdegIntegralHom {k R S : Type} [Field k]
    [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [Algebra k R] [Algebra k S]
    (f : R →ₐ[k] S) (hfi : Function.Injective f) (hf : f.IsIntegral) :
    Algebra.trdeg k S = Algebra.trdeg k R := by
  letI : Algebra R S := f.toRingHom.toAlgebra
  letI : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  letI : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hfi
  letI : Algebra.IsIntegral R S := ⟨hf⟩
  exact trdegIntegral k R S

private theorem integralComapStrict {k R S : Type} [Field k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (f : R →ₐ[k] S) (hf : f.IsIntegral)
    {p q : Ideal S} [p.IsPrime] (h : p < q) : p.comap f.toRingHom < q.comap f.toRingHom := by
  letI : Algebra R S := f.toRingHom.toAlgebra
  letI : Algebra.IsIntegral R S := ⟨hf⟩
  exact Ideal.IsIntegral.comap_lt_comap h

set_option maxHeartbeats 1400000 in
private theorem altitude (k A : Type) [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] (p : Ideal A) [p.IsPrime]
    (d c : ℕ) (hd : Algebra.trdeg k A = (d : Cardinal))
    (hc : Algebra.trdeg k (A ⧸ p) = (c : Cardinal)) : p.height = (d - c : ℕ) := by
  classical
  let Q := A ⧸ p
  let π : A →ₐ[k] Q := Ideal.Quotient.mkₐ k p
  have hπ : Function.Surjective π := Ideal.Quotient.mkₐ_surjective k p
  obtain ⟨j, f, hf, hi⟩ := exists_integral_inj_algHom_of_fg k Q
  let R := MvPolynomial (Fin j) k
  choose x hx using fun i : Fin j => hπ (f (X i))
  let g : R →ₐ[k] A := aeval x
  have hfg : π.comp g = f := by
    ext i
    simp [g, hx]
  have hg : Function.Injective g := fun a b h =>
    hf (by simpa only [← hfg, AlgHom.comp_apply] using congrArg π h)
  letI : Algebra R A := g.toRingHom.toAlgebra
  letI : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq' g.comp_algebraMap.symm
  have hj : Algebra.trdeg k R = (c : Cardinal) := (trdegIntegralHom f hf hi).symm.trans hc
  let M := Algebra.algebraMapSubmonoid A (R⁰)
  let F := FractionRing R
  let L := Localization M
  have hM : M ≤ A⁰ := by
    rintro _ ⟨a, ha, rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr
      ((map_ne_zero_iff g hg).mpr (mem_nonZeroDivisors_iff_ne_zero.mp ha))
  letI : IsDomain L := IsLocalization.isDomain_of_le_nonZeroDivisors L hM
  letI : Algebra F L := localizationAlgebra (R⁰) A
  letI : IsScalarTower R F L := isScalarTower_localizationAlgebra (R⁰) A
  letI : IsScalarTower k F L := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k R F, ← IsScalarTower.algebraMap_apply R F L,
      IsScalarTower.algebraMap_apply k R L]
  letI : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).mpr
    (IsLocalization.injective L hM)
  letI : Algebra.IsAlgebraic A L := IsLocalization.isAlgebraic L M
  letI : Algebra.IsAlgebraic R F := IsLocalization.isAlgebraic F (R⁰)
  haveI : Algebra.FiniteType R A := Algebra.FiniteType.of_restrictScalars_finiteType k R A
  letI : IsLocalization (Submonoid.map (algebraMap R A) R⁰) L :=
    show IsLocalization M (Localization M) from inferInstance
  haveI : Algebra.FiniteType F L := by
    apply RingHom.finiteType_algebraMap.mp
    exact RingHom.finiteType_localizationPreserves (algebraMap R A) (R⁰) F L
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  have hdj : ∀ (q : Ideal A), q.IsPrime → Disjoint (M : Set A) (q : Set A) →
      p ≤ q → q = p := by
    intro q hq hqM hpq
    by_contra hqp
    let q' := Ideal.map (Ideal.Quotient.mk p) q
    haveI : q.IsPrime := hq
    have hker : RingHom.ker (Ideal.Quotient.mk p) = p := Ideal.mk_ker
    haveI : q'.IsPrime := Ideal.map_isPrime_of_surjective (f := Ideal.Quotient.mk p)
      Ideal.Quotient.mk_surjective (hker.symm ▸ hpq)
    have hq' : q'.comap (Ideal.Quotient.mk p) = q := by
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
        hker, sup_of_le_left hpq]
    have hb : (⊥ : Ideal Q) < q' := by
      apply bot_lt_iff_ne_bot.mpr
      intro h
      apply hqp
      rw [← hq', h, ← RingHom.ker_eq_comap_bot, hker]
    have hlt := integralComapStrict f hi hb
    have hzero : q'.comap f.toRingHom = ⊥ := by
      apply eq_bot_iff.mpr
      intro a ha
      by_contra hn
      apply Set.disjoint_left.mp hqM (show g a ∈ M from
        ⟨a, mem_nonZeroDivisors_iff_ne_zero.mpr (by simpa using hn), rfl⟩)
      rw [← hq']
      change π (g a) ∈ q'
      exact (DFunLike.congr_fun hfg a).symm ▸ ha
    rw [hzero] at hlt
    exact not_lt_bot hlt
  have hdis : Disjoint (M : Set A) (p : Set A) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨a, ha, rfl⟩ hap
    have he : f a = 0 := (DFunLike.congr_fun hfg a).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr hap)
    exact (mem_nonZeroDivisors_iff_ne_zero.mp ha) ((map_eq_zero_iff f hf).mp he)
  let P := p.map (algebraMap A L)
  have hP : P.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M L p inferInstance hdis
  obtain ⟨N, hN, hPN⟩ := Ideal.exists_le_maximal P hP.ne_top
  let q := N.comap (algebraMap A L)
  have hq : q.IsPrime := hN.isPrime.comap _
  have hqM : Disjoint (M : Set A) (q : Set A) :=
    (IsLocalization.disjoint_under_iff M L N).mpr hN.ne_top
  have heq : q = p := hdj q hq hqM (Ideal.map_le_iff_le_comap.mp hPN)
  haveI : P.IsMaximal := by
    have he : N = P := by
      change N = p.map (algebraMap A L)
      rw [← heq]
      exact (IsLocalization.map_under M L N).symm
    exact he ▸ hN
  obtain ⟨l, hl, ht⟩ := dimFiniteType F L
  have hadd := trdeg_add_eq k F (A := L)
  rw [trdegIntegral k A L, trdegIntegral k R F, hd, hj, ht] at hadd
  have hnat : c + l = d := by exact_mod_cast hadd
  have hp' := heightMaxFiniteType F L P
  rw [IsLocalization.height_map_of_disjoint M p hdis, hl] at hp'
  have hcast : p.height = (l : ℕ) := WithBot.coe_inj.mp hp'
  rw [hcast, show d - c = l by omega]

private theorem trdegEquiv {k A B : Type} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (e : A ≃ₐ[k] B) : Algebra.trdeg k A = Algebra.trdeg k B :=
  le_antisymm (trdeg_le_of_injective e.toAlgHom e.injective)
    (trdeg_le_of_injective e.symm.toAlgHom e.symm.injective)

set_option maxHeartbeats 1200000 in
private theorem smoothExample (k : Type) [Field k] (n : ℕ) (hn : 1 ≤ n) (K : ℕ) :
    ∃ (A : Subalgebra k (MvPolynomial (Fin (K + n + 1)) k)) (I : Ideal A),
      Algebra.FiniteType k A ∧ I.IsPrime ∧ I.height = (n : ℕ) ∧
      Nonempty ((A ⧸ I) ≃ₐ[k] MvPolynomial (Fin (K + 1)) k) ∧
      (K : WithBot ℕ∞) ≤ maxBlowupFiberDim A I := by
  classical
  obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let Y := Fin (K+1)
  let Z := Fin h
  let T := Y ⊕ Option Z
  let N := K + (h+1) + 1
  let P := MvPolynomial (Fin N) k
  let e : T ≃ Fin N := Fintype.equivFinOfCardEq (by
    dsimp [T, Y, Z, N]
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_option]
    omega)
  let y : Y → P := fun i => X (e (Sum.inl i))
  let x : P := X (e (Sum.inr none))
  let z : Z → P := fun i => X (e (Sum.inr (some i)))
  let gen : (Y ⊕ Y) ⊕ Z → P := Sum.elim (Sum.elim y (fun i => x * y i)) z
  let H := aeval (R := k) gen
  let A := H.range
  let G := H.rangeRestrict
  have hG : Function.Surjective G := H.rangeRestrict_surjective
  haveI hft : Algebra.FiniteType k A := Algebra.FiniteType.of_surjective G hG
  let yA : Y → A := fun i => G (X (Sum.inl (Sum.inl i)))
  let wA : Y → A := fun i => G (X (Sum.inl (Sum.inr i)))
  let zA : Z → A := fun i => G (X (Sum.inr i))
  have hy : ∀ i, A.val (yA i) = y i := fun i => aeval_X gen _
  have hw : ∀ i, A.val (wA i) = x * y i := fun i => aeval_X gen _
  have hz : ∀ i, A.val (zA i) = z i := fun i => aeval_X gen _
  let Q := MvPolynomial Y k
  let π₀ : P →ₐ[k] Q := aeval fun j => (e.symm j).elim X (fun _ => 0)
  have hπX : ∀ j : Fin N, π₀ (X j) = (e.symm j).elim (X : Y → Q) (fun _ => 0) :=
    fun j => aeval_X _ _
  let π := π₀.comp A.val
  have hπy : ∀ i, π (yA i) = X i := by
    intro i
    change π₀ (A.val (yA i)) = _
    rw [hy]
    dsimp only [y]
    rw [hπX]
    simp
  have hπw : ∀ i, π (wA i) = 0 := by
    intro i
    change π₀ (A.val (wA i)) = _
    rw [hw, map_mul]
    dsimp only [x]
    rw [hπX]
    simp
  have hπz : ∀ i, π (zA i) = 0 := by
    intro i
    change π₀ (A.val (zA i)) = _
    rw [hz]
    dsimp only [z]
    rw [hπX]
    simp
  let yMap : Q →ₐ[k] A := aeval yA
  have hyMap : π.comp yMap = AlgHom.id k Q := by
    apply MvPolynomial.algHom_ext
    intro i
    change π (yMap (X i)) = X i
    rw [show yMap (X i) = yA i from aeval_X _ _, hπy]
  have hπ : Function.Surjective π := fun p => ⟨yMap p, DFunLike.congr_fun hyMap p⟩
  let I := RingHom.ker π
  haveI hip : I.IsPrime := RingHom.ker_isPrime _
  let eI : (A ⧸ I) ≃ₐ[k] Q := Ideal.quotientKerAlgEquivOfSurjective hπ
  have htc : Algebra.trdeg k (A ⧸ I) = ((K+1 : ℕ) : Cardinal) := by
    rw [trdegEquiv eI, MvPolynomial.trdeg_of_isDomain]
    simp [Q, Y]
  haveI : Algebra.IsAlgebraic A P := by
    have hX : ∀ j : Fin N, IsAlgebraic A (X j : P) := by
      intro j
      obtain ⟨j, rfl⟩ := e.surjective j
      rcases j with i | (_ | i)
      · rw [← show algebraMap A P (yA i) = X (e (.inl i)) from hy i]
        exact isAlgebraic_algebraMap _
      · change IsAlgebraic A x
        refine ⟨Polynomial.C (yA 0) * Polynomial.X - Polynomial.C (wA 0), ?_, ?_⟩
        · intro hzero
          have hco := congrArg (fun p : Polynomial A => p.coeff 1) hzero
          have hy0 : yA 0 = 0 := by simpa [Polynomial.coeff_C_mul] using hco
          exact X_ne_zero _ ((hy 0).symm.trans (congrArg A.val hy0))
        · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
          change A.val (yA 0) * x - A.val (wA 0) = 0
          rw [hy, hw, mul_comm (y 0) x, sub_self]
      · rw [← show algebraMap A P (zA i) = X (e (.inr (some i))) from hz i]
        exact isAlgebraic_algebraMap _
    refine ⟨fun p => ?_⟩
    induction p using MvPolynomial.induction_on with
    | C c => exact isAlgebraic_algebraMap (algebraMap k A c)
    | add p q hp hq => exact hp.add hq
    | mul_X p j hp => exact hp.mul (hX j)
  have htd : Algebra.trdeg k A = (N : Cardinal) := by
    rw [← trdegIntegral k A P, MvPolynomial.trdeg_of_isDomain]
    simp [P]
  have hheight : I.height = (h+1 : ℕ) := by
    rw [altitude k A I N (K+1) htd htc]
    congr 1
    dsimp [N]
    omega
  refine ⟨A, I, hft, hip, hheight, ⟨eI⟩, ?_⟩
  let B := MvPolynomial (Fin K) k
  let ySpec : Y → Polynomial B :=
    Fin.cases Polynomial.X (fun i => Polynomial.X * Polynomial.C (X i))
  let f₀ : P →ₐ[k] Polynomial B := aeval fun j =>
    (e.symm j).elim ySpec (fun v => v.elim Polynomial.X (fun _ => 0))
  have hfX : ∀ j : Fin N, f₀ (X j) =
      (e.symm j).elim ySpec (fun v => v.elim Polynomial.X (fun _ => 0)) := fun j => aeval_X _ _
  let f := f₀.comp A.val
  have hfy : ∀ i, f (yA i) = ySpec i := by
    intro i
    change f₀ (A.val (yA i)) = _
    rw [hy]
    dsimp only [y]
    rw [hfX]
    simp
  have hfw : ∀ i, f (wA i) = Polynomial.X * ySpec i := by
    intro i
    change f₀ (A.val (wA i)) = _
    rw [hw, map_mul]
    dsimp only [x, y]
    rw [hfX, hfX]
    simp
  have hfz : ∀ i, f (zA i) = 0 := by
    intro i
    change f₀ (A.val (zA i)) = _
    rw [hz]
    dsimp only [z]
    rw [hfX]
    simp
  let D : Ideal (Polynomial B) := Ideal.span {Polynomial.X ^ 2}
  let mk := Ideal.Quotient.mkₐ k D
  have hmod : (mk.comp f).comp G = ((mk.comp (aeval ySpec)).comp π).comp G := by
    apply MvPolynomial.algHom_ext
    rintro ((i | i) | i)
    · change mk (f (yA i)) = mk (aeval ySpec (π (yA i)))
      rw [hfy, hπy, aeval_X]
    · change mk (f (wA i)) = mk (aeval ySpec (π (wA i)))
      rw [hfw, hπw, map_zero, map_zero]
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      apply Ideal.mem_span_singleton.mpr
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [ySpec, pow_two]
      · exact ⟨Polynomial.C (X j), by simp [ySpec, pow_two, mul_assoc]⟩
    · change mk (f (zA i)) = mk (aeval ySpec (π (zA i)))
      rw [hfz, hπz, map_zero, map_zero, map_zero]
  have hdiv : ∀ b ∈ I, Polynomial.X ^ 2 ∣ f b := by
    intro b hb
    obtain ⟨p, rfl⟩ := hG b
    have he := DFunLike.congr_fun hmod p
    change mk (f (G p)) = mk (aeval ySpec (π (G p))) at he
    rw [RingHom.mem_ker.mp hb, map_zero, map_zero] at he
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp he)
  let m := RingHom.ker ((constantCoeff : P →+* k).comp A.val.toRingHom)
  have hm : m.IsMaximal := RingHom.ker_isMaximal_of_surjective _ (fun c =>
    ⟨algebraMap k A c, by change constantCoeff (C c : P) = c; exact constantCoeff_C (Fin N) c⟩)
  have hzero : ∀ b ∈ m, Polynomial.eval 0 (f b) = 0 := by
    have he : (Polynomial.evalRingHom (0 : B)).comp f₀.toRingHom =
        (C : k →+* B).comp constantCoeff := by
      apply MvPolynomial.ringHom_ext
      · intro c
        rw [RingHom.comp_apply, RingHom.comp_apply, constantCoeff_C]
        change Polynomial.eval 0 (f₀ (C c)) = C c
        have hh : f₀ (C c) = Polynomial.C (C c) := by
          change (aeval _ : P →ₐ[k] Polynomial B) (C c) = _
          rw [aeval_C]
          rfl
        rw [hh, Polynomial.eval_C]
      · intro j
        rw [RingHom.comp_apply, RingHom.comp_apply, constantCoeff_X, map_zero]
        change Polynomial.eval 0 (f₀ (X j)) = 0
        change Polynomial.eval 0 ((aeval _ : P →ₐ[k] Polynomial B) (X j)) = 0
        rw [aeval_X]
        rcases e.symm j with i | (_ | i)
        · refine Fin.cases ?_ (fun v => ?_) i <;> simp [ySpec]
        · simp
        · simp
    intro b hb
    change ((Polynomial.evalRingHom (0 : B)).comp f₀.toRingHom) (A.val b) = 0
    rw [he, RingHom.comp_apply]
    exact (congrArg (C : k →+* B) (RingHom.mem_ker.mp hb)).trans (map_zero _)
  let a := wA 0
  have haI : a ∈ I := RingHom.mem_ker.mpr (hπw 0)
  have hfa : f a = Polynomial.X ^ 2 := by
    rw [hfw]
    simp [ySpec, pow_two]
  have ha : a ≠ 0 := by
    intro h
    rw [h, map_zero] at hfa
    exact pow_ne_zero _ Polynomial.X_ne_zero hfa.symm
  have hconst : ∀ c : k, ∃ b, f b = Polynomial.C (C c) := by
    intro c
    exact ⟨algebraMap k A c, f.commutes c⟩
  have hcoords : ∀ i : Fin K, ∃ b ∈ I, f b = Polynomial.X ^ 2 * Polynomial.C (X i) := by
    intro i
    refine ⟨wA i.succ, RingHom.mem_ker.mpr (hπw _), ?_⟩
    rw [hfw]
    simp [ySpec, pow_two, mul_assoc]
  have hl := lowerChart ha f.toRingHom 2 hfa hdiv hzero hconst hcoords
  exact (by simpa using hl : (K : WithBot ℕ∞) ≤ chartFiberDim A I m a).trans
    (addChartLower hm haI ha)

private theorem monomialAfterZeroing {k ι : Type} [Field k] [Fintype ι]
    (S : ι → Prop) [DecidablePred S] (d : ι →₀ ℕ) (c : k) :
    aeval (fun i => if S i then (0 : MvPolynomial ι k) else X i) (monomial d c) =
      if ∃ i, S i ∧ d i ≠ 0 then 0 else monomial d c := by
  classical
  split_ifs with h
  · obtain ⟨i, hi, hd⟩ := h
    rw [aeval_monomial, Finsupp.prod_pow]
    have hz : (∏ j, (if S j then (0 : MvPolynomial ι k) else X j) ^ d j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hd])
    rw [hz, mul_zero]
  · have he : ∀ i, (if S i then (0 : MvPolynomial ι k) else X i) ^ d i = X i ^ d i := by
      intro i
      by_cases hi : S i
      · have hz : d i = 0 := by by_contra hh; exact h ⟨i, hi, hh⟩
        simp [hz]
      · simp [hi]
    rw [aeval_monomial, Finsupp.prod_pow]
    simp_rw [he]
    rw [← Finsupp.prod_pow, ← aeval_monomial]
    have he' : aeval (R := k) (X : ι → MvPolynomial ι k) = AlgHom.id _ _ :=
      MvPolynomial.algHom_ext fun i => by simp
    simp [he']

private theorem supportAfterZeroing {k ι : Type} [Field k] [Fintype ι]
    (S : ι → Prop) [DecidablePred S] {p : MvPolynomial ι k}
    (hp : aeval (fun i => if S i then (0 : MvPolynomial ι k) else X i) p = 0)
    {d : ι →₀ ℕ} (hd : d ∈ p.support) : ∃ i, S i ∧ d i ≠ 0 := by
  classical
  by_contra hh
  let f : MvPolynomial ι k →ₐ[k] MvPolynomial ι k :=
    aeval fun i => if S i then 0 else X i
  have hz : f (∑ v ∈ p.support, monomial v (coeff v p)) = 0 := by
    rw [← p.as_sum]
    exact hp
  have ht := congrArg (coeff d) hz
  simp_rw [map_sum, f, monomialAfterZeroing, coeff_sum] at ht
  have hd' : (∑ v ∈ p.support,
      coeff d (if ∃ i, S i ∧ v i ≠ 0 then 0 else monomial v (coeff v p))) = coeff d p := by
    rw [Finset.sum_eq_single d]
    · simp [hh]
    · intro v hv hne
      split_ifs <;> simp [coeff_monomial, hne, Ne.symm hne]
    · exact fun hm => (hm hd).elim
  rw [hd', coeff_zero] at ht
  exact (mem_support_iff.mp hd) ht

private theorem pointScaleDvd {k ι B : Type} [Field k] [Fintype ι]
    [CommRing B] [Algebra k B] (g : ι → B) (p : MvPolynomial ι k) (l : ℕ)
    (hp : ∀ d ∈ p.support, l ≤ ∑ i, d i) :
    Polynomial.X ^ l ∣ aeval (fun i => Polynomial.X * Polynomial.C (g i)) p := by
  classical
  conv_rhs => rw [p.as_sum]
  rw [map_sum]
  apply Finset.dvd_sum
  intro d hd
  rw [aeval_monomial, Finsupp.prod_pow]
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← mul_assoc]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (hp d hd)) _) _

private abbrev Rows (q : ℕ) := Option (Fin q)
private abbrev Cols (q : ℕ) := Option (Rows q)
private abbrev MatrixVars (q : ℕ) := Rows q × Cols q
private abbrev FactorVars (q : ℕ) := (Rows q × Fin q) ⊕ (Fin q × Cols q)
private abbrev MatrixPoly (k : Type) [Field k] (q : ℕ) := MvPolynomial (MatrixVars q) k

private def rankFactor (k : Type) [Field k] (q : ℕ) :
    MatrixPoly k q →ₐ[k] MvPolynomial (FactorVars q) k :=
  aeval fun i => ∑ j : Fin q, X (Sum.inl (i.1, j)) * X (Sum.inr (j, i.2))

private theorem rankFactor_zeroRow {k : Type} [Field k] {q : ℕ}
    (r : Rows q) {p : MatrixPoly k q} (hp : rankFactor k q p = 0) :
    aeval (fun i : MatrixVars q => if i.1 = r then 0 else (X i : MatrixPoly k q)) p = 0 := by
  classical
  let e : Rows q ≃ Rows q := Equiv.swap none r
  let f : MvPolynomial (FactorVars q) k →ₐ[k] MatrixPoly k q := aeval
    (Sum.elim
      (fun i : Rows q × Fin q => if i.1 = e (some i.2) then 1 else 0)
      (fun i : Fin q × Cols q => X (e (some i.1), i.2)))
  have he : e none = r := by simp [e]
  have hcomp : f.comp (rankFactor k q) =
      aeval (fun i : MatrixVars q => if i.1 = r then 0 else (X i : MatrixPoly k q)) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, c⟩
    simp only [f, rankFactor, AlgHom.comp_apply, aeval_X, map_sum, map_mul, Sum.elim_inl,
      Sum.elim_inr]
    obtain ⟨i', rfl⟩ := e.surjective i
    cases i' with
    | none =>
      rw [if_pos he]
      apply Finset.sum_eq_zero
      intro j _
      have hj : e none ≠ e (some j) := fun h => Option.some_ne_none _ ((e.injective h).symm)
      simp [hj]
    | some j =>
      have hj : e (some j) ≠ r := fun h => Option.some_ne_none _ (e.injective (h.trans he.symm))
      rw [if_neg hj, Finset.sum_eq_single j]
      · simp
      · intro b hb hb'
        have hne : e (some j) ≠ e (some b) := fun h => hb' (Option.some.inj (e.injective h)).symm
        simp [hne]
      · simp
  rw [← hcomp, AlgHom.comp_apply, hp, map_zero]

private def genericMinor (k : Type) [Field k] (q : ℕ) (c : Rows q → Cols q) :
    MatrixPoly k q :=
  (Matrix.of fun (i j : Rows q) => X (i, c j)).det

private theorem genericMinor_mem {k : Type} [Field k] {q : ℕ} (c : Rows q → Cols q) :
    genericMinor k q c ∈ RingHom.ker (rankFactor k q) := by
  classical
  let P := MvPolynomial (FactorVars q) k
  let U : Matrix (Rows q) (Rows q) P := Matrix.of fun i j =>
    j.elim 0 (fun j' => X (Sum.inl (i,j')))
  let V : Matrix (Rows q) (Rows q) P := Matrix.of fun i j =>
    i.elim 0 (fun i' => X (Sum.inr (i',c j)))
  have hU : U.det = 0 := Matrix.det_eq_zero_of_column_eq_zero none (by intro i; rfl)
  have he : (rankFactor k q).toRingHom.mapMatrix
      (Matrix.of fun (i j : Rows q) => X (i, c j)) = U * V := by
    ext i j : 1
    simp [rankFactor, U, V, RingHom.mapMatrix_apply, Matrix.mul_apply,
      Fintype.sum_option]
  change rankFactor k q (genericMinor k q c) = 0
  rw [genericMinor, AlgHom.map_det]
  change ((rankFactor k q).toRingHom.mapMatrix _).det = 0
  rw [he, Matrix.det_mul, hU, zero_mul]

private def normEntries (k : Type) [Field k] (q : ℕ) (i : MatrixVars q) :
    MvPolynomial (Rows q) k := by
  classical
  exact i.2.elim (X i.1) (fun j => if i.1 = j then 1 else 0)

private theorem normMinor {k : Type} [Field k] {q : ℕ} (c : Rows q → Cols q)
    (M : Matrix (Rows q) (Rows q) (MvPolynomial (Rows q) k))
    (hm : ∀ i j, normEntries k q (i, c j) = M i j) :
    aeval (fun i => Polynomial.X * Polynomial.C (normEntries k q i)) (genericMinor k q c) =
      Polynomial.X ^ (q + 1) * Polynomial.C M.det := by
  classical
  let f := aeval (R := k) (fun i => Polynomial.X * Polynomial.C (normEntries k q i))
  have he : f.toRingHom.mapMatrix (Matrix.of fun (i j : Rows q) => X (i, c j)) =
      (Polynomial.X : Polynomial (MvPolynomial (Rows q) k)) • Polynomial.C.mapMatrix M := by
    ext i j : 1
    simp [RingHom.mapMatrix_apply, f, hm, smul_eq_mul]
  change f (genericMinor k q c) = _
  rw [genericMinor, AlgHom.map_det]
  change (f.toRingHom.mapMatrix _).det = _
  rw [he, Matrix.det_smul, ← RingHom.map_det]
  simp [Rows]

private theorem detLower (k : Type) [Field k] (q : ℕ) (A : Type)
    [CommRing A] [IsDomain A] [Algebra k A]
    (g : A →ₐ[k] MatrixPoly k q) (hg : Function.Surjective g) :
    ((q + 1 : ℕ) : WithBot ℕ∞) ≤ maxBlowupFiberDim A
      (RingHom.ker (((rankFactor k q).comp g).toRingHom)) := by
  classical
  let I := RingHom.ker (((rankFactor k q).comp g).toRingHom)
  let m := RingHom.ker ((constantCoeff : MatrixPoly k q →+* k).comp g.toRingHom)
  have hcoeff : Function.Surjective (constantCoeff : MatrixPoly k q →+* k) :=
    fun c => ⟨C c, by simp⟩
  have hm : m.IsMaximal := RingHom.ker_isMaximal_of_surjective _ (hcoeff.comp hg)
  let f : MatrixPoly k q →ₐ[k] Polynomial (MvPolynomial (Rows q) k) :=
    aeval fun i => Polynomial.X * Polynomial.C (normEntries k q i)
  let a := genericMinor k q some
  have hfa : f a = Polynomial.X ^ (q + 1) := by
    have h := normMinor (k := k) (q := q) some 1
      (fun i j => by simp [normEntries, Matrix.one_apply])
    simpa [f, a] using h
  have hb : ∀ b ∈ RingHom.ker (rankFactor k q), Polynomial.X ^ (q + 1) ∣ f b := by
    intro p hp
    apply pointScaleDvd _ p
    intro d hd
    rw [Fintype.sum_prod_type]
    have hrow : ∀ r : Rows q, 1 ≤ ∑ c : Cols q, d (r,c) := by
      intro r
      obtain ⟨⟨i,c⟩, hi, hz⟩ := supportAfterZeroing (fun z : MatrixVars q => z.1 = r)
        (rankFactor_zeroRow r (RingHom.mem_ker.mp hp)) hd
      change i = r at hi
      subst i
      exact le_trans (Nat.one_le_iff_ne_zero.mpr hz)
        (Finset.single_le_sum (f := fun c => d (r,c)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c))
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Rows q)))
      (fun r _ => hrow r)
    simpa [Rows] using hsum
  have hzero : ∀ x ∈ RingHom.ker (constantCoeff : MatrixPoly k q →+* k), Polynomial.eval 0 (f x) = 0 := by
    have he : (Polynomial.evalRingHom (0 : MvPolynomial (Rows q) k)).comp f.toRingHom =
        (C : k →+* MvPolynomial (Rows q) k).comp constantCoeff := by
      apply MvPolynomial.ringHom_ext
      · intro c
        rw [RingHom.comp_apply, RingHom.comp_apply, constantCoeff_C]
        change Polynomial.eval 0 (f (C c)) = C c
        have hc : f (C c) = Polynomial.C (C c) := by
          change (aeval _ : MatrixPoly k q →ₐ[k] Polynomial (MvPolynomial (Rows q) k)) (C c) = _
          rw [aeval_C]
          rfl
        rw [hc, Polynomial.eval_C]
      · intro i
        rw [RingHom.comp_apply, RingHom.comp_apply, constantCoeff_X, map_zero]
        change Polynomial.eval 0 (f (X i)) = 0
        change Polynomial.eval 0 ((aeval _ : MatrixPoly k q →ₐ[k] Polynomial (MvPolynomial (Rows q) k)) (X i)) = 0
        rw [aeval_X]
        simp
    intro x hx
    change ((Polynomial.evalRingHom (0 : MvPolynomial (Rows q) k)).comp f.toRingHom) x = 0
    rw [he, RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero]
  have hs : ∀ c : k, ∃ x, f x = Polynomial.C (C c) := by
    intro c
    refine ⟨C c, ?_⟩
    change (aeval _ : MatrixPoly k q →ₐ[k] Polynomial (MvPolynomial (Rows q) k)) (C c) = _
    rw [aeval_C]
    rfl
  have hv : ∀ v : Rows q, ∃ b ∈ RingHom.ker (rankFactor k q),
      f b = Polynomial.X ^ (q + 1) * Polynomial.C (X v) := by
    intro v
    let c : Rows q → Cols q := fun i => if i = v then none else some i
    let M : Matrix (Rows q) (Rows q) (MvPolynomial (Rows q) k) := Matrix.updateCol 1 v X
    refine ⟨genericMinor k q c, genericMinor_mem c, ?_⟩
    have hM : M.det = X v := by
      have hsum : (fun j : Rows q => ∑ i : Rows q,
          (X i : MvPolynomial (Rows q) k) • (1 : Matrix (Rows q) (Rows q) (MvPolynomial (Rows q) k)) j i) = X := by
        funext j
        rw [Finset.sum_eq_single j]
        · simp
        · intro i hi hne
          simp [Matrix.one_apply, hne, Ne.symm hne]
        · simp
      have h := Matrix.det_updateCol_sum
        (1 : Matrix (Rows q) (Rows q) (MvPolynomial (Rows q) k)) v (X : Rows q → MvPolynomial (Rows q) k)
      rw [hsum, Matrix.det_one] at h
      simpa using h
    rw [show f (genericMinor k q c) = _ from normMinor c M (by
      intro i j
      by_cases hj : j = v <;> simp [c, M, hj, normEntries, Matrix.updateCol_apply, Matrix.one_apply]),
      hM]
  obtain ⟨a', ha'⟩ := hg a
  have haI : a' ∈ I := by
    change rankFactor k q (g a') = 0
    rw [ha']
    exact RingHom.mem_ker.mp (genericMinor_mem some)
  have ha0 : a' ≠ 0 := by
    intro hz
    rw [hz, map_zero] at ha'
    rw [← ha', map_zero] at hfa
    exact pow_ne_zero _ Polynomial.X_ne_zero hfa.symm
  let F := f.comp g
  have h := lowerChart (I := I) (m := m) ha0 F.toRingHom (q+1)
    (show f (g a') = _ by rw [ha', hfa])
    (fun b hh => hb (g b) hh) (fun b hh => hzero (g b) hh)
    (by
      intro c
      obtain ⟨b, hb'⟩ := hs c
      obtain ⟨u, rfl⟩ := hg b
      exact ⟨u, hb'⟩)
    (by
      intro v
      obtain ⟨b, hI, hb'⟩ := hv v
      obtain ⟨u, rfl⟩ := hg b
      exact ⟨u, hI, hb'⟩)
  exact (by simpa [Nat.card_eq_fintype_card, Rows] using h :
    ((q + 1 : ℕ) : WithBot ℕ∞) ≤ chartFiberDim A I m a').trans (addChartLower hm haI ha0)

private abbrev RankParams (q : ℕ) := (Fin q × Cols q) ⊕ Fin q

private def normalRank (k : Type) [Field k] (q : ℕ) :
    MatrixPoly k q →ₐ[k] MvPolynomial (RankParams q) k :=
  aeval fun i => i.1.elim
    (∑ j : Fin q, X (Sum.inr j) * X (Sum.inl (j, i.2)))
    (fun j => X (Sum.inl (j, i.2)))

private theorem genericDet (k ι σ : Type) [Field k] [Fintype ι] [DecidableEq ι]
    (s : ι × ι → σ) (hs : Function.Injective s) :
    (Matrix.of fun (i j : ι) => (X (s (i,j)) : MvPolynomial σ k)).det ≠ 0 := by
  classical
  let U := Matrix.of fun (i j : ι) => (X (s (i,j)) : MvPolynomial σ k)
  let f : MvPolynomial σ k →ₐ[k] k := aeval fun a =>
    if a ∈ Set.range (fun i => s (i,i)) then 1 else 0
  have hU : f.toRingHom.mapMatrix U = 1 := by
    ext i j : 1
    change f (X (s (i,j))) = (1 : Matrix ι ι k) i j
    have h : s (i,j) ∈ Set.range (fun i => s (i,i)) ↔ i = j := by
      constructor
      · rintro ⟨v, hv⟩
        have he := hs hv
        exact (congrArg Prod.fst he).symm.trans (congrArg Prod.snd he)
      · rintro rfl
        exact Set.mem_range_self _
    rw [show f (X (s (i,j))) = _ from aeval_X _ _, Matrix.one_apply]
    simp [h]
  intro h
  have h' : f U.det = 0 := by rw [show U.det = 0 from h, map_zero]
  rw [AlgHom.map_det] at h'
  change (f.toRingHom.mapMatrix U).det = 0 at h'
  rw [hU, Matrix.det_one] at h'
  exact one_ne_zero h'

private theorem normalRank_ker (k : Type) [Field k] (q : ℕ) :
    RingHom.ker (normalRank k q) = RingHom.ker (rankFactor k q) := by
  classical
  let P := MvPolynomial (FactorVars q) k
  let N := MvPolynomial (RankParams q) k
  let g : P →ₐ[k] N := aeval (Sum.elim
    (fun i : Rows q × Fin q => i.1.elim (X (Sum.inr i.2)) (fun j => if j = i.2 then 1 else 0))
    (fun i => X (Sum.inl i)))
  have hg : g.comp (rankFactor k q) = normalRank k q := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, c⟩
    change g ((rankFactor k q) (X (i,c))) = normalRank k q (X (i,c))
    rw [show rankFactor k q (X (i,c)) = _ from aeval_X _ _,
      show normalRank k q (X (i,c)) = _ from aeval_X _ _, map_sum]
    have hgL (i : Rows q) (j : Fin q) :
        g (X (Sum.inl (i,j))) = i.elim (X (Sum.inr j)) (fun a => if a = j then 1 else 0) :=
      aeval_X _ _
    have hgR (j : Fin q) : g (X (Sum.inr (j,c))) = X (Sum.inl (j,c)) := aeval_X _ _
    cases i
    · simp only [map_mul, hgL, hgR, Option.elim_none]
    · simp [hgL, hgR, ite_mul, Finset.sum_ite_eq', Finset.sum_ite_eq]
  let F := FractionRing P
  let ι : P →ₐ[k] F := IsScalarTower.toAlgHom k P F
  let U : Matrix (Fin q) (Fin q) F := Matrix.of fun i j => ι (X (Sum.inl (some i,j)))
  let V : Matrix (Fin q) (Cols q) F := Matrix.of fun i j => ι (X (Sum.inr (i,j)))
  let W : Matrix Unit (Fin q) F := Matrix.of fun _ j => ι (X (Sum.inl (none,j)))
  have hU : IsUnit U.det := by
    apply isUnit_iff_ne_zero.mpr
    let s : Fin q × Fin q → FactorVars q := fun ij => Sum.inl (some ij.1, ij.2)
    have hs : Function.Injective s := fun ⟨i,j⟩ ⟨i',j'⟩ h => by simpa [s] using h
    have hd := genericDet k (Fin q) (FactorVars q) s hs
    have he : ι.toRingHom.mapMatrix (Matrix.of fun i j => X (s (i,j))) = U := rfl
    rw [← he, ← RingHom.map_det]
    exact (map_ne_zero_iff _ (IsFractionRing.injective P F)).mpr hd
  let f : N →ₐ[k] F := aeval (Sum.elim (fun i : Fin q × Cols q => (U * V) i.1 i.2)
    (fun j => (W * U⁻¹) () j))
  have hfX (v : RankParams q) : f (X v) =
      v.elim (fun i => (U * V) i.1 i.2) (fun j => (W * U⁻¹) () j) :=
    aeval_X _ _
  have hf : f.comp (normalRank k q) = ι.comp (rankFactor k q) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, c⟩
    change f ((normalRank k q) (X (i,c))) = ι ((rankFactor k q) (X (i,c)))
    rw [show rankFactor k q (X (i,c)) = _ from aeval_X _ _,
      show normalRank k q (X (i,c)) = _ from aeval_X _ _]
    cases i
    · have he : (W * U⁻¹) * (U * V) = W * V := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_right U W hU]
      have hh := congrArg (fun M : Matrix Unit (Cols q) F => M () c) he
      change f (∑ j : Fin q, X (Sum.inr j) * X (Sum.inl (j,c))) = _
      simp only [map_sum, map_mul, hfX, Sum.elim_inl, Sum.elim_inr]
      simpa only [map_sum, map_mul, Matrix.mul_apply, W, V, Matrix.of_apply] using hh
    · rename_i i
      change f (X (Sum.inl (i,c))) = _
      rw [hfX]
      simp only [Sum.elim_inl, Matrix.mul_apply, U, V, Matrix.of_apply, map_sum, map_mul]
  ext a
  simp only [RingHom.mem_ker]
  constructor
  · intro ha
    apply (map_eq_zero_iff _ (IsFractionRing.injective P F)).mp
    change (ι.comp (rankFactor k q)) a = 0
    rw [← hf, AlgHom.comp_apply, ha, map_zero]
  · intro ha
    rw [← hg, AlgHom.comp_apply, ha, map_zero]

private def selectedVars (q : ℕ) : RankParams q → MatrixVars q :=
  Sum.elim (fun i => (some i.1, i.2)) (fun j => (none, some (some j)))

private theorem selected_injective (k : Type) [Field k] (q : ℕ) :
    Function.Injective ((normalRank k q).comp (rename (selectedVars q))) := by
  classical
  let N := MvPolynomial (RankParams q) k
  let F := FractionRing N
  let ι : N →ₐ[k] F := IsScalarTower.toAlgHom k N F
  let s : Fin q × Fin q → RankParams q := fun ij => Sum.inl (ij.1, some (some ij.2))
  have hs : Function.Injective s := fun ⟨i,j⟩ ⟨i',j'⟩ h => by simpa [s] using h
  let U : Matrix (Fin q) (Fin q) F := Matrix.of fun i j => ι (X (s (i,j)))
  let W : Matrix Unit (Fin q) F := Matrix.of fun _ j => ι (X (Sum.inr j))
  have hU : IsUnit U.det := by
    apply isUnit_iff_ne_zero.mpr
    have hd := genericDet k (Fin q) (RankParams q) s hs
    have he : ι.toRingHom.mapMatrix (Matrix.of fun i j => X (s (i,j))) = U := rfl
    rw [← he, ← RingHom.map_det]
    exact (map_ne_zero_iff _ (IsFractionRing.injective N F)).mpr hd
  let f : N →ₐ[k] F := aeval (Sum.elim (fun i : Fin q × Cols q => ι (X (Sum.inl i)))
    (fun j => (W * U⁻¹) () j))
  have hfX (v : RankParams q) : f (X v) =
      v.elim (fun i => ι (X (Sum.inl i))) (fun j => (W * U⁻¹) () j) :=
    aeval_X _ _
  have he : f.comp ((normalRank k q).comp (rename (selectedVars q))) = ι := by
    apply MvPolynomial.algHom_ext
    intro i
    change f ((normalRank k q) (rename (selectedVars q) (X i))) = ι (X i)
    rw [rename_X, show normalRank k q (X (selectedVars q i)) = _ from aeval_X _ _]
    cases i with
    | inl a => exact aeval_X _ _
    | inr j =>
      have hh := congrArg (fun M : Matrix Unit (Fin q) F => M () j)
        (Matrix.nonsing_inv_mul_cancel_right U W hU)
      simpa only [selectedVars, Sum.elim_inl, Sum.elim_inr, Option.elim_none, map_sum, map_mul,
        hfX, Matrix.mul_apply, U, W, Matrix.of_apply, s] using hh
  exact Function.Injective.of_comp (f := f) (g := ((normalRank k q).comp (rename (selectedVars q))))
    (show Function.Injective (f.comp ((normalRank k q).comp (rename (selectedVars q)))) by
      rw [he]
      exact IsFractionRing.injective N F)

private theorem rank_trdeg (k : Type) [Field k] (q : ℕ) :
    Algebra.trdeg k (MatrixPoly k q ⧸ RingHom.ker (rankFactor k q)) =
      ((q * (q + 2) + q : ℕ) : Cardinal) := by
  let A := MatrixPoly k q
  let I : Ideal A := RingHom.ker (rankFactor k q)
  let R := A ⧸ I
  let N := MvPolynomial (RankParams q) k
  have hN : Algebra.trdeg k N = ((q * (q + 2) + q : ℕ) : Cardinal) := by
    rw [MvPolynomial.trdeg_of_isDomain]
    simp [N, RankParams, Cols, Rows, Nat.add_assoc]
  have hker : I = RingHom.ker (normalRank k q) := (normalRank_ker k q).symm
  let f : R →ₐ[k] N := Ideal.Quotient.liftₐ I (normalRank k q) (by
    intro p hp
    exact RingHom.mem_ker.mp (hker ▸ hp))
  have hf : Function.Injective f := (injective_iff_map_eq_zero _).mpr fun a ha => by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hker.symm ▸ RingHom.mem_ker.mpr ha)
  let g : N →ₐ[k] R := (Ideal.Quotient.mkₐ k I).comp (rename (selectedVars q))
  have hg : Function.Injective g := by
    intro a b hab
    apply selected_injective k q
    exact congrArg f hab
  exact (le_antisymm (trdeg_le_of_injective f hf) (trdeg_le_of_injective g hg)).trans hN

private theorem matrixExample (k : Type) [Field k] (n : ℕ) (hn : 2 ≤ n) (K : ℕ) (hK : 1 ≤ K) :
    ∃ (I : Ideal (MvPolynomial (Fin (K * (K + 1) + (n - 2))) k)),
      I.IsPrime ∧ I.height = (n : ℕ) ∧
      (K : WithBot ℕ∞) ≤ maxBlowupFiberDim
        (MvPolynomial (Fin (K * (K + 1) + (n - 2))) k) I := by
  classical
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  let d := (q+1) * ((q+1)+1) + (n-2)
  let A := MvPolynomial (Fin d) k
  let e : MatrixVars q ⊕ Fin (n-2) ≃ Fin d := Fintype.equivFinOfCardEq (by
    simp [d, MatrixVars, Rows, Cols, Nat.add_assoc])
  let g : A →ₐ[k] MatrixPoly k q := aeval fun i => (e.symm i).elim X (fun _ => 0)
  let s : MatrixPoly k q →ₐ[k] A := rename (e ∘ Sum.inl)
  have hgs : g.comp s = AlgHom.id k (MatrixPoly k q) := by
    apply MvPolynomial.algHom_ext
    intro i
    change g (rename (e ∘ Sum.inl) (X i)) = X i
    rw [rename_X]
    change g (X (e (Sum.inl i))) = _
    rw [show g (X (e (Sum.inl i))) = _ from aeval_X _ _]
    simp
  have hg : Function.Surjective g := fun p => ⟨s p, DFunLike.congr_fun hgs p⟩
  let f := (rankFactor k q).comp g
  let I : Ideal A := RingHom.ker f
  haveI hI : I.IsPrime := RingHom.ker_isPrime _
  let J : Ideal (MatrixPoly k q) := RingHom.ker (rankFactor k q)
  let G : A →ₐ[k] (MatrixPoly k q ⧸ J) := (Ideal.Quotient.mkₐ k J).comp g
  have hker : RingHom.ker G = I := by
    ext a
    change Ideal.Quotient.mk J (g a) = 0 ↔ rankFactor k q (g a) = 0
    exact Ideal.Quotient.eq_zero_iff_mem
  let eQ : (A ⧸ I) ≃ₐ[k] (MatrixPoly k q ⧸ J) :=
    hker ▸ Ideal.quotientKerAlgEquivOfSurjective ((Ideal.Quotient.mkₐ_surjective k J).comp hg)
  have htd : Algebra.trdeg k A = (d : Cardinal) := by simp [A, MvPolynomial.trdeg_of_isDomain]
  have htc := (trdegEquiv eQ).trans (rank_trdeg k q)
  refine ⟨I, hI, ?_, detLower k q A g hg⟩
  rw [altitude k A I d (q*(q+2)+q) htd htc]
  congr 1
  dsimp [d]
  calc
    (q + 1) * (q + 1 + 1) + (n - 2) - (q * (q + 2) + q) =
        q * (q + 2) + q + 2 + (n - 2) - (q * (q + 2) + q) := by ring_nf
    _ = n := by omega

theorem OMA.solution : type_of% @OMA.S_mo_325174.main := by
  intro k _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A _ _ _ _ d hd I hprime hI
    exact upper k A d hd I hI
  · exact origin k
  · exact smoothExample k
  · intro A _ _ _ I hprime hI
    exact ufdBound A I hI
  · exact matrixExample k
  · intro A _ _ I m hm r
    exact ⟨localBound A I m r, localObstruction A I m r⟩

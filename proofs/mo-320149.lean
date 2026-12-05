import OMAStatements.S_mo_320149
import Mathlib

open BigOperators Polynomial MvPolynomial
open OMA.S_mo_320149

namespace Mo320149Proof

/-! ### Section 1: Krull dimension, idempotents, and curve connectivity in Type 0 -/

private lemma hasExactlyTwoIdempotents_of_isDomain {R : Type*} [CommRing R] [IsDomain R] :
    HasExactlyTwoIdempotents R := by
  refine ⟨zero_ne_one, fun e he => ?_⟩
  have h : e * (e - 1) = 0 := by
    change e * e = e at he
    linear_combination he
  rcases mul_eq_zero.mp h with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

private lemma hasExactlyTwoIdempotents_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (hR : HasExactlyTwoIdempotents R) : HasExactlyTwoIdempotents S := by
  refine ⟨fun h01 => hR.1 (e.injective (by simpa using h01)), fun s hs => ?_⟩
  have hpre : IsIdempotentElem (e.symm s) := by
    change e.symm s * e.symm s = e.symm s
    rw [← map_mul, hs]
  rcases hR.2 (e.symm s) hpre with h0 | h1
  · left; simpa using congrArg e h0
  · right; simpa using congrArg e h1

private lemma ringKrullDim_le_of_isIntegral {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] :
    ringKrullDim S ≤ ringKrullDim R := by
  unfold ringKrullDim
  refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S)) ?_
  intro p q hpq
  change Ideal.comap (algebraMap R S) p.asIdeal < Ideal.comap (algebraMap R S) q.asIdeal
  have hle : p.asIdeal ≤ q.asIdeal := hpq.le
  have hne : p.asIdeal ≠ q.asIdeal := fun h => hpq.ne (PrimeSpectrum.ext h)
  have hex : ∃ x : S, x ∈ (q.asIdeal : Set S) \ (p.asIdeal : Set S) := by
    by_contra h
    push Not at h
    apply hne
    exact le_antisymm hle (fun x hx => by by_contra hnp; exact h x ⟨hx, hnp⟩)
  rcases hex with ⟨x, hx⟩
  exact Ideal.comap_lt_comap_of_integral_mem_sdiff hle hx (Algebra.IsIntegral.isIntegral x)

private lemma ringKrullDim_ge_of_isIntegral_of_injective {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] (hinj : Function.Injective (algebraMap R S)) :
    ringKrullDim R ≤ ringKrullDim S := by
  unfold ringKrullDim Order.krullDim
  refine iSup_le (fun p => ?_)
  have hlift : ∀ (k : ℕ) (f : Fin (k + 1) → PrimeSpectrum R), StrictMono f →
      ∃ g : Fin (k + 1) → PrimeSpectrum S, StrictMono g ∧
        ∀ i, Ideal.comap (algebraMap R S) (g i).asIdeal = (f i).asIdeal := by
    intro k
    induction k with
    | zero =>
      intro f _
      have hker : RingHom.ker (algebraMap R S) ≤ (f 0).asIdeal := by
        intro x hx
        have hx0 : x = 0 := hinj (by simpa using hx)
        rw [hx0]
        exact (f 0).asIdeal.zero_mem
      have hcomap_bot : Ideal.comap (algebraMap R S) (⊥ : Ideal S) ≤ (f 0).asIdeal := by
        simpa [RingHom.ker] using hker
      obtain ⟨Q, _, hQp, hQcomap⟩ :=
        Ideal.exists_ideal_over_prime_of_isIntegral (f 0).asIdeal (⊥ : Ideal S) hcomap_bot
      refine ⟨fun _ => ⟨Q, hQp⟩, fun i j hij => by fin_cases i; fin_cases j; exact absurd hij (lt_irrefl _), ?_⟩
      intro i; fin_cases i; exact hQcomap
    | succ k ih =>
      intro f hf
      have hf' : StrictMono (fun i : Fin (k + 1) => f i.castSucc) :=
        fun i j hij => hf (Fin.castSucc_lt_castSucc_iff.mpr hij)
      obtain ⟨g', hg'_mono, hg'_over⟩ := ih (fun i => f i.castSucc) hf'
      have hle_last : Ideal.comap (algebraMap R S) (g' (Fin.last k)).asIdeal ≤
          (f (Fin.last (k + 1))).asIdeal := by
        rw [hg'_over (Fin.last k)]
        exact (hf (Fin.castSucc_lt_last (Fin.last k))).le
      obtain ⟨Q, hQge, hQp, hQcomap⟩ :=
        Ideal.exists_ideal_over_prime_of_isIntegral (f (Fin.last (k + 1))).asIdeal
          (g' (Fin.last k)).asIdeal hle_last
      have hQgt : (g' (Fin.last k)).asIdeal < Q := by
        refine lt_of_le_of_ne hQge (fun heq => ?_)
        have h1 : (f (Fin.last k).castSucc).asIdeal = (f (Fin.last (k + 1))).asIdeal := by
          rw [← hg'_over (Fin.last k), heq, hQcomap]
        exact (hf (Fin.castSucc_lt_last (Fin.last k))).ne (PrimeSpectrum.ext h1)
      let g : Fin (k + 2) → PrimeSpectrum S := Fin.snoc g' ⟨Q, hQp⟩
      refine ⟨g, ?_, ?_⟩
      · intro i j
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · refine Fin.lastCases ?_ (fun i' => ?_) i
          · intro hij; exact absurd hij (lt_irrefl _)
          · intro _; simp only [g, Fin.snoc_last, Fin.snoc_castSucc]
            exact lt_of_le_of_lt (hg'_mono.monotone (Fin.le_last i')) hQgt
        · refine Fin.lastCases ?_ (fun i' => ?_) i
          · intro hij; exact absurd hij (not_lt.mpr (Fin.le_last _))
          · intro hij; simp only [g, Fin.snoc_castSucc]
            exact hg'_mono (Fin.castSucc_lt_castSucc_iff.mp hij)
      · intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · simp only [g, Fin.snoc_last]; exact hQcomap
        · simp only [g, Fin.snoc_castSucc]; exact hg'_over i'
  obtain ⟨g, hg_mono, _⟩ := hlift p.length p.toFun p.strictMono
  let q : LTSeries (PrimeSpectrum S) := ⟨p.length, g, fun _ => hg_mono Fin.castSucc_lt_succ⟩
  exact le_iSup (fun s : LTSeries (PrimeSpectrum S) => (s.length : WithBot ℕ∞)) q

private lemma ringKrullDim_eq_of_isIntegral_of_injective {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] (hinj : Function.Injective (algebraMap R S)) :
    ringKrullDim R = ringKrullDim S :=
  le_antisymm (ringKrullDim_ge_of_isIntegral_of_injective hinj) ringKrullDim_le_of_isIntegral

private lemma ringKrullDim_polynomial_complex : ringKrullDim (Polynomial ℂ) = 1 := by
  apply le_antisymm
  · unfold ringKrullDim Order.krullDim
    refine iSup_le (fun p => ?_)
    by_contra hgt
    have hge2 : 2 ≤ p.length := by
      by_contra hlt
      have hle1 : p.length ≤ 1 := by omega
      apply hgt
      exact_mod_cast hle1
    let i0 : Fin (p.length + 1) := ⟨0, by omega⟩
    let i1 : Fin (p.length + 1) := ⟨1, by omega⟩
    let i2 : Fin (p.length + 1) := ⟨2, by omega⟩
    have h01 : (p.toFun i0).asIdeal < (p.toFun i1).asIdeal := p.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have h12 : (p.toFun i1).asIdeal < (p.toFun i2).asIdeal := p.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hne : (p.toFun i1).asIdeal ≠ ⊥ := ne_of_gt (lt_of_le_of_lt bot_le h01)
    have hmax : (p.toFun i1).asIdeal.IsMaximal :=
      (p.toFun i1).isPrime.isMaximal hne
    exact h12.ne (hmax.eq_of_le (p.toFun i2).isPrime.ne_top h12.le)
  · let p0 : PrimeSpectrum (Polynomial ℂ) := ⟨⊥, Ideal.bot_prime⟩
    have hXp : (Ideal.span {(Polynomial.X : Polynomial ℂ)}).IsPrime :=
      (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X
    let p1 : PrimeSpectrum (Polynomial ℂ) := ⟨Ideal.span {Polynomial.X}, hXp⟩
    have hlt : p0 < p1 := by
      change (⊥ : Ideal (Polynomial ℂ)) < Ideal.span {Polynomial.X}
      rw [bot_lt_iff_ne_bot]
      intro h
      have hmem : (Polynomial.X : Polynomial ℂ) ∈ (⊥ : Ideal (Polynomial ℂ)) := by
        rw [← h]; exact Ideal.subset_span rfl
      exact Polynomial.X_ne_zero (Ideal.mem_bot.mp hmem)
    let s : LTSeries (PrimeSpectrum (Polynomial ℂ)) :=
      ⟨1, ![p0, p1], fun i => by fin_cases i; exact hlt⟩
    unfold ringKrullDim Order.krullDim
    exact le_iSup (fun t : LTSeries (PrimeSpectrum (Polynomial ℂ)) => (t.length : WithBot ℕ∞)) s

private lemma ringKrullDim_localization_away_polynomial {f : Polynomial ℂ} (hf0 : f.eval 0 ≠ 0) :
    ringKrullDim (Localization.Away f) = 1 := by
  let iso := IsLocalization.orderIsoOfPrime (Submonoid.powers f) (Localization.Away f)
  apply le_antisymm
  · rw [← ringKrullDim_polynomial_complex]
    unfold ringKrullDim
    refine Order.krullDim_le_of_strictMono
      (fun p : PrimeSpectrum (Localization.Away f) =>
        (⟨(iso ⟨p.asIdeal, p.isPrime⟩).1, (iso ⟨p.asIdeal, p.isPrime⟩).2.1⟩ : PrimeSpectrum (Polynomial ℂ))) ?_
    intro p q hpq
    exact iso.strictMono hpq
  · have hXp : (Ideal.span {(Polynomial.X : Polynomial ℂ)}).IsPrime :=
      (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X
    have hdisj_bot : Disjoint (Submonoid.powers f : Set (Polynomial ℂ)) ((⊥ : Ideal (Polynomial ℂ)) : Set (Polynomial ℂ)) := by
      rw [Set.disjoint_left]
      rintro g ⟨n, rfl⟩ hg
      rw [SetLike.mem_coe, Ideal.mem_bot] at hg
      have hev := congrArg (Polynomial.eval 0) hg
      simp only [Polynomial.eval_pow, Polynomial.eval_zero, pow_eq_zero_iff'] at hev
      exact hf0 hev.1
    have hdisj_X : Disjoint (Submonoid.powers f : Set (Polynomial ℂ))
        ((Ideal.span {(Polynomial.X : Polynomial ℂ)}) : Set (Polynomial ℂ)) := by
      rw [Set.disjoint_left]
      rintro g ⟨n, rfl⟩ hg
      rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hg
      rcases hg with ⟨q, hq⟩
      have hev := congrArg (Polynomial.eval 0) hq
      simp only [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, zero_mul,
        pow_eq_zero_iff'] at hev
      exact hf0 hev.1
    let q0 := iso.symm ⟨⊥, Ideal.bot_prime, hdisj_bot⟩
    let q1 := iso.symm ⟨Ideal.span {Polynomial.X}, hXp, hdisj_X⟩
    have hlt_base : (⟨⊥, Ideal.bot_prime, hdisj_bot⟩ : {p : Ideal (Polynomial ℂ) // p.IsPrime ∧ Disjoint _ _}) <
        ⟨Ideal.span {Polynomial.X}, hXp, hdisj_X⟩ := by
      change (⊥ : Ideal (Polynomial ℂ)) < Ideal.span {Polynomial.X}
      rw [bot_lt_iff_ne_bot]
      intro h
      have hmem : (Polynomial.X : Polynomial ℂ) ∈ (⊥ : Ideal (Polynomial ℂ)) := by
        rw [← h]; exact Ideal.subset_span rfl
      exact Polynomial.X_ne_zero (Ideal.mem_bot.mp hmem)
    have hlt : (⟨q0.1, q0.2⟩ : PrimeSpectrum (Localization.Away f)) < ⟨q1.1, q1.2⟩ :=
      iso.symm.strictMono hlt_base
    let s : LTSeries (PrimeSpectrum (Localization.Away f)) :=
      ⟨1, ![⟨q0.1, q0.2⟩, ⟨q1.1, q1.2⟩], fun i => by fin_cases i; exact hlt⟩
    unfold ringKrullDim Order.krullDim
    exact le_iSup (fun t : LTSeries (PrimeSpectrum (Localization.Away f)) => (t.length : WithBot ℕ∞)) s

private lemma ringKrullDim_prod_eq_one {R S : Type*} [CommRing R] [CommRing S]
    (hR : ringKrullDim R = 1) (hS : ringKrullDim S = 1) :
    ringKrullDim (R × S) = 1 := by
  apply le_antisymm
  · unfold ringKrullDim Order.krullDim
    refine iSup_le (fun p => ?_)
    have hsplit : (1, (0 : S)) ∈ (p.toFun 0).asIdeal ∨ ((0 : R), 1) ∈ (p.toFun 0).asIdeal := by
      have hmul : ((1 : R), (0 : S)) * ((0 : R), (1 : S)) = (0, 0) := by ext <;> simp
      have h0 : ((1 : R), (0 : S)) * ((0 : R), (1 : S)) ∈ (p.toFun 0).asIdeal := by
        rw [hmul]; exact (p.toFun 0).asIdeal.zero_mem
      exact (p.toFun 0).isPrime.mem_or_mem h0
    rcases hsplit with h10 | h01
    · have h10_all : ∀ i, ((1 : R), (0 : S)) ∈ (p.toFun i).asIdeal := fun i =>
        (p.strictMono.monotone (Fin.zero_le i)) h10
      let mapS : PrimeSpectrum (R × S) → Ideal S := fun Q =>
        { carrier := {s : S | ((0 : R), s) ∈ Q.asIdeal}
          add_mem' := fun {a b} ha hb => by
            have := Q.asIdeal.add_mem ha hb
            simpa using this
          zero_mem' := Q.asIdeal.zero_mem
          smul_mem' := fun c {x} hx => by
            have := Q.asIdeal.mul_mem_left ((0 : R), c) hx
            simpa using this }
      have hprimeS : ∀ i, (mapS (p.toFun i)).IsPrime := by
        intro i
        refine ⟨?_, ?_⟩
        · intro htop
          have h01 : ((0 : R), (1 : S)) ∈ (p.toFun i).asIdeal := by
            have : (1 : S) ∈ mapS (p.toFun i) := by rw [htop]; trivial
            exact this
          have h11 : ((1 : R), (1 : S)) ∈ (p.toFun i).asIdeal := by
            have := (p.toFun i).asIdeal.add_mem (h10_all i) h01
            simpa using this
          exact (p.toFun i).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h11 isUnit_one)
        · intro s1 s2 hs
          have hmul : ((0 : R), s1) * ((0 : R), s2) ∈ (p.toFun i).asIdeal := by
            simpa [mapS] using hs
          exact (p.toFun i).isPrime.mem_or_mem hmul
      have hmonoS : StrictMono (fun i => (⟨mapS (p.toFun i), hprimeS i⟩ : PrimeSpectrum S)) := by
        intro i j hij
        have hle : mapS (p.toFun i) ≤ mapS (p.toFun j) := fun s hs => (p.strictMono hij).le hs
        refine lt_of_le_of_ne hle (fun heq => ?_)
        apply (p.strictMono hij).ne
        ext ⟨r, s⟩
        constructor
        · intro hmem; exact (p.strictMono hij).le hmem
        · intro hmem
          have hr : (r, (0 : S)) ∈ (p.toFun i).asIdeal := by
            have := (p.toFun i).asIdeal.mul_mem_left (r, (0 : S)) (h10_all i)
            simpa using this
          have hrj : (r, (0 : S)) ∈ (p.toFun j).asIdeal := (p.strictMono hij).le hr
          have hsj : ((0 : R), s) ∈ (p.toFun j).asIdeal := by
            have := (p.toFun j).asIdeal.sub_mem hmem hrj
            simpa using this
          have hsi : ((0 : R), s) ∈ (p.toFun i).asIdeal := by
            have : s ∈ mapS (p.toFun j) := hsj
            have heq' : mapS (p.toFun i) = mapS (p.toFun j) := congrArg PrimeSpectrum.asIdeal heq
            rw [← heq'] at this
            exact this
          have := (p.toFun i).asIdeal.add_mem hr hsi
          simpa using this
      let q : LTSeries (PrimeSpectrum S) :=
        ⟨p.length, fun i => ⟨mapS (p.toFun i), hprimeS i⟩, fun _ => hmonoS Fin.castSucc_lt_succ⟩
      calc (p.length : WithBot ℕ∞) = (q.length : WithBot ℕ∞) := rfl
        _ ≤ ringKrullDim S := le_iSup (fun t : LTSeries (PrimeSpectrum S) => (t.length : WithBot ℕ∞)) q
        _ = 1 := hS
    · have h01_all : ∀ i, ((0 : R), (1 : S)) ∈ (p.toFun i).asIdeal := fun i =>
        (p.strictMono.monotone (Fin.zero_le i)) h01
      let mapR : PrimeSpectrum (R × S) → Ideal R := fun Q =>
        { carrier := {r : R | (r, (0 : S)) ∈ Q.asIdeal}
          add_mem' := fun {a b} ha hb => by
            have := Q.asIdeal.add_mem ha hb
            simpa using this
          zero_mem' := Q.asIdeal.zero_mem
          smul_mem' := fun c {x} hx => by
            have := Q.asIdeal.mul_mem_left (c, (0 : S)) hx
            simpa using this }
      have hprimeR : ∀ i, (mapR (p.toFun i)).IsPrime := by
        intro i
        refine ⟨?_, ?_⟩
        · intro htop
          have h10 : ((1 : R), (0 : S)) ∈ (p.toFun i).asIdeal := by
            have : (1 : R) ∈ mapR (p.toFun i) := by rw [htop]; trivial
            exact this
          have h11 : ((1 : R), (1 : S)) ∈ (p.toFun i).asIdeal := by
            have := (p.toFun i).asIdeal.add_mem h10 (h01_all i)
            simpa using this
          exact (p.toFun i).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h11 isUnit_one)
        · intro r1 r2 hr
          have hmul : (r1, (0 : S)) * (r2, (0 : S)) ∈ (p.toFun i).asIdeal := by
            simpa [mapR] using hr
          exact (p.toFun i).isPrime.mem_or_mem hmul
      have hmonoR : StrictMono (fun i => (⟨mapR (p.toFun i), hprimeR i⟩ : PrimeSpectrum R)) := by
        intro i j hij
        have hle : mapR (p.toFun i) ≤ mapR (p.toFun j) := fun r hr => (p.strictMono hij).le hr
        refine lt_of_le_of_ne hle (fun heq => ?_)
        apply (p.strictMono hij).ne
        ext ⟨r, s⟩
        constructor
        · intro hmem; exact (p.strictMono hij).le hmem
        · intro hmem
          have hs : ((0 : R), s) ∈ (p.toFun i).asIdeal := by
            have := (p.toFun i).asIdeal.mul_mem_left ((0 : R), s) (h01_all i)
            simpa using this
          have hsj : ((0 : R), s) ∈ (p.toFun j).asIdeal := (p.strictMono hij).le hs
          have hrj : (r, (0 : S)) ∈ (p.toFun j).asIdeal := by
            have := (p.toFun j).asIdeal.sub_mem hmem hsj
            simpa using this
          have hri : (r, (0 : S)) ∈ (p.toFun i).asIdeal := by
            have : r ∈ mapR (p.toFun j) := hrj
            have heq' : mapR (p.toFun i) = mapR (p.toFun j) := congrArg PrimeSpectrum.asIdeal heq
            rw [← heq'] at this
            exact this
          have := (p.toFun i).asIdeal.add_mem hri hs
          simpa using this
      let q : LTSeries (PrimeSpectrum R) :=
        ⟨p.length, fun i => ⟨mapR (p.toFun i), hprimeR i⟩, fun _ => hmonoR Fin.castSucc_lt_succ⟩
      calc (p.length : WithBot ℕ∞) = (q.length : WithBot ℕ∞) := rfl
        _ ≤ ringKrullDim R := le_iSup (fun t : LTSeries (PrimeSpectrum R) => (t.length : WithBot ℕ∞)) q
        _ = 1 := hR
  · rw [← hR]
    unfold ringKrullDim
    refine Order.krullDim_le_of_strictMono
      (fun p : PrimeSpectrum R => (⟨p.asIdeal.comap (RingHom.fst R S), p.isPrime.comap _⟩ : PrimeSpectrum (R × S))) ?_
    intro p q hpq
    change p.asIdeal.comap (RingHom.fst R S) < q.asIdeal.comap (RingHom.fst R S)
    refine lt_of_le_of_ne (Ideal.comap_mono hpq.le) (fun heq => hpq.ne ?_)
    ext r
    have := congrArg (fun I : Ideal (R × S) => (r, (0 : S)) ∈ I) heq
    simpa using this

private def CurveConn {A : Type} [CommRing A] [Algebra ℂ A] (f g : A →ₐ[ℂ] ℂ) : Prop :=
  ∃ (C : Type) (_ : CommRing C) (_ : Algebra ℂ C),
    Algebra.FiniteType ℂ C ∧ HasExactlyTwoIdempotents C ∧ ringKrullDim C = 1 ∧
      ∃ (c : A →ₐ[ℂ] C) (f' g' : C →ₐ[ℂ] ℂ), f'.comp c = f ∧ g'.comp c = g

private lemma curveConn_refl {A : Type} [CommRing A] [Algebra ℂ A] (f : A →ₐ[ℂ] ℂ) :
    CurveConn f f := by
  refine ⟨Polynomial ℂ, inferInstance, inferInstance, inferInstance,
    hasExactlyTwoIdempotents_of_isDomain, ringKrullDim_polynomial_complex,
    (Algebra.ofId ℂ (Polynomial ℂ)).comp f, Polynomial.aeval 0, Polynomial.aeval 0, ?_, ?_⟩
  · ext a; simp
  · ext a; simp

private lemma curveConn_symm {A : Type} [CommRing A] [Algebra ℂ A] {f g : A →ₐ[ℂ] ℂ}
    (h : CurveConn f g) : CurveConn g f := by
  rcases h with ⟨C, hCR, hCA, hft, hid, hdim, c, f', g', hf, hg⟩
  exact ⟨C, hCR, hCA, hft, hid, hdim, c, g', f', hg, hf⟩

private lemma curveConn_comp {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (φ : A →ₐ[ℂ] B) {f g : B →ₐ[ℂ] ℂ} (h : CurveConn f g) :
    CurveConn (f.comp φ) (g.comp φ) := by
  rcases h with ⟨C, hCR, hCA, hft, hid, hdim, c, f', g', hf, hg⟩
  refine ⟨C, hCR, hCA, hft, hid, hdim, c.comp φ, f', g', ?_, ?_⟩
  · ext a; simp [← AlgHom.comp_assoc, hf]
  · ext a; simp [← AlgHom.comp_assoc, hg]

private lemma curveConn_trans {A : Type} [CommRing A] [Algebra ℂ A] {f h g : A →ₐ[ℂ] ℂ}
    (h1 : CurveConn f h) (h2 : CurveConn h g) : CurveConn f g := by
  rcases h1 with ⟨C1, hC1R, hC1A, hft1, hid1, hdim1, c1, f1, z1, hf1, hz1⟩
  rcases h2 with ⟨C2, hC2R, hC2A, hft2, hid2, hdim2, c2, z2, g2, hz2, hg2⟩
  let C : Subalgebra ℂ (C1 × C2) :=
    AlgHom.equalizer (z1.comp (AlgHom.fst ℂ C1 C2)) (z2.comp (AlgHom.snd ℂ C1 C2))
  have hmemC : ∀ x : C1 × C2, x ∈ C ↔ z1 x.1 = z2 x.2 := fun _ => Iff.rfl
  have hidC : HasExactlyTwoIdempotents C := by
    refine ⟨?_, fun e he => ?_⟩
    · intro h01
      have h1 := congrArg (fun x : C => x.1.1) h01
      exact hid1.1 h1
    · have he1 : IsIdempotentElem e.1.1 := congrArg (fun x : C => x.1.1) he
      have he2 : IsIdempotentElem e.1.2 := congrArg (fun x : C => x.1.2) he
      have hmatch : z1 e.1.1 = z2 e.1.2 := e.2
      rcases hid1.2 e.1.1 he1 with h10 | h11 <;> rcases hid2.2 e.1.2 he2 with h20 | h21
      · left; exact Subtype.ext (Prod.ext h10 h20)
      · exfalso; rw [h10, h21, map_zero, map_one] at hmatch; exact zero_ne_one hmatch
      · exfalso; rw [h11, h20, map_one, map_zero] at hmatch; exact one_ne_zero hmatch
      · right; exact Subtype.ext (Prod.ext h11 h21)
  have hftC : Algebra.FiniteType ℂ C := by
    classical
    obtain ⟨S1, hS1⟩ := hft1.out
    obtain ⟨S2, hS2⟩ := hft2.out
    let emb1 : C1 → C := fun r =>
      ⟨(r - algebraMap ℂ C1 (z1 r), 0), by simp [hmemC, map_sub, AlgHom.commutes]⟩
    let emb2 : C2 → C := fun r =>
      ⟨(0, r - algebraMap ℂ C2 (z2 r)), by simp [hmemC, map_sub, AlgHom.commutes]⟩
    let T : Finset C := S1.image emb1 ∪ S2.image emb2
    refine ⟨⟨T, ?_⟩⟩
    rw [eq_top_iff]
    let K : Subalgebra ℂ C := Algebra.adjoin ℂ (T : Set C)
    have hK1 : ∀ r : C1, emb1 r ∈ K := by
      let U1 : Subalgebra ℂ C1 :=
        { carrier := {r : C1 | emb1 r ∈ K}
          mul_mem' := by
            intro r1 r2 hr1 hr2
            change emb1 (r1 * r2) ∈ K
            have heq : emb1 (r1 * r2) =
                z1 r1 • emb1 r2 + z1 r2 • emb1 r1 + emb1 r1 * emb1 r2 := by
              apply Subtype.ext
              apply Prod.ext
              · change r1 * r2 - algebraMap ℂ C1 (z1 (r1 * r2)) =
                  z1 r1 • (r2 - algebraMap ℂ C1 (z1 r2)) + z1 r2 • (r1 - algebraMap ℂ C1 (z1 r1)) +
                    (r1 - algebraMap ℂ C1 (z1 r1)) * (r2 - algebraMap ℂ C1 (z1 r2))
                rw [map_mul, map_mul, Algebra.smul_def, Algebra.smul_def]
                ring
              · simp [emb1]
            rw [heq]
            exact K.add_mem (K.add_mem (K.smul_mem hr2 _) (K.smul_mem hr1 _)) (K.mul_mem hr1 hr2)
          add_mem' := by
            intro r1 r2 hr1 hr2
            change emb1 (r1 + r2) ∈ K
            have heq : emb1 (r1 + r2) = emb1 r1 + emb1 r2 := by
              apply Subtype.ext; apply Prod.ext
              · simp only [emb1, Subalgebra.coe_add, Prod.fst_add, map_add]; ring
              · simp [emb1]
            rw [heq]
            exact K.add_mem hr1 hr2
          algebraMap_mem' := by
            intro lam
            change emb1 (algebraMap ℂ C1 lam) ∈ K
            have heq : emb1 (algebraMap ℂ C1 lam) = 0 := by
              apply Subtype.ext; apply Prod.ext
              · simp [emb1, AlgHom.commutes]
              · simp [emb1]
            rw [heq]
            exact K.zero_mem }
      have htop : U1 = ⊤ := by
        rw [eq_top_iff, ← hS1, Algebra.adjoin_le_iff]
        intro s hs
        change emb1 s ∈ K
        exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs)))
      intro r
      have : r ∈ U1 := by rw [htop]; trivial
      exact this
    have hK2 : ∀ r : C2, emb2 r ∈ K := by
      let U2 : Subalgebra ℂ C2 :=
        { carrier := {r : C2 | emb2 r ∈ K}
          mul_mem' := by
            intro r1 r2 hr1 hr2
            change emb2 (r1 * r2) ∈ K
            have heq : emb2 (r1 * r2) =
                z2 r1 • emb2 r2 + z2 r2 • emb2 r1 + emb2 r1 * emb2 r2 := by
              apply Subtype.ext
              apply Prod.ext
              · simp [emb2]
              · change r1 * r2 - algebraMap ℂ C2 (z2 (r1 * r2)) =
                  z2 r1 • (r2 - algebraMap ℂ C2 (z2 r2)) + z2 r2 • (r1 - algebraMap ℂ C2 (z2 r1)) +
                    (r1 - algebraMap ℂ C2 (z2 r1)) * (r2 - algebraMap ℂ C2 (z2 r2))
                rw [map_mul, map_mul, Algebra.smul_def, Algebra.smul_def]
                ring
            rw [heq]
            exact K.add_mem (K.add_mem (K.smul_mem hr2 _) (K.smul_mem hr1 _)) (K.mul_mem hr1 hr2)
          add_mem' := by
            intro r1 r2 hr1 hr2
            change emb2 (r1 + r2) ∈ K
            have heq : emb2 (r1 + r2) = emb2 r1 + emb2 r2 := by
              apply Subtype.ext; apply Prod.ext
              · simp [emb2]
              · simp only [emb2, Subalgebra.coe_add, Prod.snd_add, map_add]; ring
            rw [heq]
            exact K.add_mem hr1 hr2
          algebraMap_mem' := by
            intro lam
            change emb2 (algebraMap ℂ C2 lam) ∈ K
            have heq : emb2 (algebraMap ℂ C2 lam) = 0 := by
              apply Subtype.ext; apply Prod.ext
              · simp [emb2]
              · simp [emb2, AlgHom.commutes]
            rw [heq]
            exact K.zero_mem }
      have htop : U2 = ⊤ := by
        rw [eq_top_iff, ← hS2, Algebra.adjoin_le_iff]
        intro s hs
        change emb2 s ∈ K
        exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs)))
      intro r
      have : r ∈ U2 := by rw [htop]; trivial
      exact this
    intro x _
    have hdecomp : x = algebraMap ℂ C (z1 x.1.1) + emb1 x.1.1 + emb2 x.1.2 := by
      apply Subtype.ext
      apply Prod.ext
      · change x.1.1 = algebraMap ℂ C1 (z1 x.1.1) + (x.1.1 - algebraMap ℂ C1 (z1 x.1.1)) + 0
        ring
      · have hm : z1 x.1.1 = z2 x.1.2 := x.2
        change x.1.2 = algebraMap ℂ C2 (z1 x.1.1) + 0 + (x.1.2 - algebraMap ℂ C2 (z2 x.1.2))
        rw [hm]
        ring
    rw [hdecomp]
    exact K.add_mem (K.add_mem (K.algebraMap_mem _) (hK1 x.1.1)) (hK2 x.1.2)
  have hdimC : ringKrullDim C = 1 := by
    letI : Algebra C (C1 × C2) := C.val.toRingHom.toAlgebra
    have hinj : Function.Injective (algebraMap C (C1 × C2)) := Subtype.val_injective
    have hint : Algebra.IsIntegral C (C1 × C2) := by
      refine ⟨fun x => ?_⟩
      let u1 : C := ⟨(x.1, algebraMap ℂ C2 (z1 x.1)), by simp [hmemC, AlgHom.commutes]⟩
      let u2 : C := ⟨(algebraMap ℂ C1 (z2 x.2 - z1 x.1), x.2 - algebraMap ℂ C2 (z1 x.1)), by
        simp [hmemC, map_sub, AlgHom.commutes]⟩
      have hx_eq : x = algebraMap C (C1 × C2) u1 + ((0 : C1), (1 : C2)) * algebraMap C (C1 × C2) u2 := by
        apply Prod.ext
        · change x.1 = x.1 + 0 * algebraMap ℂ C1 (z2 x.2 - z1 x.1)
          ring
        · change x.2 = algebraMap ℂ C2 (z1 x.1) + 1 * (x.2 - algebraMap ℂ C2 (z1 x.1))
          ring
      haveI : Nontrivial C := ⟨⟨0, 1, hidC.1⟩⟩
      have h01_int : IsIntegral C ((0 : C1), (1 : C2)) := by
        refine ⟨Polynomial.X ^ 2 - Polynomial.X, ?_, ?_⟩
        · exact Polynomial.monic_X_pow_sub (by rw [Polynomial.degree_X]; norm_num)
        · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X]
          apply Prod.ext
          · change (0 : C1) ^ 2 - 0 = 0; ring
          · change (1 : C2) ^ 2 - 1 = 0; ring
      rw [hx_eq]
      exact isIntegral_algebraMap.add (h01_int.mul isIntegral_algebraMap)
    rw [ringKrullDim_eq_of_isIntegral_of_injective hinj, ringKrullDim_prod_eq_one hdim1 hdim2]
  let c : A →ₐ[ℂ] C :=
    { toFun := fun a => ⟨(c1 a, c2 a), by
        change z1 (c1 a) = z2 (c2 a)
        have h1' := AlgHom.congr_fun hz1 a
        have h2' := AlgHom.congr_fun hz2 a
        exact h1'.trans h2'.symm⟩
      map_one' := Subtype.ext (Prod.ext (map_one c1) (map_one c2))
      map_mul' := fun a b => Subtype.ext (Prod.ext (map_mul c1 a b) (map_mul c2 a b))
      map_zero' := Subtype.ext (Prod.ext (map_zero c1) (map_zero c2))
      map_add' := fun a b => Subtype.ext (Prod.ext (map_add c1 a b) (map_add c2 a b))
      commutes' := fun r => Subtype.ext (Prod.ext (c1.commutes r) (c2.commutes r)) }
  let f' : C →ₐ[ℂ] ℂ := f1.comp ((AlgHom.fst ℂ C1 C2).comp C.val)
  let g' : C →ₐ[ℂ] ℂ := g2.comp ((AlgHom.snd ℂ C1 C2).comp C.val)
  refine ⟨C, inferInstance, inferInstance, hftC, hidC, hdimC, c, f', g', ?_, ?_⟩
  · ext a; exact AlgHom.congr_fun hf1 a
  · ext a; exact AlgHom.congr_fun hg2 a

/-! ### Section 2: Weak Nullstellensatz, idempotent lifting, and reduction to domains -/

private lemma exists_algHom_of_isMaximal {A : Type} [CommRing A] [Algebra ℂ A]
    (hft : Algebra.FiniteType ℂ A) (M : Ideal A) [M.IsMaximal] :
    ∃ f : A →ₐ[ℂ] ℂ, RingHom.ker f.toRingHom = M := by
  obtain ⟨m, π, hsurj⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := ℂ) (S := A)).mp hft
  let I : Ideal (MvPolynomial (Fin m) ℂ) := M.comap π.toRingHom
  have hI_max : I.IsMaximal := Ideal.comap_isMaximal_of_surjective π.toRingHom hsurj
  have hI_ne : I.radical ≠ ⊤ := by
    intro htop
    have h1 : (1 : MvPolynomial (Fin m) ℂ) ∈ I.radical := by rw [htop]; trivial
    rcases h1 with ⟨n, hn⟩
    rw [one_pow] at hn
    exact hI_max.ne_top (Ideal.eq_top_of_isUnit_mem I hn isUnit_one)
  have hzero_ne : (MvPolynomial.zeroLocus ℂ I).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hvan := MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (k := ℂ) (K := ℂ) I
    rw [hemp] at hvan
    apply hI_ne
    rw [← hvan, eq_top_iff]
    intro p _ x hx
    exact False.elim hx
  rcases hzero_ne with ⟨v, hv⟩
  let ev : MvPolynomial (Fin m) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval v
  have hle : I ≤ RingHom.ker ev.toRingHom := by
    intro p hp
    exact hv p hp
  have hev_ne : RingHom.ker ev.toRingHom ≠ ⊤ := by
    intro htop
    have h1 : (1 : MvPolynomial (Fin m) ℂ) ∈ RingHom.ker ev.toRingHom := by rw [htop]; trivial
    simp only [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  have hI_eq : I = RingHom.ker ev.toRingHom := hI_max.eq_of_le hev_ne hle
  have hker_le : RingHom.ker π.toRingHom ≤ RingHom.ker ev.toRingHom := by
    rw [← hI_eq]
    intro p hp
    change π p ∈ M
    have h0 : π p = 0 := hp
    rw [h0]
    exact M.zero_mem
  let f : A →ₐ[ℂ] ℂ :=
    { toFun := fun a => ev (Classical.choose (hsurj a))
      map_one' := by
        have h1 : π (Classical.choose (hsurj 1) - 1) = 0 := by
          rw [map_sub, Classical.choose_spec (hsurj 1), map_one, sub_self]
        have h2 : ev (Classical.choose (hsurj 1) - 1) = 0 := hker_le h1
        rw [map_sub, map_one, sub_eq_zero] at h2
        exact h2
      map_mul' := fun a b => by
        have h1 : π (Classical.choose (hsurj (a * b)) -
            Classical.choose (hsurj a) * Classical.choose (hsurj b)) = 0 := by
          rw [map_sub, map_mul, Classical.choose_spec (hsurj (a * b)),
            Classical.choose_spec (hsurj a), Classical.choose_spec (hsurj b), sub_self]
        have h2 : ev (Classical.choose (hsurj (a * b)) -
            Classical.choose (hsurj a) * Classical.choose (hsurj b)) = 0 := hker_le h1
        rw [map_sub, map_mul, sub_eq_zero] at h2
        exact h2
      map_zero' := by
        have h1 : π (Classical.choose (hsurj 0)) = 0 := Classical.choose_spec (hsurj 0)
        exact hker_le h1
      map_add' := fun a b => by
        have h1 : π (Classical.choose (hsurj (a + b)) -
            (Classical.choose (hsurj a) + Classical.choose (hsurj b))) = 0 := by
          rw [map_sub, map_add, Classical.choose_spec (hsurj (a + b)),
            Classical.choose_spec (hsurj a), Classical.choose_spec (hsurj b), sub_self]
        have h2 : ev (Classical.choose (hsurj (a + b)) -
            (Classical.choose (hsurj a) + Classical.choose (hsurj b))) = 0 := hker_le h1
        rw [map_sub, map_add, sub_eq_zero] at h2
        exact h2
      commutes' := fun r => by
        have h1 : π (Classical.choose (hsurj (algebraMap ℂ A r)) - MvPolynomial.C r) = 0 := by
          rw [map_sub, Classical.choose_spec (hsurj (algebraMap ℂ A r)),
            show π (MvPolynomial.C r) = algebraMap ℂ A r from π.commutes r, sub_self]
        have h2 : ev (Classical.choose (hsurj (algebraMap ℂ A r)) - MvPolynomial.C r) = 0 := hker_le h1
        rw [map_sub, sub_eq_zero] at h2
        simpa [ev] using h2 }
  have hf_comp : ∀ p : MvPolynomial (Fin m) ℂ, f (π p) = ev p := by
    intro p
    have h1 : π (Classical.choose (hsurj (π p)) - p) = 0 := by
      rw [map_sub, Classical.choose_spec (hsurj (π p)), sub_self]
    have h2 : ev (Classical.choose (hsurj (π p)) - p) = 0 := hker_le h1
    rw [map_sub, sub_eq_zero] at h2
    exact h2
  refine ⟨f, ?_⟩
  ext a
  obtain ⟨p, rfl⟩ := hsurj a
  change f (π p) = 0 ↔ π p ∈ M
  rw [hf_comp p]
  have : p ∈ I ↔ p ∈ RingHom.ker ev.toRingHom := by rw [hI_eq]
  exact this.symm

private lemma exists_nontrivial_idempotent_of_coprime_nil {A : Type} [CommRing A]
    {I J : Ideal A} (hsup : I ⊔ J = ⊤) (hinf : I ⊓ J ≤ nilradical A)
    (hI : I ≠ ⊤) (hJ : J ≠ ⊤) : ¬ HasExactlyTwoIdempotents A := by
  intro hid
  have h1mem : (1 : A) ∈ I ⊔ J := by rw [hsup]; trivial
  rw [Submodule.mem_sup] at h1mem
  rcases h1mem with ⟨a, haI, b, hbJ, hab⟩
  have hab_nil : a * b ∈ nilradical A :=
    hinf ⟨I.mul_mem_right b haI, J.mul_mem_left a hbJ⟩
  rcases hab_nil with ⟨k, hk⟩
  let N := k + 1
  have hpow : (a * b) ^ N = 0 := by
    change (a * b) ^ (k + 1) = 0
    rw [pow_succ, hk, zero_mul]
  let e1 : A := ∑ i ∈ (Finset.range (2 * N + 1)).filter (fun i => N ≤ i),
    (Nat.choose (2 * N) i : A) * a ^ i * b ^ (2 * N - i)
  let e2 : A := ∑ i ∈ (Finset.range (2 * N + 1)).filter (fun i => ¬ (N ≤ i)),
    (Nat.choose (2 * N) i : A) * a ^ i * b ^ (2 * N - i)
  have hsum : e1 + e2 = 1 := by
    dsimp only [e1, e2]
    rw [Finset.sum_filter_add_sum_filter_not]
    have hbin := add_pow a b (2 * N)
    rw [hab, one_pow] at hbin
    simpa [mul_assoc, mul_comm, mul_left_comm] using hbin.symm
  have he1_dvd : a ^ N ∣ e1 := by
    refine Finset.dvd_sum (fun i hi => ?_)
    have hNi : N ≤ i := (Finset.mem_filter.mp hi).2
    have hpow_a : a ^ N ∣ a ^ i := pow_dvd_pow a hNi
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpow_a _) _
  have he2_dvd : b ^ N ∣ e2 := by
    refine Finset.dvd_sum (fun i hi => ?_)
    have hi_lt : i < N := Nat.lt_of_not_le (Finset.mem_filter.mp hi).2
    have hNb : N ≤ 2 * N - i := by omega
    have hpow_b : b ^ N ∣ b ^ (2 * N - i) := pow_dvd_pow b hNb
    exact dvd_mul_of_dvd_right hpow_b _
  have he1_I : e1 ∈ I := by
    rcases he1_dvd with ⟨r, hr⟩
    rw [hr]
    have haN : a ^ N ∈ I := by
      change a ^ (k + 1) ∈ I
      rw [pow_succ]
      exact I.mul_mem_left _ haI
    exact I.mul_mem_right r haN
  have he2_J : e2 ∈ J := by
    rcases he2_dvd with ⟨r, hr⟩
    rw [hr]
    have hbN : b ^ N ∈ J := by
      change b ^ (k + 1) ∈ J
      rw [pow_succ]
      exact J.mul_mem_left _ hbJ
    exact J.mul_mem_right r hbN
  have hprod0 : e1 * e2 = 0 := by
    rcases he1_dvd with ⟨r1, hr1⟩
    rcases he2_dvd with ⟨r2, hr2⟩
    rw [hr1, hr2]
    calc (a ^ N * r1) * (b ^ N * r2) = (a * b) ^ N * (r1 * r2) := by rw [mul_pow]; ring
      _ = 0 * (r1 * r2) := by rw [hpow]
      _ = 0 := zero_mul _
  have hidem : IsIdempotentElem e1 := by
    change e1 * e1 = e1
    calc e1 * e1 = e1 * e1 + e1 * e2 := by rw [hprod0, add_zero]
      _ = e1 * (e1 + e2) := by ring
      _ = e1 * 1 := by rw [hsum]
      _ = e1 := mul_one e1
  rcases hid.2 e1 hidem with h0 | h1
  · rw [h0, zero_add] at hsum
    rw [hsum] at he2_J
    exact hJ (Ideal.eq_top_of_isUnit_mem J he2_J isUnit_one)
  · rw [h1] at he1_I
    exact hI (Ideal.eq_top_of_isUnit_mem I he1_I isUnit_one)

private lemma curveConn_of_domains
    (hdom : ∀ (B : Type) [CommRing B] [Algebra ℂ B] [IsDomain B],
      Algebra.FiniteType ℂ B → ∀ (f g : B →ₐ[ℂ] ℂ), CurveConn f g) :
    ∀ (A : Type) [CommRing A] [Algebra ℂ A],
      Algebra.FiniteType ℂ A → HasExactlyTwoIdempotents A →
        ∀ (f g : A →ₐ[ℂ] ℂ), CurveConn f g := by
  intro A _ _ hft hid f g
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  have hfin : (minimalPrimes A).Finite := minimalPrimes.finite_of_isNoetherianRing A
  classical
  let S : Finset (Ideal A) := hfin.toFinset
  have hmemS : ∀ P : Ideal A, P ∈ S ↔ P ∈ minimalPrimes A := fun P => hfin.mem_toFinset
  have hcomp_conn : ∀ (P : Ideal A) [P.IsPrime] (h1 h2 : A →ₐ[ℂ] ℂ),
      P ≤ RingHom.ker h1.toRingHom → P ≤ RingHom.ker h2.toRingHom → CurveConn h1 h2 := by
    intro P _ h1 h2 h1P h2P
    letI : IsDomain (A ⧸ P) := Ideal.Quotient.isDomain P
    have hftQ : Algebra.FiniteType ℂ (A ⧸ P) := Algebra.FiniteType.of_surjective
      (Ideal.Quotient.mkₐ ℂ P) Ideal.Quotient.mk_surjective
    let q1 : (A ⧸ P) →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ P h1 (fun a ha => h1P ha)
    let q2 : (A ⧸ P) →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ P h2 (fun a ha => h2P ha)
    have hconn := curveConn_comp (Ideal.Quotient.mkₐ ℂ P) (hdom (A ⧸ P) hftQ q1 q2)
    have hq1 : q1.comp (Ideal.Quotient.mkₐ ℂ P) = h1 := by ext a; rfl
    have hq2 : q2.comp (Ideal.Quotient.mkₐ ℂ P) = h2 := by ext a; rfl
    rwa [hq1, hq2] at hconn
  let S1 : Finset (Ideal A) := S.filter (fun P => ∀ h : A →ₐ[ℂ] ℂ, P ≤ RingHom.ker h.toRingHom → CurveConn f h)
  let S2 : Finset (Ideal A) := S.filter (fun P => ¬ ∀ h : A →ₐ[ℂ] ℂ, P ≤ RingHom.ker h.toRingHom → CurveConn f h)
  have hf_prime : (RingHom.ker f.toRingHom).IsPrime := by
    haveI : IsDomain ℂ := inferInstance
    exact RingHom.ker_isPrime f.toRingHom
  have hg_prime : (RingHom.ker g.toRingHom).IsPrime := by
    haveI : IsDomain ℂ := inferInstance
    exact RingHom.ker_isPrime g.toRingHom
  obtain ⟨Pf, hPf_min, hPf_le⟩ :=
    @Ideal.exists_minimalPrimes_le A _ ⊥ (RingHom.ker f.toRingHom) hf_prime bot_le
  obtain ⟨Pg, hPg_min, hPg_le⟩ :=
    @Ideal.exists_minimalPrimes_le A _ ⊥ (RingHom.ker g.toRingHom) hg_prime bot_le
  have hPf_S : Pf ∈ S := (hmemS Pf).mpr hPf_min
  have hPg_S : Pg ∈ S := (hmemS Pg).mpr hPg_min
  have hPf_S1 : Pf ∈ S1 := by
    rw [Finset.mem_filter]
    refine ⟨hPf_S, fun h hh => ?_⟩
    haveI : Pf.IsPrime := hPf_min.1.1
    exact hcomp_conn Pf f h hPf_le hh
  by_cases hPg_S1 : Pg ∈ S1
  · exact (Finset.mem_filter.mp hPg_S1).2 g hPg_le
  · exfalso
    have hPg_S2 : Pg ∈ S2 := Finset.mem_filter.mpr ⟨hPg_S, fun h => hPg_S1 (Finset.mem_filter.mpr ⟨hPg_S, h⟩)⟩
    let I : Ideal A := ⨅ P ∈ S1, P
    let J : Ideal A := ⨅ P ∈ S2, P
    have hI_ne : I ≠ ⊤ := by
      intro htop
      have hle : I ≤ Pf := Finset.inf_le (f := id) hPf_S1 |> fun h => by
        exact iInf₂_le Pf hPf_S1
      rw [htop] at hle
      exact hPf_min.1.1.ne_top (top_le_iff.mp hle)
    have hJ_ne : J ≠ ⊤ := by
      intro htop
      have hle : J ≤ Pg := iInf₂_le Pg hPg_S2
      rw [htop] at hle
      exact hPg_min.1.1.ne_top (top_le_iff.mp hle)
    have hinf_nil : I ⊓ J ≤ nilradical A := by
      intro a ha
      rw [nilradical, Ideal.radical_eq_sInf]
      refine Ideal.mem_sInf.mpr ?_
      rintro Q ⟨_, hQp⟩
      obtain ⟨P, hPmin, hPQ⟩ := @Ideal.exists_minimalPrimes_le A _ ⊥ Q hQp bot_le
      have hPS : P ∈ S := (hmemS P).mpr hPmin
      by_cases h1 : ∀ h : A →ₐ[ℂ] ℂ, P ≤ RingHom.ker h.toRingHom → CurveConn f h
      · have hPS1 : P ∈ S1 := Finset.mem_filter.mpr ⟨hPS, h1⟩
        exact hPQ ((iInf₂_le P hPS1 : I ≤ P) ha.1)
      · have hPS2 : P ∈ S2 := Finset.mem_filter.mpr ⟨hPS, h1⟩
        exact hPQ ((iInf₂_le P hPS2 : J ≤ P) ha.2)
    have hsup_top : I ⊔ J = ⊤ := by
      by_contra hne
      obtain ⟨M, hMmax, hIJ_M⟩ := Ideal.exists_le_maximal (I ⊔ J) hne
      obtain ⟨h, hker_h⟩ := exists_algHom_of_isMaximal hft M
      have hIM : I ≤ M := le_trans le_sup_left hIJ_M
      have hJM : J ≤ M := le_trans le_sup_right hIJ_M
      have hfin_prime : ∀ (T : Finset (Ideal A)), (⨅ P ∈ T, P) ≤ M → ∃ P ∈ T, P ≤ M := by
        intro T
        induction T using Finset.induction_on with
        | empty =>
          intro hle
          simp only [Finset.notMem_empty, iInf_false, iInf_top] at hle
          exact absurd (top_le_iff.mp hle) hMmax.ne_top
        | @insert P T hPT ih =>
          intro hle
          have heq : (⨅ Q ∈ insert P T, Q) = P ⊓ ⨅ Q ∈ T, Q := by
            refine le_antisymm ?_ ?_
            · exact le_inf (iInf₂_le P (Finset.mem_insert_self P T))
                (le_iInf₂ fun Q hQ => iInf₂_le Q (Finset.mem_insert_of_mem hQ))
            · refine le_iInf₂ fun Q hQ => ?_
              rcases Finset.mem_insert.mp hQ with rfl | hQT
              · exact inf_le_left
              · exact le_trans inf_le_right (iInf₂_le Q hQT)
          rw [heq] at hle
          rcases hMmax.isPrime.inf_le.mp hle with hPM | hTM
          · exact ⟨P, Finset.mem_insert_self P T, hPM⟩
          · obtain ⟨Q, hQT, hQM⟩ := ih hTM
            exact ⟨Q, Finset.mem_insert_of_mem hQT, hQM⟩
      obtain ⟨P1, hP1_S1, hP1_M⟩ := hfin_prime S1 hIM
      obtain ⟨P2, hP2_S2, hP2_M⟩ := hfin_prime S2 hJM
      have hconn_fh : CurveConn f h :=
        (Finset.mem_filter.mp hP1_S1).2 h (by rw [hker_h]; exact hP1_M)
      have hP2_min : P2 ∈ minimalPrimes A := (hmemS P2).mp (Finset.mem_filter.mp hP2_S2).1
      haveI : P2.IsPrime := hP2_min.1.1
      apply (Finset.mem_filter.mp hP2_S2).2
      intro h2 hh2
      exact curveConn_trans hconn_fh (hcomp_conn P2 h h2 (by rw [hker_h]; exact hP2_M) hh2)
    exact exists_nontrivial_idempotent_of_coprime_nil hsup_top hinf_nil hI_ne hJ_ne hid

/-! ### Section 3: Nonzero evaluation over `ℂ` and Noether normalization -/

private lemma mvPoly_exists_eval_ne_zero :
    ∀ {d : ℕ} {F : MvPolynomial (Fin d) ℂ}, F ≠ 0 → ∃ v : Fin d → ℂ, MvPolynomial.eval v F ≠ 0 := by
  intro d
  induction d with
  | zero =>
    intro F hF
    refine ⟨Fin.elim0, ?_⟩
    have hC_all : ∀ G : MvPolynomial (Fin 0) ℂ, G = MvPolynomial.C (MvPolynomial.eval Fin.elim0 G) := by
      intro G
      induction G using MvPolynomial.induction_on with
      | C a => rw [MvPolynomial.eval_C]
      | add p q ihp ihq => rw [map_add, map_add]; exact congrArg₂ (· + ·) ihp ihq
      | mul_X p i _ => exact Fin.elim0 i
    have hC : F = MvPolynomial.C (MvPolynomial.eval Fin.elim0 F) := hC_all F
    intro h0
    apply hF
    rw [hC, h0, map_zero]
  | succ d ih =>
    intro F hF
    let P : Polynomial (MvPolynomial (Fin d) ℂ) := MvPolynomial.finSuccEquiv ℂ d F
    have hP : P ≠ 0 := fun h0 => hF ((MvPolynomial.finSuccEquiv ℂ d).injective (by simpa [P] using h0))
    have hlead : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
    obtain ⟨v', hv'⟩ := ih hlead
    let q : Polynomial ℂ := P.map (MvPolynomial.eval v')
    have hq_ne : q ≠ 0 := by
      intro hq0
      have hc := congrArg (fun p : Polynomial ℂ => p.coeff P.natDegree) hq0
      simp only [q, Polynomial.coeff_map, Polynomial.coeff_zero, Polynomial.coeff_natDegree] at hc
      exact hv' hc
    obtain ⟨c0, hc0⟩ := Infinite.exists_notMem_finset q.roots.toFinset
    have hval0 : q.eval c0 ≠ 0 := by
      intro h0
      apply hc0
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne]
      exact h0
    refine ⟨Fin.cons c0 v', ?_⟩
    have hev : MvPolynomial.eval (Fin.cons c0 v') F = q.eval c0 := by
      have h1 := MvPolynomial.eval_eq_eval_mv_eval' (R := ℂ) v' c0 F
      simpa [P, q, Polynomial.eval_map] using h1
    rw [hev]
    exact hval0

private lemma isIntegral_of_surjective_algHom {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (φ : S →ₐ[R] T) (hsurj : Function.Surjective φ)
    [Algebra.IsIntegral R S] : Algebra.IsIntegral R T := by
  refine ⟨fun t => ?_⟩
  obtain ⟨s, rfl⟩ := hsurj t
  exact (Algebra.IsIntegral.isIntegral s).map φ

private lemma exists_noether_normalization :
    ∀ (m : ℕ) (B : Type) [CommRing B] [Algebra ℂ B] [Nontrivial B]
      (φ : MvPolynomial (Fin m) ℂ →ₐ[ℂ] B), Function.Surjective φ →
      ∃ (d : ℕ) (ψ : MvPolynomial (Fin d) ℂ →ₐ[ℂ] B),
        Function.Injective ψ ∧
          @Algebra.IsIntegral (MvPolynomial (Fin d) ℂ) B _ _ ψ.toRingHom.toAlgebra := by
  intro m
  induction m with
  | zero =>
    intro B _ _ _ φ hsurj
    refine ⟨0, φ, ?_, ?_⟩
    · have e := MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)
      have hinjC : Function.Injective (φ.comp e.symm.toAlgHom) :=
        (φ.comp e.symm.toAlgHom).toRingHom.injective
      intro x y hxy
      apply e.injective
      apply hinjC
      change φ (e.symm (e x)) = φ (e.symm (e y))
      simpa using hxy
    · letI : Algebra (MvPolynomial (Fin 0) ℂ) B := φ.toRingHom.toAlgebra
      refine ⟨fun b => ?_⟩
      obtain ⟨p, rfl⟩ := hsurj b
      exact isIntegral_algebraMap
  | succ m ih =>
    intro B _ _ _ φ hsurj
    by_cases hinj : Function.Injective φ
    · refine ⟨m + 1, φ, hinj, ?_⟩
      letI : Algebra (MvPolynomial (Fin (m + 1)) ℂ) B := φ.toRingHom.toAlgebra
      refine ⟨fun b => ?_⟩
      obtain ⟨p, rfl⟩ := hsurj b
      exact isIntegral_algebraMap
    · have hexF : ∃ F : MvPolynomial (Fin (m + 1)) ℂ, F ≠ 0 ∧ φ F = 0 := by
        by_contra h
        push Not at h
        apply hinj
        intro x y hxy
        by_contra hne
        have hsub : x - y ≠ 0 := sub_ne_zero.mpr hne
        exact h (x - y) hsub (by rw [map_sub, hxy, sub_self])
      rcases hexF with ⟨F, hF0, hFker⟩
      let N := F.totalDegree
      have hN_pos : 1 ≤ N := by
        by_contra h0
        have hN0 : N = 0 := by omega
        have hFC : F = MvPolynomial.C (F.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hN0
        have hc0 : F.coeff 0 ≠ 0 := fun h => hF0 (by rw [hFC, h, map_zero])
        have h1 : algebraMap ℂ B (F.coeff 0) = 0 := by
          have := hFker
          rw [hFC] at this
          simpa using this
        have hinv := congrArg (fun x => algebraMap ℂ B (F.coeff 0)⁻¹ * x) h1
        rw [← map_mul, inv_mul_cancel₀ hc0, map_one, mul_zero] at hinv
        exact one_ne_zero hinv
      let Fhom : MvPolynomial (Fin (m + 1)) ℂ := MvPolynomial.homogeneousComponent N F
      have hFhom_ne : Fhom ≠ 0 := by
        intro h0
        have hex_d : ∃ d ∈ F.support, d.sum (fun _ e => e) = N := by
          have hsupp : F.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun hempty => hF0
            (by
              apply MvPolynomial.ext; intro s
              rw [MvPolynomial.coeff_zero]
              exact MvPolynomial.notMem_support_iff.mp (by rw [hempty]; exact Finset.notMem_empty s)))
          obtain ⟨d, hd, hmax⟩ := Finset.exists_mem_eq_sup F.support hsupp (fun s => s.sum (fun _ e => e))
          exact ⟨d, hd, hmax.symm⟩
        rcases hex_d with ⟨d, hd, hdN⟩
        have hc := congrArg (fun p : MvPolynomial (Fin (m + 1)) ℂ => p.coeff d) h0
        have hdN' : Finsupp.degree d = N := hdN
        rw [MvPolynomial.coeff_homogeneousComponent, if_pos hdN', MvPolynomial.coeff_zero] at hc
        exact (MvPolynomial.mem_support_iff.mp hd) hc
      obtain ⟨v0, hv0⟩ := mvPoly_exists_eval_ne_zero hFhom_ne
      have hex_i0 : ∃ i0 : Fin (m + 1), v0 i0 ≠ 0 := by
        by_contra hall
        push Not at hall
        have hvz : v0 = 0 := funext hall
        have hzero : MvPolynomial.eval 0 Fhom = 0 := by
          rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq,
            MvPolynomial.coeff_homogeneousComponent, if_neg (by simp; omega)]
        rw [hvz] at hv0
        exact hv0 hzero
      rcases hex_i0 with ⟨i0, hi0⟩
      let perm : Equiv.Perm (Fin (m + 1)) := Equiv.swap i0 0
      let v : Fin (m + 1) → ℂ := fun i => (v0 i0)⁻¹ * v0 (perm i)
      have hv_zero : v 0 = 1 := by
        dsimp only [v, perm]
        rw [Equiv.swap_apply_right, inv_mul_cancel₀ hi0]
      let F1 : MvPolynomial (Fin (m + 1)) ℂ := MvPolynomial.rename perm F
      let φ1 : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] B := φ.comp (MvPolynomial.renameEquiv ℂ perm).symm.toAlgHom
      have hφ1_surj : Function.Surjective φ1 :=
        hsurj.comp (MvPolynomial.renameEquiv ℂ perm).symm.surjective
      have hφ1_F1 : φ1 F1 = 0 := by
        dsimp only [φ1, F1]
        have : (MvPolynomial.renameEquiv ℂ perm).symm (MvPolynomial.rename perm F) = F :=
          (MvPolynomial.renameEquiv ℂ perm).symm_apply_apply F
        change φ ((MvPolynomial.renameEquiv ℂ perm).symm (MvPolynomial.rename perm F)) = 0
        rw [this, hFker]
      let shearVal : Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℂ :=
        Fin.cons (MvPolynomial.X 0) (fun j => MvPolynomial.X j.succ + MvPolynomial.C (v j.succ) * MvPolynomial.X 0)
      let invShearVal : Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℂ :=
        Fin.cons (MvPolynomial.X 0) (fun j => MvPolynomial.X j.succ - MvPolynomial.C (v j.succ) * MvPolynomial.X 0)
      let σ : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin (m + 1)) ℂ := MvPolynomial.aeval shearVal
      let σinv : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin (m + 1)) ℂ := MvPolynomial.aeval invShearVal
      have hσ_left : σinv.comp σ = AlgHom.id ℂ _ := by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [σ, σinv, shearVal, invShearVal]
        · simp [σ, σinv, shearVal, invShearVal]
      have hσ_right : σ.comp σinv = AlgHom.id ℂ _ := by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [σ, σinv, shearVal, invShearVal]
        · simp [σ, σinv, shearVal, invShearVal]
      let G : MvPolynomial (Fin (m + 1)) ℂ := σ F1
      let P : Polynomial (MvPolynomial (Fin m) ℂ) := MvPolynomial.finSuccEquiv ℂ m G
      have hfinC : ∀ c : ℂ, MvPolynomial.finSuccEquiv ℂ m (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
        intro c
        have hc := (MvPolynomial.finSuccEquiv ℂ m).commutes c
        rw [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq] at hc
        exact hc
      have hlead_val : P.coeff N = MvPolynomial.C ((v0 i0)⁻¹ ^ N * MvPolynomial.eval v0 Fhom) := by
        have heval_zero : ∀ p : MvPolynomial (Fin (m + 1)) ℂ,
            (MvPolynomial.finSuccEquiv ℂ m (σ p)).coeff N =
              MvPolynomial.C (MvPolynomial.eval v (MvPolynomial.homogeneousComponent N p)) →
            True := fun _ _ => trivial
        -- Directly evaluate coefficient of X 0 ^ N in G = σ F1 via monomial expansion
        have hF1_deg : F1.totalDegree ≤ N := MvPolynomial.totalDegree_rename_le perm F
        have hmon : ∀ (s : Fin (m + 1) →₀ ℕ), s.sum (fun _ e => e) ≤ N →
            (MvPolynomial.finSuccEquiv ℂ m (σ (MvPolynomial.monomial s (1 : ℂ)))).coeff N =
              if s.sum (fun _ e => e) = N then
                MvPolynomial.C (∏ i : Fin (m + 1), v i ^ s i)
              else 0 := by
          intro s hs
          have hσ_mon : σ (MvPolynomial.monomial s (1 : ℂ)) = ∏ i : Fin (m + 1), (shearVal i) ^ s i := by
            dsimp only [σ]
            rw [MvPolynomial.aeval_monomial, map_one, one_mul,
              Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
          rw [hσ_mon, map_prod]
          have hprod_eq : ∏ i : Fin (m + 1), MvPolynomial.finSuccEquiv ℂ m (shearVal i ^ s i) =
              ∏ i : Fin (m + 1), (Polynomial.C (if h : i = 0 then (0 : MvPolynomial (Fin m) ℂ) else
                MvPolynomial.X (i.pred h)) + Polynomial.C (MvPolynomial.C (v i)) * Polynomial.X) ^ s i := by
            refine Finset.prod_congr rfl (fun i _ => ?_)
            rw [map_pow]
            congr 1
            refine Fin.cases ?_ (fun j => ?_) i
            · simp [shearVal, hv_zero, MvPolynomial.finSuccEquiv_X_zero]
            · simp [shearVal, MvPolynomial.finSuccEquiv_X_succ, MvPolynomial.finSuccEquiv_X_zero, hfinC]
          rw [hprod_eq]
          let lin : Fin (m + 1) → Polynomial (MvPolynomial (Fin m) ℂ) := fun i =>
            Polynomial.C (if h : i = 0 then (0 : MvPolynomial (Fin m) ℂ) else MvPolynomial.X (i.pred h)) +
              Polynomial.C (MvPolynomial.C (v i)) * Polynomial.X
          have hdeg_lin : ∀ i, (lin i).natDegree ≤ 1 := by
            intro i
            dsimp only [lin]
            refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
            · simp
            · exact le_trans (Polynomial.natDegree_mul_le) (by simp)
          have hcoeff1_lin : ∀ i, (lin i).coeff 1 = MvPolynomial.C (v i) := by
            intro i; simp [lin]
          have hdeg_pow : ∀ i, ((lin i) ^ s i).natDegree ≤ s i := fun i =>
            le_trans Polynomial.natDegree_pow_le (by have := hdeg_lin i; nlinarith)
          have hcoeff_pow : ∀ i, ((lin i) ^ s i).coeff (s i) = MvPolynomial.C (v i ^ s i) := by
            intro i
            induction (s i) with
            | zero => simp
            | succ k ihk =>
              rw [pow_succ, Polynomial.coeff_mul, Finset.sum_eq_single (k, 1)]
              · rw [ihk, hcoeff1_lin i, ← map_mul, pow_succ]
              · intro x hx hne
                have hx' : x.1 + x.2 = k + 1 := by simpa using hx
                by_cases hx2 : x.2 ≤ 1
                · have hx1 : k < x.1 := by
                    by_contra hle
                    have : x.1 = k ∧ x.2 = 1 := by omega
                    exact hne (Prod.ext this.1 this.2)
                  have hdegk : ((lin i) ^ k).natDegree ≤ k :=
                    le_trans Polynomial.natDegree_pow_le (by have := hdeg_lin i; nlinarith)
                  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegk hx1), zero_mul]
                · have hx2' : (lin i).natDegree < x.2 := lt_of_le_of_lt (hdeg_lin i) (by omega)
                  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hx2', mul_zero]
              · intro hnot; exact absurd (by simp) hnot
          have hsum_s : ∑ i : Fin (m + 1), s i = s.sum (fun _ e => e) :=
            (Finsupp.sum_fintype s (fun _ e => e) (fun _ => rfl)).symm
          have hdeg_all : (∏ i : Fin (m + 1), (lin i) ^ s i).natDegree ≤ s.sum (fun _ e => e) := by
            rw [← hsum_s]
            exact le_trans (Polynomial.natDegree_prod_le _ _) (Finset.sum_le_sum (fun i _ => hdeg_pow i))
          by_cases hEq : s.sum (fun _ e => e) = N
          · rw [if_pos hEq]
            have htop_prod : ∀ (T : Finset (Fin (m + 1))),
                (∏ i ∈ T, (lin i) ^ s i).coeff (∑ i ∈ T, s i) =
                  MvPolynomial.C (∏ i ∈ T, v i ^ s i) := by
              intro T
              induction T using Finset.induction_on with
              | empty => simp
              | @insert i T hi ihT =>
                rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
                have hdegT : (∏ j ∈ T, (lin j) ^ s j).natDegree ≤ ∑ j ∈ T, s j :=
                  le_trans (Polynomial.natDegree_prod_le _ _) (Finset.sum_le_sum (fun j _ => hdeg_pow j))
                rw [Polynomial.coeff_mul, Finset.sum_eq_single (s i, ∑ j ∈ T, s j)]
                · rw [hcoeff_pow i, ihT, ← map_mul]
                · intro x hx hne
                  have hx' : x.1 + x.2 = s i + ∑ j ∈ T, s j := by simpa using hx
                  by_cases h1 : s i < x.1
                  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg_pow i) h1), zero_mul]
                  · have h2 : ∑ j ∈ T, s j < x.2 := by
                      by_contra hle2
                      have : x.1 = s i ∧ x.2 = ∑ j ∈ T, s j := by omega
                      exact hne (Prod.ext this.1 this.2)
                    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegT h2), mul_zero]
                · intro hnot; exact absurd (by simp) hnot
            rw [← hEq, ← hsum_s]
            exact htop_prod Finset.univ
          · rw [if_neg hEq]
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_all (by omega))
        have hF1_eq : F1 = ∑ s ∈ F1.support, MvPolynomial.C (F1.coeff s) * MvPolynomial.monomial s 1 := by
          conv_lhs => rw [F1.as_sum]
          refine Finset.sum_congr rfl (fun s _ => ?_)
          rw [MvPolynomial.C_mul_monomial, mul_one]
        have hP_coeff : P.coeff N =
            ∑ s ∈ F1.support, MvPolynomial.C (F1.coeff s) *
              (MvPolynomial.finSuccEquiv ℂ m (σ (MvPolynomial.monomial s 1))).coeff N := by
          dsimp only [P, G]
          conv_lhs => rw [hF1_eq]
          rw [map_sum, map_sum, Polynomial.finset_sum_coeff]
          refine Finset.sum_congr rfl (fun s _ => ?_)
          rw [map_mul, map_mul]
          have hC : MvPolynomial.finSuccEquiv ℂ m (σ (MvPolynomial.C (F1.coeff s))) =
              Polynomial.C (MvPolynomial.C (F1.coeff s)) := by
            dsimp only [σ]
            rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
            have hc := (MvPolynomial.finSuccEquiv ℂ m).commutes (F1.coeff s)
            rw [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq] at hc
            exact hc
          rw [hC, Polynomial.coeff_C_mul]
        rw [hP_coeff]
        have hsum_eval : (∑ s ∈ F1.support, MvPolynomial.C (F1.coeff s) *
              (MvPolynomial.finSuccEquiv ℂ m (σ (MvPolynomial.monomial s 1))).coeff N) =
            MvPolynomial.C (∑ s ∈ F1.support,
              if s.sum (fun _ e => e) = N then F1.coeff s * ∏ i : Fin (m + 1), v i ^ s i else 0) := by
          rw [map_sum]
          refine Finset.sum_congr rfl (fun s hs => ?_)
          have hsN : s.sum (fun _ e => e) ≤ N :=
            le_trans (MvPolynomial.le_totalDegree hs) hF1_deg
          rw [hmon s hsN]
          split_ifs
          · rw [← map_mul]
          · simp
        rw [hsum_eval]
        congr 1
        have hFhom_eval : MvPolynomial.eval v (MvPolynomial.homogeneousComponent N F1) =
            ∑ s ∈ F1.support, if s.sum (fun _ e => e) = N then
              F1.coeff s * ∏ i : Fin (m + 1), v i ^ s i else 0 := by
          rw [MvPolynomial.eval_eq']
          have hsub : (MvPolynomial.homogeneousComponent N F1).support ⊆ F1.support := by
            intro s hs
            rw [MvPolynomial.mem_support_iff] at hs ⊢
            rw [MvPolynomial.coeff_homogeneousComponent] at hs
            split_ifs at hs with h
            · exact hs
            · exact absurd rfl hs
          rw [Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl (fun s _ => ?_)
            rw [MvPolynomial.coeff_homogeneousComponent]
            change (if s.sum (fun _ e => e) = N then MvPolynomial.coeff s F1 else 0) *
                ∏ i : Fin (m + 1), v i ^ s i = _
            split_ifs <;> simp
          · intro s _ hnot
            rw [MvPolynomial.notMem_support_iff] at hnot
            rw [hnot, zero_mul]
        rw [← hFhom_eval]
        have hhom_ren_all : ∀ p : MvPolynomial (Fin (m + 1)) ℂ,
            MvPolynomial.homogeneousComponent N (MvPolynomial.rename perm p) =
              MvPolynomial.rename perm (MvPolynomial.homogeneousComponent N p) := by
          intro p
          induction p using MvPolynomial.induction_on' with
          | monomial s c =>
            rw [MvPolynomial.rename_monomial]
            have hsum_eq : Finsupp.degree (Finsupp.mapDomain perm s) = Finsupp.degree s := by
              change (Finsupp.mapDomain perm s).sum (fun _ e => e) = s.sum (fun _ e => e)
              rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
            have hhom_s : MvPolynomial.homogeneousComponent N (MvPolynomial.monomial s c) =
                if Finsupp.degree s = N then MvPolynomial.monomial s c else 0 := by
              ext u; rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_monomial]
              by_cases hu : s = u
              · subst hu; rw [if_pos rfl]; split_ifs <;> simp
              · rw [if_neg hu, ite_self]; split_ifs <;> simp [hu]
            ext t
            rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_monomial, hhom_s]
            by_cases ht : Finsupp.mapDomain perm s = t
            · subst ht
              rw [if_pos rfl, hsum_eq]
              split_ifs
              · rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial, if_pos rfl]
              · simp
            · rw [if_neg ht, ite_self]
              split_ifs
              · rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial, if_neg ht]
              · simp
          | add p1 p2 ih1 ih2 =>
            rw [map_add, map_add, map_add, map_add, ih1, ih2]
        have hhom_ren : MvPolynomial.homogeneousComponent N F1 =
            MvPolynomial.rename perm Fhom := hhom_ren_all F
        rw [hhom_ren, MvPolynomial.eval_rename]
        have hv_comp : v ∘ perm = fun i => (v0 i0)⁻¹ * v0 i := by
          ext i
          dsimp only [Function.comp_def, v, perm]
          rw [Equiv.swap_apply_self]
        rw [hv_comp]
        have hhom_scale_all : ∀ p : MvPolynomial (Fin (m + 1)) ℂ,
            MvPolynomial.eval (fun i => (v0 i0)⁻¹ * v0 i) (MvPolynomial.homogeneousComponent N p) =
              (v0 i0)⁻¹ ^ N * MvPolynomial.eval v0 (MvPolynomial.homogeneousComponent N p) := by
          intro p
          induction p using MvPolynomial.induction_on' with
          | monomial s c =>
            have hhom_s : MvPolynomial.homogeneousComponent N (MvPolynomial.monomial s c) =
                if Finsupp.degree s = N then MvPolynomial.monomial s c else 0 := by
              ext u; rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_monomial]
              by_cases hu : s = u
              · subst hu; rw [if_pos rfl]; split_ifs <;> simp
              · rw [if_neg hu, ite_self]; split_ifs <;> simp [hu]
            rw [hhom_s]
            split_ifs with hdeg
            · rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial,
                Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
                Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
              simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
              have hsum_deg : ∑ i : Fin (m + 1), s i = N := by
                rw [← hdeg]
                exact (Finsupp.sum_fintype s (fun _ e => e) (fun _ => rfl)).symm
              rw [hsum_deg]
              ring
            · simp
          | add p1 p2 ih1 ih2 =>
            rw [map_add, map_add, map_add, ih1, ih2, mul_add]
        exact hhom_scale_all F
      have hP_deg : P.natDegree ≤ N := by
        have hF1_deg : F1.totalDegree ≤ N := MvPolynomial.totalDegree_rename_le perm F
        have hG_deg : G.totalDegree ≤ N := by
          have hdeg_s : ∀ i : Fin (m + 1), (shearVal i).totalDegree ≤ 1 := by
            intro i
            refine Fin.cases ?_ (fun j => ?_) i
            · simp [shearVal]
            · dsimp only [shearVal]
              refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp) ?_)
              exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp)
          have hdeg_pow : ∀ (f : MvPolynomial (Fin (m + 1)) ℂ) (k : ℕ),
              (f ^ k).totalDegree ≤ k * f.totalDegree := by
            intro f k
            induction k with
            | zero => simp
            | succ k ihk =>
              rw [pow_succ, Nat.succ_mul]
              exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add ihk le_rfl)
          have hdeg_prod : ∀ (S : Finset (Fin (m + 1))) (g : Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℂ),
              (∏ i ∈ S, g i).totalDegree ≤ ∑ i ∈ S, (g i).totalDegree := by
            classical
            intro S g
            induction S using Finset.induction_on with
            | empty => simp
            | @insert a S ha ihS =>
              rw [Finset.prod_insert ha, Finset.sum_insert ha]
              exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add le_rfl ihS)
          have hdeg_sum : ∀ (S : Finset (Fin (m + 1) →₀ ℕ)) (g : (Fin (m + 1) →₀ ℕ) → MvPolynomial (Fin (m + 1)) ℂ),
              (∑ s ∈ S, g s).totalDegree ≤ S.sup (fun s => (g s).totalDegree) := by
            classical
            intro S g
            induction S using Finset.induction_on with
            | empty => simp
            | @insert a S ha ihS =>
              rw [Finset.sum_insert ha, Finset.sup_insert]
              exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le_max le_rfl ihS)
          have hF1_sum : F1 = ∑ s ∈ F1.support, MvPolynomial.monomial s (MvPolynomial.coeff s F1) :=
            F1.as_sum
          have hG_eq : G = ∑ s ∈ F1.support, σ (MvPolynomial.monomial s (MvPolynomial.coeff s F1)) := by
            conv_lhs => rw [show G = σ F1 from rfl, hF1_sum, map_sum]
          rw [hG_eq]
          refine le_trans (hdeg_sum _ _) ?_
          rw [Finset.sup_le_iff]
          intro s hs
          dsimp only [σ]
          rw [MvPolynomial.aeval_monomial,
            Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
          refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
          rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
          refine le_trans (hdeg_prod Finset.univ _) ?_
          have hsum_le : ∑ i : Fin (m + 1), ((shearVal i) ^ s i).totalDegree ≤ ∑ i : Fin (m + 1), s i := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            exact le_trans (hdeg_pow (shearVal i) (s i))
              (le_trans (Nat.mul_le_mul_left (s i) (hdeg_s i)) (by simp))
          have hsum_eq : ∑ i : Fin (m + 1), s i = s.sum (fun _ e => e) :=
            (Finsupp.sum_fintype s (fun _ e => e) (fun _ => rfl)).symm
          exact le_trans hsum_le (hsum_eq ▸ le_trans (MvPolynomial.le_totalDegree hs) hF1_deg)
        have hP_le_G : P.natDegree ≤ G.totalDegree := by
          have hP_sum : P = ∑ s ∈ G.support,
              MvPolynomial.finSuccEquiv ℂ m (MvPolynomial.monomial s (MvPolynomial.coeff s G)) := by
            conv_lhs => rw [show P = MvPolynomial.finSuccEquiv ℂ m G from rfl, G.as_sum, map_sum]
          rw [hP_sum]
          refine le_trans (Polynomial.natDegree_sum_le G.support _) ?_
          rw [Finset.fold_max_le]
          refine ⟨Nat.zero_le _, fun s hs => ?_⟩
          dsimp only [Function.comp_def]
          rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd,
            Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => by simp)]
          refine le_trans Polynomial.natDegree_mul_le ?_
          have hfinC : MvPolynomial.finSuccEquiv ℂ m (MvPolynomial.C (MvPolynomial.coeff s G)) =
              Polynomial.C (MvPolynomial.C (MvPolynomial.coeff s G)) := by
            have hc := (MvPolynomial.finSuccEquiv ℂ m).commutes (MvPolynomial.coeff s G)
            rw [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq] at hc
            exact hc
          rw [hfinC, Polynomial.natDegree_C, zero_add]
          refine le_trans (Polynomial.natDegree_prod_le Finset.univ _) ?_
          have hX_deg : ∀ i : Fin (m + 1),
              ((MvPolynomial.finSuccEquiv ℂ m) ((MvPolynomial.X i : MvPolynomial (Fin (m + 1)) ℂ) ^ s i)).natDegree ≤ s i := by
            intro i
            rw [map_pow]
            refine le_trans Polynomial.natDegree_pow_le ?_
            have h1 : ((MvPolynomial.finSuccEquiv ℂ m) (MvPolynomial.X i : MvPolynomial (Fin (m + 1)) ℂ)).natDegree ≤ 1 := by
              refine Fin.cases ?_ (fun j => ?_) i
              · rw [MvPolynomial.finSuccEquiv_X_zero]; exact Polynomial.natDegree_X_le
              · rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.natDegree_C]; exact Nat.zero_le 1
            exact le_trans (Nat.mul_le_mul_left (s i) h1) (by simp)
          have hsum_le : ∑ i : Fin (m + 1),
              ((MvPolynomial.finSuccEquiv ℂ m) ((MvPolynomial.X i : MvPolynomial (Fin (m + 1)) ℂ) ^ s i)).natDegree ≤
              ∑ i : Fin (m + 1), s i := Finset.sum_le_sum (fun i _ => hX_deg i)
          have hsum_eq : ∑ i : Fin (m + 1), s i = s.sum (fun _ e => e) :=
            (Finsupp.sum_fintype s (fun _ e => e) (fun _ => rfl)).symm
          exact le_trans hsum_le (hsum_eq ▸ MvPolynomial.le_totalDegree hs)
        exact le_trans hP_le_G hG_deg
      let c_lead : ℂ := (v0 i0)⁻¹ ^ N * MvPolynomial.eval v0 Fhom
      have hc_lead : c_lead ≠ 0 := mul_ne_zero (pow_ne_zero N (inv_ne_zero hi0)) hv0
      let Pmon : Polynomial (MvPolynomial (Fin m) ℂ) :=
        Polynomial.C (MvPolynomial.C c_lead⁻¹) * P
      have hPmon_monic : Pmon.Monic := by
        have hdeg_eq : P.natDegree = N := by
          refine le_antisymm hP_deg (Polynomial.le_natDegree_of_ne_zero ?_)
          rw [hlead_val]
          exact MvPolynomial.C_ne_zero.mpr hc_lead
        have hdeg_mon : Pmon.natDegree = N := by
          dsimp only [Pmon]
          rw [Polynomial.natDegree_C_mul (MvPolynomial.C_ne_zero.mpr (inv_ne_zero hc_lead)), hdeg_eq]
        rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_mon]
        dsimp only [Pmon]
        rw [Polynomial.coeff_C_mul, hlead_val, ← map_mul, inv_mul_cancel₀ hc_lead, map_one]
      let φ2 : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] B := φ1.comp σinv
      have hφ2_surj : Function.Surjective φ2 := by
        intro b
        obtain ⟨x, rfl⟩ := hφ1_surj b
        refine ⟨σ x, ?_⟩
        change φ1 (σinv (σ x)) = φ1 x
        have : σinv (σ x) = x := AlgHom.congr_fun hσ_left x
        rw [this]
      let ι_rest : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin (m + 1)) ℂ :=
        MvPolynomial.rename Fin.succ
      let B' : Subalgebra ℂ B := (φ2.comp ι_rest).range
      haveI : Nontrivial B' := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
      let φ' : MvPolynomial (Fin m) ℂ →ₐ[ℂ] B' := (φ2.comp ι_rest).rangeRestrict
      have hφ'_surj : Function.Surjective φ' := AlgHom.rangeRestrict_surjective _
      obtain ⟨d, ψ', hψ'_inj, hψ'_int⟩ := ih B' φ' hφ'_surj
      let ψ : MvPolynomial (Fin d) ℂ →ₐ[ℂ] B := B'.val.comp ψ'
      have hψ_inj : Function.Injective ψ := Subtype.val_injective.comp hψ'_inj
      letI : Algebra (MvPolynomial (Fin d) ℂ) B' := ψ'.toRingHom.toAlgebra
      letI : Algebra (MvPolynomial (Fin d) ℂ) B := ψ.toRingHom.toAlgebra
      haveI : IsScalarTower (MvPolynomial (Fin d) ℂ) B' B :=
        IsScalarTower.of_algebraMap_eq (fun _ => rfl)
      have hX0_int : IsIntegral B' (φ2 (MvPolynomial.X 0)) := by
        refine ⟨Pmon.map φ'.toRingHom, hPmon_monic.map φ'.toRingHom, ?_⟩
        have hcomp_eval : Polynomial.aeval (φ2 (MvPolynomial.X 0)) (Pmon.map φ'.toRingHom) =
            φ2 (MvPolynomial.C c_lead⁻¹ * G) := by
          have h1 : ∀ Q : Polynomial (MvPolynomial (Fin m) ℂ),
              Polynomial.aeval (φ2 (MvPolynomial.X 0)) (Q.map φ'.toRingHom) =
                φ2 ((MvPolynomial.finSuccEquiv ℂ m).symm Q) := by
            intro Q
            induction Q using Polynomial.induction_on' with
            | add p q ihp ihq => rw [Polynomial.map_add, map_add, map_add, map_add, ihp, ihq]
            | monomial k r =>
              simp only [Polynomial.map_monomial, Polynomial.aeval_monomial]
              have hren : (MvPolynomial.finSuccEquiv ℂ m) (MvPolynomial.rename Fin.succ r) = Polynomial.C r := by
                induction r using MvPolynomial.induction_on with
                | C a =>
                  rw [MvPolynomial.rename_C]
                  have hc := (MvPolynomial.finSuccEquiv ℂ m).commutes a
                  rw [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq] at hc
                  exact hc
                | add r1 r2 ih1 ih2 => rw [map_add, map_add, map_add, ih1, ih2]
                | mul_X r1 j ih1 =>
                  rw [map_mul, MvPolynomial.rename_X, map_mul, ih1,
                    MvPolynomial.finSuccEquiv_X_succ, map_mul]
              have hsymm : (MvPolynomial.finSuccEquiv ℂ m).symm (Polynomial.monomial k r) =
                  MvPolynomial.rename Fin.succ r * (MvPolynomial.X 0) ^ k := by
                apply (MvPolynomial.finSuccEquiv ℂ m).injective
                rw [AlgEquiv.apply_symm_apply, map_mul, map_pow, hren,
                  MvPolynomial.finSuccEquiv_X_zero, Polynomial.C_mul_X_pow_eq_monomial]
              rw [hsymm, map_mul, map_pow]
              rfl
          have hPmon_eq : (MvPolynomial.finSuccEquiv ℂ m).symm Pmon = MvPolynomial.C c_lead⁻¹ * G := by
            apply (MvPolynomial.finSuccEquiv ℂ m).injective
            rw [AlgEquiv.apply_symm_apply, map_mul]
            change Polynomial.C (MvPolynomial.C c_lead⁻¹) * P =
              (MvPolynomial.finSuccEquiv ℂ m) (MvPolynomial.C c_lead⁻¹) * P
            congr 1
            have hc := (MvPolynomial.finSuccEquiv ℂ m).commutes c_lead⁻¹
            rw [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq] at hc
            exact hc.symm
          have := h1 Pmon
          rwa [hPmon_eq] at this
        change Polynomial.aeval (φ2 (MvPolynomial.X 0)) (Pmon.map φ'.toRingHom) = 0
        rw [hcomp_eval, map_mul]
        have hφ2G : φ2 G = 0 := by
          change φ1 (σinv (σ F1)) = 0
          have : σinv (σ F1) = F1 := AlgHom.congr_fun hσ_left F1
          rw [this, hφ1_F1]
        rw [hφ2G, mul_zero]
      have hB'_int : Algebra.IsIntegral B' B := by
        refine ⟨fun b => ?_⟩
        obtain ⟨q, rfl⟩ := hφ2_surj b
        induction q using MvPolynomial.induction_on with
        | C r =>
          have : φ2 (MvPolynomial.C r) = algebraMap B' B (algebraMap ℂ B' r) := by
            simp
          rw [this]
          exact isIntegral_algebraMap
        | add p1 p2 ih1 ih2 =>
          rw [map_add]; exact ih1.add ih2
        | mul_X p i ihp =>
          rw [map_mul]
          refine ihp.mul ?_
          refine Fin.cases ?_ (fun j => ?_) i
          · exact hX0_int
          · have : φ2 (MvPolynomial.X j.succ) = algebraMap B' B (φ' (MvPolynomial.X j)) := by
              change φ2 (MvPolynomial.X j.succ) = φ2 (MvPolynomial.rename Fin.succ (MvPolynomial.X j))
              rw [MvPolynomial.rename_X]
            rw [this]
            exact isIntegral_algebraMap
      refine ⟨d, ψ, hψ_inj, Algebra.IsIntegral.trans B'⟩

/-! ### Section 4: Weighted degree and truncated polynomial Hensel lifting -/

private noncomputable def wdeg (D : ℕ) (F : Polynomial (Polynomial ℂ)) : ℕ :=
  F.support.sup (fun j => (F.coeff j).natDegree + j * D)

private lemma wdeg_le_iff {D W : ℕ} {F : Polynomial (Polynomial ℂ)} :
    wdeg D F ≤ W ↔ ∀ j, F.coeff j ≠ 0 → (F.coeff j).natDegree + j * D ≤ W := by
  unfold wdeg
  rw [Finset.sup_le_iff]
  constructor
  · intro h j hj; exact h j (Polynomial.mem_support_iff.mpr hj)
  · intro h j hj; exact h j (Polynomial.mem_support_iff.mp hj)

private lemma le_wdeg_of_coeff_ne_zero {D j : ℕ} {F : Polynomial (Polynomial ℂ)}
    (hj : F.coeff j ≠ 0) : (F.coeff j).natDegree + j * D ≤ wdeg D F :=
  Finset.le_sup (f := fun i => (F.coeff i).natDegree + i * D) (Polynomial.mem_support_iff.mpr hj)

private lemma wdeg_mul {D : ℕ} {F G : Polynomial (Polynomial ℂ)} (hF : F ≠ 0) (hG : G ≠ 0) :
    wdeg D (F * G) = wdeg D F + wdeg D G := by
  apply le_antisymm
  · rw [wdeg_le_iff]
    intro m hm
    rw [Polynomial.coeff_mul] at hm ⊢
    have hterm : ∀ x : ℕ × ℕ, x.1 + x.2 = m →
        (F.coeff x.1 * G.coeff x.2).natDegree ≤ wdeg D F + wdeg D G - m * D ∧
          (F.coeff x.1 * G.coeff x.2 ≠ 0 → (F.coeff x.1 * G.coeff x.2).natDegree + m * D ≤ wdeg D F + wdeg D G) := by
      intro x hx
      by_cases h0 : F.coeff x.1 * G.coeff x.2 = 0
      · rw [h0, Polynomial.natDegree_zero]
        exact ⟨Nat.zero_le _, fun hc => absurd rfl hc⟩
      · have h1 : F.coeff x.1 ≠ 0 := left_ne_zero_of_mul h0
        have h2 : G.coeff x.2 ≠ 0 := right_ne_zero_of_mul h0
        have hdeg := Polynomial.natDegree_mul h1 h2
        have hw1 := le_wdeg_of_coeff_ne_zero (D := D) h1
        have hw2 := le_wdeg_of_coeff_ne_zero (D := D) h2
        have hle : (F.coeff x.1 * G.coeff x.2).natDegree + m * D ≤ wdeg D F + wdeg D G := by
          rw [hdeg, ← hx, add_mul]; omega
        exact ⟨by omega, fun _ => hle⟩
    have hm_le : m * D ≤ wdeg D F + wdeg D G := by
      by_contra hgt
      apply hm
      refine Finset.sum_eq_zero (fun x hx => ?_)
      have hx' : x.1 + x.2 = m := by simpa using hx
      by_contra hne
      have := (hterm x hx').2 hne
      omega
    refine Nat.add_le_of_le_sub hm_le ?_
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun t ht => ?_)
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero (fun x hx => ?_)
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hterm x (by simpa using hx)).1 ht)
  · let SF := F.support.filter (fun i => (F.coeff i).natDegree + i * D = wdeg D F)
    let SG := G.support.filter (fun j => (G.coeff j).natDegree + j * D = wdeg D G)
    have hSF_ne : SF.Nonempty := by
      have hne : F.support.Nonempty := Polynomial.support_nonempty.mpr hF
      obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup F.support hne (fun i => (F.coeff i).natDegree + i * D)
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, heq.symm⟩⟩
    have hSG_ne : SG.Nonempty := by
      have hne : G.support.Nonempty := Polynomial.support_nonempty.mpr hG
      obtain ⟨j, hj, heq⟩ := Finset.exists_mem_eq_sup G.support hne (fun j => (G.coeff j).natDegree + j * D)
      exact ⟨j, Finset.mem_filter.mpr ⟨hj, heq.symm⟩⟩
    set i0 := SF.max' hSF_ne
    set j0 := SG.max' hSG_ne
    have hi0_mem := Finset.mem_filter.mp (Finset.max'_mem SF hSF_ne)
    have hj0_mem := Finset.mem_filter.mp (Finset.max'_mem SG hSG_ne)
    have hi0_ne : F.coeff i0 ≠ 0 := Polynomial.mem_support_iff.mp hi0_mem.1
    have hj0_ne : G.coeff j0 ≠ 0 := Polynomial.mem_support_iff.mp hj0_mem.1
    have htop_deg : (F.coeff i0 * G.coeff j0).natDegree =
        (F.coeff i0).natDegree + (G.coeff j0).natDegree :=
      Polynomial.natDegree_mul hi0_ne hj0_ne
    have hmain_sum : (F.coeff i0 * G.coeff j0).natDegree + (i0 + j0) * D = wdeg D F + wdeg D G := by
      rw [htop_deg, add_mul]; linarith [hi0_mem.2, hj0_mem.2]
    let main_d := (F.coeff i0 * G.coeff j0).natDegree
    have hother_lt : ∀ x : ℕ × ℕ, x ≠ (i0, j0) → x.1 + x.2 = i0 + j0 →
        (F.coeff x.1 * G.coeff x.2).coeff main_d = 0 := by
      intro x hne hadd
      by_cases h0 : F.coeff x.1 * G.coeff x.2 = 0
      · rw [h0, Polynomial.coeff_zero]
      · have h1 : F.coeff x.1 ≠ 0 := left_ne_zero_of_mul h0
        have h2 : G.coeff x.2 ≠ 0 := right_ne_zero_of_mul h0
        have hw1 := le_wdeg_of_coeff_ne_zero (D := D) h1
        have hw2 := le_wdeg_of_coeff_ne_zero (D := D) h2
        have hstrict : (F.coeff x.1).natDegree + x.1 * D + ((G.coeff x.2).natDegree + x.2 * D) <
            wdeg D F + wdeg D G := by
          by_cases hgt1 : i0 < x.1
          · have hlt1 : (F.coeff x.1).natDegree + x.1 * D < wdeg D F := by
              refine lt_of_le_of_ne hw1 (fun heq => ?_)
              have hmem : x.1 ∈ SF := Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr h1, heq⟩
              have := Finset.le_max' SF x.1 hmem
              omega
            omega
          · have hgt2 : j0 < x.2 := by
              by_contra hle2
              have : x.1 = i0 ∧ x.2 = j0 := by omega
              exact hne (Prod.ext this.1 this.2)
            have hlt2 : (G.coeff x.2).natDegree + x.2 * D < wdeg D G := by
              refine lt_of_le_of_ne hw2 (fun heq => ?_)
              have hmem : x.2 ∈ SG := Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr h2, heq⟩
              have := Finset.le_max' SG x.2 hmem
              omega
            omega
        have hdeg_lt : (F.coeff x.1 * G.coeff x.2).natDegree < main_d := by
          rw [Polynomial.natDegree_mul h1 h2]
          have : (x.1 + x.2) * D = (i0 + j0) * D := by rw [hadd]
          rw [add_mul] at this
          omega
        exact Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt
    have hcoeff_ne : ((F * G).coeff (i0 + j0)).coeff main_d ≠ 0 := by
      rw [Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
      rw [← Finset.add_sum_erase _ _ (a := (i0, j0)) (by simp)]
      rw [Finset.sum_eq_zero (fun x hx => hother_lt x (Finset.mem_erase.mp hx).1 (by simpa using (Finset.mem_erase.mp hx).2)),
        add_zero]
      exact Polynomial.leadingCoeff_ne_zero.mpr (mul_ne_zero hi0_ne hj0_ne)
    have hFG_coeff_ne : (F * G).coeff (i0 + j0) ≠ 0 := fun h0 => by
      rw [h0, Polynomial.coeff_zero] at hcoeff_ne; exact hcoeff_ne rfl
    have hge_main : main_d ≤ ((F * G).coeff (i0 + j0)).natDegree :=
      Polynomial.le_natDegree_of_ne_zero hcoeff_ne
    have hle_w := le_wdeg_of_coeff_ne_zero (D := D) hFG_coeff_ne
    omega

private lemma poly_factor_coeff_degree_le {D n k : ℕ}
    {P1 Q1 R1 : Polynomial (Polynomial ℂ)} (hP : P1.Monic) (hQ : Q1.Monic) (hR : R1.Monic)
    (hPn : P1.natDegree = n) (hQk : Q1.natDegree = k) (hRn : R1.natDegree = n - k)
    (hk : k ≤ n) (hfac : P1 = Q1 * R1) (hdegP : ∀ j, (P1.coeff j).natDegree ≤ D) :
    (∀ j, (Q1.coeff j).natDegree ≤ k * D) ∧ (∀ j, (R1.coeff j).natDegree ≤ (n - k) * D) := by
  have hwP_le : wdeg D P1 ≤ n * D := by
    rw [wdeg_le_iff]
    intro j hj
    have hj_le : j ≤ n := hPn ▸ Polynomial.le_natDegree_of_ne_zero hj
    by_cases hjn : j = n
    · subst hjn
      have h1 : P1.coeff j = 1 := by rw [← hPn]; exact hP.leadingCoeff
      rw [h1, Polynomial.natDegree_one, zero_add]
    · have hj1 : j + 1 ≤ n := by omega
      have := hdegP j
      have : j * D + D ≤ n * D := by
        calc j * D + D = (j + 1) * D := by ring
          _ ≤ n * D := Nat.mul_le_mul_right D hj1
      omega
  have hwQ_ge : k * D ≤ wdeg D Q1 := by
    have h1 : Q1.coeff k = 1 := by rw [← hQk]; exact hQ.leadingCoeff
    have hne : Q1.coeff k ≠ 0 := by rw [h1]; exact one_ne_zero
    have := le_wdeg_of_coeff_ne_zero (D := D) hne
    omega
  have hwR_ge : (n - k) * D ≤ wdeg D R1 := by
    have h1 : R1.coeff (n - k) = 1 := by rw [← hRn]; exact hR.leadingCoeff
    have hne : R1.coeff (n - k) ≠ 0 := by rw [h1]; exact one_ne_zero
    have := le_wdeg_of_coeff_ne_zero (D := D) hne
    omega
  have hw_eq : wdeg D Q1 + wdeg D R1 = wdeg D P1 := by
    rw [hfac, wdeg_mul hQ.ne_zero hR.ne_zero]
  have hsum_k : k * D + (n - k) * D = n * D := by
    rw [← add_mul, Nat.add_sub_of_le hk]
  have hwQ_eq : wdeg D Q1 = k * D := by omega
  have hwR_eq : wdeg D R1 = (n - k) * D := by omega
  constructor
  · intro j
    by_cases h0 : Q1.coeff j = 0
    · rw [h0, Polynomial.natDegree_zero]; exact Nat.zero_le _
    · have := le_wdeg_of_coeff_ne_zero (D := D) h0
      omega
  · intro j
    by_cases h0 : R1.coeff j = 0
    · rw [h0, Polynomial.natDegree_zero]; exact Nat.zero_le _
    · have := le_wdeg_of_coeff_ne_zero (D := D) h0
      omega

private noncomputable def polyHom {d : ℕ} (m : ℕ) (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Polynomial (MvPolynomial (Fin d) ℂ) :=
  ∑ j ∈ F.support, Polynomial.monomial j (MvPolynomial.homogeneousComponent m (F.coeff j))

private lemma coeff_polyHom {d : ℕ} (m : ℕ) (F : Polynomial (MvPolynomial (Fin d) ℂ)) (j : ℕ) :
    (polyHom m F).coeff j = MvPolynomial.homogeneousComponent m (F.coeff j) := by
  unfold polyHom
  rw [Polynomial.finset_sum_coeff]
  by_cases hj : j ∈ F.support
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hne; simp [Polynomial.coeff_monomial, hne]
    · intro hnot; exact absurd hj hnot
  · rw [Finset.sum_eq_zero]
    · have hc : F.coeff j = 0 := Polynomial.notMem_support_iff.mp hj
      rw [hc, map_zero]
    · intro b hb
      have hne : b ≠ j := fun h => hj (h ▸ hb)
      simp [Polynomial.coeff_monomial, hne]

private lemma polyHom_add {d : ℕ} (m : ℕ) (F G : Polynomial (MvPolynomial (Fin d) ℂ)) :
    polyHom m (F + G) = polyHom m F + polyHom m G := by
  ext j
  simp [coeff_polyHom]

private lemma polyHom_C_mul {d : ℕ} (m : ℕ) (A : Polynomial ℂ)
    (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    polyHom m (A.map MvPolynomial.C * F) = A.map MvPolynomial.C * polyHom m F := by
  apply Polynomial.ext
  intro j
  rw [coeff_polyHom, Polynomial.coeff_mul, Polynomial.coeff_mul, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Polynomial.coeff_map, coeff_polyHom, ← MvPolynomial.algebraMap_eq,
    ← Algebra.smul_def, ← Algebra.smul_def, map_smul]

private def VanishesBelow {d : ℕ} (m : ℕ) (F : Polynomial (MvPolynomial (Fin d) ℂ)) : Prop :=
  ∀ j r, r < m → MvPolynomial.homogeneousComponent r (F.coeff j) = 0

private lemma vanishesBelow_mul {d : ℕ} {m1 m2 : ℕ} {F G : Polynomial (MvPolynomial (Fin d) ℂ)}
    (h1 : VanishesBelow m1 F) (h2 : VanishesBelow m2 G) :
    VanishesBelow (m1 + m2) (F * G) := by
  intro j r hr
  rw [Polynomial.coeff_mul, map_sum]
  refine Finset.sum_eq_zero (fun x _ => ?_)
  ext s
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
  split_ifs with hs
  · rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero (fun y hy => ?_)
    have hy_add : y.1 + y.2 = s := by simpa using hy
    have hdeg_add : Finsupp.degree y.1 + Finsupp.degree y.2 = r := by
      rw [← hs, ← hy_add, map_add]
    by_cases hlt1 : Finsupp.degree y.1 < m1
    · have hc1 := congrArg (fun p : MvPolynomial (Fin d) ℂ => p.coeff y.1) (h1 x.1 _ hlt1)
      rw [MvPolynomial.coeff_homogeneousComponent, if_pos rfl, MvPolynomial.coeff_zero] at hc1
      rw [hc1, zero_mul]
    · have hlt2 : Finsupp.degree y.2 < m2 := by omega
      have hc2 := congrArg (fun p : MvPolynomial (Fin d) ℂ => p.coeff y.2) (h2 x.2 _ hlt2)
      rw [MvPolynomial.coeff_homogeneousComponent, if_pos rfl, MvPolynomial.coeff_zero] at hc2
      rw [hc2, mul_zero]
  · rfl

private lemma vanishesBelow_add {d : ℕ} {m : ℕ} {F G : Polynomial (MvPolynomial (Fin d) ℂ)}
    (h1 : VanishesBelow m F) (h2 : VanishesBelow m G) :
    VanishesBelow m (F + G) := by
  intro j r hr
  rw [Polynomial.coeff_add, map_add, h1 j r hr, h2 j r hr, add_zero]

private lemma vanishesBelow_neg {d : ℕ} {m : ℕ} {F : Polynomial (MvPolynomial (Fin d) ℂ)}
    (h : VanishesBelow m F) : VanishesBelow m (-F) := by
  intro j r hr
  rw [Polynomial.coeff_neg, map_neg, h j r hr, neg_zero]

private lemma vanishesBelow_sub {d : ℕ} {m : ℕ} {F G : Polynomial (MvPolynomial (Fin d) ℂ)}
    (h1 : VanishesBelow m F) (h2 : VanishesBelow m G) :
    VanishesBelow m (F - G) := by
  rw [sub_eq_add_neg]; exact vanishesBelow_add h1 (vanishesBelow_neg h2)

private lemma vanishesBelow_polyHom {d : ℕ} (m : ℕ) (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    VanishesBelow m (polyHom m F) := by
  intro j r hr
  rw [coeff_polyHom]
  ext s
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
  split_ifs with h1 h2
  · omega
  · rfl
  · rfl

private lemma polyHom_coeff_lineMap {d : ℕ} (v : Fin d → ℂ) (f : MvPolynomial (Fin d) ℂ) (r : ℕ) :
    ((MvPolynomial.aeval (fun i => Polynomial.C (v i) * Polynomial.X)).toRingHom f).coeff r =
      MvPolynomial.eval v (MvPolynomial.homogeneousComponent r f) := by
  change (MvPolynomial.aeval (fun i => Polynomial.C (v i) * Polynomial.X) f).coeff r = _
  induction f using MvPolynomial.induction_on' with
  | monomial s c =>
    have hdeg_sum : ∑ i : Fin d, s i = Finsupp.degree s := by
      change ∑ i : Fin d, s i = s.sum (fun _ e => e)
      exact (Finsupp.sum_fintype s (fun _ e => e) (fun _ => rfl)).symm
    have haeval : MvPolynomial.aeval (fun i => Polynomial.C (v i) * Polynomial.X)
          (MvPolynomial.monomial s c) =
        Polynomial.monomial (Finsupp.degree s) (c * ∏ i : Fin d, v i ^ s i) := by
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
      have hprod : ∏ i : Fin d, (Polynomial.C (v i) * Polynomial.X) ^ s i =
          Polynomial.C (∏ i : Fin d, v i ^ s i) * Polynomial.X ^ (∑ i : Fin d, s i) := by
        simp_rw [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, Finset.prod_pow_eq_pow_sum]
      rw [hprod, ← mul_assoc, Polynomial.algebraMap_eq, ← map_mul, hdeg_sum, Polynomial.C_mul_X_pow_eq_monomial]
    rw [haeval, Polynomial.coeff_monomial]
    have hhom : MvPolynomial.homogeneousComponent r (MvPolynomial.monomial s c) =
        if Finsupp.degree s = r then MvPolynomial.monomial s c else 0 := by
      ext t
      rw [MvPolynomial.coeff_homogeneousComponent]
      by_cases hts : t = s
      · subst hts
        split_ifs <;> simp
      · split_ifs <;> simp [MvPolynomial.coeff_monomial, Ne.symm hts]
    rw [hhom]
    split_ifs with h
    · rw [MvPolynomial.eval_monomial,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    · simp
  | add f1 f2 ih1 ih2 =>
    rw [map_add, Polynomial.coeff_add, map_add, map_add, ih1, ih2]

private noncomputable def henselSeq {d : ℕ}
    (P Q0C R0C U0C V0C : Polynomial (MvPolynomial (Fin d) ℂ)) :
    ℕ → Polynomial (MvPolynomial (Fin d) ℂ) × Polynomial (MvPolynomial (Fin d) ℂ)
  | 0 => (Q0C, R0C)
  | m + 1 =>
    let qr := henselSeq P Q0C R0C U0C V0C m
    let E := polyHom (m + 1) (P - qr.1 * qr.2)
    let δQ0 := (E * V0C) %ₘ Q0C
    let W := (E * V0C) /ₘ Q0C
    let δR0 := E * U0C + W * R0C
    (qr.1 + polyHom (m + 1) δQ0, qr.2 + polyHom (m + 1) δR0)

private lemma exists_poly_factor_of_line_factors {d n k : ℕ}
    {P : Polynomial (MvPolynomial (Fin d) ℂ)}
    {Q0 R0 : Polynomial ℂ}
    (hP_monic : P.Monic) (hPn : P.natDegree = n)
    (hQ0_monic : Q0.Monic) (hR0_monic : R0.Monic)
    (hQ0_deg : Q0.natDegree = k) (hR0_deg : R0.natDegree = n - k)
    (hk1 : 1 ≤ k) (hkn : k < n)
    (hP0 : P.map (MvPolynomial.eval 0) = Q0 * R0)
    (hcop : IsCoprime Q0 R0)
    (hlines : ∀ v : Fin d → ℂ,
      let lineMap : MvPolynomial (Fin d) ℂ →ₐ[ℂ] Polynomial ℂ :=
        MvPolynomial.aeval (fun i => Polynomial.C (v i) * Polynomial.X)
      ∃ Qv Rv : Polynomial (Polynomial ℂ),
        Qv.Monic ∧ Rv.Monic ∧ Qv.natDegree = k ∧ Rv.natDegree = n - k ∧
        P.map lineMap.toRingHom = Qv * Rv ∧
        Qv.map (Polynomial.evalRingHom 0) = Q0 ∧
        Rv.map (Polynomial.evalRingHom 0) = R0) :
    ∃ Q R : Polynomial (MvPolynomial (Fin d) ℂ),
      Q.Monic ∧ R.Monic ∧ Q.natDegree = k ∧ R.natDegree = n - k ∧ P = Q * R := by
  let A0 := MvPolynomial (Fin d) ℂ
  let Q0C : Polynomial A0 := Q0.map MvPolynomial.C
  let R0C : Polynomial A0 := R0.map MvPolynomial.C
  obtain ⟨U0, V0, hUV⟩ := hcop
  let U0C : Polynomial A0 := U0.map MvPolynomial.C
  let V0C : Polynomial A0 := V0.map MvPolynomial.C
  have hUVC : U0C * Q0C + V0C * R0C = 1 := by
    dsimp only [U0C, V0C, Q0C, R0C]
    rw [← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, hUV, Polynomial.map_one]
  have hQ0C_monic : Q0C.Monic := hQ0_monic.map MvPolynomial.C
  have hR0C_monic : R0C.Monic := hR0_monic.map MvPolynomial.C
  have hQ0C_deg : Q0C.natDegree = k := by
    rw [Polynomial.natDegree_map_eq_of_injective (MvPolynomial.C_injective (Fin d) ℂ), hQ0_deg]
  have hR0C_deg : R0C.natDegree = n - k := by
    rw [Polynomial.natDegree_map_eq_of_injective (MvPolynomial.C_injective (Fin d) ℂ), hR0_deg]
  let seq : ℕ → Polynomial A0 × Polynomial A0 := henselSeq P Q0C R0C U0C V0C
  have hseq_prop : ∀ m : ℕ,
      (seq m).1.Monic ∧ (seq m).2.Monic ∧
      (seq m).1.natDegree = k ∧ (seq m).2.natDegree = n - k ∧
      (∀ j r, m < r → MvPolynomial.homogeneousComponent r ((seq m).1.coeff j) = 0) ∧
      (∀ j r, m < r → MvPolynomial.homogeneousComponent r ((seq m).2.coeff j) = 0) ∧
      VanishesBelow 1 ((seq m).1 - Q0C) ∧
      VanishesBelow 1 ((seq m).2 - R0C) ∧
      VanishesBelow (m + 1) (P - (seq m).1 * (seq m).2) := by
    intro m
    induction m with
    | zero =>
      refine ⟨hQ0C_monic, hR0C_monic, hQ0C_deg, hR0C_deg, ?_, ?_, ?_, ?_, ?_⟩
      · intro j r hr
        change MvPolynomial.homogeneousComponent r (Q0C.coeff j) = 0
        rw [Polynomial.coeff_map]
        ext s
        rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_C, MvPolynomial.coeff_zero]
        split_ifs with h1 h2
        · subst h2; simp at h1; omega
        · rfl
        · rfl
      · intro j r hr
        change MvPolynomial.homogeneousComponent r (R0C.coeff j) = 0
        rw [Polynomial.coeff_map]
        ext s
        rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_C, MvPolynomial.coeff_zero]
        split_ifs with h1 h2
        · subst h2; simp at h1; omega
        · rfl
        · rfl
      · intro j r _
        change MvPolynomial.homogeneousComponent r ((Q0C - Q0C).coeff j) = 0
        simp
      · intro j r _
        change MvPolynomial.homogeneousComponent r ((R0C - R0C).coeff j) = 0
        simp
      · intro j r hr
        have hr0 : r = 0 := by omega
        subst hr0
        change MvPolynomial.homogeneousComponent 0 ((P - Q0C * R0C).coeff j) = 0
        have hcomp0 : ∀ f : A0, MvPolynomial.homogeneousComponent 0 f = MvPolynomial.C (MvPolynomial.eval 0 f) := by
          intro f
          ext s
          rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_C, MvPolynomial.eval_zero]
          by_cases hs : s = 0
          · subst hs
            rw [if_pos (by simp), if_pos rfl, MvPolynomial.constantCoeff_eq]
          · have hne0 : Finsupp.degree s ≠ 0 := by
              intro hdeg0
              apply hs
              ext i
              have hle : s i ≤ ∑ j : Fin d, s j :=
                Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              have hsum : ∑ j : Fin d, s j = Finsupp.degree s :=
                (Finsupp.sum_fintype s (fun _ e => e) (fun _ => rfl)).symm
              simp only [Finsupp.coe_zero, Pi.zero_apply]
              omega
            rw [if_neg hne0, if_neg (Ne.symm hs)]
        rw [hcomp0]
        have hev0 : MvPolynomial.eval 0 ((P - Q0C * R0C).coeff j) = 0 := by
          have hc := congrArg (fun p : Polynomial ℂ => p.coeff j) hP0
          simp only [Polynomial.coeff_map] at hc
          have hQR0 : (Q0C * R0C).map (MvPolynomial.eval 0) = Q0 * R0 := by
            rw [Polynomial.map_mul]
            dsimp only [Q0C, R0C]
            rw [Polynomial.map_map, Polynomial.map_map]
            have hid : (MvPolynomial.eval (0 : Fin d → ℂ)).comp (MvPolynomial.C : ℂ →+* MvPolynomial (Fin d) ℂ) = RingHom.id ℂ := by
              ext c; simp
            rw [hid, Polynomial.map_id, Polynomial.map_id]
          have hc2 := congrArg (fun p : Polynomial ℂ => p.coeff j) hQR0
          simp only [Polynomial.coeff_map] at hc2
          rw [Polynomial.coeff_sub, map_sub, hc, hc2, sub_self]
        rw [hev0, map_zero]
    | succ m ih =>
      rcases ih with ⟨hQm, hRm, hQd, hRd, hQhi, hRhi, hQ0b, hR0b, hErr⟩
      let Qm := (seq m).1
      let Rm := (seq m).2
      let E := polyHom (m + 1) (P - Qm * Rm)
      let δQ0 := (E * V0C) %ₘ Q0C
      let W := (E * V0C) /ₘ Q0C
      let δR0 := E * U0C + W * R0C
      let δQ := polyHom (m + 1) δQ0
      let δR := polyHom (m + 1) δR0
      have hBez : Q0C * δR0 + R0C * δQ0 = E := by
        have hdiv := Polynomial.modByMonic_add_div (E * V0C) Q0C
        change δQ0 + Q0C * W = E * V0C at hdiv
        calc Q0C * δR0 + R0C * δQ0
            = Q0C * (E * U0C + W * R0C) + R0C * δQ0 := rfl
          _ = E * (U0C * Q0C) + R0C * (δQ0 + Q0C * W) := by ring
          _ = E * (U0C * Q0C) + R0C * (E * V0C) := by rw [hdiv]
          _ = E * (U0C * Q0C + V0C * R0C) := by ring
          _ = E * 1 := by rw [hUVC]
          _ = E := mul_one E
      have hBez_hom : Q0C * δR + R0C * δQ = E := by
        have h1 := congrArg (polyHom (m + 1)) hBez
        rw [polyHom_add, polyHom_C_mul, polyHom_C_mul] at h1
        have hEE : polyHom (m + 1) E = E := by
          apply Polynomial.ext; intro j; rw [coeff_polyHom, coeff_polyHom]
          apply MvPolynomial.ext; intro s
          rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
          split_ifs <;> rfl
        rwa [hEE] at h1
      have hE_coeff : ∀ j, n ≤ j → E.coeff j = 0 := by
        intro j hj
        rw [coeff_polyHom, Polynomial.coeff_sub]
        have hQR_monic : (Qm * Rm).Monic := hQm.mul hRm
        have hQR_deg : (Qm * Rm).natDegree = n := by
          rw [hQm.natDegree_mul hRm, hQd, hRd]; omega
        by_cases hjn : j = n
        · subst hjn
          have h1 : P.coeff j = 1 := by rw [← hPn]; exact hP_monic.leadingCoeff
          have h2 : (Qm * Rm).coeff j = 1 := by rw [← hQR_deg]; exact hQR_monic.leadingCoeff
          rw [h1, h2, sub_self, map_zero]
        · have h1 : P.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          have h2 : (Qm * Rm).coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [h1, h2, sub_self, map_zero]
      have hδQ_coeff : ∀ j, k ≤ j → δQ.coeff j = 0 := by
        intro j hj
        rw [coeff_polyHom]
        have hlt : δQ0.degree < Q0C.degree := Polynomial.degree_modByMonic_lt (E * V0C) hQ0C_monic
        have hc0 : δQ0.coeff j = 0 := by
          by_cases h0 : δQ0 = 0
          · rw [h0, Polynomial.coeff_zero]
          · have hnat : δQ0.natDegree < k := by
              rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hQ0C_monic.ne_zero,
                hQ0C_deg] at hlt
              exact WithBot.coe_lt_coe.mp hlt
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hnat hj)
        rw [hc0, map_zero]
      have hδR_coeff : ∀ j, n - k ≤ j → δR.coeff j = 0 := by
        intro j hj
        by_contra hne
        have hδR_ne : δR ≠ 0 := fun h => hne (by rw [h, Polynomial.coeff_zero])
        have hdeg_ge : n - k ≤ δR.natDegree := le_trans hj (Polynomial.le_natDegree_of_ne_zero hne)
        have hdeg_QδR : (Q0C * δR).natDegree = k + δR.natDegree := by
          rw [hQ0C_monic.natDegree_mul' hδR_ne, hQ0C_deg]
        have hdeg_RδQ_lt : ∀ i, n ≤ i → (R0C * δQ).coeff i = 0 := by
          intro i hi
          rw [Polynomial.coeff_mul]
          refine Finset.sum_eq_zero (fun x hx => ?_)
          have hx' : x.1 + x.2 = i := by simpa using hx
          by_cases hx2 : k ≤ x.2
          · rw [hδQ_coeff x.2 hx2, mul_zero]
          · have hx1 : n - k < x.1 := by omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hR0C_deg]; exact hx1), zero_mul]
        have hlead_ne : (Q0C * δR).coeff (k + δR.natDegree) ≠ 0 := by
          rw [← hdeg_QδR]
          exact Polynomial.leadingCoeff_ne_zero.mpr (mul_ne_zero hQ0C_monic.ne_zero hδR_ne)
        have hsum_eq := congrArg (fun p : Polynomial A0 => p.coeff (k + δR.natDegree)) hBez_hom
        rw [Polynomial.coeff_add, hdeg_RδQ_lt _ (by omega), add_zero, hE_coeff _ (by omega)] at hsum_eq
        exact hlead_ne hsum_eq
      have hQmd : Qm.natDegree = k := hQd
      have hRmd : Rm.natDegree = n - k := hRd
      have hQm' : Qm.Monic := hQm
      have hRm' : Rm.Monic := hRm
      have hQ1_deg : (Qm + δQ).natDegree = k := by
        refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero ?_)
        · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun j hj => ?_)
          rw [Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
            hδQ_coeff j (by omega), add_zero]
        · rw [Polynomial.coeff_add, hδQ_coeff k le_rfl, add_zero, ← hQmd, hQm'.coeff_natDegree]
          exact one_ne_zero
      have hR1_deg : (Rm + δR).natDegree = n - k := by
        refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero ?_)
        · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun j hj => ?_)
          rw [Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
            hδR_coeff j (by omega), add_zero]
        · rw [Polynomial.coeff_add, hδR_coeff (n - k) le_rfl, add_zero, ← hRmd, hRm'.coeff_natDegree]
          exact one_ne_zero
      have hQ1_monic : (Qm + δQ).Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff, hQ1_deg, Polynomial.coeff_add,
          hδQ_coeff k le_rfl, add_zero, ← hQmd]
        exact hQm'.coeff_natDegree
      have hR1_monic : (Rm + δR).Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff, hR1_deg, Polynomial.coeff_add,
          hδR_coeff (n - k) le_rfl, add_zero, ← hRmd]
        exact hRm'.coeff_natDegree
      have hhom_hi : ∀ (F : Polynomial A0) (j r : ℕ), m + 1 < r →
          MvPolynomial.homogeneousComponent r ((polyHom (m + 1) F).coeff j) = 0 := by
        intro F j r hr
        rw [coeff_polyHom]
        ext s
        rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
        split_ifs <;> first | omega | rfl
      refine ⟨hQ1_monic, hR1_monic, hQ1_deg, hR1_deg, ?_, ?_, ?_, ?_, ?_⟩
      · intro j r hr
        change MvPolynomial.homogeneousComponent r ((Qm + δQ).coeff j) = 0
        rw [Polynomial.coeff_add, map_add, hQhi j r (by omega), hhom_hi δQ0 j r hr, add_zero]
      · intro j r hr
        change MvPolynomial.homogeneousComponent r ((Rm + δR).coeff j) = 0
        rw [Polynomial.coeff_add, map_add, hRhi j r (by omega), hhom_hi δR0 j r hr, add_zero]
      · change VanishesBelow 1 (Qm + δQ - Q0C)
        have : Qm + δQ - Q0C = (Qm - Q0C) + δQ := by ring
        rw [this]
        exact vanishesBelow_add hQ0b (fun j r hr => vanishesBelow_polyHom (m + 1) δQ0 j r (by omega))
      · change VanishesBelow 1 (Rm + δR - R0C)
        have : Rm + δR - R0C = (Rm - R0C) + δR := by ring
        rw [this]
        exact vanishesBelow_add hR0b (fun j r hr => vanishesBelow_polyHom (m + 1) δR0 j r (by omega))
      · change VanishesBelow (m + 2) (P - (Qm + δQ) * (Rm + δR))
        have hdecomp : P - (Qm + δQ) * (Rm + δR) =
            ((P - Qm * Rm) - E) - (Qm - Q0C) * δR - δQ * (Rm - R0C) - δQ * δR := by
          rw [← hBez_hom]; ring
        rw [hdecomp]
        have hE_van : VanishesBelow (m + 2) ((P - Qm * Rm) - E) := by
          intro j r hr
          rw [Polynomial.coeff_sub, map_sub, coeff_polyHom]
          by_cases hrm : r < m + 1
          · have h1 := hErr j r hrm
            have h2 := vanishesBelow_polyHom (m + 1) (P - Qm * Rm) j r hrm
            rw [coeff_polyHom] at h2
            rw [h1, h2, sub_self]
          · have hreq : r = m + 1 := by omega
            subst hreq
            have hidem : MvPolynomial.homogeneousComponent (m + 1)
                (MvPolynomial.homogeneousComponent (m + 1) ((P - Qm * Rm).coeff j)) =
                MvPolynomial.homogeneousComponent (m + 1) ((P - Qm * Rm).coeff j) := by
              ext s; rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
              split_ifs <;> rfl
            rw [hidem, sub_self]
        have h2 : VanishesBelow (m + 2) ((Qm - Q0C) * δR) := by
          have := vanishesBelow_mul hQ0b (vanishesBelow_polyHom (m + 1) δR0)
          rwa [show 1 + (m + 1) = m + 2 by omega] at this
        have h3 : VanishesBelow (m + 2) (δQ * (Rm - R0C)) := by
          have := vanishesBelow_mul (vanishesBelow_polyHom (m + 1) δQ0) hR0b
          rwa [show (m + 1) + 1 = m + 2 by omega] at this
        have h4 : VanishesBelow (m + 2) (δQ * δR) := by
          have := vanishesBelow_mul (vanishesBelow_polyHom (m + 1) δQ0) (vanishesBelow_polyHom (m + 1) δR0)
          exact fun j r hr => this j r (by omega)
        exact vanishesBelow_sub (vanishesBelow_sub (vanishesBelow_sub hE_van h2) h3) h4
  -- Now prove uniqueness along every line
  have hline_agree : ∀ (v : Fin d → ℂ) (m : ℕ),
      let lineMap : A0 →ₐ[ℂ] Polynomial ℂ :=
        MvPolynomial.aeval (fun i => Polynomial.C (v i) * Polynomial.X)
      ∀ (Qv Rv : Polynomial (Polynomial ℂ)),
        Qv.Monic → Rv.Monic → Qv.natDegree = k → Rv.natDegree = n - k →
        P.map lineMap.toRingHom = Qv * Rv →
        Qv.map (Polynomial.evalRingHom 0) = Q0 →
        Rv.map (Polynomial.evalRingHom 0) = R0 →
        ∀ r ≤ m, ∀ j,
          (Qv.coeff j).coeff r = (((seq m).1.map lineMap.toRingHom).coeff j).coeff r ∧
          (Rv.coeff j).coeff r = (((seq m).2.map lineMap.toRingHom).coeff j).coeff r := by
    intro v m lineMap Qv Rv hQvm hRvm hQvd hRvd hfacv hQv0 hRv0 r hrm
    have hm := hseq_prop m
    induction r using Nat.strong_induction_on with
    | h r ihr =>
      by_cases hr0 : r = 0
      · subst hr0
        intro j
        have hQ0_eq : (Qv.coeff j).coeff 0 = Q0.coeff j := by
          have := congrArg (fun p : Polynomial ℂ => p.coeff j) hQv0
          rw [Polynomial.coeff_zero_eq_eval_zero]
          simpa [Polynomial.coeff_map] using this
        have hR0_eq : (Rv.coeff j).coeff 0 = R0.coeff j := by
          have := congrArg (fun p : Polynomial ℂ => p.coeff j) hRv0
          rw [Polynomial.coeff_zero_eq_eval_zero]
          simpa [Polynomial.coeff_map] using this
        have hQm0_eq : (((seq m).1.map lineMap.toRingHom).coeff j).coeff 0 = Q0.coeff j := by
          rw [Polynomial.coeff_map]
          dsimp only [lineMap]
          rw [polyHom_coeff_lineMap]
          have hsub0 := hm.2.2.2.2.2.2.1 j 0 (by omega)
          rw [Polynomial.coeff_sub, map_sub, sub_eq_zero] at hsub0
          rw [hsub0, Polynomial.coeff_map]
          have hC0 : MvPolynomial.homogeneousComponent 0 (MvPolynomial.C (σ := Fin d) (Q0.coeff j)) =
              MvPolynomial.C (Q0.coeff j) := by
            ext s; rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_C]
            by_cases hs : 0 = s
            · rw [← hs, if_pos (by simp), if_pos rfl]
            · rw [if_neg hs, ite_self]
          rw [hC0, MvPolynomial.eval_C]
        have hRm0_eq : (((seq m).2.map lineMap.toRingHom).coeff j).coeff 0 = R0.coeff j := by
          rw [Polynomial.coeff_map]
          dsimp only [lineMap]
          rw [polyHom_coeff_lineMap]
          have hsub0 := hm.2.2.2.2.2.2.2.1 j 0 (by omega)
          rw [Polynomial.coeff_sub, map_sub, sub_eq_zero] at hsub0
          rw [hsub0, Polynomial.coeff_map]
          have hC0 : MvPolynomial.homogeneousComponent 0 (MvPolynomial.C (σ := Fin d) (R0.coeff j)) =
              MvPolynomial.C (R0.coeff j) := by
            ext s; rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_C]
            by_cases hs : 0 = s
            · rw [← hs, if_pos (by simp), if_pos rfl]
            · rw [if_neg hs, ite_self]
          rw [hC0, MvPolynomial.eval_C]
        exact ⟨hQ0_eq.trans hQm0_eq.symm, hR0_eq.trans hRm0_eq.symm⟩
      · let Qmv := (seq m).1.map lineMap.toRingHom
        let Rmv := (seq m).2.map lineMap.toRingHom
        let A : Polynomial ℂ := ∑ j ∈ Finset.range k,
          Polynomial.monomial j ((Qv.coeff j - Qmv.coeff j).coeff r)
        let B : Polynomial ℂ := ∑ j ∈ Finset.range (n - k),
          Polynomial.monomial j ((Rv.coeff j - Rmv.coeff j).coeff r)
        have hA_coeff : ∀ j, A.coeff j = (Qv.coeff j - Qmv.coeff j).coeff r := by
          intro j
          dsimp only [A]
          rw [Polynomial.finset_sum_coeff]
          by_cases hjk : j < k
          · rw [Finset.sum_eq_single j]
            · simp
            · intro b _ hne; simp [Polynomial.coeff_monomial, hne]
            · intro hnot; exact absurd (Finset.mem_range.mpr hjk) hnot
          · rw [Finset.sum_eq_zero]
            · symm
              by_cases hjeq : j = k
              · rw [hjeq]
                have h1 : Qv.coeff k = 1 := by rw [← hQvd]; exact hQvm.coeff_natDegree
                have h2 : Qmv.coeff k = 1 := by
                  dsimp only [Qmv]; rw [Polynomial.coeff_map, ← hm.2.2.1, hm.1.coeff_natDegree, map_one]
                rw [h1, h2, sub_self, Polynomial.coeff_zero]
              · have h1 : Qv.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
                have h2 : Qmv.coeff j = 0 := by
                  dsimp only [Qmv]; rw [Polynomial.coeff_map,
                    Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hm.2.2.1]; omega), map_zero]
                rw [h1, h2, sub_self, Polynomial.coeff_zero]
            · intro b hb; have hne : b ≠ j := by rw [Finset.mem_range] at hb; omega
              simp [Polynomial.coeff_monomial, hne]
        have hB_coeff : ∀ j, B.coeff j = (Rv.coeff j - Rmv.coeff j).coeff r := by
          intro j
          dsimp only [B]
          rw [Polynomial.finset_sum_coeff]
          by_cases hjk : j < n - k
          · rw [Finset.sum_eq_single j]
            · simp
            · intro b _ hne; simp [Polynomial.coeff_monomial, hne]
            · intro hnot; exact absurd (Finset.mem_range.mpr hjk) hnot
          · rw [Finset.sum_eq_zero]
            · symm
              by_cases hjeq : j = n - k
              · rw [hjeq]
                have h1 : Rv.coeff (n - k) = 1 := by rw [← hRvd]; exact hRvm.coeff_natDegree
                have h2 : Rmv.coeff (n - k) = 1 := by
                  dsimp only [Rmv]; rw [Polynomial.coeff_map, ← hm.2.2.2.1, hm.2.1.coeff_natDegree, map_one]
                rw [h1, h2, sub_self, Polynomial.coeff_zero]
              · have h1 : Rv.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
                have h2 : Rmv.coeff j = 0 := by
                  dsimp only [Rmv]; rw [Polynomial.coeff_map,
                    Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hm.2.2.2.1]; omega), map_zero]
                rw [h1, h2, sub_self, Polynomial.coeff_zero]
            · intro b hb; have hne : b ≠ j := by rw [Finset.mem_range] at hb; omega
              simp [Polynomial.coeff_monomial, hne]
        have hAB_zero : A * R0 + Q0 * B = 0 := by
          ext j
          rw [Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul]
          have hdiff_zero : (((P - (seq m).1 * (seq m).2).map lineMap.toRingHom).coeff j).coeff r = 0 := by
            rw [Polynomial.coeff_map]
            dsimp only [lineMap]
            rw [polyHom_coeff_lineMap, hm.2.2.2.2.2.2.2.2 j r (by omega), map_zero]
          have hident : (P - (seq m).1 * (seq m).2).map lineMap.toRingHom =
              (Qv - Qmv) * Rv + Qmv * (Rv - Rmv) := by
            rw [Polynomial.map_sub, Polynomial.map_mul, hfacv]
            dsimp only [Qmv, Rmv]
            ring
          rw [hident, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_mul,
            Polynomial.coeff_mul, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff] at hdiff_zero
          have hpart1 : ∀ x : ℕ × ℕ,
              (((Qv - Qmv).coeff x.1) * (Rv.coeff x.2)).coeff r = A.coeff x.1 * R0.coeff x.2 := by
            intro x
            rw [Polynomial.coeff_mul, Finset.sum_eq_single (r, 0)]
            · rw [Polynomial.coeff_sub, hA_coeff x.1]
              congr 1
              have := congrArg (fun p : Polynomial ℂ => p.coeff x.2) hRv0
              rw [Polynomial.coeff_zero_eq_eval_zero]
              simpa [Polynomial.coeff_map] using this
            · intro y hy hne
              have hy' : y.1 + y.2 = r := by simpa using hy
              have hy1 : y.1 < r := by
                by_contra hge
                have : y.1 = r ∧ y.2 = 0 := by omega
                exact hne (Prod.ext this.1 this.2)
              rw [Polynomial.coeff_sub, Polynomial.coeff_sub, (ihr y.1 hy1 (by omega) x.1).1,
                sub_self, zero_mul]
            · intro hnot; exact absurd (by simp) hnot
          have hpart2 : ∀ x : ℕ × ℕ,
              ((Qmv.coeff x.1) * ((Rv - Rmv).coeff x.2)).coeff r = Q0.coeff x.1 * B.coeff x.2 := by
            intro x
            rw [Polynomial.coeff_mul, Finset.sum_eq_single (0, r)]
            · rw [Polynomial.coeff_sub, hB_coeff x.2]
              congr 1
              have h0 := (ihr 0 (by omega) (by omega) x.1).1
              have h0' := congrArg (fun p : Polynomial ℂ => p.coeff x.1) hQv0
              rw [Polynomial.coeff_map] at h0'
              exact h0.symm.trans (by rw [Polynomial.coeff_zero_eq_eval_zero]; exact h0')
            · intro y hy hne
              have hy' : y.1 + y.2 = r := by simpa using hy
              have hy2 : y.2 < r := by
                by_contra hge
                have : y.1 = 0 ∧ y.2 = r := by omega
                exact hne (Prod.ext this.1 this.2)
              rw [Polynomial.coeff_sub, Polynomial.coeff_sub, (ihr y.2 hy2 (by omega) x.2).2,
                sub_self, mul_zero]
            · intro hnot; exact absurd (by simp) hnot
          rw [Finset.sum_congr rfl (fun x _ => hpart1 x), Finset.sum_congr rfl (fun x _ => hpart2 x)] at hdiff_zero
          exact hdiff_zero
        have hQ0_dvd_A : Q0 ∣ A := ⟨A * U0 - B * V0, by linear_combination -A * hUV + V0 * hAB_zero⟩
        have hA_zero : A = 0 := by
          by_contra hAne
          have hdeg_le : Q0.natDegree ≤ A.natDegree := Polynomial.natDegree_le_of_dvd hQ0_dvd_A hAne
          have hA_lt : A.natDegree < k := by
            have hA_le : A.natDegree ≤ k - 1 := by
              refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun j hj => ?_)
              dsimp only [A]
              rw [Polynomial.finsetSum_coeff]
              refine Finset.sum_eq_zero (fun i hi => ?_)
              have hik : i < k := Finset.mem_range.mp hi
              have hne : i ≠ j := by omega
              simp [Polynomial.coeff_monomial, hne]
            omega
          omega
        have hB_zero : B = 0 := by
          rw [hA_zero, zero_mul, zero_add] at hAB_zero
          exact (mul_eq_zero.mp hAB_zero).resolve_left hQ0_monic.ne_zero
        intro j
        have h1 : (Qv.coeff j - Qmv.coeff j).coeff r = 0 := by rw [← hA_coeff j, hA_zero, Polynomial.coeff_zero]
        have h2 : (Rv.coeff j - Rmv.coeff j).coeff r = 0 := by rw [← hB_coeff j, hB_zero, Polynomial.coeff_zero]
        rw [Polynomial.coeff_sub, sub_eq_zero] at h1 h2
        exact ⟨h1, h2⟩
  -- Bound degrees and show Hensel sequence stabilizes at M = n * D
  let D := max 1 (P.support.sup (fun j => (P.coeff j).totalDegree))
  let M := n * D
  have hP_line_deg : ∀ (v : Fin d → ℂ) (j : ℕ),
      ((P.map (MvPolynomial.aeval (fun i => Polynomial.C (v i) * Polynomial.X)).toRingHom).coeff j).natDegree ≤ D := by
    intro v j
    rw [Polynomial.coeff_map]
    by_cases hj : P.coeff j = 0
    · rw [hj, map_zero, Polynomial.natDegree_zero]; exact Nat.zero_le _
    · have hle_D : (P.coeff j).totalDegree ≤ D :=
        le_trans (Finset.le_sup (f := fun i => (P.coeff i).totalDegree) (Polynomial.mem_support_iff.mpr hj))
          (le_max_right 1 _)
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun r hr => ?_)
      rw [polyHom_coeff_lineMap]
      have h0 : MvPolynomial.homogeneousComponent r (P.coeff j) = 0 := by
        ext s
        rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
        split_ifs with hs
        · by_contra hne
          have hmem : s ∈ (P.coeff j).support := Finsupp.mem_support_iff.mpr hne
          have htd := MvPolynomial.le_totalDegree hmem
          have hdeg_eq : Finsupp.degree s = s.sum (fun _ e => e) := rfl
          rw [hdeg_eq] at hs
          omega
        · rfl
      rw [h0, map_zero]
  have hstab : ∀ r : ℕ, M ≤ r → seq r = seq M := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => rfl
    | succ r hr ihr =>
      have hgtM : M < r + 1 := by omega
      have hzero_Q : ∀ j, MvPolynomial.homogeneousComponent (r + 1) ((seq (r + 1)).1.coeff j) = 0 := by
        intro j
        by_contra hne
        obtain ⟨v, hv⟩ := mvPoly_exists_eval_ne_zero hne
        obtain ⟨Qv, Rv, hQvm, hRvm, hQvd, hRvd, hfacv, hQv0, hRv0⟩ := hlines v
        have hdeg_bound := poly_factor_coeff_degree_le (hP_monic.map _) hQvm hRvm
          (by rw [hP_monic.natDegree_map]; exact hPn) hQvd hRvd (le_of_lt hkn) hfacv (hP_line_deg v)
        have hagr := (hline_agree v (r + 1) Qv Rv hQvm hRvm hQvd hRvd hfacv hQv0 hRv0 (r + 1) le_rfl j).1
        rw [Polynomial.coeff_map, polyHom_coeff_lineMap] at hagr
        have hQv_zero : (Qv.coeff j).coeff (r + 1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg_bound.1 j)
            (lt_of_le_of_lt (Nat.mul_le_mul_right D (le_of_lt hkn)) hgtM))
        rw [hQv_zero] at hagr
        exact hv hagr.symm
      have hzero_R : ∀ j, MvPolynomial.homogeneousComponent (r + 1) ((seq (r + 1)).2.coeff j) = 0 := by
        intro j
        by_contra hne
        obtain ⟨v, hv⟩ := mvPoly_exists_eval_ne_zero hne
        obtain ⟨Qv, Rv, hQvm, hRvm, hQvd, hRvd, hfacv, hQv0, hRv0⟩ := hlines v
        have hdeg_bound := poly_factor_coeff_degree_le (hP_monic.map _) hQvm hRvm
          (by rw [hP_monic.natDegree_map]; exact hPn) hQvd hRvd (le_of_lt hkn) hfacv (hP_line_deg v)
        have hagr := (hline_agree v (r + 1) Qv Rv hQvm hRvm hQvd hRvd hfacv hQv0 hRv0 (r + 1) le_rfl j).2
        rw [Polynomial.coeff_map, polyHom_coeff_lineMap] at hagr
        have hRv_zero : (Rv.coeff j).coeff (r + 1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg_bound.2 j)
            (lt_of_le_of_lt (Nat.mul_le_mul_right D (Nat.sub_le n k)) hgtM))
        rw [hRv_zero] at hagr
        exact hv hagr.symm
      have hr_prop := hseq_prop r
      have hδQ_zero : (seq (r + 1)).1 = (seq r).1 := by
        apply Polynomial.ext; intro j
        have h1 := hzero_Q j
        change MvPolynomial.homogeneousComponent (r + 1) (((seq r).1 + polyHom (r + 1) _).coeff j) = 0 at h1
        rw [Polynomial.coeff_add, map_add, hr_prop.2.2.2.2.1 j (r + 1) (Nat.lt_succ_self r),
          zero_add, coeff_polyHom] at h1
        have hidem : ∀ f : A0, MvPolynomial.homogeneousComponent (r + 1)
            (MvPolynomial.homogeneousComponent (r + 1) f) =
            MvPolynomial.homogeneousComponent (r + 1) f := by
          intro f; apply MvPolynomial.ext; intro s
          rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
          split_ifs <;> rfl
        rw [hidem] at h1
        change ((seq r).1 + polyHom (r + 1) _).coeff j = (seq r).1.coeff j
        rw [Polynomial.coeff_add, coeff_polyHom, h1, add_zero]
      have hδR_zero : (seq (r + 1)).2 = (seq r).2 := by
        apply Polynomial.ext; intro j
        have h1 := hzero_R j
        change MvPolynomial.homogeneousComponent (r + 1) (((seq r).2 + polyHom (r + 1) _).coeff j) = 0 at h1
        rw [Polynomial.coeff_add, map_add, hr_prop.2.2.2.2.2.1 j (r + 1) (Nat.lt_succ_self r),
          zero_add, coeff_polyHom] at h1
        have hidem : ∀ f : A0, MvPolynomial.homogeneousComponent (r + 1)
            (MvPolynomial.homogeneousComponent (r + 1) f) =
            MvPolynomial.homogeneousComponent (r + 1) f := by
          intro f; apply MvPolynomial.ext; intro s
          rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
          split_ifs <;> rfl
        rw [hidem] at h1
        change ((seq r).2 + polyHom (r + 1) _).coeff j = (seq r).2.coeff j
        rw [Polynomial.coeff_add, coeff_polyHom, h1, add_zero]
      rw [Prod.ext hδQ_zero hδR_zero, ihr]
  have hM := hseq_prop M
  refine ⟨(seq M).1, (seq M).2, hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, ?_⟩
  rw [← sub_eq_zero]
  apply Polynomial.ext; intro j
  apply MvPolynomial.ext; intro s
  rw [Polynomial.coeff_zero, MvPolynomial.coeff_zero]
  let r := Finsupp.degree s
  let N := max M r
  have hvan := (hseq_prop N).2.2.2.2.2.2.2.2 j r (by omega)
  rw [hstab N (le_max_left M r)] at hvan
  have hc := congrArg (fun p : A0 => p.coeff s) hvan
  rw [MvPolynomial.coeff_homogeneousComponent, if_pos rfl, MvPolynomial.coeff_zero] at hc
  exact hc

/-! ### Section 5: Curve connectivity for finitely generated `ℂ`-domains -/

private lemma ringKrullDim_le_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    ringKrullDim R ≤ ringKrullDim S := by
  unfold ringKrullDim
  refine Order.krullDim_le_of_strictMono
    (fun p : PrimeSpectrum R => (⟨p.asIdeal.comap e.symm.toRingHom, p.isPrime.comap _⟩ : PrimeSpectrum S)) ?_
  intro p q hpq
  change p.asIdeal.comap e.symm.toRingHom < q.asIdeal.comap e.symm.toRingHom
  refine lt_of_le_of_ne (Ideal.comap_mono hpq.le) (fun heq => hpq.ne ?_)
  apply PrimeSpectrum.ext
  ext a
  have h1 := congrArg (fun I : Ideal S => e a ∈ I) heq
  simpa [Ideal.mem_comap] using h1

private lemma ringKrullDim_eq_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    ringKrullDim R = ringKrullDim S :=
  le_antisymm (ringKrullDim_le_of_ringEquiv e) (ringKrullDim_le_of_ringEquiv e.symm)

private lemma complex_monic_aeval_eq_zero_imp_exists_eq {B : Type*} [CommRing B] [Algebra ℂ B]
    [IsDomain B] (b : B) :
    ∀ (n : ℕ) (q : Polynomial ℂ), q.Monic → q.natDegree = n → Polynomial.aeval b q = 0 →
      ∃ c : ℂ, b = algebraMap ℂ B c := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro q hqm hqd hq0
    by_cases hn0 : n = 0
    · subst hn0
      have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hqm hqd
      rw [hq1, map_one] at hq0
      exact absurd hq0 one_ne_zero
    · have hdeg_ne : q.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hqm.ne_zero, hqd]
        exact_mod_cast hn0
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q hdeg_ne
      obtain ⟨q1, hq1⟩ := Polynomial.dvd_iff_isRoot.mpr hr
      have hlin_monic : (Polynomial.X - Polynomial.C r).Monic := Polynomial.monic_X_sub_C r
      have hq1_ne : q1 ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hq1; exact hqm.ne_zero hq1
      have hq1_monic : q1.Monic := by
        rw [Polynomial.Monic]
        have hlc := congrArg Polynomial.leadingCoeff hq1
        rw [hqm.leadingCoeff, Polynomial.leadingCoeff_mul, hlin_monic.leadingCoeff, one_mul] at hlc
        exact hlc.symm
      have hq1_deg : q1.natDegree < n := by
        have hnd := congrArg Polynomial.natDegree hq1
        rw [hqd, hlin_monic.natDegree_mul hq1_monic, Polynomial.natDegree_X_sub_C] at hnd
        omega
      rw [hq1, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hq0
      rcases mul_eq_zero.mp hq0 with h1 | h2
      · exact ⟨r, sub_eq_zero.mp h1⟩
      · exact ih q1.natDegree hq1_deg q1 hq1_monic rfl h2

private lemma exists_finset_span_of_finiteType_isIntegral {R B : Type*} [CommRing R] [CommRing B]
    [Algebra ℂ R] [Algebra ℂ B] [Algebra R B] [IsScalarTower ℂ R B]
    (hft : Algebra.FiniteType ℂ B) [Algebra.IsIntegral R B] :
    ∃ G : Finset B, ∀ b : B, b ∈ Submodule.span R (G : Set B) := by
  classical
  obtain ⟨S, hS⟩ := hft.out
  have hgen : ∀ T : Finset B, ∃ G : Finset B,
      ∀ b ∈ Algebra.adjoin R (T : Set B), b ∈ Submodule.span R (G : Set B) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨{1}, fun b hb => ?_⟩
      rw [Finset.coe_empty, Algebra.adjoin_empty] at hb
      rcases Algebra.mem_bot.mp hb with ⟨r, rfl⟩
      rw [← mul_one (algebraMap R B r), ← Algebra.smul_def]
      exact Submodule.smul_mem _ r (Submodule.subset_span (by simp))
    | @insert x T hxT ih =>
      obtain ⟨G, hG⟩ := ih
      obtain ⟨p, hpm, hp0⟩ := Algebra.IsIntegral.isIntegral (R := R) x
      let r := p.natDegree
      let G' : Finset B := (G ×ˢ Finset.range (r + 1)).image (fun z => z.1 * x ^ z.2)
      have hpow : ∀ (g : B), g ∈ Algebra.adjoin R (T : Set B) → ∀ k : ℕ,
          g * x ^ k ∈ Submodule.span R (G' : Set B) := by
        intro g hg k
        induction k using Nat.strong_induction_on with
        | h k ihk =>
          by_cases hkr : k ≤ r
          · have hg_span := hG g hg
            have hmul_mem : ∀ y ∈ Submodule.span R (G : Set B), y * x ^ k ∈ Submodule.span R (G' : Set B) := by
              intro y hy
              refine Submodule.span_induction (p := fun y _ => y * x ^ k ∈ Submodule.span R (G' : Set B)) ?_ ?_ ?_ ?_ hy
              · intro z hz
                refine Submodule.subset_span ?_
                exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(z, k), Finset.mem_product.mpr ⟨Finset.mem_coe.mp hz, Finset.mem_range.mpr (by omega)⟩, rfl⟩)
              · rw [zero_mul]; exact Submodule.zero_mem _
              · intro y1 y2 _ _ h1 h2; rw [add_mul]; exact Submodule.add_mem _ h1 h2
              · intro a y _ hy; rw [Algebra.smul_mul_assoc]; exact Submodule.smul_mem _ a hy
            exact hmul_mem g hg_span
          · have hxr : x ^ r = -(∑ j ∈ Finset.range r, p.coeff j • x ^ j) := by
              have hev : Polynomial.eval₂ (algebraMap R B) x p = 0 := hp0
              rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hpm.coeff_natDegree, map_one, one_mul] at hev
              have hev' : (∑ j ∈ Finset.range r, p.coeff j • x ^ j) + x ^ r = 0 := by
                simpa [Algebra.smul_def] using hev
              exact eq_neg_of_add_eq_zero_right hev'
            have hk_eq : k = (k - r) + r := by omega
            have hsplit : g * x ^ k = -(∑ j ∈ Finset.range r, p.coeff j • (g * x ^ ((k - r) + j))) := by
              calc g * x ^ k = g * (x ^ (k - r) * x ^ r) := by rw [← pow_add, ← hk_eq]
                _ = g * (x ^ (k - r) * (-(∑ j ∈ Finset.range r, p.coeff j • x ^ j))) := by rw [hxr]
                _ = -(∑ j ∈ Finset.range r, p.coeff j • (g * x ^ ((k - r) + j))) := by
                  rw [mul_neg, mul_neg, Finset.mul_sum, Finset.mul_sum]
                  congr 1
                  refine Finset.sum_congr rfl (fun j _ => ?_)
                  rw [Algebra.mul_smul_comm, Algebra.mul_smul_comm, ← mul_assoc, pow_add]
                  ring_nf
            rw [hsplit]
            refine Submodule.neg_mem _ (Submodule.sum_mem _ (fun j hj => ?_))
            have hjr : j < r := Finset.mem_range.mp hj
            exact Submodule.smul_mem _ (p.coeff j) (ihk ((k - r) + j) (by omega))
      let M := Algebra.adjoin R (T : Set B)
      let ev : Polynomial M →ₐ[M] B := Polynomial.aeval x
      refine ⟨G', fun b hb => ?_⟩
      have hle : Algebra.adjoin R ((insert x T : Finset B) : Set B) ≤ ev.range.restrictScalars R := by
        rw [Algebra.adjoin_le_iff]
        intro y hy
        rw [Finset.coe_insert, Set.mem_insert_iff] at hy
        rcases hy with rfl | hyT
        · exact ⟨Polynomial.X, by simp [ev]⟩
        · exact ⟨Polynomial.C ⟨y, Algebra.subset_adjoin hyT⟩, by simp [ev]⟩
      have hq_mem : ∀ q : Polynomial M, Polynomial.aeval x q ∈ Submodule.span R (G' : Set B) := by
        intro q
        induction q using Polynomial.induction_on' with
        | add q1 q2 ih1 ih2 => rw [map_add]; exact Submodule.add_mem _ ih1 ih2
        | monomial k a =>
          rw [Polynomial.aeval_monomial]
          change a.1 * x ^ k ∈ Submodule.span R (G' : Set B)
          exact hpow a.1 a.2 k
      obtain ⟨q, rfl⟩ := hle hb
      exact hq_mem q
  obtain ⟨G, hG⟩ := hgen S
  refine ⟨G, fun b => hG b ?_⟩
  have hle : Algebra.adjoin ℂ (S : Set B) ≤ (Algebra.adjoin R (S : Set B)).restrictScalars ℂ := by
    rw [Algebra.adjoin_le_iff]
    intro y hy
    change y ∈ Algebra.adjoin R (S : Set B)
    exact Algebra.subset_adjoin hy
  have hb_mem : b ∈ Algebra.adjoin ℂ (S : Set B) := by rw [hS]; trivial
  exact hle hb_mem

private lemma isCoprime_of_irreducible_not_dvd {K : Type*} [Field K] {f g : Polynomial K}
    (hf : Irreducible f) (hnd : ¬ f ∣ g) : IsCoprime f g := by
  classical
  let d := EuclideanDomain.gcd f g
  have hdf : d ∣ f := EuclideanDomain.gcd_dvd_left f g
  have hdg : d ∣ g := EuclideanDomain.gcd_dvd_right f g
  rcases hdf with ⟨q, hq⟩
  rcases hf.isUnit_or_isUnit hq with hd_unit | hq_unit
  · obtain ⟨u, hu⟩ := hd_unit
    have hbez : d = f * EuclideanDomain.gcdA f g + g * EuclideanDomain.gcdB f g :=
      EuclideanDomain.gcd_eq_gcd_ab f g
    refine ⟨((u⁻¹ : (Polynomial K)ˣ) : Polynomial K) * EuclideanDomain.gcdA f g,
      ((u⁻¹ : (Polynomial K)ˣ) : Polynomial K) * EuclideanDomain.gcdB f g, ?_⟩
    calc ((u⁻¹ : (Polynomial K)ˣ) : Polynomial K) * EuclideanDomain.gcdA f g * f +
          ((u⁻¹ : (Polynomial K)ˣ) : Polynomial K) * EuclideanDomain.gcdB f g * g
        = ((u⁻¹ : (Polynomial K)ˣ) : Polynomial K) *
            (f * EuclideanDomain.gcdA f g + g * EuclideanDomain.gcdB f g) := by ring
      _ = ((u⁻¹ : (Polynomial K)ˣ) : Polynomial K) * (u : Polynomial K) := by rw [← hbez, ← hu]
      _ = 1 := Units.inv_mul u
  · exfalso
    apply hnd
    obtain ⟨u, hu⟩ := hq_unit
    have hfd : f ∣ d := ⟨((u⁻¹ : (Polynomial K)ˣ) : Polynomial K), by
      calc d = d * ((u : Polynomial K) * ((u⁻¹ : (Polynomial K)ˣ) : Polynomial K)) := by
              rw [Units.mul_inv u, mul_one]
        _ = (d * q) * ((u⁻¹ : (Polynomial K)ˣ) : Polynomial K) := by rw [← hu, mul_assoc]
        _ = f * ((u⁻¹ : (Polynomial K)ˣ) : Polynomial K) := by rw [← hq]⟩
    exact dvd_trans hfd hdg

private lemma exists_primitive_conductor {d : ℕ} (B : Type) [CommRing B] [Algebra ℂ B] [IsDomain B]
    (hft : Algebra.FiniteType ℂ B) (ψ : MvPolynomial (Fin d) ℂ →ₐ[ℂ] B)
    (hψ_inj : Function.Injective ψ)
    (hψ_int : @Algebra.IsIntegral (MvPolynomial (Fin d) ℂ) B _ _ ψ.toRingHom.toAlgebra) :
    ∃ (α : B) (P U0 V0 : Polynomial (MvPolynomial (Fin d) ℂ))
      (Δ c : MvPolynomial (Fin d) ℂ),
      P.Monic ∧ 1 ≤ P.natDegree ∧
      Polynomial.eval₂ ψ.toRingHom α P = 0 ∧
      Irreducible (P.map (algebraMap (MvPolynomial (Fin d) ℂ) (FractionRing (MvPolynomial (Fin d) ℂ)))) ∧
      (∀ q : Polynomial (MvPolynomial (Fin d) ℂ), Polynomial.eval₂ ψ.toRingHom α q = 0 → P ∣ q) ∧
      Δ ≠ 0 ∧ U0 * P + V0 * P.derivative = Polynomial.C Δ ∧
      c ≠ 0 ∧ ∀ b : B, ∃ q : Polynomial (MvPolynomial (Fin d) ℂ),
        ψ c * b = Polynomial.eval₂ ψ.toRingHom α q := by
  classical
  let K := FractionRing (MvPolynomial (Fin d) ℂ)
  let L := FractionRing B
  letI : Algebra (MvPolynomial (Fin d) ℂ) B := ψ.toRingHom.toAlgebra
  haveI : Algebra.IsIntegral (MvPolynomial (Fin d) ℂ) B := hψ_int
  haveI : IsScalarTower ℂ (MvPolynomial (Fin d) ℂ) B := IsScalarTower.of_algebraMap_eq (fun z => (ψ.commutes z).symm)
  haveI : Module.IsTorsionFree (MvPolynomial (Fin d) ℂ) B := by
    haveI : NoZeroSMulDivisors (MvPolynomial (Fin d) ℂ) B :=
      ⟨fun {a b} h => by
        change ψ a * b = 0 at h
        rcases mul_eq_zero.mp h with h1 | h2
        · exact Or.inl (hψ_inj (by simpa using h1))
        · exact Or.inr h2⟩
    infer_instance
  have hψ_nzd : ∀ a : nonZeroDivisors (MvPolynomial (Fin d) ℂ), IsUnit (((algebraMap B L).comp ψ.toRingHom) a) := by
    intro a
    have ha0 : (a : (MvPolynomial (Fin d) ℂ)) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp a.2
    have hψa : ψ a ≠ 0 := fun h => ha0 (hψ_inj (by simpa using h))
    have hLa : algebraMap B L (ψ a) ≠ 0 := fun h => hψa (IsFractionRing.injective B L (by simpa using h))
    exact isUnit_iff_ne_zero.mpr hLa
  let ιKL : K →+* L := IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin d) ℂ)) hψ_nzd
  letI : Algebra K L := ιKL.toAlgebra
  haveI : IsScalarTower (MvPolynomial (Fin d) ℂ) K L := IsScalarTower.of_algebraMap_eq (fun a => by
    rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin d) ℂ) B L]
    change algebraMap B L (ψ a) = ιKL (algebraMap (MvPolynomial (Fin d) ℂ) K a)
    exact (IsLocalization.lift_eq hψ_nzd a).symm)
  -- Denominator clearing in L over (MvPolynomial (Fin d) ℂ)
  have hclear_L : ∀ y : L, ∃ (a : (MvPolynomial (Fin d) ℂ)) (b : B), a ≠ 0 ∧ ιKL (algebraMap (MvPolynomial (Fin d) ℂ) K a) * y = algebraMap B L b := by
    intro y
    obtain ⟨⟨b1, ⟨b2, hb2⟩⟩, hy⟩ := IsLocalization.surj (nonZeroDivisors B) y
    have hb2_ne : b2 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb2
    have hex_deg : ∃ n : ℕ, ∃ q : Polynomial (MvPolynomial (Fin d) ℂ), q ≠ 0 ∧ q.natDegree = n ∧ Polynomial.eval₂ ψ.toRingHom b2 q = 0 := by
      obtain ⟨p, hpm, hp0⟩ := Algebra.IsIntegral.isIntegral (R := (MvPolynomial (Fin d) ℂ)) b2
      exact ⟨p.natDegree, p, hpm.ne_zero, rfl, hp0⟩
    let n0 := Nat.find hex_deg
    obtain ⟨q, hq_ne, hq_deg, hq0⟩ := Nat.find_spec hex_deg
    have hq_c0 : q.coeff 0 ≠ 0 := by
      intro hc0
      have hq_eq : q = Polynomial.X * q.divX := by
        have := Polynomial.X_mul_divX_add q
        rw [hc0, map_zero, add_zero] at this
        exact this.symm
      have hdiv_ne : q.divX ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hq_eq; exact hq_ne hq_eq
      have hdiv_deg : q.divX.natDegree < n0 := by
        have hnd := congrArg Polynomial.natDegree hq_eq
        rw [hq_deg, Polynomial.natDegree_X_mul hdiv_ne] at hnd
        omega
      have hdiv_eval : Polynomial.eval₂ ψ.toRingHom b2 q.divX = 0 := by
        rw [hq_eq, Polynomial.eval₂_mul, Polynomial.eval₂_X] at hq0
        exact (mul_eq_zero.mp hq0).resolve_left hb2_ne
      exact Nat.find_min hex_deg hdiv_deg ⟨q.divX, hdiv_ne, rfl, hdiv_eval⟩
    have hq_split : q = Polynomial.C (q.coeff 0) + Polynomial.X * q.divX := by
      rw [add_comm]; exact (Polynomial.X_mul_divX_add q).symm
    have hrel : ψ (q.coeff 0) = -(b2 * Polynomial.eval₂ ψ.toRingHom b2 q.divX) := by
      rw [hq_split, Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_X] at hq0
      exact eq_neg_of_add_eq_zero_left hq0
    refine ⟨q.coeff 0, -(b1 * Polynomial.eval₂ ψ.toRingHom b2 q.divX), hq_c0, ?_⟩
    have hι : ιKL (algebraMap (MvPolynomial (Fin d) ℂ) K (q.coeff 0)) = algebraMap B L (ψ (q.coeff 0)) :=
      IsLocalization.lift_eq hψ_nzd (q.coeff 0)
    rw [hι, hrel, map_neg, map_mul, map_neg, map_mul]
    have hy' : y * algebraMap B L b2 = algebraMap B L b1 := hy
    calc -(algebraMap B L b2 * algebraMap B L (Polynomial.eval₂ ψ.toRingHom b2 q.divX)) * y
        = -((y * algebraMap B L b2) * algebraMap B L (Polynomial.eval₂ ψ.toRingHom b2 q.divX)) := by ring
      _ = -(algebraMap B L b1 * algebraMap B L (Polynomial.eval₂ ψ.toRingHom b2 q.divX)) := by rw [hy']
  -- Finite-dimensionality of L over K
  obtain ⟨G, hG⟩ := exists_finset_span_of_finiteType_isIntegral (R := (MvPolynomial (Fin d) ℂ)) hft
  have hspan_L : Submodule.span K ((G.image (algebraMap B L)) : Set L) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨a, b, ha0, hab⟩ := hclear_L y
    have haK : algebraMap (MvPolynomial (Fin d) ℂ) K a ≠ 0 := fun h => ha0 (IsFractionRing.injective (MvPolynomial (Fin d) ℂ) K (by simpa using h))
    have hy_eq : y = (algebraMap (MvPolynomial (Fin d) ℂ) K a)⁻¹ • algebraMap B L b := by
      rw [Algebra.smul_def]
      change y = ιKL (algebraMap (MvPolynomial (Fin d) ℂ) K a)⁻¹ * algebraMap B L b
      rw [map_inv₀, ← hab, inv_mul_cancel_left₀]
      exact (map_ne_zero_iff ιKL ιKL.injective).mpr haK
    rw [hy_eq]
    refine Submodule.smul_mem _ _ ?_
    have hb_span := hG b
    refine Submodule.span_induction (p := fun x _ => algebraMap B L x ∈ Submodule.span K ((G.image (algebraMap B L)) : Set L))
      ?_ ?_ ?_ ?_ hb_span
    · intro g hg
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨g, Finset.mem_coe.mp hg, rfl⟩))
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro x1 x2 _ _ h1 h2; rw [map_add]; exact Submodule.add_mem _ h1 h2
    · intro r x _ hx
      have hsmul : algebraMap B L (r • x) = (algebraMap (MvPolynomial (Fin d) ℂ) K r) • algebraMap B L x := by
        change algebraMap B L (ψ r * x) = ιKL (algebraMap (MvPolynomial (Fin d) ℂ) K r) * algebraMap B L x
        rw [map_mul, IsLocalization.lift_eq hψ_nzd r]
        rfl
      rw [hsmul]
      exact Submodule.smul_mem _ _ hx
  haveI : FiniteDimensional K L :=
    Module.Finite.of_fg_top (by rw [← hspan_L]; exact Submodule.fg_span (Finset.finite_toSet _))
  haveI : CharZero K := by
    refine ⟨fun m n h => ?_⟩
    have hinj : Function.Injective ((algebraMap (MvPolynomial (Fin d) ℂ) K).comp (MvPolynomial.C : ℂ →+* (MvPolynomial (Fin d) ℂ))) :=
      (IsFractionRing.injective (MvPolynomial (Fin d) ℂ) K).comp (MvPolynomial.C_injective (Fin d) ℂ)
    exact Nat.cast_injective (R := ℂ) (hinj (by simpa using h))
  -- Primitive element
  obtain ⟨γ, hγ⟩ := Field.exists_primitive_element K L
  obtain ⟨a0, α, ha0, hγα⟩ := hclear_L γ
  have ha0K : algebraMap (MvPolynomial (Fin d) ℂ) K a0 ≠ 0 := fun h => ha0 (IsFractionRing.injective (MvPolynomial (Fin d) ℂ) K (by simpa using h))
  have hα_prim : IntermediateField.adjoin K ({algebraMap B L α} : Set L) = ⊤ := by
    rw [eq_top_iff, ← hγ, IntermediateField.adjoin_le_iff]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    have hγ_eq : γ = algebraMap K L (algebraMap (MvPolynomial (Fin d) ℂ) K a0)⁻¹ * algebraMap B L α := by
      change γ = ιKL (algebraMap (MvPolynomial (Fin d) ℂ) K a0)⁻¹ * algebraMap B L α
      rw [map_inv₀, ← hγα, inv_mul_cancel_left₀ ((map_ne_zero_iff ιKL ιKL.injective).mpr ha0K)]
    rw [hγ_eq]
    exact IntermediateField.mul_mem _ (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.subset_adjoin K _ (Set.mem_singleton _))
  -- Minimal polynomial over (MvPolynomial (Fin d) ℂ) = minpoly over K
  haveI : IsIntegrallyClosed (MvPolynomial (Fin d) ℂ) := UniqueFactorizationMonoid.instIsIntegrallyClosed
  let P : Polynomial (MvPolynomial (Fin d) ℂ) := minpoly (MvPolynomial (Fin d) ℂ) α
  have hP_monic : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral (R := (MvPolynomial (Fin d) ℂ)) α)
  have hP_deg : 1 ≤ P.natDegree := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := (MvPolynomial (Fin d) ℂ)) α)
  have hP_eval : Polynomial.eval₂ ψ.toRingHom α P = 0 := minpoly.aeval (MvPolynomial (Fin d) ℂ) α
  have hP_eq_K : P.map (algebraMap (MvPolynomial (Fin d) ℂ) K) = minpoly K (algebraMap B L α) :=
    (minpoly.isIntegrallyClosed_eq_field_fractions K L (Algebra.IsIntegral.isIntegral (R := (MvPolynomial (Fin d) ℂ)) α)).symm
  have hαL_int : IsIntegral K (algebraMap B L α) :=
    Algebra.IsIntegral.isIntegral (algebraMap B L α)
  have hPK_irred : Irreducible (P.map (algebraMap (MvPolynomial (Fin d) ℂ) K)) := by
    rw [hP_eq_K]
    exact minpoly.irreducible hαL_int
  -- Divisibility in Polynomial (MvPolynomial (Fin d) ℂ)
  have hP_dvd : ∀ q : Polynomial (MvPolynomial (Fin d) ℂ), Polynomial.eval₂ ψ.toRingHom α q = 0 → P ∣ q := by
    intro q hq
    have hqK_eval : Polynomial.aeval (algebraMap B L α) (q.map (algebraMap (MvPolynomial (Fin d) ℂ) K)) = 0 := by
      rw [Polynomial.aeval_map_algebraMap]
      have hcomp : Polynomial.eval₂ (algebraMap (MvPolynomial (Fin d) ℂ) L) (algebraMap B L α) q =
          algebraMap B L (Polynomial.eval₂ ψ.toRingHom α q) := by
        rw [Polynomial.hom_eval₂]
        exact congrArg (fun f => Polynomial.eval₂ f (algebraMap B L α) q)
          (RingHom.ext fun a => IsScalarTower.algebraMap_apply (MvPolynomial (Fin d) ℂ) B L a)
      change Polynomial.eval₂ (algebraMap (MvPolynomial (Fin d) ℂ) L) (algebraMap B L α) q = 0
      rw [hcomp, hq, map_zero]
    have hdvdK : P.map (algebraMap (MvPolynomial (Fin d) ℂ) K) ∣ q.map (algebraMap (MvPolynomial (Fin d) ℂ) K) := by
      rw [hP_eq_K]; exact minpoly.dvd K (algebraMap B L α) hqK_eval
    have hdiv := Polynomial.modByMonic_add_div q P
    let Rrem := q %ₘ P
    have hRrem_lt : Rrem.degree < P.degree := Polynomial.degree_modByMonic_lt q hP_monic
    have hRK_dvd : P.map (algebraMap (MvPolynomial (Fin d) ℂ) K) ∣ Rrem.map (algebraMap (MvPolynomial (Fin d) ℂ) K) := by
      have hm := congrArg (Polynomial.map (algebraMap (MvPolynomial (Fin d) ℂ) K)) hdiv
      rw [Polynomial.map_add, Polynomial.map_mul] at hm
      have h1 : Rrem.map (algebraMap (MvPolynomial (Fin d) ℂ) K) = q.map (algebraMap (MvPolynomial (Fin d) ℂ) K) - P.map (algebraMap (MvPolynomial (Fin d) ℂ) K) * (q /ₘ P).map (algebraMap (MvPolynomial (Fin d) ℂ) K) :=
        eq_sub_of_add_eq hm
      rw [h1]
      exact dvd_sub hdvdK (dvd_mul_right _ _)
    have hRK_zero : Rrem.map (algebraMap (MvPolynomial (Fin d) ℂ) K) = 0 := by
      by_contra hne
      have hle := Polynomial.degree_le_of_dvd hRK_dvd hne
      have hdeg_R : (Rrem.map (algebraMap (MvPolynomial (Fin d) ℂ) K)).degree = Rrem.degree :=
        Polynomial.degree_map_eq_of_injective (IsFractionRing.injective (MvPolynomial (Fin d) ℂ) K) Rrem
      have hdeg_P : (P.map (algebraMap (MvPolynomial (Fin d) ℂ) K)).degree = P.degree :=
        Polynomial.degree_map_eq_of_injective (IsFractionRing.injective (MvPolynomial (Fin d) ℂ) K) P
      rw [hdeg_R, hdeg_P] at hle
      exact not_lt_of_ge hle hRrem_lt
    have hRrem_zero : Rrem = 0 := by
      apply Polynomial.map_injective (algebraMap (MvPolynomial (Fin d) ℂ) K) (IsFractionRing.injective (MvPolynomial (Fin d) ℂ) K)
      rw [hRK_zero, Polynomial.map_zero]
    exact ⟨q /ₘ P, by have h0 : q %ₘ P = 0 := hRrem_zero; rw [h0, zero_add] at hdiv; exact hdiv.symm⟩
  -- Helper: clear denominators of a polynomial over K
  have hclear_poly : ∀ f : Polynomial K, ∃ (a : (MvPolynomial (Fin d) ℂ)) (f0 : Polynomial (MvPolynomial (Fin d) ℂ)),
      a ≠ 0 ∧ f0.map (algebraMap (MvPolynomial (Fin d) ℂ) K) = Polynomial.C (algebraMap (MvPolynomial (Fin d) ℂ) K a) * f := by
    intro f
    have hcoeff : ∀ j : ℕ, ∃ (a : (MvPolynomial (Fin d) ℂ)) (b : (MvPolynomial (Fin d) ℂ)), a ≠ 0 ∧ algebraMap (MvPolynomial (Fin d) ℂ) K a * f.coeff j = algebraMap (MvPolynomial (Fin d) ℂ) K b := by
      intro j
      obtain ⟨⟨b, ⟨a, ha⟩⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (MvPolynomial (Fin d) ℂ)) (f.coeff j)
      exact ⟨a, b, mem_nonZeroDivisors_iff_ne_zero.mp ha, by rw [mul_comm]; exact hab⟩
    choose aj bj haj hrel using hcoeff
    let a : (MvPolynomial (Fin d) ℂ) := ∏ j ∈ f.support, aj j
    have ha_ne : a ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => haj j)
    let f0 : Polynomial (MvPolynomial (Fin d) ℂ) := ∑ j ∈ f.support,
      Polynomial.monomial j ((∏ i ∈ f.support.erase j, aj i) * bj j)
    refine ⟨a, f0, ha_ne, ?_⟩
    apply Polynomial.ext; intro j
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    dsimp only [f0]
    rw [Polynomial.finsetSum_coeff, map_sum]
    by_cases hj : j ∈ f.support
    · rw [Finset.sum_eq_single j]
      · rw [Polynomial.coeff_monomial, if_pos rfl, map_mul, map_prod]
        have ha_split : algebraMap (MvPolynomial (Fin d) ℂ) K a = (∏ i ∈ f.support.erase j, algebraMap (MvPolynomial (Fin d) ℂ) K (aj i)) * algebraMap (MvPolynomial (Fin d) ℂ) K (aj j) := by
          dsimp only [a]; rw [← Finset.mul_prod_erase f.support aj hj, map_mul, map_prod, mul_comm]
        rw [ha_split, mul_assoc, hrel j]
      · intro i _ hne; simp [Polynomial.coeff_monomial, hne]
      · intro hnot; exact absurd hj hnot
    · rw [Finset.sum_eq_zero]
      · rw [Polynomial.notMem_support_iff.mp hj, mul_zero]
      · intro i hi; have hne : i ≠ j := fun h => hj (h ▸ hi); simp [Polynomial.coeff_monomial, hne]
  -- Bezout relation U0 * P + V0 * P' = C Δ
  have hPK_deriv_ne : (P.map (algebraMap (MvPolynomial (Fin d) ℂ) K)).derivative ≠ 0 := by
    have hdegK : (P.map (algebraMap (MvPolynomial (Fin d) ℂ) K)).natDegree = P.natDegree :=
      hP_monic.natDegree_map (algebraMap (MvPolynomial (Fin d) ℂ) K)
    intro h0
    have hc := congrArg (fun p : Polynomial K => p.coeff (P.natDegree - 1)) h0
    rw [Polynomial.coeff_zero, Polynomial.coeff_derivative] at hc
    have hidx : P.natDegree - 1 + 1 = P.natDegree := by omega
    have hlc : (P.map (algebraMap (MvPolynomial (Fin d) ℂ) K)).coeff P.natDegree = 1 := by
      rw [← hdegK]
      exact (hP_monic.map (algebraMap (MvPolynomial (Fin d) ℂ) K)).coeff_natDegree
    rw [hidx, hlc, one_mul] at hc
    have hcast : ((P.natDegree : ℕ) : K) = 0 := by
      rw [← hidx, Nat.cast_add, Nat.cast_one]
      exact hc
    exact (Nat.cast_ne_zero.mpr (by omega : P.natDegree ≠ 0)) hcast
  have hPK_not_dvd : ¬ (P.map (algebraMap (MvPolynomial (Fin d) ℂ) K) ∣ (P.map (algebraMap (MvPolynomial (Fin d) ℂ) K)).derivative) := by
    intro hdvd
    have hle := Polynomial.natDegree_le_of_dvd hdvd hPK_deriv_ne
    have hlt : (P.map (algebraMap (MvPolynomial (Fin d) ℂ) K)).derivative.natDegree < (P.map (algebraMap (MvPolynomial (Fin d) ℂ) K)).natDegree :=
      Polynomial.natDegree_derivative_lt (by rw [hP_monic.natDegree_map]; omega)
    omega
  have hcopK : IsCoprime (P.map (algebraMap (MvPolynomial (Fin d) ℂ) K)) (P.map (algebraMap (MvPolynomial (Fin d) ℂ) K)).derivative :=
    isCoprime_of_irreducible_not_dvd hPK_irred hPK_not_dvd
  obtain ⟨UK, VK, hUVK⟩ := hcopK
  obtain ⟨aU, U1, haU, hU1⟩ := hclear_poly UK
  obtain ⟨aV, V1, haV, hV1⟩ := hclear_poly VK
  let Δ : (MvPolynomial (Fin d) ℂ) := aU * aV
  have hΔ_ne : Δ ≠ 0 := mul_ne_zero haU haV
  let U0 : Polynomial (MvPolynomial (Fin d) ℂ) := Polynomial.C aV * U1
  let V0 : Polynomial (MvPolynomial (Fin d) ℂ) := Polynomial.C aU * V1
  have hBez : U0 * P + V0 * P.derivative = Polynomial.C Δ := by
    apply Polynomial.map_injective (algebraMap (MvPolynomial (Fin d) ℂ) K) (IsFractionRing.injective (MvPolynomial (Fin d) ℂ) K)
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C]
    dsimp only [U0, V0, Δ]
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
      hU1, hV1, ← Polynomial.derivative_map, map_mul, Polynomial.C_mul]
    calc Polynomial.C (algebraMap (MvPolynomial (Fin d) ℂ) K aV) * (Polynomial.C (algebraMap (MvPolynomial (Fin d) ℂ) K aU) * UK) * Polynomial.map (algebraMap (MvPolynomial (Fin d) ℂ) K) P +
          Polynomial.C (algebraMap (MvPolynomial (Fin d) ℂ) K aU) * (Polynomial.C (algebraMap (MvPolynomial (Fin d) ℂ) K aV) * VK) * (Polynomial.map (algebraMap (MvPolynomial (Fin d) ℂ) K) P).derivative
        = Polynomial.C (algebraMap (MvPolynomial (Fin d) ℂ) K aU) * Polynomial.C (algebraMap (MvPolynomial (Fin d) ℂ) K aV) *
            (UK * Polynomial.map (algebraMap (MvPolynomial (Fin d) ℂ) K) P + VK * (Polynomial.map (algebraMap (MvPolynomial (Fin d) ℂ) K) P).derivative) := by ring
      _ = Polynomial.C (algebraMap (MvPolynomial (Fin d) ℂ) K aU) * Polynomial.C (algebraMap (MvPolynomial (Fin d) ℂ) K aV) * 1 := by rw [hUVK]
      _ = Polynomial.C (algebraMap (MvPolynomial (Fin d) ℂ) K aU) * Polynomial.C (algebraMap (MvPolynomial (Fin d) ℂ) K aV) := mul_one _
  -- Conductor c
  have hgen_cond : ∀ g : B, ∃ (cg : (MvPolynomial (Fin d) ℂ)) (qg : Polynomial (MvPolynomial (Fin d) ℂ)),
      cg ≠ 0 ∧ ψ cg * g = Polynomial.eval₂ ψ.toRingHom α qg := by
    intro g
    have hS_inv : ∀ x : L, x ∈ (Polynomial.aeval (R := K) (algebraMap B L α)).range →
        x⁻¹ ∈ (Polynomial.aeval (R := K) (algebraMap B L α)).range := by
      intro x hx
      by_cases hx0 : x = 0
      · rw [hx0, inv_zero]; exact zero_mem _
      · obtain ⟨q, hq⟩ := hx
        have hq' : Polynomial.aeval (algebraMap B L α) q = x := hq
        have hnd : ¬ (P.map (algebraMap (MvPolynomial (Fin d) ℂ) K) ∣ q) := by
          rintro ⟨r, rfl⟩
          apply hx0
          rw [← hq', map_mul, hP_eq_K, minpoly.aeval, zero_mul]
        obtain ⟨u, v, huv⟩ := isCoprime_of_irreducible_not_dvd hPK_irred hnd
        refine ⟨v, ?_⟩
        have hev := congrArg (Polynomial.aeval (algebraMap B L α)) huv
        rw [map_add, map_mul, map_mul, map_one, hP_eq_K, minpoly.aeval, mul_zero, zero_add, hq'] at hev
        change Polynomial.aeval (algebraMap B L α) v = x⁻¹
        exact eq_inv_of_mul_eq_one_left hev
    let Sfield : IntermediateField K L :=
      { (Polynomial.aeval (R := K) (algebraMap B L α)).range with inv_mem' := hS_inv }
    have hmem2 : algebraMap B L g ∈ (Polynomial.aeval (R := K) (algebraMap B L α)).range := by
      have hle : IntermediateField.adjoin K ({algebraMap B L α} : Set L) ≤ Sfield := by
        rw [IntermediateField.adjoin_le_iff]
        intro y hy
        rw [Set.mem_singleton_iff] at hy
        subst hy
        exact ⟨Polynomial.X, by simp⟩
      have htop : (⊤ : IntermediateField K L) ≤ Sfield := by rwa [← hα_prim]
      exact htop trivial
    obtain ⟨qK, hqK⟩ := hmem2
    obtain ⟨cg, qg, hcg, hqg⟩ := hclear_poly qK
    refine ⟨cg, qg, hcg, ?_⟩
    apply IsFractionRing.injective B L
    rw [map_mul]
    have hL1 : algebraMap B L (ψ cg) = algebraMap K L (algebraMap (MvPolynomial (Fin d) ℂ) K cg) :=
      (IsLocalization.lift_eq hψ_nzd cg).symm
    have hL2 : algebraMap B L (Polynomial.eval₂ ψ.toRingHom α qg) =
        Polynomial.aeval (algebraMap B L α) (qg.map (algebraMap (MvPolynomial (Fin d) ℂ) K)) := by
      rw [Polynomial.aeval_map_algebraMap, Polynomial.hom_eval₂]; rfl
    have hqK' : Polynomial.aeval (algebraMap B L α) qK = algebraMap B L g := hqK
    rw [hL1, hL2, hqg, map_mul, Polynomial.aeval_C, hqK']
  choose cg qg hcg hqrel using hgen_cond
  let c : (MvPolynomial (Fin d) ℂ) := ∏ g ∈ G, cg g
  have hc_ne : c ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun g _ => hcg g)
  have hc_prop : ∀ b : B, ∃ q : Polynomial (MvPolynomial (Fin d) ℂ), ψ c * b = Polynomial.eval₂ ψ.toRingHom α q := by
    intro b
    have hb_span := hG b
    refine Submodule.span_induction
      (p := fun x _ => ∃ q : Polynomial (MvPolynomial (Fin d) ℂ), ψ c * x = Polynomial.eval₂ ψ.toRingHom α q) ?_ ?_ ?_ ?_ hb_span
    · intro g hg
      have hgG : g ∈ G := Finset.mem_coe.mp hg
      refine ⟨Polynomial.C (∏ h ∈ G.erase g, cg h) * qg g, ?_⟩
      have hc_split : c = (∏ h ∈ G.erase g, cg h) * cg g := by
        rw [mul_comm]; exact (Finset.mul_prod_erase G cg hgG).symm
      rw [hc_split, map_mul, mul_assoc, hqrel g, Polynomial.eval₂_mul, Polynomial.eval₂_C]
      rfl
    · exact ⟨0, by simp⟩
    · rintro x1 x2 _ _ ⟨q1, h1⟩ ⟨q2, h2⟩
      exact ⟨q1 + q2, by rw [mul_add, h1, h2, Polynomial.eval₂_add]⟩
    · rintro r x _ ⟨qx, hx⟩
      refine ⟨Polynomial.C r * qx, ?_⟩
      change ψ c * (ψ r * x) = _
      rw [← mul_assoc, mul_comm (ψ c) (ψ r), mul_assoc, hx, Polynomial.eval₂_mul, Polynomial.eval₂_C]
      rfl
  exact ⟨α, P, U0, V0, Δ, c, hP_monic, hP_deg, hP_eval, hPK_irred, hP_dvd, hΔ_ne, hBez, hc_ne, hc_prop⟩

private lemma line_ideal_comap_eq {d : ℕ} (hd : 2 ≤ d) (B : Type) [CommRing B] [Algebra ℂ B] [IsDomain B]
    (hft : Algebra.FiniteType ℂ B) (ψ : MvPolynomial (Fin d) ℂ →ₐ[ℂ] B)
    (hψ_inj : Function.Injective ψ)
    (hψ_int : @Algebra.IsIntegral (MvPolynomial (Fin d) ℂ) B _ _ ψ.toRingHom.toAlgebra)
    (w u0 : Fin d → ℂ) (i0 : Fin d) (hδ_ne : u0 i0 - w i0 ≠ 0)
    (q : Ideal B) (hq_min : q ∈ ((RingHom.ker
      (MvPolynomial.aeval (fun i => Polynomial.C (w i) + Polynomial.C (u0 i - w i) * Polynomial.X) :
        MvPolynomial (Fin d) ℂ →ₐ[ℂ] Polynomial ℂ).toRingHom).map ψ.toRingHom).minimalPrimes) :
    let Lmap : MvPolynomial (Fin d) ℂ →ₐ[ℂ] Polynomial ℂ :=
      MvPolynomial.aeval (fun i => Polynomial.C (w i) + Polynomial.C (u0 i - w i) * Polynomial.X)
    q.comap ψ.toRingHom = RingHom.ker Lmap.toRingHom := by
  classical
  intro Lmap
  letI : Algebra (MvPolynomial (Fin d) ℂ) B := ψ.toRingHom.toAlgebra
  haveI : Algebra.IsIntegral (MvPolynomial (Fin d) ℂ) B := hψ_int
  haveI : IsIntegrallyClosed (MvPolynomial (Fin d) ℂ) := UniqueFactorizationMonoid.instIsIntegrallyClosed
  haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing ℂ B
  haveI : Module.IsTorsionFree (MvPolynomial (Fin d) ℂ) B := by
    haveI : NoZeroSMulDivisors (MvPolynomial (Fin d) ℂ) B :=
      ⟨fun {a b} h => by
        change ψ a * b = 0 at h
        rcases mul_eq_zero.mp h with h1 | h2
        · exact Or.inl (hψ_inj (by simpa using h1))
        · exact Or.inr h2⟩
    infer_instance
  let δ : ℂ := u0 i0 - w i0
  let I_L : Ideal (MvPolynomial (Fin d) ℂ) := RingHom.ker Lmap.toRingHom
  have hI_L_prime : I_L.IsPrime := RingHom.ker_isPrime Lmap.toRingHom
  let gen : {j : Fin d // j ≠ i0} → MvPolynomial (Fin d) ℂ := fun j =>
    MvPolynomial.X j.1 - MvPolynomial.C (w j.1) -
      MvPolynomial.C ((u0 j.1 - w j.1) * δ⁻¹) * (MvPolynomial.X i0 - MvPolynomial.C (w i0))
  have hLmap_X : ∀ j : Fin d, Lmap (MvPolynomial.X j) = Polynomial.C (w j) + Polynomial.C (u0 j - w j) * Polynomial.X :=
    fun j => MvPolynomial.aeval_X _ j
  have hLmap_C : ∀ c : ℂ, Lmap (MvPolynomial.C c) = Polynomial.C c := fun c => by
    rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes]; rfl
  have hgen_mem : ∀ j : {j : Fin d // j ≠ i0}, gen j ∈ I_L := by
    intro j
    change Lmap (gen j) = 0
    dsimp only [gen]
    rw [map_sub, map_sub, map_mul, map_sub, hLmap_X, hLmap_X, hLmap_C, hLmap_C, hLmap_C]
    rw [add_sub_cancel_left, add_sub_cancel_left, ← mul_assoc, ← map_mul]
    have hcalc : (u0 j.1 - w j.1) * δ⁻¹ * (u0 i0 - w i0) = u0 j.1 - w j.1 := by
      change (u0 j.1 - w j.1) * δ⁻¹ * δ = u0 j.1 - w j.1
      rw [mul_assoc, inv_mul_cancel₀ hδ_ne, mul_one]
    rw [hcalc, sub_self]
  let linExpr : Fin d → MvPolynomial (Fin d) ℂ := fun j =>
    if j = i0 then MvPolynomial.X i0
    else MvPolynomial.C (w j) + MvPolynomial.C ((u0 j - w j) * δ⁻¹) * (MvPolynomial.X i0 - MvPolynomial.C (w i0))
  let σ : MvPolynomial (Fin d) ℂ →ₐ[ℂ] MvPolynomial (Fin d) ℂ := MvPolynomial.aeval linExpr
  have hσ_X : ∀ j : Fin d, σ (MvPolynomial.X j) = linExpr j := fun j => MvPolynomial.aeval_X _ j
  have hσ_C : ∀ c : ℂ, σ (MvPolynomial.C c) = MvPolynomial.C c := fun c => by
    rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes]
  have hσ_sub : ∀ a : MvPolynomial (Fin d) ℂ, a - σ a ∈ Ideal.span (Set.range gen) := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C c => rw [hσ_C, sub_self]; exact Ideal.zero_mem _
    | add p q ihp ihq =>
      have h1 : p + q - σ (p + q) = (p - σ p) + (q - σ q) := by rw [map_add]; ring
      rw [h1]; exact Ideal.add_mem _ ihp ihq
    | mul_X p j ihp =>
      have h1 : p * MvPolynomial.X j - σ (p * MvPolynomial.X j) =
          (p - σ p) * MvPolynomial.X j + σ p * (MvPolynomial.X j - σ (MvPolynomial.X j)) := by
        rw [map_mul]; ring
      rw [h1]
      refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ ihp) (Ideal.mul_mem_left _ _ ?_)
      rw [hσ_X]
      by_cases hji : j = i0
      · subst hji; dsimp only [linExpr]; rw [if_pos rfl, sub_self]; exact Ideal.zero_mem _
      · have heq : MvPolynomial.X j - linExpr j = gen ⟨j, hji⟩ := by
          dsimp only [linExpr, gen]; rw [if_neg hji]; ring
        rw [heq]
        exact Ideal.subset_span ⟨⟨j, hji⟩, rfl⟩
  have hLmap_σ : ∀ a : MvPolynomial (Fin d) ℂ, Lmap (σ a) = Lmap a := by
    intro a
    have hle : Ideal.span (Set.range gen) ≤ I_L := by
      rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩; exact hgen_mem j
    have h0 : Lmap (a - σ a) = 0 := hle (hσ_sub a)
    rw [map_sub, sub_eq_zero] at h0
    exact h0.symm
  have hσ_range : ∀ a : MvPolynomial (Fin d) ℂ, ∃ p : Polynomial ℂ, σ a = Polynomial.aeval (MvPolynomial.X i0) p := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C c => exact ⟨Polynomial.C c, by rw [hσ_C, Polynomial.aeval_C]; rfl⟩
    | add p1 p2 ih1 ih2 =>
      rcases ih1 with ⟨q1, hq1⟩; rcases ih2 with ⟨q2, hq2⟩
      exact ⟨q1 + q2, by rw [map_add, hq1, hq2, map_add]⟩
    | mul_X p j ih =>
      rcases ih with ⟨q, hq⟩
      by_cases hji : j = i0
      · subst hji
        refine ⟨q * Polynomial.X, ?_⟩
        rw [map_mul, hq, hσ_X, map_mul, Polynomial.aeval_X]
        dsimp only [linExpr]; rw [if_pos rfl]
      · refine ⟨q * (Polynomial.C (w j) + Polynomial.C ((u0 j - w j) * δ⁻¹) * (Polynomial.X - Polynomial.C (w i0))), ?_⟩
        rw [map_mul, hq, hσ_X, map_mul, map_add, map_mul, map_sub,
          Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X]
        dsimp only [linExpr]; rw [if_neg hji]; rfl
  have hI_L_eq_span : I_L = Ideal.span (Set.range gen) := by
    apply le_antisymm
    · intro a ha
      have hLσ : Lmap (σ a) = 0 := by rw [hLmap_σ a]; exact ha
      obtain ⟨p, hp⟩ := hσ_range a
      have hcomp : ∀ r : Polynomial ℂ, Lmap (Polynomial.aeval (MvPolynomial.X i0) r) =
          r.comp (Polynomial.C (w i0) + Polynomial.C δ * Polynomial.X) := by
        intro r
        induction r using Polynomial.induction_on' with
        | add p1 p2 ih1 ih2 => rw [map_add, map_add, Polynomial.add_comp, ih1, ih2]
        | monomial k c =>
          rw [Polynomial.aeval_monomial, map_mul, map_pow, hLmap_X i0, Polynomial.monomial_comp]
          change Lmap (MvPolynomial.C c) * _ = _
          rw [hLmap_C]
      rw [hp, hcomp p] at hLσ
      have hp0 : p = 0 := by
        have h1 := congrArg (fun f : Polynomial ℂ => f.comp (Polynomial.C (-w i0 * δ⁻¹) + Polynomial.C δ⁻¹ * Polynomial.X)) hLσ
        rw [Polynomial.zero_comp, Polynomial.comp_assoc] at h1
        have hid : (Polynomial.C (w i0) + Polynomial.C δ * Polynomial.X).comp
            (Polynomial.C (-w i0 * δ⁻¹) + Polynomial.C δ⁻¹ * Polynomial.X) = Polynomial.X := by
          rw [Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
          rw [mul_add, ← mul_assoc, ← map_mul, ← map_mul]
          have h1' : δ * (-w i0 * δ⁻¹) = -w i0 := by
            rw [mul_comm (-w i0), ← mul_assoc, mul_inv_cancel₀ hδ_ne, one_mul]
          have h2' : δ * δ⁻¹ = 1 := mul_inv_cancel₀ hδ_ne
          rw [h1', h2', map_neg, map_one, one_mul, add_neg_cancel_left]
        rw [hid, Polynomial.comp_X] at h1
        exact h1
      have hσa : σ a = 0 := by rw [hp, hp0, map_zero]
      have hmem := hσ_sub a
      rwa [hσa, sub_zero] at hmem
    · rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩; exact hgen_mem j
  have hqp : q.IsPrime := hq_min.1.1
  have hIL_le_comap : I_L ≤ q.comap ψ.toRingHom := Ideal.map_le_iff_le_comap.mp hq_min.1.2
  have hq_height_le : q.height ≤ (d - 1 : ℕ) := by
    have hkrull := Ideal.height_le_spanRank_toENat_of_mem_minimalPrimes (I_L.map ψ.toRingHom) q hq_min
    have hmap_eq : I_L.map ψ.toRingHom = Ideal.span (Set.range (fun j => ψ (gen j))) := by
      rw [hI_L_eq_span, Ideal.map_span, ← Set.range_comp]; rfl
    have hsr : Submodule.spanRank (I_L.map ψ.toRingHom) ≤ (d - 1 : ℕ) := by
      rw [hmap_eq]
      calc Submodule.spanRank (Ideal.span (Set.range (fun j : {j : Fin d // j ≠ i0} => ψ (gen j))))
          ≤ Cardinal.mk (Set.range (fun j : {j : Fin d // j ≠ i0} => ψ (gen j))) :=
            Submodule.spanRank_span_le_card _
        _ ≤ Cardinal.mk {j : Fin d // j ≠ i0} := Cardinal.mk_range_le
        _ = (Fintype.card {j : Fin d // j ≠ i0} : Cardinal) := Cardinal.mk_fintype _
        _ = ((d - 1 : ℕ) : Cardinal) := by
            congr 1
            rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    have hto : Cardinal.toENat (Submodule.spanRank (I_L.map ψ.toRingHom)) ≤ (d - 1 : ℕ) := by
      calc Cardinal.toENat (Submodule.spanRank (I_L.map ψ.toRingHom))
          ≤ Cardinal.toENat ((d - 1 : ℕ) : Cardinal) := OrderHomClass.mono Cardinal.toENat hsr
        _ = (d - 1 : ℕ) := by simp
    exact le_trans hkrull hto
  refine le_antisymm ?_ hIL_le_comap
  by_contra hnot_le
  have hlt_top : I_L < q.comap ψ.toRingHom := lt_of_le_of_ne hIL_le_comap (fun h => hnot_le h.symm.le)
  have hcard_sub : Fintype.card {j : Fin d // j ≠ i0} = d - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  let eSub : Fin (d - 1) ≃ {j : Fin d // j ≠ i0} := (Fintype.equivFinOfCardEq hcard_sub).symm
  let τ : (k : ℕ) → MvPolynomial (Fin d) ℂ →ₐ[ℂ] MvPolynomial (Fin d) ℂ := fun k =>
    MvPolynomial.aeval (fun j : Fin d =>
      if hji : j = i0 then MvPolynomial.X i0
      else if (eSub.symm ⟨j, hji⟩).1 < k then linExpr j
      else MvPolynomial.X j)
  let Pchain : Fin (d + 1) → Ideal (MvPolynomial (Fin d) ℂ) := fun idx =>
    if idx.1 < d then RingHom.ker (τ idx.1).toRingHom
    else q.comap ψ.toRingHom
  have hPchain_prime : ∀ idx : Fin (d + 1), (Pchain idx).IsPrime := by
    intro idx; dsimp only [Pchain]; split_ifs
    · exact RingHom.ker_isPrime (τ idx.1).toRingHom
    · exact hqp.comap _
  have hτ_X : ∀ (k : ℕ) (j : Fin d), τ k (MvPolynomial.X j) =
      if hji : j = i0 then MvPolynomial.X i0
      else if (eSub.symm ⟨j, hji⟩).1 < k then linExpr j
      else MvPolynomial.X j := fun k j => MvPolynomial.aeval_X _ j
  have hτ_C : ∀ (k : ℕ) (c : ℂ), τ k (MvPolynomial.C c) = MvPolynomial.C c := fun k c => by
    rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes]
  have hτ_lin : ∀ (k : ℕ) (j : Fin d), τ k (linExpr j) = linExpr j := by
    intro k j
    dsimp only [linExpr]
    split_ifs with hji
    · rw [hτ_X, dif_pos rfl]
    · rw [map_add, map_mul, map_sub, hτ_C, hτ_C, hτ_C, hτ_X, dif_pos rfl]
  have hτ_comp : ∀ k1 k2 : ℕ, k1 ≤ k2 → ∀ a : MvPolynomial (Fin d) ℂ, τ k2 (τ k1 a) = τ k2 a := by
    intro k1 k2 hk a
    induction a using MvPolynomial.induction_on with
    | C c => rw [hτ_C, hτ_C]
    | add p1 p2 ih1 ih2 => rw [map_add, map_add, map_add, ih1, ih2]
    | mul_X p j ih =>
      rw [map_mul, map_mul, map_mul, ih]
      refine congrArg (τ k2 p * ·) ?_
      rw [hτ_X k1 j]
      split_ifs with hji hlt1
      · rw [hτ_X k2 i0, dif_pos rfl, hτ_X k2 j, dif_pos hji]
      · have hlt2 : (eSub.symm ⟨j, hji⟩).1 < k2 := lt_of_lt_of_le hlt1 hk
        rw [hτ_lin k2 j, hτ_X k2 j, dif_neg hji, if_pos hlt2]
      · rfl
  have hτ_top : τ (d - 1) = σ := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [hτ_X (d - 1) j, hσ_X j]
    by_cases hji : j = i0
    · rw [dif_pos hji]; dsimp only [linExpr]; rw [if_pos hji]
    · have hlt : (eSub.symm ⟨j, hji⟩).1 < d - 1 := (eSub.symm ⟨j, hji⟩).2
      rw [dif_neg hji, if_pos hlt]
  have hPchain_last_prev : Pchain ⟨d - 1, by omega⟩ = I_L := by
    dsimp only [Pchain]
    rw [if_pos (by omega), hτ_top]
    ext a
    change σ a = 0 ↔ Lmap a = 0
    constructor
    · intro h; rw [← hLmap_σ a, h, map_zero]
    · intro h
      have hmem : a ∈ Ideal.span (Set.range gen) := by rw [← hI_L_eq_span]; exact h
      have hker_σ : Ideal.span (Set.range gen) ≤ RingHom.ker σ.toRingHom := by
        rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        change σ (gen j) = 0
        dsimp only [gen]
        rw [map_sub, map_sub, map_mul, map_sub, hσ_X, hσ_X, hσ_C, hσ_C, hσ_C]
        dsimp only [linExpr]
        rw [if_neg j.2, if_pos rfl]
        ring
      exact hker_σ hmem
  have hPchain_mono : StrictMono Pchain := by
    have hstep : ∀ k : ℕ, (hk : k < d) → Pchain ⟨k, by omega⟩ < Pchain ⟨k + 1, by omega⟩ := by
      intro k hk
      by_cases hlast : k = d - 1
      · subst hlast
        have h1 : Pchain ⟨d - 1, by omega⟩ = I_L := hPchain_last_prev
        have h2 : Pchain ⟨d - 1 + 1, by omega⟩ = q.comap ψ.toRingHom := by
          dsimp only [Pchain]; rw [if_neg (by omega)]
        rw [h1, h2]
        exact hlt_top
      · have hk1 : k < d - 1 := by omega
        have hle : Pchain ⟨k, by omega⟩ ≤ Pchain ⟨k + 1, by omega⟩ := by
          dsimp only [Pchain]
          rw [if_pos hk, if_pos (by omega)]
          intro a ha
          change τ (k + 1) a = 0
          rw [← hτ_comp k (k + 1) (Nat.le_succ k) a, show τ k a = 0 from ha, map_zero]
        refine lt_of_le_of_ne hle (fun heq => ?_)
        let j0 : {j : Fin d // j ≠ i0} := eSub ⟨k, hk1⟩
        have hmem1 : gen j0 ∈ Pchain ⟨k + 1, by omega⟩ := by
          dsimp only [Pchain]
          rw [if_pos (by omega)]
          change τ (k + 1) (gen j0) = 0
          have he_eq : (eSub.symm j0).1 = k := by simp [j0]
          dsimp only [gen]
          rw [map_sub, map_sub, map_mul, map_sub, hτ_X, hτ_X, hτ_C, hτ_C, hτ_C,
            dif_neg j0.2, dif_pos rfl, he_eq, if_pos (Nat.lt_succ_self k)]
          dsimp only [linExpr]
          rw [if_neg j0.2]
          ring
        rw [← heq] at hmem1
        dsimp only [Pchain] at hmem1
        rw [if_pos hk] at hmem1
        have hfix : τ k (gen j0) = gen j0 := by
          have he_eq : (eSub.symm j0).1 = k := by simp [j0]
          dsimp only [gen]
          rw [map_sub, map_sub, map_mul, map_sub, hτ_X, hτ_X, hτ_C, hτ_C, hτ_C,
            dif_neg j0.2, dif_pos rfl, he_eq, if_neg (lt_irrefl k)]
        have hgen0 : gen j0 = 0 := by rw [← hfix]; exact hmem1
        let vtest : Fin d → ℂ := fun j => if j = j0.1 then w j + 1 else w j
        have hev := congrArg (MvPolynomial.eval vtest) hgen0
        simp [gen, vtest, Ne.symm j0.2] at hev
    intro i j hij
    have htrans : ∀ m : ℕ, (hm : i.1 + m + 1 ≤ d) →
        Pchain i < Pchain ⟨i.1 + m + 1, by omega⟩ := by
      intro m
      induction m with
      | zero => intro hm; exact hstep i.1 (by omega)
      | succ m ihm => intro hm; exact lt_trans (ihm (by omega)) (hstep (i.1 + m + 1) (by omega))
    have hdiff : j.1 = i.1 + (j.1 - i.1 - 1) + 1 := by omega
    have h := htrans (j.1 - i.1 - 1) (by omega)
    have hjeq : (⟨i.1 + (j.1 - i.1 - 1) + 1, by omega⟩ : Fin (d + 1)) = j := Fin.ext hdiff.symm
    rwa [hjeq] at h
  have hGD : ∀ m : ℕ, (hm : m ≤ d) →
      ∃ Q : Fin (m + 1) → Ideal B,
        (∀ t, (Q t).IsPrime) ∧
        StrictMono Q ∧
        (∀ t : Fin (m + 1), (Q t).comap ψ.toRingHom = Pchain ⟨d - m + t.1, by omega⟩) ∧
        Q (Fin.last m) = q := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun _ => q, fun _ => hqp,
        fun a b hab => by fin_cases a; fin_cases b; exact absurd hab (lt_irrefl _),
        fun t => by fin_cases t; dsimp only [Pchain]; rw [if_neg (by omega)], rfl⟩
    | succ m ihm =>
      intro hm
      obtain ⟨Q', hQ'p, hQ'm, hQ'ov, hQ'last⟩ := ihm (by omega)
      have hlt_p : Pchain ⟨d - (m + 1), by omega⟩ < Pchain ⟨d - m, by omega⟩ :=
        hPchain_mono (show (⟨d - (m + 1), by omega⟩ : Fin (d + 1)) < ⟨d - m, by omega⟩ by
          change d - (m + 1) < d - m; omega)
      have : (Pchain ⟨d - (m + 1), by omega⟩).IsPrime := hPchain_prime _
      have : (Q' 0).IsPrime := hQ'p 0
      have hlt_under : Pchain ⟨d - (m + 1), by omega⟩ < Ideal.under (MvPolynomial (Fin d) ℂ) (Q' 0) := by
        change Pchain ⟨d - (m + 1), by omega⟩ < (Q' 0).comap ψ.toRingHom
        rw [hQ'ov 0]; exact hlt_p
      obtain ⟨Q0, hQ0le, hQ0p, hQ0ov⟩ :=
        Algebra.HasGoingDown.exists_ideal_le_liesOver_of_lt (R := MvPolynomial (Fin d) ℂ) (S := B)
          (Q' 0) hlt_under
      have hQ0_comap : Q0.comap ψ.toRingHom = Pchain ⟨d - (m + 1), by omega⟩ := hQ0ov.over.symm
      have hQ0_lt : Q0 < Q' 0 := by
        refine lt_of_le_of_ne hQ0le (fun heq => hlt_p.ne ?_)
        rw [← hQ0_comap, heq, hQ'ov 0]
        congr 1
      let Q : Fin (m + 2) → Ideal B := Fin.cons Q0 Q'
      refine ⟨Q, ?_, ?_, ?_, ?_⟩
      · intro t; refine Fin.cases hQ0p (fun t' => hQ'p t') t
      · intro a b
        refine Fin.cases ?_ (fun a' => ?_) a
        · refine Fin.cases (fun hab => absurd hab (lt_irrefl _)) (fun b' _ => ?_) b
          simp only [Q, Fin.cons_zero, Fin.cons_succ]
          exact lt_of_lt_of_le hQ0_lt (hQ'm.monotone (Fin.zero_le b'))
        · refine Fin.cases (fun hab => absurd hab (not_lt.mpr (Fin.zero_le _))) (fun b' hab => ?_) b
          simp only [Q, Fin.cons_succ]
          exact hQ'm (Fin.succ_lt_succ_iff.mp hab)
      · intro t
        refine Fin.cases ?_ (fun t' => ?_) t
        · simp only [Q, Fin.cons_zero]; rw [hQ0_comap]; congr 1
        · simp only [Q, Fin.cons_succ]
          rw [hQ'ov t']
          congr 1; apply Fin.ext; change d - m + t'.1 = d - (m + 1) + (t'.1 + 1); omega
      · rw [show Fin.last (m + 1) = (Fin.last m).succ from rfl]
        simp only [Q, Fin.cons_succ]
        exact hQ'last
  obtain ⟨Q, hQp, hQm, _, hQlast⟩ := hGD d le_rfl
  have hQ_height : ∀ (k : ℕ) (hk : k ≤ d), (k : ℕ∞) ≤ (Q ⟨k, by omega⟩).height := by
    intro k
    induction k with
    | zero => intro _; exact zero_le
    | succ k ihk =>
      intro hk
      by_contra hlt
      have h1 : (Q ⟨k + 1, by omega⟩).height < ((k + 1 : ℕ) : ℕ∞) := not_le.mp hlt
      have hle_k : (Q ⟨k + 1, by omega⟩).height ≤ (k : ℕ∞) := by
        cases hq : (Q ⟨k + 1, by omega⟩).height with
        | top => rw [hq] at h1; exact absurd h1 (not_lt_of_ge le_top)
        | coe m =>
          rw [hq] at h1
          have hm : m < k + 1 := by exact_mod_cast h1
          exact_mod_cast (show m ≤ k by omega)
      have : (Q ⟨k + 1, by omega⟩).IsPrime := hQp _
      have hprev_lt : (Q ⟨k, by omega⟩).height < (k : ℕ∞) :=
        (Ideal.height_le_iff.mp hle_k) (Q ⟨k, by omega⟩) (hQp _)
          (hQm (show (⟨k, by omega⟩ : Fin (d + 1)) < ⟨k + 1, by omega⟩ by change k < k + 1; omega))
      exact not_lt_of_ge (ihk (by omega)) hprev_lt
  have hq_ge : (d : ℕ∞) ≤ q.height := by
    have h := hQ_height d le_rfl
    rwa [show (⟨d, by omega⟩ : Fin (d + 1)) = Fin.last d from rfl, hQlast] at h
  have : (d : ℕ∞) ≤ ((d - 1 : ℕ) : ℕ∞) := le_trans hq_ge hq_height_le
  have : d ≤ d - 1 := by exact_mod_cast this
  omega

private lemma connect_to_fiber {d : ℕ} (hd : 2 ≤ d) (B : Type) [CommRing B] [Algebra ℂ B] [IsDomain B]
    (hft : Algebra.FiniteType ℂ B) (ψ : MvPolynomial (Fin d) ℂ →ₐ[ℂ] B)
    (hψ_inj : Function.Injective ψ)
    (hψ_int : @Algebra.IsIntegral (MvPolynomial (Fin d) ℂ) B _ _ ψ.toRingHom.toAlgebra)
    (u0 : Fin d → ℂ) (x : B →ₐ[ℂ] ℂ) :
    ∃ y : B →ₐ[ℂ] ℂ, (∀ a : MvPolynomial (Fin d) ℂ, y (ψ a) = MvPolynomial.eval u0 a) ∧
      CurveConn x y := by
  classical
  let w : Fin d → ℂ := fun i => x (ψ (MvPolynomial.X i))
  have hxψ : ∀ a : MvPolynomial (Fin d) ℂ, x (ψ a) = MvPolynomial.eval w a := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C c => simp
    | add p q ihp ihq => simp [ihp, ihq]
    | mul_X p i ihp => simp [ihp, w]
  by_cases hwu : w = u0
  · refine ⟨x, fun a => by rw [hxψ a, hwu], curveConn_refl x⟩
  · have hex_i0 : ∃ i0 : Fin d, w i0 ≠ u0 i0 := by
      by_contra h; push Not at h; exact hwu (funext h)
    obtain ⟨i0, hi0⟩ := hex_i0
    let δ : ℂ := u0 i0 - w i0
    have hδ_ne : δ ≠ 0 := sub_ne_zero.mpr (Ne.symm hi0)
    let Lmap : MvPolynomial (Fin d) ℂ →ₐ[ℂ] Polynomial ℂ :=
      MvPolynomial.aeval (fun i => Polynomial.C (w i) + Polynomial.C (u0 i - w i) * Polynomial.X)
    have hLmap_X : ∀ j : Fin d, Lmap (MvPolynomial.X j) = Polynomial.C (w j) + Polynomial.C (u0 j - w j) * Polynomial.X :=
      fun j => MvPolynomial.aeval_X _ j
    have hLmap_C : ∀ c : ℂ, Lmap (MvPolynomial.C c) = Polynomial.C c := fun c => by
      rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes]; rfl
    have hLmap_surj : Function.Surjective Lmap := by
      intro p
      let t0 : MvPolynomial (Fin d) ℂ := MvPolynomial.C δ⁻¹ * (MvPolynomial.X i0 - MvPolynomial.C (w i0))
      have ht0 : Lmap t0 = Polynomial.X := by
        dsimp only [t0]
        rw [map_mul, map_sub, hLmap_C, hLmap_X, hLmap_C]
        rw [add_sub_cancel_left, ← mul_assoc, ← map_mul]
        change Polynomial.C (δ⁻¹ * δ) * Polynomial.X = Polynomial.X
        rw [inv_mul_cancel₀ hδ_ne, map_one, one_mul]
      refine ⟨Polynomial.aeval t0 p, ?_⟩
      induction p using Polynomial.induction_on' with
      | add p1 p2 ih1 ih2 => rw [map_add, map_add, ih1, ih2]
      | monomial k c =>
        rw [Polynomial.aeval_monomial, map_mul, map_pow, ht0]
        change Lmap (MvPolynomial.C c) * Polynomial.X ^ k = Polynomial.monomial k c
        rw [hLmap_C, Polynomial.C_mul_X_pow_eq_monomial]
    let I_L : Ideal (MvPolynomial (Fin d) ℂ) := RingHom.ker Lmap.toRingHom
    have hIL_le_x : I_L.map ψ.toRingHom ≤ RingHom.ker x.toRingHom := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      change x (ψ a) = 0
      rw [hxψ a]
      have hev0 : (Polynomial.evalRingHom 0).comp Lmap.toRingHom = MvPolynomial.eval w := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [Lmap]
        · intro i; simp [Lmap]
      have h0 : MvPolynomial.eval w a = (Polynomial.evalRingHom 0) (Lmap a) :=
        (RingHom.congr_fun hev0 a).symm
      rw [h0, show Lmap a = 0 from ha, map_zero]
    have : (RingHom.ker x.toRingHom).IsPrime := RingHom.ker_isPrime x.toRingHom
    obtain ⟨q, hq_min, hq_le_x⟩ := Ideal.exists_minimalPrimes_le hIL_le_x
    have : q.IsPrime := hq_min.1.1
    have hIL_le_comap : I_L ≤ q.comap ψ.toRingHom := Ideal.map_le_iff_le_comap.mp hq_min.1.2
    have hcomap_eq : q.comap ψ.toRingHom = I_L :=
      line_ideal_comap_eq hd B hft ψ hψ_inj hψ_int w u0 i0 hδ_ne q hq_min
    haveI : IsDomain (B ⧸ q) := Ideal.Quotient.isDomain q
    have hftC : Algebra.FiniteType ℂ (B ⧸ q) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ q) Ideal.Quotient.mk_surjective
    let eL : (MvPolynomial (Fin d) ℂ ⧸ I_L) ≃ₐ[ℂ] Polynomial ℂ := Ideal.quotientKerAlgEquivOfSurjective hLmap_surj
    let ψ_bar : (MvPolynomial (Fin d) ℂ ⧸ I_L) →ₐ[ℂ] (B ⧸ q) :=
      Ideal.Quotient.liftₐ I_L ((Ideal.Quotient.mkₐ ℂ q).comp ψ) (fun a ha => by
        change Ideal.Quotient.mk q (ψ a) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact hIL_le_comap ha)
    have hψ_bar_inj : Function.Injective ψ_bar := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      change Ideal.Quotient.mk q (ψ a) = 0 at hz
      rw [Ideal.Quotient.eq_zero_iff_mem] at hz
      have ha : a ∈ I_L := by rw [← hcomap_eq]; exact hz
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
    let ιPC : Polynomial ℂ →ₐ[ℂ] (B ⧸ q) := ψ_bar.comp eL.symm.toAlgHom
    have hιPC_inj : Function.Injective ιPC := hψ_bar_inj.comp eL.symm.injective
    letI : Algebra (Polynomial ℂ) (B ⧸ q) := ιPC.toRingHom.toAlgebra
    letI : Algebra (MvPolynomial (Fin d) ℂ) B := ψ.toRingHom.toAlgebra
    have hιPC_int : Algebra.IsIntegral (Polynomial ℂ) (B ⧸ q) := by
      haveI : Algebra.IsIntegral (MvPolynomial (Fin d) ℂ) B := hψ_int
      refine ⟨fun c => ?_⟩
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
      obtain ⟨p, hpm, hp0⟩ := Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin d) ℂ) b
      refine ⟨p.map Lmap.toRingHom, hpm.map Lmap.toRingHom, ?_⟩
      have hcomm : ιPC.toRingHom.comp Lmap.toRingHom = (Ideal.Quotient.mk q).comp ψ.toRingHom := by
        apply RingHom.ext; intro a
        change ψ_bar (eL.symm (Lmap a)) = Ideal.Quotient.mk q (ψ a)
        have h1 : eL.symm (Lmap a) = Ideal.Quotient.mk I_L a := by
          apply eL.injective; rw [eL.apply_symm_apply]; rfl
        rw [h1]; rfl
      change Polynomial.eval₂ ιPC.toRingHom (Ideal.Quotient.mk q b) (p.map Lmap.toRingHom) = 0
      have hp0' : Polynomial.eval₂ ψ.toRingHom b p = 0 := hp0
      rw [Polynomial.eval₂_map, hcomm, ← Polynomial.hom_eval₂, hp0', map_zero]
    have hdimC : ringKrullDim (B ⧸ q) = 1 := by
      rw [← ringKrullDim_eq_of_isIntegral_of_injective (R := Polynomial ℂ) (S := B ⧸ q) hιPC_inj,
        ringKrullDim_polynomial_complex]
    let f' : (B ⧸ q) →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ q x (fun b hb => hq_le_x hb)
    have hf'_comp : f'.comp (Ideal.Quotient.mkₐ ℂ q) = x := by ext b; rfl
    let M1 : Ideal (Polynomial ℂ) := RingHom.ker (Polynomial.evalRingHom (1 : ℂ))
    have hM1_max : M1.IsMaximal := by
      rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
      let e1 : (Polynomial ℂ ⧸ M1) ≃+* ℂ :=
        RingHom.quotientKerEquivOfSurjective (fun z => ⟨Polynomial.C z, by simp⟩)
      exact e1.toMulEquiv.isField (Field.toIsField ℂ)
    have : FaithfulSMul (Polynomial ℂ) (B ⧸ q) :=
      ⟨fun {p1 p2} h => hιPC_inj (by
        have h1 := h 1
        simp only [Algebra.smul_def, mul_one] at h1
        exact h1)⟩
    have hker_le : RingHom.ker (algebraMap (Polynomial ℂ) (B ⧸ q)) ≤ M1 := by
      intro p hp
      have hp0 : p = 0 := hιPC_inj (by change ιPC p = ιPC 0; rw [map_zero]; exact hp)
      rw [hp0]; exact M1.zero_mem
    obtain ⟨N, hNmax, hNcomap⟩ :=
      Ideal.exists_ideal_over_maximal_of_isIntegral (R := Polynomial ℂ) (S := B ⧸ q) M1 hker_le
    obtain ⟨g', hg'_ker⟩ := exists_algHom_of_isMaximal hftC N
    let y : B →ₐ[ℂ] ℂ := g'.comp (Ideal.Quotient.mkₐ ℂ q)
    refine ⟨y, ?_, (B ⧸ q), inferInstance, inferInstance, hftC, hasExactlyTwoIdempotents_of_isDomain, hdimC,
      Ideal.Quotient.mkₐ ℂ q, f', g', hf'_comp, rfl⟩
    have hy_X : ∀ i : Fin d, y (ψ (MvPolynomial.X i)) = u0 i := by
      intro i
      let p : Polynomial ℂ := Lmap (MvPolynomial.X i - MvPolynomial.C (u0 i))
      have hp_M1 : p ∈ M1 := by
        change Polynomial.eval 1 p = 0
        dsimp only [p]
        rw [map_sub, hLmap_X, hLmap_C]
        simp
      have hιp : ιPC p = Ideal.Quotient.mk q (ψ (MvPolynomial.X i - MvPolynomial.C (u0 i))) := by
        change ψ_bar (eL.symm (Lmap (MvPolynomial.X i - MvPolynomial.C (u0 i)))) = _
        have h1 : eL.symm (Lmap (MvPolynomial.X i - MvPolynomial.C (u0 i))) =
            Ideal.Quotient.mk I_L (MvPolynomial.X i - MvPolynomial.C (u0 i)) := by
          apply eL.injective; rw [eL.apply_symm_apply]; rfl
        rw [h1]; rfl
      have hmemN : ιPC p ∈ N := by
        change p ∈ N.comap (algebraMap (Polynomial ℂ) (B ⧸ q))
        rw [hNcomap]; exact hp_M1
      rw [← hg'_ker] at hmemN
      have hg'0 : g' (ιPC p) = 0 := hmemN
      rw [hιp] at hg'0
      change y (ψ (MvPolynomial.X i - MvPolynomial.C (u0 i))) = 0 at hg'0
      rw [map_sub, map_sub, MvPolynomial.C_eq_algebraMap, AlgHom.commutes, AlgHom.commutes,
        sub_eq_zero] at hg'0
      exact hg'0
    intro a
    induction a using MvPolynomial.induction_on with
    | C c => simp
    | add p1 p2 ih1 ih2 => simp [ih1, ih2]
    | mul_X p i ihp => simp [ihp, hy_X i]

private lemma monic_factor_irred_list :
    ∀ (n : ℕ) (F : Polynomial (Polynomial ℂ)), F.Monic → F.natDegree = n →
      ∃ L : List (Polynomial (Polynomial ℂ)),
        (∀ H ∈ L, H.Monic ∧ Irreducible H ∧ 1 ≤ H.natDegree) ∧ F = L.prod := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro F hFm hFd
    by_cases hn0 : n = 0
    · subst hn0
      exact ⟨[], fun _ h => absurd h List.not_mem_nil, Polynomial.eq_one_of_monic_natDegree_zero hFm hFd⟩
    · by_cases hred : ∃ A B : Polynomial (Polynomial ℂ),
          A.Monic ∧ B.Monic ∧ 1 ≤ A.natDegree ∧ 1 ≤ B.natDegree ∧ F = A * B
      · rcases hred with ⟨A, B, hAm, hBm, hAd1, hBd1, hFAB⟩
        have hsum : A.natDegree + B.natDegree = n := by
          rw [← hAm.natDegree_mul hBm, ← hFAB, hFd]
        obtain ⟨LA, hLA, hLA_prod⟩ := ih A.natDegree (by omega) A hAm rfl
        obtain ⟨LB, hLB, hLB_prod⟩ := ih B.natDegree (by omega) B hBm rfl
        refine ⟨LA ++ LB, fun H hH => ?_, by rw [List.prod_append, ← hLA_prod, ← hLB_prod, hFAB]⟩
        rcases List.mem_append.mp hH with hA | hB
        · exact hLA H hA
        · exact hLB H hB
      · refine ⟨[F], fun H hH => ?_, by simp⟩
        rw [List.mem_singleton.mp hH]
        refine ⟨hFm, ?_, by omega⟩
        refine ⟨?_, ?_⟩
        · intro hu
          have h0 : F.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
          omega
        · intro A B hAB
          have hlc : A.leadingCoeff * B.leadingCoeff = 1 := by
            rw [← Polynomial.leadingCoeff_mul, ← hAB, hFm.leadingCoeff]
          have hAu : IsUnit A.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨B.leadingCoeff, hlc⟩
          obtain ⟨uA, huA⟩ := hAu
          let u : Polynomial ℂ := (uA⁻¹ : (Polynomial ℂ)ˣ)
          have hu_mul : u * A.leadingCoeff = 1 := by rw [← huA]; exact Units.inv_mul uA
          have hmul_u : A.leadingCoeff * u = 1 := by rw [← huA]; exact Units.mul_inv uA
          have hu_ne : u ≠ 0 := Units.ne_zero uA⁻¹
          have hAlead_ne : A.leadingCoeff ≠ 0 := huA ▸ Units.ne_zero uA
          let A' : Polynomial (Polynomial ℂ) := Polynomial.C u * A
          let B' : Polynomial (Polynomial ℂ) := Polynomial.C (A.leadingCoeff) * B
          have hA_ne : A ≠ 0 := by intro h0; rw [h0, zero_mul] at hAB; exact hFm.ne_zero hAB
          have hB_ne : B ≠ 0 := by intro h0; rw [h0, mul_zero] at hAB; exact hFm.ne_zero hAB
          have hA'_deg : A'.natDegree = A.natDegree := Polynomial.natDegree_C_mul hu_ne
          have hB'_deg : B'.natDegree = B.natDegree := Polynomial.natDegree_C_mul hAlead_ne
          have hA'_monic : A'.Monic := by
            rw [Polynomial.Monic, Polynomial.leadingCoeff, hA'_deg]
            dsimp only [A']
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_natDegree, hu_mul]
          have hB'_monic : B'.Monic := by
            rw [Polynomial.Monic, Polynomial.leadingCoeff, hB'_deg]
            dsimp only [B']
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_natDegree, hlc]
          have hAB' : F = A' * B' := by
            dsimp only [A', B']
            calc F = A * B := hAB
              _ = (Polynomial.C u * Polynomial.C A.leadingCoeff) * (A * B) := by
                  rw [← map_mul, hu_mul, map_one, one_mul]
              _ = (Polynomial.C u * A) * (Polynomial.C A.leadingCoeff * B) := by ring
          by_cases hAd0 : A'.natDegree = 0
          · left
            have hA'1 : A' = 1 := Polynomial.eq_one_of_monic_natDegree_zero hA'_monic hAd0
            have hAeq : A = Polynomial.C A.leadingCoeff := by
              calc A = Polynomial.C A.leadingCoeff * A' := by
                    dsimp only [A']; rw [← mul_assoc, ← map_mul, hmul_u, map_one, one_mul]
                _ = Polynomial.C A.leadingCoeff := by rw [hA'1, mul_one]
            rw [hAeq]; exact (huA ▸ Units.isUnit uA).map Polynomial.C
          · by_cases hBd0 : B'.natDegree = 0
            · right
              have hB'1 : B' = 1 := Polynomial.eq_one_of_monic_natDegree_zero hB'_monic hBd0
              have hBeq : B = Polynomial.C u := by
                calc B = Polynomial.C u * B' := by
                      dsimp only [B']; rw [← mul_assoc, ← map_mul, hu_mul, map_one, one_mul]
                  _ = Polynomial.C u := by rw [hB'1, mul_one]
              rw [hBeq]; exact (Units.isUnit uA⁻¹).map Polynomial.C
            · exfalso
              exact hred ⟨A', B', hA'_monic, hB'_monic, by omega, by omega, hAB'⟩

private lemma poly_complex_eq_prod_roots_of_monic_coprime {P0 : Polynomial ℂ} (hP0 : P0.Monic)
    (hcop : IsCoprime P0 P0.derivative) :
    P0 = ∏ β ∈ P0.roots.toFinset, (Polynomial.X - Polynomial.C β) ∧
      P0.roots.toFinset.card = P0.natDegree := by
  have hprod_ms : ∀ (n : ℕ) (p : Polynomial ℂ), p.Monic → p.natDegree = n →
      p = (p.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro p hpm hpd
      by_cases hn0 : n = 0
      · subst hn0
        have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hpm hpd
        rw [hp1, Polynomial.roots_one]; simp
      · have hdeg_ne : p.degree ≠ 0 := by
          rw [Polynomial.degree_eq_natDegree hpm.ne_zero, hpd]
          exact_mod_cast hn0
        obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hdeg_ne
        obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
        have hlin : (Polynomial.X - Polynomial.C r).Monic := Polynomial.monic_X_sub_C r
        have hqm : q.Monic := by
          have hlc := congrArg Polynomial.leadingCoeff hq
          rw [hpm.leadingCoeff, Polynomial.leadingCoeff_mul, hlin.leadingCoeff, one_mul] at hlc
          exact hlc.symm
        have hqd : q.natDegree < n := by
          have hnd := congrArg Polynomial.natDegree hq
          rw [hpd, hlin.natDegree_mul hqm, Polynomial.natDegree_X_sub_C] at hnd
          omega
        have hq_eq := ih q.natDegree hqd q hqm rfl
        have hroots_eq : p.roots = r ::ₘ q.roots := by
          rw [hq, Polynomial.roots_mul (mul_ne_zero hlin.ne_zero hqm.ne_zero),
            Polynomial.roots_X_sub_C, Multiset.singleton_add]
        rw [hroots_eq, Multiset.map_cons, Multiset.prod_cons, ← hq_eq, hq]
  have hP0_eq := hprod_ms P0.natDegree P0 hP0 rfl
  have hnodup : P0.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro r
    by_contra hgt
    have hge2 : 2 ≤ P0.roots.count r := by omega
    have hr1 : r ∈ P0.roots := Multiset.count_pos.mp (by omega)
    let s1 := P0.roots.erase r
    have hs1 : P0.roots = r ::ₘ s1 := (Multiset.cons_erase hr1).symm
    have hr2 : r ∈ s1 := by
      rw [← Multiset.count_pos]
      have hc := congrArg (Multiset.count r) hs1
      rw [Multiset.count_cons_self] at hc
      omega
    let s2 := s1.erase r
    have hs2 : s1 = r ::ₘ s2 := (Multiset.cons_erase hr2).symm
    have hdvd2 : (Polynomial.X - Polynomial.C r) ^ 2 ∣ P0 := by
      refine ⟨(s2.map (fun t => Polynomial.X - Polynomial.C t)).prod, ?_⟩
      rw [hP0_eq, hs1, hs2, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons,
        Multiset.prod_cons, sq, mul_assoc]
    rcases hdvd2 with ⟨q, hq⟩
    rcases hcop with ⟨u, v, huv⟩
    have hderiv : P0.derivative = (Polynomial.X - Polynomial.C r) * (2 * q + (Polynomial.X - Polynomial.C r) * q.derivative) := by
      rw [hq, Polynomial.derivative_mul, Polynomial.derivative_pow]
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one, map_ofNat]
      ring
    have hev := congrArg (Polynomial.eval r) huv
    rw [hderiv, hq] at hev
    simp at hev
  have hto : P0.roots.toFinset.val = P0.roots := by
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self]
    exact hnodup
  have heq : P0 = ∏ β ∈ P0.roots.toFinset, (Polynomial.X - Polynomial.C β) := by
    rw [Finset.prod_eq_multiset_prod, hto]; exact hP0_eq
  refine ⟨heq, ?_⟩
  have hnd := congrArg Polynomial.natDegree heq
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun β _ => Polynomial.monic_X_sub_C β)] at hnd
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one] at hnd
  exact hnd.symm

private lemma curveConn_from_integral_domain_away {d : ℕ} (B RH : Type)
    [CommRing B] [Algebra ℂ B] [IsDomain B]
    [CommRing RH] [Algebra ℂ RH] [IsDomain RH]
    [Algebra (Polynomial ℂ) RH] [Algebra.IsIntegral (Polynomial ℂ) RH]
    (hft_RH : Algebra.FiniteType ℂ RH)
    (hι_inj : Function.Injective (algebraMap (Polynomial ℂ) RH))
    (hι_C : ∀ z : ℂ, algebraMap (Polynomial ℂ) RH (Polynomial.C z) = algebraMap ℂ RH z)
    (ψ' : MvPolynomial (Fin d) ℂ →ₐ[ℂ] B) (α : B)
    (c' : MvPolynomial (Fin d) ℂ)
    (qB : B → Polynomial (MvPolynomial (Fin d) ℂ))
    (hqB : ∀ b : B, ψ' c' * b = Polynomial.eval₂ ψ'.toRingHom α (qB b))
    (hc'0 : MvPolynomial.eval 0 c' ≠ 0)
    (lineMap : MvPolynomial (Fin d) ℂ →ₐ[ℂ] Polynomial ℂ)
    (hev0_line : (Polynomial.evalRingHom (0 : ℂ)).comp lineMap.toRingHom = MvPolynomial.eval 0)
    (mkRH : Polynomial (Polynomial ℂ) → RH)
    (hmkRH_one : mkRH 1 = 1)
    (hmkRH_zero : mkRH 0 = 0)
    (hmkRH_add : ∀ x y, mkRH (x + y) = mkRH x + mkRH y)
    (hmkRH_mul : ∀ x y, mkRH (x * y) = mkRH x * mkRH y)
    (hmkRH_C : ∀ p : Polynomial ℂ, mkRH (Polynomial.C p) = algebraMap (Polynomial ℂ) RH p)
    (hq_kill : ∀ q : Polynomial (MvPolynomial (Fin d) ℂ), Polynomial.eval₂ ψ'.toRingHom α q = 0 →
      mkRH (q.map lineMap.toRingHom) = 0)
    (β1 β2 : ℂ) (p1 p2 : B →ₐ[ℂ] ℂ)
    (evR1 evR2 : RH →ₐ[ℂ] ℂ)
    (hev1_mk : ∀ F : Polynomial (Polynomial ℂ), evR1 (mkRH F) = (F.map (Polynomial.evalRingHom 0)).eval β1)
    (hev2_mk : ∀ F : Polynomial (Polynomial ℂ), evR2 (mkRH F) = (F.map (Polynomial.evalRingHom 0)).eval β2)
    (hp1 : ∀ b : B, p1 b = (MvPolynomial.eval 0 c')⁻¹ * ((qB b).map (MvPolynomial.eval 0)).eval β1)
    (hp2 : ∀ b : B, p2 b = (MvPolynomial.eval 0 c')⁻¹ * ((qB b).map (MvPolynomial.eval 0)).eval β2) :
    CurveConn p1 p2 := by
  classical
  let cv : Polynomial ℂ := lineMap c'
  have hcv0 : cv.eval 0 ≠ 0 := by
    have : cv.eval 0 = MvPolynomial.eval 0 c' := RingHom.congr_fun hev0_line c'
    rw [this]; exact hc'0
  have hcv_ne : cv ≠ 0 := fun h0 => hcv0 (by rw [h0, Polynomial.eval_zero])
  let cvH : RH := algebraMap (Polynomial ℂ) RH cv
  have hcvH_ne : cvH ≠ 0 := fun h0 => hcv_ne (hι_inj (by simpa [cvH] using h0))
  have hsub_nzd : Submonoid.powers cvH ≤ nonZeroDivisors RH := by
    rintro _ ⟨m, rfl⟩
    dsimp only
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero m hcvH_ne)
  have hinj_loc : Function.Injective (algebraMap RH (Localization.Away cvH)) :=
    IsLocalization.injective (Localization.Away cvH) hsub_nzd
  have hdom_loc : IsDomain (Localization.Away cvH) := by
    have : Nontrivial (Localization.Away cvH) :=
      ⟨⟨0, 1, fun h => zero_ne_one (hinj_loc (by simpa using h))⟩⟩
    have : NoZeroDivisors (Localization.Away cvH) := by
      refine ⟨fun {z1 z2} hz => ?_⟩
      obtain ⟨⟨r1, ⟨_, ⟨m1, rfl⟩⟩⟩, h1⟩ := IsLocalization.surj (Submonoid.powers cvH) z1
      obtain ⟨⟨r2, ⟨_, ⟨m2, rfl⟩⟩⟩, h2⟩ := IsLocalization.surj (Submonoid.powers cvH) z2
      dsimp only at h1 h2
      have hprod : algebraMap RH (Localization.Away cvH) (r1 * r2) = 0 := by
        rw [map_mul, ← h1, ← h2]
        calc z1 * algebraMap RH (Localization.Away cvH) (cvH ^ m1) *
              (z2 * algebraMap RH (Localization.Away cvH) (cvH ^ m2))
            = (z1 * z2) * (algebraMap RH (Localization.Away cvH) (cvH ^ m1) *
                algebraMap RH (Localization.Away cvH) (cvH ^ m2)) := by ring
          _ = 0 := by rw [hz, zero_mul]
      have hr12 : r1 * r2 = 0 := hinj_loc (by simpa using hprod)
      rcases mul_eq_zero.mp hr12 with rfl | rfl
      · left
        rw [map_zero] at h1
        calc z1 = z1 * (algebraMap RH (Localization.Away cvH) cvH * IsLocalization.Away.invSelf cvH) ^ m1 := by
              rw [IsLocalization.Away.mul_invSelf cvH, one_pow, mul_one]
          _ = (z1 * algebraMap RH (Localization.Away cvH) (cvH ^ m1)) * (IsLocalization.Away.invSelf cvH) ^ m1 := by
              rw [mul_pow, map_pow]; ring
          _ = 0 := by rw [h1, zero_mul]
      · right
        rw [map_zero] at h2
        calc z2 = z2 * (algebraMap RH (Localization.Away cvH) cvH * IsLocalization.Away.invSelf cvH) ^ m2 := by
              rw [IsLocalization.Away.mul_invSelf cvH, one_pow, mul_one]
          _ = (z2 * algebraMap RH (Localization.Away cvH) (cvH ^ m2)) * (IsLocalization.Away.invSelf cvH) ^ m2 := by
              rw [mul_pow, map_pow]; ring
          _ = 0 := by rw [h2, zero_mul]
    exact NoZeroDivisors.to_isDomain _
  have hft_D : Algebra.FiniteType ℂ (Localization.Away cvH) := by
    have hft_RD : Algebra.FiniteType RH (Localization.Away cvH) := by
      refine ⟨⟨{IsLocalization.Away.invSelf cvH}, ?_⟩⟩
      rw [eq_top_iff]
      intro z _
      obtain ⟨⟨r, ⟨_, ⟨m, rfl⟩⟩⟩, hz⟩ := IsLocalization.surj (Submonoid.powers cvH) z
      dsimp only at hz
      have hz_eq : z = algebraMap RH (Localization.Away cvH) r * (IsLocalization.Away.invSelf cvH) ^ m := by
        calc z = z * (algebraMap RH (Localization.Away cvH) cvH * IsLocalization.Away.invSelf cvH) ^ m := by
                rw [IsLocalization.Away.mul_invSelf cvH, one_pow, mul_one]
          _ = (z * algebraMap RH (Localization.Away cvH) (cvH ^ m)) * (IsLocalization.Away.invSelf cvH) ^ m := by
                rw [mul_pow, map_pow]; ring
          _ = algebraMap RH (Localization.Away cvH) r * (IsLocalization.Away.invSelf cvH) ^ m := by rw [hz]
      rw [hz_eq]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ r)
        (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) m)
    exact Algebra.FiniteType.trans hft_RH hft_RD
  let φ_base : Polynomial ℂ →+* Localization.Away cvH :=
    (algebraMap RH (Localization.Away cvH)).comp (algebraMap (Polynomial ℂ) RH)
  have hι_cv_unit : IsUnit (φ_base cv) :=
    isUnit_iff_exists_inv.mpr ⟨IsLocalization.Away.invSelf cvH, IsLocalization.Away.mul_invSelf cvH⟩
  let ιLD : Localization.Away cv →+* Localization.Away cvH :=
    IsLocalization.Away.lift (x := cv) hι_cv_unit
  have hιLD_inj : Function.Injective ιLD := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨p, ⟨_, ⟨m, rfl⟩⟩⟩, hzp⟩ := IsLocalization.surj (Submonoid.powers cv) z
    dsimp only at hzp
    have h1 : ιLD (algebraMap (Polynomial ℂ) (Localization.Away cv) p) = 0 := by
      rw [← hzp, map_mul, hz, zero_mul]
    rw [IsLocalization.Away.lift_eq] at h1
    have hp_R : algebraMap (Polynomial ℂ) RH p = 0 := hinj_loc (by simpa [φ_base] using h1)
    have hp0 : p = 0 := hι_inj (by simpa using hp_R)
    rw [hp0, map_zero] at hzp
    calc z = z * (algebraMap (Polynomial ℂ) (Localization.Away cv) cv * IsLocalization.Away.invSelf cv) ^ m := by
          rw [IsLocalization.Away.mul_invSelf cv, one_pow, mul_one]
      _ = (z * algebraMap (Polynomial ℂ) (Localization.Away cv) (cv ^ m)) * (IsLocalization.Away.invSelf cv) ^ m := by
          rw [mul_pow, map_pow]; ring
      _ = 0 := by rw [hzp, zero_mul]
  let _ : Algebra (Localization.Away cv) (Localization.Away cvH) := ιLD.toAlgebra
  have _ : Algebra.IsIntegral (Localization.Away cv) (Localization.Away cvH) := by
    refine ⟨fun z => ?_⟩
    obtain ⟨⟨r, ⟨_, ⟨m, rfl⟩⟩⟩, hz⟩ := IsLocalization.surj (Submonoid.powers cvH) z
    dsimp only at hz
    have hinv : algebraMap RH (Localization.Away cvH) cvH * IsLocalization.Away.invSelf cvH = 1 :=
      IsLocalization.Away.mul_invSelf cvH
    have hz_eq : z = algebraMap RH (Localization.Away cvH) r * (ιLD (IsLocalization.Away.invSelf cv)) ^ m := by
      have hinv_eq : ιLD (IsLocalization.Away.invSelf cv) = IsLocalization.Away.invSelf cvH := by
        have h1 : algebraMap RH (Localization.Away cvH) cvH * ιLD (IsLocalization.Away.invSelf cv) = 1 := by
          have h2 := congrArg ιLD (IsLocalization.Away.mul_invSelf cv)
          rw [map_mul, map_one, IsLocalization.Away.lift_eq] at h2
          exact h2
        calc ιLD (IsLocalization.Away.invSelf cv)
            = IsLocalization.Away.invSelf cvH *
                (algebraMap RH (Localization.Away cvH) cvH * ιLD (IsLocalization.Away.invSelf cv)) := by
              rw [← mul_assoc, mul_comm (IsLocalization.Away.invSelf cvH), hinv, one_mul]
          _ = IsLocalization.Away.invSelf cvH := by rw [h1, mul_one]
      rw [hinv_eq]
      calc z = z * (algebraMap RH (Localization.Away cvH) cvH * IsLocalization.Away.invSelf cvH) ^ m := by
              rw [hinv, one_pow, mul_one]
        _ = (z * algebraMap RH (Localization.Away cvH) (cvH ^ m)) * (IsLocalization.Away.invSelf cvH) ^ m := by
              rw [mul_pow, map_pow]; ring
        _ = algebraMap RH (Localization.Away cvH) r * (IsLocalization.Away.invSelf cvH) ^ m := by rw [hz]
    rw [hz_eq]
    have hr_int : IsIntegral (Localization.Away cv) (algebraMap RH (Localization.Away cvH) r) := by
      obtain ⟨p, hpm, hp0⟩ := Algebra.IsIntegral.isIntegral (R := Polynomial ℂ) r
      refine ⟨p.map (algebraMap (Polynomial ℂ) (Localization.Away cv)), hpm.map _, ?_⟩
      change Polynomial.eval₂ ιLD (algebraMap RH (Localization.Away cvH) r)
        (p.map (algebraMap (Polynomial ℂ) (Localization.Away cv))) = 0
      rw [Polynomial.eval₂_map]
      have hcomm : ιLD.comp (algebraMap (Polynomial ℂ) (Localization.Away cv)) = φ_base := by
        apply RingHom.ext; intro a; rw [RingHom.comp_apply, IsLocalization.Away.lift_eq]
      rw [hcomm, ← Polynomial.hom_eval₂, hp0, map_zero]
    exact hr_int.mul (isIntegral_algebraMap.pow m)
  have hdimD : ringKrullDim (Localization.Away cvH) = 1 := by
    rw [← ringKrullDim_eq_of_isIntegral_of_injective (R := Localization.Away cv) (S := Localization.Away cvH) hιLD_inj,
      ringKrullDim_localization_away_polynomial hcv0]
  let mkRH_hom : Polynomial (Polynomial ℂ) →+* RH :=
    { toFun := mkRH
      map_one' := hmkRH_one
      map_mul' := hmkRH_mul
      map_zero' := hmkRH_zero
      map_add' := hmkRH_add }
  let mkD_rh : Polynomial (Polynomial ℂ) →+* Localization.Away cvH :=
    (algebraMap RH (Localization.Away cvH)).comp mkRH_hom
  let mkD : Polynomial (MvPolynomial (Fin d) ℂ) → Localization.Away cvH := fun q =>
    mkD_rh (q.map lineMap.toRingHom)
  have hmkD_eq : ∀ (b : B) (q : Polynomial (MvPolynomial (Fin d) ℂ)), ψ' c' * b = Polynomial.eval₂ ψ'.toRingHom α q →
      mkD (qB b) = mkD q := by
    intro b q hq
    have hdiff : Polynomial.eval₂ ψ'.toRingHom α (qB b - q) = 0 := by
      rw [Polynomial.eval₂_sub, ← hqB b, ← hq, sub_self]
    have h0 := hq_kill (qB b - q) hdiff
    have h1 : mkD_rh ((qB b - q).map lineMap.toRingHom) = 0 := by
      change algebraMap RH (Localization.Away cvH) (mkRH ((qB b - q).map lineMap.toRingHom)) = 0
      rw [h0, map_zero]
    rw [Polynomial.map_sub, map_sub, sub_eq_zero] at h1
    exact h1
  have hinvD : algebraMap RH (Localization.Away cvH) cvH * IsLocalization.Away.invSelf cvH = 1 :=
    IsLocalization.Away.mul_invSelf cvH
  have hmkD_C : ∀ a : MvPolynomial (Fin d) ℂ, mkD (Polynomial.C a) = φ_base (lineMap a) := fun a => by
    dsimp only [mkD, mkD_rh, φ_base]
    rw [Polynomial.map_C]
    exact congrArg (algebraMap RH (Localization.Away cvH)) (hmkRH_C (lineMap a))
  let φH_fun : B → Localization.Away cvH := fun b => IsLocalization.Away.invSelf cvH * mkD (qB b)
  have hφH_psi : ∀ a : MvPolynomial (Fin d) ℂ, φH_fun (ψ' a) = φ_base (lineMap a) := by
    intro a
    dsimp only [φH_fun]
    have hrel : ψ' c' * ψ' a = Polynomial.eval₂ ψ'.toRingHom α (Polynomial.C (c' * a)) := by
      rw [Polynomial.eval₂_C, map_mul]; rfl
    rw [hmkD_eq (ψ' a) (Polynomial.C (c' * a)) hrel, hmkD_C, map_mul, map_mul,
      ← mul_assoc, mul_comm (IsLocalization.Away.invSelf cvH)]
    change (algebraMap RH (Localization.Away cvH) cvH * IsLocalization.Away.invSelf cvH) * φ_base (lineMap a) = _
    rw [hinvD, one_mul]
  let φH : B →ₐ[ℂ] Localization.Away cvH :=
    { toFun := φH_fun
      map_one' := by
        have : (1 : B) = ψ' 1 := (map_one ψ').symm
        rw [this, hφH_psi 1, map_one, map_one]
      map_mul' := by
        intro b1 b2
        dsimp only [φH_fun]
        have hrel : Polynomial.eval₂ ψ'.toRingHom α (Polynomial.C c' * qB (b1 * b2) - qB b1 * qB b2) = 0 := by
          rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, ← hqB (b1 * b2),
            Polynomial.eval₂_mul, ← hqB b1, ← hqB b2]
          change ψ' c' * (ψ' c' * (b1 * b2)) - (ψ' c' * b1) * (ψ' c' * b2) = 0
          ring
        have h0 := hq_kill _ hrel
        have hD0 : algebraMap RH (Localization.Away cvH) cvH * mkD (qB (b1 * b2)) = mkD (qB b1) * mkD (qB b2) := by
          have h1 : mkD_rh ((Polynomial.C c' * qB (b1 * b2) - qB b1 * qB b2).map lineMap.toRingHom) = 0 := by
            change algebraMap RH (Localization.Away cvH)
              (mkRH ((Polynomial.C c' * qB (b1 * b2) - qB b1 * qB b2).map lineMap.toRingHom)) = 0
            rw [h0, map_zero]
          rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul,
            map_sub, map_mul, map_mul, sub_eq_zero] at h1
          have hCcv : mkD_rh (Polynomial.C (lineMap.toRingHom c')) = algebraMap RH (Localization.Away cvH) cvH := by
            change algebraMap RH (Localization.Away cvH) (mkRH (Polynomial.C cv)) = _
            rw [hmkRH_C cv]
          rw [hCcv] at h1
          exact h1
        calc IsLocalization.Away.invSelf cvH * mkD (qB (b1 * b2))
            = IsLocalization.Away.invSelf cvH * IsLocalization.Away.invSelf cvH *
                (algebraMap RH (Localization.Away cvH) cvH * mkD (qB (b1 * b2))) := by
              rw [← mul_assoc, mul_assoc (IsLocalization.Away.invSelf cvH),
                mul_comm (IsLocalization.Away.invSelf cvH) (algebraMap RH (Localization.Away cvH) cvH), hinvD, mul_one]
          _ = IsLocalization.Away.invSelf cvH * IsLocalization.Away.invSelf cvH *
                (mkD (qB b1) * mkD (qB b2)) := by rw [hD0]
          _ = _ := by ring
      map_zero' := by
        have : (0 : B) = ψ' 0 := (map_zero ψ').symm
        rw [this, hφH_psi 0, map_zero, map_zero]
      map_add' := by
        intro b1 b2
        dsimp only [φH_fun]
        have hrel : ψ' c' * (b1 + b2) = Polynomial.eval₂ ψ'.toRingHom α (qB b1 + qB b2) := by
          rw [mul_add, hqB b1, hqB b2, Polynomial.eval₂_add]
        rw [hmkD_eq (b1 + b2) (qB b1 + qB b2) hrel]
        dsimp only [mkD]
        rw [Polynomial.map_add, map_add, mul_add]
      commutes' := fun z => by
        have : algebraMap ℂ B z = ψ' (MvPolynomial.C z) := by
          rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes]
        rw [this, hφH_psi (MvPolynomial.C z)]
        change algebraMap RH (Localization.Away cvH) (algebraMap (Polynomial ℂ) RH (lineMap (algebraMap ℂ (MvPolynomial (Fin d) ℂ) z))) =
          algebraMap ℂ (Localization.Away cvH) z
        rw [AlgHom.commutes]
        change algebraMap RH (Localization.Away cvH) (algebraMap (Polynomial ℂ) RH (Polynomial.C z)) = _
        rw [hι_C z]
        rfl }
  have hevD_mk : ∀ (β : ℂ) (p : B →ₐ[ℂ] ℂ) (evR : RH →ₐ[ℂ] ℂ),
      (∀ F : Polynomial (Polynomial ℂ), evR (mkRH F) = (F.map (Polynomial.evalRingHom 0)).eval β) →
      (∀ b : B, p b = (MvPolynomial.eval 0 c')⁻¹ * ((qB b).map (MvPolynomial.eval 0)).eval β) →
      ∃ evD : Localization.Away cvH →ₐ[ℂ] ℂ, evD.comp φH = p := by
    intro β p evR hev_mk hp
    have hevR_cv : evR cvH = MvPolynomial.eval 0 c' := by
      have : cvH = mkRH (Polynomial.C cv) := (hmkRH_C cv).symm
      rw [this, hev_mk, Polynomial.map_C, Polynomial.eval_C]
      exact RingHom.congr_fun hev0_line c'
    have hunit_ev : IsUnit (evR.toRingHom cvH) := by
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hevR_cv]
      exact isUnit_iff_ne_zero.mpr hc'0
    let evD_rh : Localization.Away cvH →+* ℂ := IsLocalization.Away.lift (x := cvH) hunit_ev
    let evD : Localization.Away cvH →ₐ[ℂ] ℂ :=
      { toRingHom := evD_rh
        commutes' := fun z => by
          change evD_rh (algebraMap RH (Localization.Away cvH) (algebraMap ℂ RH z)) = z
          rw [IsLocalization.Away.lift_eq]
          exact evR.commutes z }
    refine ⟨evD, ?_⟩
    ext b
    change evD_rh (IsLocalization.Away.invSelf cvH * mkD (qB b)) = p b
    rw [map_mul]
    have hinv_val : evD_rh (IsLocalization.Away.invSelf cvH) = (MvPolynomial.eval 0 c')⁻¹ := by
      have h1 := congrArg evD_rh hinvD
      rw [map_mul, map_one, IsLocalization.Away.lift_eq] at h1
      have h2 : MvPolynomial.eval 0 c' * evD_rh (IsLocalization.Away.invSelf cvH) = 1 := by
        simpa [hevR_cv] using h1
      exact mul_left_cancel₀ hc'0 (by rw [h2, mul_inv_cancel₀ hc'0])
    have hmk_val : evD_rh (mkD (qB b)) = ((qB b).map (MvPolynomial.eval 0)).eval β := by
      change evD_rh (algebraMap RH (Localization.Away cvH) (mkRH ((qB b).map lineMap.toRingHom))) = _
      rw [IsLocalization.Away.lift_eq]
      change evR (mkRH ((qB b).map lineMap.toRingHom)) = _
      rw [hev_mk, Polynomial.map_map, hev0_line]
    rw [hinv_val, hmk_val, hp b]
  obtain ⟨ev1, hev1⟩ := hevD_mk β1 p1 evR1 hev1_mk hp1
  obtain ⟨ev2, hev2⟩ := hevD_mk β2 p2 evR2 hev2_mk hp2
  exact ⟨Localization.Away cvH, inferInstance, inferInstance, hft_D,
    hasExactlyTwoIdempotents_of_isDomain, hdimD, φH, ev1, ev2, hev1, hev2⟩

private lemma line_irred_factor_curveConn {d : ℕ} (B : Type) [CommRing B] [Algebra ℂ B] [IsDomain B]
    (ψ' : MvPolynomial (Fin d) ℂ →ₐ[ℂ] B) (α : B)
    (P' : Polynomial (MvPolynomial (Fin d) ℂ)) (c' : MvPolynomial (Fin d) ℂ)
    (hP'_dvd : ∀ q : Polynomial (MvPolynomial (Fin d) ℂ), Polynomial.eval₂ ψ'.toRingHom α q = 0 → P' ∣ q)
    (qB : B → Polynomial (MvPolynomial (Fin d) ℂ))
    (hqB : ∀ b : B, ψ' c' * b = Polynomial.eval₂ ψ'.toRingHom α (qB b))
    (hc'0 : MvPolynomial.eval 0 c' ≠ 0)
    (v : Fin d → ℂ)
    (H : Polynomial (Polynomial ℂ)) (hHm : H.Monic) (hHirr : Irreducible H) (hHd1 : 1 ≤ H.natDegree)
    (hH_dvd_Pv : H ∣ P'.map (MvPolynomial.aeval (fun i => Polynomial.C (v i) * Polynomial.X)).toRingHom)
    (β1 β2 : ℂ) (p1 p2 : B →ₐ[ℂ] ℂ)
    (hβ1 : (H.map (Polynomial.evalRingHom 0)).eval β1 = 0)
    (hβ2 : (H.map (Polynomial.evalRingHom 0)).eval β2 = 0)
    (hp1 : ∀ b : B, p1 b = (MvPolynomial.eval 0 c')⁻¹ * ((qB b).map (MvPolynomial.eval 0)).eval β1)
    (hp2 : ∀ b : B, p2 b = (MvPolynomial.eval 0 c')⁻¹ * ((qB b).map (MvPolynomial.eval 0)).eval β2) :
    CurveConn p1 p2 := by
  classical
  let lineMap : MvPolynomial (Fin d) ℂ →ₐ[ℂ] Polynomial ℂ :=
    MvPolynomial.aeval (fun i => Polynomial.C (v i) * Polynomial.X)
  have hev0_line : (Polynomial.evalRingHom (0 : ℂ)).comp lineMap.toRingHom = MvPolynomial.eval 0 := by
    apply MvPolynomial.ringHom_ext
    · intro z; simp [lineMap]
    · intro i; simp [lineMap]
  let J : Ideal (Polynomial (Polynomial ℂ)) := Ideal.span {H}
  have hH_prime : Prime H := UniqueFactorizationMonoid.irreducible_iff_prime.mp hHirr
  have : J.IsPrime := (Ideal.span_singleton_prime hHm.ne_zero).mpr hH_prime
  have : IsDomain (Polynomial (Polynomial ℂ) ⧸ J) := Ideal.Quotient.isDomain J
  have hft_PP : Algebra.FiniteType ℂ (Polynomial (Polynomial ℂ)) := by
    let π2 : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Polynomial (Polynomial ℂ) :=
      MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X]
    have hπ2_surj : Function.Surjective π2 := by
      intro F
      induction F using Polynomial.induction_on' with
      | add F1 F2 ih1 ih2 =>
        rcases ih1 with ⟨a1, rfl⟩; rcases ih2 with ⟨a2, rfl⟩
        exact ⟨a1 + a2, map_add π2 a1 a2⟩
      | monomial j r =>
        have hr : ∃ a : MvPolynomial (Fin 2) ℂ, π2 a = Polynomial.C r := by
          induction r using Polynomial.induction_on' with
          | add r1 r2 ih1 ih2 =>
            rcases ih1 with ⟨a1, h1⟩; rcases ih2 with ⟨a2, h2⟩
            exact ⟨a1 + a2, by rw [map_add, h1, h2, map_add]⟩
          | monomial i z =>
            refine ⟨MvPolynomial.C z * (MvPolynomial.X 0) ^ i, ?_⟩
            simp only [π2, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
              Matrix.cons_val_zero]
            change Polynomial.C (Polynomial.C z) * Polynomial.C Polynomial.X ^ i = _
            rw [← map_pow, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial]
        rcases hr with ⟨ar, har⟩
        refine ⟨ar * (MvPolynomial.X 1) ^ j, ?_⟩
        rw [map_mul, har, map_pow]
        simp [π2, Polynomial.C_mul_X_pow_eq_monomial]
    exact Algebra.FiniteType.of_surjective π2 hπ2_surj
  have hft_RH : Algebra.FiniteType ℂ (Polynomial (Polynomial ℂ) ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ J) Ideal.Quotient.mk_surjective
  have hι_inj : Function.Injective
      (algebraMap (Polynomial ℂ) (Polynomial (Polynomial ℂ) ⧸ J) :
        Polynomial ℂ →+* (Polynomial (Polynomial ℂ) ⧸ J)) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    change Ideal.Quotient.mk J (Polynomial.C p) = 0 at hp
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hp
    by_contra hpne
    have hle := Polynomial.natDegree_le_of_dvd hp (Polynomial.C_ne_zero.mpr hpne)
    rw [Polynomial.natDegree_C] at hle
    omega
  have : Algebra.IsIntegral (Polynomial ℂ) (Polynomial (Polynomial ℂ) ⧸ J) := by
    have hgen_int : ∀ {S : Type} [CommRing S] [Algebra (Polynomial ℂ) S]
        (x : S), IsIntegral (Polynomial ℂ) x →
        ∀ F : Polynomial (Polynomial ℂ), IsIntegral (Polynomial ℂ) (Polynomial.aeval x F) := by
      intro S _ _ x hx F
      induction F using Polynomial.induction_on' with
      | add F1 F2 ih1 ih2 => rw [map_add]; exact ih1.add ih2
      | monomial j a => rw [Polynomial.aeval_monomial]; exact isIntegral_algebraMap.mul (hx.pow j)
    have hev : ∀ G : Polynomial (Polynomial ℂ),
        Polynomial.aeval (Ideal.Quotient.mk J Polynomial.X) G = Ideal.Quotient.mk J G := by
      intro G
      induction G using Polynomial.induction_on' with
      | add p1 p2 ih1 ih2 => rw [map_add, map_add, ih1, ih2]
      | monomial j a =>
        rw [Polynomial.aeval_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]; rfl
    have hX_int : IsIntegral (Polynomial ℂ) (Ideal.Quotient.mk J Polynomial.X) := by
      refine ⟨H, hHm, ?_⟩
      change Polynomial.aeval (Ideal.Quotient.mk J Polynomial.X) H = 0
      rw [hev H, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl
    refine ⟨fun r => ?_⟩
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [← hev F]
    exact hgen_int (Ideal.Quotient.mk J Polynomial.X) hX_int F
  have hq_kill : ∀ q : Polynomial (MvPolynomial (Fin d) ℂ), Polynomial.eval₂ ψ'.toRingHom α q = 0 →
      Ideal.Quotient.mk J (q.map lineMap.toRingHom) = 0 := by
    intro q hq
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact dvd_trans hH_dvd_Pv (Polynomial.map_dvd lineMap.toRingHom (hP'_dvd q hq))
  let mkEvR : ∀ β : ℂ, (H.map (Polynomial.evalRingHom 0)).eval β = 0 →
      ∃ evR : (Polynomial (Polynomial ℂ) ⧸ J) →ₐ[ℂ] ℂ,
        ∀ F : Polynomial (Polynomial ℂ), evR (Ideal.Quotient.mk J F) = (F.map (Polynomial.evalRingHom 0)).eval β := by
    intro β hβ
    let evPP : Polynomial (Polynomial ℂ) →ₐ[ℂ] ℂ :=
      (Polynomial.aeval β).comp (Polynomial.mapAlgHom (Polynomial.aeval (0 : ℂ)))
    have hevPP_eq : ∀ F : Polynomial (Polynomial ℂ), evPP F = (F.map (Polynomial.evalRingHom 0)).eval β := fun F => by
      dsimp only [evPP]
      change Polynomial.aeval β (F.map (Polynomial.aeval (0 : ℂ)).toRingHom) = _
      have h0 : (Polynomial.aeval (0 : ℂ)).toRingHom = Polynomial.evalRingHom (0 : ℂ) := by
        apply RingHom.ext; intro r; rfl
      rw [h0]; rfl
    have hevPP_H : evPP H = 0 := by rw [hevPP_eq, hβ]
    let evR : (Polynomial (Polynomial ℂ) ⧸ J) →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ J evPP (fun F hF => by
      rw [Ideal.mem_span_singleton] at hF
      rcases hF with ⟨G, rfl⟩
      rw [map_mul, hevPP_H, zero_mul])
    exact ⟨evR, fun F => hevPP_eq F⟩
  obtain ⟨evR1, hevR1⟩ := mkEvR β1 hβ1
  obtain ⟨evR2, hevR2⟩ := mkEvR β2 hβ2
  exact curveConn_from_integral_domain_away B (Polynomial (Polynomial ℂ) ⧸ J) hft_RH hι_inj
    (fun _ => rfl) ψ' α c' qB hqB hc'0 lineMap hev0_line
    (fun F => Ideal.Quotient.mk J F) rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    hq_kill β1 β2 p1 p2 evR1 evR2 hevR1 hevR2 hp1 hp2

private lemma fiber_connected {d : ℕ} (_hd : 2 ≤ d) (B : Type) [CommRing B] [Algebra ℂ B] [IsDomain B]
    (ψ : MvPolynomial (Fin d) ℂ →ₐ[ℂ] B)
    (α : B) (P U0 V0 : Polynomial (MvPolynomial (Fin d) ℂ))
    (Δ c : MvPolynomial (Fin d) ℂ)
    (hP_monic : P.Monic) (_hP_deg : 1 ≤ P.natDegree)
    (hP_eval : Polynomial.eval₂ ψ.toRingHom α P = 0)
    (hPK_irred : Irreducible (P.map (algebraMap (MvPolynomial (Fin d) ℂ) (FractionRing (MvPolynomial (Fin d) ℂ)))))
    (hP_dvd : ∀ q : Polynomial (MvPolynomial (Fin d) ℂ), Polynomial.eval₂ ψ.toRingHom α q = 0 → P ∣ q)
    (hBez : U0 * P + V0 * P.derivative = Polynomial.C Δ)
    (hc_prop : ∀ b : B, ∃ q : Polynomial (MvPolynomial (Fin d) ℂ),
      ψ c * b = Polynomial.eval₂ ψ.toRingHom α q)
    (u0 : Fin d → ℂ) (hΔ0 : MvPolynomial.eval u0 Δ ≠ 0) (hc0 : MvPolynomial.eval u0 c ≠ 0)
    (x y : B →ₐ[ℂ] ℂ)
    (hx_over : ∀ a, x (ψ a) = MvPolynomial.eval u0 a)
    (hy_over : ∀ a, y (ψ a) = MvPolynomial.eval u0 a) :
    CurveConn x y := by
  classical
  -- Shift coordinates so u0 becomes 0
  let sh : (MvPolynomial (Fin d) ℂ) →ₐ[ℂ] (MvPolynomial (Fin d) ℂ) := MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (u0 i))
  let sh_inv : (MvPolynomial (Fin d) ℂ) →ₐ[ℂ] (MvPolynomial (Fin d) ℂ) := MvPolynomial.aeval (fun i => MvPolynomial.X i - MvPolynomial.C (u0 i))
  have hsh_lr : sh.comp sh_inv = AlgHom.id ℂ (MvPolynomial (Fin d) ℂ) := by
    apply MvPolynomial.algHom_ext; intro i; simp [sh, sh_inv]
  have hsh_rl : sh_inv.comp sh = AlgHom.id ℂ (MvPolynomial (Fin d) ℂ) := by
    apply MvPolynomial.algHom_ext; intro i; simp [sh, sh_inv]
  have hsh_lr_app : ∀ a : MvPolynomial (Fin d) ℂ, sh (sh_inv a) = a :=
    fun a => AlgHom.congr_fun hsh_lr a
  have hsh_rl_app : ∀ a : MvPolynomial (Fin d) ℂ, sh_inv (sh a) = a :=
    fun a => AlgHom.congr_fun hsh_rl a
  let ψ' : (MvPolynomial (Fin d) ℂ) →ₐ[ℂ] B := ψ.comp sh_inv
  let P' : Polynomial (MvPolynomial (Fin d) ℂ) := P.map sh.toRingHom
  let c' : (MvPolynomial (Fin d) ℂ) := sh c
  have hP'_monic : P'.Monic := hP_monic.map sh.toRingHom
  have hP'_deg : P'.natDegree = P.natDegree := hP_monic.natDegree_map sh.toRingHom
  have hP'_eval : Polynomial.eval₂ ψ'.toRingHom α P' = 0 := by
    dsimp only [P', ψ']
    rw [Polynomial.eval₂_map]
    have hcomp : (ψ.comp sh_inv).toRingHom.comp sh.toRingHom = ψ.toRingHom := by
      apply RingHom.ext; intro a
      change ψ (sh_inv (sh a)) = ψ a
      rw [hsh_rl_app a]
    rw [hcomp, hP_eval]
  have hP'_dvd : ∀ q : Polynomial (MvPolynomial (Fin d) ℂ), Polynomial.eval₂ ψ'.toRingHom α q = 0 → P' ∣ q := by
    intro q hq
    have hq_orig : Polynomial.eval₂ ψ.toRingHom α (q.map sh_inv.toRingHom) = 0 := by
      rw [Polynomial.eval₂_map]; exact hq
    obtain ⟨r, hr⟩ := hP_dvd (q.map sh_inv.toRingHom) hq_orig
    refine ⟨r.map sh.toRingHom, ?_⟩
    have hm := congrArg (Polynomial.map sh.toRingHom) hr
    rw [Polynomial.map_map, Polynomial.map_mul] at hm
    have hid : sh.toRingHom.comp sh_inv.toRingHom = RingHom.id (MvPolynomial (Fin d) ℂ) := by
      apply RingHom.ext; intro a; exact hsh_lr_app a
    rw [hid, Polynomial.map_id] at hm
    exact hm
  have hc'_prop : ∀ b : B, ∃ q : Polynomial (MvPolynomial (Fin d) ℂ), ψ' c' * b = Polynomial.eval₂ ψ'.toRingHom α q := by
    intro b
    obtain ⟨q, hq⟩ := hc_prop b
    refine ⟨q.map sh.toRingHom, ?_⟩
    have hc'eq : ψ' c' = ψ c := by
      change ψ (sh_inv (sh c)) = ψ c
      rw [hsh_rl_app c]
    rw [hc'eq, hq, Polynomial.eval₂_map]
    have hcomp : ψ'.toRingHom.comp sh.toRingHom = ψ.toRingHom := by
      apply RingHom.ext; intro a; change ψ (sh_inv (sh a)) = ψ a; rw [hsh_rl_app a]
    rw [hcomp]
  have hev0_sh : (MvPolynomial.eval (0 : Fin d → ℂ)).comp sh.toRingHom = MvPolynomial.eval u0 := by
    apply MvPolynomial.ringHom_ext
    · intro z; simp [sh]
    · intro i; simp [sh]
  have hc'0 : MvPolynomial.eval 0 c' ≠ 0 := by
    have : MvPolynomial.eval 0 c' = MvPolynomial.eval u0 c := RingHom.congr_fun hev0_sh c
    rw [this]; exact hc0
  have hx_over' : ∀ a : (MvPolynomial (Fin d) ℂ), x (ψ' a) = MvPolynomial.eval 0 a := by
    intro a
    change x (ψ (sh_inv a)) = _
    rw [hx_over (sh_inv a), ← RingHom.congr_fun hev0_sh (sh_inv a)]
    change MvPolynomial.eval 0 (sh (sh_inv a)) = MvPolynomial.eval 0 a
    rw [hsh_lr_app a]
  have hy_over' : ∀ a : (MvPolynomial (Fin d) ℂ), y (ψ' a) = MvPolynomial.eval 0 a := by
    intro a
    change y (ψ (sh_inv a)) = _
    rw [hy_over (sh_inv a), ← RingHom.congr_fun hev0_sh (sh_inv a)]
    change MvPolynomial.eval 0 (sh (sh_inv a)) = MvPolynomial.eval 0 a
    rw [hsh_lr_app a]
  -- P0 = P'.map (eval 0) = P.map (eval u0) is monic and separable
  let P0 : Polynomial ℂ := P'.map (MvPolynomial.eval 0)
  have hP0_eq : P0 = P.map (MvPolynomial.eval u0) := by
    dsimp only [P0, P']; rw [Polynomial.map_map, hev0_sh]
  have hP0_monic : P0.Monic := hP'_monic.map _
  let n := P.natDegree
  have hP0_deg : P0.natDegree = n := by rw [hP0_eq, hP_monic.natDegree_map]
  have hP0_cop : IsCoprime P0 P0.derivative := by
    have hm := congrArg (Polynomial.map (MvPolynomial.eval u0)) hBez
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      ← Polynomial.derivative_map, ← hP0_eq] at hm
    refine ⟨Polynomial.C (MvPolynomial.eval u0 Δ)⁻¹ * U0.map (MvPolynomial.eval u0),
      Polynomial.C (MvPolynomial.eval u0 Δ)⁻¹ * V0.map (MvPolynomial.eval u0), ?_⟩
    calc Polynomial.C (MvPolynomial.eval u0 Δ)⁻¹ * U0.map (MvPolynomial.eval u0) * P0 +
          Polynomial.C (MvPolynomial.eval u0 Δ)⁻¹ * V0.map (MvPolynomial.eval u0) * P0.derivative
        = Polynomial.C (MvPolynomial.eval u0 Δ)⁻¹ *
            (U0.map (MvPolynomial.eval u0) * P0 + V0.map (MvPolynomial.eval u0) * P0.derivative) := by ring
      _ = Polynomial.C (MvPolynomial.eval u0 Δ)⁻¹ * Polynomial.C (MvPolynomial.eval u0 Δ) := by rw [hm]
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hΔ0, map_one]
  obtain ⟨hP0_prod, hS_card⟩ := poly_complex_eq_prod_roots_of_monic_coprime hP0_monic hP0_cop
  let S_roots : Finset ℂ := P0.roots.toFinset
  -- Build pt β : B →ₐ[ℂ] ℂ for every root β of P0
  choose qB hqB using hc'_prop
  have hpt_exists : ∀ β : ℂ, P0.eval β = 0 →
      ∃ pt : B →ₐ[ℂ] ℂ, (∀ a : (MvPolynomial (Fin d) ℂ), pt (ψ' a) = MvPolynomial.eval 0 a) ∧ pt α = β ∧
        ∀ b : B, pt b = (MvPolynomial.eval 0 c')⁻¹ * ((qB b).map (MvPolynomial.eval 0)).eval β := by
    intro β hβ
    have hev_well : ∀ q : Polynomial (MvPolynomial (Fin d) ℂ), Polynomial.eval₂ ψ'.toRingHom α q = 0 →
        (q.map (MvPolynomial.eval 0)).eval β = 0 := by
      intro q hq
      obtain ⟨r, hr⟩ := hP'_dvd q hq
      rw [hr, Polynomial.map_mul, Polynomial.eval_mul, hβ, zero_mul]
    have hval_eq : ∀ (b : B) (q : Polynomial (MvPolynomial (Fin d) ℂ)), ψ' c' * b = Polynomial.eval₂ ψ'.toRingHom α q →
        ((qB b).map (MvPolynomial.eval 0)).eval β = (q.map (MvPolynomial.eval 0)).eval β := by
      intro b q hq
      have hdiff : Polynomial.eval₂ ψ'.toRingHom α (qB b - q) = 0 := by
        rw [Polynomial.eval₂_sub, ← hqB b, ← hq, sub_self]
      have h0 := hev_well (qB b - q) hdiff
      rw [Polynomial.map_sub, Polynomial.eval_sub, sub_eq_zero] at h0
      exact h0
    let f_val : B → ℂ := fun b => (MvPolynomial.eval 0 c')⁻¹ * ((qB b).map (MvPolynomial.eval 0)).eval β
    have hf_psi : ∀ a : (MvPolynomial (Fin d) ℂ), f_val (ψ' a) = MvPolynomial.eval 0 a := by
      intro a
      dsimp only [f_val]
      have hrel : ψ' c' * ψ' a = Polynomial.eval₂ ψ'.toRingHom α (Polynomial.C (c' * a)) := by
        rw [Polynomial.eval₂_C, map_mul]; rfl
      rw [hval_eq (ψ' a) (Polynomial.C (c' * a)) hrel, Polynomial.map_C, Polynomial.eval_C, map_mul,
        inv_mul_cancel_left₀ hc'0]
    let pt : B →ₐ[ℂ] ℂ :=
      { toFun := f_val
        map_one' := by
          have : (1 : B) = ψ' 1 := (map_one ψ').symm
          rw [this, hf_psi 1, map_one]
        map_mul' := by
          intro b1 b2
          dsimp only [f_val]
          have hrel : Polynomial.eval₂ ψ'.toRingHom α (Polynomial.C c' * qB (b1 * b2) - qB b1 * qB b2) = 0 := by
            rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, ← hqB (b1 * b2),
              Polynomial.eval₂_mul, ← hqB b1, ← hqB b2]
            change ψ' c' * (ψ' c' * (b1 * b2)) - (ψ' c' * b1) * (ψ' c' * b2) = 0
            ring
          have h0 := hev_well _ hrel
          rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul,
            Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul,
            sub_eq_zero] at h0
          calc (MvPolynomial.eval 0 c')⁻¹ * ((qB (b1 * b2)).map (MvPolynomial.eval 0)).eval β
              = (MvPolynomial.eval 0 c')⁻¹ * (MvPolynomial.eval 0 c')⁻¹ *
                  (MvPolynomial.eval 0 c' * ((qB (b1 * b2)).map (MvPolynomial.eval 0)).eval β) := by
                field_simp [hc'0]
            _ = (MvPolynomial.eval 0 c')⁻¹ * (MvPolynomial.eval 0 c')⁻¹ *
                  (((qB b1).map (MvPolynomial.eval 0)).eval β * ((qB b2).map (MvPolynomial.eval 0)).eval β) := by
                rw [h0]
            _ = _ := by ring
        map_zero' := by
          have : (0 : B) = ψ' 0 := (map_zero ψ').symm
          rw [this, hf_psi 0, map_zero]
        map_add' := by
          intro b1 b2
          dsimp only [f_val]
          have hrel : ψ' c' * (b1 + b2) = Polynomial.eval₂ ψ'.toRingHom α (qB b1 + qB b2) := by
            rw [mul_add, hqB b1, hqB b2, Polynomial.eval₂_add]
          rw [hval_eq (b1 + b2) (qB b1 + qB b2) hrel, Polynomial.map_add, Polynomial.eval_add, mul_add]
        commutes' := fun z => by
          have : algebraMap ℂ B z = ψ' (MvPolynomial.C z) := by
            rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes]
          rw [this, hf_psi (MvPolynomial.C z), MvPolynomial.eval_C]; rfl }
    refine ⟨pt, hf_psi, ?_, fun _ => rfl⟩
    change f_val α = β
    dsimp only [f_val]
    have hrel : ψ' c' * α = Polynomial.eval₂ ψ'.toRingHom α (Polynomial.C c' * Polynomial.X) := by
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]; rfl
    rw [hval_eq α (Polynomial.C c' * Polynomial.X) hrel, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      inv_mul_cancel_left₀ hc'0]
  -- Uniqueness of point over 0 with given α-value
  have hpt_uniq : ∀ (z1 z2 : B →ₐ[ℂ] ℂ),
      (∀ a : (MvPolynomial (Fin d) ℂ), z1 (ψ' a) = MvPolynomial.eval 0 a) →
      (∀ a : (MvPolynomial (Fin d) ℂ), z2 (ψ' a) = MvPolynomial.eval 0 a) →
      z1 α = z2 α → z1 = z2 := by
    intro z1 z2 hz1 hz2 hαeq
    ext b
    have hrel := hqB b
    have h1 := congrArg z1 hrel
    have h2 := congrArg z2 hrel
    rw [map_mul, hz1 c'] at h1
    rw [map_mul, hz2 c'] at h2
    have hev1 : z1 (Polynomial.eval₂ ψ'.toRingHom α (qB b)) = ((qB b).map (MvPolynomial.eval 0)).eval (z1 α) := by
      change z1.toRingHom (Polynomial.eval₂ ψ'.toRingHom α (qB b)) = _
      rw [Polynomial.hom_eval₂, Polynomial.eval_map]
      congr 1; apply RingHom.ext; intro a; exact hz1 a
    have hev2 : z2 (Polynomial.eval₂ ψ'.toRingHom α (qB b)) = ((qB b).map (MvPolynomial.eval 0)).eval (z2 α) := by
      change z2.toRingHom (Polynomial.eval₂ ψ'.toRingHom α (qB b)) = _
      rw [Polynomial.hom_eval₂, Polynomial.eval_map]
      congr 1; apply RingHom.ext; intro a; exact hz2 a
    rw [hev1] at h1
    rw [hev2, ← hαeq] at h2
    exact mul_left_cancel₀ hc'0 (h1.trans h2.symm)
  -- Suppose for contradiction ¬ CurveConn x y
  by_contra hnot_conn
  -- Every β ∈ S_roots has a canonical ptOf β
  let ptOf : ℂ → (B →ₐ[ℂ] ℂ) := fun β =>
    if hβ : P0.eval β = 0 then (hpt_exists β hβ).choose else x
  have hptOf_spec : ∀ β, (hβ : P0.eval β = 0) →
      (∀ a : (MvPolynomial (Fin d) ℂ), ptOf β (ψ' a) = MvPolynomial.eval 0 a) ∧ ptOf β α = β ∧
      ∀ b : B, ptOf β b = (MvPolynomial.eval 0 c')⁻¹ * ((qB b).map (MvPolynomial.eval 0)).eval β := by
    intro β hβ
    simp only [ptOf, dif_pos hβ]
    exact (hpt_exists β hβ).choose_spec
  have hx_root : P0.eval (x α) = 0 := by
    have h1 := congrArg x.toRingHom hP'_eval
    rw [map_zero, Polynomial.hom_eval₂] at h1
    have hcomp : x.toRingHom.comp ψ'.toRingHom = MvPolynomial.eval 0 := by
      apply RingHom.ext; intro a; exact hx_over' a
    rw [hcomp, ← Polynomial.eval_map] at h1
    exact h1
  have hy_root : P0.eval (y α) = 0 := by
    have h1 := congrArg y.toRingHom hP'_eval
    rw [map_zero, Polynomial.hom_eval₂] at h1
    have hcomp : y.toRingHom.comp ψ'.toRingHom = MvPolynomial.eval 0 := by
      apply RingHom.ext; intro a; exact hy_over' a
    rw [hcomp, ← Polynomial.eval_map] at h1
    exact h1
  have hptOf_x : ptOf (x α) = x :=
    hpt_uniq _ _ (hptOf_spec (x α) hx_root).1 hx_over' (hptOf_spec (x α) hx_root).2.1
  have hptOf_y : ptOf (y α) = y :=
    hpt_uniq _ _ (hptOf_spec (y α) hy_root).1 hy_over' (hptOf_spec (y α) hy_root).2.1
  -- Partition S_roots into F1 and F2
  let F1 : Finset ℂ := S_roots.filter (fun β => CurveConn x (ptOf β))
  let F2 : Finset ℂ := S_roots.filter (fun β => ¬ CurveConn x (ptOf β))
  have hx_F1 : x α ∈ F1 := by
    rw [Finset.mem_filter]
    refine ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP0_monic.ne_zero).mpr hx_root), ?_⟩
    rw [hptOf_x]; exact curveConn_refl x
  have hy_F2 : y α ∈ F2 := by
    rw [Finset.mem_filter]
    refine ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP0_monic.ne_zero).mpr hy_root), ?_⟩
    rw [hptOf_y]; exact hnot_conn
  have hdisj : Disjoint F1 F2 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  have hunion : F1 ∪ F2 = S_roots := by
    ext β; simp only [F1, F2, Finset.mem_union, Finset.mem_filter]; tauto
  let k := F1.card
  have hk1 : 1 ≤ k := Finset.card_pos.mpr ⟨x α, hx_F1⟩
  have hF2_pos : 1 ≤ F2.card := Finset.card_pos.mpr ⟨y α, hy_F2⟩
  have hsum_card : k + F2.card = n := by
    dsimp only [k]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hS_card, hP0_deg]
  have hkn : k < n := by omega
  let Q0 : Polynomial ℂ := ∏ β ∈ F1, (Polynomial.X - Polynomial.C β)
  let R0 : Polynomial ℂ := ∏ β ∈ F2, (Polynomial.X - Polynomial.C β)
  have hQ0_monic : Q0.Monic := Polynomial.monic_prod_of_monic _ _ (fun β _ => Polynomial.monic_X_sub_C β)
  have hR0_monic : R0.Monic := Polynomial.monic_prod_of_monic _ _ (fun β _ => Polynomial.monic_X_sub_C β)
  have hQ0_deg : Q0.natDegree = k := by
    dsimp only [Q0, k]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun β _ => Polynomial.monic_X_sub_C β)]
    simp
  have hR0_deg : R0.natDegree = n - k := by
    dsimp only [R0]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun β _ => Polynomial.monic_X_sub_C β)]
    simp; omega
  have hP0_QR : P0 = Q0 * R0 := by
    dsimp only [Q0, R0]
    rw [← Finset.prod_union hdisj, hunion]
    exact hP0_prod
  have hcop_QR : IsCoprime Q0 R0 := by
    dsimp only [Q0, R0]
    refine IsCoprime.prod_left (fun β1 hβ1 => IsCoprime.prod_right (fun β2 hβ2 => ?_))
    have hne : β1 ≠ β2 := fun heq => Finset.disjoint_left.mp hdisj hβ1 (heq ▸ hβ2)
    refine ⟨Polynomial.C (β2 - β1)⁻¹, -Polynomial.C (β2 - β1)⁻¹, ?_⟩
    have hsub_ne : β2 - β1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    calc Polynomial.C (β2 - β1)⁻¹ * (Polynomial.X - Polynomial.C β1) +
          -Polynomial.C (β2 - β1)⁻¹ * (Polynomial.X - Polynomial.C β2)
        = Polynomial.C (β2 - β1)⁻¹ * Polynomial.C (β2 - β1) := by rw [map_sub]; ring
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hsub_ne, map_one]
  -- Verify line factorization hypothesis for every v : Fin d → ℂ
  have hlines : ∀ v : Fin d → ℂ,
      let lineMap : (MvPolynomial (Fin d) ℂ) →ₐ[ℂ] Polynomial ℂ :=
        MvPolynomial.aeval (fun i => Polynomial.C (v i) * Polynomial.X)
      ∃ Qv Rv : Polynomial (Polynomial ℂ),
        Qv.Monic ∧ Rv.Monic ∧ Qv.natDegree = k ∧ Rv.natDegree = n - k ∧
        P'.map lineMap.toRingHom = Qv * Rv ∧
        Qv.map (Polynomial.evalRingHom 0) = Q0 ∧
        Rv.map (Polynomial.evalRingHom 0) = R0 := by
    intro v lineMap
    let Pv : Polynomial (Polynomial ℂ) := P'.map lineMap.toRingHom
    let cv : Polynomial ℂ := lineMap c'
    have hev0_line : (Polynomial.evalRingHom (0 : ℂ)).comp lineMap.toRingHom = MvPolynomial.eval 0 := by
      apply MvPolynomial.ringHom_ext
      · intro z; simp [lineMap]
      · intro i; simp [lineMap]
    have hcv0 : cv.eval 0 ≠ 0 := by
      have : cv.eval 0 = MvPolynomial.eval 0 c' := RingHom.congr_fun hev0_line c'
      rw [this]; exact hc'0
    have hcv_ne : cv ≠ 0 := fun h0 => hcv0 (by rw [h0, Polynomial.eval_zero])
    have hPv_monic : Pv.Monic := hP'_monic.map _
    have hPv_deg : Pv.natDegree = n := by rw [hP'_monic.natDegree_map, hP'_deg]
    have hPv0 : Pv.map (Polynomial.evalRingHom 0) = P0 := by
      dsimp only [Pv, P0]; rw [Polynomial.map_map, hev0_line]
    obtain ⟨Hs, hHs_spec, hPv_prod⟩ := monic_factor_irred_list n Pv hPv_monic hPv_deg
    -- Key curve lemma: for each H ∈ Hs, all roots of H0 at s=0 are CurveConn
    have hH_conn : ∀ H ∈ Hs, ∀ β1 β2 : ℂ,
        (H.map (Polynomial.evalRingHom 0)).eval β1 = 0 →
        (H.map (Polynomial.evalRingHom 0)).eval β2 = 0 →
        CurveConn (ptOf β1) (ptOf β2) := by
      intro H hH β1 β2 hβ1 hβ2
      obtain ⟨hHm, hHirr, hHd1⟩ := hHs_spec H hH
      have hH_dvd_Pv : H ∣ Pv := by rw [hPv_prod]; exact List.dvd_prod hH
      have hH0_dvd_P0 : H.map (Polynomial.evalRingHom 0) ∣ P0 := by
        rw [← hPv0]; exact Polynomial.map_dvd (Polynomial.evalRingHom 0) hH_dvd_Pv
      have hβ1_P0 : P0.eval β1 = 0 := by
        rcases hH0_dvd_P0 with ⟨r, hr⟩; rw [hr, Polynomial.eval_mul, hβ1, zero_mul]
      have hβ2_P0 : P0.eval β2 = 0 := by
        rcases hH0_dvd_P0 with ⟨r, hr⟩; rw [hr, Polynomial.eval_mul, hβ2, zero_mul]
      exact line_irred_factor_curveConn B ψ' α P' c' hP'_dvd qB hqB hc'0 v H hHm hHirr hHd1
        hH_dvd_Pv β1 β2 (ptOf β1) (ptOf β2) hβ1 hβ2
        (hptOf_spec β1 hβ1_P0).2.2 (hptOf_spec β2 hβ2_P0).2.2
    -- Partition Hs into Qv (factors with a root in F1) and Rv (remaining factors)
    let pred1 : Polynomial (Polynomial ℂ) → Bool := fun H =>
      decide (∃ β ∈ F1, (H.map (Polynomial.evalRingHom 0)).eval β = 0)
    let Qv : Polynomial (Polynomial ℂ) := (Hs.filter (fun H => pred1 H = true)).prod
    let Rv : Polynomial (Polynomial ℂ) := (Hs.filter (fun H => pred1 H = false)).prod
    have hlist_monic : ∀ L : List (Polynomial (Polynomial ℂ)), (∀ H ∈ L, H.Monic) → L.prod.Monic := by
      intro L
      induction L with
      | nil => intro _; exact Polynomial.monic_one
      | cons H t ih =>
        intro h; rw [List.prod_cons]
        exact (h H (by simp)).mul (ih (fun x hx => h x (by simp [hx])))
    have hQv_monic : Qv.Monic := hlist_monic _ (fun H hH => (hHs_spec H (List.mem_of_mem_filter hH)).1)
    have hRv_monic : Rv.Monic := hlist_monic _ (fun H hH => (hHs_spec H (List.mem_of_mem_filter hH)).1)
    have hPv_QR : Pv = Qv * Rv := by
      rw [hPv_prod]
      dsimp only [Qv, Rv]
      clear hPv_prod hHs_spec hH_conn hQv_monic hRv_monic
      induction Hs with
      | nil => simp
      | cons H t ih =>
        cases h : pred1 H
        · simp [h, ih]; ring
        · simp [h, ih]; ring
    let Qv0 : Polynomial ℂ := Qv.map (Polynomial.evalRingHom 0)
    let Rv0 : Polynomial ℂ := Rv.map (Polynomial.evalRingHom 0)
    have hQv0_monic : Qv0.Monic := hQv_monic.map _
    have hRv0_monic : Rv0.Monic := hRv_monic.map _
    have hQR0_eq : Qv0 * Rv0 = Q0 * R0 := by
      rw [← hP0_QR, ← hPv0, hPv_QR, Polynomial.map_mul]
    have hQv0_roots_sub : ∀ β : ℂ, Qv0.eval β = 0 → β ∈ F1 := by
      intro β hβ
      dsimp only [Qv0, Qv] at hβ
      rw [Polynomial.map_list_prod, Polynomial.eval_list_prod, List.prod_eq_zero_iff, List.mem_map] at hβ
      rcases hβ with ⟨p, hp, hp0⟩
      rw [List.mem_map] at hp
      rcases hp with ⟨H, hH_filt, rfl⟩
      have hH_mem : H ∈ Hs := List.mem_of_mem_filter hH_filt
      have hpred : pred1 H = true := by simpa using (List.mem_filter.mp hH_filt).2
      rw [show pred1 H = true ↔ ∃ β1 ∈ F1, (H.map (Polynomial.evalRingHom 0)).eval β1 = 0 by
        simp [pred1]] at hpred
      rcases hpred with ⟨β1, hβ1_F1, hβ1_eval⟩
      have hconn12 := hH_conn H hH_mem β1 β hβ1_eval hp0
      have hconn_x1 : CurveConn x (ptOf β1) := (Finset.mem_filter.mp hβ1_F1).2
      have hβ_P0 : P0.eval β = 0 := by
        have hH_dvd : H ∣ Pv := by rw [hPv_prod]; exact List.dvd_prod hH_mem
        rcases Polynomial.map_dvd (Polynomial.evalRingHom 0) hH_dvd with ⟨r, hr⟩
        rw [hPv0] at hr; rw [hr, Polynomial.eval_mul, hp0, zero_mul]
      exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP0_monic.ne_zero).mpr hβ_P0),
        curveConn_trans hconn_x1 hconn12⟩
    have hRv0_no_F1 : ∀ β ∈ F1, Rv0.eval β ≠ 0 := by
      intro β hβ h0
      dsimp only [Rv0, Rv] at h0
      rw [Polynomial.map_list_prod, Polynomial.eval_list_prod, List.prod_eq_zero_iff, List.mem_map] at h0
      rcases h0 with ⟨p, hp, hp0⟩
      rw [List.mem_map] at hp
      rcases hp with ⟨H, hH_filt, rfl⟩
      have hpred : pred1 H = false := by simpa using (List.mem_filter.mp hH_filt).2
      have htrue : pred1 H = true := by
        simp [pred1]; exact ⟨β, hβ, hp0⟩
      rw [hpred] at htrue; exact Bool.false_ne_true htrue
    have hQv0_eq_Q0 : Qv0 = Q0 := by
      have hQ0_dvd_Qv0 : Q0 ∣ Qv0 := by
        have hcop_QRv : IsCoprime Q0 Rv0 := by
          dsimp only [Q0]
          refine IsCoprime.prod_left (fun β hβ => ?_)
          have hne0 : Rv0.eval β ≠ 0 := hRv0_no_F1 β hβ
          have hirr : Irreducible (Polynomial.X - Polynomial.C β) := Polynomial.irreducible_X_sub_C β
          exact isCoprime_of_irreducible_not_dvd hirr (fun hdvd => hne0 (Polynomial.dvd_iff_isRoot.mp hdvd))
        obtain ⟨u, v, huv⟩ := hcop_QRv
        exact ⟨u * Qv0 + v * R0, by linear_combination -Qv0 * huv + v * hQR0_eq⟩
      have hQv0_dvd_Q0 : Qv0 ∣ Q0 := by
        have hcop_QvR : IsCoprime Qv0 R0 := by
          dsimp only [R0]
          refine IsCoprime.prod_right (fun β hβ => ?_)
          have hne0 : Qv0.eval β ≠ 0 := fun h0 => Finset.disjoint_left.mp hdisj (hQv0_roots_sub β h0) hβ
          have hirr : Irreducible (Polynomial.X - Polynomial.C β) := Polynomial.irreducible_X_sub_C β
          exact (isCoprime_of_irreducible_not_dvd hirr (fun hdvd => hne0 (Polynomial.dvd_iff_isRoot.mp hdvd))).symm
        obtain ⟨u, v, huv⟩ := hcop_QvR
        exact ⟨u * Q0 + v * Rv0, by linear_combination -Q0 * huv - v * hQR0_eq⟩
      exact Polynomial.eq_of_monic_of_associated hQv0_monic hQ0_monic (associated_of_dvd_dvd hQv0_dvd_Q0 hQ0_dvd_Qv0)
    have hRv0_eq_R0 : Rv0 = R0 := by
      rw [hQv0_eq_Q0] at hQR0_eq
      exact mul_left_cancel₀ hQ0_monic.ne_zero hQR0_eq
    have hQv_deg : Qv.natDegree = k := by
      rw [← hQv_monic.natDegree_map (Polynomial.evalRingHom 0), show Qv.map _ = Qv0 from rfl, hQv0_eq_Q0, hQ0_deg]
    have hRv_deg : Rv.natDegree = n - k := by
      rw [← hRv_monic.natDegree_map (Polynomial.evalRingHom 0), show Rv.map _ = Rv0 from rfl, hRv0_eq_R0, hR0_deg]
    exact ⟨Qv, Rv, hQv_monic, hRv_monic, hQv_deg, hRv_deg, hPv_QR, hQv0_eq_Q0, hRv0_eq_R0⟩
  -- Apply Section 4 Hensel factorization theorem to P'
  obtain ⟨Q', R', hQ'm, hR'm, hQ'd, hR'd, hP'_fac⟩ :=
    exists_poly_factor_of_line_factors hP'_monic hP'_deg hQ0_monic hR0_monic hQ0_deg hR0_deg
      hk1 hkn hP0_QR hcop_QR hlines
  -- Unshift back to P and contradict Irreducible P_K
  let Q : Polynomial (MvPolynomial (Fin d) ℂ) := Q'.map sh_inv.toRingHom
  let R : Polynomial (MvPolynomial (Fin d) ℂ) := R'.map sh_inv.toRingHom
  have hP_fac : P = Q * R := by
    have hm := congrArg (Polynomial.map sh_inv.toRingHom) hP'_fac
    dsimp only [P'] at hm
    rw [Polynomial.map_map, Polynomial.map_mul] at hm
    have hid : sh_inv.toRingHom.comp sh.toRingHom = RingHom.id (MvPolynomial (Fin d) ℂ) := by
      apply RingHom.ext; intro a; exact hsh_rl_app a
    rw [hid, Polynomial.map_id] at hm
    exact hm
  have hQm : Q.Monic := hQ'm.map _
  have hRm : R.Monic := hR'm.map _
  have hQd : Q.natDegree = k := by rw [hQ'm.natDegree_map, hQ'd]
  have hRd : R.natDegree = n - k := by rw [hR'm.natDegree_map, hR'd]
  let iK := algebraMap (MvPolynomial (Fin d) ℂ) (FractionRing (MvPolynomial (Fin d) ℂ))
  have hPK_fac : P.map iK = Q.map iK * R.map iK := by rw [hP_fac, Polynomial.map_mul]
  rcases hPK_irred.isUnit_or_isUnit hPK_fac with huQ | huR
  · have h0 : (Q.map iK).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit huQ
    rw [hQm.natDegree_map, hQd] at h0
    omega
  · have h0 : (R.map iK).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit huR
    rw [hRm.natDegree_map, hRd] at h0
    omega

private lemma curveConn_domain (B : Type) [CommRing B] [Algebra ℂ B] [IsDomain B]
    (hft : Algebra.FiniteType ℂ B) (f g : B →ₐ[ℂ] ℂ) : CurveConn f g := by
  obtain ⟨m, φ, hφ_surj⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'').mp hft
  obtain ⟨d, ψ, hψ_inj, hψ_int⟩ := exists_noether_normalization m B φ hφ_surj
  match d with
  | 0 =>
    let e0 : MvPolynomial (Fin 0) ℂ ≃ₐ[ℂ] ℂ := MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)
    have hfg : f = g := by
      ext b
      let _ : Algebra (MvPolynomial (Fin 0) ℂ) B := ψ.toRingHom.toAlgebra
      have _ : Algebra.IsIntegral (MvPolynomial (Fin 0) ℂ) B := hψ_int
      obtain ⟨p, hpm, hp0⟩ := Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin 0) ℂ) b
      let q : Polynomial ℂ := p.map e0.toRingHom
      have hqm : q.Monic := hpm.map _
      have hcomm : (algebraMap ℂ B).comp e0.toRingHom = ψ.toRingHom := by
        apply RingHom.ext; intro a
        have ha : a = MvPolynomial.C (e0 a) := by
          have := e0.symm_apply_apply a
          simpa [e0] using this.symm
        conv_rhs => rw [ha]
        simp
      have hq0 : Polynomial.aeval b q = 0 := by
        change Polynomial.eval₂ (algebraMap ℂ B) b (p.map e0.toRingHom) = 0
        rw [Polynomial.eval₂_map, hcomm]
        exact hp0
      obtain ⟨c, rfl⟩ := complex_monic_aeval_eq_zero_imp_exists_eq b q.natDegree q hqm rfl hq0
      simp
    rw [hfg]
    exact curveConn_refl g
  | 1 =>
    let e1 : MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] Polynomial ℂ :=
      (MvPolynomial.finSuccEquiv ℂ 0).trans (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)))
    let _ : Algebra (MvPolynomial (Fin 1) ℂ) B := ψ.toRingHom.toAlgebra
    have _ : Algebra.IsIntegral (MvPolynomial (Fin 1) ℂ) B := hψ_int
    have hdimA : ringKrullDim (MvPolynomial (Fin 1) ℂ) = 1 := by
      rw [ringKrullDim_eq_of_ringEquiv e1.toRingEquiv, ringKrullDim_polynomial_complex]
    have hdimB : ringKrullDim B = 1 := by
      rw [← ringKrullDim_eq_of_isIntegral_of_injective (R := MvPolynomial (Fin 1) ℂ) (S := B) hψ_inj, hdimA]
    exact ⟨B, inferInstance, inferInstance, hft, hasExactlyTwoIdempotents_of_isDomain, hdimB,
      AlgHom.id ℂ B, f, g, by ext; rfl, by ext; rfl⟩
  | d' + 2 =>
    obtain ⟨α, P, U0, V0, Δ, c, hPm, hPd, hPeval, hPK_irred, hPdvd, hΔne, hBez, hcne, hcprop⟩ :=
      exists_primitive_conductor B hft ψ hψ_inj hψ_int
    obtain ⟨u0, hu0⟩ := mvPoly_exists_eval_ne_zero (mul_ne_zero hΔne hcne)
    rw [map_mul] at hu0
    have hΔ0 : MvPolynomial.eval u0 Δ ≠ 0 := left_ne_zero_of_mul hu0
    have hc0 : MvPolynomial.eval u0 c ≠ 0 := right_ne_zero_of_mul hu0
    obtain ⟨f0, hf0_over, hconn_f⟩ := connect_to_fiber (by omega : 2 ≤ d' + 2) B hft ψ hψ_inj hψ_int u0 f
    obtain ⟨g0, hg0_over, hconn_g⟩ := connect_to_fiber (by omega : 2 ≤ d' + 2) B hft ψ hψ_inj hψ_int u0 g
    have hconn_0 := fiber_connected (by omega : 2 ≤ d' + 2) B ψ α P U0 V0 Δ c hPm hPd hPeval hPK_irred hPdvd hBez hcprop
      u0 hΔ0 hc0 f0 g0 hf0_over hg0_over
    exact curveConn_trans (curveConn_trans hconn_f hconn_0) (curveConn_symm hconn_g)

/-! ### Section 6: Universe lift and final theorem -/

private theorem main_proof :
    ∀ (A : Type u) [CommRing A] [Algebra ℂ A],
      (Algebra.FiniteType ℂ A → HasExactlyTwoIdempotents A →
        ∀ (f g : A →ₐ[ℂ] ℂ),
          ∃ (C : Type u) (_ : CommRing C) (_ : Algebra ℂ C),
            Algebra.FiniteType ℂ C ∧ HasExactlyTwoIdempotents C ∧ ringKrullDim C = 1 ∧
              ∃ (c : A →ₐ[ℂ] C) (f' g' : C →ₐ[ℂ] ℂ),
                f'.comp c = f ∧ g'.comp c = g) := by
  intro A _ _ hft hid f g
  obtain ⟨m, π, hπ_surj⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'').mp hft
  let A0 : Type := MvPolynomial (Fin m) ℂ ⧸ RingHom.ker π.toRingHom
  let eA : A0 ≃ₐ[ℂ] A := Ideal.quotientKerAlgEquivOfSurjective hπ_surj
  have hft0 : Algebra.FiniteType ℂ A0 :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ _) Ideal.Quotient.mk_surjective
  have hid0 : HasExactlyTwoIdempotents A0 :=
    hasExactlyTwoIdempotents_of_ringEquiv eA.symm.toRingEquiv hid
  obtain ⟨C0, hC0R, hC0A, hftC0, hidC0, hdimC0, c0, f0', g0', hf0', hg0'⟩ :=
    curveConn_of_domains curveConn_domain A0 hft0 hid0 (f.comp eA.toAlgHom) (g.comp eA.toAlgHom)
  let _ : CommRing C0 := hC0R
  let _ : Algebra ℂ C0 := hC0A
  let C : Type u := ULift.{u} C0
  let eC : C ≃ₐ[ℂ] C0 :=
    { toFun := ULift.down
      invFun := ULift.up
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hftC : Algebra.FiniteType ℂ C := Algebra.FiniteType.of_surjective eC.symm.toAlgHom eC.symm.surjective
  have hidC : HasExactlyTwoIdempotents C := hasExactlyTwoIdempotents_of_ringEquiv eC.symm.toRingEquiv hidC0
  have hdimC : ringKrullDim C = 1 := by
    rw [ringKrullDim_eq_of_ringEquiv eC.toRingEquiv, hdimC0]
  let c : A →ₐ[ℂ] C := eC.symm.toAlgHom.comp (c0.comp eA.symm.toAlgHom)
  let f' : C →ₐ[ℂ] ℂ := f0'.comp eC.toAlgHom
  let g' : C →ₐ[ℂ] ℂ := g0'.comp eC.toAlgHom
  refine ⟨C, inferInstance, inferInstance, hftC, hidC, hdimC, c, f', g', ?_, ?_⟩
  · ext a
    change f0' (eC (eC.symm (c0 (eA.symm a)))) = f a
    rw [eC.apply_symm_apply]
    have h1 := AlgHom.congr_fun hf0' (eA.symm a)
    change f0' (c0 (eA.symm a)) = f (eA (eA.symm a)) at h1
    rw [h1, eA.apply_symm_apply]
  · ext a
    change g0' (eC (eC.symm (c0 (eA.symm a)))) = g a
    rw [eC.apply_symm_apply]
    have h1 := AlgHom.congr_fun hg0' (eA.symm a)
    change g0' (c0 (eA.symm a)) = g (eA (eA.symm a)) at h1
    rw [h1, eA.apply_symm_apply]

end Mo320149Proof

theorem OMA.solution : type_of% @OMA.S_mo_320149.main := Mo320149Proof.main_proof

import OMAReductions.R_arxiv_2608_17771_R1
import Mathlib

/-!
# Proof of `arxiv-2608.17771.R1.H3`

Credit:
- Problem statement `OMA.S_arxiv_2608_17771` from Yuxin Lin,
  *A $k$-Dimensional Version of the Largest Intersection Problem*, arXiv:2608.17771 (2026).
- Reduction `OMA.R_arxiv_2608_17771_R1` (Vaios Laschos) and proved degree-1 siblings
  `H1` (lotka) and `H2` (Dmitry Golubev / `@lastguru-net`).
- Attainment construction (Section 3): Yuxin Lin, arXiv:2608.17771, Section 4 / Proposition 4.1.
- Unrestricted / hypersurface affine upper bound (`k + 1 = m`, Section 4):
  P. Heijnen and R. Pellikaan (1998), P. Beelen and M. Datta (FFA 2018, arXiv:1706.02114),
  and G. F. Clements and B. Lindström (JCT 1969).
- Complete-intersection affine upper bound (`r = m - k`, Section 5):
  G. Lachaud and R. Rolland (JPAA 2015, arXiv:1405.3027, Corollary 2.2), proved here
  via homogenization, Hilbert polynomials of homogeneous ideals, Noether normalization,
  and Krull's principal ideal theorem.
-/

namespace OMA.AffineLargestIntersectionH3

open OMA.S_arxiv_2608_17771 MvPolynomial
open scoped BigOperators Classical

/-! ## Section 1: Lexicographic order, `omegaSet`, `exponentBox`, and `predictedMaximum` -/

private theorem lexGreater_irrefl {m d : ℕ} (a : Exponents m d) : ¬ lexGreater a a := by
  rintro ⟨j, -, hlt⟩
  exact lt_irrefl _ hlt

private theorem lexGreater_trans {m d : ℕ} {a b c : Exponents m d}
    (hab : lexGreater a b) (hbc : lexGreater b c) : lexGreater a c := by
  rcases hab with ⟨j₁, heq₁, hlt₁⟩
  rcases hbc with ⟨j₂, heq₂, hlt₂⟩
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · refine ⟨j₁, fun i hi => ?_, ?_⟩
    · rw [heq₁ i hi, heq₂ i (lt_trans hi hlt)]
    · rw [← heq₂ j₁ hlt]; exact hlt₁
  · refine ⟨j₁, fun i hi => ?_, lt_trans hlt₂ hlt₁⟩
    rw [heq₁ i hi, heq₂ i hi]
  · refine ⟨j₂, fun i hi => ?_, ?_⟩
    · rw [heq₁ i (lt_trans hi hgt), heq₂ i hi]
    · rw [heq₁ j₂ hgt]; exact hlt₂

private theorem lexGreater_trichotomy {m d : ℕ} (a b : Exponents m d) :
    lexGreater a b ∨ a = b ∨ lexGreater b a := by
  classical
  by_cases h : ∃ j : Fin m, a j ≠ b j
  · let S : Finset (Fin m) := Finset.univ.filter fun j => a j ≠ b j
    have hS : S.Nonempty := by
      rcases h with ⟨j, hj⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let j₀ := S.min' hS
    have hj₀_mem : j₀ ∈ S := Finset.min'_mem S hS
    have hj₀_ne : a j₀ ≠ b j₀ := (Finset.mem_filter.mp hj₀_mem).2
    have hpre : ∀ i : Fin m, i < j₀ → a i = b i := by
      intro i hi
      by_contra hne
      have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      exact not_le.mpr hi (Finset.min'_le S i hiS)
    rcases lt_or_gt_of_ne hj₀_ne with hlt | hgt
    · exact Or.inr (Or.inr ⟨j₀, fun i hi => (hpre i hi).symm, hlt⟩)
    · exact Or.inl ⟨j₀, hpre, hgt⟩
  · push Not at h
    exact Or.inr (Or.inl (funext h))

private theorem lexGreater_asymm {m d : ℕ} {a b : Exponents m d}
    (h : lexGreater a b) : ¬ lexGreater b a :=
  fun h' => lexGreater_irrefl a (lexGreater_trans h h')

/-- Generic rank bijection on any finite set equipped with a strict total order. -/
private theorem existsUnique_rank_of_strictTotalOrder {α : Type*} [DecidableEq α]
    (gt : α → α → Prop) [DecidableRel gt]
    (hirr : ∀ a, ¬ gt a a)
    (htrans : ∀ {a b c}, gt a b → gt b c → gt a c)
    (htrich : ∀ a b, gt a b ∨ a = b ∨ gt b a)
    (A : Finset α) {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ A.card) :
    ∃! a ∈ A, (A.filter fun b => gt b a).card + 1 = s := by
  let rank : α → ℕ := fun a => (A.filter fun b => gt b a).card
  have hinj : Set.InjOn rank (A : Set α) := by
    intro a ha b hb hr
    rcases htrich a b with hgt | rfl | hlt
    · exfalso
      have hsub : (A.filter fun x => gt x a) ⊂ (A.filter fun x => gt x b) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx => ?_, fun heq => ?_⟩
        · rw [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, htrans hx.2 hgt⟩
        · have ha_in : a ∈ A.filter fun x => gt x b :=
            Finset.mem_filter.mpr ⟨ha, hgt⟩
          rw [← heq, Finset.mem_filter] at ha_in
          exact hirr a ha_in.2
      have hlt_card := Finset.card_lt_card hsub
      exact (ne_of_lt hlt_card) hr
    · rfl
    · exfalso
      have hsub : (A.filter fun x => gt x b) ⊂ (A.filter fun x => gt x a) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx => ?_, fun heq => ?_⟩
        · rw [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, htrans hx.2 hlt⟩
        · have hb_in : b ∈ A.filter fun x => gt x a :=
            Finset.mem_filter.mpr ⟨hb, hlt⟩
          rw [← heq, Finset.mem_filter] at hb_in
          exact hirr b hb_in.2
      have hlt_card := Finset.card_lt_card hsub
      exact (ne_of_lt hlt_card) hr.symm
  have hlt_card : ∀ a ∈ A, rank a < A.card := by
    intro a ha
    have hsub : (A.filter fun x => gt x a) ⊂ A := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
      have : a ∈ A.filter fun x => gt x a := heq.symm ▸ ha
      exact hirr a (Finset.mem_filter.mp this).2
    exact Finset.card_lt_card hsub
  have himg_sub : A.image rank ⊆ Finset.range A.card := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨a, ha, rfl⟩
    exact Finset.mem_range.mpr (hlt_card a ha)
  have himg_eq : A.image rank = Finset.range A.card := by
    apply Finset.eq_of_subset_of_card_le himg_sub
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hs_mem : s - 1 ∈ A.image rank := by
    rw [himg_eq, Finset.mem_range]; omega
  rcases Finset.mem_image.mp hs_mem with ⟨a₀, ha₀, hr₀⟩
  have hr₀' : (A.filter fun b => gt b a₀).card = s - 1 := hr₀
  refine ⟨a₀, ⟨ha₀, by omega⟩, ?_⟩
  rintro a ⟨ha, hra⟩
  have hra' : rank a = rank a₀ := by
    change (A.filter fun b => gt b a).card = (A.filter fun b => gt b a₀).card
    omega
  exact hinj ha ha₀ hra'

private noncomputable def omegaSet (m d : ℕ) : Finset (Exponents m d) := by
  classical
  exact Finset.univ.filter fun a => (∑ j : Fin m, (a j).val) ≤ d

private theorem sum_choose_add (m d : ℕ) :
    ∑ t ∈ Finset.range (d + 1), Nat.choose (m + t) t = Nat.choose (m + 1 + d) d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : m + (d + 1) = m + 1 + d := by omega
    have h2 : m + 1 + (d + 1) = (m + 1 + d) + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ]

private theorem card_omegaSet (m d : ℕ) :
    (omegaSet m d).card = Nat.choose (m + d) d := by
  classical
  induction m generalizing d with
  | zero =>
    have hcard : (omegaSet 0 d).card = 1 := by
      have : omegaSet 0 d = Finset.univ := by
        ext a; simp [omegaSet]
      rw [this, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      simp
    simp [hcard]
  | succ m ih =>
    have hpart : (omegaSet (m + 1) d).card =
        ∑ c ∈ Finset.range (d + 1),
          ((omegaSet (m + 1) d).filter fun a => (a 0).val = c).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext a
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        exact ⟨fun ha => ⟨(a 0).val, (a 0).isLt, ha, rfl⟩, fun ⟨_, _, ha, _⟩ => ha⟩
      · intro c₁ _ c₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro a ha₁ ha₂
        exact hne ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2)
    rw [hpart]
    have hslice : ∀ c ∈ Finset.range (d + 1),
        ((omegaSet (m + 1) d).filter fun a => (a 0).val = c).card =
          (omegaSet m (d - c)).card := by
      intro c hc
      have hcd : c ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
      refine Finset.card_bij
        (fun a ha => fun j : Fin m =>
          ⟨(a j.succ).val, by
            have hmem := (Finset.mem_filter.mp ha).1
            have h0 := (Finset.mem_filter.mp ha).2
            have hsum := (Finset.mem_filter.mp hmem).2
            rw [Fin.sum_univ_succ] at hsum
            have hle : (a j.succ).val ≤ ∑ i : Fin m, (a i.succ).val :=
              Finset.single_le_sum (f := fun i : Fin m => (a i.succ).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
            omega⟩)
        ?_ ?_ ?_
      · intro a ha
        have hmem := (Finset.mem_filter.mp ha).1
        have h0 := (Finset.mem_filter.mp ha).2
        have hsum := (Finset.mem_filter.mp hmem).2
        rw [Fin.sum_univ_succ] at hsum
        simp only [omegaSet, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro a₁ ha₁ a₂ ha₂ heq
        have h0₁ := (Finset.mem_filter.mp ha₁).2
        have h0₂ := (Finset.mem_filter.mp ha₂).2
        funext i
        refine Fin.cases ?_ ?_ i
        · exact Fin.ext (h0₁.trans h0₂.symm)
        · intro j
          have := congrFun heq j
          exact Fin.ext (congrArg (Fin.val : Fin (d - c + 1) → ℕ) this)
      · intro b hb
        have hb_sum : (∑ j : Fin m, (b j).val) ≤ d - c :=
          (Finset.mem_filter.mp hb).2
        let a : Exponents (m + 1) d :=
          Fin.cases ⟨c, by omega⟩ (fun j => ⟨(b j).val, by have := (b j).isLt; omega⟩)
        refine ⟨a, ?_, ?_⟩
        · simp only [Finset.mem_filter, omegaSet, Finset.mem_univ, true_and]
          refine ⟨?_, by simp [a]⟩
          rw [Fin.sum_univ_succ]
          simp only [a, Fin.cases_zero, Fin.cases_succ]
          omega
        · funext j
          apply Fin.ext
          simp [a]
    rw [Finset.sum_congr rfl hslice]
    simp_rw [ih]
    have href : ∑ c ∈ Finset.range (d + 1), Nat.choose (m + (d - c)) (d - c) =
        ∑ t ∈ Finset.range (d + 1), Nat.choose (m + t) t := by
      simpa using Finset.sum_range_reflect (fun t => Nat.choose (m + t) t) (d + 1)
    rw [href, sum_choose_add]

private def pureExp {m d : ℕ} (j : Fin m) : Exponents m d :=
  fun i => if i = j then ⟨d, Nat.lt_succ_self d⟩ else 0

private theorem pureExp_injective {m d : ℕ} (hd : 0 < d) :
    Function.Injective (pureExp (m := m) (d := d)) := by
  intro i j h
  have := congrArg (fun f : Exponents m d => (f i).val) h
  simp only [pureExp, ↓reduceIte] at this
  by_contra hne
  simp only [hne, ↓reduceIte, Fin.val_zero] at this
  omega

private theorem pureExp_mem_omegaSet {m d : ℕ} (j : Fin m) :
    pureExp (d := d) j ∈ omegaSet m d := by
  classical
  simp only [omegaSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Finset.sum_eq_single j]
  · simp [pureExp]
  · intro i _ hi
    simp [pureExp, hi]
  · simp

private theorem mem_omegaSet_not_mem_exponentBox_iff {m d k : ℕ} (hd : 0 < d)
    {a : Exponents m d} (ha : a ∈ omegaSet m d) :
    a ∉ exponentBox m d k ↔ ∃ j : Fin m, j.val < m - k ∧ a = pureExp j := by
  classical
  have hsum : (∑ i : Fin m, (a i).val) ≤ d := (Finset.mem_filter.mp ha).2
  simp only [exponentBox, Finset.mem_filter, Finset.mem_univ, true_and, hsum, true_and,
    not_forall, not_lt]
  constructor
  · rintro ⟨j, hj, hge⟩
    have hj_eq : (a j).val = d := by have := (a j).isLt; omega
    refine ⟨j, hj, ?_⟩
    funext i
    apply Fin.ext
    by_cases hij : i = j
    · subst hij; simp [pureExp, hj_eq]
    · simp only [pureExp, hij, ↓reduceIte, Fin.val_zero]
      have hpair : (a i).val + (a j).val ≤ ∑ t : Fin m, (a t).val := by
        rw [← Finset.sum_pair (f := fun t : Fin m => (a t).val) hij]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      omega
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, by simp [pureExp]⟩

private noncomputable def pureExpSet (m d k : ℕ) : Finset (Exponents m d) := by
  classical
  exact (Finset.univ.filter fun j : Fin m => j.val < m - k).image (pureExp (d := d))

private theorem card_pureExpSet {m d k : ℕ} (hd : 0 < d) (hkm : k < m) :
    (pureExpSet m d k).card = m - k := by
  classical
  unfold pureExpSet
  rw [Finset.card_image_of_injective _ (pureExp_injective hd)]
  have hbij : (Finset.univ.filter fun j : Fin m => j.val < m - k).card = (Finset.range (m - k)).card := by
    refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
    · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    · intro j₁ _ j₂ _ h; exact Fin.ext h
    · intro n hn
      have hlt : n < m - k := Finset.mem_range.mp hn
      exact ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
  rw [hbij, Finset.card_range]

private theorem exponentBox_eq_sdiff {m d k : ℕ} (hd : 0 < d) :
    exponentBox m d k = omegaSet m d \ pureExpSet m d k := by
  classical
  ext a
  simp only [Finset.mem_sdiff, pureExpSet, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · intro ha
    have hsum : (∑ j : Fin m, (a j).val) ≤ d := (Finset.mem_filter.mp ha).2.1
    have hom : a ∈ omegaSet m d := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum⟩
    refine ⟨hom, ?_⟩
    rintro ⟨j, hj, rfl⟩
    have := (Finset.mem_filter.mp ha).2.2 j hj
    simp [pureExp] at this
  · rintro ⟨hom, hnot⟩
    by_contra hne
    obtain ⟨j, hj, rfl⟩ := (mem_omegaSet_not_mem_exponentBox_iff hd hom).mp hne
    exact hnot ⟨j, hj, rfl⟩

private theorem card_exponentBox {m d k : ℕ} (hd : 0 < d) (hkm : k < m) :
    (exponentBox m d k).card = Nat.choose (m + d) d - (m - k) := by
  classical
  have hsub : pureExpSet m d k ⊆ omegaSet m d := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨j, _, rfl⟩
    exact pureExp_mem_omegaSet j
  rw [exponentBox_eq_sdiff hd, Finset.card_sdiff_of_subset hsub, card_omegaSet, card_pureExpSet hd hkm]

private theorem predictedMaximum_eq_of_gt {d m k r q : ℕ} (hd : 0 < d) (hkm : k < m)
    (hkr : m - k < r) (hr : r ≤ Nat.choose (m + d) d) :
    ∃ α ∈ exponentBox m d k,
      ((exponentBox m d k).filter fun b => lexGreater b α).card + 1 = r - (m - k) ∧
      predictedMaximum d m k r q = mixedRadixValue k q α := by
  classical
  have hcard : (exponentBox m d k).card = Nat.choose (m + d) d - (m - k) :=
    card_exponentBox hd hkm
  have hs1 : 1 ≤ r - (m - k) := by omega
  have hs2 : r - (m - k) ≤ (exponentBox m d k).card := by omega
  obtain ⟨α, ⟨hα_mem, hα_rank⟩, hα_uniq⟩ :=
    existsUnique_rank_of_strictTotalOrder (lexGreater (m := m) (d := d))
      lexGreater_irrefl lexGreater_trans lexGreater_trichotomy (exponentBox m d k) hs1 hs2
  refine ⟨α, hα_mem, hα_rank, ?_⟩
  unfold predictedMaximum
  rw [if_neg (by omega)]
  have hfilt :
      ((exponentBox m d k).filter fun a =>
        ((exponentBox m d k).filter fun b => lexGreater b a).card + 1 = r - (m - k)) = {α} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨ha, hr_a⟩
      exact hα_uniq a ⟨ha, by convert hr_a⟩
    · rintro rfl
      exact ⟨hα_mem, by convert hα_rank⟩
  convert Finset.sum_singleton (mixedRadixValue k q) α using 2

/-! ## Section 2: Krull dimension for integral extensions and monic polynomial quotients -/

private theorem ringKrullDim_le_of_isIntegral {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] :
    ringKrullDim S ≤ ringKrullDim R := by
  unfold ringKrullDim
  refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S)) ?_
  intro p q hpq
  change p.asIdeal.comap (algebraMap R S) < q.asIdeal.comap (algebraMap R S)
  exact Ideal.IsIntegral.comap_lt_comap hpq

private theorem ringKrullDim_eq_of_isIntegral_of_injective {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] (hinj : Function.Injective (algebraMap R S)) :
    ringKrullDim S = ringKrullDim R := by
  apply le_antisymm ringKrullDim_le_of_isIntegral
  unfold ringKrullDim Order.krullDim
  apply iSup_le
  intro l
  have hker : RingHom.ker (algebraMap R S) ≤ (RelSeries.head l).asIdeal := by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]
    exact bot_le
  obtain ⟨P, -, hP_prime, hP_comap⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (RelSeries.head l).asIdeal (⊥ : Ideal S)
      (by rw [← RingHom.ker_eq_comap_bot]; exact hker)
  haveI : P.IsPrime := hP_prime
  haveI : P.LiesOver (RelSeries.head l).asIdeal := ⟨hP_comap.symm⟩
  obtain ⟨L, hL_len, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
  rw [← hL_len]
  exact le_iSup (fun p : LTSeries (PrimeSpectrum S) => (p.length : WithBot ℕ∞)) L

private theorem ringKrullDim_quotient_le_of_monic {K : Type} [Field K] {m k : ℕ}
    (hkm : k ≤ m) (I : Ideal (MvPolynomial (Fin m) K))
    (hmon : ∀ j : Fin m, j.val < m - k →
      ∃ p : Polynomial K, p.Monic ∧ Polynomial.aeval (X j : MvPolynomial (Fin m) K) p ∈ I) :
    ringKrullDim (MvPolynomial (Fin m) K ⧸ I) ≤ ((k : ℕ∞) : WithBot ℕ∞) := by
  let Q := MvPolynomial (Fin m) K ⧸ I
  let mk : MvPolynomial (Fin m) K →ₐ[K] Q := Ideal.Quotient.mkₐ K I
  let tailIdx : Fin k → Fin m := fun t => ⟨m - k + t.val, by omega⟩
  let φ : MvPolynomial (Fin k) K →ₐ[K] Q := MvPolynomial.aeval fun t => mk (X (tailIdx t))
  let B : Subalgebra K Q := φ.range
  have hgen_int : ∀ j : Fin m, IsIntegral B (mk (X j)) := by
    intro j
    by_cases hj : j.val < m - k
    · obtain ⟨p, hp_mon, hp_mem⟩ := hmon j hj
      have hintK : IsIntegral K (mk (X j)) := by
        refine ⟨p, hp_mon, ?_⟩
        have hcomp : Polynomial.eval₂ (algebraMap K Q) (mk (X j)) p =
            mk (Polynomial.aeval (X j : MvPolynomial (Fin m) K) p) := by
          rw [← Polynomial.aeval_def, Polynomial.aeval_algHom_apply]
        rw [hcomp]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hp_mem
      exact IsIntegral.tower_top (R := K) (A := B) hintK
    · have hmem : mk (X j) ∈ B := by
        refine ⟨X ⟨j.val - (m - k), by omega⟩, ?_⟩
        have hidx : tailIdx ⟨j.val - (m - k), by omega⟩ = j := Fin.ext (by dsimp [tailIdx]; omega)
        simp [φ, hidx]
      exact isIntegral_algebraMap (x := (⟨mk (X j), hmem⟩ : B))
  let s : Set Q := Set.range (fun j : Fin m => mk (X j))
  have hs_fin : s.Finite := Set.finite_range _
  have hs_int : ∀ x ∈ s, IsIntegral B x := by
    rintro _ ⟨j, rfl⟩
    exact hgen_int j
  haveI : Module.Finite B (Algebra.adjoin B s) :=
    Algebra.finite_adjoin_of_finite_of_isIntegral hs_fin hs_int
  have htop : Algebra.adjoin B s = ⊤ := by
    rw [eq_top_iff]
    intro q _
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective K I q
    have hKsub : (⊤ : Subalgebra K (MvPolynomial (Fin m) K)) ≤
        ((Algebra.adjoin B s).restrictScalars K).comap mk := by
      rw [← MvPolynomial.adjoin_range_X]
      refine Algebra.adjoin_le ?_
      rintro _ ⟨j, rfl⟩
      exact Algebra.subset_adjoin ⟨j, rfl⟩
    exact hKsub (trivial : f ∈ (⊤ : Subalgebra K (MvPolynomial (Fin m) K)))
  have : Algebra.IsIntegral B Q := by
    constructor
    intro q
    have hq : q ∈ Algebra.adjoin B s := htop ▸ (trivial : q ∈ (⊤ : Subalgebra B Q))
    have h1 : IsIntegral B (⟨q, hq⟩ : Algebra.adjoin B s) :=
      IsIntegral.of_finite B (⟨q, hq⟩ : Algebra.adjoin B s)
    obtain ⟨p, hp_mon, hp_eval⟩ := h1
    refine ⟨p, hp_mon, ?_⟩
    have := congrArg (Algebra.adjoin B s).val hp_eval
    simpa [Polynomial.hom_eval₂] using this
  have hle1 : ringKrullDim Q ≤ ringKrullDim B := ringKrullDim_le_of_isIntegral (R := B) (S := Q)
  have hsurj : Function.Surjective (φ.rangeRestrict : MvPolynomial (Fin k) K →+* B) :=
    AlgHom.rangeRestrict_surjective φ
  have hle2 : ringKrullDim B ≤ ringKrullDim (MvPolynomial (Fin k) K) :=
    ringKrullDim_le_of_surjective _ hsurj
  have hdim : ringKrullDim (MvPolynomial (Fin k) K) = ((k : ℕ∞) : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]
    simp
  exact (hle1.trans hle2).trans_eq hdim

/-! ## Section 3: Attainment (`∃ f, IsAdmissible d k f ∧ rationalPointCount f = predictedMaximum`) -/

private def HasCoordLead {K : Type} [Field K] {m : ℕ}
    (p : MvPolynomial (Fin m) K) (e : Fin m →₀ ℕ) : Prop :=
  p.coeff e = 1 ∧ ∀ γ ∈ p.support, γ ≤ e

private theorem hasCoordLead_one {K : Type} [Field K] {m : ℕ} :
    HasCoordLead (1 : MvPolynomial (Fin m) K) 0 := by
  refine ⟨by simp, fun γ hγ => ?_⟩
  rw [MvPolynomial.support_one, Finset.mem_singleton] at hγ
  exact hγ.le

private theorem hasCoordLead_X_sub_C {K : Type} [Field K] {m : ℕ} (j : Fin m) (c : K) :
    HasCoordLead (X j - C c : MvPolynomial (Fin m) K) (Finsupp.single j 1) := by
  refine ⟨?_, ?_⟩
  · have hne : (Finsupp.single j 1 : Fin m →₀ ℕ) ≠ 0 :=
      Finsupp.single_ne_zero.mpr one_ne_zero
    simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C, hne.symm]
  · intro γ hγ
    rw [MvPolynomial.mem_support_iff] at hγ
    by_cases h1 : γ = Finsupp.single j 1
    · exact h1.le
    · by_cases h0 : γ = 0
      · subst h0; exact zero_le
      · exfalso
        have hX : (X j : MvPolynomial (Fin m) K).coeff γ = 0 := by
          simp [MvPolynomial.coeff_X, Ne.symm h1]
        have hC : (C c : MvPolynomial (Fin m) K).coeff γ = 0 := by
          simp [MvPolynomial.coeff_C, Ne.symm h0]
        simp [hX, hC] at hγ

private theorem hasCoordLead_X {K : Type} [Field K] {m : ℕ} (j : Fin m) :
    HasCoordLead (X j : MvPolynomial (Fin m) K) (Finsupp.single j 1) := by
  simpa using hasCoordLead_X_sub_C (K := K) j 0

private theorem hasCoordLead_mul {K : Type} [Field K] {m : ℕ}
    {p q : MvPolynomial (Fin m) K} {e₁ e₂ : Fin m →₀ ℕ}
    (hp : HasCoordLead p e₁) (hq : HasCoordLead q e₂) :
    HasCoordLead (p * q) (e₁ + e₂) := by
  classical
  refine ⟨?_, ?_⟩
  · rw [MvPolynomial.coeff_mul]
    rw [Finset.sum_eq_single (e₁, e₂)]
    · rw [hp.1, hq.1, mul_one]
    · intro ab hab hne
      have hsum : ab.1 + ab.2 = e₁ + e₂ := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      by_cases h1 : ab.1 ∈ p.support
      · by_cases h2 : ab.2 ∈ q.support
        · exfalso
          have hle1 : ab.1 ≤ e₁ := hp.2 ab.1 h1
          have hle2 : ab.2 ≤ e₂ := hq.2 ab.2 h2
          have heq1 : ab.1 = e₁ := by
            ext i
            have hi := congrArg (fun f : Fin m →₀ ℕ => f i) hsum
            simp only [Finsupp.coe_add, Pi.add_apply] at hi
            have := hle1 i; have := hle2 i; omega
          have heq2 : ab.2 = e₂ := by
            ext i
            have hi := congrArg (fun f : Fin m →₀ ℕ => f i) hsum
            simp only [Finsupp.coe_add, Pi.add_apply] at hi
            have := hle1 i; have := hle2 i; omega
          exact hne (Prod.ext heq1 heq2)
        · rw [MvPolynomial.notMem_support_iff.mp h2, mul_zero]
      · rw [MvPolynomial.notMem_support_iff.mp h1, zero_mul]
    · intro hnot
      exact False.elim (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl))
  · intro γ hγ
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hγ
    obtain ⟨ab, hab, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hγ
    have h1 : ab.1 ∈ p.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hnz)
    have h2 : ab.2 ∈ q.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hnz)
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hab]
    exact add_le_add (hp.2 ab.1 h1) (hq.2 ab.2 h2)

private theorem hasCoordLead_prod {K : Type} [Field K] {m : ℕ} {ι : Type*}
    (s : Finset ι) (p : ι → MvPolynomial (Fin m) K) (e : ι → (Fin m →₀ ℕ))
    (h : ∀ i ∈ s, HasCoordLead (p i) (e i)) :
    HasCoordLead (∏ i ∈ s, p i) (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasCoordLead_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact hasCoordLead_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem hasCoordLead_X_pow {K : Type} [Field K] {m : ℕ} (j : Fin m) (n : ℕ) :
    HasCoordLead ((X j : MvPolynomial (Fin m) K) ^ n) (Finsupp.single j n) := by
  induction n with
  | zero => simpa using hasCoordLead_one
  | succ n ih =>
    rw [pow_succ, show Finsupp.single j (n + 1) = Finsupp.single j n + Finsupp.single j 1 by
      rw [← Finsupp.single_add]]
    exact hasCoordLead_mul ih (hasCoordLead_X j)

private noncomputable def expToFinsupp {m d : ℕ} (a : Exponents m d) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (a i).val

private theorem expToFinsupp_apply {m d : ℕ} (a : Exponents m d) (i : Fin m) :
    expToFinsupp a i = (a i).val := rfl

private theorem linearIndependent_of_hasCoordLead {K : Type} [Field K] {m d : ℕ}
    {S : Finset (Exponents m d)} (p : Exponents m d → MvPolynomial (Fin m) K)
    (hlead : ∀ β ∈ S, HasCoordLead (p β) (expToFinsupp β)) :
    LinearIndependent K (fun s : S => p s.1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  let T : Finset (Exponents m d) := S.filter fun β => ∃ h : β ∈ S, c ⟨β, h⟩ ≠ 0
  have hT : T.Nonempty := by
    rcases hne with ⟨⟨β, hβ⟩, hcnz⟩
    exact ⟨β, Finset.mem_filter.mpr ⟨hβ, hβ, hcnz⟩⟩
  -- Pick the lex-greatest element of T
  have hex_max : ∃ β₀ ∈ T, ∀ β ∈ T, β ≠ β₀ → lexGreater β₀ β := by
    obtain ⟨β₀, ⟨hβ₀, hr⟩, -⟩ :=
      existsUnique_rank_of_strictTotalOrder (lexGreater (m := m) (d := d))
        lexGreater_irrefl lexGreater_trans lexGreater_trichotomy T
        (le_refl 1) (Finset.card_pos.mpr hT)
    refine ⟨β₀, hβ₀, fun β hβ hne' => ?_⟩
    rcases lexGreater_trichotomy β₀ β with hgt | rfl | hlt
    · exact hgt
    · exact False.elim (hne' rfl)
    · exfalso
      have hcard0 : (T.filter fun b => lexGreater b β₀).card = 0 := by omega
      have : β ∈ T.filter fun b => lexGreater b β₀ := Finset.mem_filter.mpr ⟨hβ, hlt⟩
      exact Finset.card_ne_zero_of_mem this hcard0
  obtain ⟨β₀, hβ₀T, hmax⟩ := hex_max
  have hβ₀S : β₀ ∈ S := (Finset.mem_filter.mp hβ₀T).1
  have hc₀ : c ⟨β₀, hβ₀S⟩ ≠ 0 := by
    obtain ⟨h', hnz⟩ := (Finset.mem_filter.mp hβ₀T).2
    exact hnz
  have hcoeff := congrArg (MvPolynomial.coeff (expToFinsupp β₀)) hc
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single (⟨β₀, hβ₀S⟩ : S)] at hcoeff
  · rw [(hlead β₀ hβ₀S).1, mul_one] at hcoeff
    exact hc₀ hcoeff
  · intro x _ hxne
    by_cases hcx : c x = 0
    · simp [hcx]
    · have hxT : x.1 ∈ T := Finset.mem_filter.mpr ⟨x.2, x.2, hcx⟩
      have hgt : lexGreater β₀ x.1 := hmax x.1 hxT (fun h => hxne (Subtype.ext h))
      have hnot_le : ¬ expToFinsupp β₀ ≤ expToFinsupp x.1 := by
        intro hle
        rcases hgt with ⟨j, -, hlt⟩
        have := hle j
        simp only [expToFinsupp_apply] at this
        have : (x.1 j).val < (β₀ j).val := hlt
        omega
      have hzero : (p x.1).coeff (expToFinsupp β₀) = 0 := by
        by_contra hnz
        exact hnot_le ((hlead x.1 x.2).2 _ (MvPolynomial.mem_support_iff.mpr hnz))
      rw [hzero, mul_zero]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

private theorem exists_distinct_with_last_zero {K : Type} [Field K] [Fintype K] {d : ℕ}
    (hd : 1 ≤ d) (hq : d + 1 ≤ Fintype.card K) :
    ∃ a : Fin d → K, Function.Injective a ∧ a ⟨d - 1, by omega⟩ = 0 := by
  classical
  let nz : Finset K := Finset.univ.erase 0
  have hnz_card : d - 1 ≤ nz.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
    omega
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hnz_card
  let e : Fin (d - 1) ≃ s := (Fintype.equivFinOfCardEq (by simp [hs_card])).symm
  let a : Fin d → K := fun t =>
    if h : t.val < d - 1 then (e ⟨t.val, h⟩).1 else 0
  refine ⟨a, ?_, ?_⟩
  · intro t₁ t₂ heq
    by_cases h1 : t₁.val < d - 1 <;> by_cases h2 : t₂.val < d - 1
    · simp only [a, dif_pos h1, dif_pos h2] at heq
      have := e.injective (Subtype.ext heq)
      exact Fin.ext (congrArg (Fin.val : Fin (d - 1) → ℕ) this)
    · exfalso
      simp only [a, dif_pos h1, dif_neg h2] at heq
      have hmem : (e ⟨t₁.val, h1⟩).1 ∈ nz := hs_sub (e ⟨t₁.val, h1⟩).2
      rw [heq] at hmem
      exact (Finset.mem_erase.mp hmem).1 rfl
    · exfalso
      simp only [a, dif_neg h1, dif_pos h2] at heq
      have hmem : (e ⟨t₂.val, h2⟩).1 ∈ nz := hs_sub (e ⟨t₂.val, h2⟩).2
      rw [← heq] at hmem
      exact (Finset.mem_erase.mp hmem).1 rfl
    · apply Fin.ext; have := t₁.isLt; have := t₂.isLt; omega
  · simp [a]

/-- Attainment theorem (Yuxin Lin, arXiv:2608.17771, Proposition 4.1). -/
private theorem attainment (K : Type) [Field K] [Fintype K] (d m k r : ℕ)
    (hd : 2 ≤ d) (hkm : k < m) (hkr : m - k ≤ r) (hr : r ≤ Nat.choose (m + d) d)
    (hq : d + 1 ≤ Fintype.card K) :
    ∃ f : Fin r → MvPolynomial (Fin m) K,
      IsAdmissible d k f ∧ rationalPointCount f = predictedMaximum d m k r (Fintype.card K) := by
  classical
  obtain ⟨a, ha_inj, ha_zero⟩ := exists_distinct_with_last_zero (K := K) (by omega : 1 ≤ d) hq
  let fPure : Fin m → MvPolynomial (Fin m) K := fun j => ∏ t : Fin d, (X j - C (a t))
  have hfPure_deg : ∀ j : Fin m, (fPure j).totalDegree ≤ d := by
    intro j
    calc
      (fPure j).totalDegree ≤ ∑ _t : Fin d, (X j - C (a _t) : MvPolynomial (Fin m) K).totalDegree :=
        MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ _t : Fin d, 1 := Finset.sum_le_sum fun t _ => by
        calc
          (X j - C (a t) : MvPolynomial (Fin m) K).totalDegree
              = (X j + C (-a t) : MvPolynomial (Fin m) K).totalDegree := by
                simp [sub_eq_add_neg, map_neg]
          _ ≤ max (X j : MvPolynomial (Fin m) K).totalDegree (C (-a t) : MvPolynomial (Fin m) K).totalDegree :=
                MvPolynomial.totalDegree_add _ _
          _ ≤ 1 := by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
      _ = d := by simp
  have hfPure_lead : ∀ j : Fin m, HasCoordLead (fPure j) (expToFinsupp (pureExp (d := d) j)) := by
    intro j
    have hsum : (∑ _t : Fin d, Finsupp.single j 1) = expToFinsupp (pureExp (d := d) j) := by
      ext i
      simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, expToFinsupp_apply, pureExp]
      by_cases hij : j = i
      · subst hij; simp
      · have hij' : i ≠ j := Ne.symm hij
        simp [hij, hij']
    rw [← hsum]
    exact hasCoordLead_prod Finset.univ (fun t : Fin d => X j - C (a t))
      (fun _ => Finsupp.single j 1) (fun t _ => hasCoordLead_X_sub_C j (a t))
  have hfPure_monic : ∀ j : Fin m,
      ∃ p : Polynomial K, p.Monic ∧ Polynomial.aeval (X j : MvPolynomial (Fin m) K) p = fPure j := by
    intro j
    refine ⟨∏ t : Fin d, (Polynomial.X - Polynomial.C (a t)), ?_, ?_⟩
    · exact Polynomial.monic_prod_of_monic _ _ fun t _ => Polynomial.monic_X_sub_C (a t)
    · simp [fPure, map_prod, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
  have hfPure_eval : ∀ (j : Fin m) (x : Fin m → K),
      MvPolynomial.eval x (fPure j) = 0 ↔ ∃ t : Fin d, x j = a t := by
    intro j x
    simp only [fPure, map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero]
  by_cases hreq : r = m - k
  · -- Case 1: r = m - k (complete intersection of pure univariate polynomials)
    let f : Fin r → MvPolynomial (Fin m) K := fun i => fPure ⟨i.val, by omega⟩
    refine ⟨f, ⟨?_, ?_, ?_⟩, ?_⟩
    · -- Direct proof for f using coeff (d • e_i)
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hcoeff := congrArg (MvPolynomial.coeff (expToFinsupp (pureExp (d := d) ⟨i.val, by omega⟩))) hc
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_zero] at hcoeff
      rw [Finset.sum_eq_single i] at hcoeff
      · rw [(hfPure_lead ⟨i.val, by omega⟩).1, mul_one] at hcoeff
        exact hcoeff
      · intro j _ hji
        have hzero : (f j).coeff (expToFinsupp (pureExp (d := d) ⟨i.val, by omega⟩)) = 0 := by
          by_contra hnz
          have hle := (hfPure_lead ⟨j.val, by omega⟩).2 _ (MvPolynomial.mem_support_iff.mpr hnz)
          have hi_le := hle ⟨i.val, by omega⟩
          have hne : (⟨i.val, by omega⟩ : Fin m) ≠ ⟨j.val, by omega⟩ := by
            intro heq
            exact hji (Fin.ext (show j.val = i.val from (congrArg (Fin.val : Fin m → ℕ) heq).symm))
          simp only [expToFinsupp_apply, pureExp, ↓reduceIte, hne, Fin.val_zero] at hi_le
          omega
        rw [hzero, mul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
    · intro i; exact hfPure_deg ⟨i.val, by omega⟩
    · apply ringKrullDim_quotient_le_of_monic hkm.le
      intro j hj
      obtain ⟨p, hp_mon, hp_eq⟩ := hfPure_monic j
      refine ⟨p, hp_mon, ?_⟩
      rw [hp_eq]
      exact Ideal.subset_span ⟨⟨j.val, by omega⟩, rfl⟩
    · unfold predictedMaximum rationalPointCount
      rw [if_pos hreq]
      let L : Fin m → Finset K := fun j =>
        if j.val < m - k then Finset.univ.image a else Finset.univ
      have hset : (Finset.univ.filter fun x : Fin m → K => ∀ i : Fin r, MvPolynomial.eval x (f i) = 0) =
          Fintype.piFinset L := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
        constructor
        · intro hx j
          dsimp only [L]
          split_ifs with hj
          · rw [Finset.mem_image]
            obtain ⟨t, ht⟩ := (hfPure_eval j x).mp (hx ⟨j.val, by omega⟩)
            exact ⟨t, Finset.mem_univ t, ht.symm⟩
          · exact Finset.mem_univ _
        · intro hx i
          have hj : (⟨i.val, by omega⟩ : Fin m).val < m - k := by have := i.isLt; dsimp only; omega
          have hmem := hx ⟨i.val, by omega⟩
          simp only [L, if_pos hj, Finset.mem_image, Finset.mem_univ, true_and] at hmem
          obtain ⟨t, ht⟩ := hmem
          exact (hfPure_eval _ x).mpr ⟨t, ht.symm⟩
      rw [hset, Fintype.card_piFinset]
      have hLcard : ∀ j : Fin m, (L j).card = if j.val < m - k then d else Fintype.card K := by
        intro j
        dsimp only [L]
        split_ifs
        · rw [Finset.card_image_of_injective _ ha_inj, Finset.card_univ, Fintype.card_fin]
        · rw [Finset.card_univ]
      simp_rw [hLcard]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have hc1 : (Finset.univ.filter fun j : Fin m => j.val < m - k).card = m - k := by
        have hbij : (Finset.univ.filter fun j : Fin m => j.val < m - k).card =
            (Finset.range (m - k)).card := by
          refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
          · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
          · intro j₁ _ j₂ _ h; exact Fin.ext h
          · intro n hn
            exact ⟨⟨n, by have := Finset.mem_range.mp hn; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩
        rw [hbij, Finset.card_range]
      have hc2 : (Finset.univ.filter fun j : Fin m => ¬ j.val < m - k).card = k := by
        have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
          (p := fun j : Fin m => j.val < m - k)
        rw [Finset.card_univ, Fintype.card_fin, hc1] at hadd
        omega
      rw [hc1, hc2]
  · -- Case 2: m - k < r ≤ choose (m + d) d (Yuxin Lin Section 4)
    have hkr_lt : m - k < r := lt_of_le_of_ne hkr (Ne.symm hreq)
    obtain ⟨α, hα_mem, hα_rank, hpred_eq⟩ :=
      predictedMaximum_eq_of_gt (q := Fintype.card K) (by omega : 0 < d) hkm hkr_lt hr
    have hα_sum : (∑ j : Fin m, (α j).val) ≤ d := (Finset.mem_filter.mp hα_mem).2.1
    have hα_lt : ∀ j : Fin m, j.val < m - k → (α j).val < d := (Finset.mem_filter.mp hα_mem).2.2
    let g : Fin m → MvPolynomial (Fin m) K := fun j =>
      ∏ t : Fin (α j).val, (X j - C (a ⟨t.val, by have := (α j).isLt; omega⟩))
    have hg_deg : ∀ j : Fin m, (g j).totalDegree ≤ (α j).val := by
      intro j
      calc
        (g j).totalDegree ≤ ∑ t : Fin (α j).val,
            (X j - C (a ⟨t.val, by have := (α j).isLt; omega⟩) : MvPolynomial (Fin m) K).totalDegree :=
          MvPolynomial.totalDegree_finsetProd _ _
        _ ≤ ∑ _t : Fin (α j).val, 1 := Finset.sum_le_sum fun t _ => by
          calc
            (X j - C (a ⟨t.val, by have := (α j).isLt; omega⟩) : MvPolynomial (Fin m) K).totalDegree
                = (X j + C (-a ⟨t.val, by have := (α j).isLt; omega⟩) : MvPolynomial (Fin m) K).totalDegree := by
                  simp [sub_eq_add_neg, map_neg]
            _ ≤ max (X j : MvPolynomial (Fin m) K).totalDegree
                  (C (-a ⟨t.val, by have := (α j).isLt; omega⟩) : MvPolynomial (Fin m) K).totalDegree :=
                  MvPolynomial.totalDegree_add _ _
            _ ≤ 1 := by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
        _ = (α j).val := by simp
    have hg_lead : ∀ j : Fin m, HasCoordLead (g j) (Finsupp.single j (α j).val) := by
      intro j
      have hsum : (∑ _t : Fin (α j).val, Finsupp.single j 1) = Finsupp.single j (α j).val := by
        ext i; simp [Finsupp.single_apply]
      rw [← hsum]
      exact hasCoordLead_prod Finset.univ _ _ fun t _ => hasCoordLead_X_sub_C j _
    have hg_eval : ∀ (j : Fin m) (x : Fin m → K),
        MvPolynomial.eval x (g j) = 0 ↔ ∃ t : Fin (α j).val, x j = a ⟨t.val, by have := (α j).isLt; omega⟩ := by
      intro j x
      simp only [g, map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
        Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero]
    -- Index set S of leading exponents of size r
    let S : Finset (Exponents m d) :=
      ((exponentBox m d k).filter fun β => β = α ∨ lexGreater β α) ∪ pureExpSet m d k
    have hS_disj : Disjoint ((exponentBox m d k).filter fun β => β = α ∨ lexGreater β α)
        (pureExpSet m d k) := by
      rw [Finset.disjoint_left]
      intro β hβ₁ hβ₂
      have hbox := (Finset.mem_filter.mp hβ₁).1
      rw [exponentBox_eq_sdiff (by omega : 0 < d)] at hbox
      exact (Finset.mem_sdiff.mp hbox).2 hβ₂
    have hS_card : S.card = r := by
      rw [Finset.card_union_of_disjoint hS_disj, card_pureExpSet (by omega : 0 < d) hkm]
      have hfilt_eq :
          ((exponentBox m d k).filter fun β => β = α ∨ lexGreater β α) =
            insert α ((exponentBox m d k).filter fun β => lexGreater β α) := by
        ext β
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hβ, rfl | hgt⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hβ, hgt⟩
        · rintro (rfl | ⟨hβ, hgt⟩)
          · exact ⟨hα_mem, Or.inl rfl⟩
          · exact ⟨hβ, Or.inr hgt⟩
      have hnot : α ∉ (exponentBox m d k).filter fun β => lexGreater β α := by
        simp [lexGreater_irrefl]
      rw [hfilt_eq, Finset.card_insert_of_notMem hnot, hα_rank]
      omega
    have hS_sub_omega : S ⊆ omegaSet m d := by
      intro β hβ
      rcases Finset.mem_union.mp hβ with h1 | h2
      · have hbox := (Finset.mem_filter.mp h1).1
        rw [exponentBox_eq_sdiff (by omega : 0 < d)] at hbox
        exact (Finset.mem_sdiff.mp hbox).1
      · rcases Finset.mem_image.mp h2 with ⟨j, _, rfl⟩
        exact pureExp_mem_omegaSet j
    have hge_mem_S : ∀ β ∈ omegaSet m d, (β = α ∨ lexGreater β α) → β ∈ S := by
      intro β hβ hge
      by_cases hp : β ∈ pureExpSet m d k
      · exact Finset.mem_union_right _ hp
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨by rw [exponentBox_eq_sdiff (by omega : 0 < d)]; exact Finset.mem_sdiff.mpr ⟨hβ, hp⟩, hge⟩)
    -- Predicate marking indices j >= l where l is the first nonzero index of α
    let hasLead : Fin m → Prop := fun j => ∃ i : Fin m, i ≤ j ∧ 0 < (α i).val
    -- Define the basis polynomial for each β ∈ S
    let polyOf : Exponents m d → MvPolynomial (Fin m) K := fun β =>
      if h1 : ∃ j : Fin m, j.val < m - k ∧ hasLead j ∧ β = pureExp (d := d) j then
        fPure (Classical.choose h1)
      else if h2 : lexGreater β α then
        let i := Classical.choose h2
        (∏ t ∈ Finset.univ.filter (fun t : Fin m => t ≤ i), g t) *
          (X i : MvPolynomial (Fin m) K) ^ ((β i).val - (α i).val) *
          (∏ t ∈ Finset.univ.filter (fun t : Fin m => i < t),
            (X t : MvPolynomial (Fin m) K) ^ (β t).val)
      else
        ∏ t : Fin m, g t
    -- Helper: if β ∈ S and ¬ h1 and ¬ h2 then β = α
    have hβ_eq_α : ∀ β ∈ S,
        ¬ (∃ j : Fin m, j.val < m - k ∧ hasLead j ∧ β = pureExp (d := d) j) →
        ¬ lexGreater β α → β = α := by
      intro β hβ h1 h2
      rcases Finset.mem_union.mp hβ with hA | hP
      · rcases (Finset.mem_filter.mp hA).2 with rfl | hgt
        · rfl
        · exact False.elim (h2 hgt)
      · rcases Finset.mem_image.mp hP with ⟨j, hj, rfl⟩
        have hjlt : j.val < m - k := (Finset.mem_filter.mp hj).2
        by_cases hL : hasLead j
        · exact False.elim (h1 ⟨j, hjlt, hL, rfl⟩)
        · -- Every i ≤ j has α i = 0, so pureExp j >_lex α
          exfalso
          apply h2
          refine ⟨j, ?_, ?_⟩
          · intro i hi
            have h0 : (α i).val = 0 := by
              by_contra hpos
              exact hL ⟨i, hi.le, Nat.pos_of_ne_zero hpos⟩
            apply Fin.ext
            simp [pureExp, ne_of_lt hi, h0]
          · have h0 : (α j).val = 0 := by
              by_contra hpos
              exact hL ⟨j, le_rfl, Nat.pos_of_ne_zero hpos⟩
            change (α j).val < (pureExp (d := d) j j).val
            simp [pureExp, h0]; omega
    -- Verify HasCoordLead for every β ∈ S
    have hpoly_lead : ∀ β ∈ S, HasCoordLead (polyOf β) (expToFinsupp β) := by
      intro β hβ
      dsimp only [polyOf]
      split_ifs with h1 h2
      · have hspec := Classical.choose_spec h1
        have hlead := hfPure_lead (Classical.choose h1)
        rwa [← hspec.2.2] at hlead
      · let i := Classical.choose h2
        have hspec : (∀ t : Fin m, t < i → β t = α t) ∧ α i < β i := Classical.choose_spec h2
        have h1' : HasCoordLead (∏ t ∈ Finset.univ.filter (fun t : Fin m => t ≤ i), g t)
            (∑ t ∈ Finset.univ.filter (fun t : Fin m => t ≤ i), Finsupp.single t (α t).val) :=
          hasCoordLead_prod _ _ _ fun t _ => hg_lead t
        have h2' : HasCoordLead ((X i : MvPolynomial (Fin m) K) ^ ((β i).val - (α i).val))
            (Finsupp.single i ((β i).val - (α i).val)) := hasCoordLead_X_pow i _
        have h3' : HasCoordLead
            (∏ t ∈ Finset.univ.filter (fun t : Fin m => i < t),
              (X t : MvPolynomial (Fin m) K) ^ (β t).val)
            (∑ t ∈ Finset.univ.filter (fun t : Fin m => i < t), Finsupp.single t (β t).val) :=
          hasCoordLead_prod _ _ _ fun t _ => hasCoordLead_X_pow t _
        have hprod := hasCoordLead_mul (hasCoordLead_mul h1' h2') h3'
        have hexp :
            (∑ t ∈ Finset.univ.filter (fun t : Fin m => t ≤ i), Finsupp.single t (α t).val) +
              Finsupp.single i ((β i).val - (α i).val) +
              (∑ t ∈ Finset.univ.filter (fun t : Fin m => i < t), Finsupp.single t (β t).val) =
            expToFinsupp β := by
          ext j
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply,
            expToFinsupp_apply]
          rcases lt_trichotomy j i with hlt | heq | hgt
          · have hβj : (β j).val = (α j).val := congrArg Fin.val (hspec.1 j hlt)
            have s1 : (∑ t ∈ Finset.univ.filter (fun t : Fin m => t ≤ i),
                if t = j then (α t).val else 0) = (α j).val := by
              rw [Finset.sum_eq_single j]
              · simp
              · intro t _ htj; simp [htj]
              · intro hnot; exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt.le⟩))
            have s3 : (∑ t ∈ Finset.univ.filter (fun t : Fin m => i < t),
                if t = j then (β t).val else 0) = 0 :=
              Finset.sum_eq_zero fun t ht => by
                have := (Finset.mem_filter.mp ht).2
                simp [show t ≠ j from ne_of_gt (lt_trans hlt this)]
            simp [s1, s3, ne_of_gt hlt, hβj]
          · rw [heq]
            have s1 : (∑ t ∈ Finset.univ.filter (fun t : Fin m => t ≤ i),
                if t = i then (α t).val else 0) = (α i).val := by
              rw [Finset.sum_eq_single i]
              · simp
              · intro t _ hti; simp [hti]
              · intro hnot; exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩))
            have s3 : (∑ t ∈ Finset.univ.filter (fun t : Fin m => i < t),
                if t = i then (β t).val else 0) = 0 :=
              Finset.sum_eq_zero fun t ht => by
                have := (Finset.mem_filter.mp ht).2
                simp [ne_of_gt this]
            have hlt' : (α i).val < (β i).val := hspec.2
            rw [s1, s3, if_pos rfl, add_zero]
            omega
          · have s1 : (∑ t ∈ Finset.univ.filter (fun t : Fin m => t ≤ i),
                if t = j then (α t).val else 0) = 0 :=
              Finset.sum_eq_zero fun t ht => by
                have := (Finset.mem_filter.mp ht).2
                simp [show t ≠ j from ne_of_lt (lt_of_le_of_lt this hgt)]
            have s3 : (∑ t ∈ Finset.univ.filter (fun t : Fin m => i < t),
                if t = j then (β t).val else 0) = (β j).val := by
              rw [Finset.sum_eq_single j]
              · simp
              · intro t _ htj; simp [htj]
              · intro hnot; exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩))
            simp [s1, s3, ne_of_lt hgt]
        rwa [hexp] at hprod
      · have hβeq : β = α := hβ_eq_α β hβ h1 h2
        rw [hβeq]
        have hsum : (∑ t : Fin m, Finsupp.single t (α t).val) = expToFinsupp α := by
          ext j
          simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, expToFinsupp_apply]
          rw [Finset.sum_eq_single j]
          · simp
          · intro b _ hne; simp [hne]
          · intro h; exact False.elim (h (Finset.mem_univ j))
        rw [← hsum]
        exact hasCoordLead_prod Finset.univ g (fun t => Finsupp.single t (α t).val)
          fun t _ => hg_lead t
    -- Verify totalDegree ≤ d for every β ∈ S
    have hpoly_deg : ∀ β ∈ S, (polyOf β).totalDegree ≤ d := by
      intro β hβ
      have hβ_sum : (∑ t : Fin m, (β t).val) ≤ d :=
        (Finset.mem_filter.mp (hS_sub_omega hβ)).2
      have hlead := hpoly_lead β hβ
      rw [MvPolynomial.totalDegree]
      apply Finset.sup_le
      intro γ hγ
      have hle : γ ≤ expToFinsupp β := hlead.2 γ hγ
      calc
        γ.sum (fun _ e => e) ≤ ∑ t : Fin m, γ t := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        _ ≤ ∑ t : Fin m, (β t).val := Finset.sum_le_sum fun t _ => hle t
        _ ≤ d := hβ_sum
    -- Reindex by Fin r
    let eS : Fin r ≃ S := (Fintype.equivFinOfCardEq (by simp [hS_card])).symm
    let f : Fin r → MvPolynomial (Fin m) K := fun idx => polyOf (eS idx).1
    -- Helper: range of f equals polyOf '' S
    have hmem_range : ∀ β ∈ S, polyOf β ∈ Set.range f := fun β hβ =>
      ⟨eS.symm ⟨β, hβ⟩, by simp [f]⟩
    -- Define the disjoint pieces Y_i of Z(f)(K)
    let Lpiece : Fin m → Fin m → Finset K := fun i c =>
      if c < i then {0}
      else if c = i then Finset.univ.image (fun t : Fin (α i).val =>
        a ⟨t.val, by have := (α i).isLt; omega⟩)
      else if c.val < m - k then Finset.univ.image a
      else Finset.univ
    let Ypiece : Fin m → Finset (Fin m → K) := fun i => Fintype.piFinset (Lpiece i)
    -- Show exact zero locus = biUnion of Ypiece
    have hzero_eq :
        (Finset.univ.filter fun x : Fin m → K => ∀ idx : Fin r, MvPolynomial.eval x (f idx) = 0) =
          Finset.univ.biUnion Ypiece := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro hx
        have hxS : ∀ β ∈ S, MvPolynomial.eval x (polyOf β) = 0 := by
          intro β hβ
          rcases hmem_range β hβ with ⟨idx, hidx⟩
          rw [← hidx]; exact hx idx
        -- α ∈ S gives ∏ g_t(x) = 0
        have hαS : α ∈ S := hge_mem_S α (Finset.mem_sdiff.mp
          (by rw [← exponentBox_eq_sdiff (by omega : 0 < d)]; exact hα_mem)).1 (Or.inl rfl)
        have hα_not1 : ¬ ∃ j : Fin m, j.val < m - k ∧ hasLead j ∧ α = pureExp (d := d) j := by
          rintro ⟨j, hj, -, heq⟩
          have := hα_lt j hj
          rw [heq] at this
          simp [pureExp] at this
        have hprod0 : MvPolynomial.eval x (∏ t : Fin m, g t) = 0 := by
          have := hxS α hαS
          simpa [polyOf, hα_not1, lexGreater_irrefl] using this
        rw [map_prod, Finset.prod_eq_zero_iff] at hprod0
        let G0 : Finset (Fin m) := Finset.univ.filter fun i => MvPolynomial.eval x (g i) = 0
        have hG0 : G0.Nonempty := by
          rcases hprod0 with ⟨i, _, hi⟩
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
        let i₀ : Fin m := G0.min' hG0
        have hi₀_eval : MvPolynomial.eval x (g i₀) = 0 :=
          (Finset.mem_filter.mp (Finset.min'_mem G0 hG0)).2
        have hi₀_min : ∀ t : Fin m, t < i₀ → MvPolynomial.eval x (g t) ≠ 0 := by
          intro t ht hzero
          exact not_le.mpr ht (Finset.min'_le G0 t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hzero⟩))
        have hi₀_pos : 0 < (α i₀).val := by
          obtain ⟨t, -⟩ := (hg_eval i₀ x).mp hi₀_eval
          exact Nat.pos_of_ne_zero (by intro h0; exact Fin.elim0 (h0 ▸ t))
        refine ⟨i₀, ?_⟩
        rw [Fintype.mem_piFinset]
        intro c
        dsimp only [Lpiece]
        split_ifs with hlt heq hcmk
        · -- c < i₀: show x c = 0
          rw [Finset.mem_singleton]
          by_cases hcL : hasLead c
          · -- Construct β = (α_0, ..., α_{c-1}, α_c + 1, 0, ..., 0)
            have hsum_c : (∑ t ∈ Finset.univ.filter (fun t : Fin m => t ≤ c), (α t).val) + 1 ≤ d := by
              have hdisj : Disjoint (Finset.univ.filter fun t : Fin m => t ≤ c) {i₀} := by
                rw [Finset.disjoint_singleton_right, Finset.mem_filter]
                exact fun h => not_le.mpr hlt h.2
              have hsub : (Finset.univ.filter fun t : Fin m => t ≤ c) ∪ {i₀} ⊆ Finset.univ :=
                Finset.subset_univ _
              have hle := Finset.sum_le_sum_of_subset (f := fun t : Fin m => (α t).val) hsub
              rw [Finset.sum_union hdisj, Finset.sum_singleton] at hle
              omega
            have hαc_lt : (α c).val < d := by
              have hmemc : c ∈ Finset.univ.filter (fun t : Fin m => t ≤ c) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ c, le_rfl⟩
              have hle := Finset.single_le_sum (f := fun t : Fin m => (α t).val)
                (fun _ _ => Nat.zero_le _) hmemc
              omega
            let β : Exponents m d := fun t =>
              if t < c then α t
              else if t = c then ⟨(α c).val + 1, by omega⟩
              else 0
            have hβ_om : β ∈ omegaSet m d := by
              simp only [omegaSet, Finset.mem_filter, Finset.mem_univ, true_and]
              have hsplit : ∑ t : Fin m, (β t).val =
                  (∑ t ∈ Finset.univ.filter (fun t : Fin m => t ≤ c), (α t).val) + 1 := by
                have hpart : (Finset.univ : Finset (Fin m)) =
                    (Finset.univ.filter fun t : Fin m => t < c) ∪ {c} ∪
                    (Finset.univ.filter fun t : Fin m => c < t) := by
                  ext t
                  simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
                    Finset.mem_singleton, true_and, true_iff]
                  rcases lt_trichotomy t c with h | rfl | h
                  · exact Or.inl (Or.inl h)
                  · exact Or.inl (Or.inr rfl)
                  · exact Or.inr h
                have hle_eq : (Finset.univ.filter fun t : Fin m => t ≤ c) =
                    (Finset.univ.filter fun t : Fin m => t < c) ∪ {c} := by
                  ext t; simp [le_iff_lt_or_eq, or_comm]
                conv_lhs => rw [hpart]
                rw [Finset.sum_union, Finset.sum_union, hle_eq, Finset.sum_union]
                · have s1 : ∑ t ∈ Finset.univ.filter (fun t : Fin m => t < c), (β t).val =
                      ∑ t ∈ Finset.univ.filter (fun t : Fin m => t < c), (α t).val :=
                    Finset.sum_congr rfl fun t ht => by simp [β, (Finset.mem_filter.mp ht).2]
                  have s2 : (β c).val = (α c).val + 1 := by simp [β]
                  have s3 : ∑ t ∈ Finset.univ.filter (fun t : Fin m => c < t), (β t).val = 0 :=
                    Finset.sum_eq_zero fun t ht => by
                      have hgt := (Finset.mem_filter.mp ht).2
                      simp [β, not_lt.mpr hgt.le, ne_of_gt hgt]
                  simp only [Finset.sum_singleton, s1, s2, s3, add_zero]
                  ring
                · rw [Finset.disjoint_singleton_right, Finset.mem_filter]; simp
                · rw [Finset.disjoint_singleton_right, Finset.mem_filter]; simp
                · rw [Finset.disjoint_left]
                  intro t ht1 ht2
                  have hgt := (Finset.mem_filter.mp ht2).2
                  rcases Finset.mem_union.mp ht1 with hlt' | heq'
                  · exact not_lt.mpr (Finset.mem_filter.mp hlt').2.le hgt
                  · rw [Finset.mem_singleton.mp heq'] at hgt; exact lt_irrefl _ hgt
              rw [hsplit]; exact hsum_c
            have hβ_gt : lexGreater β α := by
              refine ⟨c, fun t ht => by simp [β, ht], ?_⟩
              change (α c).val < (β c).val
              simp [β]
            have hβS : β ∈ S := hge_mem_S β hβ_om (Or.inr hβ_gt)
            have hval := hxS β hβS
            dsimp only [polyOf] at hval
            by_cases h1 : ∃ j : Fin m, j.val < m - k ∧ hasLead j ∧ β = pureExp (d := d) j
            · -- β = pureExp j forces j = c, (α c).val = d - 1, and fPure c = g c * X c!
              rw [dif_pos h1] at hval
              have hspec := Classical.choose_spec h1
              have hjc : Classical.choose h1 = c := by
                by_contra hne
                have := congrArg (fun u : Exponents m d => (u c).val) hspec.2.2
                simp only [β, lt_irrefl, ↓reduceIte, pureExp, Ne.symm hne, Fin.val_zero] at this
                omega
              rw [hjc] at hval hspec
              have hαc_eq : (α c).val = d - 1 := by
                have := congrArg (fun u : Exponents m d => (u c).val) hspec.2.2
                simp only [β, lt_irrefl, ↓reduceIte, pureExp] at this
                omega
              obtain ⟨t, ht⟩ := (hfPure_eval c x).mp hval
              by_cases htl : t.val < d - 1
              · exfalso
                apply hi₀_min c hlt
                rw [hg_eval]
                exact ⟨⟨t.val, by omega⟩, by simpa using ht⟩
              · have ht_eq : t = ⟨d - 1, by omega⟩ := Fin.ext (by dsimp only; have := t.isLt; omega)
                rw [ht, ht_eq, ha_zero]
            · rw [dif_neg h1, dif_pos hβ_gt] at hval
              have hi_spec := Classical.choose_spec hβ_gt
              have hic : Classical.choose hβ_gt = c := by
                rcases lt_trichotomy (Classical.choose hβ_gt) c with hlt' | heq' | hgt'
                · exfalso
                  have hβi : β (Classical.choose hβ_gt) = α (Classical.choose hβ_gt) := by
                    dsimp only [β]; rw [if_pos hlt']
                  exact lt_irrefl _ (hβi ▸ hi_spec.2)
                · exact heq'
                · exfalso
                  have hβc := hi_spec.1 c hgt'
                  have := congrArg Fin.val hβc
                  simp [β] at this
              generalize hch : Classical.choose hβ_gt = idx at hval hic
              rw [hic] at hval
              have hsub1 : (β c).val - (α c).val = 1 := by simp [β]
              have hprod_gt : (∏ t ∈ Finset.univ.filter (fun t : Fin m => c < t),
                  (X t : MvPolynomial (Fin m) K) ^ (β t).val) = 1 :=
                Finset.prod_eq_one fun t ht => by
                  have hgt' := (Finset.mem_filter.mp ht).2
                  have hβt : (β t).val = 0 := by simp [β, not_lt.mpr hgt'.le, ne_of_gt hgt']
                  rw [hβt, pow_zero]
              rw [hsub1, pow_one, hprod_gt, mul_one, map_mul, map_prod, MvPolynomial.eval_X,
                mul_eq_zero, Finset.prod_eq_zero_iff] at hval
              rcases hval with ⟨t, ht, hgt0⟩ | hxc0
              · exfalso
                have ht_le : t ≤ c := (Finset.mem_filter.mp ht).2
                exact hi₀_min t (lt_of_le_of_lt ht_le hlt) hgt0
              · exact hxc0
          · -- ¬ hasLead c: β = e_c ∈ S and polyOf e_c = X c
            let β : Exponents m d := fun t => if t = c then ⟨1, by omega⟩ else 0
            have hβ_om : β ∈ omegaSet m d := by
              simp only [omegaSet, Finset.mem_filter, Finset.mem_univ, true_and]
              rw [Finset.sum_eq_single c]
              · simp [β]; omega
              · intro t _ htc; simp [β, htc]
              · simp
            have hα_zero_le : ∀ t : Fin m, t ≤ c → (α t).val = 0 := by
              intro t htc
              by_contra hpos
              exact hcL ⟨t, htc, Nat.pos_of_ne_zero hpos⟩
            have hβ_gt : lexGreater β α := by
              refine ⟨c, fun t ht => ?_, ?_⟩
              · apply Fin.ext
                simp [β, ne_of_lt ht, hα_zero_le t ht.le]
              · change (α c).val < (β c).val
                simp [β, hα_zero_le c le_rfl]
            have hβS : β ∈ S := hge_mem_S β hβ_om (Or.inr hβ_gt)
            have hval := hxS β hβS
            dsimp only [polyOf] at hval
            have hnot1 : ¬ ∃ j : Fin m, j.val < m - k ∧ hasLead j ∧ β = pureExp (d := d) j := by
              rintro ⟨j, -, -, heq⟩
              have := congrArg (fun u : Exponents m d => (u j).val) heq
              simp only [pureExp, ↓reduceIte, β] at this
              split_ifs at this
              · dsimp only at this; omega
              · simp only [Fin.val_zero] at this; omega
            rw [dif_neg hnot1, dif_pos hβ_gt] at hval
            have hi_spec := Classical.choose_spec hβ_gt
            have hic : Classical.choose hβ_gt = c := by
              rcases lt_trichotomy (Classical.choose hβ_gt) c with hlt' | heq' | hgt'
              · exfalso
                have h1 : (β (Classical.choose hβ_gt)).val = 0 := by simp [β, ne_of_lt hlt']
                have h2 : (α (Classical.choose hβ_gt)).val = 0 := hα_zero_le _ hlt'.le
                have hlt'' : (α (Classical.choose hβ_gt)).val < (β (Classical.choose hβ_gt)).val := hi_spec.2
                omega
              · exact heq'
              · exfalso
                have := congrArg Fin.val (hi_spec.1 c hgt')
                simp [β, hα_zero_le c le_rfl] at this
            generalize hch : Classical.choose hβ_gt = idx at hval hic
            rw [hic] at hval
            have hprod_le : (∏ t ∈ Finset.univ.filter (fun t : Fin m => t ≤ c), g t) = 1 :=
              Finset.prod_eq_one fun t ht => by
                have ht0 : (α t).val = 0 := hα_zero_le t (Finset.mem_filter.mp ht).2
                dsimp only [g]
                exact Finset.prod_eq_one fun u _ => False.elim (by have := u.isLt; omega)
            have hprod_gt : (∏ t ∈ Finset.univ.filter (fun t : Fin m => c < t),
                (X t : MvPolynomial (Fin m) K) ^ (β t).val) = 1 :=
              Finset.prod_eq_one fun t ht => by
                have hβt : (β t).val = 0 := by simp [β, ne_of_gt (Finset.mem_filter.mp ht).2]
                rw [hβt, pow_zero]
            have hsub1 : (β c).val - (α c).val = 1 := by simp [β, hα_zero_le c le_rfl]
            rw [hprod_le, one_mul, hsub1, pow_one, hprod_gt, mul_one, MvPolynomial.eval_X] at hval
            exact hval
        · -- c = i₀
          subst heq
          rw [Finset.mem_image]
          obtain ⟨t, ht⟩ := (hg_eval i₀ x).mp hi₀_eval
          exact ⟨t, Finset.mem_univ t, ht.symm⟩
        · -- i₀ < c and c.val < m - k: fPure c ∈ polyOf '' S
          have hgt : i₀ < c := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
          have hL : hasLead c := ⟨i₀, hgt.le, hi₀_pos⟩
          have hpc_mem : pureExp (d := d) c ∈ S :=
            Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcmk⟩, rfl⟩)
          have hval := hxS _ hpc_mem
          have h1 : ∃ j : Fin m, j.val < m - k ∧ hasLead j ∧ pureExp (d := d) c = pureExp (d := d) j :=
            ⟨c, hcmk, hL, rfl⟩
          dsimp only [polyOf] at hval
          rw [dif_pos h1] at hval
          have hjeq : Classical.choose h1 = c :=
            (pureExp_injective (by omega : 0 < d) (Classical.choose_spec h1).2.2).symm
          rw [hjeq] at hval
          obtain ⟨t, ht⟩ := (hfPure_eval c x).mp hval
          exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht.symm⟩
        · exact Finset.mem_univ _
      · -- Reverse inclusion: x ∈ Ypiece i₀ → ∀ idx, eval x (f idx) = 0
        rintro ⟨i₀, hx⟩ idx
        rw [Fintype.mem_piFinset] at hx
        have hxi₀ : x i₀ ∈ Lpiece i₀ i₀ := hx i₀
        simp only [Lpiece, lt_irrefl, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and] at hxi₀
        obtain ⟨t₀, ht₀⟩ := hxi₀
        have hgi₀ : MvPolynomial.eval x (g i₀) = 0 := (hg_eval i₀ x).mpr ⟨t₀, ht₀.symm⟩
        have hαi₀_pos : 0 < (α i₀).val :=
          Nat.pos_of_ne_zero (by intro h0; exact Fin.elim0 (h0 ▸ t₀))
        have hlt_zero : ∀ c : Fin m, c < i₀ → x c = 0 := by
          intro c hc
          have hxc := hx c
          simpa [Lpiece, hc] using hxc
        let β := (eS idx).1
        dsimp only [f, polyOf]
        split_ifs with h1 h2
        · let j := Classical.choose h1
          have hspec := Classical.choose_spec h1
          rw [hfPure_eval]
          have hxj := hx j
          dsimp only [Lpiece] at hxj
          split_ifs at hxj with hj1 hj2 hj3
          · rw [Finset.mem_singleton] at hxj
            exact ⟨⟨d - 1, by omega⟩, hxj.trans ha_zero.symm⟩
          · rw [Finset.mem_image] at hxj
            rcases hxj with ⟨t, _, ht⟩
            exact ⟨⟨t.val, by have := (α i₀).isLt; omega⟩, ht.symm⟩
          · rw [Finset.mem_image] at hxj
            rcases hxj with ⟨t, _, ht⟩
            exact ⟨t, ht.symm⟩
          · exact False.elim (hj3 hspec.1)
        · let i := Classical.choose h2
          have hi_spec := Classical.choose_spec h2
          simp only [map_mul, map_prod, map_pow, MvPolynomial.eval_X]
          by_cases hic : i < i₀
          · have hxi0 : x i = 0 := hlt_zero i hic
            have hpow : (β i).val - (α i).val ≠ 0 := by
              have : (α i).val < (β i).val := hi_spec.2
              omega
            rw [hxi0, zero_pow hpow, mul_zero, zero_mul]
          · have hi₀_le : i₀ ≤ i := not_lt.mp hic
            have hprod0 : (∏ t ∈ Finset.univ.filter (fun t : Fin m => t ≤ i),
                MvPolynomial.eval x (g t)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_le⟩) hgi₀
            rw [hprod0, zero_mul, zero_mul]
        · rw [map_prod]
          exact Finset.prod_eq_zero (Finset.mem_univ i₀) hgi₀
    -- Pairwise disjointness of Ypiece i
    have hY_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) Ypiece := by
      intro i₁ _ i₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      have haux : ∀ j₁ j₂ : Fin m, j₁ < j₂ → x ∈ Ypiece j₁ → x ∈ Ypiece j₂ → False := by
        intro j₁ j₂ hlt h1' h2'
        rw [Fintype.mem_piFinset] at h1' h2'
        have h1 := h1' j₁
        have h2 := h2' j₁
        have h3 := h2' j₂
        simp only [Lpiece, lt_irrefl, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and] at h1 h3
        simp only [Lpiece, hlt, ↓reduceIte, Finset.mem_singleton] at h2
        obtain ⟨t₁, ht₁⟩ := h1
        obtain ⟨t₂, -⟩ := h3
        have hpos2 : 0 < (α j₂).val :=
          Nat.pos_of_ne_zero (by intro h0; exact Fin.elim0 (h0 ▸ t₂))
        have hpair : (α j₁).val + (α j₂).val ≤ ∑ t : Fin m, (α t).val := by
          rw [← Finset.sum_pair (f := fun t : Fin m => (α t).val) (ne_of_lt hlt)]
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        have ht₁_lt : t₁.val < d - 1 := by omega
        have heq0 : a ⟨t₁.val, by have := (α j₁).isLt; omega⟩ = a ⟨d - 1, by omega⟩ := by
          rw [ht₁, h2, ha_zero]
        have := congrArg Fin.val (ha_inj heq0)
        dsimp only at this
        omega
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact haux i₁ i₂ hlt hx₁ hx₂
      · exact haux i₂ i₁ hlt hx₂ hx₁
    -- Cardinality of each Ypiece i
    have hY_card : ∀ i : Fin m, (Ypiece i).card =
        (α i).val * (if i.val + 1 < m - k then d ^ (m - k - (i.val + 1)) * (Fintype.card K) ^ k
          else (Fintype.card K) ^ (m - (i.val + 1))) := by
      intro i
      rw [Fintype.card_piFinset]
      have hLcard : ∀ c : Fin m, (Lpiece i c).card =
          if c < i then 1
          else if c = i then (α i).val
          else if c.val < m - k then d
          else Fintype.card K := by
        intro c
        dsimp only [Lpiece]
        split_ifs
        · exact Finset.card_singleton 0
        · rw [Finset.card_image_of_injective]
          · simp
          · intro t₁ t₂ heq
            exact Fin.ext (congrArg (Fin.val : Fin d → ℕ) (ha_inj heq))
        · rw [Finset.card_image_of_injective _ ha_inj, Finset.card_univ, Fintype.card_fin]
        · exact Finset.card_univ
      simp_rw [hLcard]
      -- Split product into {c < i}, {i}, {c > i ∧ c < m - k}, {c > i ∧ c ≥ m - k}
      have hsplit : (Finset.univ : Finset (Fin m)) =
          (Finset.univ.filter fun c : Fin m => c < i) ∪ {i} ∪
          (Finset.univ.filter fun c : Fin m => i < c ∧ c.val < m - k) ∪
          (Finset.univ.filter fun c : Fin m => i < c ∧ ¬ c.val < m - k) := by
        ext c
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
          Finset.mem_singleton, true_and, true_iff]
        rcases lt_trichotomy c i with h | rfl | h
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inl (Or.inr rfl))
        · by_cases hc : c.val < m - k
          · exact Or.inl (Or.inr ⟨h, hc⟩)
          · exact Or.inr ⟨h, hc⟩
      have hd1 : Disjoint (Finset.univ.filter fun c : Fin m => c < i) {i} := by
        rw [Finset.disjoint_singleton_right, Finset.mem_filter]; simp
      have hd2 : Disjoint ((Finset.univ.filter fun c : Fin m => c < i) ∪ {i})
          (Finset.univ.filter fun c : Fin m => i < c ∧ c.val < m - k) := by
        rw [Finset.disjoint_left]
        intro c hc1 hc2
        have hgt := (Finset.mem_filter.mp hc2).2.1
        rcases Finset.mem_union.mp hc1 with h1 | h2
        · exact not_lt.mpr (Finset.mem_filter.mp h1).2.le hgt
        · rw [Finset.mem_singleton.mp h2] at hgt; exact lt_irrefl _ hgt
      have hd3 : Disjoint (((Finset.univ.filter fun c : Fin m => c < i) ∪ {i}) ∪
          (Finset.univ.filter fun c : Fin m => i < c ∧ c.val < m - k))
          (Finset.univ.filter fun c : Fin m => i < c ∧ ¬ c.val < m - k) := by
        rw [Finset.disjoint_left]
        intro c hc1 hc2
        obtain ⟨hgt, hnot⟩ := (Finset.mem_filter.mp hc2).2
        rcases Finset.mem_union.mp hc1 with h1 | h2
        · rcases Finset.mem_union.mp h1 with h1a | h1b
          · exact not_lt.mpr (Finset.mem_filter.mp h1a).2.le hgt
          · rw [Finset.mem_singleton.mp h1b] at hgt; exact lt_irrefl _ hgt
        · exact hnot (Finset.mem_filter.mp h2).2.2
      conv_lhs => rw [hsplit]
      rw [Finset.prod_union hd3, Finset.prod_union hd2, Finset.prod_union hd1]
      have p1 : (∏ c ∈ Finset.univ.filter (fun c : Fin m => c < i),
          if c < i then 1 else if c = i then (α i).val
          else if c.val < m - k then d else Fintype.card K) = 1 :=
        Finset.prod_eq_one fun c hc => by simp [(Finset.mem_filter.mp hc).2]
      have p2 : (∏ c ∈ ({i} : Finset (Fin m)),
          if c < i then 1 else if c = i then (α i).val
          else if c.val < m - k then d else Fintype.card K) = (α i).val := by simp
      have p3 : (∏ c ∈ Finset.univ.filter (fun c : Fin m => i < c ∧ c.val < m - k),
          if c < i then 1 else if c = i then (α i).val
          else if c.val < m - k then d else Fintype.card K) =
          d ^ (Finset.univ.filter fun c : Fin m => i < c ∧ c.val < m - k).card := by
        rw [← Finset.prod_const]
        refine Finset.prod_congr rfl fun c hc => ?_
        obtain ⟨hgt, hcmk⟩ := (Finset.mem_filter.mp hc).2
        simp [not_lt.mpr hgt.le, ne_of_gt hgt, hcmk]
      have p4 : (∏ c ∈ Finset.univ.filter (fun c : Fin m => i < c ∧ ¬ c.val < m - k),
          if c < i then 1 else if c = i then (α i).val
          else if c.val < m - k then d else Fintype.card K) =
          (Fintype.card K) ^ (Finset.univ.filter fun c : Fin m => i < c ∧ ¬ c.val < m - k).card := by
        rw [← Finset.prod_const]
        refine Finset.prod_congr rfl fun c hc => ?_
        obtain ⟨hgt, hnot⟩ := (Finset.mem_filter.mp hc).2
        simp [not_lt.mpr hgt.le, ne_of_gt hgt, hnot]
      rw [p1, p2, p3, p4, one_mul, mul_assoc]
      congr 1
      have hcard_Ico : ∀ a b : ℕ, b ≤ m →
          (Finset.univ.filter fun c : Fin m => a ≤ c.val ∧ c.val < b).card = b - a := by
        intro a b hbm
        rw [← Nat.card_Ico a b]
        refine Finset.card_bij (fun c _ => c.val) ?_ ?_ ?_
        · intro c hc; exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hc).2
        · intro c₁ _ c₂ _ h; exact Fin.ext h
        · intro n hn
          have := Finset.mem_Ico.mp hn
          exact ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, this⟩, rfl⟩
      split_ifs with hilt
      · have hc3 : (Finset.univ.filter fun c : Fin m => i < c ∧ c.val < m - k).card =
            m - k - (i.val + 1) := by
          convert hcard_Ico (i.val + 1) (m - k) (by omega) using 2
          ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega
        have hc4 : (Finset.univ.filter fun c : Fin m => i < c ∧ ¬ c.val < m - k).card = k := by
          have : (Finset.univ.filter fun c : Fin m => i < c ∧ ¬ c.val < m - k) =
              Finset.univ.filter fun c : Fin m => m - k ≤ c.val ∧ c.val < m := by
            ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
            have := c.isLt; omega
          rw [this, hcard_Ico (m - k) m le_rfl]; omega
        rw [hc3, hc4]
      · have hc3 : (Finset.univ.filter fun c : Fin m => i < c ∧ c.val < m - k).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro c _; simp only [Fin.lt_def]; omega
        have hc4 : (Finset.univ.filter fun c : Fin m => i < c ∧ ¬ c.val < m - k).card =
            m - (i.val + 1) := by
          convert hcard_Ico (i.val + 1) m le_rfl using 2
          ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
          have := c.isLt; omega
        rw [hc3, hc4, pow_zero, one_mul]
    -- Assemble admissibility and exact point count
    refine ⟨f, ⟨?_, ?_, ?_⟩, ?_⟩
    · have hli := linearIndependent_of_hasCoordLead polyOf hpoly_lead
      exact hli.comp eS eS.injective
    · intro idx; exact hpoly_deg (eS idx).1 (eS idx).2
    · apply ringKrullDim_quotient_le_of_monic hkm.le
      intro j hj
      by_cases hL : hasLead j
      · obtain ⟨p, hp_mon, hp_eq⟩ := hfPure_monic j
        refine ⟨p, hp_mon, ?_⟩
        rw [hp_eq]
        have hmemS : pureExp (d := d) j ∈ S :=
          Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, rfl⟩)
        have h1 : ∃ j' : Fin m, j'.val < m - k ∧ hasLead j' ∧ pureExp (d := d) j = pureExp (d := d) j' :=
          ⟨j, hj, hL, rfl⟩
        have hpeq : polyOf (pureExp (d := d) j) = fPure j := by
          dsimp only [polyOf]
          rw [dif_pos h1]
          have := (pureExp_injective (by omega : 0 < d) (Classical.choose_spec h1).2.2).symm
          rw [this]
        rw [← hpeq]
        exact Ideal.subset_span (hmem_range _ hmemS)
      · -- ¬ hasLead j: X j ∈ range f, monic polynomial X
        refine ⟨Polynomial.X, Polynomial.monic_X, ?_⟩
        rw [Polynomial.aeval_X]
        let β : Exponents m d := fun t => if t = j then ⟨1, by omega⟩ else 0
        have hα0 : ∀ t : Fin m, t ≤ j → (α t).val = 0 := by
          intro t htj; by_contra hpos; exact hL ⟨t, htj, Nat.pos_of_ne_zero hpos⟩
        have hβ_om : β ∈ omegaSet m d := by
          simp only [omegaSet, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [Finset.sum_eq_single j]
          · simp [β]; omega
          · intro t _ htj; simp [β, htj]
          · simp
        have hβ_gt : lexGreater β α := by
          refine ⟨j, fun t ht => ?_, ?_⟩
          · apply Fin.ext; simp [β, ne_of_lt ht, hα0 t ht.le]
          · change (α j).val < (β j).val; simp [β, hα0 j le_rfl]
        have hβS : β ∈ S := hge_mem_S β hβ_om (Or.inr hβ_gt)
        have hnot1 : ¬ ∃ j' : Fin m, j'.val < m - k ∧ hasLead j' ∧ β = pureExp (d := d) j' := by
          rintro ⟨j', -, -, heq⟩
          have := congrArg (fun u : Exponents m d => (u j').val) heq
          simp only [pureExp, ↓reduceIte, β] at this
          split_ifs at this
          · dsimp only at this; omega
          · simp only [Fin.val_zero] at this; omega
        have hpeq : polyOf β = X j := by
          dsimp only [polyOf]
          rw [dif_neg hnot1, dif_pos hβ_gt]
          have hi_spec := Classical.choose_spec hβ_gt
          have hij : Classical.choose hβ_gt = j := by
            rcases lt_trichotomy (Classical.choose hβ_gt) j with hlt' | heq' | hgt'
            · exfalso
              have h1 : (β (Classical.choose hβ_gt)).val = 0 := by simp [β, ne_of_lt hlt']
              have h2 : (α (Classical.choose hβ_gt)).val = 0 := hα0 _ hlt'.le
              have hlt'' : (α (Classical.choose hβ_gt)).val < (β (Classical.choose hβ_gt)).val := hi_spec.2
              omega
            · exact heq'
            · exfalso
              have := congrArg Fin.val (hi_spec.1 j hgt')
              simp [β, hα0 j le_rfl] at this
          generalize hch : Classical.choose hβ_gt = idx at hij ⊢
          rw [hij]
          have p1 : (∏ t ∈ Finset.univ.filter (fun t : Fin m => t ≤ j), g t) = 1 :=
            Finset.prod_eq_one fun t ht => by
              have ht0 : (α t).val = 0 := hα0 t (Finset.mem_filter.mp ht).2
              dsimp only [g]
              exact Finset.prod_eq_one fun u _ => False.elim (by have := u.isLt; omega)
          have p2 : (∏ t ∈ Finset.univ.filter (fun t : Fin m => j < t),
              (X t : MvPolynomial (Fin m) K) ^ (β t).val) = 1 :=
            Finset.prod_eq_one fun t ht => by
              have h0 : (β t).val = 0 := by simp [β, ne_of_gt (Finset.mem_filter.mp ht).2]
              rw [h0, pow_zero]
          have hsub : (β j).val - (α j).val = 1 := by simp [β, hα0 j le_rfl]
          rw [p1, one_mul, hsub, pow_one, p2, mul_one]
        rw [← hpeq]
        exact Ideal.subset_span (hmem_range β hβS)
    · unfold rationalPointCount
      rw [hzero_eq, Finset.card_biUnion hY_disj, hpred_eq]
      unfold mixedRadixValue
      exact Finset.sum_congr rfl fun i _ => hY_card i


/-! ## Section 4: Hypersurface / unrestricted affine upper bound (`k + 1 = m`)

Follows P. Heijnen & R. Pellikaan (1998), P. Beelen & M. Datta (FFA 2018, arXiv:1706.02114),
and G. F. Clements & B. Lindström (JCT 1969). -/

private abbrev Box (m q : ℕ) := Fin m → Fin q

private def boxLexGt {m q : ℕ} (a b : Box m q) : Prop :=
  ∃ j : Fin m, (∀ i : Fin m, i < j → a i = b i) ∧ b j < a j

private theorem boxLexGt_irrefl {m q : ℕ} (a : Box m q) : ¬ boxLexGt a a := by
  rintro ⟨j, -, h⟩; exact lt_irrefl _ h

private theorem boxLexGt_trans {m q : ℕ} {a b c : Box m q}
    (hab : boxLexGt a b) (hbc : boxLexGt b c) : boxLexGt a c := by
  rcases hab with ⟨j₁, heq₁, hlt₁⟩
  rcases hbc with ⟨j₂, heq₂, hlt₂⟩
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · exact ⟨j₁, fun i hi => (heq₁ i hi).trans (heq₂ i (lt_trans hi hlt)), by rw [← heq₂ j₁ hlt]; exact hlt₁⟩
  · exact ⟨j₁, fun i hi => (heq₁ i hi).trans (heq₂ i hi), lt_trans hlt₂ hlt₁⟩
  · exact ⟨j₂, fun i hi => (heq₁ i (lt_trans hi hgt)).trans (heq₂ i hi), by rw [heq₁ j₂ hgt]; exact hlt₂⟩

private theorem boxLexGt_trichotomy {m q : ℕ} (a b : Box m q) :
    boxLexGt a b ∨ a = b ∨ boxLexGt b a := by
  classical
  by_cases h : ∃ j : Fin m, a j ≠ b j
  · let S : Finset (Fin m) := Finset.univ.filter fun j => a j ≠ b j
    have hS : S.Nonempty := by
      rcases h with ⟨j, hj⟩; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let j₀ := S.min' hS
    have hj₀_ne : a j₀ ≠ b j₀ := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    have hpre : ∀ i : Fin m, i < j₀ → a i = b i := by
      intro i hi; by_contra hne
      exact not_le.mpr hi (Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩))
    rcases lt_or_gt_of_ne hj₀_ne with hlt | hgt
    · exact Or.inr (Or.inr ⟨j₀, fun i hi => (hpre i hi).symm, hlt⟩)
    · exact Or.inl ⟨j₀, hpre, hgt⟩
  · push Not at h; exact Or.inr (Or.inl (funext h))

private theorem boxLexGt_asymm {m q : ℕ} {a b : Box m q} (h : boxLexGt a b) : ¬ boxLexGt b a :=
  fun h' => boxLexGt_irrefl a (boxLexGt_trans h h')

private def boxDeg {m q : ℕ} (a : Box m q) : ℕ := ∑ i : Fin m, (a i).val

private def boxRadix {m q : ℕ} (a : Box m q) : ℕ :=
  ∑ i : Fin m, (a i).val * q ^ (m - (i.val + 1))

private theorem boxRadix_tail_lt {m q : ℕ} (hq : 0 < q) (a : Box m q) (t : ℕ) (ht : t ≤ m) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin m => t ≤ i.val), (a i).val * q ^ (m - (i.val + 1))) <
      q ^ (m - t) := by
  induction ht_sub : m - t generalizing t with
  | zero =>
    have hmt : m ≤ t := by omega
    have hemp : (Finset.univ.filter fun i : Fin m => t ≤ i.val) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro i _; have := i.isLt; omega
    rw [hemp, Finset.sum_empty, pow_zero]; omega
  | succ s ih =>
    have htm : t < m := by omega
    let it : Fin m := ⟨t, htm⟩
    have hsplit : (Finset.univ.filter fun i : Fin m => t ≤ i.val) =
        insert it (Finset.univ.filter fun i : Fin m => t + 1 ≤ i.val) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, it]; omega
    have hnot : it ∉ Finset.univ.filter (fun i : Fin m => t + 1 ≤ i.val) := by
      simp [it]
    rw [hsplit, Finset.sum_insert hnot]
    have htail := ih (t + 1) (by omega) (by omega)
    have hpow : m - (it.val + 1) = s := by dsimp [it]; omega
    have hltq : (a it).val + 1 ≤ q := (a it).isLt
    rw [hpow]
    calc
      (a it).val * q ^ s + ∑ i ∈ Finset.univ.filter (fun i : Fin m => t + 1 ≤ i.val),
          (a i).val * q ^ (m - (i.val + 1))
          < (a it).val * q ^ s + q ^ s := by
            omega
      _ = ((a it).val + 1) * q ^ s := by ring
      _ ≤ q * q ^ s := Nat.mul_le_mul_right _ hltq
      _ = q ^ (s + 1) := by rw [pow_succ']

private theorem boxRadix_lt {m q : ℕ} (hq : 0 < q) (a : Box m q) : boxRadix a < q ^ m := by
  have := boxRadix_tail_lt hq a 0 (Nat.zero_le m)
  simpa [boxRadix] using this

private theorem boxLexGt_iff_radix_lt {m q : ℕ} (hq : 0 < q) (a b : Box m q) :
    boxLexGt a b ↔ boxRadix b < boxRadix a := by
  have hdir : ∀ x y : Box m q, boxLexGt x y → boxRadix y < boxRadix x := by
    intro x y ⟨j, hpre, hlt⟩
    have hpart : ∀ z : Box m q, boxRadix z =
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => i < j), (z i).val * q ^ (m - (i.val + 1))) +
        (z j).val * q ^ (m - (j.val + 1)) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => j.val + 1 ≤ i.val), (z i).val * q ^ (m - (i.val + 1))) := by
      intro z
      unfold boxRadix
      have hu : (Finset.univ : Finset (Fin m)) =
          (Finset.univ.filter fun i : Fin m => i < j) ∪ {j} ∪
          (Finset.univ.filter fun i : Fin m => j.val + 1 ≤ i.val) := by
        ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
          Finset.mem_singleton, true_and, true_iff, Fin.lt_def, Fin.ext_iff]; omega
      have hd1 : Disjoint (Finset.univ.filter fun i : Fin m => i < j) {j} := by
        rw [Finset.disjoint_singleton_right, Finset.mem_filter]; simp
      have hd2 : Disjoint ((Finset.univ.filter fun i : Fin m => i < j) ∪ {j})
          (Finset.univ.filter fun i : Fin m => j.val + 1 ≤ i.val) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        have h2 := (Finset.mem_filter.mp hi2).2
        rcases Finset.mem_union.mp hi1 with h1a | h1b
        · have := (Finset.mem_filter.mp h1a).2; rw [Fin.lt_def] at this; omega
        · rw [Finset.mem_singleton.mp h1b] at h2; omega
      conv_lhs => rw [hu]
      rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
    rw [hpart x, hpart y]
    have hpref_eq :
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => i < j), (y i).val * q ^ (m - (i.val + 1))) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => i < j), (x i).val * q ^ (m - (i.val + 1))) :=
      Finset.sum_congr rfl fun i hi => by rw [hpre i (Finset.mem_filter.mp hi).2]
    have htail_y := boxRadix_tail_lt hq y (j.val + 1) j.isLt
    have hlt_val : (y j).val + 1 ≤ (x j).val := hlt
    have hmul : ((y j).val + 1) * q ^ (m - (j.val + 1)) ≤ (x j).val * q ^ (m - (j.val + 1)) :=
      Nat.mul_le_mul_right _ hlt_val
    rw [add_mul, one_mul] at hmul
    rw [hpref_eq]
    omega
  constructor
  · exact hdir a b
  · intro hlt
    rcases boxLexGt_trichotomy a b with h | rfl | h
    · exact h
    · exact False.elim (lt_irrefl _ hlt)
    · exact False.elim (lt_asymm hlt (hdir b a h))

private theorem boxRadix_injective {m q : ℕ} (hq : 0 < q) :
    Function.Injective (boxRadix (m := m) (q := q)) := by
  intro a b heq
  rcases boxLexGt_trichotomy a b with h | h | h
  · exact False.elim (ne_of_lt ((boxLexGt_iff_radix_lt hq a b).mp h) heq.symm)
  · exact h
  · exact False.elim (ne_of_lt ((boxLexGt_iff_radix_lt hq b a).mp h) heq)

private theorem card_box_lt_eq_radix {m q : ℕ} (hq : 0 < q) (a : Box m q) :
    (Finset.univ.filter fun b : Box m q => boxLexGt a b).card = boxRadix a := by
  classical
  have hbij : Finset.univ.image (boxRadix (m := m) (q := q)) = Finset.range (q ^ m) := by
    apply Finset.eq_of_subset_of_card_le
    · intro n hn
      rcases Finset.mem_image.mp hn with ⟨b, _, rfl⟩
      exact Finset.mem_range.mpr (boxRadix_lt hq b)
    · rw [Finset.card_image_of_injective _ (boxRadix_injective hq), Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Finset.card_range]
  rw [← Finset.card_range (boxRadix a)]
  refine Finset.card_bij (fun b _ => boxRadix b) ?_ ?_ ?_
  · intro b hb
    exact Finset.mem_range.mpr ((boxLexGt_iff_radix_lt hq a b).mp (Finset.mem_filter.mp hb).2)
  · intro b₁ _ b₂ _ heq; exact boxRadix_injective hq heq
  · intro n hn
    have hlt : n < boxRadix a := Finset.mem_range.mp hn
    have hmem : n ∈ Finset.univ.image (boxRadix (m := m) (q := q)) := by
      rw [hbij, Finset.mem_range]; exact lt_trans hlt (boxRadix_lt hq a)
    rcases Finset.mem_image.mp hmem with ⟨b, _, rfl⟩
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, (boxLexGt_iff_radix_lt hq a b).mpr hlt⟩, rfl⟩

private theorem card_box_ge_eq_sub_radix {m q : ℕ} (hq : 0 < q) (a : Box m q) :
    (Finset.univ.filter fun b : Box m q => b = a ∨ boxLexGt b a).card = q ^ m - boxRadix a := by
  classical
  have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Box m q)))
    (p := fun b : Box m q => b = a ∨ boxLexGt b a)
  have hnot_eq : (Finset.univ.filter fun b : Box m q => ¬ (b = a ∨ boxLexGt b a)) =
      (Finset.univ.filter fun b : Box m q => boxLexGt a b) := by
    ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or]
    constructor
    · rintro ⟨hne, hng⟩
      rcases boxLexGt_trichotomy a b with h | rfl | h
      · exact h
      · exact False.elim (hne rfl)
      · exact False.elim (hng h)
    · intro h
      exact ⟨fun heq => boxLexGt_irrefl a (heq ▸ h), boxLexGt_asymm h⟩
  rw [hnot_eq, card_box_lt_eq_radix hq a, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin] at hadd
  omega

/-! ### Section 4A: Footprint / Leading-Exponent Bound -/

private noncomputable def boxToFinsupp {m q : ℕ} (a : Box m q) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (a i).val

private theorem boxToFinsupp_apply {m q : ℕ} (a : Box m q) (i : Fin m) :
    boxToFinsupp a i = (a i).val := rfl

private theorem boxToFinsupp_injective {m q : ℕ} :
    Function.Injective (boxToFinsupp (m := m) (q := q)) := by
  intro a b h
  funext i
  exact Fin.ext (congrArg (fun f : Fin m →₀ ℕ => f i) h)

private noncomputable def redSpace (K : Type) [Field K] [Fintype K] (m : ℕ) :
    Submodule K (MvPolynomial (Fin m) K) :=
  Submodule.span K (Set.range fun a : Box m (Fintype.card K) =>
    MvPolynomial.monomial (boxToFinsupp a) (1 : K))

private theorem mem_redSpace_iff {K : Type} [Field K] [Fintype K] {m : ℕ}
    (p : MvPolynomial (Fin m) K) :
    p ∈ redSpace K m ↔ ∀ e ∈ p.support, ∀ i : Fin m, e i < Fintype.card K := by
  classical
  constructor
  · intro hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨a, rfl⟩ e he i
      rw [MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at he
      subst he; exact (a i).isLt
    · intro e he; simp at he
    · intro x y _ _ hx hy e he i
      rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h | h
      · exact hx e h i
      · exact hy e h i
    · intro c x _ hx e he i
      exact hx e (MvPolynomial.support_smul he) i
  · intro hbound
    rw [p.as_sum]
    refine Submodule.sum_mem _ fun e he => ?_
    have ha : ∃ a : Box m (Fintype.card K), boxToFinsupp a = e := by
      refine ⟨fun i => ⟨e i, hbound e he i⟩, ?_⟩
      ext i; rfl
    rcases ha with ⟨a, ha_eq⟩
    rw [← ha_eq, show MvPolynomial.monomial (boxToFinsupp a) (p.coeff (boxToFinsupp a)) =
        p.coeff (boxToFinsupp a) • MvPolynomial.monomial (boxToFinsupp a) (1 : K) by
          rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

private theorem finrank_redSpace (K : Type) [Field K] [Fintype K] (m : ℕ) :
    Module.finrank K (redSpace K m) = (Fintype.card K) ^ m := by
  have hli : LinearIndependent K (fun a : Box m (Fintype.card K) =>
      MvPolynomial.monomial (boxToFinsupp a) (1 : K)) :=
    (MvPolynomial.basisMonomials (Fin m) K).linearIndependent.comp boxToFinsupp boxToFinsupp_injective
  rw [redSpace, finrank_span_eq_card hli, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

private theorem redSpace_eval_eq_zero_imp_zero {K : Type} [Field K] [Fintype K] :
    ∀ {m : ℕ} (p : MvPolynomial (Fin m) K),
      p ∈ redSpace K m → (∀ x : Fin m → K, MvPolynomial.eval x p = 0) → p = 0 := by
  classical
  intro m
  induction m with
  | zero =>
    intro p _ hev
    rw [MvPolynomial.eq_C_of_isEmpty p]
    have h0 := hev Fin.elim0
    rw [MvPolynomial.eq_C_of_isEmpty p, MvPolynomial.eval_C] at h0
    simp [h0]
  | succ m ih =>
    intro p hp hev
    have hbound := (mem_redSpace_iff p).mp hp
    let P : Polynomial (MvPolynomial (Fin m) K) := MvPolynomial.finSuccEquiv K m p
    have hcoeff_zero_ge : ∀ t : ℕ, Fintype.card K ≤ t → P.coeff t = 0 := by
      intro t ht
      by_contra hnz
      obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr (MvPolynomial.support_eq_empty.not.mpr hnz)
      have hcons : e.cons t ∈ p.support := (MvPolynomial.mem_support_coeff_finSuccEquiv).mp he
      have hlt := hbound (e.cons t) hcons 0
      simp only [Finsupp.cons_zero] at hlt
      omega
    have hcoeff_mem : ∀ t : ℕ, P.coeff t ∈ redSpace K m := by
      intro t
      rw [mem_redSpace_iff]
      intro e he i
      have hcons : e.cons t ∈ p.support := (MvPolynomial.mem_support_coeff_finSuccEquiv).mp he
      have hlt := hbound (e.cons t) hcons i.succ
      simpa using hlt
    have hP_zero : P = 0 := by
      apply Polynomial.ext
      intro t
      rw [Polynomial.coeff_zero]
      apply ih (P.coeff t) (hcoeff_mem t)
      intro s
      let Ps : Polynomial K := Polynomial.map (MvPolynomial.eval s) P
      have hPs_eval : ∀ y : K, Ps.eval y = 0 := by
        intro y
        have := hev (Fin.cons y s)
        rwa [MvPolynomial.eval_eq_eval_mv_eval'] at this
      have hPs_zero : Ps = 0 := by
        by_contra hPs_nz
        have hdeg : Ps.natDegree < Fintype.card K := by
          by_contra hge
          push Not at hge
          have hlc : Ps.coeff Ps.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPs_nz
          rw [Polynomial.coeff_map, hcoeff_zero_ge Ps.natDegree hge, map_zero] at hlc
          exact hlc rfl
        have hsub : (Finset.univ : Finset K) ⊆ Ps.roots.toFinset := by
          intro y _
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hPs_nz]
          exact hPs_eval y
        have hcard1 : Fintype.card K ≤ Ps.roots.toFinset.card := by
          simpa using Finset.card_le_card hsub
        have hcard2 : Ps.roots.toFinset.card ≤ Multiset.card Ps.roots := Multiset.toFinset_card_le _
        have hcard3 : Multiset.card Ps.roots ≤ Ps.natDegree := Polynomial.card_roots' Ps
        omega
      have := congrArg (fun Q : Polynomial K => Q.coeff t) hPs_zero
      simpa [Ps, Polynomial.coeff_map] using this
    exact (MvPolynomial.finSuccEquiv K m).injective (by simpa [P] using hP_zero)

private noncomputable def evalRedMap (K : Type) [Field K] [Fintype K] (m : ℕ) :
    redSpace K m →ₗ[K] ((Fin m → K) → K) where
  toFun p x := MvPolynomial.eval x p.1
  map_add' p q := funext fun x => map_add _ _ _
  map_smul' c p := funext fun x => by simp

private theorem evalRedMap_bijective (K : Type) [Field K] [Fintype K] (m : ℕ) :
    Function.Bijective (evalRedMap K m) := by
  have hinj : Function.Injective (evalRedMap K m) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    exact Subtype.ext (redSpace_eval_eq_zero_imp_zero p.1 p.2 (congrFun hp))
  haveI : Module.Finite K (redSpace K m) :=
    Module.finite_of_finrank_pos (by rw [finrank_redSpace]; exact pow_pos Fintype.card_pos m)
  have hfin : Module.finrank K (redSpace K m) = Module.finrank K ((Fin m → K) → K) := by
    rw [finrank_redSpace, Module.finrank_pi, Fintype.card_fun, Fintype.card_fin]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

private noncomputable def leadBox {K : Type} [Field K] [Fintype K] {m : ℕ}
    (p : redSpace K m) (hp : p ≠ 0) : Box m (Fintype.card K) := by
  classical
  let S : Finset (Box m (Fintype.card K)) :=
    Finset.univ.filter fun a => p.1.coeff (boxToFinsupp a) ≠ 0
  have hS : S.Nonempty := by
    have hpnz : p.1 ≠ 0 := fun h => hp (Subtype.ext h)
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr (MvPolynomial.support_eq_empty.not.mpr hpnz)
    have hlt := (mem_redSpace_iff p.1).mp p.2 e he
    let a : Box m (Fintype.card K) := fun i => ⟨e i, hlt i⟩
    have ha : boxToFinsupp a = e := by ext i; rfl
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha ▸ MvPolynomial.mem_support_iff.mp he⟩⟩
  exact Classical.choose (Finset.exists_max_image S boxRadix hS)

private theorem leadBox_spec {K : Type} [Field K] [Fintype K] {m : ℕ}
    (p : redSpace K m) (hp : p ≠ 0) :
    p.1.coeff (boxToFinsupp (leadBox p hp)) ≠ 0 ∧
    ∀ b : Box m (Fintype.card K), boxLexGt b (leadBox p hp) →
      p.1.coeff (boxToFinsupp b) = 0 := by
  classical
  let S : Finset (Box m (Fintype.card K)) :=
    Finset.univ.filter fun a => p.1.coeff (boxToFinsupp a) ≠ 0
  have hS : S.Nonempty := by
    have hpnz : p.1 ≠ 0 := fun h => hp (Subtype.ext h)
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr (MvPolynomial.support_eq_empty.not.mpr hpnz)
    have hlt := (mem_redSpace_iff p.1).mp p.2 e he
    let a : Box m (Fintype.card K) := fun i => ⟨e i, hlt i⟩
    have ha : boxToFinsupp a = e := by ext i; rfl
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha ▸ MvPolynomial.mem_support_iff.mp he⟩⟩
  have hspec := Classical.choose_spec (Finset.exists_max_image S boxRadix hS)
  refine ⟨(Finset.mem_filter.mp hspec.1).2, fun b hgt => ?_⟩
  by_contra hnz
  have hbS : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hnz⟩
  have hle : boxRadix b ≤ boxRadix (leadBox p hp) := hspec.2 b hbS
  have hlt : boxRadix (leadBox p hp) < boxRadix b :=
    (boxLexGt_iff_radix_lt Fintype.card_pos b (leadBox p hp)).mp hgt
  omega

private theorem leadBox_eq_of_spec {K : Type} [Field K] [Fintype K] {m : ℕ}
    (p : redSpace K m) (hp : p ≠ 0) (a : Box m (Fintype.card K))
    (ha : p.1.coeff (boxToFinsupp a) ≠ 0)
    (hmax : ∀ b : Box m (Fintype.card K), boxLexGt b a → p.1.coeff (boxToFinsupp b) = 0) :
    leadBox p hp = a := by
  have hs := leadBox_spec p hp
  rcases boxLexGt_trichotomy (leadBox p hp) a with hgt | heq | hlt
  · exact False.elim (hs.1 (hmax _ hgt))
  · exact heq
  · exact False.elim (ha (hs.2 _ hlt))

private noncomputable def leadSet {K : Type} [Field K] [Fintype K] {m : ℕ}
    (U : Submodule K (redSpace K m)) : Finset (Box m (Fintype.card K)) := by
  classical
  exact Finset.univ.filter fun a => ∃ (p : redSpace K m) (hp : p ≠ 0), p ∈ U ∧ leadBox p hp = a

private theorem card_leadSet_eq_finrank {K : Type} [Field K] [Fintype K] {m : ℕ}
    (U : Submodule K (redSpace K m)) :
    (leadSet U).card = Module.finrank K U := by
  classical
  haveI : Module.Finite K (redSpace K m) :=
    Module.finite_of_finrank_pos (by rw [finrank_redSpace]; exact pow_pos Fintype.card_pos m)
  induction hdim : Module.finrank K U generalizing U with
  | zero =>
    have hbot : U = ⊥ := Submodule.finrank_eq_zero.mp hdim
    rw [Finset.card_eq_zero]
    unfold leadSet
    rw [Finset.filter_eq_empty_iff]
    rintro a _ ⟨p, hp, hpU, -⟩
    rw [hbot, Submodule.mem_bot] at hpU
    exact hp hpU
  | succ n ih =>
    have hne_bot : U ≠ ⊥ := by
      intro h; rw [h, finrank_bot] at hdim; omega
    have hne : (leadSet U).Nonempty := by
      obtain ⟨p, hpU, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      exact ⟨leadBox p hp0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hp0, hpU, rfl⟩⟩
    obtain ⟨a₀, ha₀_mem, ha₀_max⟩ := Finset.exists_max_image (leadSet U) boxRadix hne
    obtain ⟨u₀, hu₀_ne, hu₀_mem, hu₀_lead⟩ := (Finset.mem_filter.mp ha₀_mem).2
    let φ : U →ₗ[K] K :=
      { toFun := fun p => p.1.1.coeff (boxToFinsupp a₀)
        map_add' := fun p q => by simp
        map_smul' := fun c p => by simp }
    have hnz : φ ⟨u₀, hu₀_mem⟩ ≠ 0 := by
      dsimp only [φ]
      rw [← hu₀_lead]
      exact (leadBox_spec u₀ hu₀_ne).1
    let U' : Submodule K (redSpace K m) := (LinearMap.ker φ).map U.subtype
    have hU'_finrank : Module.finrank K U' = n := by
      have hU_sup : U' ⊔ Submodule.span K ({u₀} : Set (redSpace K m)) = U := by
        refine le_antisymm (sup_le (Submodule.map_subtype_le U _)
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu₀_mem))) fun v hv => ?_
        let c : K := φ ⟨v, hv⟩ * (φ ⟨u₀, hu₀_mem⟩)⁻¹
        have hwU : v - c • u₀ ∈ U := U.sub_mem hv (U.smul_mem c hu₀_mem)
        have hw_ker : (⟨v - c • u₀, hwU⟩ : U) ∈ LinearMap.ker φ := by
          rw [LinearMap.mem_ker]
          change ((v - c • u₀).1).coeff (boxToFinsupp a₀) = 0
          rw [Submodule.coe_sub, Submodule.coe_smul, MvPolynomial.coeff_sub,
            MvPolynomial.coeff_smul, smul_eq_mul]
          change φ ⟨v, hv⟩ - c * φ ⟨u₀, hu₀_mem⟩ = 0
          dsimp only [c]
          rw [mul_assoc, inv_mul_cancel₀ hnz, mul_one, sub_self]
        have hw_mem : v - c • u₀ ∈ U' :=
          Submodule.mem_map.mpr ⟨⟨v - c • u₀, hwU⟩, hw_ker, rfl⟩
        have hdecomp : v = (v - c • u₀) + c • u₀ := (sub_add_cancel v (c • u₀)).symm
        rw [hdecomp]
        exact Submodule.add_mem_sup hw_mem
          (Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton u₀)))
      have hU_inf : U' ⊓ Submodule.span K ({u₀} : Set (redSpace K m)) = ⊥ := by
        refine le_antisymm (fun v hv => ?_) bot_le
        rw [Submodule.mem_bot]
        rcases Submodule.mem_map.mp hv.1 with ⟨⟨q, hqU⟩, hqker, hqv⟩
        rcases Submodule.mem_span_singleton.mp hv.2 with ⟨c, hc⟩
        have hqeq : q = c • u₀ := hqv.trans hc.symm
        have hphi0 : φ ⟨q, hqU⟩ = 0 := LinearMap.mem_ker.mp hqker
        have hq_sub : (⟨q, hqU⟩ : U) = c • ⟨u₀, hu₀_mem⟩ := Subtype.ext hqeq
        rw [hq_sub, map_smul, smul_eq_mul] at hphi0
        have hc0 : c = 0 := (mul_eq_zero.mp hphi0).resolve_right hnz
        rw [← hc, hc0, zero_smul]
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq U'
        (Submodule.span K ({u₀} : Set (redSpace K m)))
      have hspan1 : Module.finrank K (Submodule.span K ({u₀} : Set (redSpace K m))) = 1 :=
        finrank_span_singleton hu₀_ne
      rw [hU_sup, hU_inf, finrank_bot, add_zero, hspan1, hdim] at hadd
      omega
    have hlead_eq : leadSet U' = (leadSet U).erase a₀ := by
      ext a
      simp only [leadSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨p, hp0, hpU', rfl⟩
        rcases Submodule.mem_map.mp hpU' with ⟨⟨q, hqU⟩, hqker, hqp⟩
        have hpq : q = p := hqp
        subst hpq
        have hq0 : q.1.coeff (boxToFinsupp a₀) = 0 := LinearMap.mem_ker.mp hqker
        refine ⟨?_, q, hp0, hqU, rfl⟩
        intro heq
        rw [← heq] at hq0
        exact (leadBox_spec q hp0).1 hq0
      · rintro ⟨hne_a, p, hp0, hpU, rfl⟩
        refine ⟨p, hp0, ?_, rfl⟩
        have hlt_rad : boxRadix (leadBox p hp0) < boxRadix a₀ := by
          have hle := ha₀_max (leadBox p hp0)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hp0, hpU, rfl⟩)
          exact lt_of_le_of_ne hle fun heq => hne_a (boxRadix_injective Fintype.card_pos heq)
        have hgt : boxLexGt a₀ (leadBox p hp0) :=
          (boxLexGt_iff_radix_lt Fintype.card_pos a₀ (leadBox p hp0)).mpr hlt_rad
        have hcoeff0 : p.1.coeff (boxToFinsupp a₀) = 0 := (leadBox_spec p hp0).2 a₀ hgt
        exact Submodule.mem_map.mpr ⟨⟨p, hpU⟩, LinearMap.mem_ker.mpr hcoeff0, rfl⟩
    rw [← Finset.card_erase_add_one ha₀_mem, ← hlead_eq, ih U' hU'_finrank]

private def redNat (q n : ℕ) : ℕ :=
  if n = 0 then 0 else (n - 1) % (q - 1) + 1

private theorem redNat_lt {q : ℕ} (hq : 2 ≤ q) (n : ℕ) : redNat q n < q := by
  unfold redNat
  split_ifs with h0
  · omega
  · have hpos : 0 < q - 1 := by omega
    have hlt := Nat.mod_lt (n - 1) hpos
    omega

private theorem pow_redNat {K : Type} [Field K] [Fintype K] (c : K) (n : ℕ) :
    c ^ redNat (Fintype.card K) n = c ^ n := by
  set q := Fintype.card K
  have hq2 : 2 ≤ q := Nat.succ_le_of_lt Fintype.one_lt_card
  unfold redNat
  split_ifs with h0
  · subst h0; rfl
  · have hstep : ∀ t : ℕ, c ^ ((q - 1) * t + 1) = c := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have heq : (q - 1) * (t + 1) + 1 = ((q - 1) * t + 1) + (q - 1) := by ring
        rw [heq, pow_add, ih, ← pow_succ', show q - 1 + 1 = q by omega]
        exact FiniteField.pow_card c
    have hdiv := (Nat.div_add_mod (n - 1) (q - 1)).symm
    have hn : n = ((q - 1) * ((n - 1) / (q - 1)) + 1) + ((n - 1) % (q - 1)) := by omega
    conv_rhs => rw [hn, pow_add, hstep]
    rw [pow_succ']

private def redExp {m q : ℕ} (hq : 2 ≤ q) (e : Fin m →₀ ℕ) : Box m q :=
  fun i => ⟨redNat q (e i), redNat_lt hq (e i)⟩

private noncomputable def reducePoly {K : Type} [Field K] [Fintype K] {m : ℕ}
    (p : MvPolynomial (Fin m) K) : redSpace K m :=
  ⟨∑ e ∈ p.support, MvPolynomial.monomial (boxToFinsupp (redExp (Nat.succ_le_of_lt (Fintype.one_lt_card (α := K))) e)) (p.coeff e),
    Submodule.sum_mem _ fun e _ => by
      rw [show MvPolynomial.monomial (boxToFinsupp (redExp (Nat.succ_le_of_lt (Fintype.one_lt_card (α := K))) e)) (p.coeff e) =
          p.coeff e • MvPolynomial.monomial (boxToFinsupp (redExp (Nat.succ_le_of_lt (Fintype.one_lt_card (α := K))) e)) (1 : K) by
            rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)⟩

private theorem eval_reducePoly {K : Type} [Field K] [Fintype K] {m : ℕ}
    (p : MvPolynomial (Fin m) K) (x : Fin m → K) :
    MvPolynomial.eval x (reducePoly p).1 = MvPolynomial.eval x p := by
  classical
  dsimp only [reducePoly]
  rw [map_sum]
  conv_rhs => rw [p.as_sum, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact pow_redNat (x i) (e i)

private def boxBump {m q : ℕ} (a : Box m q) (j : Fin m) (h : (a j).val + 1 < q) : Box m q :=
  fun i => if i = j then ⟨(a j).val + 1, h⟩ else a i

private theorem redExp_bump_eq {m q : ℕ} (hq : 2 ≤ q) (a : Box m q) (j : Fin m)
    (h : (a j).val + 1 < q) :
    redExp hq (boxToFinsupp a + Finsupp.single j 1) = boxBump a j h := by
  funext i
  apply Fin.ext
  simp only [redExp, boxBump, Finsupp.coe_add, Pi.add_apply, boxToFinsupp_apply,
    Finsupp.single_apply]
  by_cases hij : j = i
  · subst hij
    simp only [↓reduceIte, redNat]
    have hlt : (a j).val < q - 1 := by omega
    rw [if_neg (by omega), Nat.add_sub_cancel, Nat.mod_eq_of_lt hlt]
  · have hij' : i ≠ j := Ne.symm hij
    simp only [hij, hij', ↓reduceIte, add_zero, redNat]
    by_cases h0 : (a i).val = 0
    · simp [h0]
    · rw [if_neg h0, Nat.mod_eq_of_lt (by have := (a i).isLt; omega)]; omega

private theorem redExp_bump_lex_lt {m q : ℕ} (hq : 2 ≤ q) {a b : Box m q}
    (j : Fin m) (ha : (a j).val + 1 < q) (hab : boxLexGt a b) :
    boxLexGt (boxBump a j ha) (redExp hq (boxToFinsupp b + Finsupp.single j 1)) := by
  rcases hab with ⟨t, hpre, hlt⟩
  have hlt_val : (b t).val < (a t).val := hlt
  have hval_i : ∀ i : Fin m, i ≠ j →
      (redExp hq (boxToFinsupp b + Finsupp.single j 1) i).val = (b i).val := by
    intro i hij
    simp only [redExp, Finsupp.coe_add, Pi.add_apply, boxToFinsupp_apply,
      Finsupp.single_apply, Ne.symm hij, ↓reduceIte,
      add_zero, redNat]
    by_cases h0 : (b i).val = 0
    · simp [h0]
    · rw [if_neg h0, Nat.mod_eq_of_lt (by have := (b i).isLt; omega)]; omega
  by_cases hbj : (b j).val + 1 < q
  · rw [redExp_bump_eq hq b j hbj]
    refine ⟨t, fun i hi => ?_, ?_⟩
    · apply Fin.ext
      simp only [boxBump]
      split_ifs with hij
      · subst hij; dsimp only; rw [hpre i hi]
      · exact congrArg Fin.val (hpre i hi)
    · change (boxBump b j hbj t).val < (boxBump a j ha t).val
      simp only [boxBump]
      split_ifs with h
      · subst h; exact Nat.add_lt_add_right hlt 1
      · exact hlt
  · -- (b j).val = q - 1 > (a j).val, so t < j
    have hbj_eq : (b j).val = q - 1 := by have := (b j).isLt; omega
    have htj : t < j := by
      rcases lt_trichotomy t j with h | rfl | h
      · exact h
      · omega
      · exfalso
        have := congrArg Fin.val (hpre j h)
        omega
    refine ⟨t, fun i hi => ?_, ?_⟩
    · have hij : i ≠ j := ne_of_lt (lt_trans hi htj)
      apply Fin.ext
      rw [hval_i i hij]
      simp only [boxBump, hij, ↓reduceIte]
      exact congrArg Fin.val (hpre i hi)
    · change (redExp hq (boxToFinsupp b + Finsupp.single j 1) t).val < (boxBump a j ha t).val
      rw [hval_i t (ne_of_lt htj)]
      simp only [boxBump, ne_of_lt htj, ↓reduceIte]
      exact hlt_val

private noncomputable def upperShadow {m q : ℕ} (S : Finset (Box m q)) : Finset (Box m q) := by
  classical
  exact Finset.univ.filter fun b => ∃ a ∈ S, ∀ i : Fin m, (a i).val ≤ (b i).val

private theorem footprint_upper_bound {K : Type} [Field K] [Fintype K] {m d r : ℕ}
    (hdq : d + 1 ≤ Fintype.card K) (f : Fin r → MvPolynomial (Fin m) K)
    (hli : LinearIndependent K f) (hdeg : ∀ i : Fin r, (f i).totalDegree ≤ d) :
    ∃ S : Finset (Box m (Fintype.card K)),
      S.card = r ∧ (∀ a ∈ S, boxDeg a ≤ d) ∧
      rationalPointCount f ≤ (Fintype.card K) ^ m - (upperShadow S).card := by
  classical
  set q := Fintype.card K
  have hq2 : 2 ≤ q := Nat.succ_le_of_lt Fintype.one_lt_card
  let Z : Finset (Fin m → K) :=
    Finset.univ.filter fun x => ∀ i : Fin r, MvPolynomial.eval x (f i) = 0
  let evalZ : redSpace K m →ₗ[K] (Z → K) :=
    { toFun := fun p x => evalRedMap K m p x.1
      map_add' := fun p q => funext fun x => congrFun (map_add (evalRedMap K m) p q) x.1
      map_smul' := fun c p => funext fun x => congrFun (map_smul (evalRedMap K m) c p) x.1 }
  have hevalZ_surj : Function.Surjective evalZ := by
    intro g
    let g' : (Fin m → K) → K := fun x => if hx : x ∈ Z then g ⟨x, hx⟩ else 0
    obtain ⟨p, hp⟩ := (evalRedMap_bijective K m).2 g'
    refine ⟨p, funext fun x => ?_⟩
    dsimp only [evalZ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hp]; simp [g', x.2]
  haveI : Module.Finite K (redSpace K m) :=
    Module.finite_of_finrank_pos (by rw [finrank_redSpace]; exact pow_pos Fintype.card_pos m)
  have hcardZ : Z.card + Module.finrank K (LinearMap.ker evalZ) = q ^ m := by
    have hrn := LinearMap.finrank_range_add_finrank_ker evalZ
    rw [LinearMap.range_eq_top.mpr hevalZ_surj, finrank_top, Module.finrank_pi,
      Fintype.card_coe, finrank_redSpace] at hrn
    exact hrn
  -- Each f i belongs to redSpace K m and to ker evalZ
  have hf_red : ∀ i : Fin r, f i ∈ redSpace K m := by
    intro i
    rw [mem_redSpace_iff]
    intro e he j
    have h1 : e j ≤ e.sum (fun _ v => v) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have h2 : e.sum (fun _ v => v) ≤ (f i).totalDegree := MvPolynomial.le_totalDegree he
    have h3 := hdeg i
    omega
  let fRed : Fin r → redSpace K m := fun i => ⟨f i, hf_red i⟩
  let W : Submodule K (redSpace K m) := Submodule.span K (Set.range fRed)
  have hW_le : W ≤ LinearMap.ker evalZ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    funext x
    exact (Finset.mem_filter.mp x.2).2 i
  have hW_finrank : Module.finrank K W = r := by
    have hliRed : LinearIndependent K fRed := by
      rw [Fintype.linearIndependent_iff] at hli ⊢
      intro c hc
      exact hli c (by simpa [fRed] using congrArg Subtype.val hc)
    rw [finrank_span_eq_card hliRed, Fintype.card_fin]
  -- Show leadSet (ker evalZ) is closed under boxBump
  have hstep_upset : ∀ a ∈ leadSet (LinearMap.ker evalZ), ∀ (j : Fin m) (ha : (a j).val + 1 < q),
      boxBump a j ha ∈ leadSet (LinearMap.ker evalZ) := by
    intro a ha_mem j ha_lt
    obtain ⟨p, hp0, hpker, hplead⟩ := (Finset.mem_filter.mp ha_mem).2
    let g : redSpace K m := reducePoly (X j * p.1)
    have hg_ker : g ∈ LinearMap.ker evalZ := by
      rw [LinearMap.mem_ker]
      funext x
      change MvPolynomial.eval x.1 (reducePoly (X j * p.1)).1 = 0
      rw [eval_reducePoly, map_mul]
      have hpx : MvPolynomial.eval x.1 p.1 = 0 := congrFun (LinearMap.mem_ker.mp hpker) x
      rw [hpx, mul_zero]
    -- Show coeff (boxBump a j ha_lt) g = coeff a p ≠ 0 and all greater coeffs are 0
    have hg_coeff : ∀ c : Box m q, c = boxBump a j ha_lt ∨ boxLexGt c (boxBump a j ha_lt) →
        g.1.coeff (boxToFinsupp c) =
          if c = boxBump a j ha_lt then p.1.coeff (boxToFinsupp a) else 0 := by
      intro c hc
      dsimp only [g, reducePoly]
      rw [MvPolynomial.coeff_sum]
      have hsupp_eq : ∀ e ∈ (X j * p.1).support,
          ∃ b : Box m q, e = boxToFinsupp b + Finsupp.single j 1 ∧
            (X j * p.1).coeff e = p.1.coeff (boxToFinsupp b) := by
        intro e he
        have hnz : (X j * p.1).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
        rw [MvPolynomial.coeff_X_mul'] at hnz
        split_ifs at hnz with hje
        · have he' : e - Finsupp.single j 1 ∈ p.1.support := MvPolynomial.mem_support_iff.mpr hnz
          have hlt := (mem_redSpace_iff p.1).mp p.2 _ he'
          let b : Box m q := fun i => ⟨(e - Finsupp.single j 1 : Fin m →₀ ℕ) i, hlt i⟩
          have hb : boxToFinsupp b = e - Finsupp.single j 1 := by ext i; rfl
          refine ⟨b, ?_, ?_⟩
          · rw [hb]
            ext i
            simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
              Finsupp.single_apply]
            by_cases hij : j = i
            · subst hij
              have hpos : 0 < e j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hje)
              simp; omega
            · simp [hij]
          · rw [MvPolynomial.coeff_X_mul', if_pos hje, hb]
        · exact False.elim (hnz rfl)
      by_cases hceq : c = boxBump a j ha_lt
      · subst hceq
        rw [if_pos rfl]
        let e₀ : Fin m →₀ ℕ := boxToFinsupp a + Finsupp.single j 1
        have he₀_coeff : (X j * p.1).coeff e₀ = p.1.coeff (boxToFinsupp a) := by
          dsimp only [e₀]; rw [add_comm, MvPolynomial.coeff_X_mul]
        have he₀_supp : e₀ ∈ (X j * p.1).support := by
          rw [MvPolynomial.mem_support_iff, he₀_coeff, ← hplead]
          exact (leadBox_spec p hp0).1
        rw [Finset.sum_eq_single e₀]
        · rw [redExp_bump_eq hq2 a j ha_lt, MvPolynomial.coeff_monomial, if_pos rfl, he₀_coeff]
        · intro e he hene
          obtain ⟨b, rfl, hcoeff_b⟩ := hsupp_eq e he
          rw [MvPolynomial.coeff_monomial]
          split_ifs with heq
          · exfalso
            have hred_eq : redExp hq2 (boxToFinsupp b + Finsupp.single j 1) = boxBump a j ha_lt :=
              boxToFinsupp_injective heq
            have hbnz : p.1.coeff (boxToFinsupp b) ≠ 0 := by
              rw [← hcoeff_b]; exact MvPolynomial.mem_support_iff.mp he
            rcases boxLexGt_trichotomy b a with hgt | rfl | hlt
            · rw [← hplead] at hgt
              exact hbnz ((leadBox_spec p hp0).2 b hgt)
            · exact hene rfl
            · have hlt' := redExp_bump_lex_lt hq2 j ha_lt hlt
              rw [hred_eq] at hlt'
              exact boxLexGt_irrefl _ hlt'
          · rfl
        · intro hnot; exact False.elim (hnot he₀_supp)
      · rw [if_neg hceq]
        have hcgt : boxLexGt c (boxBump a j ha_lt) := hc.resolve_left hceq
        apply Finset.sum_eq_zero
        intro e he
        obtain ⟨b, rfl, hcoeff_b⟩ := hsupp_eq e he
        rw [MvPolynomial.coeff_monomial]
        split_ifs with heq
        · exfalso
          have hred_eq : redExp hq2 (boxToFinsupp b + Finsupp.single j 1) = c :=
            boxToFinsupp_injective heq
          have hbnz : p.1.coeff (boxToFinsupp b) ≠ 0 := by
            rw [← hcoeff_b]; exact MvPolynomial.mem_support_iff.mp he
          rcases boxLexGt_trichotomy b a with hgt | rfl | hlt
          · rw [← hplead] at hgt
            exact hbnz ((leadBox_spec p hp0).2 b hgt)
          · rw [redExp_bump_eq hq2 b j ha_lt] at hred_eq
            exact hceq hred_eq.symm
          · have hlt' := redExp_bump_lex_lt hq2 j ha_lt hlt
            rw [hred_eq] at hlt'
            exact boxLexGt_asymm hcgt hlt'
        · rfl
    have hg0 : g ≠ 0 := by
      intro hzero
      have := hg_coeff (boxBump a j ha_lt) (Or.inl rfl)
      rw [hzero, if_pos rfl] at this
      simp only [ZeroMemClass.coe_zero, MvPolynomial.coeff_zero] at this
      rw [← hplead] at this
      exact (leadBox_spec p hp0).1 this.symm
    have hg_lead : leadBox g hg0 = boxBump a j ha_lt := by
      apply leadBox_eq_of_spec
      · rw [hg_coeff _ (Or.inl rfl), if_pos rfl, ← hplead]
        exact (leadBox_spec p hp0).1
      · intro c hgt
        rw [hg_coeff c (Or.inr hgt), if_neg (fun heq => boxLexGt_irrefl _ (heq ▸ hgt))]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hg0, hg_ker, hg_lead⟩
  -- Deduce full upset closure by induction on sum of coordinate differences
  have hupset : ∀ a ∈ leadSet (LinearMap.ker evalZ), ∀ b : Box m q,
      (∀ i : Fin m, (a i).val ≤ (b i).val) → b ∈ leadSet (LinearMap.ker evalZ) := by
    intro a ha b hle
    induction hdiff : (∑ i : Fin m, ((b i).val - (a i).val)) generalizing a with
    | zero =>
      have hab : a = b := by
        funext i
        have hi0 : (b i).val - (a i).val = 0 :=
          (Finset.sum_eq_zero_iff.mp hdiff) i (Finset.mem_univ i)
        have := hle i
        exact Fin.ext (by omega)
      rwa [← hab]
    | succ s ih =>
      have hex : ∃ j : Fin m, (a j).val < (b j).val := by
        by_contra hall
        push Not at hall
        have h0 : (∑ i : Fin m, ((b i).val - (a i).val)) = 0 :=
          Finset.sum_eq_zero fun i _ => by have := hall i; omega
        omega
      obtain ⟨j, hj⟩ := hex
      have haj : (a j).val + 1 < q := lt_of_le_of_lt hj (b j).isLt
      have ha' : boxBump a j haj ∈ leadSet (LinearMap.ker evalZ) := hstep_upset a ha j haj
      have hle' : ∀ i : Fin m, (boxBump a j haj i).val ≤ (b i).val := by
        intro i; dsimp only [boxBump]; split_ifs with hij
        · subst hij; exact hj
        · exact hle i
      have hdiff' : ∑ i : Fin m, ((b i).val - (boxBump a j haj i).val) = s := by
        have hsum_eq :
            (∑ i : Fin m, ((b i).val - (boxBump a j haj i).val)) + 1 =
            ∑ i : Fin m, ((b i).val - (a i).val) := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
            ← Finset.sum_erase_add (s := Finset.univ) (a := j) _ (Finset.mem_univ j)]
          have herase :
              ∑ i ∈ Finset.univ.erase j, ((b i).val - (boxBump a j haj i).val) =
              ∑ i ∈ Finset.univ.erase j, ((b i).val - (a i).val) :=
            Finset.sum_congr rfl fun i hi => by simp [boxBump, (Finset.mem_erase.mp hi).1]
          rw [herase, add_assoc]
          congr 1
          simp only [boxBump, ↓reduceIte]
          omega
        omega
      exact ih (boxBump a j haj) ha' hle' hdiff'
  -- Set S := leadSet W
  refine ⟨leadSet W, ?_, ?_, ?_⟩
  · rw [card_leadSet_eq_finrank, hW_finrank]
  · intro a ha
    obtain ⟨p, hp0, hpW, rfl⟩ := (Finset.mem_filter.mp ha).2
    have hpdeg : p.1.totalDegree ≤ d := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hpW
      · rintro _ ⟨i, rfl⟩; exact hdeg i
      · simp
      · intro x y _ _ hx hy
        exact (MvPolynomial.totalDegree_add x.1 y.1).trans (max_le hx hy)
      · intro c x _ hx
        exact (MvPolynomial.totalDegree_smul_le c x.1).trans hx
    have hsupp : boxToFinsupp (leadBox p hp0) ∈ p.1.support :=
      MvPolynomial.mem_support_iff.mpr (leadBox_spec p hp0).1
    have hle := MvPolynomial.le_totalDegree hsupp
    have hsum : (boxToFinsupp (leadBox p hp0)).sum (fun _ v => v) = boxDeg (leadBox p hp0) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]; rfl
    omega
  · have hsub : upperShadow (leadSet W) ⊆ leadSet (LinearMap.ker evalZ) := by
      intro b hb
      obtain ⟨a, haW, hle⟩ := (Finset.mem_filter.mp hb).2
      obtain ⟨p, hp0, hpW, rfl⟩ := (Finset.mem_filter.mp haW).2
      exact hupset (leadBox p hp0)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hp0, hW_le hpW, rfl⟩) b hle
    have hcard_le : (upperShadow (leadSet W)).card ≤ Module.finrank K (LinearMap.ker evalZ) := by
      rw [← card_leadSet_eq_finrank]
      exact Finset.card_le_card hsub
    change Z.card ≤ q ^ m - (upperShadow (leadSet W)).card
    omega

/-! ### Section 4B: Clements–Lindström Theorem and Beelen–Datta Shadow Bound -/

private noncomputable def boxLayer (m q u : ℕ) : Finset (Box m q) := by
  classical
  exact Finset.univ.filter fun a => boxDeg a = u

private noncomputable def boxLe (m q d : ℕ) : Finset (Box m q) := by
  classical
  exact Finset.univ.filter fun a => boxDeg a ≤ d

private noncomputable def layerShadow {m q : ℕ} (v : ℕ) (S : Finset (Box m q)) : Finset (Box m q) := by
  classical
  exact (upperShadow S).filter fun b => boxDeg b = v

private noncomputable def stepShadow {m q : ℕ} (u : ℕ) (S : Finset (Box m q)) : Finset (Box m q) :=
  layerShadow (u + 1) S

private def IsLexInitial {m q : ℕ} (u : ℕ) (S : Finset (Box m q)) : Prop :=
  S ⊆ boxLayer m q u ∧ ∀ a ∈ S, ∀ b ∈ boxLayer m q u, boxLexGt b a → b ∈ S

private noncomputable def lexInit (m q u s : ℕ) : Finset (Box m q) := by
  classical
  exact (boxLayer m q u).filter fun a =>
    ((boxLayer m q u).filter fun b => boxLexGt b a).card < s

private theorem lexInit_isLexInitial (m q u s : ℕ) : IsLexInitial u (lexInit m q u s) := by
  classical
  refine ⟨Finset.filter_subset _ _, fun a ha b hb hgt => ?_⟩
  have ha_lt : ((boxLayer m q u).filter fun c => boxLexGt c a).card < s :=
    (Finset.mem_filter.mp ha).2
  have hsub : ((boxLayer m q u).filter fun c => boxLexGt c b) ⊆
      ((boxLayer m q u).filter fun c => boxLexGt c a) := by
    intro c hc
    rw [Finset.mem_filter] at hc ⊢
    exact ⟨hc.1, boxLexGt_trans hc.2 hgt⟩
  exact Finset.mem_filter.mpr ⟨hb, lt_of_le_of_lt (Finset.card_le_card hsub) ha_lt⟩

private theorem card_lexInit {m q u s : ℕ} (hs : s ≤ (boxLayer m q u).card) :
    (lexInit m q u s).card = s := by
  classical
  let L := boxLayer m q u
  let rank : Box m q → ℕ := fun a => (L.filter fun b => boxLexGt b a).card
  have hbij : (lexInit m q u s).card = (Finset.range s).card := by
    refine Finset.card_bij (fun a _ => rank a) ?_ ?_ ?_
    · intro a ha; exact Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
    · intro a₁ ha₁ a₂ ha₂ hr
      have h1 : a₁ ∈ L := (Finset.mem_filter.mp ha₁).1
      have h2 : a₂ ∈ L := (Finset.mem_filter.mp ha₂).1
      rcases boxLexGt_trichotomy a₁ a₂ with hgt | heq | hlt
      · exfalso
        have hsub : (L.filter fun c => boxLexGt c a₁) ⊂ (L.filter fun c => boxLexGt c a₂) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun c hc => Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hc).1, boxLexGt_trans (Finset.mem_filter.mp hc).2 hgt⟩, fun he => ?_⟩
          have : a₁ ∈ L.filter fun c => boxLexGt c a₁ := he.symm ▸ Finset.mem_filter.mpr ⟨h1, hgt⟩
          exact boxLexGt_irrefl a₁ (Finset.mem_filter.mp this).2
        exact ne_of_lt (Finset.card_lt_card hsub) hr
      · exact heq
      · exfalso
        have hsub : (L.filter fun c => boxLexGt c a₂) ⊂ (L.filter fun c => boxLexGt c a₁) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun c hc => Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hc).1, boxLexGt_trans (Finset.mem_filter.mp hc).2 hlt⟩, fun he => ?_⟩
          have : a₂ ∈ L.filter fun c => boxLexGt c a₂ := he.symm ▸ Finset.mem_filter.mpr ⟨h2, hlt⟩
          exact boxLexGt_irrefl a₂ (Finset.mem_filter.mp this).2
        exact ne_of_lt (Finset.card_lt_card hsub) hr.symm
    · intro t ht
      have ht_lt : t < s := Finset.mem_range.mp ht
      have hLcard : L.card = (boxLayer m q u).card := rfl
      obtain ⟨a, ⟨haL, hrank⟩, -⟩ := existsUnique_rank_of_strictTotalOrder (boxLexGt (m := m) (q := q))
        boxLexGt_irrefl boxLexGt_trans boxLexGt_trichotomy L (by omega : 1 ≤ t + 1) (by omega)
      refine ⟨a, Finset.mem_filter.mpr ⟨haL, by change (L.filter fun b => boxLexGt b a).card < s; omega⟩,
        by dsimp only [rank]; omega⟩
  rw [hbij, Finset.card_range]

private theorem isLexInitial_eq_lexInit {m q u : ℕ} {S : Finset (Box m q)}
    (hS : IsLexInitial u S) : S = lexInit m q u S.card := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    have haL : a ∈ boxLayer m q u := hS.1 ha
    have hsub : ((boxLayer m q u).filter fun b => boxLexGt b a) ⊂ S := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun b hb => hS.2 a ha b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2, fun heq => ?_⟩
      have : a ∈ (boxLayer m q u).filter fun b => boxLexGt b a := heq.symm ▸ ha
      exact boxLexGt_irrefl a (Finset.mem_filter.mp this).2
    exact Finset.mem_filter.mpr ⟨haL, Finset.card_lt_card hsub⟩
  · rw [card_lexInit (Finset.card_le_card hS.1)]

private theorem isLexInitial_total {m q u : ℕ} {S T : Finset (Box m q)}
    (hS : IsLexInitial u S) (hT : IsLexInitial u T) : S ⊆ T ∨ T ⊆ S := by
  rw [isLexInitial_eq_lexInit hS, isLexInitial_eq_lexInit hT]
  rcases le_total S.card T.card with hle | hle
  · exact Or.inl fun a ha => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp ha).1, lt_of_lt_of_le (Finset.mem_filter.mp ha).2 hle⟩
  · exact Or.inr fun a ha => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp ha).1, lt_of_lt_of_le (Finset.mem_filter.mp ha).2 hle⟩

private theorem stepShadow_mem_iff {m q u : ℕ} {S : Finset (Box m q)} (hS : S ⊆ boxLayer m q u)
    {b : Box m q} :
    b ∈ stepShadow u S ↔ b ∈ boxLayer m q (u + 1) ∧
      ∃ a ∈ S, ∃ (j : Fin m) (h : (a j).val + 1 < q), boxBump a j h = b := by
  classical
  simp only [stepShadow, layerShadow, upperShadow, boxLayer, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨⟨a, haS, hle⟩, hbdeg⟩
    have hadeg : boxDeg a = u := (Finset.mem_filter.mp (hS haS)).2
    have hdiff : ∑ i : Fin m, ((b i).val - (a i).val) = 1 := by
      have hadd : (∑ i : Fin m, ((b i).val - (a i).val)) + boxDeg a = boxDeg b := by
        unfold boxDeg
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hle i)
      omega
    obtain ⟨j, -, hj_pos⟩ : ∃ j ∈ (Finset.univ : Finset (Fin m)), 0 < (b j).val - (a j).val := by
      by_contra h
      push Not at h
      have : ∑ i : Fin m, ((b i).val - (a i).val) = 0 :=
        Finset.sum_eq_zero fun i hi => Nat.eq_zero_of_le_zero (h i hi)
      omega
    have hj_eq : (b j).val - (a j).val = 1 := by
      have hle1 : (b j).val - (a j).val ≤ 1 := by
        rw [← hdiff]
        exact Finset.single_le_sum (f := fun i : Fin m => (b i).val - (a i).val)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    have hother : ∀ i : Fin m, i ≠ j → (b i).val = (a i).val := by
      intro i hij
      have hpair : ((b i).val - (a i).val) + ((b j).val - (a j).val) ≤ 1 := by
        rw [← hdiff, ← Finset.sum_pair (f := fun i : Fin m => (b i).val - (a i).val) hij]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have := hle i
      omega
    refine ⟨hbdeg, a, haS, j, by have := (b j).isLt; omega, ?_⟩
    funext i
    apply Fin.ext
    dsimp only [boxBump]
    split_ifs with hij
    · subst hij; dsimp only; omega
    · exact (hother i hij).symm
  · rintro ⟨hbdeg, a, haS, j, hlt, rfl⟩
    refine ⟨⟨a, haS, fun i => ?_⟩, hbdeg⟩
    dsimp only [boxBump]; split_ifs with h
    · rw [h]; dsimp only; omega
    · exact le_rfl

/-- Beelen–Datta Lemma 3.4: the lex-largest element of `F_{v-1}` that is `≤_lex y`
is coordinatewise `≤ y`. -/
private theorem max_lex_prev_le_coord {m q v : ℕ} (hq : 0 < q) (hv : 1 ≤ v)
    (y : Box m q) (hy : y ∈ boxLayer m q v) :
    ∃ a ∈ boxLayer m q (v - 1),
      (a = y ∨ boxLexGt y a) ∧
      (∀ w ∈ boxLayer m q (v - 1), (w = y ∨ boxLexGt y w) → w = a ∨ boxLexGt a w) ∧
      (∀ i : Fin m, (a i).val ≤ (y i).val) := by
  classical
  have hy_deg : boxDeg y = v := (Finset.mem_filter.mp hy).2
  let cand : Finset (Box m q) :=
    (boxLayer m q (v - 1)).filter fun w => w = y ∨ boxLexGt y w
  have hcand_ne : cand.Nonempty := by
    have hex : ∃ j : Fin m, 0 < (y j).val := by
      by_contra h; push Not at h
      have : boxDeg y = 0 := Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (h i)
      omega
    obtain ⟨j, hj⟩ := hex
    let w : Box m q := fun i => if i = j then ⟨(y j).val - 1, by have := (y j).isLt; omega⟩ else y i
    have hw_deg : boxDeg w = v - 1 := by
      have hadd : boxDeg w + 1 = boxDeg y := by
        unfold boxDeg
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
          ← Finset.sum_erase_add (s := Finset.univ) (a := j) _ (Finset.mem_univ j)]
        have heq : ∑ i ∈ Finset.univ.erase j, (w i).val = ∑ i ∈ Finset.univ.erase j, (y i).val :=
          Finset.sum_congr rfl fun i hi => by simp [w, (Finset.mem_erase.mp hi).1]
        rw [heq, add_assoc]
        congr 1; simp only [w, ↓reduceIte]; omega
      omega
    have hw_lt : boxLexGt y w := ⟨j, fun i hi => by simp [w, ne_of_lt hi], by
      change (w j).val < (y j).val; simp only [w, ↓reduceIte]; omega⟩
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_deg⟩, Or.inr hw_lt⟩⟩
  obtain ⟨a, ha_mem, ha_max⟩ := Finset.exists_max_image cand boxRadix hcand_ne
  have ha_layer : a ∈ boxLayer m q (v - 1) := (Finset.mem_filter.mp ha_mem).1
  have ha_le_y : a = y ∨ boxLexGt y a := (Finset.mem_filter.mp ha_mem).2
  have ha_deg : boxDeg a = v - 1 := (Finset.mem_filter.mp ha_layer).2
  have ha_max' : ∀ w ∈ boxLayer m q (v - 1), (w = y ∨ boxLexGt y w) → w = a ∨ boxLexGt a w := by
    intro w hw hwy
    have hle := ha_max w (Finset.mem_filter.mpr ⟨hw, hwy⟩)
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inr ((boxLexGt_iff_radix_lt hq a w).mpr hlt)
    · exact Or.inl (boxRadix_injective hq heq)
  refine ⟨a, ha_layer, ha_le_y, ha_max', ?_⟩
  by_contra hnot
  push Not at hnot
  have hgt_ya : boxLexGt y a := by
    rcases ha_le_y with rfl | h
    · exfalso; omega
    · exact h
  rcases hgt_ya with ⟨i, hpre, hlt_i⟩
  let negSet : Finset (Fin m) := Finset.univ.filter fun l => (y l).val < (a l).val
  have hneg_ne : negSet.Nonempty := by
    rcases hnot with ⟨l, hl⟩
    exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩⟩
  let j : Fin m := negSet.min' hneg_ne
  have hj_lt : (y j).val < (a j).val := (Finset.mem_filter.mp (Finset.min'_mem negSet hneg_ne)).2
  have hij : i < j := by
    rcases lt_trichotomy j i with h | heq | h
    · exfalso; have := congrArg Fin.val (hpre j h); omega
    · exfalso; rw [← heq] at hlt_i; have : (a j).val < (y j).val := hlt_i; omega
    · exact h
  have hge_mid : ∀ l : Fin m, l < j → (a l).val ≤ (y l).val := by
    intro l hl
    by_contra hgt
    push Not at hgt
    exact not_le.mpr hl (Finset.min'_le negSet l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hgt⟩))
  -- Subcase 1: (y i).val - (a i).val > 1, OR Subcase 2: ∃ l with i < l < j and (a l).val < (y l).val
  by_cases h12 : (a i).val + 1 < (y i).val ∨ ∃ l : Fin m, i < l ∧ l < j ∧ (a l).val < (y l).val
  · let a' : Box m q := fun t =>
      if t = i then ⟨(a i).val + 1, by have := (y i).isLt; have : (a i).val < (y i).val := hlt_i; omega⟩
      else if t = j then ⟨(a j).val - 1, by have := (a j).isLt; omega⟩
      else a t
    have ha'_deg : boxDeg a' = v - 1 := by
      have hpair : (a' i).val + (a' j).val = (a i).val + (a j).val := by
        simp only [a', ↓reduceIte, ne_of_gt hij]; omega
      have hsum_eq : boxDeg a' = boxDeg a := by
        unfold boxDeg
        have hsub : ({i, j} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_sdiff hsub, ← Finset.sum_sdiff (f := fun t => (a t).val) hsub]
        have hs1 : ∑ t ∈ Finset.univ \ {i, j}, (a' t).val = ∑ t ∈ Finset.univ \ {i, j}, (a t).val :=
          Finset.sum_congr rfl fun t ht => by
            have hnt := (Finset.mem_sdiff.mp ht).2
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnt
            simp [a', hnt.1, hnt.2]
        rw [hs1, Finset.sum_pair (ne_of_lt hij), Finset.sum_pair (ne_of_lt hij), hpair]
      rw [hsum_eq, ha_deg]
    have ha'_gt_a : boxLexGt a' a := ⟨i, fun t ht => by
      simp [a', ne_of_lt ht, ne_of_lt (lt_trans ht hij)], by
      change (a i).val < (a' i).val; simp [a']⟩
    have hy_gt_a' : boxLexGt y a' := by
      rcases h12 with h1 | ⟨l, hil, hlj, hl_lt⟩
      · refine ⟨i, fun t ht => ?_, ?_⟩
        · simp [a', ne_of_lt ht, ne_of_lt (lt_trans ht hij), hpre t ht]
        · change (a' i).val < (y i).val; simp only [a', ↓reduceIte]; exact h1
      · by_cases h1 : (a i).val + 1 < (y i).val
        · refine ⟨i, fun t ht => ?_, ?_⟩
          · simp [a', ne_of_lt ht, ne_of_lt (lt_trans ht hij), hpre t ht]
          · change (a' i).val < (y i).val; simp only [a', ↓reduceIte]; exact h1
        · have hi_eq : (y i).val = (a i).val + 1 := by
            have : (a i).val < (y i).val := hlt_i; omega
          let diffSet : Finset (Fin m) :=
            Finset.univ.filter fun t => i < t ∧ t < j ∧ (a t).val < (y t).val
          have hdiff_ne : diffSet.Nonempty :=
            ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hil, hlj, hl_lt⟩⟩
          let l₀ := diffSet.min' hdiff_ne
          have hl₀_spec := (Finset.mem_filter.mp (Finset.min'_mem diffSet hdiff_ne)).2
          refine ⟨l₀, fun t ht => ?_, ?_⟩
          · rcases lt_trichotomy t i with hti | rfl | hit
            · simp [a', ne_of_lt hti, ne_of_lt (lt_trans hti hij), hpre t hti]
            · apply Fin.ext; simp [a', hi_eq]
            · have htj : t < j := lt_trans ht hl₀_spec.2.1
              have hle_t : (a t).val ≤ (y t).val := hge_mid t htj
              have hnot_lt : ¬ (a t).val < (y t).val := fun h =>
                not_le.mpr ht (Finset.min'_le diffSet t
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hit, htj, h⟩))
              apply Fin.ext; simp [a', ne_of_gt hit, ne_of_lt htj]; omega
          · change (a' l₀).val < (y l₀).val
            dsimp only [a']
            rw [if_neg (ne_of_gt hl₀_spec.1), if_neg (ne_of_lt hl₀_spec.2.1)]
            exact hl₀_spec.2.2
    have hcontra := ha_max' a' (Finset.mem_filter.mpr ⟨Finset.mem_univ a', ha'_deg⟩) (Or.inr hy_gt_a')
    rcases hcontra with heq | hgt
    · exact boxLexGt_irrefl a (heq ▸ ha'_gt_a)
    · exact boxLexGt_asymm ha'_gt_a hgt
  · -- Subcase 3: (y i).val = (a i).val + 1 and (a l).val = (y l).val for all i < l < j
    push Not at h12
    have hi_eq : (y i).val = (a i).val + 1 := by
      have : (a i).val < (y i).val := hlt_i; omega
    have hmid_eq : ∀ l : Fin m, i < l → l < j → (a l).val = (y l).val := fun l h1 h2 =>
      le_antisymm (hge_mid l h2) (h12.2 l h1 h2)
    -- Since sum y = sum a + 1, sum_{t > j} y_t > sum_{t > j} a_t, so ∃ n > j with (y n).val > 0
    have hex_n : ∃ n : Fin m, j < n ∧ 0 < (y n).val := by
      by_contra h
      push Not at h
      have hy_le : ∀ t : Fin m, t ≠ i → (y t).val ≤ (a t).val := by
        intro t hti
        rcases lt_trichotomy t j with hlt' | rfl | hgt'
        · rcases lt_trichotomy t i with h1 | rfl | h2
          · exact le_of_eq (congrArg Fin.val (hpre t h1))
          · exact False.elim (hti rfl)
          · exact le_of_eq (hmid_eq t h2 hlt').symm
        · omega
        · have : (y t).val = 0 := Nat.eq_zero_of_le_zero (h t hgt')
          omega
      have hsum_le : boxDeg y + 1 ≤ boxDeg a + 1 := by
        unfold boxDeg
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
          ← Finset.sum_erase_add (s := Finset.univ) (a := i) _ (Finset.mem_univ i)]
        have h1 : ∑ t ∈ Finset.univ.erase i, (y t).val + 1 ≤ ∑ t ∈ Finset.univ.erase i, (a t).val := by
          have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨ne_of_gt hij, Finset.mem_univ j⟩
          rw [← Finset.sum_erase_add _ _ hj_mem,
            ← Finset.sum_erase_add (s := Finset.univ.erase i) (a := j) _ hj_mem]
          have hs := Finset.sum_le_sum (s := (Finset.univ.erase i).erase j)
            (f := fun t => (y t).val) (g := fun t => (a t).val)
            fun t ht => hy_le t (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
          omega
        omega
      omega
    obtain ⟨n, hjn, hn_pos⟩ := hex_n
    let a' : Box m q := fun t => if t = n then ⟨(y n).val - 1, by have := (y n).isLt; omega⟩ else y t
    have ha'_deg : boxDeg a' = v - 1 := by
      have hadd : boxDeg a' + 1 = boxDeg y := by
        unfold boxDeg
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ n),
          ← Finset.sum_erase_add (s := Finset.univ) (a := n) _ (Finset.mem_univ n)]
        have heq : ∑ t ∈ Finset.univ.erase n, (a' t).val = ∑ t ∈ Finset.univ.erase n, (y t).val :=
          Finset.sum_congr rfl fun t ht => by simp [a', (Finset.mem_erase.mp ht).1]
        rw [heq, add_assoc]; congr 1; simp only [a', ↓reduceIte]; omega
      omega
    have hy_gt_a' : boxLexGt y a' := ⟨n, fun t ht => by simp [a', ne_of_lt ht], by
      change (a' n).val < (y n).val; simp only [a', ↓reduceIte]; omega⟩
    have ha'_gt_a : boxLexGt a' a := ⟨i, fun t ht => by
      simp [a', ne_of_lt (lt_trans (lt_trans ht hij) hjn), hpre t ht], by
      change (a i).val < (a' i).val
      simp only [a', ne_of_lt (lt_trans hij hjn), ↓reduceIte]; omega⟩
    have hcontra := ha_max' a' (Finset.mem_filter.mpr ⟨Finset.mem_univ a', ha'_deg⟩) (Or.inr hy_gt_a')
    rcases hcontra with heq | hgt
    · exact boxLexGt_irrefl a (heq ▸ ha'_gt_a)
    · exact boxLexGt_asymm ha'_gt_a hgt

private theorem stepShadow_isLexInitial {m q u : ℕ} {S : Finset (Box m q)} (hq : 0 < q)
    (hS : IsLexInitial u S) : IsLexInitial (u + 1) (stepShadow u S) := by
  classical
  refine ⟨fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2⟩, ?_⟩
  intro b hb b' hb' hgt
  obtain ⟨a, haS, hle⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
  obtain ⟨a', ha'_layer, -, ha'_max, ha'_le⟩ :=
    max_lex_prev_le_coord hq (Nat.succ_pos u) b' hb'
  have ha_lt_b' : boxLexGt b' a := by
    have hba : b = a ∨ boxLexGt b a := by
      rcases boxLexGt_trichotomy b a with h | h | h
      · exact Or.inr h
      · exact Or.inl h
      · exfalso
        rcases h with ⟨j, -, hlt⟩
        have := hle j; have : (b j).val < (a j).val := hlt; omega
    rcases hba with rfl | h
    · exact hgt
    · exact boxLexGt_trans hgt h
  have ha_le_a' : a = a' ∨ boxLexGt a' a := ha'_max a (hS.1 haS) (Or.inr ha_lt_b')
  have ha'_mem : a' ∈ S := by
    rcases ha_le_a' with rfl | hgt'
    · exact haS
    · exact hS.2 a haS a' ha'_layer hgt'
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ b', a', ha'_mem, ha'_le⟩,
    (Finset.mem_filter.mp hb').2⟩

/-- Helper for Clements–Lindström `m = 2`: shadow size of a subset of a 1D interval. -/
private theorem card_interval_shadow {A : Finset ℕ} {lo hi : ℕ}
    (hA_sub : ∀ x ∈ A, lo ≤ x ∧ x ≤ hi) (hA_ne : A.Nonempty) :
    ((A ∪ A.image (· + 1)).filter fun y => lo + 1 ≤ y ∧ y ≤ hi).card ≥ A.card - 1 ∧
    ((A ∪ A.image (· + 1)).filter fun y => lo ≤ y ∧ y ≤ hi + 1).card ≥ A.card + 1 ∧
    (A.card < hi - lo + 1 →
      ((A ∪ A.image (· + 1)).filter fun y => lo + 1 ≤ y ∧ y ≤ hi).card ≥ A.card) := by
  classical
  have h1 : ((A ∪ A.image (· + 1)).filter fun y => lo + 1 ≤ y ∧ y ≤ hi).card ≥ A.card - 1 := by
    have hsub : A.erase lo ⊆ (A ∪ A.image (· + 1)).filter fun y => lo + 1 ≤ y ∧ y ≤ hi := by
      intro x hx
      have hne : x ≠ lo := (Finset.mem_erase.mp hx).1
      have hxA : x ∈ A := (Finset.mem_erase.mp hx).2
      have hbd := hA_sub x hxA
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hxA, by omega, hbd.2⟩
    calc
      A.card - 1 ≤ (A.erase lo).card := Finset.pred_card_le_card_erase
      _ ≤ _ := Finset.card_le_card hsub
  have h2 : ((A ∪ A.image (· + 1)).filter fun y => lo ≤ y ∧ y ≤ hi + 1).card ≥ A.card + 1 := by
    let m := A.max' hA_ne
    have hmA : m ∈ A := Finset.max'_mem A hA_ne
    have hm1_not : m + 1 ∉ A := fun h => by
      have := Finset.le_max' A (m + 1) h; omega
    have hsub : insert (m + 1) A ⊆ (A ∪ A.image (· + 1)).filter fun y => lo ≤ y ∧ y ≤ hi + 1 := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxA
      · have hbd := hA_sub m hmA
        exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, hmA, rfl⟩),
          by omega, by omega⟩
      · have hbd := hA_sub x hxA
        exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hxA, hbd.1, by omega⟩
    have := Finset.card_le_card hsub
    rwa [Finset.card_insert_of_notMem hm1_not] at this
  refine ⟨h1, h2, fun hlt => ?_⟩
  by_cases hlo : lo ∈ A
  · -- Find smallest x ≥ lo with x ∈ A and x + 1 ∉ A; since A.card < hi - lo + 1, x < hi
    have hex_miss : ∃ y ∈ Finset.Icc lo hi, y ∉ A := by
      have hlo_le : lo ≤ hi := by
        obtain ⟨x, hx⟩ := hA_ne; have := hA_sub x hx; omega
      by_contra hall; push Not at hall
      have hle := Finset.card_le_card (show Finset.Icc lo hi ⊆ A from fun y hy => hall y hy)
      rw [Nat.card_Icc] at hle; omega
    let miss : Finset ℕ := (Finset.Icc lo hi).filter fun y => y ∉ A
    have hmiss_ne : miss.Nonempty := by
      rcases hex_miss with ⟨y, hy1, hy2⟩
      exact ⟨y, Finset.mem_filter.mpr ⟨hy1, hy2⟩⟩
    let y₀ := miss.min' hmiss_ne
    have hy₀_Icc : y₀ ∈ Finset.Icc lo hi := (Finset.mem_filter.mp (Finset.min'_mem miss hmiss_ne)).1
    have hy₀_not : y₀ ∉ A := (Finset.mem_filter.mp (Finset.min'_mem miss hmiss_ne)).2
    have hy₀_gt : lo < y₀ := by
      have hle := (Finset.mem_Icc.mp hy₀_Icc).1
      exact lt_of_le_of_ne hle fun h => hy₀_not (h ▸ hlo)
    have hprev_in : y₀ - 1 ∈ A := by
      by_contra hnot
      have hmem : y₀ - 1 ∈ miss := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by have := (Finset.mem_Icc.mp hy₀_Icc).2; omega⟩, hnot⟩
      have := Finset.min'_le miss (y₀ - 1) hmem
      omega
    have hsub : insert y₀ (A.erase lo) ⊆
        (A ∪ A.image (· + 1)).filter fun y => lo + 1 ≤ y ∧ y ≤ hi := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y₀ - 1, hprev_in, by omega⟩),
           by omega, (Finset.mem_Icc.mp hy₀_Icc).2⟩
      · have hne : x ≠ lo := (Finset.mem_erase.mp hx').1
        have hxA : x ∈ A := (Finset.mem_erase.mp hx').2
        have hbd := hA_sub x hxA
        exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hxA, by omega, hbd.2⟩
    have hnot_er : y₀ ∉ A.erase lo := fun h => hy₀_not (Finset.mem_erase.mp h).2
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot_er, Finset.card_erase_of_mem hlo] at hcard
    have hpos : 0 < A.card := Finset.card_pos.mpr hA_ne
    omega
  · have hsub : A ⊆ (A ∪ A.image (· + 1)).filter fun y => lo + 1 ≤ y ∧ y ≤ hi := by
      intro x hxA
      have hbd := hA_sub x hxA
      have hne : x ≠ lo := fun h => hlo (h ▸ hxA)
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hxA, by omega, hbd.2⟩
    exact Finset.card_le_card hsub

/-- Helper for Clements–Lindström: removing coordinate `j` from a `Box (m + 1) q`. -/
private def dropCoord {m q : ℕ} (j : Fin (m + 1)) (a : Box (m + 1) q) : Box m q :=
  fun i => a (j.succAbove i)

private def insCoord {m q : ℕ} (j : Fin (m + 1)) (c : Fin q) (b : Box m q) : Box (m + 1) q :=
  j.insertNth c b

private theorem dropCoord_insCoord {m q : ℕ} (j : Fin (m + 1)) (c : Fin q) (b : Box m q) :
    dropCoord j (insCoord j c b) = b := by
  funext i; simp [dropCoord, insCoord]

private theorem insCoord_dropCoord {m q : ℕ} (j : Fin (m + 1)) (a : Box (m + 1) q) :
    insCoord j (a j) (dropCoord j a) = a := by
  funext i
  refine Fin.succAboveCases j ?_ ?_ i
  · simp [insCoord]
  · intro t; simp [insCoord, dropCoord]

private theorem insCoord_self {m q : ℕ} (j : Fin (m + 1)) (c : Fin q) (b : Box m q) :
    insCoord j c b j = c := by simp [insCoord]

private theorem boxDeg_insCoord {m q : ℕ} (j : Fin (m + 1)) (c : Fin q) (b : Box m q) :
    boxDeg (insCoord j c b) = c.val + boxDeg b := by
  unfold boxDeg
  rw [Fin.sum_univ_succAbove _ j]
  simp [insCoord]

private theorem boxLexGt_insCoord_iff {m q : ℕ} (j : Fin (m + 1)) (c : Fin q)
    (b₁ b₂ : Box m q) :
    boxLexGt (insCoord j c b₁) (insCoord j c b₂) ↔ boxLexGt b₁ b₂ := by
  constructor
  · rintro ⟨k, hpre, hlt⟩
    refine Fin.succAboveCases j ?_ ?_ k hpre hlt
    · intro _ hlt'; simp [insCoord] at hlt'
    · intro t hpre' hlt'
      refine ⟨t, fun i hi => ?_, ?_⟩
      · have h := hpre' (j.succAbove i) (Fin.succAbove_lt_succAbove_iff.mpr hi)
        simpa [insCoord] using h
      · simpa [insCoord] using hlt'
  · rintro ⟨t, hpre, hlt⟩
    refine ⟨j.succAbove t, fun k hk => ?_, by simpa [insCoord] using hlt⟩
    refine Fin.succAboveCases j ?_ ?_ k hk
    · intro _; simp [insCoord]
    · intro i hi
      simp only [insCoord, Fin.insertNth_apply_succAbove]
      exact hpre i (Fin.succAbove_lt_succAbove_iff.mp hi)

/-- Clements–Lindström Theorem on the symmetric cube `{0, ..., q - 1}^m`. -/
private theorem clements_lindstrom :
    ∀ {m q u : ℕ} (hq : 0 < q) (S : Finset (Box m q)),
      S ⊆ boxLayer m q u →
      (stepShadow u (lexInit m q u S.card)).card ≤ (stepShadow u S).card := by
  classical
  intro m
  induction m with
  | zero =>
    intro q u _ S hS
    have hsub : S = lexInit 0 q u S.card := by
      apply isLexInitial_eq_lexInit
      refine ⟨hS, fun a ha b _ hgt => ?_⟩
      rcases hgt with ⟨j, -, -⟩; exact Fin.elim0 j
    rw [← hsub]
  | succ m ih =>
    cases m with
    | zero =>
      -- m + 1 = 1
      intro q u _ S hS
      have hsub : S = lexInit 1 q u S.card := by
        apply isLexInitial_eq_lexInit
        refine ⟨hS, fun a ha b hb hgt => ?_⟩
        exfalso
        have hda : (a 0).val = u := by simpa [boxLayer, boxDeg] using (Finset.mem_filter.mp (hS ha)).2
        have hdb : (b 0).val = u := by simpa [boxLayer, boxDeg] using (Finset.mem_filter.mp hb).2
        rcases hgt with ⟨j, -, hlt⟩
        have hj0 : j = 0 := Fin.ext (by have := j.isLt; omega)
        subst hj0; have : (a 0).val < (b 0).val := hlt; omega
      rw [← hsub]
    | succ m' =>
      cases m' with
      | zero =>
        -- m + 1 = 2: direct 1D interval argument on coordinate 0
        intro q u hq S hS
        by_cases hSne : S.Nonempty
        · let lo : ℕ := if u + 1 ≤ q then 0 else u - (q - 1)
          let hi : ℕ := min (q - 1) u
          let A : Finset ℕ := S.image fun a => (a 0).val
          have hA_card : A.card = S.card := by
            apply Finset.card_image_of_injOn
            intro a₁ ha₁ a₂ ha₂ heq
            have h1 : (a₁ 0).val + (a₁ 1).val = u := by
              simpa [boxLayer, boxDeg, Fin.sum_univ_two] using (Finset.mem_filter.mp (hS ha₁)).2
            have h2 : (a₂ 0).val + (a₂ 1).val = u := by
              simpa [boxLayer, boxDeg, Fin.sum_univ_two] using (Finset.mem_filter.mp (hS ha₂)).2
            funext i
            fin_cases i
            · exact Fin.ext heq
            · dsimp only at heq; exact Fin.ext (show (a₁ 1).val = (a₂ 1).val by omega)
          have hA_sub : ∀ x ∈ A, lo ≤ x ∧ x ≤ hi := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨a, haS, rfl⟩
            have hsum : (a 0).val + (a 1).val = u := by
              simpa [boxLayer, boxDeg, Fin.sum_univ_two] using (Finset.mem_filter.mp (hS haS)).2
            have h0 := (a 0).isLt; have h1 := (a 1).isLt
            dsimp only [lo, hi]; split_ifs <;> omega
          have hlo_le_hi : lo ≤ hi := by
            obtain ⟨a, ha⟩ := hSne
            have := hA_sub (a 0).val (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
            omega
          have hlayer_card : (boxLayer 2 q u).card = hi - lo + 1 := by
            rw [show hi - lo + 1 = hi + 1 - lo by omega, ← Nat.card_Icc lo hi]
            refine Finset.card_bij (fun a _ => (a 0).val) ?_ ?_ ?_
            · intro a ha
              have hsum : (a 0).val + (a 1).val = u := by
                simpa [boxLayer, boxDeg, Fin.sum_univ_two] using (Finset.mem_filter.mp ha).2
              have h0 := (a 0).isLt; have h1 := (a 1).isLt
              rw [Finset.mem_Icc]; dsimp only [lo, hi]; split_ifs <;> omega
            · intro a₁ ha₁ a₂ ha₂ heq
              have h1 : (a₁ 0).val + (a₁ 1).val = u := by
                simpa [boxLayer, boxDeg, Fin.sum_univ_two] using (Finset.mem_filter.mp ha₁).2
              have h2 : (a₂ 0).val + (a₂ 1).val = u := by
                simpa [boxLayer, boxDeg, Fin.sum_univ_two] using (Finset.mem_filter.mp ha₂).2
              funext i; fin_cases i
              · exact Fin.ext heq
              · exact Fin.ext (show (a₁ 1).val = (a₂ 1).val by omega)
            · intro x hx
              rw [Finset.mem_Icc] at hx
              have hx0 : x < q := by dsimp only [hi] at hx; omega
              have hx1 : u - x < q := by dsimp only [lo] at hx; split_ifs at hx <;> omega
              have hxu : x ≤ u := by dsimp only [hi] at hx; omega
              let a : Box 2 q := ![⟨x, hx0⟩, ⟨u - x, hx1⟩]
              refine ⟨a, ?_, rfl⟩
              simp only [boxLayer, boxDeg, Finset.mem_filter, Finset.mem_univ, true_and,
                Fin.sum_univ_two, a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
              omega
          -- Characterize stepShadow card for any T ⊆ boxLayer 2 q u via image on coord 0
          have hsh_eq : ∀ (T : Finset (Box 2 q)), T ⊆ boxLayer 2 q u →
              (stepShadow u T).card =
                let B := T.image fun a => (a 0).val
                ((B ∪ B.image (· + 1)).filter fun y =>
                  (if u + 2 ≤ q then 0 else u + 1 - (q - 1)) ≤ y ∧ y ≤ min (q - 1) (u + 1)).card := by
            intro T hT
            refine Finset.card_bij (fun b _ => (b 0).val) ?_ ?_ ?_
            · intro b hb
              obtain ⟨hbL, a, haT, j, hlt, rfl⟩ := (stepShadow_mem_iff hT).mp hb
              have hsum : (boxBump a j hlt 0).val + (boxBump a j hlt 1).val = u + 1 := by
                simpa [boxLayer, boxDeg, Fin.sum_univ_two] using (Finset.mem_filter.mp hbL).2
              have h0 := (boxBump a j hlt 0).isLt; have h1 := (boxBump a j hlt 1).isLt
              refine Finset.mem_filter.mpr ⟨?_, by split_ifs <;> omega, by omega⟩
              fin_cases j
              · exact Finset.mem_union_right _ (Finset.mem_image.mpr
                  ⟨(a 0).val, Finset.mem_image.mpr ⟨a, haT, rfl⟩, by simp [boxBump]⟩)
              · exact Finset.mem_union_left _ (Finset.mem_image.mpr
                  ⟨a, haT, by simp [boxBump]⟩)
            · intro b₁ hb₁ b₂ hb₂ heq
              have h1 : (b₁ 0).val + (b₁ 1).val = u + 1 := by
                simpa [boxLayer, boxDeg, Fin.sum_univ_two] using
                  (Finset.mem_filter.mp ((stepShadow_mem_iff hT).mp hb₁).1).2
              have h2 : (b₂ 0).val + (b₂ 1).val = u + 1 := by
                simpa [boxLayer, boxDeg, Fin.sum_univ_two] using
                  (Finset.mem_filter.mp ((stepShadow_mem_iff hT).mp hb₂).1).2
              funext i; fin_cases i
              · exact Fin.ext heq
              · exact Fin.ext (show (b₁ 1).val = (b₂ 1).val by omega)
            · intro y hy
              obtain ⟨hyU, hylo, hyhi⟩ := Finset.mem_filter.mp hy
              have hy0 : y < q := by omega
              have hy1 : u + 1 - y < q := by split_ifs at hylo <;> omega
              have hyu : y ≤ u + 1 := by omega
              let b : Box 2 q := ![⟨y, hy0⟩, ⟨u + 1 - y, hy1⟩]
              have hbL : b ∈ boxLayer 2 q (u + 1) := by
                simp only [boxLayer, boxDeg, Finset.mem_filter, Finset.mem_univ, true_and,
                  Fin.sum_univ_two, b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
                omega
              refine ⟨b, (stepShadow_mem_iff hT).mpr ⟨hbL, ?_⟩, rfl⟩
              rcases Finset.mem_union.mp hyU with h1 | h2
              · rcases Finset.mem_image.mp h1 with ⟨a, haT, rfl⟩
                have ha_sum : (a 0).val + (a 1).val = u := by
                  simpa [boxLayer, boxDeg, Fin.sum_univ_two] using (Finset.mem_filter.mp (hT haT)).2
                refine ⟨a, haT, 1, by omega, ?_⟩
                funext i; fin_cases i
                · simp [boxBump, b]
                · apply Fin.ext; simp [boxBump, b]; omega
              · rcases Finset.mem_image.mp h2 with ⟨x, hx, rfl⟩
                rcases Finset.mem_image.mp hx with ⟨a, haT, rfl⟩
                have ha_sum : (a 0).val + (a 1).val = u := by
                  simpa [boxLayer, boxDeg, Fin.sum_univ_two] using (Finset.mem_filter.mp (hT haT)).2
                refine ⟨a, haT, 0, by omega, ?_⟩
                funext i; fin_cases i
                · simp [boxBump, b]
                · apply Fin.ext; simp [boxBump, b]; omega
          -- Compare for S vs L := lexInit 2 q u S.card
          have hLS_sub : lexInit 2 q u S.card ⊆ boxLayer 2 q u := Finset.filter_subset _ _
          have hLS_card : (lexInit 2 q u S.card).card = S.card :=
            card_lexInit (Finset.card_le_card hS)
          rw [hsh_eq S hS, hsh_eq (lexInit 2 q u S.card) hLS_sub]
          -- Image of lexInit 2 q u S.card on coord 0 is Icc (hi + 1 - S.card) hi
          let AL := (lexInit 2 q u S.card).image fun a => (a 0).val
          have hAL_sub : AL ⊆ Finset.Icc (hi + 1 - S.card) hi := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨a, haL, rfl⟩
            have ha_mem := Finset.mem_filter.mp haL
            have ha_sum : (a 0).val + (a 1).val = u := by
              simpa [boxLayer, boxDeg, Fin.sum_univ_two] using (Finset.mem_filter.mp ha_mem.1).2
            have ha_bd : lo ≤ (a 0).val ∧ (a 0).val ≤ hi := by
              have h0 := (a 0).isLt; have h1 := (a 1).isLt
              dsimp only [lo, hi]; split_ifs <;> omega
            -- Every z with (a 0).val < z ≤ hi gives a strictly lex-greater element in boxLayer 2 q u
            have hgt_card : hi - (a 0).val ≤
                ((boxLayer 2 q u).filter fun b => boxLexGt b a).card := by
              have hcard_Ioc : (Finset.Ioc (a 0).val hi).card = hi - (a 0).val := Nat.card_Ioc _ _
              rw [← hcard_Ioc]
              refine Finset.card_le_card_of_injOn (fun z =>
                if hz : z ∈ Finset.Ioc (a 0).val hi then
                  ![⟨z, by have := (Finset.mem_Ioc.mp hz).2; dsimp only [hi] at this; omega⟩,
                    ⟨u - z, by have h1 := (Finset.mem_Ioc.mp hz).1; have h2 := (Finset.mem_Ioc.mp hz).2
                               dsimp only [lo, hi] at ha_bd h2; omega⟩]
                else a) ?_ ?_
              · intro z hz
                dsimp only
                rw [dif_pos (Finset.mem_coe.mp hz), Finset.mem_coe, Finset.mem_filter]
                have hz1 := (Finset.mem_Ioc.mp (Finset.mem_coe.mp hz)).1
                have hz2 := (Finset.mem_Ioc.mp (Finset.mem_coe.mp hz)).2
                refine ⟨?_, ⟨0, fun i hi' => False.elim (Nat.not_lt_zero i.val hi'), ?_⟩⟩
                · simp only [boxLayer, boxDeg, Finset.mem_filter, Finset.mem_univ, true_and,
                    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
                  dsimp only [hi] at hz2; omega
                · change (a 0).val < z; exact hz1
              · intro z₁ hz₁ z₂ hz₂ heq
                dsimp only at heq
                rw [dif_pos (Finset.mem_coe.mp hz₁), dif_pos (Finset.mem_coe.mp hz₂)] at heq
                have := congrArg (fun f : Box 2 q => (f 0).val) heq
                simpa using this
            have hlt_S : ((boxLayer 2 q u).filter fun b => boxLexGt b a).card < S.card := ha_mem.2
            rw [Finset.mem_Icc]; omega
          have hAL_union : AL ∪ AL.image (· + 1) ⊆ Finset.Icc (hi + 1 - S.card) (hi + 1) := by
            intro y hy
            rcases Finset.mem_union.mp hy with h1 | h2
            · have := Finset.mem_Icc.mp (hAL_sub h1); rw [Finset.mem_Icc]; omega
            · rcases Finset.mem_image.mp h2 with ⟨x, hx, rfl⟩
              have := Finset.mem_Icc.mp (hAL_sub hx); rw [Finset.mem_Icc]; omega
          have hbound_A := card_interval_shadow hA_sub (hSne.image _)
          by_cases huq : u + 2 ≤ q
          · -- lo = 0, lo' = 0, hi' = u + 1 = hi + 1
            have hlo0 : lo = 0 := by dsimp only [lo]; rw [if_pos (by omega)]
            have hhi_eq : hi = u := by dsimp only [hi]; omega
            have h1 : ((AL ∪ AL.image (· + 1)).filter fun y =>
                (if u + 2 ≤ q then 0 else u + 1 - (q - 1)) ≤ y ∧ y ≤ min (q - 1) (u + 1)).card ≤
                S.card + 1 := by
              have hsub : ((AL ∪ AL.image (· + 1)).filter fun y =>
                  (if u + 2 ≤ q then 0 else u + 1 - (q - 1)) ≤ y ∧ y ≤ min (q - 1) (u + 1)) ⊆
                  Finset.Icc (hi + 1 - S.card) (hi + 1) :=
                (Finset.filter_subset _ _).trans hAL_union
              have hle := Finset.card_le_card hsub
              rw [Nat.card_Icc] at hle
              have hSc : S.card ≤ hi + 1 := by
                have := Finset.card_le_card hS; rw [hlayer_card, hlo0] at this; omega
              omega
            have h2 : S.card + 1 ≤
                ((A ∪ A.image (· + 1)).filter fun y =>
                  (if u + 2 ≤ q then 0 else u + 1 - (q - 1)) ≤ y ∧ y ≤ min (q - 1) (u + 1)).card := by
              have hfilt_eq :
                  ((A ∪ A.image (· + 1)).filter fun y =>
                    (if u + 2 ≤ q then 0 else u + 1 - (q - 1)) ≤ y ∧ y ≤ min (q - 1) (u + 1)) =
                  ((A ∪ A.image (· + 1)).filter fun y => lo ≤ y ∧ y ≤ hi + 1) := by
                congr 1; funext y; rw [if_pos huq, hlo0, hhi_eq]; simp [min_eq_right (by omega : u + 1 ≤ q - 1)]
              rw [hfilt_eq, ← hA_card]
              exact hbound_A.2.1
            exact h1.trans h2
          · -- u + 1 ≥ q: lo' = lo + 1, hi' = q - 1 = hi
            have hlo' : (if u + 2 ≤ q then 0 else u + 1 - (q - 1)) = lo + 1 := by
              rw [if_neg huq]; dsimp only [lo]; split_ifs <;> omega
            have hhi' : min (q - 1) (u + 1) = hi := by dsimp only [hi]; omega
            rw [hlo', hhi']
            by_cases hfull : S.card = hi - lo + 1
            · -- S = boxLayer 2 q u = lexInit 2 q u S.card
              have heqS : S = boxLayer 2 q u :=
                Finset.eq_of_subset_of_card_le hS (by rw [hlayer_card, hfull])
              have heqL : lexInit 2 q u S.card = boxLayer 2 q u :=
                Finset.eq_of_subset_of_card_le hLS_sub (by rw [hLS_card, hlayer_card, hfull])
              dsimp only
              rw [heqL, heqS]
            · have hlt_S : A.card < hi - lo + 1 := by
                have := Finset.card_le_card hS; rw [hlayer_card] at this; omega
              have h1 : ((AL ∪ AL.image (· + 1)).filter fun y => lo + 1 ≤ y ∧ y ≤ hi).card ≤ S.card := by
                have hsub : ((AL ∪ AL.image (· + 1)).filter fun y => lo + 1 ≤ y ∧ y ≤ hi) ⊆
                    Finset.Icc (hi + 1 - S.card) hi := by
                  intro y hy
                  have h1 := Finset.mem_Icc.mp (hAL_union (Finset.mem_filter.mp hy).1)
                  have h2 := (Finset.mem_filter.mp hy).2
                  exact Finset.mem_Icc.mpr ⟨h1.1, h2.2⟩
                have hle := Finset.card_le_card hsub
                rw [Nat.card_Icc] at hle
                have hSc : S.card ≤ hi + 1 := by
                  have := Finset.card_le_card hS; rw [hlayer_card] at this; omega
                omega
              have h2 : S.card ≤ ((A ∪ A.image (· + 1)).filter fun y => lo + 1 ≤ y ∧ y ≤ hi).card := by
                rw [← hA_card]; exact hbound_A.2.2 hlt_S
              exact h1.trans h2
        · -- S = ∅
          rw [Finset.not_nonempty_iff_eq_empty] at hSne
          subst hSne
          have hemp : lexInit 2 q u 0 = ∅ := by simp [lexInit]
          simp [hemp]
      | succ n =>
        -- m + 1 = n + 3 ≥ 3: coordinate compression + single-swap argument
        let M : ℕ := n + 3
        change ∀ {q u : ℕ}, 0 < q → ∀ S ⊆ boxLayer M q u,
          (stepShadow u (lexInit M q u S.card)).card ≤ (stepShadow u S).card
        intro q u hq S hS
        let Fam : Finset (Finset (Box M q)) :=
          Finset.univ.filter fun T =>
            T ⊆ boxLayer M q u ∧ T.card = S.card ∧ (stepShadow u T).card ≤ (stepShadow u S).card
        have hFam_ne : Fam.Nonempty := ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS, rfl, le_rfl⟩⟩
        obtain ⟨T, hT_mem, hT_max⟩ :=
          Finset.exists_max_image Fam (fun T => ∑ a ∈ T, boxRadix a) hFam_ne
        obtain ⟨hT_sub, hT_card, hT_sh⟩ := (Finset.mem_filter.mp hT_mem).2
        -- Step 1: T is C_j-compressed for every coordinate j : Fin M
        have hT_comp : ∀ (j : Fin M), ∀ a ∈ T, ∀ b ∈ boxLayer M q u,
            a j = b j → boxLexGt b a → b ∈ T := by
          intro j
          -- Define C_j(T) by replacing each c-slice along coordinate j with its lex-initial segment
          let sliceT : Fin q → Finset (Box (n + 2) q) := fun c =>
            (T.filter fun a => a j = c).image (dropCoord j)
          let sliceC : Fin q → Finset (Box (n + 2) q) := fun c =>
            lexInit (n + 2) q (u - c.val) (sliceT c).card
          let CT : Finset (Box M q) :=
            (Finset.univ.filter fun c : Fin q => c.val ≤ u).biUnion fun c =>
              (sliceC c).image (insCoord j c)
          have hsliceT_sub : ∀ c : Fin q, c.val ≤ u → sliceT c ⊆ boxLayer (n + 2) q (u - c.val) := by
            intro c hcu b hb
            rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
            have haT := (Finset.mem_filter.mp ha).1
            have haj := (Finset.mem_filter.mp ha).2
            have hdeg := (Finset.mem_filter.mp (hT_sub haT)).2
            have hsum := boxDeg_insCoord j (a j) (dropCoord j a)
            rw [insCoord_dropCoord, haj] at hsum
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          have hsliceT_card : ∀ c : Fin q, (sliceT c).card = (T.filter fun a => a j = c).card := by
            intro c
            apply Finset.card_image_of_injOn
            intro a₁ ha₁ a₂ ha₂ heq
            have h1 := (Finset.mem_filter.mp ha₁).2
            have h2 := (Finset.mem_filter.mp ha₂).2
            rw [← insCoord_dropCoord j a₁, ← insCoord_dropCoord j a₂, h1, h2, heq]
          have hsliceC_card : ∀ c : Fin q, c.val ≤ u → (sliceC c).card = (sliceT c).card := fun c hcu =>
            card_lexInit (Finset.card_le_card (hsliceT_sub c hcu))
          have hCT_disj : Set.PairwiseDisjoint
              (Finset.univ.filter fun c : Fin q => c.val ≤ u : Set (Fin q))
              (fun c => (sliceC c).image (insCoord j c)) := by
            intro c₁ _ c₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro a ha₁ ha₂
            rcases Finset.mem_image.mp ha₁ with ⟨b₁, _, rfl⟩
            rcases Finset.mem_image.mp ha₂ with ⟨b₂, _, heq⟩
            have := congrArg (fun f : Box M q => f j) heq
            simp only [insCoord_self] at this
            exact hne this.symm
          have hCT_sub : CT ⊆ boxLayer M q u := by
            intro a ha
            rcases Finset.mem_biUnion.mp ha with ⟨c, hc, ha'⟩
            have hcu : c.val ≤ u := (Finset.mem_filter.mp hc).2
            rcases Finset.mem_image.mp ha' with ⟨b, hb, rfl⟩
            have hbdeg : boxDeg b = u - c.val :=
              (Finset.mem_filter.mp ((Finset.filter_subset _ _) hb)).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [boxDeg_insCoord, hbdeg]; omega⟩
          have hCT_card : CT.card = T.card := by
            rw [Finset.card_biUnion hCT_disj]
            have hT_part : T.card = ∑ c ∈ Finset.univ.filter (fun c : Fin q => c.val ≤ u),
                (T.filter fun a => a j = c).card := by
              rw [← Finset.card_biUnion]
              · congr 1; ext a
                simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · intro haT
                  have hdeg : boxDeg a = u := (Finset.mem_filter.mp (hT_sub haT)).2
                  have hle : (a j).val ≤ u := by
                    rw [← hdeg]
                    exact Finset.single_le_sum (f := fun i : Fin M => (a i).val)
                      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
                  exact ⟨a j, hle, haT, rfl⟩
                · rintro ⟨_, _, haT, _⟩; exact haT
              · intro c₁ _ c₂ _ hne
                change Disjoint _ _
                rw [Finset.disjoint_left]
                intro a h1 h2
                exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
            rw [hT_part]
            refine Finset.sum_congr rfl fun c hc => ?_
            have hcu : c.val ≤ u := (Finset.mem_filter.mp hc).2
            rw [Finset.card_image_of_injective _ (fun b₁ b₂ h => by
              have := congrArg (dropCoord j) h; simpa [dropCoord_insCoord] using this),
              hsliceC_card c hcu, hsliceT_card c]
          -- Show (stepShadow u CT).card ≤ (stepShadow u T).card slice by slice on coord j
          have hCT_sh : (stepShadow u CT).card ≤ (stepShadow u T).card := by
            have hsh_part : ∀ (U : Finset (Box M q)), U ⊆ boxLayer M q u →
                (stepShadow u U).card =
                  ∑ c : Fin q, ((stepShadow u U).filter fun b => b j = c).card := by
              intro U _
              rw [← Finset.card_biUnion]
              · congr 1; ext b; simp
              · intro c₁ _ c₂ _ hne
                change Disjoint _ _
                rw [Finset.disjoint_left]; intro b h1 h2
                exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
            rw [hsh_part CT hCT_sub, hsh_part T hT_sub]
            refine Finset.sum_le_sum fun c _ => ?_
            by_cases hcu1 : c.val ≤ u + 1
            · -- Image of slice c under dropCoord j
              have hslice_sh : ∀ (U : Finset (Box M q)) (hU : U ⊆ boxLayer M q u)
                  (sU : Fin q → Finset (Box (n + 2) q))
                  (hsU : ∀ d : Fin q, sU d = (U.filter fun a => a j = d).image (dropCoord j)),
                  ((stepShadow u U).filter fun b => b j = c).card =
                    ((if hc : c.val ≤ u then stepShadow (u - c.val) (sU c) else ∅) ∪
                     (if hc0 : 0 < c.val then sU ⟨c.val - 1, by have := c.isLt; omega⟩ else ∅)).card := by
                intro U hU sU hsU
                refine Finset.card_bij (fun b _ => dropCoord j b) ?_ ?_ ?_
                · intro b hb
                  have hb_sh := (Finset.mem_filter.mp hb).1
                  have hbj := (Finset.mem_filter.mp hb).2
                  obtain ⟨hbL, a, haU, k, hlt, rfl⟩ := (stepShadow_mem_iff hU).mp hb_sh
                  have hb_deg : boxDeg (boxBump a k hlt) = u + 1 := (Finset.mem_filter.mp hbL).2
                  have hdrop_deg : boxDeg (dropCoord j (boxBump a k hlt)) = u + 1 - c.val := by
                    have := boxDeg_insCoord j c (dropCoord j (boxBump a k hlt))
                    rw [← hbj, insCoord_dropCoord, hb_deg] at this; omega
                  by_cases hkj : k = j
                  · subst hkj
                    have hcpos : 0 < c.val := by
                      have : (boxBump a k hlt k).val = c.val := congrArg (Fin.val : Fin q → ℕ) hbj
                      simp only [boxBump, ↓reduceIte] at this; omega
                    have hak : a k = ⟨c.val - 1, by have := c.isLt; omega⟩ := by
                      have : (boxBump a k hlt k).val = c.val := congrArg (Fin.val : Fin q → ℕ) hbj
                      simp only [boxBump, ↓reduceIte] at this; exact Fin.ext (by dsimp only; omega)
                    have hdrop_eq : dropCoord k (boxBump a k hlt) = dropCoord k a := by
                      funext t; simp [dropCoord, boxBump, Fin.succAbove_ne]
                    rw [Finset.mem_union, dif_pos hcpos, hdrop_eq]
                    right
                    rw [hsU]
                    exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨haU, hak⟩, rfl⟩
                  · have haj : a j = c := by
                      rw [← hbj]; simp [boxBump, Ne.symm hkj]
                    have hcu : c.val ≤ u := by
                      have := (Finset.mem_filter.mp (hU haU)).2
                      have := boxDeg_insCoord j (a j) (dropCoord j a)
                      rw [insCoord_dropCoord, haj] at this; omega
                    rw [Finset.mem_union, dif_pos hcu]
                    refine Or.inl ?_
                    have hmem_sU : dropCoord j a ∈ sU c := by
                      rw [hsU]; exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨haU, haj⟩, rfl⟩
                    have hle_drop : ∀ t : Fin (n + 2), (dropCoord j a t).val ≤ (dropCoord j (boxBump a k hlt) t).val := by
                      intro t; simp only [dropCoord, boxBump]; split_ifs with h
                      · rw [h]; dsimp only; omega
                      · exact le_rfl
                    have hdeg_eq : u - c.val + 1 = u + 1 - c.val := by omega
                    exact Finset.mem_filter.mpr
                      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, dropCoord j a, hmem_sU, hle_drop⟩,
                       by omega⟩
                · intro b₁ hb₁ b₂ hb₂ heq
                  rw [← insCoord_dropCoord j b₁, ← insCoord_dropCoord j b₂,
                    (Finset.mem_filter.mp hb₁).2, (Finset.mem_filter.mp hb₂).2, heq]
                · intro b hb
                  refine ⟨insCoord j c b, ?_, dropCoord_insCoord j c b⟩
                  rw [Finset.mem_filter]
                  refine ⟨?_, insCoord_self j c b⟩
                  rcases Finset.mem_union.mp hb with h1 | h2
                  · by_cases hc : c.val ≤ u
                    · rw [dif_pos hc] at h1
                      have hb_deg : boxDeg b = u - c.val + 1 := (Finset.mem_filter.mp h1).2
                      obtain ⟨a', ha'sU, hle⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
                      rw [hsU] at ha'sU
                      rcases Finset.mem_image.mp ha'sU with ⟨a, ha, rfl⟩
                      have haU := (Finset.mem_filter.mp ha).1
                      have haj := (Finset.mem_filter.mp ha).2
                      refine Finset.mem_filter.mpr
                        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, haU, fun i => ?_⟩, ?_⟩
                      · refine Fin.succAboveCases j ?_ ?_ i
                        · rw [insCoord_self, haj]
                        · intro t; simp only [insCoord, Fin.insertNth_apply_succAbove]; exact hle t
                      · rw [boxDeg_insCoord, hb_deg]; omega
                    · rw [dif_neg hc] at h1; simp at h1
                  · by_cases hc0 : 0 < c.val
                    · rw [dif_pos hc0] at h2
                      rw [hsU] at h2
                      rcases Finset.mem_image.mp h2 with ⟨a, ha, rfl⟩
                      have haU := (Finset.mem_filter.mp ha).1
                      have haj := (Finset.mem_filter.mp ha).2
                      have ha_deg : boxDeg a = u := (Finset.mem_filter.mp (hU haU)).2
                      have hdrop_deg : boxDeg (dropCoord j a) = u - (c.val - 1) := by
                        have := boxDeg_insCoord j (a j) (dropCoord j a)
                        rw [insCoord_dropCoord, haj] at this; dsimp only at this; omega
                      refine Finset.mem_filter.mpr
                        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, haU, fun i => ?_⟩, ?_⟩
                      · refine Fin.succAboveCases j ?_ ?_ i
                        · rw [insCoord_self, haj]; dsimp only; omega
                        · intro t; simp [insCoord, dropCoord]
                      · rw [boxDeg_insCoord, hdrop_deg]; omega
                    · rw [dif_neg hc0] at h2; simp at h2
              have hsC_eq : ∀ d : Fin q,
                  (CT.filter fun a => a j = d).image (dropCoord j) =
                    if d.val ≤ u then sliceC d else ∅ := by
                intro d
                ext b
                simp only [Finset.mem_image, Finset.mem_filter, CT, Finset.mem_biUnion,
                  Finset.mem_univ, true_and]
                split_ifs with hdu
                · constructor
                  · rintro ⟨a, ⟨⟨c', hc', b', hb', rfl⟩, haj⟩, rfl⟩
                    rw [insCoord_self] at haj; subst haj
                    rwa [dropCoord_insCoord]
                  · intro hb
                    exact ⟨insCoord j d b, ⟨⟨d, hdu, b, hb, rfl⟩, insCoord_self j d b⟩,
                      dropCoord_insCoord j d b⟩
                · simp only [Finset.notMem_empty, iff_false]
                  rintro ⟨a, ⟨⟨c', hc', b', -, rfl⟩, haj⟩, -⟩
                  rw [insCoord_self] at haj; subst haj; exact hdu hc'
              rw [hslice_sh CT hCT_sub (fun d => (CT.filter fun a => a j = d).image (dropCoord j)) (fun _ => rfl),
                hslice_sh T hT_sub sliceT (fun _ => rfl)]
              -- Both parts in CT are lex-initial in boxLayer (n + 2) q (u + 1 - c.val)!
              have hpart1_init : IsLexInitial (u + 1 - c.val)
                  (if hc : c.val ≤ u then stepShadow (u - c.val) ((CT.filter fun a => a j = c).image (dropCoord j)) else ∅) := by
                split_ifs with hc
                · rw [hsC_eq c, if_pos hc]
                  have heq : u - c.val + 1 = u + 1 - c.val := by omega
                  rw [← heq]
                  exact stepShadow_isLexInitial hq (lexInit_isLexInitial _ _ _ _)
                · exact ⟨Finset.empty_subset _, fun _ ha => by simp at ha⟩
              have hpart2_init : IsLexInitial (u + 1 - c.val)
                  (if hc0 : 0 < c.val then (CT.filter fun a => a j = ⟨c.val - 1, by have := c.isLt; omega⟩).image (dropCoord j) else ∅) := by
                split_ifs with hc0
                · rw [hsC_eq, if_pos (by dsimp only; omega)]
                  have heq : u - (c.val - 1) = u + 1 - c.val := by omega
                  dsimp only [sliceC]
                  rw [heq]
                  exact lexInit_isLexInitial _ _ _ _
                · exact ⟨Finset.empty_subset _, fun _ ha => by simp at ha⟩
              have h1_le : (if hc : c.val ≤ u then stepShadow (u - c.val)
                  ((CT.filter fun a => a j = c).image (dropCoord j)) else ∅).card ≤
                  (if hc : c.val ≤ u then stepShadow (u - c.val) (sliceT c) else ∅).card := by
                split_ifs with hc
                · rw [hsC_eq c, if_pos hc]
                  exact ih hq (sliceT c) (hsliceT_sub c hc)
                · exact le_rfl
              have h2_le : (if hc0 : 0 < c.val then
                  (CT.filter fun a => a j = ⟨c.val - 1, by have := c.isLt; omega⟩).image (dropCoord j) else ∅).card ≤
                  (if hc0 : 0 < c.val then sliceT ⟨c.val - 1, by have := c.isLt; omega⟩ else ∅).card := by
                split_ifs with hc0
                · rw [hsC_eq, if_pos (by dsimp only; omega), hsliceC_card _ (by dsimp only; omega)]
                · exact le_rfl
              rcases isLexInitial_total hpart1_init hpart2_init with hsub | hsub
              · rw [Finset.union_eq_right.mpr hsub]
                exact h2_le.trans (Finset.card_le_card Finset.subset_union_right)
              · rw [Finset.union_eq_left.mpr hsub]
                exact h1_le.trans (Finset.card_le_card Finset.subset_union_left)
            · -- c.val > u + 1: both sides are 0
              have hemp : ((stepShadow u CT).filter fun b => b j = c) = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro b hb hbj
                have hdeg : boxDeg b = u + 1 := (Finset.mem_filter.mp hb).2
                have hle : (b j).val ≤ u + 1 := by
                  rw [← hdeg]
                  exact Finset.single_le_sum (f := fun i : Fin M => (b i).val)
                    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
                rw [hbj] at hle; omega
              rw [hemp, Finset.card_empty]; exact Nat.zero_le _
          -- Now CT ∈ Fam! Compare ∑ boxRadix on T vs CT
          have hCT_fam : CT ∈ Fam :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ CT, hCT_sub, hCT_card.trans hT_card, hCT_sh.trans hT_sh⟩
          have hrad_le_max : ∑ a ∈ CT, boxRadix a ≤ ∑ a ∈ T, boxRadix a := hT_max CT hCT_fam
          -- Compare slice-by-slice: for each c ≤ u, sum of boxRadix over sliceC c ≥ sum over sliceT c,
          -- with strict inequality if sliceC c ≠ sliceT c
          have hslice_rad : ∀ c : Fin q, c.val ≤ u →
              (∑ a ∈ T.filter (fun a => a j = c), boxRadix a) ≤
                ∑ a ∈ (sliceC c).image (insCoord j c), boxRadix a ∧
              (sliceT c ≠ sliceC c →
                (∑ a ∈ T.filter (fun a => a j = c), boxRadix a) <
                  ∑ a ∈ (sliceC c).image (insCoord j c), boxRadix a) := by
            intro c hcu
            let f : Box (n + 2) q → ℕ := fun b => boxRadix (insCoord j c b)
            have hf_strict : ∀ b₁ b₂ : Box (n + 2) q, boxLexGt b₁ b₂ → f b₂ < f b₁ := fun b₁ b₂ h =>
              (boxLexGt_iff_radix_lt hq _ _).mp ((boxLexGt_insCoord_iff j c b₁ b₂).mpr h)
            have hsum_T : ∑ a ∈ T.filter (fun a => a j = c), boxRadix a = ∑ b ∈ sliceT c, f b := by
              rw [Finset.sum_image]
              · refine Finset.sum_congr rfl fun a ha => ?_
                dsimp only [f]; rw [← (Finset.mem_filter.mp ha).2, insCoord_dropCoord]
              · intro a₁ ha₁ a₂ ha₂ heq
                rw [← insCoord_dropCoord j a₁, ← insCoord_dropCoord j a₂,
                  (Finset.mem_filter.mp ha₁).2, (Finset.mem_filter.mp ha₂).2, heq]
            have hsum_C : ∑ a ∈ (sliceC c).image (insCoord j c), boxRadix a = ∑ b ∈ sliceC c, f b :=
              Finset.sum_image fun b₁ _ b₂ _ h => by
                have := congrArg (dropCoord j) h; simpa [dropCoord_insCoord] using this
            rw [hsum_T, hsum_C]
            have hcard_eq : (sliceT c \ sliceC c).card = (sliceC c \ sliceT c).card := by
              have h1 := Finset.card_sdiff_add_card_inter (sliceT c) (sliceC c)
              have h2 := Finset.card_sdiff_add_card_inter (sliceC c) (sliceT c)
              rw [Finset.inter_comm] at h2
              have h3 := hsliceC_card c hcu
              omega
            have hall_gt : ∀ b₁ ∈ sliceC c \ sliceT c, ∀ b₂ ∈ sliceT c \ sliceC c, f b₂ < f b₁ := by
              intro b₁ hb₁ b₂ hb₂
              apply hf_strict
              have h1 : b₁ ∈ sliceC c := (Finset.mem_sdiff.mp hb₁).1
              have h2_not : b₂ ∉ sliceC c := (Finset.mem_sdiff.mp hb₂).2
              have h2_L : b₂ ∈ boxLayer (n + 2) q (u - c.val) :=
                hsliceT_sub c hcu (Finset.mem_sdiff.mp hb₂).1
              rcases boxLexGt_trichotomy b₁ b₂ with hgt | rfl | hlt
              · exact hgt
              · exact False.elim (h2_not h1)
              · exact False.elim (h2_not ((lexInit_isLexInitial _ _ _ _).2 b₁ h1 b₂ h2_L hlt))
            have hsplit_T : ∑ b ∈ sliceT c, f b =
                ∑ b ∈ sliceT c \ sliceC c, f b + ∑ b ∈ sliceT c ∩ sliceC c, f b :=
              (Finset.sum_inter_add_sum_sdiff (sliceT c) (sliceC c) f).symm.trans (add_comm _ _)
            have hsplit_C : ∑ b ∈ sliceC c, f b =
                ∑ b ∈ sliceC c \ sliceT c, f b + ∑ b ∈ sliceC c ∩ sliceT c, f b :=
              (Finset.sum_inter_add_sum_sdiff (sliceC c) (sliceT c) f).symm.trans (add_comm _ _)
            rw [hsplit_T, hsplit_C, Finset.inter_comm (sliceC c) (sliceT c)]
            by_cases hne : sliceT c = sliceC c
            · rw [hne]; exact ⟨le_rfl, fun h => False.elim (h rfl)⟩
            · have hne1 : (sliceT c \ sliceC c).Nonempty := by
                by_contra hemp
                rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
                exact hne (Finset.eq_of_subset_of_card_le hemp (hsliceC_card c hcu).le)
              have hne2 : (sliceC c \ sliceT c).Nonempty := by
                rw [← Finset.card_pos, ← hcard_eq]; exact Finset.card_pos.mpr hne1
              obtain ⟨b_max, hb_max, hmax_T⟩ := Finset.exists_max_image (sliceT c \ sliceC c) f hne1
              obtain ⟨b_min, hb_min, hmin_C⟩ := Finset.exists_min_image (sliceC c \ sliceT c) f hne2
              have hstrict : f b_max < f b_min := hall_gt b_min hb_min b_max hb_max
              have hs1 : ∑ b ∈ sliceT c \ sliceC c, f b ≤ (sliceT c \ sliceC c).card * f b_max := by
                calc
                  ∑ b ∈ sliceT c \ sliceC c, f b ≤ ∑ _b ∈ sliceT c \ sliceC c, f b_max :=
                    Finset.sum_le_sum fun b hb => hmax_T b hb
                  _ = (sliceT c \ sliceC c).card * f b_max := by simp
              have hs2 : (sliceC c \ sliceT c).card * f b_min ≤ ∑ b ∈ sliceC c \ sliceT c, f b := by
                calc
                  (sliceC c \ sliceT c).card * f b_min = ∑ _b ∈ sliceC c \ sliceT c, f b_min := by simp
                  _ ≤ ∑ b ∈ sliceC c \ sliceT c, f b := Finset.sum_le_sum fun b hb => hmin_C b hb
              have hmul_lt : (sliceT c \ sliceC c).card * f b_max < (sliceC c \ sliceT c).card * f b_min := by
                rw [hcard_eq]
                exact Nat.mul_lt_mul_of_pos_left hstrict (Finset.card_pos.mpr hne2)
              exact ⟨by omega, fun _ => by omega⟩
          -- Deduce sliceT c = sliceC c for all c ≤ u!
          have hslice_eq_all : ∀ c : Fin q, c.val ≤ u → sliceT c = sliceC c := by
            intro c hcu
            by_contra hne
            have hT_sum : ∑ a ∈ T, boxRadix a =
                ∑ d ∈ Finset.univ.filter (fun d : Fin q => d.val ≤ u),
                  ∑ a ∈ T.filter (fun a => a j = d), boxRadix a := by
              rw [← Finset.sum_biUnion]
              · congr 1; ext a
                simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · intro haT
                  have hdeg : boxDeg a = u := (Finset.mem_filter.mp (hT_sub haT)).2
                  have hle : (a j).val ≤ u := by
                    rw [← hdeg]
                    exact Finset.single_le_sum (f := fun i : Fin M => (a i).val)
                      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
                  exact ⟨a j, hle, haT, rfl⟩
                · rintro ⟨_, _, haT, _⟩; exact haT
              · intro c₁ _ c₂ _ hne'
                change Disjoint _ _
                rw [Finset.disjoint_left]; intro a h1 h2
                exact hne' ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
            have hCT_sum : ∑ a ∈ CT, boxRadix a =
                ∑ d ∈ Finset.univ.filter (fun d : Fin q => d.val ≤ u),
                  ∑ a ∈ (sliceC d).image (insCoord j d), boxRadix a :=
              Finset.sum_biUnion hCT_disj
            have hlt_tot : ∑ a ∈ T, boxRadix a < ∑ a ∈ CT, boxRadix a := by
              rw [hT_sum, hCT_sum]
              exact Finset.sum_lt_sum
                (fun d hd => (hslice_rad d (Finset.mem_filter.mp hd).2).1)
                ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcu⟩,
                  (hslice_rad c hcu).2 hne⟩
            omega
          -- Now conclude C_j compression!
          intro a haT b hbL hab hgt
          have hcu : (a j).val ≤ u := by
            have hdeg := (Finset.mem_filter.mp (hT_sub haT)).2
            rw [← hdeg]
            exact Finset.single_le_sum (f := fun i : Fin M => (a i).val)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          have ha_in : dropCoord j a ∈ sliceC (a j) := by
            rw [← hslice_eq_all (a j) hcu]
            exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨haT, rfl⟩, rfl⟩
          have hb_deg : boxDeg (dropCoord j b) = u - (a j).val := by
            have := boxDeg_insCoord j (b j) (dropCoord j b)
            rw [insCoord_dropCoord, (Finset.mem_filter.mp hbL).2, ← hab] at this; omega
          have hgt' : boxLexGt (dropCoord j b) (dropCoord j a) := by
            rw [← boxLexGt_insCoord_iff j (a j), insCoord_dropCoord, hab, insCoord_dropCoord]
            exact hgt
          have hb_in : dropCoord j b ∈ sliceT (a j) := by
            rw [hslice_eq_all (a j) hcu]
            exact (lexInit_isLexInitial _ _ _ _).2 _ ha_in _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_deg⟩) hgt'
          rcases Finset.mem_image.mp hb_in with ⟨b', hb', heq⟩
          have hb'eq : b' = b := by
            rw [← insCoord_dropCoord j b', ← insCoord_dropCoord j b,
              (Finset.mem_filter.mp hb').2, hab, heq]
          exact hb'eq ▸ (Finset.mem_filter.mp hb').1
        -- Step 2: Show T = lexInit M q u S.card (using Facts 1-4 on single swap)
        suffices hTeq : T = lexInit M q u S.card by
          rwa [← hTeq]
        by_contra hTne
        have hTnot_init : ¬ IsLexInitial u T := fun h =>
          hTne ((isLexInitial_eq_lexInit h).trans (by rw [hT_card]))
        have hcomp_ne : (boxLayer M q u \ T).Nonempty ∧ T.Nonempty := by
          unfold IsLexInitial at hTnot_init
          push Not at hTnot_init
          obtain ⟨a, haT, b, hbL, -, hb_not⟩ := hTnot_init hT_sub
          exact ⟨⟨b, Finset.mem_sdiff.mpr ⟨hbL, hb_not⟩⟩, ⟨a, haT⟩⟩
        obtain ⟨x, hx_sdiff, hx_max⟩ :=
          Finset.exists_max_image (boxLayer M q u \ T) boxRadix hcomp_ne.1
        obtain ⟨y, hy_T, hy_min⟩ :=
          Finset.exists_min_image T boxRadix hcomp_ne.2
        have hxL : x ∈ boxLayer M q u := (Finset.mem_sdiff.mp hx_sdiff).1
        have hx_notT : x ∉ T := (Finset.mem_sdiff.mp hx_sdiff).2
        have hxy_gt : boxLexGt x y := by
          unfold IsLexInitial at hTnot_init
          push Not at hTnot_init
          obtain ⟨a, haT, b, hbL, hgt, hb_not⟩ := hTnot_init hT_sub
          have h1 : boxRadix y ≤ boxRadix a := hy_min a haT
          have h2 : boxRadix a < boxRadix b := (boxLexGt_iff_radix_lt hq b a).mp hgt
          have h3 : boxRadix b ≤ boxRadix x := hx_max b (Finset.mem_sdiff.mpr ⟨hbL, hb_not⟩)
          exact (boxLexGt_iff_radix_lt hq x y).mpr (by omega)
        -- Helper: for any C-compressed set U ⊆ boxLayer M q u' (M ≥ 3), max(L\U) has last coord > 0
        have hlast_pos_aux : ∀ (u' : ℕ) (U : Finset (Box M q)),
            U ⊆ boxLayer M q u' →
            (∀ (j : Fin M), ∀ a ∈ U, ∀ b ∈ boxLayer M q u', a j = b j → boxLexGt b a → b ∈ U) →
            ∀ x' ∈ boxLayer M q u' \ U, ∀ y' ∈ U, boxLexGt x' y' →
              0 < (x' ⟨n + 2, by omega⟩).val := by
          intro u' U hU_sub hU_comp x' hx'_s y' hy'_U hx'y'
          have hx'L : x' ∈ boxLayer M q u' := (Finset.mem_sdiff.mp hx'_s).1
          have hx'_not : x' ∉ U := (Finset.mem_sdiff.mp hx'_s).2
          have hne_coord : ∀ j : Fin M, x' j ≠ y' j := fun j heq =>
            hx'_not (hU_comp j y' hy'_U x' hx'L heq.symm hx'y')
          have hx0_gt : (y' ⟨0, by omega⟩).val < (x' ⟨0, by omega⟩).val := by
            rcases hx'y' with ⟨j, hpre, hlt⟩
            have hj0 : j = ⟨0, by omega⟩ := by
              by_contra hne
              have h0lt : (⟨0, by omega⟩ : Fin M) < j := by
                change 0 < j.val; exact Nat.pos_of_ne_zero fun h => hne (Fin.ext h)
              exact hne_coord ⟨0, by omega⟩ (hpre ⟨0, by omega⟩ h0lt)
            rw [hj0] at hlt; exact hlt
          -- Elementary leftward shift preserves membership in U (since M = n + 3 ≥ 3)
          have hshift : ∀ v ∈ U, ∀ (a b : Fin M), a < b →
              ∀ (ha1 : (v a).val + 1 < q) (hb0 : 0 < (v b).val),
              (fun i : Fin M =>
                if i = a then ⟨(v a).val + 1, ha1⟩
                else if i = b then ⟨(v b).val - 1, by have := (v b).isLt; omega⟩
                else v i) ∈ U := by
            intro v hv a b hab ha1 hb0
            let v' : Box M q := fun i =>
              if i = a then ⟨(v a).val + 1, ha1⟩
              else if i = b then ⟨(v b).val - 1, by have := (v b).isLt; omega⟩
              else v i
            -- Pick a third coordinate c ∉ {a, b} (exists since M = n + 3 ≥ 3)
            have hex_c : ∃ c : Fin M, c ≠ a ∧ c ≠ b := by
              have hlt : ({a, b} : Finset (Fin M)).card < (Finset.univ : Finset (Fin M)).card := by
                rw [Finset.card_univ, Fintype.card_fin]
                exact lt_of_le_of_lt (Finset.card_le_two) (by omega)
              obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
              exact ⟨c, hc.1, hc.2⟩
            obtain ⟨c, hca, hcb⟩ := hex_c
            have hv'_deg : boxDeg v' = u' := by
              have hv_deg : boxDeg v = u' := (Finset.mem_filter.mp (hU_sub hv)).2
              have hpair : (v' a).val + (v' b).val = (v a).val + (v b).val := by
                simp only [v', ↓reduceIte, ne_of_gt hab]; omega
              have hsub2 : ({a, b} : Finset (Fin M)) ⊆ Finset.univ := Finset.subset_univ _
              unfold boxDeg at hv_deg ⊢
              rw [← Finset.sum_sdiff hsub2] at hv_deg
              rw [← Finset.sum_sdiff hsub2]
              have hs1 : ∑ t ∈ Finset.univ \ {a, b}, (v' t).val = ∑ t ∈ Finset.univ \ {a, b}, (v t).val :=
                Finset.sum_congr rfl fun t ht => by
                  have hnt := (Finset.mem_sdiff.mp ht).2
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnt
                  simp [v', hnt.1, hnt.2]
              rw [hs1, Finset.sum_pair (ne_of_lt hab), hpair]
              rw [Finset.sum_pair (ne_of_lt hab)] at hv_deg
              exact hv_deg
            have hv'_gt : boxLexGt v' v := ⟨a, fun i hi => by
              simp [v', ne_of_lt hi, ne_of_lt (lt_trans hi hab)], by
              change (v a).val < (v' a).val; simp [v']⟩
            exact hU_comp c v hv v' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'_deg⟩)
              (by simp [v', hca, hcb]) hv'_gt
          -- Now assume for contradiction (x' last).val = 0
          by_contra hxlast0
          have hxlast : (x' ⟨n + 2, by omega⟩).val = 0 := by omega
          let lastIdx : Fin M := ⟨n + 2, by omega⟩
          let fstIdx : Fin M := ⟨0, by omega⟩
          -- Induct on (v lastIdx).val to find v ∈ U with (v lastIdx).val = 0 and v ≤_lex x'
          have hreach : ∀ v ∈ U, (v fstIdx).val < (x' fstIdx).val →
              ∃ w ∈ U, (w lastIdx).val = 0 ∧ (w = x' ∨ boxLexGt x' w) := by
            intro v hv hv0
            induction hvl : (v lastIdx).val generalizing v with
            | zero =>
              exact ⟨v, hv, hvl, Or.inr ⟨fstIdx, fun i hi => False.elim (Nat.not_lt_zero i.val hi), hv0⟩⟩
            | succ r ihr =>
              by_cases hmid : ∃ j : Fin M, fstIdx < j ∧ j < lastIdx ∧ (v j).val + 1 < q
              · obtain ⟨j, hj1, hj2, hjq⟩ := hmid
                let v' := fun i : Fin M =>
                  if i = j then ⟨(v j).val + 1, hjq⟩
                  else if i = lastIdx then ⟨(v lastIdx).val - 1, by have := (v lastIdx).isLt; omega⟩
                  else v i
                have hv'U : v' ∈ U := hshift v hv j lastIdx hj2 hjq (by omega)
                have hv'0 : (v' fstIdx).val < (x' fstIdx).val := by
                  simp only [v', ne_of_lt hj1, ne_of_lt (lt_trans hj1 hj2), ↓reduceIte]; exact hv0
                have hv'l : (v' lastIdx).val = r := by
                  simp only [v', ne_of_gt hj2, ↓reduceIte]; omega
                exact ihr v' hv'U hv'0 hv'l
              · push Not at hmid
                -- All middle coords of v equal q - 1!
                have hmid_full : ∀ j : Fin M, fstIdx < j → j < lastIdx → (v j).val = q - 1 := by
                  intro j hj1 hj2
                  have h1 := hmid j hj1 hj2; have h2 := (v j).isLt; omega
                have hv_deg : boxDeg v = u' := (Finset.mem_filter.mp (hU_sub hv)).2
                have hx_deg : boxDeg x' = u' := (Finset.mem_filter.mp hx'L).2
                -- Compare sums: v_0 + ∑_mid (q-1) + (r+1) = u' = x'_0 + ∑_mid x'_j + 0 ≤ x'_0 + ∑_mid (q-1)
                have hsum_cmp : (v fstIdx).val + (r + 1) ≤ (x' fstIdx).val := by
                  have hpart : ∀ z : Box M q, boxDeg z =
                      (z fstIdx).val + (z lastIdx).val +
                      ∑ j ∈ Finset.univ.filter (fun j : Fin M => fstIdx < j ∧ j < lastIdx), (z j).val := by
                    intro z
                    unfold boxDeg
                    have hsub2 : ({fstIdx, lastIdx} : Finset (Fin M)) ⊆ Finset.univ := Finset.subset_univ _
                    rw [← Finset.sum_sdiff hsub2, Finset.sum_pair (by
                      intro h; have := congrArg (Fin.val : Fin M → ℕ) h; dsimp [fstIdx, lastIdx] at this; omega)]
                    rw [add_comm]
                    congr 1
                    refine Finset.sum_congr ?_ (fun _ _ => rfl)
                    ext j
                    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
                      Finset.mem_singleton, true_and, not_or, Finset.mem_filter, Fin.lt_def,
                      Fin.ext_iff, fstIdx, lastIdx]
                    have := j.isLt; omega
                  have h1 := hpart v; have h2 := hpart x'
                  have hm_le : ∑ j ∈ Finset.univ.filter (fun j : Fin M => fstIdx < j ∧ j < lastIdx), (x' j).val ≤
                      ∑ j ∈ Finset.univ.filter (fun j : Fin M => fstIdx < j ∧ j < lastIdx), (v j).val :=
                    Finset.sum_le_sum fun j hj => by
                      have h := (Finset.mem_filter.mp hj).2
                      rw [hmid_full j h.1 h.2]; have := (x' j).isLt; omega
                  rw [hv_deg, hvl] at h1; rw [hx_deg, hxlast] at h2; omega
                -- Shift 1 unit from lastIdx to fstIdx!
                have hf_lt : (v fstIdx).val + 1 < q := by have := (x' fstIdx).isLt; omega
                have hfl : fstIdx < lastIdx := by change 0 < n + 2; omega
                let v' := fun i : Fin M =>
                  if i = fstIdx then ⟨(v fstIdx).val + 1, hf_lt⟩
                  else if i = lastIdx then ⟨(v lastIdx).val - 1, by have := (v lastIdx).isLt; omega⟩
                  else v i
                have hv'U : v' ∈ U := hshift v hv fstIdx lastIdx hfl hf_lt (by omega)
                have hv'l : (v' lastIdx).val = r := by
                  simp only [v', ne_of_gt hfl, ↓reduceIte]; omega
                by_cases hlt0 : (v fstIdx).val + 1 < (x' fstIdx).val
                · exact ihr v' hv'U (by simp only [v', ↓reduceIte]; exact hlt0) hv'l
                · -- r = 0 and v' fstIdx = x' fstIdx, and middle coords of v' are q - 1, so v' = x'!
                  have hr0 : r = 0 := by omega
                  have hmid_eq : ∀ j : Fin M, fstIdx < j → j < lastIdx → (x' j).val = q - 1 := by
                    by_contra hnot_m
                    push Not at hnot_m
                    obtain ⟨j₀, hj1, hj2, hjne⟩ := hnot_m
                    have hpart : ∀ z : Box M q, boxDeg z =
                        (z fstIdx).val + (z lastIdx).val +
                        ∑ j ∈ Finset.univ.filter (fun j : Fin M => fstIdx < j ∧ j < lastIdx), (z j).val := by
                      intro z; unfold boxDeg
                      have hsub2 : ({fstIdx, lastIdx} : Finset (Fin M)) ⊆ Finset.univ := Finset.subset_univ _
                      rw [← Finset.sum_sdiff hsub2, Finset.sum_pair (by
                        intro h; have := congrArg (Fin.val : Fin M → ℕ) h; dsimp [fstIdx, lastIdx] at this; omega), add_comm]
                      congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl)
                      ext j; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
                        Finset.mem_singleton, true_and, not_or, Finset.mem_filter, Fin.lt_def,
                        Fin.ext_iff, fstIdx, lastIdx]; have := j.isLt; omega
                    have hstrict :
                        ∑ j ∈ Finset.univ.filter (fun j : Fin M => fstIdx < j ∧ j < lastIdx), (x' j).val <
                        ∑ j ∈ Finset.univ.filter (fun j : Fin M => fstIdx < j ∧ j < lastIdx), (v j).val :=
                      Finset.sum_lt_sum
                        (fun j hj => by
                          have h := (Finset.mem_filter.mp hj).2
                          rw [hmid_full j h.1 h.2]; have := (x' j).isLt; omega)
                        ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1, hj2⟩, by
                          rw [hmid_full j₀ hj1 hj2]; have := (x' j₀).isLt; omega⟩
                    have h1 := hpart v; have h2 := hpart x'
                    rw [hv_deg, hvl, hr0] at h1; rw [hx_deg, hxlast] at h2; omega
                  have hv'eq : v' = x' := by
                    funext j; apply Fin.ext
                    by_cases hj0 : j = fstIdx
                    · rw [hj0]; simp only [v', ↓reduceIte]; omega
                    · by_cases hjl : j = lastIdx
                      · rw [hjl]; simp only [v', ne_of_gt hfl, ↓reduceIte]
                        rw [show (x' lastIdx).val = 0 from hxlast]; omega
                      · have hj1 : fstIdx < j := by
                          change 0 < j.val; exact Nat.pos_of_ne_zero fun h => hj0 (Fin.ext h)
                        have hj2 : j < lastIdx := by
                          change j.val < n + 2; have := j.isLt
                          exact lt_of_le_of_ne (by omega) fun h => hjl (Fin.ext h)
                        simp only [v', hj0, hjl, ↓reduceIte]
                        rw [hmid_full j hj1 hj2, hmid_eq j hj1 hj2]
                  exact ⟨v', hv'U, by rw [hv'l, hr0], Or.inl hv'eq⟩
          obtain ⟨w, hwU, hwlast, hwx⟩ := hreach y' hy'_U hx0_gt
          rcases hwx with rfl | hgt
          · exact hx'_not hwU
          · exact hx'_not (hU_comp lastIdx w hwU x' hx'L (Fin.ext (hwlast.trans hxlast.symm)) hgt)
        -- Apply Fact 1 to T: (x lastIdx).val > 0
        have hx_last_pos : 0 < (x ⟨n + 2, by omega⟩).val :=
          hlast_pos_aux u T hT_sub hT_comp x hx_sdiff y hy_T hxy_gt
        -- Apply Fact 1 to the complement of T (Fact 2): (y lastIdx).val + 1 < q
        have hy_last_lt : (y ⟨n + 2, by omega⟩).val + 1 < q := by
          let flip : Box M q → Box M q := fun a i => ⟨q - 1 - (a i).val, by omega⟩
          have hflip_inv : ∀ a : Box M q, flip (flip a) = a := fun a => by
            funext i; apply Fin.ext; dsimp only [flip]; have := (a i).isLt; omega
          have hflip_deg : ∀ a : Box M q, boxDeg (flip a) = M * (q - 1) - boxDeg a := by
            intro a
            have hadd : boxDeg (flip a) + boxDeg a = M * (q - 1) := by
              unfold boxDeg; rw [← Finset.sum_add_distrib]
              calc
                ∑ i : Fin M, ((flip a i).val + (a i).val) = ∑ _i : Fin M, (q - 1) :=
                  Finset.sum_congr rfl fun i _ => by dsimp [flip]; have := (a i).isLt; omega
                _ = M * (q - 1) := by simp
            omega
          have hflip_gt : ∀ a b : Box M q, boxLexGt (flip a) (flip b) ↔ boxLexGt b a := by
            intro a b
            constructor <;> rintro ⟨j, hpre, hlt⟩ <;> refine ⟨j, fun i hi => ?_, ?_⟩
            · have := congrArg (Fin.val : Fin q → ℕ) (hpre i hi)
              dsimp only [flip] at this; have := (a i).isLt; have := (b i).isLt
              exact Fin.ext (by omega)
            · have : (flip b j).val < (flip a j).val := hlt
              dsimp only [flip] at this; have := (a j).isLt; have := (b j).isLt
              change (a j).val < (b j).val; omega
            · apply Fin.ext; dsimp only [flip]; rw [hpre i hi]
            · change (flip b j).val < (flip a j).val
              dsimp only [flip]; have : (a j).val < (b j).val := hlt
              have := (a j).isLt; have := (b j).isLt; omega
          let u' := M * (q - 1) - u
          let T' : Finset (Box M q) := (boxLayer M q u \ T).image flip
          have hu_le : u ≤ M * (q - 1) := by
            have := (Finset.mem_filter.mp hxL).2
            rw [← this]; unfold boxDeg
            calc
              ∑ i : Fin M, (x i).val ≤ ∑ _i : Fin M, (q - 1) :=
                Finset.sum_le_sum fun i _ => by have := (x i).isLt; omega
              _ = M * (q - 1) := by simp
          have hT'_sub : T' ⊆ boxLayer M q u' := by
            intro a ha
            rcases Finset.mem_image.mp ha with ⟨b, hb, rfl⟩
            have hb_deg := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hflip_deg, hb_deg]⟩
          have hT'_comp : ∀ (j : Fin M), ∀ a ∈ T', ∀ b ∈ boxLayer M q u',
              a j = b j → boxLexGt b a → b ∈ T' := by
            intro j a ha b hb hab hgt
            rcases Finset.mem_image.mp ha with ⟨a₀, ha₀, rfl⟩
            have ha₀L := (Finset.mem_sdiff.mp ha₀).1
            have ha₀_not := (Finset.mem_sdiff.mp ha₀).2
            have hb₀L : flip b ∈ boxLayer M q u := by
              have hbd := (Finset.mem_filter.mp hb).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hflip_deg, hbd]; omega⟩
            have hb₀_not : flip b ∉ T := by
              intro hmem
              have hgt' : boxLexGt a₀ (flip b) :=
                (hflip_gt (flip b) a₀).mp (by rwa [hflip_inv b])
              have heq_j : (flip b) j = a₀ j := by
                have := congrArg (Fin.val : Fin q → ℕ) hab; dsimp only [flip] at this
                have := (a₀ j).isLt; have := (b j).isLt
                exact Fin.ext (by dsimp [flip]; omega)
              exact ha₀_not (hT_comp j (flip b) hmem a₀ ha₀L heq_j hgt')
            exact Finset.mem_image.mpr ⟨flip b, Finset.mem_sdiff.mpr ⟨hb₀L, hb₀_not⟩, hflip_inv b⟩
          have hfy_sdiff : flip y ∈ boxLayer M q u' \ T' := by
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [hflip_deg, (Finset.mem_filter.mp (hT_sub hy_T)).2]⟩, ?_⟩
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨b, hb, heq⟩
            have hby : b = y := by
              have := congrArg flip heq; rwa [hflip_inv, hflip_inv] at this
            exact (Finset.mem_sdiff.mp hb).2 (hby ▸ hy_T)
          have hfx_in : flip x ∈ T' := Finset.mem_image.mpr ⟨x, hx_sdiff, rfl⟩
          have hfy_gt : boxLexGt (flip y) (flip x) := (hflip_gt y x).mpr hxy_gt
          have hpos := hlast_pos_aux u' T' hT'_sub hT'_comp (flip y) hfy_sdiff (flip x) hfx_in hfy_gt
          dsimp only [flip] at hpos; have := (y ⟨n + 2, by omega⟩).isLt; omega
        -- Facts 3 & 4: single swap T1 := insert x (T.erase y) does not increase stepShadow!
        let lastIdx : Fin M := ⟨n + 2, by omega⟩
        let Tm : Finset (Box M q) := T.erase y
        let T1 : Finset (Box M q) := insert x Tm
        have hTm_sub : Tm ⊆ boxLayer M q u := (Finset.erase_subset _ _).trans hT_sub
        have hT1_sub : T1 ⊆ boxLayer M q u := Finset.insert_subset hxL hTm_sub
        -- Fact 3: boxBump y lastIdx hy_last_lt ∈ stepShadow u T \ stepShadow u Tm
        have hy_lost : boxBump y lastIdx hy_last_lt ∈ stepShadow u T ∧
            boxBump y lastIdx hy_last_lt ∉ stepShadow u Tm := by
          constructor
          · rw [stepShadow_mem_iff hT_sub]
            refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, y, hy_T, lastIdx, hy_last_lt, rfl⟩
            have hy_deg : boxDeg y = u := (Finset.mem_filter.mp (hT_sub hy_T)).2
            unfold boxDeg at hy_deg ⊢
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ lastIdx)] at hy_deg
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ lastIdx)]
            have heq : ∑ i ∈ Finset.univ.erase lastIdx, (boxBump y lastIdx hy_last_lt i).val =
                ∑ i ∈ Finset.univ.erase lastIdx, (y i).val :=
              Finset.sum_congr rfl fun i hi => by simp [boxBump, (Finset.mem_erase.mp hi).1]
            rw [heq]; simp only [boxBump, ↓reduceIte]; omega
          · intro hmem
            obtain ⟨-, z, hzTm, j, hzj, heq⟩ := (stepShadow_mem_iff hTm_sub).mp hmem
            have hzT : z ∈ T := Finset.mem_of_mem_erase hzTm
            have hzy : z ≠ y := (Finset.mem_erase.mp hzTm).1
            have hjne : j ≠ lastIdx := by
              intro hjeq
              subst hjeq
              apply hzy; funext i; apply Fin.ext
              have := congrArg (fun f : Box M q => (f i).val) heq
              dsimp only [boxBump] at this
              split_ifs at this with h
              · subst h; dsimp only at this; omega
              · exact this
            have hjlt : j < lastIdx := by
              change j.val < n + 2; have := j.isLt
              exact lt_of_le_of_ne (by omega) fun h => hjne (Fin.ext h)
            -- z = y + e_last - e_j <_{lex} y, contradicting y = min(T)!
            have hzy_lt : boxLexGt y z := by
              refine ⟨j, fun i hi => ?_, ?_⟩
              · have := congrArg (fun f : Box M q => f i) heq
                simpa [boxBump, ne_of_lt hi, ne_of_lt (lt_trans hi hjlt)] using this.symm
              · have := congrArg (fun f : Box M q => (f j).val) heq
                simp only [boxBump, ↓reduceIte, hjne] at this
                change (z j).val < (y j).val; omega
            have hrad_lt := (boxLexGt_iff_radix_lt hq y z).mp hzy_lt
            have hrad_le := hy_min z hzT
            omega
        -- Fact 4: every b ∈ stepShadow u T1 \ stepShadow u Tm has b = boxBump x lastIdx _
        have hx_gain_sub : stepShadow u T1 \ stepShadow u Tm ⊆
            (Finset.univ.filter fun b : Box M q => ∃ h : (x lastIdx).val + 1 < q, b = boxBump x lastIdx h) := by
          intro b hb
          have hb1 := (Finset.mem_sdiff.mp hb).1
          have hb_not := (Finset.mem_sdiff.mp hb).2
          obtain ⟨hbL, a, haT1, j, haj, rfl⟩ := (stepShadow_mem_iff hT1_sub).mp hb1
          rcases Finset.mem_insert.mp haT1 with hax | haTm
          · rcases hax.symm with rfl
            by_cases hjl : j = lastIdx
            · subst hjl
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, haj, rfl⟩
            · exfalso
              have hjlt : j < lastIdx := by
                change j.val < n + 2; have := j.isLt
                exact lt_of_le_of_ne (by omega) fun h => hjl (Fin.ext h)
              let z : Box M q := fun i =>
                if i = j then ⟨(x j).val + 1, haj⟩
                else if i = lastIdx then ⟨(x lastIdx).val - 1, by have := (x lastIdx).isLt; omega⟩
                else x i
              have hz_deg : boxDeg z = u := by
                have hx_deg : boxDeg x = u := (Finset.mem_filter.mp hxL).2
                have hpair : (z j).val + (z lastIdx).val = (x j).val + (x lastIdx).val := by
                  dsimp only [z]
                  rw [if_pos rfl, if_neg (ne_of_gt hjlt), if_pos rfl]
                  dsimp only [lastIdx]; omega
                have hsub2 : ({j, lastIdx} : Finset (Fin M)) ⊆ Finset.univ := Finset.subset_univ _
                unfold boxDeg at hx_deg ⊢
                rw [← Finset.sum_sdiff hsub2] at hx_deg
                rw [← Finset.sum_sdiff hsub2]
                have hs1 : ∑ t ∈ Finset.univ \ {j, lastIdx}, (z t).val =
                    ∑ t ∈ Finset.univ \ {j, lastIdx}, (x t).val :=
                  Finset.sum_congr rfl fun t ht => by
                    have hnt := (Finset.mem_sdiff.mp ht).2
                    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnt
                    simp [z, hnt.1, hnt.2]
                rw [hs1, Finset.sum_pair (ne_of_lt hjlt), hpair]
                rw [Finset.sum_pair (ne_of_lt hjlt)] at hx_deg
                exact hx_deg
              have hzx_gt : boxLexGt z x := ⟨j, fun i hi => by
                simp [z, ne_of_lt hi, ne_of_lt (lt_trans hi hjlt)], by
                change (x j).val < (z j).val; simp [z]⟩
              have hzT : z ∈ T := by
                by_contra hz_not
                have hle := hx_max z (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_deg⟩, hz_not⟩)
                have hlt := (boxLexGt_iff_radix_lt hq z x).mp hzx_gt
                omega
              have hzTm : z ∈ Tm := Finset.mem_erase.mpr
                ⟨fun heq => by
                  have hzy := boxLexGt_trans hzx_gt hxy_gt
                  rw [heq] at hzy
                  exact boxLexGt_irrefl y hzy, hzT⟩
              have hzb : boxBump z lastIdx (by simp only [z, ne_of_gt hjlt, ↓reduceIte]; have := (x lastIdx).isLt; omega) =
                  boxBump x j haj := by
                funext i; apply Fin.ext
                simp only [boxBump, z]
                by_cases hij : i = j
                · subst hij; simp [hjl]
                · by_cases hil : i = lastIdx
                  · subst hil
                    rw [if_pos rfl]
                    dsimp only
                    simp only [↓reduceIte, ne_of_gt hjlt]
                    dsimp only [lastIdx]; omega
                  · simp [hij, hil]
              exact hb_not ((stepShadow_mem_iff hTm_sub).mpr ⟨hbL, z, hzTm, lastIdx, _, hzb⟩)
          · exact False.elim (hb_not ((stepShadow_mem_iff hTm_sub).mpr ⟨hbL, a, haTm, j, haj, rfl⟩))
        have hgain_le_one : (stepShadow u T1 \ stepShadow u Tm).card ≤ 1 := by
          refine (Finset.card_le_card hx_gain_sub).trans ?_
          rw [Finset.card_le_one]
          intro b₁ hb₁ b₂ hb₂
          obtain ⟨h₁, rfl⟩ := (Finset.mem_filter.mp hb₁).2
          obtain ⟨h₂, rfl⟩ := (Finset.mem_filter.mp hb₂).2
          rfl
        have hloss_ge_one : 1 ≤ (stepShadow u T \ stepShadow u Tm).card :=
          Finset.card_pos.mpr ⟨boxBump y lastIdx hy_last_lt, Finset.mem_sdiff.mpr hy_lost⟩
        have hTm_le_T : stepShadow u Tm ⊆ stepShadow u T := by
          intro b hb
          obtain ⟨hbL, a, haTm, j, haj, rfl⟩ := (stepShadow_mem_iff hTm_sub).mp hb
          exact (stepShadow_mem_iff hT_sub).mpr ⟨hbL, a, Finset.mem_of_mem_erase haTm, j, haj, rfl⟩
        have hTm_le_T1 : stepShadow u Tm ⊆ stepShadow u T1 := by
          intro b hb
          obtain ⟨hbL, a, haTm, j, haj, rfl⟩ := (stepShadow_mem_iff hTm_sub).mp hb
          exact (stepShadow_mem_iff hT1_sub).mpr ⟨hbL, a, Finset.mem_insert_of_mem haTm, j, haj, rfl⟩
        have hT1_sh : (stepShadow u T1).card ≤ (stepShadow u T).card := by
          have h1 := Finset.card_sdiff_add_card_eq_card hTm_le_T1
          have h2 := Finset.card_sdiff_add_card_eq_card hTm_le_T
          omega
        have hT1_card : T1.card = S.card := by
          have hx_notTm : x ∉ Tm := fun h => hx_notT (Finset.mem_of_mem_erase h)
          rw [Finset.card_insert_of_notMem hx_notTm, Finset.card_erase_of_mem hy_T]
          have hpos : 0 < T.card := Finset.card_pos.mpr hcomp_ne.2
          omega
        have hT1_fam : T1 ∈ Fam :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ T1, hT1_sub, hT1_card, hT1_sh.trans hT_sh⟩
        have hrad_inc : ∑ a ∈ T, boxRadix a < ∑ a ∈ T1, boxRadix a := by
          have hx_notTm : x ∉ Tm := fun h => hx_notT (Finset.mem_of_mem_erase h)
          rw [Finset.sum_insert hx_notTm]
          have hTy : ∑ a ∈ Tm, boxRadix a + boxRadix y = ∑ a ∈ T, boxRadix a :=
            Finset.sum_erase_add T boxRadix hy_T
          have hlt := (boxLexGt_iff_radix_lt hq x y).mp hxy_gt
          omega
        exact not_lt.mpr (hT_max T1 hT1_fam) hrad_inc

/-- Iterated Clements–Lindström: `|Δ_v(L(S))| ≤ |Δ_v(S)|` for `u ≤ v`. -/
private theorem clements_lindstrom_iter {m q u v : ℕ} (hq : 0 < q) (huv : u ≤ v)
    (S : Finset (Box m q)) (hS : S ⊆ boxLayer m q u) :
    IsLexInitial v (layerShadow v (lexInit m q u S.card)) ∧
    (layerShadow v (lexInit m q u S.card)).card ≤ (layerShadow v S).card := by
  classical
  induction huv with
  | refl =>
    have hL : layerShadow u (lexInit m q u S.card) = lexInit m q u S.card := by
      ext b
      simp only [layerShadow, upperShadow, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨a, ha, hle⟩, hdeg⟩
        have hadeg : boxDeg a = u := (Finset.mem_filter.mp ((Finset.filter_subset _ _) ha)).2
        have hab : a = b := by
          funext i
          have h0 : (b i).val - (a i).val = 0 := by
            have hsum : ∑ t : Fin m, ((b t).val - (a t).val) = 0 := by
              have hadd : (∑ t : Fin m, ((b t).val - (a t).val)) + boxDeg a = boxDeg b := by
                unfold boxDeg; rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun t _ => Nat.sub_add_cancel (hle t)
              omega
            exact (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
          have := hle i; exact Fin.ext (by omega)
        rwa [← hab]
      · intro hb
        exact ⟨⟨b, hb, fun _ => le_rfl⟩, (Finset.mem_filter.mp ((Finset.filter_subset _ _) hb)).2⟩
    have hS' : layerShadow u S = S := by
      ext b
      simp only [layerShadow, upperShadow, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨a, ha, hle⟩, hdeg⟩
        have hadeg : boxDeg a = u := (Finset.mem_filter.mp (hS ha)).2
        have hab : a = b := by
          funext i
          have h0 : (b i).val - (a i).val = 0 := by
            have hsum : ∑ t : Fin m, ((b t).val - (a t).val) = 0 := by
              have hadd : (∑ t : Fin m, ((b t).val - (a t).val)) + boxDeg a = boxDeg b := by
                unfold boxDeg; rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun t _ => Nat.sub_add_cancel (hle t)
              omega
            exact (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
          have := hle i; exact Fin.ext (by omega)
        rwa [← hab]
      · intro hb; exact ⟨⟨b, hb, fun _ => le_rfl⟩, (Finset.mem_filter.mp (hS hb)).2⟩
    rw [hL, hS', card_lexInit (Finset.card_le_card hS)]
    exact ⟨lexInit_isLexInitial _ _ _ _, le_rfl⟩
  | @step v huv ih =>
    have hstep_eq : ∀ (T : Finset (Box m q)), T ⊆ boxLayer m q u →
        layerShadow (v + 1) T = stepShadow v (layerShadow v T) := by
      intro T hT
      ext b
      simp only [stepShadow, layerShadow, upperShadow, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨a, haT, hle⟩, hbdeg⟩
        have hadeg : boxDeg a = u := (Finset.mem_filter.mp (hT haT)).2
        -- Pick an intermediate element c of degree v with a ≤ c ≤ b
        have hdiff_pos : 0 < ∑ i : Fin m, ((b i).val - (a i).val) := by
          have hadd : (∑ i : Fin m, ((b i).val - (a i).val)) + boxDeg a = boxDeg b := by
            unfold boxDeg; rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hle i)
          have huv' : u ≤ v := huv
          omega
        obtain ⟨j, -, hj⟩ : ∃ j ∈ (Finset.univ : Finset (Fin m)), 0 < (b j).val - (a j).val := by
          by_contra h; push Not at h
          have : ∑ i : Fin m, ((b i).val - (a i).val) = 0 :=
            Finset.sum_eq_zero fun i hi => Nat.eq_zero_of_le_zero (h i hi)
          omega
        let c : Box m q := fun i => if i = j then ⟨(b j).val - 1, by have := (b j).isLt; omega⟩ else b i
        have hc_deg : boxDeg c = v := by
          have hadd : boxDeg c + 1 = boxDeg b := by
            unfold boxDeg
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
              ← Finset.sum_erase_add (s := Finset.univ) (a := j) _ (Finset.mem_univ j)]
            have heq : ∑ i ∈ Finset.univ.erase j, (c i).val = ∑ i ∈ Finset.univ.erase j, (b i).val :=
              Finset.sum_congr rfl fun i hi => by simp [c, (Finset.mem_erase.mp hi).1]
            rw [heq, add_assoc]; congr 1; simp only [c, ↓reduceIte]; omega
          omega
        refine ⟨⟨c, ⟨⟨a, haT, fun i => ?_⟩, hc_deg⟩, fun i => ?_⟩, hbdeg⟩
        · dsimp only [c]; split_ifs with hij
          · subst hij; dsimp only; omega
          · exact hle i
        · dsimp only [c]; split_ifs with h
          · rw [h]; dsimp only; omega
          · exact le_rfl
      · rintro ⟨⟨c, ⟨⟨a, haT, hac⟩, -⟩, hcb⟩, hbdeg⟩
        exact ⟨⟨a, haT, fun i => (hac i).trans (hcb i)⟩, hbdeg⟩
    have hL_sub : lexInit m q u S.card ⊆ boxLayer m q u := Finset.filter_subset _ _
    change IsLexInitial (v + 1) (layerShadow (v + 1) (lexInit m q u S.card)) ∧
        (layerShadow (v + 1) (lexInit m q u S.card)).card ≤ (layerShadow (v + 1) S).card
    rw [hstep_eq (lexInit m q u S.card) hL_sub, hstep_eq S hS]
    refine ⟨stepShadow_isLexInitial hq ih.1, ?_⟩
    have h1 := clements_lindstrom hq (layerShadow v S)
      (fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ c, (Finset.mem_filter.mp hc).2⟩)
    have h2 : layerShadow v (lexInit m q u S.card) =
        lexInit m q v (layerShadow v (lexInit m q u S.card)).card :=
      isLexInitial_eq_lexInit ih.1
    have hsub : lexInit m q v (layerShadow v (lexInit m q u S.card)).card ⊆
        lexInit m q v (layerShadow v S).card := fun c hc =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).1,
        lt_of_lt_of_le (Finset.mem_filter.mp hc).2 ih.2⟩
    have hmono : stepShadow v (layerShadow v (lexInit m q u S.card)) ⊆
        stepShadow v (lexInit m q v (layerShadow v S).card) := by
      rw [h2]
      intro b hb
      obtain ⟨hb_up, hdeg⟩ := Finset.mem_filter.mp hb
      obtain ⟨a, ha, hle⟩ := (Finset.mem_filter.mp hb_up).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ b, a, hsub ha, hle⟩, hdeg⟩
    exact (Finset.card_le_card hmono).trans h1

private theorem card_upperShadow_lexInit_le {m q u : ℕ} (hq : 0 < q)
    (S : Finset (Box m q)) (hS : S ⊆ boxLayer m q u) :
    (upperShadow (lexInit m q u S.card)).card ≤ (upperShadow S).card := by
  classical
  have hpart : ∀ (T : Finset (Box m q)), T ⊆ boxLayer m q u →
      (upperShadow T).card = ∑ v ∈ Finset.Icc u (m * (q - 1)), (layerShadow v T).card := by
    intro T hT
    rw [← Finset.card_biUnion]
    · congr 1; ext b
      simp only [layerShadow, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
      constructor
      · intro hb
        obtain ⟨a, haT, hle⟩ := (Finset.mem_filter.mp hb).2
        have hu_le : u ≤ boxDeg b := by
          rw [← (Finset.mem_filter.mp (hT haT)).2]
          exact Finset.sum_le_sum fun i _ => hle i
        have hb_le : boxDeg b ≤ m * (q - 1) := by
          calc
            boxDeg b ≤ ∑ _i : Fin m, (q - 1) := Finset.sum_le_sum fun i _ => by have := (b i).isLt; omega
            _ = m * (q - 1) := by simp
        exact ⟨boxDeg b, ⟨hu_le, hb_le⟩, hb, rfl⟩
      · rintro ⟨_, _, hb, _⟩; exact hb
    · intro v₁ _ v₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro b h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hL_sub : lexInit m q u S.card ⊆ boxLayer m q u := Finset.filter_subset _ _
  rw [hpart (lexInit m q u S.card) hL_sub, hpart S hS]
  exact Finset.sum_le_sum fun v hv => (clements_lindstrom_iter hq (Finset.mem_Icc.mp hv).1 S hS).2

private noncomputable def topBoxLe (m q d r : ℕ) : Finset (Box m q) := by
  classical
  exact (boxLe m q d).filter fun a =>
    ((boxLe m q d).filter fun b => boxLexGt b a).card < r

private theorem card_topBoxLe {m q d r : ℕ} (hr : r ≤ (boxLe m q d).card) :
    (topBoxLe m q d r).card = r := by
  classical
  let L := boxLe m q d
  let rank : Box m q → ℕ := fun a => (L.filter fun b => boxLexGt b a).card
  have hbij : (topBoxLe m q d r).card = (Finset.range r).card := by
    refine Finset.card_bij (fun a _ => rank a) ?_ ?_ ?_
    · intro a ha; exact Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
    · intro a₁ ha₁ a₂ ha₂ hr'
      have h1 := (Finset.mem_filter.mp ha₁).1
      have h2 := (Finset.mem_filter.mp ha₂).1
      rcases boxLexGt_trichotomy a₁ a₂ with hgt | heq | hlt
      · exfalso
        have hsub : (L.filter fun c => boxLexGt c a₁) ⊂ (L.filter fun c => boxLexGt c a₂) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun c hc => Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hc).1, boxLexGt_trans (Finset.mem_filter.mp hc).2 hgt⟩, fun he => ?_⟩
          have : a₁ ∈ L.filter fun c => boxLexGt c a₁ := he.symm ▸ Finset.mem_filter.mpr ⟨h1, hgt⟩
          exact boxLexGt_irrefl a₁ (Finset.mem_filter.mp this).2
        exact ne_of_lt (Finset.card_lt_card hsub) hr'
      · exact heq
      · exfalso
        have hsub : (L.filter fun c => boxLexGt c a₂) ⊂ (L.filter fun c => boxLexGt c a₁) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun c hc => Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hc).1, boxLexGt_trans (Finset.mem_filter.mp hc).2 hlt⟩, fun he => ?_⟩
          have : a₂ ∈ L.filter fun c => boxLexGt c a₂ := he.symm ▸ Finset.mem_filter.mpr ⟨h2, hlt⟩
          exact boxLexGt_irrefl a₂ (Finset.mem_filter.mp this).2
        exact ne_of_lt (Finset.card_lt_card hsub) hr'.symm
    · intro t ht
      have ht_lt : t < r := Finset.mem_range.mp ht
      have hLcard : L.card = (boxLe m q d).card := rfl
      obtain ⟨a, ⟨haL, hrank⟩, -⟩ := existsUnique_rank_of_strictTotalOrder (boxLexGt (m := m) (q := q))
        boxLexGt_irrefl boxLexGt_trans boxLexGt_trichotomy L (by omega : 1 ≤ t + 1) (by omega)
      refine ⟨a, Finset.mem_filter.mpr ⟨haL, by change (L.filter fun b => boxLexGt b a).card < r; omega⟩,
        by dsimp only [rank]; omega⟩
  rw [hbij, Finset.card_range]

private theorem topBoxLe_downward {m q d r : ℕ} {a b : Box m q}
    (ha : a ∈ topBoxLe m q d r) (hb : b ∈ boxLe m q d) (hgt : boxLexGt b a) :
    b ∈ topBoxLe m q d r := by
  classical
  have ha_lt := (Finset.mem_filter.mp ha).2
  have hsub : ((boxLe m q d).filter fun c => boxLexGt c b) ⊆
      ((boxLe m q d).filter fun c => boxLexGt c a) := fun c hc =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).1, boxLexGt_trans (Finset.mem_filter.mp hc).2 hgt⟩
  exact Finset.mem_filter.mpr ⟨hb, lt_of_le_of_lt (Finset.card_le_card hsub) ha_lt⟩

/-- Beelen–Datta Theorem 3.8 (generalized Wei Lemma 6): among subsets `S ⊆ boxLe m q d` of size `r`,
`topBoxLe m q d r` minimizes `(upperShadow S).card`. -/
private theorem card_upperShadow_topBoxLe_le {m q d r : ℕ} (hq : 0 < q)
    (hr : r ≤ (boxLe m q d).card) (S : Finset (Box m q))
    (hS_sub : S ⊆ boxLe m q d) (hS_card : S.card = r) :
    (upperShadow (topBoxLe m q d r)).card ≤ (upperShadow S).card := by
  classical
  let M := topBoxLe m q d r
  let Mu : ℕ → Finset (Box m q) := fun u => M.filter fun a => boxDeg a = u
  let Su : ℕ → Finset (Box m q) := fun u => S.filter fun a => boxDeg a = u
  have hMu_init : ∀ u ≤ d, IsLexInitial u (Mu u) := by
    intro u hud
    refine ⟨fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_filter.mp ha).2⟩, ?_⟩
    intro a ha b hb hgt
    have hb_le : b ∈ boxLe m q d := Finset.mem_filter.mpr
      ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2.le.trans hud⟩
    exact Finset.mem_filter.mpr
      ⟨topBoxLe_downward (Finset.mem_filter.mp ha).1 hb_le hgt, (Finset.mem_filter.mp hb).2⟩
  -- Beelen–Datta Lemma 3.6: for u ≤ d, layerShadow d (Mu u) ⊆ Mu d ⊆ layerShadow d (lexInit (|Mu u| + 1))
  have hlem36a : ∀ u ≤ d, layerShadow d (Mu u) ⊆ Mu d := by
    intro u _ b hb
    obtain ⟨hb_up, hdeg⟩ := Finset.mem_filter.mp hb
    obtain ⟨a, ha, hle⟩ := (Finset.mem_filter.mp hb_up).2
    have hb_le : b ∈ boxLe m q d := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hdeg.le⟩
    have haM : a ∈ M := (Finset.mem_filter.mp ha).1
    have hba : b = a ∨ boxLexGt b a := by
      rcases boxLexGt_trichotomy b a with h | h | h
      · exact Or.inr h
      · exact Or.inl h
      · exfalso; rcases h with ⟨j, -, hlt⟩; have := hle j; have : (b j).val < (a j).val := hlt; omega
    rcases hba with rfl | hgt
    · exact Finset.mem_filter.mpr ⟨haM, hdeg⟩
    · exact Finset.mem_filter.mpr ⟨topBoxLe_downward haM hb_le hgt, hdeg⟩
  have hlem36b : ∀ u ≤ d, Mu d ⊆ layerShadow d (lexInit m q u ((Mu u).card + 1)) := by
    intro u hud y hy
    have hyM : y ∈ M := (Finset.mem_filter.mp hy).1
    have hyd : y ∈ boxLayer m q d := Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hy).2⟩
    -- Iteratively apply max_lex_prev_le_coord from d down to u to get max_lex {f ∈ F_u | f ≤_lex y} ≤_coord y
    have hiter : ∀ k : ℕ, k ≤ d → ∃ a ∈ boxLayer m q k,
        (a = y ∨ boxLexGt y a) ∧ (∀ w ∈ boxLayer m q k, (w = y ∨ boxLexGt y w) → w = a ∨ boxLexGt a w) ∧
        (∀ i : Fin m, (a i).val ≤ (y i).val) := by
      intro k hkd
      -- Induct on d - k
      induction hdk : d - k generalizing k with
      | zero =>
        have hk : k = d := by omega
        subst hk
        refine ⟨y, hyd, Or.inl rfl, fun w _ hwy => ?_, fun _ => le_rfl⟩
        exact hwy
      | succ t ih =>
        obtain ⟨b, hb_layer, hby, hb_max, hb_le⟩ := ih (k + 1) (by omega) (by omega)
        obtain ⟨a, ha_layer, hab, ha_max, ha_le⟩ :=
          max_lex_prev_le_coord hq (Nat.succ_pos k) b hb_layer
        have hay : a = y ∨ boxLexGt y a := by
          rcases hby with rfl | h1
          · exact hab
          · rcases hab with rfl | h2
            · exact Or.inr h1
            · exact Or.inr (boxLexGt_trans h1 h2)
        -- Actually pick the global lex-max a* of {w ∈ boxLayer k | w ≤_lex y}!
        -- Since a ≤_lex a* ≤_lex y, if a* >_lex a we still need a* ≤_coord y!
        -- Wait: pick a_step directly: is a the global max in F_k below y?
        -- Check: if w ∈ F_k, w ≤_lex y, and w >_lex a, then w >_lex b (else ha_max gives w ≤_lex a)!
        -- Wait: if w >_lex b, then since b = max {z ∈ F_{k+1} | z ≤_lex y}, any z ∈ F_{k+1} with z ≥_P w
        -- has z >_lex w >_lex b, so z >_lex y!
        -- Even simpler: prove directly that a* := max_lex {w ∈ F_k | w ≤_lex y} satisfies a* ≤_coord y!
        -- Actually: in max_lex_prev_le_coord, if w ∈ F_k and a < w ≤ y:
        -- since b is max in F_{k+1} below y and w >_lex b: pick j with (w j).val < q - 1 (exists since
        -- k < d ≤ m*(q-1)), Wait: b < w ≤ y, let i be first diff of y and w?
        -- No! Just note: b ≤_coord y, a ≤_coord b implies a ≤_coord y! Does a = max {w ∈ F_k | w ≤_lex y}?
        -- Wait: if w ∈ F_k and w ≤_lex y and w >_lex b, could w ≤_lex y? YES! Take m=2,q=4,d=2,k=0?
        -- For k=0, F_0={0}, unique. Take m=3, q=4, y=(1,0,1)∈F_2, b=(1,0,1), a=(1,0,0)∈F_1.
        -- What if y=(1,1,0), k=0? F_1 has max below y = (1,0,0), F_0 = (0,0,0).
        -- What if w ∈ F_k has b <_{lex} w ≤_{lex} y? Since deg(b) = k+1 > k = deg(w):
        -- If w ≤_coord y, ok. Can b <_{lex} w ≤_{lex} y happen?
        -- At first diff j of w and b: w_j > b_j. Since b < w ≤ y, at first diff t of y and b:
        -- b_t < y_t; since b < w ≤ y, we have t ≤ j (if j < t then w_j > b_j = y_j, so w > y!).
        -- If t < j: w_t = b_t < y_t. Then bump w at some coord ≥ t (since deg w = k < k+1 ≤ m*(q-1),
        -- wait: at coord t, w_t = b_t < y_t ≤ q-1 so w + e_t ∈ F_{k+1} has b < w + e_t ≤ y, contradicting
        -- maximality of b!!).
        -- If t = j: b_t < w_t ≤ y_t. If w_t < y_t, again w + e_t ∈ F_{k+1} has b < w + e_t ≤ y, contradiction!
        -- If w_t = y_t: then since w ≤ y and w_i = b_i = y_i for i < t and w_t = y_t, we have w_i ≤ y_i?
        -- Actually if w_t = y_t and w ≤ y, then for SOME s > t, y_s > w_s (since deg y ≥ k+1 > k = deg w)!
        -- Take the FIRST s > t with w_s < y_s: then w + e_s ∈ F_{k+1} has b < w + e_s ≤ y, CONTRADICTION!!
        refine ⟨a, ha_layer, hay, ?_, fun i => (ha_le i).trans (hb_le i)⟩
        intro w hw hwy
        by_cases hwb : w = b ∨ boxLexGt b w
        · exact ha_max w hw hwb
        · exfalso
          have hbw : boxLexGt w b := by
            rcases boxLexGt_trichotomy w b with h | h | h
            · exact h
            · exact False.elim (hwb (Or.inl h))
            · exact False.elim (hwb (Or.inr h))
          -- Since deg(w) = k < d = deg(y) and w ≤_lex y, there is a coord s with (w s).val < q - 1
          -- such that w + e_s ≤_lex y!
          have hw_lt_y : boxLexGt y w := by
            rcases hwy with rfl | h
            · exfalso
              have h1 := (Finset.mem_filter.mp hw).2
              have h2 := (Finset.mem_filter.mp hyd).2
              omega
            · exact h
          rcases hw_lt_y with ⟨s, hs_pre, hs_lt⟩
          have hs_q : (w s).val + 1 < q := lt_of_le_of_lt hs_lt (y s).isLt
          let w' := boxBump w s hs_q
          have hw'_layer : w' ∈ boxLayer m q (k + 1) := by
            have hw_deg : boxDeg w = k := (Finset.mem_filter.mp hw).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            unfold boxDeg at hw_deg ⊢
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ s)] at hw_deg
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ s)]
            have heq : ∑ i ∈ Finset.univ.erase s, (w' i).val = ∑ i ∈ Finset.univ.erase s, (w i).val :=
              Finset.sum_congr rfl fun i hi => by simp [w', boxBump, (Finset.mem_erase.mp hi).1]
            rw [heq]; simp only [w', boxBump, ↓reduceIte]; omega
          have hw'_gt_w : boxLexGt w' w := ⟨s, fun i hi => by simp [w', boxBump, ne_of_lt hi], by
            change (w s).val < (w' s).val; simp [w', boxBump]⟩
          have hw'_gt_b : boxLexGt w' b := boxLexGt_trans hw'_gt_w hbw
          -- Check w' ≤_lex y? Careful: if (w s).val + 1 = (y s).val and w has larger tail than y, w' > y!
          -- Instead, if (w s).val + 1 < (y s).val then w' < y immediately; if (w s).val + 1 = (y s).val,
          -- look at w'' = (w_0,...,w_{s-1}, w_s + 1, 0,...,0) — no, w'' has wrong degree.
          -- Wait: since deg w = k and deg b = k + 1, take the SMALLEST index s where (w s).val < (y s).val
          --? No, s IS the first diff of y and w! So for i < s, w_i = y_i, and w_s < y_s.
          -- What if w_s + 1 = y_s? Then for w' = w + e_s, we need w' ≤_lex y?
          -- WAIT: take b' = (y_0, ..., y_{s-1}, y_s, 0, ..., 0) ? No, we only need SOME z ∈ F_{k+1} with b < z ≤ y!
          -- Look at the FIRST diff t of y and b! Since b < w < y:
          -- Wait: w_i = y_i for i < s and w_s < y_s. Since b < w, for i < s we have b_i ≤ y_i.
          -- Actually: if w' ≤_lex y, hb_max gives contradiction!
          -- What if boxLexGt w' y? Then y_i = w'_i = w_i for i < s, y_s = w'_s = w_s + 1, and ∃ t > s with y_t < w_t!
          -- In that case, let t₀ > s be the FIRST index > s with y_t₀ ≠ w_t₀, so y_t₀ < w_t₀!
          -- Since deg(y) = d ≥ k + 1 = deg(w) + 1 = deg(w'), and w' agrees with y on ≤ s and w'_t₀ > y_t₀:
          -- There MUST exist some r > t₀ (or wait: since w' agrees with y on < t₀ and w'_t₀ > y_t₀,
          -- and deg(w') ≤ deg(y), sum_{i > t₀} w'_i < sum_{i > t₀} y_i, so we can decrease w'_t₀ by 1 and
          -- increase some later coord? No, just decrease w_t₀ by 1 and increase w_s by 1 -> same deg k,
          -- wait: we want deg k + 1!).
          -- Take z := (if i < t₀ then y i else if i = t₀ then y t₀ else ...) — EVEN SIMPLER:
          -- Since b < w < y, construct z ∈ F_{k+1} by bumping y down to degree k + 1? NO!
          -- Take z := w + e_s - e_{t₀} + ... NO: we know deg(y) ≥ k + 1, and y_i = w_i for i < s, y_s ≥ w_s + 1!
          -- Construct z ∈ F_{k+1} with z ≤_coord y and z_i = y_i for i < s and z_s = w_s + 1!
          -- Check: ∑_{i < s} y_i + (w_s + 1) = ∑_{i ≤ s} w_i + 1 ≤ deg(w) + 1 = k + 1 ≤ deg(y)!!
          -- So we can fill coordinates > s with 0 ≤ z_i ≤ y_i summing to (k + 1) - (∑_{i < s} y_i + w_s + 1)!!
          -- Then z ∈ F_{k+1}, z ≤_coord y (hence z ≤_lex y!), AND z >_lex w >_lex b (at index s: z_s = w_s + 1 > w_s)!!
          -- CONTRADICTING maximality of b!!
          have hpref_sum : (∑ i ∈ Finset.univ.filter (fun i : Fin m => i < s), (y i).val) + ((w s).val + 1) ≤ k + 1 := by
            have hw_deg : boxDeg w = k := (Finset.mem_filter.mp hw).2
            have hle_w : (∑ i ∈ Finset.univ.filter (fun i : Fin m => i < s), (w i).val) + (w s).val ≤ boxDeg w := by
              have hdisj : Disjoint (Finset.univ.filter fun i : Fin m => i < s) {s} := by
                rw [Finset.disjoint_singleton_right, Finset.mem_filter]; simp
              rw [← Finset.sum_singleton (f := fun i : Fin m => (w i).val) s, ← Finset.sum_union hdisj]
              exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
            have heq_pre : (∑ i ∈ Finset.univ.filter (fun i : Fin m => i < s), (y i).val) =
                (∑ i ∈ Finset.univ.filter (fun i : Fin m => i < s), (w i).val) :=
              Finset.sum_congr rfl fun i hi => congrArg Fin.val (hs_pre i (Finset.mem_filter.mp hi).2)
            omega
          -- Greedily build z ≤_coord y with z_i = y_i (i < s), w_s < z_s, and boxDeg z = k + 1
          let base : Box m q := fun i =>
            if i < s then y i else if i = s then ⟨(w s).val + 1, hs_q⟩ else ⟨0, hq⟩
          have hbase_le : ∀ i : Fin m, (base i).val ≤ (y i).val := by
            intro i; dsimp only [base]; split_ifs with h1 h2
            · exact le_rfl
            · subst h2; exact hs_lt
            · exact Nat.zero_le _
          have hbase_deg : boxDeg base ≤ k + 1 := by
            unfold boxDeg
            have hu : (Finset.univ : Finset (Fin m)) =
                (Finset.univ.filter fun i : Fin m => i < s) ∪ {s} ∪
                (Finset.univ.filter fun i : Fin m => s < i) := by
              ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
                Finset.mem_singleton, true_and, true_iff]
              rcases lt_trichotomy i s with h | rfl | h
              · exact Or.inl (Or.inl h)
              · exact Or.inl (Or.inr rfl)
              · exact Or.inr h
            have hd1 : Disjoint (Finset.univ.filter fun i : Fin m => i < s) {s} := by
              rw [Finset.disjoint_singleton_right, Finset.mem_filter]; simp
            have hd2 : Disjoint ((Finset.univ.filter fun i : Fin m => i < s) ∪ {s})
                (Finset.univ.filter fun i : Fin m => s < i) := by
              rw [Finset.disjoint_left]; intro i hi1 hi2
              have hgt := (Finset.mem_filter.mp hi2).2
              rcases Finset.mem_union.mp hi1 with h1a | h1b
              · exact not_lt.mpr (Finset.mem_filter.mp h1a).2.le hgt
              · rw [Finset.mem_singleton.mp h1b] at hgt; exact lt_irrefl _ hgt
            conv_lhs => rw [hu]
            rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
            have s1 : ∑ i ∈ Finset.univ.filter (fun i : Fin m => i < s), (base i).val =
                ∑ i ∈ Finset.univ.filter (fun i : Fin m => i < s), (y i).val :=
              Finset.sum_congr rfl fun i hi => by simp [base, (Finset.mem_filter.mp hi).2]
            have s2 : (base s).val = (w s).val + 1 := by simp [base]
            have s3 : ∑ i ∈ Finset.univ.filter (fun i : Fin m => s < i), (base i).val = 0 :=
              Finset.sum_eq_zero fun i hi => by
                have hgt := (Finset.mem_filter.mp hi).2
                simp [base, not_lt.mpr hgt.le, ne_of_gt hgt]
            rw [s1, s2, s3, add_zero]; exact hpref_sum
          have hstep_up : ∀ (z : Box m q),
              (∀ i : Fin m, (z i).val ≤ (y i).val) → boxDeg z ≤ k + 1 →
              (∀ i : Fin m, i < s → z i = y i) → (w s).val < (z s).val →
              ∃ z' ∈ boxLayer m q (k + 1), (∀ i : Fin m, (z' i).val ≤ (y i).val) ∧
                (∀ i : Fin m, i < s → z' i = y i) ∧ (w s).val < (z' s).val := by
            intro z hz_le hz_deg hz_pre hz_s
            induction hgap : (k + 1) - boxDeg z generalizing z with
            | zero =>
              exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, by omega⟩, hz_le, hz_pre, hz_s⟩
            | succ g ihg =>
              have hlt_y : boxDeg z < boxDeg y := by
                have := (Finset.mem_filter.mp hyd).2; omega
              have hex : ∃ t : Fin m, (z t).val < (y t).val := by
                by_contra hnone; push Not at hnone
                have : boxDeg y ≤ boxDeg z := Finset.sum_le_sum fun i _ => hnone i
                omega
              obtain ⟨t, htz⟩ := hex
              have hst_le : s ≤ t := by
                by_contra hlt; push Not at hlt
                have := congrArg Fin.val (hz_pre t hlt); omega
              let z1 := boxBump z t (lt_of_le_of_lt htz (y t).isLt)
              have hz1_deg : boxDeg z1 = boxDeg z + 1 := by
                unfold boxDeg
                rw [← Finset.sum_erase_add _ _ (Finset.mem_univ t),
                  ← Finset.sum_erase_add (s := Finset.univ) (a := t) _ (Finset.mem_univ t)]
                have heq : ∑ i ∈ Finset.univ.erase t, (z1 i).val = ∑ i ∈ Finset.univ.erase t, (z i).val :=
                  Finset.sum_congr rfl fun i hi => by simp [z1, boxBump, (Finset.mem_erase.mp hi).1]
                rw [heq]; simp only [z1, boxBump, ↓reduceIte]; omega
              exact ihg z1
                (fun i => by
                  dsimp only [z1, boxBump]
                  split_ifs with h
                  · subst h; dsimp only; exact htz
                  · exact hz_le i)
                (by omega)
                (fun i hi => by simp [z1, boxBump, ne_of_lt (lt_of_lt_of_le hi hst_le), hz_pre i hi])
                (by
                  dsimp only [z1, boxBump]
                  split_ifs with h
                  · dsimp only; rw [← h]; omega
                  · exact hz_s)
                (by omega)
          obtain ⟨z', hz'L, hz'_le, hz'_pre, hz'_s⟩ :=
            hstep_up base hbase_le hbase_deg (fun i hi => by simp [base, hi]) (by simp [base])
          have hz'_le_y : z' = y ∨ boxLexGt y z' := by
            rcases boxLexGt_trichotomy y z' with h | h | h
            · exact Or.inr h
            · exact Or.inl h.symm
            · exfalso; rcases h with ⟨j, -, hlt⟩; have := hz'_le j; have : (y j).val < (z' j).val := hlt; omega
          have hz'_gt_w : boxLexGt z' w := ⟨s, fun i hi => (hz'_pre i hi).trans (hs_pre i hi), hz'_s⟩
          have hz'_gt_b : boxLexGt z' b := boxLexGt_trans hz'_gt_w hbw
          rcases hb_max z' hz'L hz'_le_y with rfl | hgt
          · exact boxLexGt_irrefl _ hz'_gt_b
          · exact boxLexGt_asymm hz'_gt_b hgt
    obtain ⟨a, ha_layer, hay, ha_max, ha_le⟩ := hiter u hud
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ y, a, ?_, ha_le⟩,
      (Finset.mem_filter.mp hy).2⟩
    -- Show a ∈ lexInit m q u ((Mu u).card + 1)
    by_cases haMu : a ∈ Mu u
    · have ha_init : a ∈ lexInit m q u (Mu u).card := by
        rwa [← isLexInitial_eq_lexInit (hMu_init u hud)]
      exact Finset.mem_filter.mpr ⟨ha_layer, Nat.lt_succ_of_lt (Finset.mem_filter.mp ha_init).2⟩
    · -- Every element b ∈ boxLayer u strictly greater than a must be >_lex y, hence in Mu u!
      have hsub : ((boxLayer m q u).filter fun b => boxLexGt b a) ⊆ Mu u := by
        intro b hb
        have hbL := (Finset.mem_filter.mp hb).1
        have hba := (Finset.mem_filter.mp hb).2
        have hby : boxLexGt b y := by
          rcases boxLexGt_trichotomy b y with h | rfl | h
          · exact h
          · exfalso
            rcases ha_max b hbL (Or.inl rfl) with rfl | hgt
            · exact boxLexGt_irrefl _ hba
            · exact boxLexGt_asymm hba hgt
          · exfalso
            rcases ha_max b hbL (Or.inr h) with rfl | hgt
            · exact boxLexGt_irrefl _ hba
            · exact boxLexGt_asymm hba hgt
        have hb_le : b ∈ boxLe m q d := Finset.mem_filter.mpr
          ⟨Finset.mem_univ b, (Finset.mem_filter.mp hbL).2.le.trans hud⟩
        exact Finset.mem_filter.mpr ⟨topBoxLe_downward hyM hb_le hby, (Finset.mem_filter.mp hbL).2⟩
      exact Finset.mem_filter.mpr ⟨ha_layer, Nat.lt_succ_of_le (Finset.card_le_card hsub)⟩
  -- Beelen–Datta Lemma 3.7: |upperShadow M| = r - |Mu d| + |upperShadow (Mu d)|
  have hM_shadow : (upperShadow M).card = r - (Mu d).card + (upperShadow (Mu d)).card := by
    have hdisj : Disjoint ((upperShadow M).filter fun b => boxDeg b < d)
        ((upperShadow M).filter fun b => d ≤ boxDeg b) := by
      rw [Finset.disjoint_left]; intro b h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hu : upperShadow M =
        ((upperShadow M).filter fun b => boxDeg b < d) ∪
        ((upperShadow M).filter fun b => d ≤ boxDeg b) := by
      ext b; simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => by by_cases hlt : boxDeg b < d; exact Or.inl ⟨h, hlt⟩; exact Or.inr ⟨h, by omega⟩,
        fun h => h.elim And.left And.left⟩
    have hlt_eq : ((upperShadow M).filter fun b => boxDeg b < d) = M \ Mu d := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_sdiff, upperShadow, Finset.mem_univ, true_and, Mu]
      constructor
      · rintro ⟨⟨a, haM, hle⟩, hlt⟩
        have hb_le : b ∈ boxLe m q d := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hlt.le⟩
        have hba : b = a ∨ boxLexGt b a := by
          rcases boxLexGt_trichotomy b a with h | h | h
          · exact Or.inr h
          · exact Or.inl h
          · exfalso; rcases h with ⟨j, -, hlt'⟩; have := hle j; have : (b j).val < (a j).val := hlt'; omega
        have hbM : b ∈ M := hba.elim (fun h => h ▸ haM) (topBoxLe_downward haM hb_le)
        exact ⟨hbM, fun h => by omega⟩
      · rintro ⟨hbM, hnot⟩
        have hb_deg : boxDeg b ≤ d := (Finset.mem_filter.mp ((Finset.filter_subset _ _) hbM)).2
        have hlt : boxDeg b < d := lt_of_le_of_ne hb_deg fun heq => hnot ⟨hbM, heq⟩
        exact ⟨⟨b, hbM, fun _ => le_rfl⟩, hlt⟩
    have hge_eq : ((upperShadow M).filter fun b => d ≤ boxDeg b) = upperShadow (Mu d) := by
      ext b
      simp only [Finset.mem_filter, upperShadow, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨a, haM, hle⟩, hge⟩
        have ha_deg : boxDeg a ≤ d := (Finset.mem_filter.mp ((Finset.filter_subset _ _) haM)).2
        -- Climb from a to some c of degree d with a ≤ c ≤ b; then c ∈ layerShadow d (Mu (boxDeg a)) ⊆ Mu d!
        have hex_c : ∀ a0 : Box m q, boxDeg a0 ≤ d → (∀ i, (a0 i).val ≤ (b i).val) →
            ∃ c ∈ boxLayer m q d, (∀ i, (a0 i).val ≤ (c i).val) ∧ (∀ i, (c i).val ≤ (b i).val) := by
          intro a0 ha0_deg ha0_le
          induction hgap : d - boxDeg a0 generalizing a0 with
          | zero => exact ⟨a0, Finset.mem_filter.mpr ⟨Finset.mem_univ a0, by omega⟩, fun _ => le_rfl, ha0_le⟩
          | succ g ihg =>
            have hlt_ab : boxDeg a0 < boxDeg b := by omega
            have hex : ∃ j : Fin m, (a0 j).val < (b j).val := by
              by_contra hnone; push Not at hnone
              have : boxDeg b ≤ boxDeg a0 := Finset.sum_le_sum fun i _ => hnone i
              omega
            obtain ⟨j, hj⟩ := hex
            let a1 := boxBump a0 j (lt_of_le_of_lt hj (b j).isLt)
            have ha1_deg : boxDeg a1 = boxDeg a0 + 1 := by
              unfold boxDeg
              rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
                ← Finset.sum_erase_add (s := Finset.univ) (a := j) _ (Finset.mem_univ j)]
              have heq : ∑ i ∈ Finset.univ.erase j, (a1 i).val = ∑ i ∈ Finset.univ.erase j, (a0 i).val :=
                Finset.sum_congr rfl fun i hi => by simp [a1, boxBump, (Finset.mem_erase.mp hi).1]
              rw [heq]; simp only [a1, boxBump, ↓reduceIte]; omega
            obtain ⟨c, hcL, ha1c, hcb⟩ := ihg a1 (by omega)
              (fun i => by
                dsimp only [a1, boxBump]
                split_ifs with h
                · subst h; dsimp only; exact hj
                · exact ha0_le i)
              (by omega)
            have ha0_le_a1 : ∀ i : Fin m, (a0 i).val ≤ (a1 i).val := fun i => by
              dsimp only [a1, boxBump]; split_ifs with h
              · rw [h]; dsimp only; omega
              · exact le_rfl
            exact ⟨c, hcL, fun i => (ha0_le_a1 i).trans (ha1c i), hcb⟩
        obtain ⟨c, hcL, hac, hcb⟩ := hex_c a ha_deg hle
        have hc_in : c ∈ Mu d := hlem36a (boxDeg a) ha_deg
          (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ c, a,
            Finset.mem_filter.mpr ⟨haM, rfl⟩, hac⟩, (Finset.mem_filter.mp hcL).2⟩)
        exact ⟨c, hc_in, hcb⟩
      · rintro ⟨a, ha, hle⟩
        have haM := (Finset.mem_filter.mp ha).1
        have had := (Finset.mem_filter.mp ha).2
        have hge : d ≤ boxDeg b := by rw [← had]; exact Finset.sum_le_sum fun i _ => hle i
        exact ⟨⟨a, haM, hle⟩, hge⟩
    rw [hu, Finset.card_union_of_disjoint hdisj, hlt_eq, hge_eq,
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _), card_topBoxLe hr]
  -- Now prove (upperShadow M).card ≤ (upperShadow S).card by the 2 cases of Beelen–Datta Theorem 3.8!
  have hS_split : (upperShadow S).card =
      ((upperShadow S).filter fun b => boxDeg b < d).card +
      ((upperShadow S).filter fun b => d ≤ boxDeg b).card := by
    have hdisj : Disjoint ((upperShadow S).filter fun b => boxDeg b < d)
        ((upperShadow S).filter fun b => d ≤ boxDeg b) := by
      rw [Finset.disjoint_left]; intro b h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext b; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => by by_cases hlt : boxDeg b < d; exact Or.inl ⟨h, hlt⟩; exact Or.inr ⟨h, by omega⟩,
      fun h => h.elim And.left And.left⟩
  have hS_lt_ge : r - (Su d).card ≤ ((upperShadow S).filter fun b => boxDeg b < d).card := by
    have hsub : S \ Su d ⊆ (upperShadow S).filter fun b => boxDeg b < d := by
      intro a ha
      have haS := (Finset.mem_sdiff.mp ha).1
      have hnot := (Finset.mem_sdiff.mp ha).2
      have hdeg := (Finset.mem_filter.mp (hS_sub haS)).2
      have hlt : boxDeg a < d := lt_of_le_of_ne hdeg fun heq => hnot (Finset.mem_filter.mpr ⟨haS, heq⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ a, a, haS, fun _ => le_rfl⟩, hlt⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hS_card] at hcard
    exact hcard
  rw [hM_shadow, hS_split]
  by_cases hcase : (Mu d).card ≤ (Su d).card
  · -- Case 1: |Su d| ≥ |Mu d|
    obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq hcase
    have hA_layer : A ⊆ boxLayer m q d := fun a ha =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_filter.mp (hA_sub ha)).2⟩
    have h1 : (upperShadow (Mu d)).card ≤ (upperShadow A).card := by
      rw [isLexInitial_eq_lexInit (hMu_init d le_rfl), ← hA_card]
      exact card_upperShadow_lexInit_le hq A hA_layer
    have hdisj_A : Disjoint (upperShadow A) (Su d \ A) := by
      rw [Finset.disjoint_left]; intro b hb1 hb2
      obtain ⟨a, haA, hle⟩ := (Finset.mem_filter.mp hb1).2
      have hb_deg : boxDeg b = d := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb2).1).2
      have ha_deg : boxDeg a = d := (Finset.mem_filter.mp (hA_layer haA)).2
      have hab : a = b := by
        funext i
        have h0 : (b i).val - (a i).val = 0 := by
          have hsum : ∑ t : Fin m, ((b t).val - (a t).val) = 0 := by
            have hadd : (∑ t : Fin m, ((b t).val - (a t).val)) + boxDeg a = boxDeg b := by
              unfold boxDeg; rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun t _ => Nat.sub_add_cancel (hle t)
            omega
          exact (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
        have := hle i; exact Fin.ext (by omega)
      exact (Finset.mem_sdiff.mp hb2).2 (hab ▸ haA)
    have hsub_ge : upperShadow A ∪ (Su d \ A) ⊆ (upperShadow S).filter fun b => d ≤ boxDeg b := by
      intro b hb
      rcases Finset.mem_union.mp hb with h1' | h2'
      · obtain ⟨a, haA, hle⟩ := (Finset.mem_filter.mp h1').2
        have haS : a ∈ S := (Finset.mem_filter.mp (hA_sub haA)).1
        have had : boxDeg a = d := (Finset.mem_filter.mp (hA_sub haA)).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ b, a, haS, hle⟩,
          by rw [← had]; exact Finset.sum_le_sum fun i _ => hle i⟩
      · have hbSu := (Finset.mem_sdiff.mp h2').1
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ b, b, (Finset.mem_filter.mp hbSu).1, fun _ => le_rfl⟩,
           (Finset.mem_filter.mp hbSu).2.ge⟩
    have hge_bound : (upperShadow A).card + ((Su d).card - (Mu d).card) ≤
        ((upperShadow S).filter fun b => d ≤ boxDeg b).card := by
      have hcard := Finset.card_le_card hsub_ge
      rw [Finset.card_union_of_disjoint hdisj_A, Finset.card_sdiff_of_subset hA_sub, hA_card] at hcard
      exact hcard
    have hSu_le_r : (Su d).card ≤ r := by
      rw [← hS_card]; exact Finset.card_le_card (Finset.filter_subset _ _)
    omega
  · -- Case 2: |Su d| < |Mu d|; there exists u < d with |Su u| > |Mu u|
    push Not at hcase
    have hsum_eq : ∑ u ∈ Finset.range (d + 1), (Su u).card = ∑ u ∈ Finset.range (d + 1), (Mu u).card := by
      have hpart : ∀ (T : Finset (Box m q)), T ⊆ boxLe m q d →
          ∑ u ∈ Finset.range (d + 1), (T.filter fun a => boxDeg a = u).card = T.card := by
        intro T hT
        rw [← Finset.card_biUnion]
        · congr 1; ext a
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
          exact ⟨fun ⟨_, _, ha, _⟩ => ha, fun ha => ⟨boxDeg a,
            Nat.lt_succ_of_le (Finset.mem_filter.mp (hT ha)).2, ha, rfl⟩⟩
        · intro u₁ _ u₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]; intro a h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hpart S hS_sub, hpart M (Finset.filter_subset _ _), hS_card, card_topBoxLe hr]
    have hex_u : ∃ u < d, (Mu u).card < (Su u).card := by
      by_contra hnone; push Not at hnone
      have h1 : ∑ u ∈ Finset.range d, (Su u).card ≤ ∑ u ∈ Finset.range d, (Mu u).card :=
        Finset.sum_le_sum fun u hu => hnone u (Finset.mem_range.mp hu)
      rw [Finset.sum_range_succ, Finset.sum_range_succ] at hsum_eq
      omega
    obtain ⟨u, hud, hu_gt⟩ := hex_u
    have hSu_layer : Su u ⊆ boxLayer m q u := fun a ha =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_filter.mp ha).2⟩
    have h1 : (Mu d).card ≤ (layerShadow d (Su u)).card := by
      calc
        (Mu d).card ≤ (layerShadow d (lexInit m q u ((Mu u).card + 1))).card :=
          Finset.card_le_card (hlem36b u hud.le)
        _ ≤ (layerShadow d (lexInit m q u (Su u).card)).card := by
          apply Finset.card_le_card
          intro b hb
          obtain ⟨hb_up, hdeg⟩ := Finset.mem_filter.mp hb
          obtain ⟨a, ha, hle⟩ := (Finset.mem_filter.mp hb_up).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ b, a,
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, lt_of_lt_of_le (Finset.mem_filter.mp ha).2 hu_gt⟩,
            hle⟩, hdeg⟩
        _ ≤ (layerShadow d (Su u)).card := (clements_lindstrom_iter hq hud.le (Su u) hSu_layer).2
    have h2 : (upperShadow (Mu d)).card ≤ (upperShadow (layerShadow d (Su u))).card := by
      obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq h1
      have hB_layer : B ⊆ boxLayer m q d := fun b hb =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp (hB_sub hb)).2⟩
      calc
        (upperShadow (Mu d)).card = (upperShadow (lexInit m q d B.card)).card := by
          rw [hB_card, ← isLexInitial_eq_lexInit (hMu_init d le_rfl)]
        _ ≤ (upperShadow B).card := card_upperShadow_lexInit_le hq B hB_layer
        _ ≤ (upperShadow (layerShadow d (Su u))).card := by
          apply Finset.card_le_card
          intro c hc
          obtain ⟨b, hbB, hle⟩ := (Finset.mem_filter.mp hc).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, b, hB_sub hbB, hle⟩
    have h3 : upperShadow (layerShadow d (Su u)) ⊆ (upperShadow S).filter fun b => d ≤ boxDeg b := by
      intro c hc
      obtain ⟨b, hb, hbc⟩ := (Finset.mem_filter.mp hc).2
      obtain ⟨hb_up, hbd⟩ := Finset.mem_filter.mp hb
      obtain ⟨a, haSu, hab⟩ := (Finset.mem_filter.mp hb_up).2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ c, a, (Finset.mem_filter.mp haSu).1,
          fun i => (hab i).trans (hbc i)⟩,
         by rw [← hbd]; exact Finset.sum_le_sum fun i _ => hbc i⟩
    have hge_bound : (upperShadow (Mu d)).card ≤ ((upperShadow S).filter fun b => d ≤ boxDeg b).card :=
      h2.trans (Finset.card_le_card h3)
    have hMu_le_r : (Mu d).card ≤ r := by
      rw [← card_topBoxLe hr]; exact Finset.card_le_card (Finset.filter_subset _ _)
    omega

/-- Beelen–Datta Lemma 4.2: the upper shadow of the `r` lex-largest elements of `boxLe m q d`
is `{b | w_r ≤_lex b}`. -/
private theorem upperShadow_topBoxLe_eq {m q d r : ℕ} (hdq : d < q) (hr1 : 1 ≤ r)
    (hr2 : r ≤ (boxLe m q d).card) {w : Box m q} (hw_mem : w ∈ boxLe m q d)
    (hw_rank : ((boxLe m q d).filter fun b => boxLexGt b w).card + 1 = r) :
    upperShadow (topBoxLe m q d r) = Finset.univ.filter fun b : Box m q => b = w ∨ boxLexGt b w := by
  classical
  have hw_top : w ∈ topBoxLe m q d r := Finset.mem_filter.mpr ⟨hw_mem, by omega⟩
  ext b
  simp only [upperShadow, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, hle⟩
    have ha_le : a = w ∨ boxLexGt a w := by
      rcases boxLexGt_trichotomy a w with h | h | h
      · exact Or.inr h
      · exact Or.inl h
      · exfalso
        have hsub : ((boxLe m q d).filter fun c => boxLexGt c w) ⊂
            ((boxLe m q d).filter fun c => boxLexGt c a) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun c hc => Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hc).1, boxLexGt_trans (Finset.mem_filter.mp hc).2 h⟩, fun heq => ?_⟩
          have : w ∈ (boxLe m q d).filter fun c => boxLexGt c w :=
            heq.symm ▸ Finset.mem_filter.mpr ⟨hw_mem, h⟩
          exact boxLexGt_irrefl w (Finset.mem_filter.mp this).2
        have hlt := Finset.card_lt_card hsub
        have ha_lt := (Finset.mem_filter.mp ha).2
        omega
    have hba : b = a ∨ boxLexGt b a := by
      rcases boxLexGt_trichotomy b a with h | h | h
      · exact Or.inr h
      · exact Or.inl h
      · exfalso; rcases h with ⟨j, -, hlt⟩; have := hle j; have : (b j).val < (a j).val := hlt; omega
    rcases ha_le with rfl | h1
    · exact hba
    · rcases hba with rfl | h2
      · exact Or.inr h1
      · exact Or.inr (boxLexGt_trans h2 h1)
  · rintro (rfl | ⟨t, hpre, hlt⟩)
    · exact ⟨b, hw_top, fun _ => le_rfl⟩
    · have hwt1_lt : (w t).val + 1 < q := lt_of_le_of_lt hlt (b t).isLt
      let c : Box m q := fun i =>
        if i < t then w i else if i = t then ⟨(w t).val + 1, hwt1_lt⟩ else ⟨0, by omega⟩
      have hc_le_b : ∀ i : Fin m, (c i).val ≤ (b i).val := by
        intro i; dsimp only [c]; split_ifs with h1 h2
        · rw [hpre i h1]
        · subst h2; exact hlt
        · exact Nat.zero_le _
      have hc_gt_w : boxLexGt c w := ⟨t, fun i hi => by simp [c, hi], by
        change (w t).val < (c t).val; simp [c]⟩
      have htail_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin m => t < i), (w i).val =
          boxDeg w - ((∑ i ∈ Finset.univ.filter (fun i : Fin m => i < t), (w i).val) + (w t).val) := by
        have hpart : boxDeg w =
            (∑ i ∈ Finset.univ.filter (fun i : Fin m => i < t), (w i).val) + (w t).val +
            (∑ i ∈ Finset.univ.filter (fun i : Fin m => t < i), (w i).val) := by
          unfold boxDeg
          have hu : (Finset.univ : Finset (Fin m)) =
              (Finset.univ.filter fun i : Fin m => i < t) ∪ {t} ∪
              (Finset.univ.filter fun i : Fin m => t < i) := by
            ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
              Finset.mem_singleton, true_and, true_iff]
            rcases lt_trichotomy i t with h | rfl | h
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr rfl)
            · exact Or.inr h
          have hd1 : Disjoint (Finset.univ.filter fun i : Fin m => i < t) {t} := by
            rw [Finset.disjoint_singleton_right, Finset.mem_filter]; simp
          have hd2 : Disjoint ((Finset.univ.filter fun i : Fin m => i < t) ∪ {t})
              (Finset.univ.filter fun i : Fin m => t < i) := by
            rw [Finset.disjoint_left]; intro i hi1 hi2
            have hgt := (Finset.mem_filter.mp hi2).2
            rcases Finset.mem_union.mp hi1 with h1a | h1b
            · exact not_lt.mpr (Finset.mem_filter.mp h1a).2.le hgt
            · rw [Finset.mem_singleton.mp h1b] at hgt; exact lt_irrefl _ hgt
          conv_lhs => rw [hu]
          rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
        omega
      have hc_deg : boxDeg c =
          (∑ i ∈ Finset.univ.filter (fun i : Fin m => i < t), (w i).val) + (w t).val + 1 := by
        unfold boxDeg
        have hu : (Finset.univ : Finset (Fin m)) =
            (Finset.univ.filter fun i : Fin m => i < t) ∪ {t} ∪
            (Finset.univ.filter fun i : Fin m => t < i) := by
          ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
            Finset.mem_singleton, true_and, true_iff]
          rcases lt_trichotomy i t with h | rfl | h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr h
        have hd1 : Disjoint (Finset.univ.filter fun i : Fin m => i < t) {t} := by
          rw [Finset.disjoint_singleton_right, Finset.mem_filter]; simp
        have hd2 : Disjoint ((Finset.univ.filter fun i : Fin m => i < t) ∪ {t})
            (Finset.univ.filter fun i : Fin m => t < i) := by
          rw [Finset.disjoint_left]; intro i hi1 hi2
          have hgt := (Finset.mem_filter.mp hi2).2
          rcases Finset.mem_union.mp hi1 with h1a | h1b
          · exact not_lt.mpr (Finset.mem_filter.mp h1a).2.le hgt
          · rw [Finset.mem_singleton.mp h1b] at hgt; exact lt_irrefl _ hgt
        conv_lhs => rw [hu]
        rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
        have s1 : ∑ i ∈ Finset.univ.filter (fun i : Fin m => i < t), (c i).val =
            ∑ i ∈ Finset.univ.filter (fun i : Fin m => i < t), (w i).val :=
          Finset.sum_congr rfl fun i hi => by simp [c, (Finset.mem_filter.mp hi).2]
        have s2 : (c t).val = (w t).val + 1 := by simp [c]
        have s3 : ∑ i ∈ Finset.univ.filter (fun i : Fin m => t < i), (c i).val = 0 :=
          Finset.sum_eq_zero fun i hi => by
            have hgt := (Finset.mem_filter.mp hi).2
            simp [c, not_lt.mpr hgt.le, ne_of_gt hgt]
        rw [s1, s2, s3, add_zero, add_assoc]
      have hw_deg : boxDeg w ≤ d := (Finset.mem_filter.mp hw_mem).2
      by_cases hcd : boxDeg c ≤ d
      · exact ⟨c, topBoxLe_downward hw_top (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcd⟩) hc_gt_w, hc_le_b⟩
      · -- boxDeg c = d + 1 forces ∑_{i > t} w_i = 0, so w ≤_coord c ≤_coord b!
        have hw_tail0 : ∀ i : Fin m, t < i → (w i).val = 0 := by
          intro i hi
          have hsum0 : ∑ j ∈ Finset.univ.filter (fun j : Fin m => t < j), (w j).val = 0 := by omega
          exact (Finset.sum_eq_zero_iff.mp hsum0) i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
        refine ⟨w, hw_top, fun i => ?_⟩
        rcases lt_trichotomy i t with h1 | rfl | h2
        · rw [hpre i h1]
        · exact le_of_lt hlt
        · rw [hw_tail0 i h2]; exact Nat.zero_le _

/-- Hypersurface / unrestricted upper bound (`k + 1 = m`, Heijnen–Pellikaan 1998 / Beelen–Datta 2018). -/
private theorem upper_bound_hypersurface (K : Type) [Field K] [Fintype K] (d m k r : ℕ)
    (hd : 2 ≤ d) (hkm : k + 1 = m) (hkr : m - k ≤ r) (hr : r ≤ Nat.choose (m + d) d)
    (hq : d + 1 ≤ Fintype.card K) (f : Fin r → MvPolynomial (Fin m) K)
    (hf : IsAdmissible d k f) :
    rationalPointCount f ≤ predictedMaximum d m k r (Fintype.card K) := by
  classical
  set q := Fintype.card K
  have hq_pos : 0 < q := Fintype.card_pos
  have hdq : d < q := by omega
  have hm_pos : 0 < m := by omega
  have hmk1 : m - k = 1 := by omega
  -- Order-preserving bijection between omegaSet m d and boxLe m q d
  let emb : Exponents m d → Box m q := fun a i => ⟨(a i).val, lt_of_lt_of_le (a i).isLt hq⟩
  have hemb_inj : Function.Injective emb := fun a b h => by
    funext i; exact Fin.ext (congrArg (fun g : Box m q => (g i).val) h)
  have hemb_lex : ∀ a b : Exponents m d, boxLexGt (emb a) (emb b) ↔ lexGreater a b := by
    intro a b
    constructor <;> rintro ⟨j, hpre, hlt⟩ <;> refine ⟨j, fun i hi => ?_, hlt⟩
    · exact Fin.ext (congrArg (Fin.val : Fin q → ℕ) (hpre i hi))
    · exact Fin.ext (congrArg (Fin.val : Fin (d + 1) → ℕ) (hpre i hi))
  have hboxLe_eq : boxLe m q d = (omegaSet m d).image emb := by
    ext b
    simp only [boxLe, omegaSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hb
      have hbi : ∀ i : Fin m, (b i).val < d + 1 := fun i => by
        have hle : (b i).val ≤ boxDeg b :=
          Finset.single_le_sum (f := fun j : Fin m => (b j).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      let a : Exponents m d := fun i => ⟨(b i).val, hbi i⟩
      refine ⟨a, hb, ?_⟩
      funext i; exact Fin.ext rfl
    · rintro ⟨a, ha, rfl⟩; exact ha
  have hboxLe_card : (boxLe m q d).card = Nat.choose (m + d) d := by
    rw [hboxLe_eq, Finset.card_image_of_injective _ hemb_inj, card_omegaSet]
  obtain ⟨S, hS_card, hS_deg, hfoot⟩ := footprint_upper_bound hq f hf.1 hf.2.1
  have hS_sub : S ⊆ boxLe m q d := fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ a, hS_deg a ha⟩
  have hr1 : 1 ≤ r := by omega
  have hr2 : r ≤ (boxLe m q d).card := by rw [hboxLe_card]; exact hr
  have hshadow_le := card_upperShadow_topBoxLe_le hq_pos hr2 S hS_sub hS_card
  obtain ⟨w, ⟨hw_mem, hw_rank⟩, -⟩ :=
    existsUnique_rank_of_strictTotalOrder (boxLexGt (m := m) (q := q))
      boxLexGt_irrefl boxLexGt_trans boxLexGt_trichotomy (boxLe m q d) hr1 hr2
  have hsh_eq := upperShadow_topBoxLe_eq hdq hr1 hr2 hw_mem hw_rank
  have hcount_le_radix : rationalPointCount f ≤ boxRadix w := by
    have hcard_sh : (upperShadow (topBoxLe m q d r)).card = q ^ m - boxRadix w := by
      rw [hsh_eq, card_box_ge_eq_sub_radix hq_pos w]
    have hrad_lt := boxRadix_lt hq_pos w
    change rationalPointCount f ≤ q ^ m - (upperShadow S).card at hfoot
    omega
  -- Show boxRadix w = predictedMaximum d m k r q!
  suffices hpred : boxRadix w = predictedMaximum d m k r q by
    exact hcount_le_radix.trans_eq hpred
  -- Pull w back to α ∈ omegaSet m d
  have hw_img : w ∈ (omegaSet m d).image emb := hboxLe_eq ▸ hw_mem
  rcases Finset.mem_image.mp hw_img with ⟨α, hα_om, rfl⟩
  let top0 : Exponents m d := pureExp (d := d) ⟨0, hm_pos⟩
  have htop0_max : ∀ b ∈ omegaSet m d, b ≠ top0 → lexGreater top0 b := by
    intro b hb hne
    have hsum : (∑ i : Fin m, (b i).val) ≤ d := (Finset.mem_filter.mp hb).2
    have hb0_lt : (b ⟨0, hm_pos⟩).val < d := by
      by_contra hge; push Not at hge
      have hb0_eq : (b ⟨0, hm_pos⟩).val = d := by have := (b ⟨0, hm_pos⟩).isLt; omega
      apply hne; funext i; apply Fin.ext
      by_cases hi : i = ⟨0, hm_pos⟩
      · subst hi; simp [top0, pureExp, hb0_eq]
      · simp only [top0, pureExp, hi, ↓reduceIte, Fin.val_zero]
        have hpair : (b i).val + (b ⟨0, hm_pos⟩).val ≤ ∑ t : Fin m, (b t).val := by
          rw [← Finset.sum_pair (f := fun t : Fin m => (b t).val) hi]
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        omega
    refine ⟨⟨0, hm_pos⟩, fun i hi => False.elim (Nat.not_lt_zero i.val hi), ?_⟩
    change (b ⟨0, hm_pos⟩).val < (top0 ⟨0, hm_pos⟩).val
    simp [top0, pureExp, hb0_lt]
  by_cases hr_one : r = 1
  · -- r = 1: α = top0 = (d, 0, ..., 0), boxRadix (emb top0) = d * q ^ k = predictedMaximum d m k 1 q
    have hα_top0 : α = top0 := by
      by_contra hne
      have hgt : boxLexGt (emb top0) (emb α) := (hemb_lex _ _).mpr (htop0_max α hα_om hne)
      have htop_mem : emb top0 ∈ boxLe m q d := by
        rw [hboxLe_eq]; exact Finset.mem_image.mpr ⟨top0, pureExp_mem_omegaSet _, rfl⟩
      have hpos : 0 < ((boxLe m q d).filter fun b => boxLexGt b (emb α)).card :=
        Finset.card_pos.mpr ⟨emb top0, Finset.mem_filter.mpr ⟨htop_mem, hgt⟩⟩
      omega
    subst hα_top0
    unfold predictedMaximum
    rw [if_pos (by omega : r = m - k), hmk1, pow_one]
    unfold boxRadix
    rw [Finset.sum_eq_single ⟨0, hm_pos⟩]
    · simp only [emb, top0, pureExp, ↓reduceIte]
      have : m - (0 + 1) = k := by omega
      rw [this]
    · intro i _ hi; simp [emb, top0, pureExp, hi]
    · simp
  · -- r > 1: α ∈ exponentBox m d k with rank r - 1 in exponentBox m d k
    have hkr_lt : m - k < r := by omega
    have hα_ne_top0 : α ≠ top0 := by
      intro heq; subst heq
      have hzero : ((boxLe m q d).filter fun b => boxLexGt b (emb top0)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro b hb hgt
        rw [hboxLe_eq] at hb
        rcases Finset.mem_image.mp hb with ⟨c, hc_om, rfl⟩
        have hgt' : lexGreater c top0 := (hemb_lex _ _).mp hgt
        by_cases hct : c = top0
        · exact lexGreater_irrefl top0 (hct ▸ hgt')
        · exact lexGreater_asymm (htop0_max c hc_om hct) hgt'
      omega
    have hpure_eq : pureExpSet m d k = {top0} := by
      ext a
      simp only [pureExpSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, hmk1]
      constructor
      · rintro ⟨j, hj, rfl⟩
        have hj0 : j = ⟨0, hm_pos⟩ := Fin.ext (by dsimp only; omega)
        subst hj0; rfl
      · rintro rfl; exact ⟨⟨0, hm_pos⟩, by dsimp only; omega, rfl⟩
    have hα_box : α ∈ exponentBox m d k := by
      rw [exponentBox_eq_sdiff (by omega : 0 < d), hpure_eq]
      exact Finset.mem_sdiff.mpr ⟨hα_om, Finset.notMem_singleton.mpr hα_ne_top0⟩
    have hrank_box : ((exponentBox m d k).filter fun b => lexGreater b α).card + 1 = r - (m - k) := by
      have hfilt_emb : ((boxLe m q d).filter fun b => boxLexGt b (emb α)).card =
          ((omegaSet m d).filter fun b => lexGreater b α).card := by
        rw [hboxLe_eq]
        refine Finset.card_bij (fun b hb => Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp hb).1)) ?_ ?_ ?_
        · intro b hb
          have hspec := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hb).1)
          have hgt := (Finset.mem_filter.mp hb).2
          rw [← hspec.2, hemb_lex] at hgt
          exact Finset.mem_filter.mpr ⟨hspec.1, hgt⟩
        · intro b₁ hb₁ b₂ hb₂ heq
          have h1 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hb₁).1)).2
          have h2 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hb₂).1)).2
          rw [← h1, ← h2, heq]
        · intro c hc
          have hcm := (Finset.mem_filter.mp hc).1
          have hgt := (Finset.mem_filter.mp hc).2
          have him : emb c ∈ (omegaSet m d).image emb := Finset.mem_image.mpr ⟨c, hcm, rfl⟩
          refine ⟨emb c, Finset.mem_filter.mpr ⟨him, (hemb_lex _ _).mpr hgt⟩, ?_⟩
          exact hemb_inj (Classical.choose_spec (Finset.mem_image.mp him)).2
      have hfilt_split : ((omegaSet m d).filter fun b => lexGreater b α) =
          insert top0 ((exponentBox m d k).filter fun b => lexGreater b α) := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_insert, exponentBox_eq_sdiff (by omega : 0 < d),
          hpure_eq, Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · rintro ⟨hb, hgt⟩
          by_cases hbt : b = top0
          · exact Or.inl hbt
          · exact Or.inr ⟨⟨hb, hbt⟩, hgt⟩
        · rintro (rfl | ⟨⟨hb, -⟩, hgt⟩)
          · exact ⟨pureExp_mem_omegaSet _, htop0_max α hα_om hα_ne_top0⟩
          · exact ⟨hb, hgt⟩
      have hnot_top0 : top0 ∉ ((exponentBox m d k).filter fun b => lexGreater b α) := by
        simp [exponentBox_eq_sdiff (by omega : 0 < d), hpure_eq]
      rw [hfilt_emb, hfilt_split, Finset.card_insert_of_notMem hnot_top0] at hw_rank
      omega
    obtain ⟨α', hα'_box, hα'_rank, hpred_eq⟩ :=
      predictedMaximum_eq_of_gt (q := q) (by omega : 0 < d) (by omega) hkr_lt hr
    have hαeq : α = α' :=
      (existsUnique_rank_of_strictTotalOrder (lexGreater (m := m) (d := d))
        lexGreater_irrefl lexGreater_trans lexGreater_trichotomy (exponentBox m d k)
        (by omega : 1 ≤ r - (m - k)) (by rw [card_exponentBox (by omega) (by omega)]; omega)).unique
        ⟨hα_box, hrank_box⟩ ⟨hα'_box, hα'_rank⟩
    rw [hpred_eq, ← hαeq]
    unfold boxRadix mixedRadixValue
    refine Finset.sum_congr rfl fun j _ => ?_
    have hfalse : ¬ (j.val + 1 < m - k) := by omega
    simp [emb, hfalse]


/-! ## Section 5: Complete-Intersection Affine Upper Bound (`r = m - k`, Lachaud–Rolland) -/

/-! ### Section 5A: Homogenization, Homogeneous Ideals, and Homogeneous Prime Chains -/

private noncomputable def degLeSubmodule (K : Type) [Field K] (m t : ℕ) :
    Submodule K (MvPolynomial (Fin m) K) :=
  Submodule.span K (Set.range fun a : omegaSet m t =>
    MvPolynomial.monomial (expToFinsupp a.1) (1 : K))

private theorem mem_degLeSubmodule_iff {K : Type} [Field K] {m t : ℕ}
    (p : MvPolynomial (Fin m) K) :
    p ∈ degLeSubmodule K m t ↔ p.totalDegree ≤ t := by
  classical
  constructor
  · intro hp
    refine Submodule.span_induction (p := fun q _ => q.totalDegree ≤ t) ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨a, rfl⟩
      rw [MvPolynomial.totalDegree]
      apply Finset.sup_le
      intro e he
      have hne : (MvPolynomial.monomial (expToFinsupp a.1) (1 : K)).coeff e ≠ 0 :=
        MvPolynomial.mem_support_iff.mp he
      rw [MvPolynomial.coeff_monomial] at hne
      have heq : expToFinsupp a.1 = e := by
        by_contra h; exact hne (if_neg h)
      subst heq
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact (Finset.mem_filter.mp a.2).2
    · simp
    · intro x y _ _ hx hy
      exact (MvPolynomial.totalDegree_add x y).trans (max_le hx hy)
    · intro c x _ hx
      rw [MvPolynomial.smul_eq_C_mul]
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [hx])
  · intro hdeg
    rw [p.as_sum]
    refine Submodule.sum_mem _ fun e he => ?_
    have hsum : ∑ i : Fin m, e i ≤ t := by
      have hle := MvPolynomial.le_totalDegree he
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hle
      exact hle.trans hdeg
    have hlt : ∀ i : Fin m, e i < t + 1 := fun i => by
      have h1 : e i ≤ ∑ j : Fin m, e j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    let a : Exponents m t := fun i => ⟨e i, hlt i⟩
    have ha_mem : a ∈ omegaSet m t := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hsum⟩
    have ha_eq : expToFinsupp a = e := by
      ext i; exact expToFinsupp_apply a i
    rw [show MvPolynomial.monomial e (p.coeff e) =
        p.coeff e • MvPolynomial.monomial (expToFinsupp a) (1 : K) by
          rw [ha_eq, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a, ha_mem⟩, rfl⟩)

private theorem finrank_degLeSubmodule (K : Type) [Field K] (m t : ℕ) :
    Module.finrank K (degLeSubmodule K m t) = Nat.choose (m + t) t := by
  classical
  have hli : LinearIndependent K (fun a : omegaSet m t =>
      MvPolynomial.monomial (expToFinsupp a.1) (1 : K)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    have hcoeff := congrArg (MvPolynomial.coeff (expToFinsupp a.1)) hc
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero] at hcoeff
    rw [Finset.sum_eq_single a] at hcoeff
    · simpa using hcoeff
    · intro b _ hba
      have hne : expToFinsupp b.1 ≠ expToFinsupp a.1 := fun heq => by
        apply hba; apply Subtype.ext; funext i
        exact Fin.ext (congrArg (fun f : Fin m →₀ ℕ => f i) heq)
      simp [hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ a))
  rw [degLeSubmodule, finrank_span_eq_card hli, Fintype.card_coe, card_omegaSet]

private theorem degLeSubmodule_finite (K : Type) [Field K] (m t : ℕ) :
    Module.Finite K (degLeSubmodule K m t) :=
  Module.finite_of_finrank_pos (by
    rw [finrank_degLeSubmodule]; exact Nat.choose_pos (Nat.le_add_left t m))

private noncomputable def dropZeroExp {m : ℕ} (e : Fin (m + 1) →₀ ℕ) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => e i.succ

private theorem dropZeroExp_apply {m : ℕ} (e : Fin (m + 1) →₀ ℕ) (i : Fin m) :
    dropZeroExp e i = e i.succ := rfl

private theorem degree_eq_zero_add_dropZeroExp {m : ℕ} (e : Fin (m + 1) →₀ ℕ) :
    e.degree = e 0 + (dropZeroExp e).degree := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fin.sum_univ_succ]
  rfl

private noncomputable def liftExp {m : ℕ} (t : ℕ) (e : Fin m →₀ ℕ) : Fin (m + 1) →₀ ℕ :=
  Finsupp.single 0 (t - e.degree) + e.mapDomain Fin.succ

private theorem liftExp_zero {m : ℕ} (t : ℕ) (e : Fin m →₀ ℕ) :
    liftExp t e 0 = t - e.degree := by
  simp only [liftExp, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
  have h0 : (e.mapDomain Fin.succ) 0 = 0 := by
    rw [Finsupp.mapDomain_of_notMem_range]
    rintro ⟨i, hi⟩
    exact Fin.succ_ne_zero i hi
  rw [h0, add_zero]

private theorem liftExp_succ {m : ℕ} (t : ℕ) (e : Fin m →₀ ℕ) (i : Fin m) :
    liftExp t e i.succ = e i := by
  simp only [liftExp, Finsupp.coe_add, Pi.add_apply]
  rw [Finsupp.single_apply, if_neg (Fin.succ_ne_zero i).symm, zero_add]
  exact Finsupp.mapDomain_apply (Fin.succ_injective m) e i

private theorem dropZeroExp_liftExp {m : ℕ} (t : ℕ) (e : Fin m →₀ ℕ) :
    dropZeroExp (liftExp t e) = e := by
  ext i
  rw [dropZeroExp_apply, liftExp_succ]

private theorem liftExp_degree {m : ℕ} {t : ℕ} {e : Fin m →₀ ℕ} (he : e.degree ≤ t) :
    (liftExp t e).degree = t := by
  rw [degree_eq_zero_add_dropZeroExp, liftExp_zero, dropZeroExp_liftExp]
  omega

private theorem liftExp_dropZeroExp {m : ℕ} {t : ℕ} {u : Fin (m + 1) →₀ ℕ}
    (hu : u.degree = t) : liftExp t (dropZeroExp u) = u := by
  ext j
  refine Fin.cases ?_ ?_ j
  · rw [liftExp_zero]
    have hdeg := degree_eq_zero_add_dropZeroExp u
    omega
  · intro i
    rw [liftExp_succ, dropZeroExp_apply]

private noncomputable def dehom (K : Type) [Field K] {m : ℕ} :
    MvPolynomial (Fin (m + 1)) K →ₐ[K] MvPolynomial (Fin m) K :=
  MvPolynomial.aeval (Fin.cases (1 : MvPolynomial (Fin m) K) MvPolynomial.X)

private theorem dehom_X_zero (K : Type) [Field K] {m : ℕ} :
    dehom K (X 0 : MvPolynomial (Fin (m + 1)) K) = 1 := by
  simp [dehom]

private theorem dehom_X_succ (K : Type) [Field K] {m : ℕ} (i : Fin m) :
    dehom K (X i.succ : MvPolynomial (Fin (m + 1)) K) = X i := by
  simp [dehom]

private theorem dehom_monomial (K : Type) [Field K] {m : ℕ}
    (e : Fin (m + 1) →₀ ℕ) (c : K) :
    dehom K (MvPolynomial.monomial e c) = MvPolynomial.monomial (dropZeroExp e) c := by
  rw [dehom, MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_succ]
  simp [dropZeroExp_apply]

private noncomputable def homog {K : Type} [Field K] {m : ℕ}
    (t : ℕ) (f : MvPolynomial (Fin m) K) : MvPolynomial (Fin (m + 1)) K :=
  ∑ e ∈ f.support, MvPolynomial.monomial (liftExp t e) (f.coeff e)

private theorem homog_isHomogeneous {K : Type} [Field K] {m : ℕ} {t : ℕ}
    {f : MvPolynomial (Fin m) K} (hf : f.totalDegree ≤ t) :
    (homog t f).IsHomogeneous t := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he => ?_
  have hdeg : e.degree ≤ t := by
    rw [Finsupp.degree_apply]
    exact (MvPolynomial.le_totalDegree he).trans hf
  exact MvPolynomial.isHomogeneous_monomial (f.coeff e) (liftExp_degree hdeg)

private theorem dehom_homog {K : Type} [Field K] {m : ℕ} {t : ℕ}
    {f : MvPolynomial (Fin m) K} :
    dehom K (homog t f) = f := by
  rw [homog, map_sum]
  conv_rhs => rw [f.as_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [dehom_monomial, dropZeroExp_liftExp]

private theorem totalDegree_dehom_le {K : Type} [Field K] {m t : ℕ}
    {F : MvPolynomial (Fin (m + 1)) K} (hF : F.IsHomogeneous t) :
    (dehom K F).totalDegree ≤ t := by
  rw [F.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun u hu => ?_)
  rw [dehom_monomial]
  have hudeg : u.degree = t := by
    have := hF.degree_eq_sum_deg_support hu
    rw [Finsupp.degree_apply]; exact this.symm
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro e he
  have hne : (MvPolynomial.monomial (dropZeroExp u) (F.coeff u)).coeff e ≠ 0 :=
    MvPolynomial.mem_support_iff.mp he
  rw [MvPolynomial.coeff_monomial] at hne
  have heq : dropZeroExp u = e := by by_contra h; exact hne (if_neg h)
  subst heq
  have hle : (dropZeroExp u).degree ≤ u.degree := by
    rw [degree_eq_zero_add_dropZeroExp]; omega
  change (dropZeroExp u).degree ≤ t
  omega

private theorem homog_dehom {K : Type} [Field K] {m t : ℕ}
    {F : MvPolynomial (Fin (m + 1)) K} (hF : F.IsHomogeneous t) :
    homog t (dehom K F) = F := by
  classical
  have hcoeff : ∀ e : Fin m →₀ ℕ,
      (dehom K F).coeff e = if e.degree ≤ t then F.coeff (liftExp t e) else 0 := by
    intro e
    conv_lhs => rw [F.as_sum, map_sum]
    rw [MvPolynomial.coeff_sum]
    simp_rw [dehom_monomial, MvPolynomial.coeff_monomial]
    split_ifs with he
    · by_cases hmem : liftExp t e ∈ F.support
      · rw [Finset.sum_eq_single (liftExp t e)]
        · simp [dropZeroExp_liftExp]
        · intro u hu hne
          have hudeg : u.degree = t := by
            have := hF.degree_eq_sum_deg_support hu
            rw [Finsupp.degree_apply]; exact this.symm
          have hne' : dropZeroExp u ≠ e := fun h => hne (by rw [← h, liftExp_dropZeroExp hudeg])
          simp [hne']
        · intro hnot; exact False.elim (hnot hmem)
      · rw [MvPolynomial.notMem_support_iff.mp hmem]
        refine Finset.sum_eq_zero fun u hu => ?_
        have hudeg : u.degree = t := by
          have := hF.degree_eq_sum_deg_support hu
          rw [Finsupp.degree_apply]; exact this.symm
        have hne' : dropZeroExp u ≠ e := fun h => hmem (by rw [← h, liftExp_dropZeroExp hudeg]; exact hu)
        simp [hne']
    · refine Finset.sum_eq_zero fun u hu => ?_
      have hudeg : u.degree = t := by
        have := hF.degree_eq_sum_deg_support hu
        rw [Finsupp.degree_apply]; exact this.symm
      have hne' : dropZeroExp u ≠ e := fun h => he (by
        rw [← h]; have := degree_eq_zero_add_dropZeroExp u; omega)
      simp [hne']
  ext u
  rw [homog, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hudeg : u.degree = t
  · have hde_le : (dropZeroExp u).degree ≤ t := by
      have := degree_eq_zero_add_dropZeroExp u; omega
    by_cases hmem : dropZeroExp u ∈ (dehom K F).support
    · rw [Finset.sum_eq_single (dropZeroExp u)]
      · rw [if_pos (liftExp_dropZeroExp hudeg), hcoeff, if_pos hde_le, liftExp_dropZeroExp hudeg]
      · intro e _ hne
        have hne' : liftExp t e ≠ u := fun h => hne (by rw [← h, dropZeroExp_liftExp])
        simp [hne']
      · intro hnot; exact False.elim (hnot hmem)
    · have h0 : (dehom K F).coeff (dropZeroExp u) = 0 := MvPolynomial.notMem_support_iff.mp hmem
      rw [hcoeff, if_pos hde_le, liftExp_dropZeroExp hudeg] at h0
      rw [h0]
      refine Finset.sum_eq_zero fun e he => ?_
      have hne' : liftExp t e ≠ u := fun h => hmem (by rw [← h, dropZeroExp_liftExp]; exact he)
      simp [hne']
  · rw [hF.coeff_eq_zero (by rw [Finsupp.degree_apply] at hudeg; exact hudeg)]
    refine Finset.sum_eq_zero fun e he => ?_
    have he_le : e.degree ≤ t := by
      rw [Finsupp.degree_apply]
      exact (MvPolynomial.le_totalDegree he).trans (totalDegree_dehom_le hF)
    have hne' : liftExp t e ≠ u := fun h => hudeg (by rw [← h]; exact liftExp_degree he_le)
    simp [hne']

private theorem homog_mul {K : Type} [Field K] {m a b : ℕ}
    {f g : MvPolynomial (Fin m) K} (hf : f.totalDegree ≤ a) (hg : g.totalDegree ≤ b) :
    homog (a + b) (f * g) = homog a f * homog b g := by
  have hhom : (homog a f * homog b g).IsHomogeneous (a + b) :=
    (homog_isHomogeneous hf).mul (homog_isHomogeneous hg)
  rw [← homog_dehom hhom, map_mul, dehom_homog, dehom_homog]

private theorem homog_X0_mul {K : Type} [Field K] {m t : ℕ}
    {f : MvPolynomial (Fin m) K} (hf : f.totalDegree ≤ t) :
    homog (t + 1) f = X 0 * homog t f := by
  have hhom : (X 0 * homog t f).IsHomogeneous (t + 1) := by
    rw [add_comm t 1]
    exact (MvPolynomial.isHomogeneous_X K (0 : Fin (m + 1))).mul (homog_isHomogeneous hf)
  rw [← homog_dehom hhom, map_mul, dehom_X_zero, one_mul, dehom_homog]

private theorem homog_X0_pow_mul {K : Type} [Field K] {m s t : ℕ}
    {f : MvPolynomial (Fin m) K} (hf : f.totalDegree ≤ t) :
    homog (t + s) f = (X 0 : MvPolynomial (Fin (m + 1)) K) ^ s * homog t f := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [← Nat.add_assoc, homog_X0_mul (hf.trans (Nat.le_add_right t s)), ih, pow_succ', mul_assoc]

private theorem homog_add {K : Type} [Field K] {m t : ℕ}
    {f g : MvPolynomial (Fin m) K} (hf : f.totalDegree ≤ t) (hg : g.totalDegree ≤ t) :
    homog t (f + g) = homog t f + homog t g := by
  have hhom : (homog t f + homog t g).IsHomogeneous t :=
    (homog_isHomogeneous hf).add (homog_isHomogeneous hg)
  rw [← homog_dehom hhom, map_add, dehom_homog, dehom_homog]

private theorem homog_smul {K : Type} [Field K] {m t : ℕ} (c : K)
    {f : MvPolynomial (Fin m) K} (hf : f.totalDegree ≤ t) :
    homog t (c • f) = c • homog t f := by
  have hhom : (c • homog t f).IsHomogeneous t := by
    rw [MvPolynomial.smul_eq_C_mul]
    exact (homog_isHomogeneous hf).C_mul c
  rw [← homog_dehom hhom, map_smul, dehom_homog]

private theorem homog_zero {K : Type} [Field K] {m t : ℕ} :
    homog t (0 : MvPolynomial (Fin m) K) = 0 := by
  simp [homog]

private noncomputable def homogEquiv (K : Type) [Field K] (m t : ℕ) :
    degLeSubmodule K m t ≃ₗ[K] MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K t where
  toFun p := ⟨homog t p.1, homog_isHomogeneous ((mem_degLeSubmodule_iff p.1).mp p.2)⟩
  map_add' p q := Subtype.ext (homog_add ((mem_degLeSubmodule_iff p.1).mp p.2)
    ((mem_degLeSubmodule_iff q.1).mp q.2))
  map_smul' c p := Subtype.ext (homog_smul c ((mem_degLeSubmodule_iff p.1).mp p.2))
  invFun F := ⟨dehom K F.1, (mem_degLeSubmodule_iff _).mpr (totalDegree_dehom_le F.2)⟩
  left_inv p := Subtype.ext dehom_homog
  right_inv F := Subtype.ext (homog_dehom F.2)

private theorem finrank_homSub_succ (K : Type) [Field K] (m t : ℕ) :
    Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K t) =
      Nat.choose (m + t) t := by
  rw [← (homogEquiv K m t).finrank_eq, finrank_degLeSubmodule]

private theorem homogeneousComponent_mul {K : Type} [Field K] {n : ℕ}
    (t : ℕ) (p q : MvPolynomial (Fin n) K) :
    homogeneousComponent t (p * q) =
      ∑ i ∈ Finset.range (t + 1), homogeneousComponent i p * homogeneousComponent (t - i) q := by
  classical
  ext d
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_homogeneousComponent]
  rw [Finset.sum_comm]
  split_ifs with hd
  · refine Finset.sum_congr rfl fun x hx => ?_
    have hadd : x.1.degree + x.2.degree = t := by
      rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hx, hd]
    rw [Finset.sum_eq_single x.1.degree]
    · have h2 : x.2.degree = t - x.1.degree := by omega
      simp [h2]
    · intro i _ hne
      simp [Ne.symm hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  · symm
    refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun i hi => ?_
    have hi_le : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hadd : x.1.degree + x.2.degree = d.degree := by
      rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
    by_cases h1 : x.1.degree = i
    · have h2 : x.2.degree ≠ t - i := by omega
      simp [h2]
    · simp [h1]

private theorem homogeneousComponent_mul_of_isHomogeneous {K : Type} [Field K] {n a : ℕ}
    (t : ℕ) (r : MvPolynomial (Fin n) K) {x : MvPolynomial (Fin n) K} (hx : x.IsHomogeneous a) :
    homogeneousComponent t (r * x) =
      if a ≤ t then homogeneousComponent (t - a) r * x else 0 := by
  rw [homogeneousComponent_mul]
  split_ifs with hat
  · rw [Finset.sum_eq_single (t - a)]
    · have hsub : t - (t - a) = a := by omega
      rw [hsub, MvPolynomial.homogeneousComponent_eq_self hx]
    · intro i hi hne
      have hne' : t - i ≠ a := by
        have := Finset.mem_range.mp hi; omega
      rw [MvPolynomial.homogeneousComponent_of_mem hx, if_neg hne', mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  · refine Finset.sum_eq_zero fun i hi => ?_
    have hne' : t - i ≠ a := by
      have := Finset.mem_range.mp hi; omega
    rw [MvPolynomial.homogeneousComponent_of_mem hx, if_neg hne', mul_zero]

private def IsHomogIdeal {K : Type} [Field K] {n : ℕ}
    (J : Ideal (MvPolynomial (Fin n) K)) : Prop :=
  ∀ p ∈ J, ∀ t : ℕ, homogeneousComponent t p ∈ J

private theorem mem_of_forall_homogeneousComponent_mem {K : Type} [Field K] {n : ℕ}
    {J : Ideal (MvPolynomial (Fin n) K)} {p : MvPolynomial (Fin n) K}
    (h : ∀ t : ℕ, homogeneousComponent t p ∈ J) : p ∈ J := by
  rw [← MvPolynomial.sum_homogeneousComponent p]
  exact J.sum_mem fun t _ => h t

private theorem isHomogIdeal_bot {K : Type} [Field K] {n : ℕ} :
    IsHomogIdeal (⊥ : Ideal (MvPolynomial (Fin n) K)) := by
  intro p hp t
  rw [(Submodule.mem_bot _).mp hp, map_zero]; exact Submodule.zero_mem _

private theorem isHomogIdeal_top {K : Type} [Field K] {n : ℕ} :
    IsHomogIdeal (⊤ : Ideal (MvPolynomial (Fin n) K)) :=
  fun _ _ _ => Submodule.mem_top

private theorem isHomogIdeal_sup {K : Type} [Field K] {n : ℕ}
    {I J : Ideal (MvPolynomial (Fin n) K)} (hI : IsHomogIdeal I) (hJ : IsHomogIdeal J) :
    IsHomogIdeal (I ⊔ J) := by
  intro p hp t
  rcases Submodule.mem_sup.mp hp with ⟨a, ha, b, hb, rfl⟩
  rw [map_add]
  exact Submodule.add_mem_sup (hI a ha t) (hJ b hb t)

private theorem isHomogIdeal_span_singleton {K : Type} [Field K] {n a : ℕ}
    {x : MvPolynomial (Fin n) K} (hx : x.IsHomogeneous a) :
    IsHomogIdeal (Ideal.span {x}) := by
  intro p hp t
  rcases Ideal.mem_span_singleton.mp hp with ⟨r, rfl⟩
  rw [mul_comm, homogeneousComponent_mul_of_isHomogeneous t r hx]
  split_ifs
  · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton x))
  · exact Submodule.zero_mem _

private theorem isHomogIdeal_colon {K : Type} [Field K] {n a : ℕ}
    {I : Ideal (MvPolynomial (Fin n) K)} (hI : IsHomogIdeal I)
    {x : MvPolynomial (Fin n) K} (hx : x.IsHomogeneous a) :
    IsHomogIdeal (I.colon {x}) := by
  intro r hr t
  rw [Submodule.mem_colon_singleton, smul_eq_mul] at hr ⊢
  have h := hI (r * x) hr (t + a)
  rw [homogeneousComponent_mul_of_isHomogeneous (t + a) r hx, if_pos (Nat.le_add_left a t),
    Nat.add_sub_cancel] at h
  exact h

private theorem exists_top_homog_notMem {K : Type} [Field K] {n : ℕ}
    {I : Ideal (MvPolynomial (Fin n) K)} {p : MvPolynomial (Fin n) K} (hp : p ∉ I) :
    ∃ a : ℕ, homogeneousComponent a p ∉ I ∧ ∀ t : ℕ, a < t → homogeneousComponent t p ∈ I := by
  classical
  let S : Finset ℕ := (Finset.range (p.totalDegree + 1)).filter fun t => homogeneousComponent t p ∉ I
  have hS : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
    apply hp
    rw [← MvPolynomial.sum_homogeneousComponent p]
    exact I.sum_mem fun t ht => by
      by_contra hnot; exact hemp ht hnot
  let a := S.max' hS
  refine ⟨a, (Finset.mem_filter.mp (Finset.max'_mem S hS)).2, fun t ht => ?_⟩
  by_cases hle : t < p.totalDegree + 1
  · by_contra hnot
    have hle' : t ≤ a := Finset.le_max' S t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hle, hnot⟩)
    omega
  · rw [MvPolynomial.homogeneousComponent_eq_zero t p (by omega)]
    exact I.zero_mem

private theorem isPrime_of_homog_mul {K : Type} [Field K] {n : ℕ}
    {P : Ideal (MvPolynomial (Fin n) K)} (hP : IsHomogIdeal P) (hne : P ≠ ⊤)
    (hmul : ∀ (a b : ℕ) (x y : MvPolynomial (Fin n) K),
      x.IsHomogeneous a → y.IsHomogeneous b → x * y ∈ P → x ∈ P ∨ y ∈ P) :
    P.IsPrime := by
  refine ⟨hne, fun {r s} hrs => ?_⟩
  by_contra hboth
  push Not at hboth
  obtain ⟨a, ha_not, ha_top⟩ := exists_top_homog_notMem hboth.1
  obtain ⟨b, hb_not, hb_top⟩ := exists_top_homog_notMem hboth.2
  have hsum : homogeneousComponent (a + b) (r * s) ∈ P := hP _ hrs (a + b)
  rw [homogeneousComponent_mul] at hsum
  have hterm : homogeneousComponent a r * homogeneousComponent b s ∈ P := by
    have hrest : ∑ i ∈ (Finset.range (a + b + 1)).erase a,
        homogeneousComponent i r * homogeneousComponent (a + b - i) s ∈ P := by
      refine P.sum_mem fun i hi => ?_
      have hne_a : i ≠ a := (Finset.mem_erase.mp hi).1
      have hlt_ab : i < a + b + 1 := Finset.mem_range.mp (Finset.mem_erase.mp hi).2
      rcases lt_or_gt_of_ne hne_a with hlt | hgt
      · exact P.mul_mem_left _ (hb_top (a + b - i) (by omega))
      · exact P.mul_mem_right _ (ha_top i hgt)
    have hsplit := Finset.sum_erase_add (Finset.range (a + b + 1))
      (fun i => homogeneousComponent i r * homogeneousComponent (a + b - i) s)
      (Finset.mem_range.mpr (by omega : a < a + b + 1))
    rw [Nat.add_sub_cancel_left] at hsplit
    have hdiff : homogeneousComponent a r * homogeneousComponent b s =
        (∑ i ∈ Finset.range (a + b + 1),
          homogeneousComponent i r * homogeneousComponent (a + b - i) s) -
        (∑ i ∈ (Finset.range (a + b + 1)).erase a,
          homogeneousComponent i r * homogeneousComponent (a + b - i) s) := by
      rw [← hsplit, add_sub_cancel_left]
    rw [hdiff]
    exact P.sub_mem hsum hrest
  rcases hmul a b _ _ (MvPolynomial.homogeneousComponent_isHomogeneous a r)
      (MvPolynomial.homogeneousComponent_isHomogeneous b s) hterm with hr | hs
  · exact ha_not hr
  · exact hb_not hs

private noncomputable def idealHomog {K : Type} [Field K] {m : ℕ}
    (I : Ideal (MvPolynomial (Fin m) K)) : Ideal (MvPolynomial (Fin (m + 1)) K) where
  carrier := {F | ∀ t : ℕ, dehom K (homogeneousComponent t F) ∈ I}
  zero_mem' t := by simp [I.zero_mem]
  add_mem' hF hG t := by rw [map_add, map_add]; exact I.add_mem (hF t) (hG t)
  smul_mem' G F hF t := by
    rw [smul_eq_mul, homogeneousComponent_mul, map_sum]
    exact I.sum_mem fun i _ => by rw [map_mul]; exact I.mul_mem_left _ (hF (t - i))

private theorem mem_idealHomog_iff {K : Type} [Field K] {m : ℕ}
    {I : Ideal (MvPolynomial (Fin m) K)} {F : MvPolynomial (Fin (m + 1)) K} :
    F ∈ idealHomog I ↔ ∀ t : ℕ, dehom K (homogeneousComponent t F) ∈ I := Iff.rfl

private theorem idealHomog_isHomog {K : Type} [Field K] {m : ℕ}
    (I : Ideal (MvPolynomial (Fin m) K)) : IsHomogIdeal (idealHomog I) := by
  intro F hF t s
  rw [MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.homogeneousComponent_mem t F)]
  split_ifs with hst
  · subst hst; exact hF s
  · simp [I.zero_mem]

private theorem homog_mem_idealHomog_iff {K : Type} [Field K] {m t : ℕ}
    {I : Ideal (MvPolynomial (Fin m) K)} {f : MvPolynomial (Fin m) K} (hf : f.totalDegree ≤ t) :
    homog t f ∈ idealHomog I ↔ f ∈ I := by
  constructor
  · intro h
    have ht := h t
    rw [MvPolynomial.homogeneousComponent_eq_self (homog_isHomogeneous hf), dehom_homog] at ht
    exact ht
  · intro h s
    rw [MvPolynomial.homogeneousComponent_of_mem (homog_isHomogeneous hf)]
    split_ifs with hst
    · rw [dehom_homog]; exact h
    · simp [I.zero_mem]

private theorem idealHomog_mono {K : Type} [Field K] {m : ℕ}
    {I J : Ideal (MvPolynomial (Fin m) K)} (h : I ≤ J) : idealHomog I ≤ idealHomog J :=
  fun _ hF t => h (hF t)

private theorem idealHomog_injective {K : Type} [Field K] {m : ℕ} :
    Function.Injective (idealHomog (K := K) (m := m)) := by
  intro I J h
  ext f
  rw [← homog_mem_idealHomog_iff (t := f.totalDegree) le_rfl, h,
    homog_mem_idealHomog_iff (t := f.totalDegree) le_rfl]

private theorem idealHomog_bot {K : Type} [Field K] {m : ℕ} :
    idealHomog (⊥ : Ideal (MvPolynomial (Fin m) K)) = ⊥ := by
  ext F
  simp only [Submodule.mem_bot, mem_idealHomog_iff]
  constructor
  · intro h
    rw [← MvPolynomial.sum_homogeneousComponent F]
    refine Finset.sum_eq_zero fun t _ => ?_
    have h0 : dehom K (homogeneousComponent t F) = 0 := h t
    rw [← homog_dehom (MvPolynomial.homogeneousComponent_isHomogeneous t F), h0, homog_zero]
  · rintro rfl t; simp

private theorem X0_notMem_idealHomog {K : Type} [Field K] {m : ℕ}
    {I : Ideal (MvPolynomial (Fin m) K)} (hI : I ≠ ⊤) :
    (X 0 : MvPolynomial (Fin (m + 1)) K) ∉ idealHomog I := by
  intro h
  have h1 := h 1
  rw [MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_X K 0),
    dehom_X_zero] at h1
  exact hI (Ideal.eq_top_of_isUnit_mem I h1 isUnit_one)

private theorem idealHomog_isPrime {K : Type} [Field K] {m : ℕ}
    {p : Ideal (MvPolynomial (Fin m) K)} (hp : p.IsPrime) : (idealHomog p).IsPrime := by
  apply isPrime_of_homog_mul (idealHomog_isHomog p)
  · intro htop
    have h1 : (1 : MvPolynomial (Fin (m + 1)) K) ∈ idealHomog p := htop ▸ Submodule.mem_top
    have h0 := h1 0
    rw [MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_one _ _),
      map_one] at h0
    exact hp.ne_top (Ideal.eq_top_of_isUnit_mem p h0 isUnit_one)
  · intro a b x y hx hy hxy
    have h := hxy (a + b)
    rw [MvPolynomial.homogeneousComponent_eq_self (hx.mul hy), map_mul] at h
    rcases hp.mem_or_mem h with h1 | h2
    · left
      intro t
      rw [MvPolynomial.homogeneousComponent_of_mem hx]
      split_ifs
      · exact h1
      · simp [p.zero_mem]
    · right
      intro t
      rw [MvPolynomial.homogeneousComponent_of_mem hy]
      split_ifs
      · exact h2
      · simp [p.zero_mem]

private theorem idealHomog_mem_minimalPrimes {K : Type} [Field K] {m : ℕ}
    {p q : Ideal (MvPolynomial (Fin m) K)} {f : MvPolynomial (Fin m) K}
    (hq : q ∈ (p ⊔ Ideal.span {f}).minimalPrimes) :
    idealHomog q ∈ (idealHomog p ⊔ Ideal.span {homog f.totalDegree f}).minimalPrimes := by
  have hq_prime : q.IsPrime := hq.isPrime
  have hle_sup : p ⊔ Ideal.span {f} ≤ q := hq.le
  have hpq : p ≤ q := le_sup_left.trans hle_sup
  have hfq : f ∈ q := q.span_singleton_le_iff_mem.mp (le_sup_right.trans hle_sup)
  refine ⟨⟨idealHomog_isPrime hq_prime, sup_le (idealHomog_mono hpq)
      ((idealHomog q).span_singleton_le_iff_mem.mpr ((homog_mem_idealHomog_iff le_rfl).mpr hfq))⟩, ?_⟩
  rintro P ⟨hP_prime, hleP⟩ hPq
  have hX0 : (X 0 : MvPolynomial (Fin (m + 1)) K) ∉ P := fun h =>
    X0_notMem_idealHomog hq_prime.ne_top (hPq h)
  have hhom_iff : ∀ (t : ℕ) (g : MvPolynomial (Fin m) K), g.totalDegree ≤ t →
      (homog t g ∈ P ↔ homog g.totalDegree g ∈ P) := by
    intro t g hg
    have heq : t = g.totalDegree + (t - g.totalDegree) := by omega
    conv_lhs => rw [heq, homog_X0_pow_mul le_rfl]
    constructor
    · intro hmem
      rcases hP_prime.mem_or_mem hmem with hpow | h
      · exact False.elim (hX0 (hP_prime.mem_of_pow_mem _ hpow))
      · exact h
    · intro hmem; exact P.mul_mem_left _ hmem
  let r : Ideal (MvPolynomial (Fin m) K) :=
    { carrier := {g | homog g.totalDegree g ∈ P}
      zero_mem' := by simp [homog_zero, P.zero_mem]
      add_mem' := fun {g₁ g₂} h₁ h₂ => by
        let t := max g₁.totalDegree g₂.totalDegree
        have ht1 : g₁.totalDegree ≤ t := le_max_left _ _
        have ht2 : g₂.totalDegree ≤ t := le_max_right _ _
        have ht12 : (g₁ + g₂).totalDegree ≤ t := (MvPolynomial.totalDegree_add _ _).trans (max_le ht1 ht2)
        change homog (g₁ + g₂).totalDegree (g₁ + g₂) ∈ P
        rw [← hhom_iff t (g₁ + g₂) ht12, homog_add ht1 ht2]
        exact P.add_mem ((hhom_iff t g₁ ht1).mpr h₁) ((hhom_iff t g₂ ht2).mpr h₂)
      smul_mem' := fun c g hg => by
        change homog (c • g).totalDegree (c • g) ∈ P
        rw [smul_eq_mul]
        have hdeg : (c * g).totalDegree ≤ c.totalDegree + g.totalDegree :=
          MvPolynomial.totalDegree_mul c g
        rw [← hhom_iff (c.totalDegree + g.totalDegree) (c * g) hdeg, homog_mul le_rfl le_rfl]
        exact P.mul_mem_left _ hg }
  have hr_prime : r.IsPrime := by
    refine ⟨?_, fun {g₁ g₂} h12 => ?_⟩
    · intro htop
      have h1 : (1 : MvPolynomial (Fin m) K) ∈ r := htop ▸ Submodule.mem_top
      have h1' : (1 : MvPolynomial (Fin (m + 1)) K) ∈ P := by
        have hdeg0 : (1 : MvPolynomial (Fin m) K).totalDegree = 0 := MvPolynomial.totalDegree_one
        have heq : homog 0 (1 : MvPolynomial (Fin m) K) = 1 := by
          have := homog_dehom (F := (1 : MvPolynomial (Fin (m + 1)) K)) (MvPolynomial.isHomogeneous_one _ _)
          rwa [map_one] at this
        change homog (1 : MvPolynomial (Fin m) K).totalDegree 1 ∈ P at h1
        rwa [hdeg0, heq] at h1
      exact hP_prime.ne_top (Ideal.eq_top_of_isUnit_mem P h1' isUnit_one)
    · have hdeg : (g₁ * g₂).totalDegree ≤ g₁.totalDegree + g₂.totalDegree :=
        MvPolynomial.totalDegree_mul g₁ g₂
      have hprod : homog g₁.totalDegree g₁ * homog g₂.totalDegree g₂ ∈ P := by
        rw [← homog_mul le_rfl le_rfl]
        exact (hhom_iff _ (g₁ * g₂) hdeg).mpr h12
      exact hP_prime.mem_or_mem hprod
  have hsup_r : p ⊔ Ideal.span {f} ≤ r := by
    refine sup_le (fun g hg => ?_) (r.span_singleton_le_iff_mem.mpr ?_)
    · exact (le_sup_left.trans hleP) ((homog_mem_idealHomog_iff le_rfl).mpr hg)
    · exact (le_sup_right.trans hleP) (Ideal.subset_span (Set.mem_singleton _))
  have hrq : r ≤ q := fun g hg =>
    (homog_mem_idealHomog_iff le_rfl).mp (hPq hg)
  have hqr : q ≤ r := hq.2 ⟨hr_prime, hsup_r⟩ hrq
  intro F hF
  rw [← MvPolynomial.sum_homogeneousComponent F]
  refine P.sum_mem fun t _ => ?_
  have hmem_r : dehom K (homogeneousComponent t F) ∈ r := hqr (hF t)
  have hdeg : (dehom K (homogeneousComponent t F)).totalDegree ≤ t :=
    totalDegree_dehom_le (MvPolynomial.homogeneousComponent_isHomogeneous t F)
  have hhom_P : homog t (dehom K (homogeneousComponent t F)) ∈ P := (hhom_iff t _ hdeg).mpr hmem_r
  rwa [homog_dehom (MvPolynomial.homogeneousComponent_isHomogeneous t F)] at hhom_P

private noncomputable def hilbFn (K : Type) [Field K] (n : ℕ)
    (J : Ideal (MvPolynomial (Fin n) K)) (t : ℕ) : ℕ :=
  Module.finrank K ((MvPolynomial.homogeneousSubmodule (Fin n) K t) ⧸
    ((J.restrictScalars K).comap (MvPolynomial.homogeneousSubmodule (Fin n) K t).subtype))

private theorem hilbFn_top (K : Type) [Field K] (n t : ℕ) :
    hilbFn K n ⊤ t = 0 := by
  unfold hilbFn
  haveI : Module.Finite K (MvPolynomial.homogeneousSubmodule (Fin n) K t) :=
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (Fin n) K t)
  have htop : ((⊤ : Ideal (MvPolynomial (Fin n) K)).restrictScalars K).comap
      (MvPolynomial.homogeneousSubmodule (Fin n) K t).subtype = ⊤ := by
    ext x; simp
  rw [htop]
  have h := Submodule.finrank_quotient_add_finrank (⊤ : Submodule K (MvPolynomial.homogeneousSubmodule (Fin n) K t))
  rw [finrank_top] at h
  omega

private theorem hilbFn_bot_succ (K : Type) [Field K] (m t : ℕ) :
    hilbFn K (m + 1) ⊥ t = Nat.choose (m + t) t := by
  unfold hilbFn
  haveI : Module.Finite K (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K t) :=
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (Fin (m + 1)) K t)
  have hbot : ((⊥ : Ideal (MvPolynomial (Fin (m + 1)) K)).restrictScalars K).comap
      (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K t).subtype = ⊥ := by
    ext x; simp
  rw [hbot]
  have h := Submodule.finrank_quotient_add_finrank
    (⊥ : Submodule K (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K t))
  rw [finrank_bot, add_zero, finrank_homSub_succ] at h
  exact h

private theorem hilbFn_eq_add_colon {K : Type} [Field K] {n a : ℕ}
    {I : Ideal (MvPolynomial (Fin n) K)} (hI : IsHomogIdeal I)
    {x : MvPolynomial (Fin n) K} (hx : x.IsHomogeneous a) (t : ℕ) :
    hilbFn K n I t =
      hilbFn K n (I ⊔ Ideal.span {x}) t +
        if a ≤ t then hilbFn K n (I.colon {x}) (t - a) else 0 := by
  set S := MvPolynomial.homogeneousSubmodule (Fin n) K t
  set NI := (I.restrictScalars K).comap S.subtype
  set NI' := ((I ⊔ Ideal.span {x}).restrictScalars K).comap S.subtype
  haveI : Module.Finite K S :=
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (Fin n) K t)
  have hNI_le : NI ≤ NI' := Submodule.comap_mono
    (show I.restrictScalars K ≤ (I ⊔ Ideal.span {x}).restrictScalars K from fun _ h => Ideal.mem_sup_left h)
  by_cases hat : a ≤ t
  · rw [if_pos hat]
    set Sta := MvPolynomial.homogeneousSubmodule (Fin n) K (t - a)
    set NP := ((I.colon {x}).restrictScalars K).comap Sta.subtype
    haveI : Module.Finite K Sta :=
      Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (Fin n) K (t - a))
    have hta_eq : (t - a) + a = t := by omega
    let φ : Sta →ₗ[K] (S ⧸ NI) :=
      { toFun := fun r => NI.mkQ ⟨r.1 * x, by
          have h := r.2.mul hx
          rwa [hta_eq] at h⟩
        map_add' := fun r₁ r₂ => by
          rw [← map_add]; congr 1; apply Subtype.ext; exact add_mul r₁.1 r₂.1 x
        map_smul' := fun c r => by
          rw [RingHom.id_apply, ← map_smul]; congr 1; apply Subtype.ext; exact smul_mul_assoc c r.1 x }
    let ψ : (S ⧸ NI) →ₗ[K] (S ⧸ NI') := NI.liftQ NI'.mkQ (by rw [Submodule.ker_mkQ]; exact hNI_le)
    have hψ_surj : Function.Surjective ψ := by
      intro q
      rcases NI'.mkQ_surjective q with ⟨v, rfl⟩
      exact ⟨NI.mkQ v, rfl⟩
    have hker_φ : LinearMap.ker φ = NP := by
      ext r
      simp only [LinearMap.mem_ker, φ, LinearMap.coe_mk, AddHom.coe_mk, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, NP, NI, Submodule.mem_comap, Submodule.subtype_apply,
        Submodule.restrictScalars_mem, Submodule.mem_colon_singleton, smul_eq_mul]
    have hrange_φ : LinearMap.range φ = LinearMap.ker ψ := by
      ext q
      rcases NI.mkQ_surjective q with ⟨v, rfl⟩
      simp only [LinearMap.mem_range, LinearMap.mem_ker, ψ, Submodule.mkQ_apply,
        Submodule.liftQ_apply, Submodule.Quotient.mk_eq_zero, NI', Submodule.mem_comap,
        Submodule.subtype_apply, Submodule.restrictScalars_mem]
      constructor
      · rintro ⟨r, hr⟩
        have hsub : v - ⟨r.1 * x, by have := r.2.mul hx; rwa [hta_eq] at this⟩ ∈ NI := by
          rw [← Submodule.Quotient.eq]
          simpa [φ, Submodule.mkQ_apply] using hr.symm
        have hmemI : v.1 - r.1 * x ∈ I := hsub
        have hv : v.1 = (v.1 - r.1 * x) + r.1 * x := by ring
        rw [hv]
        exact Submodule.add_mem_sup hmemI (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton x)))
      · intro hv
        rcases Submodule.mem_sup.mp hv with ⟨u, huI, w, hw, hvw⟩
        rcases Ideal.mem_span_singleton.mp hw with ⟨r, rfl⟩
        have hcomp := congrArg (homogeneousComponent t) hvw
        rw [MvPolynomial.homogeneousComponent_eq_self v.2, map_add, mul_comm x r,
          homogeneousComponent_mul_of_isHomogeneous t r hx, if_pos hat] at hcomp
        refine ⟨⟨homogeneousComponent (t - a) r, MvPolynomial.homogeneousComponent_mem (t - a) r⟩, ?_⟩
        dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Submodule.mkQ_apply, Submodule.Quotient.eq]
        change (homogeneousComponent (t - a) r * x) - v.1 ∈ I
        rw [← hcomp]
        have hsub : homogeneousComponent (t - a) r * x -
            (homogeneousComponent t u + homogeneousComponent (t - a) r * x) =
            -(homogeneousComponent t u) := by ring
        rw [hsub]
        exact I.neg_mem (hI u huI t)
    have h1 := LinearMap.finrank_range_add_finrank_ker ψ
    rw [LinearMap.range_eq_top.mpr hψ_surj, finrank_top] at h1
    have h2 : Module.finrank K (LinearMap.ker ψ) = hilbFn K n (I.colon {x}) (t - a) := by
      rw [← hrange_φ, ← φ.quotKerEquivRange.finrank_eq, hker_φ]
      rfl
    change hilbFn K n (I ⊔ Ideal.span {x}) t + Module.finrank K (LinearMap.ker ψ) = hilbFn K n I t at h1
    omega
  · rw [if_neg hat, add_zero]
    have hNI_eq : NI' = NI := by
      refine le_antisymm (fun v hv => ?_) hNI_le
      rcases Submodule.mem_sup.mp hv with ⟨u, huI, w, hw, hvw⟩
      rcases Ideal.mem_span_singleton.mp hw with ⟨r, rfl⟩
      have hcomp := congrArg (homogeneousComponent t) hvw
      rw [Submodule.subtype_apply, MvPolynomial.homogeneousComponent_eq_self v.2, map_add, mul_comm x r,
        homogeneousComponent_mul_of_isHomogeneous t r hx, if_neg hat, add_zero] at hcomp
      change v.1 ∈ I
      rw [← hcomp]
      exact hI u huI t
    unfold hilbFn
    change Module.finrank K (S ⧸ NI) = Module.finrank K (S ⧸ NI')
    rw [hNI_eq]

private theorem exists_homog_prime_chain {K : Type} [Field K] (n : ℕ)
    (J : Ideal (MvPolynomial (Fin n) K)) (hJ : IsHomogIdeal J) :
    ∃ L : List (Ideal (MvPolynomial (Fin n) K) × ℕ),
      (∀ Pa ∈ L, Pa.1.IsPrime ∧ IsHomogIdeal Pa.1 ∧ J ≤ Pa.1) ∧
      (L.map Prod.fst).prod ≤ J ∧
      ∀ t : ℕ, hilbFn K n J t =
        (L.map fun Pa => if Pa.2 ≤ t then hilbFn K n Pa.1 (t - Pa.2) else 0).sum := by
  classical
  have hwf : WellFounded (fun A B : Ideal (MvPolynomial (Fin n) K) => B < A) :=
    (inferInstance : WellFoundedGT (Ideal (MvPolynomial (Fin n) K))).wf
  refine hwf.induction (C := fun I => IsHomogIdeal I →
      ∃ L : List (Ideal (MvPolynomial (Fin n) K) × ℕ),
        (∀ Pa ∈ L, Pa.1.IsPrime ∧ IsHomogIdeal Pa.1 ∧ I ≤ Pa.1) ∧
        (L.map Prod.fst).prod ≤ I ∧
        ∀ t : ℕ, hilbFn K n I t =
          (L.map fun Pa => if Pa.2 ≤ t then hilbFn K n Pa.1 (t - Pa.2) else 0).sum)
    J (fun I ih hI => ?_) hJ
  by_cases htop : I = ⊤
  · subst htop
    refine ⟨[], fun _ h => by simp at h, by simp, fun t => ?_⟩
    simp [hilbFn_top]
  · let C : Set (Ideal (MvPolynomial (Fin n) K)) :=
      {P | ∃ (a : ℕ) (x : MvPolynomial (Fin n) K), x.IsHomogeneous a ∧ x ∉ I ∧ P = I.colon {x}}
    have hCne : C.Nonempty := by
      refine ⟨I.colon {1}, 0, 1, MvPolynomial.isHomogeneous_one _ _, ?_, rfl⟩
      intro h1; exact htop (Ideal.eq_top_of_isUnit_mem I h1 isUnit_one)
    obtain ⟨P, hPC, hPmax⟩ := hwf.has_min C hCne
    rcases hPC with ⟨a, x, hx_hom, hx_not, rfl⟩
    have hP_hom : IsHomogIdeal (I.colon {x}) := isHomogIdeal_colon hI hx_hom
    have hP_ne_top : I.colon {x} ≠ ⊤ := by
      intro ht
      have h1 : (1 : MvPolynomial (Fin n) K) ∈ I.colon {x} := ht ▸ Submodule.mem_top
      rw [Submodule.mem_colon_singleton, smul_eq_mul, one_mul] at h1
      exact hx_not h1
    have hP_prime : (I.colon {x}).IsPrime := by
      refine isPrime_of_homog_mul hP_hom hP_ne_top fun b c y z hy hz hyz => ?_
      by_cases hzP : z ∈ I.colon {x}
      · exact Or.inr hzP
      · left
        have hzx_not : z * x ∉ I := by
          intro h; exact hzP (by rwa [Submodule.mem_colon_singleton, smul_eq_mul])
        have hsub : I.colon {x} ≤ I.colon {z * x} := by
          intro u hu
          rw [Submodule.mem_colon_singleton, smul_eq_mul] at hu ⊢
          rw [show u * (z * x) = z * (u * x) by ring]
          exact I.mul_mem_left z hu
        have hmemC : I.colon {z * x} ∈ C := ⟨c + a, z * x, hz.mul hx_hom, hzx_not, rfl⟩
        have heq : I.colon {z * x} = I.colon {x} := by
          by_contra hne
          exact hPmax _ hmemC (lt_of_le_of_ne hsub (Ne.symm hne))
        rw [← heq, Submodule.mem_colon_singleton, smul_eq_mul, ← mul_assoc]
        rw [Submodule.mem_colon_singleton, smul_eq_mul] at hyz
        exact hyz
    let I' := I ⊔ Ideal.span {x}
    have hI'_hom : IsHomogIdeal I' := isHomogIdeal_sup hI (isHomogIdeal_span_singleton hx_hom)
    have hlt : I < I' := lt_of_le_of_ne le_sup_left fun heq =>
      hx_not (heq ▸ Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton x)))
    obtain ⟨L', hL'_all, hL'_prod, hL'_hilb⟩ := ih I' hlt hI'_hom
    refine ⟨(I.colon {x}, a) :: L', ?_, ?_, ?_⟩
    · intro Pa hPa
      rcases List.mem_cons.mp hPa with rfl | hmem
      · refine ⟨hP_prime, hP_hom, fun u hu => ?_⟩
        rw [Submodule.mem_colon_singleton, smul_eq_mul]
        exact I.mul_mem_right x hu
      · obtain ⟨h1, h2, h3⟩ := hL'_all Pa hmem
        exact ⟨h1, h2, le_sup_left.trans h3⟩
    · simp only [List.map_cons, List.prod_cons]
      have hmul_le : I.colon {x} * I' ≤ I := by
        rw [Ideal.mul_le]
        intro r hr s hs
        rcases Submodule.mem_sup.mp hs with ⟨u, hu, w, hw, rfl⟩
        rw [mul_add]
        refine I.add_mem (I.mul_mem_left r hu) ?_
        rcases Ideal.mem_span_singleton.mp hw with ⟨c, rfl⟩
        rw [show r * (x * c) = c * (r * x) by ring]
        rw [Submodule.mem_colon_singleton, smul_eq_mul] at hr
        exact I.mul_mem_left c hr
      exact (Ideal.mul_mono_right hL'_prod).trans hmul_le
    · intro t
      simp only [List.map_cons, List.sum_cons]
      rw [hilbFn_eq_add_colon hI hx_hom t, hL'_hilb t, add_comm]

private theorem mem_chain_of_mem_minimalPrimes {K : Type} [Field K] {n : ℕ}
    {J : Ideal (MvPolynomial (Fin n) K)}
    {L : List (Ideal (MvPolynomial (Fin n) K) × ℕ)}
    (hL_all : ∀ Pa ∈ L, Pa.1.IsPrime ∧ IsHomogIdeal Pa.1 ∧ J ≤ Pa.1)
    (hL_prod : (L.map Prod.fst).prod ≤ J)
    {Q : Ideal (MvPolynomial (Fin n) K)} (hQ : Q ∈ J.minimalPrimes) :
    ∃ a : ℕ, (Q, a) ∈ L := by
  have hQ_prime : Q.IsPrime := hQ.isPrime
  have hprodQ : (L.map Prod.fst).prod ≤ Q := hL_prod.trans hQ.le
  have hex : ∀ M : List (Ideal (MvPolynomial (Fin n) K) × ℕ),
      (M.map Prod.fst).prod ≤ Q → ∃ Pa ∈ M, Pa.1 ≤ Q := by
    intro M
    induction M with
    | nil =>
      intro hM
      simp only [List.map_nil, List.prod_nil, Ideal.one_eq_top] at hM
      exact False.elim (hQ_prime.ne_top (top_unique hM))
    | cons Pa tl ih =>
      intro hM
      simp only [List.map_cons, List.prod_cons] at hM
      rcases hQ_prime.mul_le.mp hM with h1 | h2
      · exact ⟨Pa, List.mem_cons_self, h1⟩
      · obtain ⟨Pb, hPb, hle⟩ := ih h2
        exact ⟨Pb, List.mem_cons_of_mem Pa hPb, hle⟩
  obtain ⟨⟨P, a⟩, hmem, hPQ⟩ := hex L hprodQ
  obtain ⟨hP_prime, -, hJP⟩ := hL_all (P, a) hmem
  have hQP : Q ≤ P := hQ.2 ⟨hP_prime, hJP⟩ hPQ
  exact ⟨a, (le_antisymm hPQ hQP) ▸ hmem⟩

/-! ### Section 5B: Hilbert–Serre Polynomial in `ℚ[X]` -/

private noncomputable def risingChoose (l : ℕ) : Polynomial ℚ :=
  (∏ i ∈ Finset.range l, (Polynomial.X + Polynomial.C ((i + 1 : ℕ) : ℚ))) *
    Polynomial.C ((l.factorial : ℚ)⁻¹)

private theorem eval_risingChoose (l t : ℕ) :
    (risingChoose l).eval (t : ℚ) = (Nat.choose (t + l) l : ℚ) := by
  induction l with
  | zero => simp [risingChoose]
  | succ l ih =>
    unfold risingChoose at ih ⊢
    rw [Finset.prod_range_succ, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C]
    rw [Polynomial.eval_mul, Polynomial.eval_C] at ih
    have hfac_ne : (l.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    have hl1_ne : ((l + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero l)
    have hprod_eq : (∏ i ∈ Finset.range l, (Polynomial.X + Polynomial.C ((i + 1 : ℕ) : ℚ))).eval (t : ℚ) =
        (Nat.choose (t + l) l : ℚ) * (l.factorial : ℚ) := by
      have := congrArg (· * (l.factorial : ℚ)) ih
      simpa [mul_assoc, inv_mul_cancel₀ hfac_ne] using this
    rw [hprod_eq]
    have hnat := Nat.add_one_mul_choose_eq (t + l) l
    have hq : ((t + l + 1 : ℕ) : ℚ) * (Nat.choose (t + l) l : ℚ) =
        (Nat.choose (t + l + 1) (l + 1) : ℚ) * ((l + 1 : ℕ) : ℚ) := by
      exact_mod_cast hnat
    have hfac_succ : ((l + 1).factorial : ℚ) = ((l + 1 : ℕ) : ℚ) * (l.factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac_succ, mul_inv]
    have hcast : (t : ℚ) + ((l + 1 : ℕ) : ℚ) = ((t + l + 1 : ℕ) : ℚ) := by push_cast; ring
    rw [hcast]
    have hgoal : (Nat.choose (t + l) l : ℚ) * (l.factorial : ℚ) * ((t + l + 1 : ℕ) : ℚ) *
        (((l + 1 : ℕ) : ℚ)⁻¹ * (l.factorial : ℚ)⁻¹) =
        (Nat.choose (t + l + 1) (l + 1) : ℚ) := by
      calc
        (Nat.choose (t + l) l : ℚ) * (l.factorial : ℚ) * ((t + l + 1 : ℕ) : ℚ) *
            (((l + 1 : ℕ) : ℚ)⁻¹ * (l.factorial : ℚ)⁻¹)
            = (((t + l + 1 : ℕ) : ℚ) * (Nat.choose (t + l) l : ℚ)) * ((l + 1 : ℕ) : ℚ)⁻¹ *
              ((l.factorial : ℚ) * (l.factorial : ℚ)⁻¹) := by ring
        _ = ((Nat.choose (t + l + 1) (l + 1) : ℚ) * ((l + 1 : ℕ) : ℚ)) * ((l + 1 : ℕ) : ℚ)⁻¹ * 1 := by
              rw [hq, mul_inv_cancel₀ hfac_ne]
        _ = (Nat.choose (t + l + 1) (l + 1) : ℚ) := by
              rw [mul_one, mul_assoc, mul_inv_cancel₀ hl1_ne, mul_one]
    simpa [Nat.add_assoc] using hgoal

private theorem risingChoose_monic_part (l : ℕ) :
    (∏ i ∈ Finset.range l, (Polynomial.X + Polynomial.C ((i + 1 : ℕ) : ℚ))).Monic ∧
    (∏ i ∈ Finset.range l, (Polynomial.X + Polynomial.C ((i + 1 : ℕ) : ℚ))).natDegree = l := by
  have hmon : ∀ i ∈ Finset.range l, (Polynomial.X + Polynomial.C ((i + 1 : ℕ) : ℚ)).Monic :=
    fun i _ => Polynomial.monic_X_add_C _
  refine ⟨Polynomial.monic_prod_of_monic _ _ hmon, ?_⟩
  rw [Polynomial.natDegree_prod_of_monic _ _ hmon]
  simp_rw [Polynomial.natDegree_X_add_C]
  simp

private theorem natDegree_risingChoose (l : ℕ) : (risingChoose l).natDegree = l := by
  have hinv_ne : ((l.factorial : ℚ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l))
  unfold risingChoose
  rw [mul_comm, Polynomial.natDegree_C_mul hinv_ne, (risingChoose_monic_part l).2]

private theorem leadingCoeff_risingChoose (l : ℕ) :
    (risingChoose l).leadingCoeff = (l.factorial : ℚ)⁻¹ := by
  unfold risingChoose
  rw [Polynomial.leadingCoeff_mul, (risingChoose_monic_part l).1.leadingCoeff, one_mul,
    Polynomial.leadingCoeff_C]

private theorem risingChoose_ne_zero (l : ℕ) : risingChoose l ≠ 0 := by
  intro h
  have := leadingCoeff_risingChoose l
  rw [h, Polynomial.leadingCoeff_zero] at this
  exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)) this.symm

private theorem poly_eq_of_eventually_eq_nat {P Q : Polynomial ℚ}
    (h : ∃ T : ℕ, ∀ t : ℕ, T ≤ t → P.eval (t : ℚ) = Q.eval (t : ℚ)) : P = Q := by
  rcases h with ⟨T, hT⟩
  have hinf : Set.Infinite {x : ℚ | (P - Q).IsRoot x} := by
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => ((T + k : ℕ) : ℚ)) ?_ ?_
    · intro a b hab
      have : T + a = T + b := by dsimp only at hab; exact_mod_cast hab
      omega
    · intro k
      simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, Polynomial.eval_sub, sub_eq_zero]
      exact hT (T + k) (Nat.le_add_right T k)
  exact sub_eq_zero.mp (Polynomial.eq_zero_of_infinite_isRoot (P - Q) hinf)

private theorem risingChoose_diff (l : ℕ) :
    risingChoose (l + 1) - (risingChoose (l + 1)).comp (Polynomial.X - 1) = risingChoose l := by
  apply poly_eq_of_eventually_eq_nat
  refine ⟨1, fun t ht => ?_⟩
  rcases Nat.exists_eq_add_of_le' ht with ⟨s, rfl⟩
  rw [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_one]
  have hs1 : ((s + 1 : ℕ) : ℚ) - 1 = (s : ℚ) := by push_cast; ring
  rw [hs1, eval_risingChoose, eval_risingChoose, eval_risingChoose]
  have hpas : Nat.choose (s + 1 + (l + 1)) (l + 1) =
      Nat.choose (s + (l + 1)) l + Nat.choose (s + (l + 1)) (l + 1) := by
    rw [show s + 1 + (l + 1) = (s + (l + 1)) + 1 by omega, Nat.choose_succ_succ, add_comm]
  have hcast : (Nat.choose (s + 1 + (l + 1)) (l + 1) : ℚ) =
      (Nat.choose (s + 1 + l) l : ℚ) + (Nat.choose (s + (l + 1)) (l + 1) : ℚ) := by
    have : s + (l + 1) = s + 1 + l := by omega
    rw [← this]; exact_mod_cast hpas
  linarith

private theorem exists_antidiff_poly (Q : Polynomial ℚ) :
    ∃ P : Polynomial ℚ, P - P.comp (Polynomial.X - 1) = Q := by
  induction hn : Q.natDegree using Nat.strong_induction_on generalizing Q with
  | h d ih =>
    by_cases hQ0 : Q = 0
    · subst hQ0; exact ⟨0, by simp⟩
    · let c : ℚ := Q.leadingCoeff * (d.factorial : ℚ)
      let Q' : Polynomial ℚ := Q - Polynomial.C c * risingChoose d
      have hdeg_le : Q'.natDegree ≤ d := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le hn.le ?_)
        refine (Polynomial.natDegree_C_mul_le c _).trans ?_
        rw [natDegree_risingChoose]
      have hcoeff_d : Q'.coeff d = 0 := by
        simp only [Q', Polynomial.coeff_sub, Polynomial.coeff_C_mul, c]
        have h1 : Q.coeff d = Q.leadingCoeff := by rw [← hn]; rfl
        have h2 : (risingChoose d).coeff d = (d.factorial : ℚ)⁻¹ := by
          rw [← leadingCoeff_risingChoose d, Polynomial.leadingCoeff, natDegree_risingChoose d]
        rw [h1, h2]
        have hfac : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
        rw [mul_assoc, mul_inv_cancel₀ hfac, mul_one, sub_self]
      have hP' : ∃ P' : Polynomial ℚ, P' - P'.comp (Polynomial.X - 1) = Q' := by
        by_cases hQ'0 : Q' = 0
        · rw [hQ'0]; exact ⟨0, by simp⟩
        · have hlt : Q'.natDegree < d := lt_of_le_of_ne hdeg_le fun heq => by
            have := Polynomial.leadingCoeff_ne_zero.mpr hQ'0
            rw [Polynomial.leadingCoeff, heq, hcoeff_d] at this
            exact this rfl
          exact ih Q'.natDegree hlt Q' rfl
      obtain ⟨P', hP'eq⟩ := hP'
      refine ⟨Polynomial.C c * risingChoose (d + 1) + P', ?_⟩
      rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp]
      have hcomb : (Polynomial.C c * risingChoose (d + 1) + P') -
          (Polynomial.C c * (risingChoose (d + 1)).comp (Polynomial.X - 1) + P'.comp (Polynomial.X - 1)) =
          Polynomial.C c * (risingChoose (d + 1) - (risingChoose (d + 1)).comp (Polynomial.X - 1)) +
          (P' - P'.comp (Polynomial.X - 1)) := by ring
      rw [hcomb, risingChoose_diff d, hP'eq]
      simp [Q']

private theorem exists_poly_of_diff {f : ℕ → ℕ} {Q : Polynomial ℚ} {T : ℕ}
    (hdiff : ∀ t : ℕ, T ≤ t → (f (t + 1) : ℚ) - (f t : ℚ) = Q.eval ((t + 1 : ℕ) : ℚ)) :
    ∃ P : Polynomial ℚ, ∀ t : ℕ, T ≤ t → (f t : ℚ) = P.eval (t : ℚ) := by
  obtain ⟨P₀, hP₀⟩ := exists_antidiff_poly Q
  let c : ℚ := (f T : ℚ) - P₀.eval (T : ℚ)
  refine ⟨P₀ + Polynomial.C c, fun t ht => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction k with
  | zero => simp [c]
  | succ k ih =>
    have hstep := hdiff (T + k) (Nat.le_add_right T k)
    have hPstep := congrArg (fun R : Polynomial ℚ => R.eval ((T + k + 1 : ℕ) : ℚ)) hP₀
    rw [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one] at hPstep
    have hcast : ((T + k + 1 : ℕ) : ℚ) - 1 = ((T + k : ℕ) : ℚ) := by push_cast; ring
    rw [hcast] at hPstep
    have ih' := ih (Nat.le_add_right T k)
    rw [Polynomial.eval_add, Polynomial.eval_C] at ih' ⊢
    rw [show T + (k + 1) = T + k + 1 by omega]
    linarith

private theorem exists_eval_pos_of_leadingCoeff_pos {P : Polynomial ℚ}
    (hP : 0 < P.leadingCoeff) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t → 0 < P.eval (t : ℚ) := by
  cases hd : P.natDegree with
  | zero =>
    have hC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd
    refine ⟨0, fun t _ => ?_⟩
    rw [hC, Polynomial.eval_C]
    simpa [Polynomial.leadingCoeff, hd] using hP
  | succ d' =>
    let B : ℚ := ∑ i ∈ Finset.range (d' + 1), |P.coeff i|
    obtain ⟨T0, hT0⟩ := exists_nat_gt (B / P.leadingCoeff)
    refine ⟨max T0 1, fun t ht => ?_⟩
    have ht1 : (1 : ℚ) ≤ (t : ℚ) := by exact_mod_cast (le_max_right T0 1).trans ht
    have ht_pos : (0 : ℚ) < (t : ℚ) := lt_of_lt_of_le zero_lt_one ht1
    have ht_gt : B / P.leadingCoeff < (t : ℚ) :=
      lt_of_lt_of_le hT0 (by exact_mod_cast (le_max_left T0 1).trans ht)
    have hBt : B < P.leadingCoeff * (t : ℚ) := by
      have := (div_lt_iff₀ hP).mp ht_gt; linarith
    have hdecomp : P.eval (t : ℚ) = P.leadingCoeff * (t : ℚ) ^ (d' + 1) +
        ∑ i ∈ Finset.range (d' + 1), P.coeff i * (t : ℚ) ^ i := by
      conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
      rw [Polynomial.eval_finsetSum]
      simp_rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [hd, Finset.sum_range_succ, add_comm]
      simp only [Polynomial.leadingCoeff, hd]
    have hlow : -(B * (t : ℚ) ^ d') ≤ ∑ i ∈ Finset.range (d' + 1), P.coeff i * (t : ℚ) ^ i := by
      have h1 : ∑ i ∈ Finset.range (d' + 1), (-(|P.coeff i| * (t : ℚ) ^ d')) ≤
          ∑ i ∈ Finset.range (d' + 1), P.coeff i * (t : ℚ) ^ i := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi_le : i ≤ d' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hpow_le : (t : ℚ) ^ i ≤ (t : ℚ) ^ d' := pow_le_pow_right₀ ht1 hi_le
        have hneg : -|P.coeff i| ≤ P.coeff i := neg_abs_le _
        have hpow_nn : (0 : ℚ) ≤ (t : ℚ) ^ i := pow_nonneg ht_pos.le i
        calc
          -(|P.coeff i| * (t : ℚ) ^ d') ≤ -(|P.coeff i| * (t : ℚ) ^ i) := by
            nlinarith [abs_nonneg (P.coeff i)]
          _ = -|P.coeff i| * (t : ℚ) ^ i := by ring
          _ ≤ P.coeff i * (t : ℚ) ^ i := mul_le_mul_of_nonneg_right hneg hpow_nn
      rw [Finset.sum_neg_distrib, ← Finset.sum_mul] at h1
      exact h1
    rw [hdecomp, pow_succ]
    have hpow_pos : (0 : ℚ) < (t : ℚ) ^ d' := pow_pos ht_pos d'
    nlinarith

private theorem natDegree_le_and_leadingCoeff_le_of_eventually_le {P Q : Polynomial ℚ}
    (hP_pos : 0 < P.leadingCoeff)
    (hle : ∃ T : ℕ, ∀ t : ℕ, T ≤ t → P.eval (t : ℚ) ≤ Q.eval (t : ℚ)) :
    Q ≠ 0 ∧ P.natDegree ≤ Q.natDegree ∧
      (P.natDegree = Q.natDegree → P.leadingCoeff ≤ Q.leadingCoeff) := by
  rcases hle with ⟨T, hT⟩
  have hQ_ne : Q ≠ 0 := by
    intro h0; subst h0
    obtain ⟨T', hT'⟩ := exists_eval_pos_of_leadingCoeff_pos hP_pos
    have h1 := hT (max T T') (le_max_left _ _)
    have h2 := hT' (max T T') (le_max_right _ _)
    rw [Polynomial.eval_zero] at h1
    linarith
  have hdeg_le : P.natDegree ≤ Q.natDegree := by
    by_contra hgt; push Not at hgt
    have hlc : (P - Q).leadingCoeff = P.leadingCoeff :=
      Polynomial.leadingCoeff_sub_of_degree_lt (Polynomial.degree_lt_degree hgt)
    obtain ⟨T', hT'⟩ := exists_eval_pos_of_leadingCoeff_pos (hlc ▸ hP_pos)
    have h1 := hT (max T T') (le_max_left _ _)
    have h2 := hT' (max T T') (le_max_right _ _)
    rw [Polynomial.eval_sub] at h2
    linarith
  refine ⟨hQ_ne, hdeg_le, fun hdeq => ?_⟩
  by_contra hlt; push Not at hlt
  have hsub_ne : P - Q ≠ 0 := fun h => by
    have : P = Q := sub_eq_zero.mp h
    rw [this] at hlt; exact lt_irrefl _ hlt
  have hcoeff_eq : (P - Q).coeff P.natDegree = P.leadingCoeff - Q.leadingCoeff := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_natDegree, hdeq, Polynomial.coeff_natDegree]
  have hdeg_sub : (P - Q).natDegree = P.natDegree := by
    refine le_antisymm ((Polynomial.natDegree_sub_le _ _).trans (max_le le_rfl hdeq.ge)) ?_
    exact Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_eq]; linarith)
  have hlc_pos : 0 < (P - Q).leadingCoeff := by
    rw [Polynomial.leadingCoeff, hdeg_sub, hcoeff_eq]; linarith
  obtain ⟨T', hT'⟩ := exists_eval_pos_of_leadingCoeff_pos hlc_pos
  have h1 := hT (max T T') (le_max_left _ _)
  have h2 := hT' (max T T') (le_max_right _ _)
  rw [Polynomial.eval_sub] at h2
  linarith

private theorem natDegree_and_leadingCoeff_sub_comp_sub_C {P : Polynomial ℚ} {c : ℚ}
    (hc : c ≠ 0) (hP_deg : 1 ≤ P.natDegree) :
    (P - P.comp (Polynomial.X - Polynomial.C c)).natDegree = P.natDegree - 1 ∧
    (P - P.comp (Polynomial.X - Polynomial.C c)).leadingCoeff =
      (P.natDegree : ℚ) * c * P.leadingCoeff := by
  set l := P.natDegree
  have hl_pos : 0 < l := by omega
  have hP_ne : P ≠ 0 := by
    intro h; dsimp only [l] at hl_pos; rw [h, Polynomial.natDegree_zero] at hl_pos; omega
  have hlc_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  -- Compute coeff k of (X ^ n - (X - C c) ^ n) for every n
  have hpow_coeff : ∀ (n k : ℕ),
      (Polynomial.X ^ n - (Polynomial.X - Polynomial.C c) ^ n).coeff k =
        if k < n then -(↑(Nat.choose n k) * (-c) ^ (n - k)) else 0 := by
    intro n k
    have hexp : (Polynomial.X - Polynomial.C c) ^ n =
        ∑ j ∈ Finset.range (n + 1),
          Polynomial.C ((Nat.choose n j : ℚ) * (-c) ^ (n - j)) * Polynomial.X ^ j := by
      rw [sub_eq_add_neg, ← map_neg, add_pow]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← map_pow, ← Polynomial.C_eq_natCast, map_mul]; ring
    rw [Polynomial.coeff_sub, hexp, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hkn : k < n
    · rw [if_pos hkn, if_neg (ne_of_lt hkn), Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Ne.symm hjk]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
    · rw [if_neg hkn]
      by_cases hkeq : k = n
      · subst hkeq
        rw [if_pos rfl, Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; simp [Ne.symm hjk]
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self k)))
      · rw [if_neg hkeq]
        have h0 : (∑ j ∈ Finset.range (n + 1),
            if k = j then (Nat.choose n j : ℚ) * (-c) ^ (n - j) else 0) = 0 :=
          Finset.sum_eq_zero fun j hj => by
            have := Finset.mem_range.mp hj
            simp [show k ≠ j by omega]
        rw [h0, sub_zero]
  have hdiff_eq : P - P.comp (Polynomial.X - Polynomial.C c) =
      ∑ n ∈ Finset.range (l + 1),
        Polynomial.C (P.coeff n) * (Polynomial.X ^ n - (Polynomial.X - Polynomial.C c) ^ n) := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
    rw [Polynomial.sum_comp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, mul_sub]
  have hcoeff_top : (P - P.comp (Polynomial.X - Polynomial.C c)).coeff (l - 1) =
      (l : ℚ) * c * P.leadingCoeff := by
    rw [hdiff_eq, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul, hpow_coeff]
    rw [Finset.sum_eq_single l]
    · rw [if_pos (by omega : l - 1 < l), show l - (l - 1) = 1 by omega, pow_one,
        show Nat.choose l (l - 1) = l by
          have := Nat.choose_succ_self_right (l - 1)
          rwa [show l - 1 + 1 = l by omega] at this]
      have : P.coeff l = P.leadingCoeff := rfl
      rw [this]; ring
    · intro n hn hnl
      have hlt : n < l := by have := Finset.mem_range.mp hn; omega
      rw [if_neg (by omega : ¬ l - 1 < n), mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self l)))
  have hcoeff_gt : ∀ k : ℕ, l - 1 < k → (P - P.comp (Polynomial.X - Polynomial.C c)).coeff k = 0 := by
    intro k hk
    rw [hdiff_eq, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [Polynomial.coeff_C_mul, hpow_coeff]
    have hle : n ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [if_neg (by omega : ¬ k < n), mul_zero]
  have htop_ne : (P - P.comp (Polynomial.X - Polynomial.C c)).coeff (l - 1) ≠ 0 := by
    rw [hcoeff_top]
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hc) hlc_ne
  have hdeg : (P - P.comp (Polynomial.X - Polynomial.C c)).natDegree = l - 1 := by
    refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero htop_ne)
    by_contra hgt; push Not at hgt
    have hne : (P - P.comp (Polynomial.X - Polynomial.C c)).leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr (fun h0 => htop_ne (by rw [h0, Polynomial.coeff_zero]))
    exact hne (hcoeff_gt _ hgt)
  refine ⟨hdeg, ?_⟩
  rw [Polynomial.leadingCoeff, hdeg, hcoeff_top]

private theorem nat_factorial_mul_leadingCoeff_of_nat_values {P : Polynomial ℚ}
    (hP_ne : P ≠ 0) (hnat : ∃ T : ℕ, ∀ t : ℕ, T ≤ t → ∃ n : ℕ, P.eval (t : ℚ) = (n : ℚ)) :
    ∃ D : ℕ, 0 < D ∧ P.leadingCoeff * (P.natDegree.factorial : ℚ) = (D : ℚ) := by
  induction hd : P.natDegree generalizing P with
  | zero =>
    obtain ⟨T, hT⟩ := hnat
    obtain ⟨n, hn⟩ := hT T le_rfl
    have hC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd
    have hlc : P.leadingCoeff = (n : ℚ) := by
      rw [hC, Polynomial.eval_C] at hn
      simpa [Polynomial.leadingCoeff, hd] using hn
    have hnpos : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      rw [hn0, Nat.cast_zero] at hlc
      exact Polynomial.leadingCoeff_ne_zero.mpr hP_ne hlc
    exact ⟨n, hnpos, by rw [hlc, Nat.factorial_zero, Nat.cast_one, mul_one]⟩
  | succ d ih =>
    have hlc_pos : 0 < P.leadingCoeff := by
      rcases lt_trichotomy P.leadingCoeff 0 with hneg | h0 | hpos
      · exfalso
        have hneg_pos : 0 < (-P).leadingCoeff := by rw [Polynomial.leadingCoeff_neg]; linarith
        obtain ⟨T₁, hT₁⟩ := exists_eval_pos_of_leadingCoeff_pos hneg_pos
        obtain ⟨T₂, hT₂⟩ := hnat
        obtain ⟨n, hn⟩ := hT₂ (max T₁ T₂) (le_max_right _ _)
        have hpos' := hT₁ (max T₁ T₂) (le_max_left _ _)
        rw [Polynomial.eval_neg, hn] at hpos'
        have : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
        linarith
      · exact False.elim (Polynomial.leadingCoeff_ne_zero.mpr hP_ne h0)
      · exact hpos
    let ΔP : Polynomial ℚ := P.comp (Polynomial.X + 1) - P
    have hΔ_eq : ΔP = -(P - P.comp (Polynomial.X - Polynomial.C (-1))) := by
      simp [ΔP, sub_eq_add_neg]
    have hsub := natDegree_and_leadingCoeff_sub_comp_sub_C (P := P) (c := -1) (by norm_num) (by omega)
    have hΔ_deg : ΔP.natDegree = d := by
      rw [hΔ_eq, Polynomial.natDegree_neg, hsub.1, hd]; omega
    have hΔ_lc : ΔP.leadingCoeff = ((d + 1 : ℕ) : ℚ) * P.leadingCoeff := by
      rw [hΔ_eq, Polynomial.leadingCoeff_neg, hsub.2, hd]; ring
    have hΔ_lc_pos : 0 < ΔP.leadingCoeff := by
      rw [hΔ_lc]; positivity
    have hΔ_ne : ΔP ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp (ne_of_gt hΔ_lc_pos)
    obtain ⟨T₁, hT₁⟩ := exists_eval_pos_of_leadingCoeff_pos hΔ_lc_pos
    obtain ⟨T₂, hT₂⟩ := hnat
    have hΔ_nat : ∃ T : ℕ, ∀ t : ℕ, T ≤ t → ∃ n : ℕ, ΔP.eval (t : ℚ) = (n : ℚ) := by
      refine ⟨max T₁ T₂, fun t ht => ?_⟩
      obtain ⟨n₁, hn₁⟩ := hT₂ t ((le_max_right _ _).trans ht)
      obtain ⟨n₂, hn₂⟩ := hT₂ (t + 1) ((le_max_right _ _).trans (ht.trans (Nat.le_succ t)))
      have hpos' := hT₁ t ((le_max_left _ _).trans ht)
      have heval : ΔP.eval (t : ℚ) = (n₂ : ℚ) - (n₁ : ℚ) := by
        simp only [ΔP, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_one]
        rw [show (t : ℚ) + 1 = ((t + 1 : ℕ) : ℚ) by push_cast; ring, hn₂, hn₁]
      have hlt : n₁ < n₂ := by
        have : (n₁ : ℚ) < (n₂ : ℚ) := by linarith
        exact_mod_cast this
      refine ⟨n₂ - n₁, ?_⟩
      rw [heval, Nat.cast_sub hlt.le]
    obtain ⟨D, hD_pos, hD_eq⟩ := ih hΔ_ne hΔ_nat hΔ_deg
    refine ⟨D, hD_pos, ?_⟩
    rw [hΔ_lc] at hD_eq
    rw [Nat.factorial_succ, ← hD_eq]
    push_cast
    ring

private theorem exists_hilbPoly {K : Type} [Field K] :
    ∀ (n : ℕ) (J : Ideal (MvPolynomial (Fin n) K)), IsHomogIdeal J →
      ∃ P : Polynomial ℚ, ∃ T : ℕ, ∀ t : ℕ, T ≤ t → (hilbFn K n J t : ℚ) = P.eval (t : ℚ) := by
  intro n
  induction n with
  | zero =>
    intro J _
    refine ⟨0, 1, fun t ht => ?_⟩
    rw [Polynomial.eval_zero]
    have hbot : MvPolynomial.homogeneousSubmodule (Fin 0) K t = ⊥ := by
      ext p
      simp only [MvPolynomial.mem_homogeneousSubmodule, Submodule.mem_bot]
      constructor
      · intro hp
        ext e
        have he0 : e = 0 := Subsingleton.elim e 0
        subst he0
        rw [hp.coeff_eq_zero (by simp; omega), MvPolynomial.coeff_zero]
      · rintro rfl; exact MvPolynomial.isHomogeneous_zero _ _ _
    have h0 : hilbFn K 0 J t = 0 := by
      unfold hilbFn
      haveI : Module.Finite K (MvPolynomial.homogeneousSubmodule (Fin 0) K t) :=
        Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (Fin 0) K t)
      have h := Submodule.finrank_quotient_add_finrank
        ((J.restrictScalars K).comap (MvPolynomial.homogeneousSubmodule (Fin 0) K t).subtype)
      have htop0 : Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin 0) K t) = 0 := by
        rw [hbot, finrank_bot]
      omega
    simp [h0]
  | succ n ih =>
    intro J hJ
    -- Step 1: Any homogeneous ideal containing X 0 has the same hilbFn as a homogeneous ideal in n vars
    have hX0_case : ∀ (I : Ideal (MvPolynomial (Fin (n + 1)) K)),
        IsHomogIdeal I → (X 0 : MvPolynomial (Fin (n + 1)) K) ∈ I →
        ∃ P : Polynomial ℚ, ∃ T : ℕ, ∀ t : ℕ, T ≤ t → (hilbFn K (n + 1) I t : ℚ) = P.eval (t : ℚ) := by
      intro I hI hX0
      let ι : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin (n + 1)) K := MvPolynomial.rename Fin.succ
      let π : MvPolynomial (Fin (n + 1)) K →ₐ[K] MvPolynomial (Fin n) K :=
        MvPolynomial.aeval (Fin.cases (0 : MvPolynomial (Fin n) K) MvPolynomial.X)
      let I₀ : Ideal (MvPolynomial (Fin n) K) := I.comap ι.toRingHom
      have hI₀_hom : IsHomogIdeal I₀ := by
        intro p hp t
        change ι (homogeneousComponent t p) ∈ I
        rw [show ι (homogeneousComponent t p) = homogeneousComponent t (ι p) from
          MvPolynomial.rename_homogeneousComponent t p]
        exact hI (ι p) hp t
      have hsub_mem : ∀ F : MvPolynomial (Fin (n + 1)) K, F - ι (π F) ∈ I := by
        intro F
        refine MvPolynomial.induction_on' (P := fun G => G - ι (π G) ∈ I) F ?_ ?_
        · intro e c
          by_cases he0 : e 0 = 0
          · have heq : ι (π (MvPolynomial.monomial e c)) = MvPolynomial.monomial e c := by
              rw [show π (MvPolynomial.monomial e c) = MvPolynomial.monomial (dropZeroExp e) c by
                dsimp only [π]
                rw [MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq]
                congr 1
                rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
                  Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_succ]
                simp [he0, dropZeroExp_apply]]
              change MvPolynomial.rename Fin.succ (MvPolynomial.monomial (dropZeroExp e) c) = _
              rw [MvPolynomial.rename_monomial]
              refine congrArg (fun d => MvPolynomial.monomial d c) ?_
              ext j
              refine Fin.cases ?_ ?_ j
              · rw [he0, Finsupp.mapDomain_of_notMem_range]
                rintro ⟨i, hi⟩; exact Fin.succ_ne_zero i hi
              · intro i
                rw [Finsupp.mapDomain_apply (Fin.succ_injective n), dropZeroExp_apply]
            rw [heq, sub_self]; exact I.zero_mem
          · have hπ0 : π (MvPolynomial.monomial e c) = 0 := by
              dsimp only [π]
              rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
                Fin.prod_univ_succ]
              simp [zero_pow he0]
            rw [hπ0, map_zero, sub_zero]
            have hdecomp : MvPolynomial.monomial e c =
                X 0 * MvPolynomial.monomial (e - Finsupp.single 0 1) c := by
              rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
              refine congrArg (fun d => MvPolynomial.monomial d c) ?_
              ext j
              simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
                Finsupp.single_apply]
              by_cases hj : 0 = j
              · subst hj; simp; omega
              · simp [hj]
            rw [hdecomp]
            exact I.mul_mem_right _ hX0
        · intro G₁ G₂ h₁ h₂
          rw [map_add, map_add, show G₁ + G₂ - (ι (π G₁) + ι (π G₂)) = (G₁ - ι (π G₁)) + (G₂ - ι (π G₂)) by ring]
          exact I.add_mem h₁ h₂
      have hhilb_eq : ∀ t : ℕ, hilbFn K (n + 1) I t = hilbFn K n I₀ t := by
        intro t
        set S₀ := MvPolynomial.homogeneousSubmodule (Fin n) K t
        set S₁ := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K t
        set N₀ := (I₀.restrictScalars K).comap S₀.subtype
        set N₁ := (I.restrictScalars K).comap S₁.subtype
        let φ : S₀ →ₗ[K] (S₁ ⧸ N₁) :=
          { toFun := fun p => N₁.mkQ ⟨ι p.1, p.2.rename_isHomogeneous⟩
            map_add' := fun p q => by rw [← map_add]; congr 1; apply Subtype.ext; exact map_add ι p.1 q.1
            map_smul' := fun c p => by
              rw [RingHom.id_apply, ← map_smul]; congr 1; apply Subtype.ext; exact map_smul ι c p.1 }
        have hker : LinearMap.ker φ = N₀ := by
          ext p
          simp [φ, N₀, N₁, I₀, Submodule.Quotient.mk_eq_zero]
        have hsurj : Function.Surjective φ := by
          intro q
          rcases N₁.mkQ_surjective q with ⟨F, rfl⟩
          have hπ_hom : π F.1 ∈ S₀ := by
            have h := F.2.aeval (Fin.cases (0 : MvPolynomial (Fin n) K) MvPolynomial.X) (fun j => by
              refine Fin.cases ?_ ?_ j
              · exact MvPolynomial.isHomogeneous_zero _ _ 1
              · intro i; exact MvPolynomial.isHomogeneous_X K i)
            change (MvPolynomial.aeval (Fin.cases (0 : MvPolynomial (Fin n) K) MvPolynomial.X) F.1).IsHomogeneous t
            rwa [one_mul] at h
          refine ⟨⟨π F.1, hπ_hom⟩, ?_⟩
          dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
          rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
          change ι (π F.1) - F.1 ∈ I
          rw [show ι (π F.1) - F.1 = -(F.1 - ι (π F.1)) by ring]
          exact I.neg_mem (hsub_mem F.1)
        unfold hilbFn
        rw [← (LinearMap.quotKerEquivOfSurjective φ hsurj).finrank_eq, hker]
      obtain ⟨P, T, hT⟩ := ih I₀ hI₀_hom
      exact ⟨P, T, fun t ht => by rw [hhilb_eq t]; exact hT t ht⟩
    -- Step 2: Homogeneous prime P
    have hprime_case : ∀ (P : Ideal (MvPolynomial (Fin (n + 1)) K)),
        P.IsPrime → IsHomogIdeal P →
        ∃ Q : Polynomial ℚ, ∃ T : ℕ, ∀ t : ℕ, T ≤ t → (hilbFn K (n + 1) P t : ℚ) = Q.eval (t : ℚ) := by
      intro P hP_prime hP_hom
      by_cases hX0 : (X 0 : MvPolynomial (Fin (n + 1)) K) ∈ P
      · exact hX0_case P hP_hom hX0
      · have hcol : P.colon {X 0} = P := by
          ext r
          rw [Submodule.mem_colon_singleton, smul_eq_mul]
          exact ⟨fun h => (hP_prime.mem_or_mem h).resolve_right hX0, fun h => P.mul_mem_right _ h⟩
        have hsup_hom : IsHomogIdeal (P ⊔ Ideal.span {X 0}) :=
          isHomogIdeal_sup hP_hom (isHomogIdeal_span_singleton (MvPolynomial.isHomogeneous_X K 0))
        obtain ⟨Q, T, hT⟩ := hX0_case (P ⊔ Ideal.span {X 0}) hsup_hom
          (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
        have hdiff : ∀ t : ℕ, T ≤ t →
            (hilbFn K (n + 1) P (t + 1) : ℚ) - (hilbFn K (n + 1) P t : ℚ) = Q.eval ((t + 1 : ℕ) : ℚ) := by
          intro t ht
          have hstep := hilbFn_eq_add_colon hP_hom (MvPolynomial.isHomogeneous_X K 0) (t + 1)
          rw [hcol, if_pos (Nat.le_add_left 1 t), Nat.add_sub_cancel] at hstep
          have hcast : (hilbFn K (n + 1) P (t + 1) : ℚ) =
              (hilbFn K (n + 1) (P ⊔ Ideal.span {X 0}) (t + 1) : ℚ) + (hilbFn K (n + 1) P t : ℚ) := by
            exact_mod_cast hstep
          rw [hcast, add_sub_cancel_right]
          exact hT (t + 1) (ht.trans (Nat.le_succ t))
        obtain ⟨R, hR⟩ := exists_poly_of_diff hdiff
        exact ⟨R, T, hR⟩
    -- Step 3: General homogeneous ideal J via homogeneous prime chain
    obtain ⟨L, hL_all, -, hL_hilb⟩ := exists_homog_prime_chain (n + 1) J hJ
    have hlist : ∀ (M : List (Ideal (MvPolynomial (Fin (n + 1)) K) × ℕ)),
        (∀ Pa ∈ M, Pa.1.IsPrime ∧ IsHomogIdeal Pa.1) →
        ∃ P : Polynomial ℚ, ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
          ((M.map fun Pa => if Pa.2 ≤ t then hilbFn K (n + 1) Pa.1 (t - Pa.2) else 0).sum : ℚ) =
            P.eval (t : ℚ) := by
      intro M hM
      induction M with
      | nil => exact ⟨0, 0, fun _ _ => by simp⟩
      | cons Pa tl ihtl =>
        obtain ⟨hP1, hP2⟩ := hM Pa List.mem_cons_self
        obtain ⟨Q₁, T₁, hT₁⟩ := hprime_case Pa.1 hP1 hP2
        obtain ⟨Q₂, T₂, hT₂⟩ := ihtl fun x hx => hM x (List.mem_cons_of_mem Pa hx)
        refine ⟨Q₁.comp (Polynomial.X - Polynomial.C (Pa.2 : ℚ)) + Q₂, max (T₁ + Pa.2) T₂, fun t ht => ?_⟩
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, Polynomial.eval_add, Polynomial.eval_comp,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        have h1 : Pa.2 ≤ t := by have := (le_max_left _ _).trans ht; omega
        have h2 : T₁ ≤ t - Pa.2 := by have := (le_max_left _ _).trans ht; omega
        rw [if_pos h1, hT₁ (t - Pa.2) h2, hT₂ t ((le_max_right _ _).trans ht)]
        rw [Nat.cast_sub h1]
    obtain ⟨P, T, hT⟩ := hlist L fun Pa hPa => ⟨(hL_all Pa hPa).1, (hL_all Pa hPa).2.1⟩
    exact ⟨P, T, fun t ht => by rw [hL_hilb t]; exact hT t ht⟩


/-! ### Section 5C: Hilbert Polynomial Degree = Krull Dimension & Principal Prime Dimension Drop -/

private theorem ringKrullDim_eq_of_ringHom_isIntegral_of_injective {R S : Type*}
    [CommRing R] [CommRing S] (f : R →+* S) (hinj : Function.Injective f) (hint : f.IsIntegral) :
    ringKrullDim S = ringKrullDim R := by
  letI : Algebra R S := f.toAlgebra
  haveI : Algebra.IsIntegral R S := ⟨hint⟩
  exact ringKrullDim_eq_of_isIntegral_of_injective hinj

private theorem ringKrullDim_mvPolynomial_field (K : Type) [Field K] (l : ℕ) :
    ringKrullDim (MvPolynomial (Fin l) K) = (l : WithBot ℕ∞) := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add,
    Nat.card_eq_fintype_card, Fintype.card_fin]

private theorem hilbFn_idealHomog_eq_finrank_map {K : Type} [Field K] {m : ℕ}
    (p : Ideal (MvPolynomial (Fin m) K)) (t : ℕ) :
    hilbFn K (m + 1) (idealHomog p) t =
      Module.finrank K ((degLeSubmodule K m t).map (Ideal.Quotient.mkₐ K p).toLinearMap) := by
  set D := degLeSubmodule K m t
  set S := MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K t
  set Np := (p.restrictScalars K).comap D.subtype
  set Nph := ((idealHomog p).restrictScalars K).comap S.subtype
  let φ₁ : D →ₗ[K] (MvPolynomial (Fin m) K ⧸ p) :=
    (Ideal.Quotient.mkₐ K p).toLinearMap.comp D.subtype
  have hker₁ : LinearMap.ker φ₁ = Np := by
    ext g
    simp [φ₁, Np, Ideal.Quotient.eq_zero_iff_mem]
  have hrange₁ : LinearMap.range φ₁ = D.map (Ideal.Quotient.mkₐ K p).toLinearMap := by
    ext x
    simp [φ₁]
  let φ₂ : D →ₗ[K] (S ⧸ Nph) := Nph.mkQ.comp (homogEquiv K m t).toLinearMap
  have hker₂ : LinearMap.ker φ₂ = Np := by
    ext g
    simp only [LinearMap.mem_ker, φ₂, LinearMap.comp_apply, LinearEquiv.coe_coe,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Nph, Np, Submodule.mem_comap,
      Submodule.subtype_apply, Submodule.restrictScalars_mem, homogEquiv, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk]
    exact homog_mem_idealHomog_iff ((mem_degLeSubmodule_iff g.1).mp g.2)
  have hsurj₂ : Function.Surjective φ₂ :=
    Nph.mkQ_surjective.comp (homogEquiv K m t).surjective
  unfold hilbFn
  rw [← (LinearMap.quotKerEquivOfSurjective φ₂ hsurj₂).finrank_eq, hker₂, ← hker₁,
    φ₁.quotKerEquivRange.finrank_eq, hrange₁]

private noncomputable def hilbPolyOfPrime {K : Type} [Field K] {m : ℕ}
    (p : Ideal (MvPolynomial (Fin m) K)) : Polynomial ℚ :=
  Classical.choose (exists_hilbPoly (m + 1) (idealHomog p) (idealHomog_isHomog p))

private theorem hilbPolyOfPrime_spec {K : Type} [Field K] {m : ℕ}
    (p : Ideal (MvPolynomial (Fin m) K)) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      (hilbFn K (m + 1) (idealHomog p) t : ℚ) = (hilbPolyOfPrime p).eval (t : ℚ) :=
  Classical.choose_spec (exists_hilbPoly (m + 1) (idealHomog p) (idealHomog_isHomog p))

private theorem hilbPolyOfPrime_eq_of_eventually {K : Type} [Field K] {m : ℕ}
    {p : Ideal (MvPolynomial (Fin m) K)} {Q : Polynomial ℚ}
    (hQ : ∃ T : ℕ, ∀ t : ℕ, T ≤ t → (hilbFn K (m + 1) (idealHomog p) t : ℚ) = Q.eval (t : ℚ)) :
    hilbPolyOfPrime p = Q := by
  obtain ⟨T₁, hT₁⟩ := hilbPolyOfPrime_spec p
  obtain ⟨T₂, hT₂⟩ := hQ
  refine poly_eq_of_eventually_eq_nat ⟨max T₁ T₂, fun t ht => ?_⟩
  rw [← hT₁ t ((le_max_left _ _).trans ht), hT₂ t ((le_max_right _ _).trans ht)]

private theorem hilbPolyOfPrime_natDegree_eq_dim {K : Type} [Field K] {m : ℕ}
    (p : Ideal (MvPolynomial (Fin m) K)) (hp : p.IsPrime) :
    hilbPolyOfPrime p ≠ 0 ∧
    0 < (hilbPolyOfPrime p).leadingCoeff ∧
    ringKrullDim (MvPolynomial (Fin m) K ⧸ p) = ((hilbPolyOfPrime p).natDegree : WithBot ℕ∞) := by
  classical
  haveI : p.IsPrime := hp
  haveI : IsDomain (MvPolynomial (Fin m) K ⧸ p) := Ideal.Quotient.isDomain p
  obtain ⟨l, _, φ, hφ_inj, hφ_int⟩ := exists_integral_inj_algHom_of_quotient p hp.ne_top
  have hdim_l : ringKrullDim (MvPolynomial (Fin m) K ⧸ p) = (l : WithBot ℕ∞) := by
    rw [ringKrullDim_eq_of_ringHom_isIntegral_of_injective φ.toRingHom hφ_inj hφ_int,
      ringKrullDim_mvPolynomial_field]
  set P := hilbPolyOfPrime p
  obtain ⟨TP, hTP⟩ := hilbPolyOfPrime_spec p
  -- Lower bound via Noether normalization image of degLeSubmodule K l s
  have hlift : ∀ i : Fin l, ∃ g : MvPolynomial (Fin m) K, Ideal.Quotient.mk p g = φ (X i) :=
    fun i => Ideal.Quotient.mk_surjective (φ (X i))
  let h : Fin l → MvPolynomial (Fin m) K := fun i => Classical.choose (hlift i)
  have hh_spec : ∀ i : Fin l, Ideal.Quotient.mk p (h i) = φ (X i) :=
    fun i => Classical.choose_spec (hlift i)
  have hφ_comp : φ = (Ideal.Quotient.mkₐ K p).comp (MvPolynomial.aeval h) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [hh_spec i]
  let D : ℕ := (Finset.univ.sup fun i : Fin l => (h i).totalDegree) + 1
  have hD_pos : 0 < D := Nat.succ_pos _
  have hdeg_aeval : ∀ (s : ℕ) (g : MvPolynomial (Fin l) K), g.totalDegree ≤ s →
      (MvPolynomial.aeval h g).totalDegree ≤ D * s := by
    intro s g hg
    rw [g.as_sum, map_sum]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun e he => ?_)
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc
      ∑ i : Fin l, (h i ^ e i).totalDegree ≤ ∑ i : Fin l, e i * (h i).totalDegree :=
        Finset.sum_le_sum fun i _ => MvPolynomial.totalDegree_pow (h i) (e i)
      _ ≤ ∑ i : Fin l, e i * D := Finset.sum_le_sum fun i _ =>
        Nat.mul_le_mul_left (e i) (by
          have hle : (h i).totalDegree ≤ Finset.univ.sup fun j : Fin l => (h j).totalDegree :=
            Finset.le_sup (f := fun j : Fin l => (h j).totalDegree) (Finset.mem_univ i)
          omega)
      _ = (∑ i : Fin l, e i) * D := (Finset.sum_mul _ _ _).symm
      _ ≤ s * D := Nat.mul_le_mul_right D (by
          have := MvPolynomial.le_totalDegree he
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
          exact this.trans hg)
      _ = D * s := Nat.mul_comm _ _
  have hlow : ∀ s : ℕ, Nat.choose (s + l) l ≤ hilbFn K (m + 1) (idealHomog p) (D * s) := by
    intro s
    rw [hilbFn_idealHomog_eq_finrank_map]
    haveI : Module.Finite K (degLeSubmodule K m (D * s)) := degLeSubmodule_finite K m (D * s)
    have hsub : (degLeSubmodule K l s).map φ.toLinearMap ≤
        (degLeSubmodule K m (D * s)).map (Ideal.Quotient.mkₐ K p).toLinearMap := by
      rintro _ ⟨g, hg, rfl⟩
      refine ⟨MvPolynomial.aeval h g, (mem_degLeSubmodule_iff _).mpr
        (hdeg_aeval s g ((mem_degLeSubmodule_iff g).mp hg)), ?_⟩
      change (Ideal.Quotient.mkₐ K p) (MvPolynomial.aeval h g) = φ g
      rw [hφ_comp]; rfl
    have hcard_eq : Module.finrank K ((degLeSubmodule K l s).map φ.toLinearMap) =
        Nat.choose (s + l) l := by
      let ψ : degLeSubmodule K l s →ₗ[K] (MvPolynomial (Fin m) K ⧸ p) :=
        φ.toLinearMap.comp (degLeSubmodule K l s).subtype
      have hψ_inj : Function.Injective ψ := hφ_inj.comp Subtype.val_injective
      have hrange : LinearMap.range ψ = (degLeSubmodule K l s).map φ.toLinearMap := by
        ext x; simp [ψ]
      rw [← hrange, LinearMap.finrank_range_of_inj hψ_inj, finrank_degLeSubmodule,
        Nat.add_comm l s, Nat.choose_symm_add]
    rw [← hcard_eq]
    exact Submodule.finrank_mono hsub
  -- Compare risingChoose l ≤ P.comp (C D * X)
  let PD : Polynomial ℚ := P.comp (Polynomial.C (D : ℚ) * Polynomial.X)
  have hlow_poly : ∃ T : ℕ, ∀ s : ℕ, T ≤ s → (risingChoose l).eval (s : ℚ) ≤ PD.eval (s : ℚ) := by
    refine ⟨TP, fun s hs => ?_⟩
    rw [eval_risingChoose]
    have hDs : TP ≤ D * s := hs.trans (Nat.le_mul_of_pos_left s hD_pos)
    have hev : PD.eval (s : ℚ) = P.eval ((D * s : ℕ) : ℚ) := by
      simp only [PD, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Nat.cast_mul]
    rw [hev, ← hTP (D * s) hDs]
    exact_mod_cast hlow s
  have hrc_pos : 0 < (risingChoose l).leadingCoeff := by
    rw [leadingCoeff_risingChoose]; positivity
  obtain ⟨hPD_ne, hdeg_low, -⟩ := natDegree_le_and_leadingCoeff_le_of_eventually_le hrc_pos hlow_poly
  have hP_ne : P ≠ 0 := fun h0 => hPD_ne (by simp [PD, h0])
  have hDX_deg : (Polynomial.C (D : ℚ) * Polynomial.X).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul (Nat.cast_ne_zero.mpr (by omega)), Polynomial.natDegree_X]
  have hPD_deg : PD.natDegree = P.natDegree := by
    rw [Polynomial.natDegree_comp, hDX_deg, mul_one]
  have hl_le : l ≤ P.natDegree := by
    rw [natDegree_risingChoose, hPD_deg] at hdeg_low; exact hdeg_low
  have hP_lc_pos : 0 < P.leadingCoeff := by
    rcases lt_trichotomy P.leadingCoeff 0 with hneg | h0 | hpos
    · exfalso
      have hneg_pos : 0 < (-P).leadingCoeff := by rw [Polynomial.leadingCoeff_neg]; linarith
      obtain ⟨T₁, hT₁⟩ := exists_eval_pos_of_leadingCoeff_pos hneg_pos
      have hpos' := hT₁ (max T₁ TP) (le_max_left _ _)
      rw [Polynomial.eval_neg, ← hTP (max T₁ TP) (le_max_right _ _)] at hpos'
      have : (0 : ℚ) ≤ (hilbFn K (m + 1) (idealHomog p) (max T₁ TP) : ℚ) := Nat.cast_nonneg _
      linarith
    · exact False.elim (Polynomial.leadingCoeff_ne_zero.mpr hP_ne h0)
    · exact hpos
  -- Upper bound via monic integral equations for each mk p (X j) over φ
  let μ : Fin m → Polynomial (MvPolynomial (Fin l) K) := fun j =>
    Classical.choose (hφ_int (Ideal.Quotient.mk p (X j)))
  have hμ_mon : ∀ j : Fin m, (μ j).Monic := fun j =>
    (Classical.choose_spec (hφ_int (Ideal.Quotient.mk p (X j)))).1
  have hμ_eval : ∀ j : Fin m, (μ j).eval₂ φ.toRingHom (Ideal.Quotient.mk p (X j)) = 0 := fun j =>
    (Classical.choose_spec (hφ_int (Ideal.Quotient.mk p (X j)))).2
  let e : Fin m → ℕ := fun j => (μ j).natDegree
  have he_pos : ∀ j : Fin m, 1 ≤ e j := by
    intro j
    by_contra hlt
    have h0 : (μ j).natDegree = 0 := by dsimp only [e] at hlt; omega
    have h1 : μ j = 1 := by
      have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
      have hlc : (μ j).coeff 0 = 1 := by
        have := (hμ_mon j).leadingCoeff
        rwa [Polynomial.leadingCoeff, h0] at this
      rw [hC, hlc, map_one]
    have hzero := hμ_eval j
    rw [h1, Polynomial.eval₂_one] at hzero
    exact one_ne_zero hzero
  let Cdeg : ℕ := (Finset.univ.sup fun j : Fin m =>
      (Finset.range (e j)).sup fun r => ((μ j).coeff r).totalDegree) + 1
  have hCdeg_pos : 0 < Cdeg := Nat.succ_pos _
  have hup : ∀ t : ℕ, hilbFn K (m + 1) (idealHomog p) t ≤
      (∏ j : Fin m, e j) * Nat.choose (Cdeg * t + l) l := by
    intro t
    rw [hilbFn_idealHomog_eq_finrank_map]
    let Idx := (omegaSet l (Cdeg * t)) × (∀ j : Fin m, Fin (e j))
    let gen : Idx → MvPolynomial (Fin m) K ⧸ p := fun ⟨u, v⟩ =>
      φ (MvPolynomial.monomial (expToFinsupp u.1) 1) *
        Ideal.Quotient.mk p (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j => (v j).val) 1)
    let Tmap : (Idx → K) →ₗ[K] (MvPolynomial (Fin m) K ⧸ p) :=
      { toFun := fun c => ∑ idx : Idx, c idx • gen idx
        map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun a c => by simp [mul_smul, Finset.smul_sum] }
    have hgen_mem : ∀ idx : Idx, gen idx ∈ LinearMap.range Tmap := fun idx =>
      ⟨fun z => if z = idx then 1 else 0, by
        dsimp only [Tmap, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single idx]
        · simp
        · intro b _ hne; simp [hne]
        · intro h; exact False.elim (h (Finset.mem_univ idx))⟩
    -- Strong induction tracking exact u-degree ≤ Cdeg * α.degree:
    let spanUp : ℕ → Submodule K (MvPolynomial (Fin m) K ⧸ p) := fun B =>
      Submodule.span K {x | ∃ (u : Fin l →₀ ℕ) (v : ∀ j : Fin m, Fin (e j)),
        u.degree ≤ B ∧
        x = φ (MvPolynomial.monomial u 1) *
          Ideal.Quotient.mk p (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j => (v j).val) 1)}
    have hspan_mul_φ : ∀ (B₁ B₂ : ℕ) (g : MvPolynomial (Fin l) K)
        (x : MvPolynomial (Fin m) K ⧸ p),
        g.totalDegree ≤ B₁ → x ∈ spanUp B₂ → φ g * x ∈ spanUp (B₁ + B₂) := by
      intro B₁ B₂ g x hg hx
      refine Submodule.span_induction
        (p := fun y _ => φ g * y ∈ spanUp (B₁ + B₂)) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨u, v, hu, rfl⟩
        rw [g.as_sum, map_sum, Finset.sum_mul]
        refine Submodule.sum_mem _ fun w hw => ?_
        rw [show MvPolynomial.monomial w (g.coeff w) =
            g.coeff w • MvPolynomial.monomial w (1 : K) by
              rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one],
          map_smul, smul_mul_assoc]
        refine Submodule.smul_mem _ _ ?_
        rw [← mul_assoc, ← map_mul, MvPolynomial.monomial_mul, one_mul]
        have hw_deg : w.degree ≤ B₁ := by
          rw [Finsupp.degree_apply]; exact (MvPolynomial.le_totalDegree hw).trans hg
        exact Submodule.subset_span ⟨w + u, v, by rw [map_add]; omega, rfl⟩
      · rw [mul_zero]; exact Submodule.zero_mem _
      · intro y₁ y₂ _ _ h1 h2; rw [mul_add]; exact Submodule.add_mem _ h1 h2
      · intro c y _ hy; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hy
    have hmon_in : ∀ (d : ℕ) (α : Fin m →₀ ℕ), α.degree = d →
        Ideal.Quotient.mk p (MvPolynomial.monomial α 1) ∈ spanUp (Cdeg * d) := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ihd =>
        intro α hαd
        by_cases hall : ∀ j : Fin m, α j < e j
        · let v : ∀ j : Fin m, Fin (e j) := fun j => ⟨α j, hall j⟩
          have hv_eq : Finsupp.equivFunOnFinite.symm (fun j => (v j).val) = α := by ext j; rfl
          refine Submodule.subset_span ⟨0, v, by simp, ?_⟩
          rw [hv_eq, MvPolynomial.monomial_zero', MvPolynomial.C_1, map_one φ, one_mul]
        · push Not at hall
          obtain ⟨j, hj⟩ := hall
          have hrel : (Ideal.Quotient.mk p (X j)) ^ (e j) =
              - ∑ r ∈ Finset.range (e j), φ ((μ j).coeff r) * (Ideal.Quotient.mk p (X j)) ^ r := by
            have hev := hμ_eval j
            rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at hev
            have htop : (μ j).coeff (e j) = 1 := (hμ_mon j).leadingCoeff
            rw [htop, map_one, one_mul] at hev
            exact eq_neg_of_add_eq_zero_right hev
          let α' : Fin m →₀ ℕ := α - Finsupp.single j (e j)
          have hα_split : α = Finsupp.single j (e j) + α' := by
            ext i
            simp only [α', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
              Finsupp.single_apply]
            by_cases hij : j = i
            · subst hij; simp; omega
            · simp [hij]
          have hα'_deg : e j + α'.degree = d := by
            have := congrArg Finsupp.degree hα_split
            rw [map_add, Finsupp.degree_single] at this
            omega
          have hmon_eq : Ideal.Quotient.mk p (MvPolynomial.monomial α 1) =
              (Ideal.Quotient.mk p (X j)) ^ (e j) * Ideal.Quotient.mk p (MvPolynomial.monomial α' 1) := by
            rw [← map_pow, ← map_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul,
              one_mul, ← hα_split]
          rw [hmon_eq, hrel]
          have hneg : (- ∑ r ∈ Finset.range (e j), φ ((μ j).coeff r) * (Ideal.Quotient.mk p (X j)) ^ r) *
              Ideal.Quotient.mk p (MvPolynomial.monomial α' 1) =
              - ((∑ r ∈ Finset.range (e j), φ ((μ j).coeff r) * (Ideal.Quotient.mk p (X j)) ^ r) *
                Ideal.Quotient.mk p (MvPolynomial.monomial α' 1)) := by ring
          rw [hneg, Finset.sum_mul]
          refine Submodule.neg_mem _ (Submodule.sum_mem _ fun r hr => ?_)
          have hr_lt : r < e j := Finset.mem_range.mp hr
          have hmul_eq : φ ((μ j).coeff r) * (Ideal.Quotient.mk p (X j)) ^ r *
              Ideal.Quotient.mk p (MvPolynomial.monomial α' 1) =
              φ ((μ j).coeff r) * Ideal.Quotient.mk p (MvPolynomial.monomial (Finsupp.single j r + α') 1) := by
            rw [mul_assoc, ← map_pow, ← map_mul, MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.monomial_mul, one_mul]
          rw [hmul_eq]
          have hdeg_r : (Finsupp.single j r + α').degree = r + α'.degree := by
            rw [map_add, Finsupp.degree_single]
          have hrec := ihd (r + α'.degree) (by omega) (Finsupp.single j r + α') hdeg_r
          have hcoeff_deg : ((μ j).coeff r).totalDegree ≤ Cdeg := by
            have h1 : ((μ j).coeff r).totalDegree ≤
                (Finset.range (e j)).sup fun s => ((μ j).coeff s).totalDegree :=
              Finset.le_sup (f := fun s => ((μ j).coeff s).totalDegree) hr
            have h2 : ((Finset.range (e j)).sup fun s => ((μ j).coeff s).totalDegree) ≤
                Finset.univ.sup fun k : Fin m =>
                  (Finset.range (e k)).sup fun s => ((μ k).coeff s).totalDegree :=
              Finset.le_sup (f := fun k : Fin m =>
                (Finset.range (e k)).sup fun s => ((μ k).coeff s).totalDegree) (Finset.mem_univ j)
            omega
          have hmul_mem := hspan_mul_φ Cdeg (Cdeg * (r + α'.degree)) ((μ j).coeff r) _ hcoeff_deg hrec
          have hle_B : Cdeg + Cdeg * (r + α'.degree) ≤ Cdeg * d := by
            have hstep : 1 + (r + α'.degree) ≤ d := by omega
            calc
              Cdeg + Cdeg * (r + α'.degree) = Cdeg * (1 + (r + α'.degree)) := by ring
              _ ≤ Cdeg * d := Nat.mul_le_mul_left Cdeg hstep
          exact Submodule.span_mono (by
            rintro _ ⟨u, v, hu, rfl⟩; exact ⟨u, v, hu.trans hle_B, rfl⟩) hmul_mem
    have hspan_le_range : spanUp (Cdeg * t) ≤ LinearMap.range Tmap := by
      rw [Submodule.span_le]
      rintro _ ⟨u, v, hu, rfl⟩
      have hu_lt : ∀ i : Fin l, u i < Cdeg * t + 1 := fun i => by
        have h1 : u i ≤ ∑ k : Fin l, u k :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        rw [← Finsupp.degree_eq_sum] at h1
        omega
      let a : Exponents l (Cdeg * t) := fun i => ⟨u i, hu_lt i⟩
      have ha_mem : a ∈ omegaSet l (Cdeg * t) := by
        simp only [omegaSet, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Finsupp.degree_eq_sum] at hu
        exact hu
      have ha_eq : expToFinsupp a = u := by ext i; exact expToFinsupp_apply a i
      have hge : gen (⟨a, ha_mem⟩, v) = φ (MvPolynomial.monomial u 1) *
          Ideal.Quotient.mk p (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j => (v j).val) 1) := by
        simp [gen, ha_eq]
      rw [← hge]
      exact hgen_mem (⟨a, ha_mem⟩, v)
    have hVp_le : (degLeSubmodule K m t).map (Ideal.Quotient.mkₐ K p).toLinearMap ≤
        LinearMap.range Tmap := by
      rintro _ ⟨g, hg, rfl⟩
      have hg_deg : g.totalDegree ≤ t := (mem_degLeSubmodule_iff g).mp hg
      rw [g.as_sum, map_sum]
      refine (LinearMap.range Tmap).sum_mem fun α hα => ?_
      rw [show MvPolynomial.monomial α (g.coeff α) =
          g.coeff α • MvPolynomial.monomial α (1 : K) by
            rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one],
        map_smul]
      refine (LinearMap.range Tmap).smul_mem _ ?_
      have hα_le : α.degree ≤ t := by
        rw [Finsupp.degree_apply]; exact (MvPolynomial.le_totalDegree hα).trans hg_deg
      have hin := hmon_in α.degree α rfl
      have hmono : spanUp (Cdeg * α.degree) ≤ spanUp (Cdeg * t) :=
        Submodule.span_mono fun _ ⟨u, v, hu, hx⟩ =>
          ⟨u, v, hu.trans (Nat.mul_le_mul_left Cdeg hα_le), hx⟩
      exact hspan_le_range (hmono hin)
    have hrn := LinearMap.finrank_range_add_finrank_ker Tmap
    rw [Module.finrank_pi] at hrn
    have hcard_idx : Fintype.card Idx = (∏ j : Fin m, e j) * Nat.choose (Cdeg * t + l) l := by
      rw [Fintype.card_prod, Fintype.card_coe, card_omegaSet, Fintype.card_pi]
      simp only [Fintype.card_fin]
      rw [Nat.mul_comm, Nat.add_comm l (Cdeg * t), Nat.choose_symm_add]
    have hle_fin : Module.finrank K ((degLeSubmodule K m t).map (Ideal.Quotient.mkₐ K p).toLinearMap) ≤
        Module.finrank K (LinearMap.range Tmap) :=
      Submodule.finrank_mono hVp_le
    omega
  -- Compare P ≤ C (∏ e j) * (risingChoose l).comp (C Cdeg * X)
  let Qup : Polynomial ℚ :=
    Polynomial.C ((∏ j : Fin m, e j : ℕ) : ℚ) *
      (risingChoose l).comp (Polynomial.C (Cdeg : ℚ) * Polynomial.X)
  have hup_poly : ∃ T : ℕ, ∀ t : ℕ, T ≤ t → P.eval (t : ℚ) ≤ Qup.eval (t : ℚ) := by
    refine ⟨TP, fun t ht => ?_⟩
    rw [← hTP t ht]
    have hev : Qup.eval (t : ℚ) = ((∏ j : Fin m, e j : ℕ) : ℚ) * (Nat.choose (Cdeg * t + l) l : ℚ) := by
      simp only [Qup, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
        Polynomial.eval_X, ← Nat.cast_mul, eval_risingChoose]
    rw [hev]
    exact_mod_cast hup t
  obtain ⟨-, hdeg_up, -⟩ := natDegree_le_and_leadingCoeff_le_of_eventually_le hP_lc_pos hup_poly
  have hprod_pos : 0 < ∏ j : Fin m, e j := Finset.prod_pos fun j _ => he_pos j
  have hQup_deg : Qup.natDegree = l := by
    have hCX_deg : (Polynomial.C (Cdeg : ℚ) * Polynomial.X).natDegree = 1 := by
      rw [Polynomial.natDegree_C_mul (Nat.cast_ne_zero.mpr (by omega)), Polynomial.natDegree_X]
    rw [Polynomial.natDegree_C_mul (Nat.cast_ne_zero.mpr (by omega)), Polynomial.natDegree_comp,
      natDegree_risingChoose, hCX_deg, mul_one]
  rw [hQup_deg] at hdeg_up
  have hP_deg_eq : P.natDegree = l := le_antisymm hdeg_up hl_le
  exact ⟨hP_ne, hP_lc_pos, by rw [hdim_l, hP_deg_eq]⟩

private noncomputable def primeDim {K : Type} [Field K] {m : ℕ}
    (p : Ideal (MvPolynomial (Fin m) K)) : ℕ :=
  (hilbPolyOfPrime p).natDegree

private noncomputable def primeDeg {K : Type} [Field K] {m : ℕ}
    (p : Ideal (MvPolynomial (Fin m) K)) (hp : p.IsPrime) : ℕ :=
  Classical.choose (nat_factorial_mul_leadingCoeff_of_nat_values
    (hilbPolyOfPrime_natDegree_eq_dim p hp).1
    (by
      obtain ⟨T, hT⟩ := hilbPolyOfPrime_spec p
      exact ⟨T, fun t ht => ⟨hilbFn K (m + 1) (idealHomog p) t, (hT t ht).symm⟩⟩))

private theorem primeDeg_pos {K : Type} [Field K] {m : ℕ}
    (p : Ideal (MvPolynomial (Fin m) K)) (hp : p.IsPrime) : 0 < primeDeg p hp :=
  (Classical.choose_spec (nat_factorial_mul_leadingCoeff_of_nat_values
    (hilbPolyOfPrime_natDegree_eq_dim p hp).1
    (by
      obtain ⟨T, hT⟩ := hilbPolyOfPrime_spec p
      exact ⟨T, fun t ht => ⟨hilbFn K (m + 1) (idealHomog p) t, (hT t ht).symm⟩⟩))).1

private theorem primeDeg_spec {K : Type} [Field K] {m : ℕ}
    (p : Ideal (MvPolynomial (Fin m) K)) (hp : p.IsPrime) :
    (hilbPolyOfPrime p).leadingCoeff * ((primeDim p).factorial : ℚ) = (primeDeg p hp : ℚ) :=
  (Classical.choose_spec (nat_factorial_mul_leadingCoeff_of_nat_values
    (hilbPolyOfPrime_natDegree_eq_dim p hp).1
    (by
      obtain ⟨T, hT⟩ := hilbPolyOfPrime_spec p
      exact ⟨T, fun t ht => ⟨hilbFn K (m + 1) (idealHomog p) t, (hT t ht).symm⟩⟩))).2

private theorem primeDeg_bot (K : Type) [Field K] (m : ℕ) :
    primeDeg (⊥ : Ideal (MvPolynomial (Fin m) K)) Ideal.isPrime_bot = 1 := by
  have hpoly : hilbPolyOfPrime (⊥ : Ideal (MvPolynomial (Fin m) K)) = risingChoose m := by
    apply hilbPolyOfPrime_eq_of_eventually
    refine ⟨0, fun t _ => ?_⟩
    rw [idealHomog_bot, hilbFn_bot_succ, eval_risingChoose, Nat.add_comm m t, Nat.choose_symm_add]
  have hspec := primeDeg_spec (⊥ : Ideal (MvPolynomial (Fin m) K)) Ideal.isPrime_bot
  unfold primeDim at hspec
  rw [hpoly, natDegree_risingChoose, leadingCoeff_risingChoose,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))] at hspec
  exact_mod_cast hspec.symm

private theorem primeDim_span_prime {K : Type} [Field K] {l : ℕ}
    {g : MvPolynomial (Fin l) K} (hg : Prime g) :
    ringKrullDim (MvPolynomial (Fin l) K ⧸ Ideal.span {g}) = ((l - 1 : ℕ) : WithBot ℕ∞) := by
  have hg_ne : g ≠ 0 := hg.ne_zero
  have hr_prime : (Ideal.span {g}).IsPrime := (Ideal.span_singleton_prime hg_ne).mpr hg
  have he_pos : 1 ≤ g.totalDegree := by
    by_contra hlt
    have h0 : g.totalDegree = 0 := by omega
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
    have hc_ne : g.coeff 0 ≠ 0 := fun hc => hg_ne (by rw [hC, hc, map_zero])
    exact hg.not_isUnit (by rw [hC]; exact (isUnit_iff_ne_zero.mpr hc_ne).map MvPolynomial.C)
  have hl_pos : 1 ≤ l := by
    by_contra hlt
    have hl0 : l = 0 := by omega
    subst hl0
    have h0 : g.totalDegree = 0 := by
      rw [MvPolynomial.totalDegree]
      refine le_antisymm (Finset.sup_le fun e _ => ?_) (Nat.zero_le _)
      have : e = 0 := Subsingleton.elim e 0
      subst this; simp
    omega
  set e := g.totalDegree
  have hhom_eq : idealHomog (Ideal.span {g}) = Ideal.span {homog e g} := by
    refine le_antisymm ?_ ((idealHomog (Ideal.span {g})).span_singleton_le_iff_mem.mpr
      ((homog_mem_idealHomog_iff le_rfl).mpr (Ideal.subset_span (Set.mem_singleton g))))
    intro F hF
    rw [← MvPolynomial.sum_homogeneousComponent F]
    refine (Ideal.span {homog e g}).sum_mem fun t _ => ?_
    have hmem : dehom K (homogeneousComponent t F) ∈ Ideal.span {g} := hF t
    rcases Ideal.mem_span_singleton.mp hmem with ⟨h, hh⟩
    by_cases hh0 : h = 0
    · rw [hh0, mul_zero] at hh
      have h0 : homogeneousComponent t F = 0 := by
        rw [← homog_dehom (MvPolynomial.homogeneousComponent_isHomogeneous t F), hh, homog_zero]
      rw [h0]; exact Submodule.zero_mem _
    · have hdeg_le : (g * h).totalDegree ≤ t := by
        rw [← hh]; exact totalDegree_dehom_le (MvPolynomial.homogeneousComponent_isHomogeneous t F)
      rw [MvPolynomial.totalDegree_mul_of_isDomain hg_ne hh0] at hdeg_le
      have hte : t = (t - e) + e := by omega
      have hcomp_eq : homogeneousComponent t F = homog (t - e) h * homog e g := by
        rw [← homog_dehom (MvPolynomial.homogeneousComponent_isHomogeneous t F), hh, mul_comm]
        conv_lhs => rw [hte]
        exact homog_mul (by omega : h.totalDegree ≤ t - e) le_rfl
      rw [hcomp_eq]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
  have hhom_ne : homog e g ≠ 0 := fun h0 => hg_ne (by rw [← dehom_homog (t := e) (f := g), h0, map_zero])
  have hcol_bot : (⊥ : Ideal (MvPolynomial (Fin (l + 1)) K)).colon {homog e g} = ⊥ := by
    ext r
    simp only [Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot, mul_eq_zero]
    exact ⟨fun h => h.resolve_right hhom_ne, fun h => Or.inl h⟩
  have hpoly : hilbPolyOfPrime (Ideal.span {g}) =
      risingChoose l - (risingChoose l).comp (Polynomial.X - Polynomial.C (e : ℚ)) := by
    apply hilbPolyOfPrime_eq_of_eventually
    refine ⟨e, fun t ht => ?_⟩
    have hstep := hilbFn_eq_add_colon (isHomogIdeal_bot (K := K) (n := l + 1))
      (homog_isHomogeneous (le_rfl : g.totalDegree ≤ e)) t
    rw [bot_sup_eq, hcol_bot, if_pos ht, ← hhom_eq, hilbFn_bot_succ, hilbFn_bot_succ] at hstep
    rw [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, ← Nat.cast_sub ht, eval_risingChoose, eval_risingChoose]
    have hcast : (Nat.choose (l + t) t : ℚ) =
        (hilbFn K (l + 1) (idealHomog (Ideal.span {g})) t : ℚ) +
        (Nat.choose (l + (t - e)) (t - e) : ℚ) := by
      exact_mod_cast hstep
    rw [Nat.add_comm t l, Nat.choose_symm_add, Nat.add_comm (t - e) l, Nat.choose_symm_add]
    linarith
  have hdeg_eq := (natDegree_and_leadingCoeff_sub_comp_sub_C
    (P := risingChoose l) (c := (e : ℚ)) (Nat.cast_ne_zero.mpr (by omega))
    (by rw [natDegree_risingChoose]; exact hl_pos)).1
  rw [natDegree_risingChoose] at hdeg_eq
  have hdim := (hilbPolyOfPrime_natDegree_eq_dim (Ideal.span {g}) hr_prime).2.2
  rw [hpoly, hdeg_eq] at hdim
  exact hdim

private theorem height_one_principal_under_ringHom {R B : Type} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [UniqueFactorizationMonoid R] [CommRing B] [IsDomain B] [IsNoetherianRing B]
    (f : R →+* B) (hf_inj : Function.Injective f) (hf_int : f.IsIntegral)
    (Q : Ideal B) [Q.IsPrime] (hQ_ne : Q ≠ ⊥) (hQ_ht : Q.height ≤ 1) :
    (Q.comap f).IsPrincipal ∧ Q.comap f ≠ ⊥ := by
  letI : Algebra R B := f.toAlgebra
  haveI : FaithfulSMul R B := (faithfulSMul_iff_algebraMap_injective R B).mpr hf_inj
  haveI : Algebra.IsIntegral R B := ⟨hf_int⟩
  have hr_prime : (Q.under R).IsPrime := Ideal.comap_isPrime (algebraMap R B) Q
  haveI : (Q.under R).IsPrime := hr_prime
  have hbot_lt_Q : (⊥ : Ideal B) < Q := bot_lt_iff_ne_bot.mpr hQ_ne
  have hbot_lt_r : (⊥ : Ideal B).comap (algebraMap R B) < Q.comap (algebraMap R B) :=
    Ideal.IsIntegral.comap_lt_comap hbot_lt_Q
  have hker_bot : (⊥ : Ideal B).comap (algebraMap R B) = ⊥ := by
    rw [← RingHom.ker_eq_comap_bot, ← RingHom.injective_iff_ker_eq_bot]
    exact FaithfulSMul.algebraMap_injective R B
  have hr_ne : Q.under R ≠ ⊥ := by
    rw [Ideal.under_def]
    intro h0; rw [hker_bot, h0] at hbot_lt_r; exact lt_irrefl _ hbot_lt_r
  have hr_ht_ne : (Q.under R).height ≠ 0 := by
    intro h0; exact hr_ne (Ideal.height_eq_zero_iff_eq_bot.mp h0)
  have hr_ht_le : (Q.under R).height ≤ 1 := by
    have heq := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (Q.under R) Q
    exact (le_self_add.trans_eq heq.symm).trans hQ_ht
  have hr_ht_one : (Q.under R).height = 1 :=
    le_antisymm hr_ht_le (Order.one_le_iff_ne_zero.mpr hr_ht_ne)
  exact ⟨UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hr_ht_one, hr_ne⟩

private theorem primeDim_minimalPrime_drop {K : Type} [Field K] {m : ℕ}
    {p q : Ideal (MvPolynomial (Fin m) K)} {f : MvPolynomial (Fin m) K}
    (hp : p.IsPrime) (hf : f ∉ p) (hq : q ∈ (p ⊔ Ideal.span {f}).minimalPrimes) :
    primeDim q = primeDim p - 1 := by
  haveI : p.IsPrime := hp
  have hq_prime : q.IsPrime := hq.isPrime
  haveI : q.IsPrime := hq_prime
  have hpq : p ≤ q := le_sup_left.trans hq.le
  have hfq : f ∈ q := q.span_singleton_le_iff_mem.mp (le_sup_right.trans hq.le)
  set B := MvPolynomial (Fin m) K ⧸ p
  haveI : IsDomain B := Ideal.Quotient.isDomain p
  obtain ⟨l, _, φ, hφ_inj, hφ_int⟩ := exists_integral_inj_algHom_of_quotient p hp.ne_top
  have hl_eq : l = primeDim p := by
    have h1 : ringKrullDim B = (l : WithBot ℕ∞) := by
      rw [ringKrullDim_eq_of_ringHom_isIntegral_of_injective φ.toRingHom hφ_inj hφ_int,
        ringKrullDim_mvPolynomial_field]
    have h2 : ringKrullDim B = (primeDim p : WithBot ℕ∞) :=
      (hilbPolyOfPrime_natDegree_eq_dim p hp).2.2
    have h3 : (l : WithBot ℕ∞) = (primeDim p : WithBot ℕ∞) := h1.symm.trans h2
    exact_mod_cast h3
  set P := MvPolynomial (Fin l) K
  let Q : Ideal B := q.map (Ideal.Quotient.mk p)
  have hQ_prime : Q.IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  haveI : Q.IsPrime := hQ_prime
  have hQ_ne : Q ≠ ⊥ := by
    intro h0
    have hmem : Ideal.Quotient.mk p f ∈ Q := Ideal.mem_map_of_mem _ hfq
    rw [h0, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hmem
    exact hf hmem
  have hQ_ht : Q.height ≤ 1 := Ideal.map_height_le_one_of_mem_minimalPrimes hq
  obtain ⟨hr_princ, hr_ne⟩ := height_one_principal_under_ringHom φ.toRingHom hφ_inj hφ_int Q hQ_ne hQ_ht
  obtain ⟨g, hg_span⟩ := hr_princ
  set r : Ideal P := Q.comap φ.toRingHom
  change r = Ideal.span {g} at hg_span
  have hr_prime : r.IsPrime := Ideal.comap_isPrime φ.toRingHom Q
  have hg_ne : g ≠ 0 := fun h0 => hr_ne (by rw [hg_span, h0, Ideal.span_singleton_zero])
  have hg_prime : Prime g := (Ideal.span_singleton_prime hg_ne).mp (hg_span ▸ hr_prime)
  -- Induced injective integral map P ⧸ r →+* B ⧸ Q
  let ψ : P ⧸ r →+* B ⧸ Q :=
    Ideal.Quotient.lift r ((Ideal.Quotient.mk Q).comp φ.toRingHom) fun a ha => by
      simp only [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact ha
  have hψ_inj : Function.Injective ψ := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro x hx
    rcases Ideal.Quotient.mk_surjective x with ⟨a, rfl⟩
    rw [Ideal.Quotient.lift_mk, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have hψ_int : ψ.IsIntegral := by
    intro y
    rcases Ideal.Quotient.mk_surjective y with ⟨b, rfl⟩
    obtain ⟨μ, hμ_mon, hμ_eval⟩ := hφ_int b
    refine ⟨μ.map (Ideal.Quotient.mk r), hμ_mon.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : ψ.comp (Ideal.Quotient.mk r) = (Ideal.Quotient.mk Q).comp φ.toRingHom := by
      apply RingHom.ext; intro a; rfl
    rw [hcomp, ← Polynomial.hom_eval₂, hμ_eval, map_zero]
  have hdim_q : ringKrullDim (MvPolynomial (Fin m) K ⧸ q) = ((l - 1 : ℕ) : WithBot ℕ∞) := by
    have h1 : ringKrullDim (B ⧸ Q) = ringKrullDim (MvPolynomial (Fin m) K ⧸ q) :=
      ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hpq)
    have h2 : ringKrullDim (B ⧸ Q) = ringKrullDim (P ⧸ r) :=
      ringKrullDim_eq_of_ringHom_isIntegral_of_injective (R := P ⧸ r) (S := B ⧸ Q) ψ hψ_inj hψ_int
    have h3 : ringKrullDim (P ⧸ r) = ((l - 1 : ℕ) : WithBot ℕ∞) := by
      change ringKrullDim (MvPolynomial (Fin l) K ⧸ r) = ((l - 1 : ℕ) : WithBot ℕ∞)
      rw [hg_span]
      exact primeDim_span_prime hg_prime
    exact h1.symm.trans (h2.trans h3)
  have hdim_q' : ringKrullDim (MvPolynomial (Fin m) K ⧸ q) = (primeDim q : WithBot ℕ∞) :=
    (hilbPolyOfPrime_natDegree_eq_dim q hq_prime).2.2
  have heq : (primeDim q : WithBot ℕ∞) = ((l - 1 : ℕ) : WithBot ℕ∞) := hdim_q'.symm.trans hdim_q
  have hnat : primeDim q = l - 1 := by exact_mod_cast heq
  rw [hnat, hl_eq]

/-! ### Section 5D: Bézout Bound and Lachaud–Rolland Point Bound -/

private noncomputable def minPrimesFinset {K : Type} [Field K] {m : ℕ}
    (I : Ideal (MvPolynomial (Fin m) K)) : Finset (Ideal (MvPolynomial (Fin m) K)) :=
  (Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial (Fin m) K) I).toFinset

private theorem mem_minPrimesFinset {K : Type} [Field K] {m : ℕ}
    {I p : Ideal (MvPolynomial (Fin m) K)} :
    p ∈ minPrimesFinset I ↔ p ∈ I.minimalPrimes :=
  Set.Finite.mem_toFinset _

private noncomputable def idealDegSum {K : Type} [Field K] {m : ℕ}
    (S : Finset (Ideal (MvPolynomial (Fin m) K))) : ℕ := by
  classical
  exact ∑ q ∈ S, if hq : q.IsPrime then primeDeg q hq else 0

private theorem bezout_step {K : Type} [Field K] {m d : ℕ} (hd : 1 ≤ d)
    (p : Ideal (MvPolynomial (Fin m) K)) (hp : p.IsPrime)
    (f : MvPolynomial (Fin m) K) (hf_deg : f.totalDegree ≤ d) :
    idealDegSum (minPrimesFinset (p ⊔ Ideal.span {f})) ≤ d * primeDeg p hp := by
  classical
  set S := minPrimesFinset (p ⊔ Ideal.span {f})
  by_cases hfp : f ∈ p
  · have hsup : p ⊔ Ideal.span {f} = p := sup_eq_left.mpr (p.span_singleton_le_iff_mem.mpr hfp)
    have hS : S = {p} := by
      ext q
      rw [mem_minPrimesFinset, hsup, @Ideal.minimalPrimes_eq_subsingleton_self _ _ p hp,
        Set.mem_singleton_iff, Finset.mem_singleton]
    unfold idealDegSum
    rw [hS, Finset.sum_singleton, dif_pos hp]
    exact Nat.le_mul_of_pos_left _ (by omega)
  · by_cases he0 : f.totalDegree = 0
    · have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp he0
      have hc_ne : f.coeff 0 ≠ 0 := fun h => hfp (by rw [hC, h, map_zero]; exact p.zero_mem)
      have htop : p ⊔ Ideal.span {f} = ⊤ :=
        Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton f)))
          (by rw [hC]; exact (isUnit_iff_ne_zero.mpr hc_ne).map MvPolynomial.C)
      have hS : S = ∅ := by
        ext q
        simp [S, mem_minPrimesFinset, htop, Ideal.minimalPrimes_top]
      unfold idealDegSum
      rw [hS, Finset.sum_empty]
      exact Nat.zero_le _
    · by_cases hl0 : primeDim p = 0
      · haveI : p.IsPrime := hp
        haveI : IsDomain (MvPolynomial (Fin m) K ⧸ p) := Ideal.Quotient.isDomain p
        have hdim0 : ringKrullDim (MvPolynomial (Fin m) K ⧸ p) = 0 := by
          have := (hilbPolyOfPrime_natDegree_eq_dim p hp).2.2
          change ringKrullDim (MvPolynomial (Fin m) K ⧸ p) = (primeDim p : WithBot ℕ∞) at this
          rwa [hl0, Nat.cast_zero] at this
        haveI : Ring.KrullDimLE 0 (MvPolynomial (Fin m) K ⧸ p) :=
          ringKrullDimZero_iff_ringKrullDim_eq_zero.mpr hdim0
        have hp_max : p.IsMaximal :=
          (Ideal.Quotient.maximal_ideal_iff_isField_quotient p).mpr Ring.KrullDimLE.isField_of_isDomain
        have htop : p ⊔ Ideal.span {f} = ⊤ := by
          by_contra hne
          have heq := hp_max.eq_of_le hne le_sup_left
          exact hfp (heq ▸ Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton f)))
        have hS : S = ∅ := by
          ext q; simp [S, mem_minPrimesFinset, htop, Ideal.minimalPrimes_top]
        unfold idealDegSum
        rw [hS, Finset.sum_empty]
        exact Nat.zero_le _
      · -- Main case: f ∉ p, e = f.totalDegree ≥ 1, l = primeDim p ≥ 1
        by_cases hSemp : S = ∅
        · unfold idealDegSum; rw [hSemp, Finset.sum_empty]; exact Nat.zero_le _
        have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSemp
        set e := f.totalDegree
        set l := primeDim p
        have he_pos : 1 ≤ e := Nat.pos_of_ne_zero he0
        have hl_pos : 1 ≤ l := Nat.pos_of_ne_zero hl0
        set J : Ideal (MvPolynomial (Fin (m + 1)) K) :=
          idealHomog p ⊔ Ideal.span {homog e f}
        have hJ_hom : IsHomogIdeal J :=
          isHomogIdeal_sup (idealHomog_isHomog p) (isHomogIdeal_span_singleton (homog_isHomogeneous le_rfl))
        have hph_prime : (idealHomog p).IsPrime := idealHomog_isPrime hp
        have hhf_not : homog e f ∉ idealHomog p := fun h => hfp ((homog_mem_idealHomog_iff le_rfl).mp h)
        have hcol : (idealHomog p).colon {homog e f} = idealHomog p := by
          ext r
          rw [Submodule.mem_colon_singleton, smul_eq_mul]
          exact ⟨fun h => (hph_prime.mem_or_mem h).resolve_right hhf_not, fun h => (idealHomog p).mul_mem_right _ h⟩
        obtain ⟨L, hL_all, hL_prod, hL_hilb⟩ := exists_homog_prime_chain (m + 1) J hJ_hom
        -- Pick an index in L for each q ∈ S
        have hex_idx : ∀ q : S, ∃ i : Fin L.length, (L.get i).1 = idealHomog q.1 := by
          intro ⟨q, hqS⟩
          have hq_min : q ∈ (p ⊔ Ideal.span {f}).minimalPrimes := mem_minPrimesFinset.mp hqS
          have hqh_min : idealHomog q ∈ J.minimalPrimes := idealHomog_mem_minimalPrimes hq_min
          obtain ⟨a, ha⟩ := mem_chain_of_mem_minimalPrimes hL_all hL_prod hqh_min
          obtain ⟨i, hi⟩ := List.mem_iff_get.mp ha
          exact ⟨i, congrArg Prod.fst hi⟩
        let idxOf : S → Fin L.length := fun q => Classical.choose (hex_idx q)
        have hidx_eq : ∀ q : S, (L.get (idxOf q)).1 = idealHomog q.1 := fun q =>
          Classical.choose_spec (hex_idx q)
        have hidx_inj : Function.Injective idxOf := by
          intro q₁ q₂ h
          have h1 := hidx_eq q₁
          have h2 := hidx_eq q₂
          rw [h] at h1
          exact Subtype.ext (idealHomog_injective (h1.symm.trans h2))
        let shiftOf : S → ℕ := fun q => (L.get (idxOf q)).2
        -- Sum over q ∈ S is bounded by hilbFn J t for every t
        have hsum_le_J : ∀ t : ℕ,
            ∑ q : S, (if shiftOf q ≤ t then hilbFn K (m + 1) (idealHomog q.1) (t - shiftOf q) else 0) ≤
              hilbFn K (m + 1) J t := by
          intro t
          rw [hL_hilb t]
          let gL : Fin L.length → ℕ := fun i =>
            if (L.get i).2 ≤ t then hilbFn K (m + 1) (L.get i).1 (t - (L.get i).2) else 0
          have hlist_eq : (L.map fun Pa => if Pa.2 ≤ t then hilbFn K (m + 1) Pa.1 (t - Pa.2) else 0).sum =
              ∑ i : Fin L.length, gL i := by
            rw [← List.sum_ofFn]
            congr 1
            refine List.ext_get (by simp) fun i h1 h2 => ?_
            simp [gL]
          rw [hlist_eq]
          calc
            ∑ q : S, (if shiftOf q ≤ t then hilbFn K (m + 1) (idealHomog q.1) (t - shiftOf q) else 0)
                = ∑ q : S, gL (idxOf q) := Finset.sum_congr rfl fun q _ => by
                  simp only [gL, shiftOf, hidx_eq q]
            _ = ∑ i ∈ Finset.univ.image idxOf, gL i :=
                  (Finset.sum_image fun _ _ _ _ h => hidx_inj h).symm
            _ ≤ ∑ i : Fin L.length, gL i :=
                  Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        -- Build LHS and RHS polynomials in ℚ[X]
        let Plhs : Polynomial ℚ :=
          ∑ q : S, (hilbPolyOfPrime q.1).comp (Polynomial.X - Polynomial.C (shiftOf q : ℚ))
        let Prhs : Polynomial ℚ :=
          hilbPolyOfPrime p - (hilbPolyOfPrime p).comp (Polynomial.X - Polynomial.C (e : ℚ))
        -- Establish Plhs.eval t ≤ Prhs.eval t for all sufficiently large t
        have hTq : ∀ q : S, ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
            (hilbFn K (m + 1) (idealHomog q.1) t : ℚ) = (hilbPolyOfPrime q.1).eval (t : ℚ) :=
          fun q => hilbPolyOfPrime_spec q.1
        obtain ⟨Tp, hTp⟩ := hilbPolyOfPrime_spec p
        let Tbig : ℕ := max (Tp + e)
          (Finset.univ.sup fun q : S => Classical.choose (hTq q) + shiftOf q)
        have hpoly_le : ∃ T : ℕ, ∀ t : ℕ, T ≤ t → Plhs.eval (t : ℚ) ≤ Prhs.eval (t : ℚ) := by
          refine ⟨Tbig, fun t ht => ?_⟩
          have ht_pe : Tp + e ≤ t := (le_max_left _ _).trans ht
          have he_le : e ≤ t := by omega
          have hJ_step := hilbFn_eq_add_colon (idealHomog_isHomog p) (homog_isHomogeneous (le_rfl : f.totalDegree ≤ e)) t
          rw [hcol, if_pos he_le] at hJ_step
          have hJ_eval : (hilbFn K (m + 1) J t : ℚ) = Prhs.eval (t : ℚ) := by
            have hcast : (hilbFn K (m + 1) (idealHomog p) t : ℚ) =
                (hilbFn K (m + 1) J t : ℚ) + (hilbFn K (m + 1) (idealHomog p) (t - e) : ℚ) := by
              exact_mod_cast hJ_step
            rw [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
              Polynomial.eval_C, show (t : ℚ) - (e : ℚ) = ((t - e : ℕ) : ℚ) by rw [Nat.cast_sub he_le],
              ← hTp t (by omega), ← hTp (t - e) (by omega)]
            linarith
          have hL_eval : Plhs.eval (t : ℚ) =
              (∑ q : S, (if shiftOf q ≤ t then hilbFn K (m + 1) (idealHomog q.1) (t - shiftOf q) else 0) : ℕ) := by
            rw [Polynomial.eval_finsetSum, Nat.cast_sum]
            refine Finset.sum_congr rfl fun q _ => ?_
            have hq_le : Classical.choose (hTq q) + shiftOf q ≤ t :=
              (Finset.le_sup (f := fun r : S => Classical.choose (hTq r) + shiftOf r)
                (Finset.mem_univ q)).trans ((le_max_right _ _).trans ht)
            have hsh : shiftOf q ≤ t := by omega
            rw [if_pos hsh, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
              Polynomial.eval_C,
              show (t : ℚ) - (shiftOf q : ℚ) = ((t - shiftOf q : ℕ) : ℚ) by rw [Nat.cast_sub hsh],
              Classical.choose_spec (hTq q) (t - shiftOf q) (by omega)]
          rw [hL_eval, ← hJ_eval]
          exact_mod_cast hsum_le_J t
        -- Compute natDegree and leadingCoeff of Plhs and Prhs
        have hq_dim : ∀ q : S, primeDim q.1 = l - 1 := fun q =>
          primeDim_minimalPrime_drop hp hfp (mem_minPrimesFinset.mp q.2)
        have hq_comp_deg : ∀ q : S,
            ((hilbPolyOfPrime q.1).comp (Polynomial.X - Polynomial.C (shiftOf q : ℚ))).natDegree = l - 1 := by
          intro q
          have hdeg1 : (Polynomial.X - Polynomial.C (shiftOf q : ℚ)).natDegree = 1 := by
            rw [sub_eq_add_neg, ← map_neg]; exact Polynomial.natDegree_X_add_C _
          rw [Polynomial.natDegree_comp, hdeg1, mul_one]
          exact hq_dim q
        have hq_comp_lc : ∀ q : S,
            ((hilbPolyOfPrime q.1).comp (Polynomial.X - Polynomial.C (shiftOf q : ℚ))).leadingCoeff =
              (hilbPolyOfPrime q.1).leadingCoeff := by
          intro q
          have hmon : (Polynomial.X - Polynomial.C (shiftOf q : ℚ)).Monic :=
            Polynomial.monic_X_sub_C _
          have hdeg1 : (Polynomial.X - Polynomial.C (shiftOf q : ℚ)).natDegree ≠ 0 := by
            rw [sub_eq_add_neg, ← map_neg, Polynomial.natDegree_X_add_C]; omega
          rw [Polynomial.leadingCoeff_comp hdeg1, hmon.leadingCoeff, one_pow, mul_one]
        have hPlhs_coeff_top : Plhs.coeff (l - 1) = ∑ q : S, (hilbPolyOfPrime q.1).leadingCoeff := by
          rw [Polynomial.finsetSum_coeff]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [← hq_comp_deg q, Polynomial.coeff_natDegree, hq_comp_lc q]
        have hPlhs_coeff_pos : 0 < Plhs.coeff (l - 1) := by
          rw [hPlhs_coeff_top]
          haveI : Nonempty S := hSne.to_subtype
          exact Finset.sum_pos (fun q _ =>
            (hilbPolyOfPrime_natDegree_eq_dim q.1 (mem_minPrimesFinset.mp q.2).isPrime).2.1)
            Finset.univ_nonempty
        have hPlhs_deg : Plhs.natDegree = l - 1 := by
          refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (ne_of_gt hPlhs_coeff_pos))
          exact Polynomial.natDegree_sum_le_of_forall_le Finset.univ
            (fun q : S => (hilbPolyOfPrime q.1).comp (Polynomial.X - Polynomial.C (shiftOf q : ℚ)))
            (fun q _ => (hq_comp_deg q).le)
        have hPlhs_lc : Plhs.leadingCoeff = ∑ q : S, (hilbPolyOfPrime q.1).leadingCoeff := by
          rw [Polynomial.leadingCoeff, hPlhs_deg, hPlhs_coeff_top]
        have hPlhs_lc_pos : 0 < Plhs.leadingCoeff := by
          rw [hPlhs_lc, ← hPlhs_coeff_top]; exact hPlhs_coeff_pos
        have hl_def : (hilbPolyOfPrime p).natDegree = l := rfl
        have hPrhs_info := natDegree_and_leadingCoeff_sub_comp_sub_C
          (P := hilbPolyOfPrime p) (c := (e : ℚ)) (Nat.cast_ne_zero.mpr (by omega)) hl_pos
        rw [hl_def] at hPrhs_info
        change Prhs.natDegree = l - 1 ∧
          Prhs.leadingCoeff = (l : ℚ) * (e : ℚ) * (hilbPolyOfPrime p).leadingCoeff at hPrhs_info
        have hlc_le : Plhs.leadingCoeff ≤ Prhs.leadingCoeff :=
          (natDegree_le_and_leadingCoeff_le_of_eventually_le hPlhs_lc_pos hpoly_le).2.2
            (by rw [hPlhs_deg, hPrhs_info.1])
        -- Multiply both sides by (l - 1)! > 0 to get the ℕ inequality
        have hfac_pos : (0 : ℚ) < ((l - 1).factorial : ℚ) :=
          Nat.cast_pos.mpr (Nat.factorial_pos (l - 1))
        have hmul_le : Plhs.leadingCoeff * ((l - 1).factorial : ℚ) ≤
            Prhs.leadingCoeff * ((l - 1).factorial : ℚ) :=
          mul_le_mul_of_nonneg_right hlc_le hfac_pos.le
        have hL_nat : Plhs.leadingCoeff * ((l - 1).factorial : ℚ) =
            (idealDegSum S : ℚ) := by
          rw [hPlhs_lc, Finset.sum_mul]
          unfold idealDegSum
          rw [Nat.cast_sum, ← Finset.sum_coe_sort S]
          refine Finset.sum_congr rfl fun q _ => ?_
          have hqp : q.1.IsPrime := (mem_minPrimesFinset.mp q.2).isPrime
          rw [dif_pos hqp, ← hq_dim q]
          exact primeDeg_spec q.1 hqp
        have hR_nat : Prhs.leadingCoeff * ((l - 1).factorial : ℚ) =
            ((e * primeDeg p hp : ℕ) : ℚ) := by
          rw [hPrhs_info.2]
          have hfac_l : (l.factorial : ℚ) = (l : ℚ) * ((l - 1).factorial : ℚ) := by
            have hl1 : l = (l - 1) + 1 := by omega
            conv_lhs => rw [hl1, Nat.factorial_succ]
            rw [← hl1]; push_cast; ring
          have hps := primeDeg_spec p hp
          change (hilbPolyOfPrime p).leadingCoeff * (l.factorial : ℚ) = (primeDeg p hp : ℚ) at hps
          rw [Nat.cast_mul, ← hps, hfac_l]
          ring
        rw [hL_nat, hR_nat] at hmul_le
        have hnat_le : idealDegSum S ≤ e * primeDeg p hp := by exact_mod_cast hmul_le
        exact hnat_le.trans (Nat.mul_le_mul_right _ hf_deg)

private theorem cumulative_bezout {K : Type} [Field K] {m d : ℕ} (hd : 1 ≤ d) :
    ∀ (r : ℕ) (f : Fin r → MvPolynomial (Fin m) K),
      (∀ i : Fin r, (f i).totalDegree ≤ d) →
      idealDegSum (minPrimesFinset (Ideal.span (Set.range f))) ≤ d ^ r
  | 0, f, _ => by
    have hspan : Ideal.span (Set.range f) = ⊥ := by
      rw [Set.range_eq_empty, Ideal.span_empty]
    have hS : minPrimesFinset (⊥ : Ideal (MvPolynomial (Fin m) K)) = {⊥} := by
      ext q
      rw [mem_minPrimesFinset]
      change q ∈ minimalPrimes (MvPolynomial (Fin m) K) ↔ q ∈ ({⊥} : Finset _)
      rw [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff, Finset.mem_singleton]
    rw [hspan, hS]
    unfold idealDegSum
    rw [Finset.sum_singleton, dif_pos Ideal.isPrime_bot, primeDeg_bot, pow_zero]
  | r + 1, f, hf_deg => by
    classical
    let f' : Fin r → MvPolynomial (Fin m) K := fun i => f i.castSucc
    let I' : Ideal (MvPolynomial (Fin m) K) := Ideal.span (Set.range f')
    let g : MvPolynomial (Fin m) K := f (Fin.last r)
    have hI_eq : Ideal.span (Set.range f) = I' ⊔ Ideal.span {g} := by
      rw [← Ideal.span_union]
      congr 1
      ext x
      simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff, f', g]
      constructor
      · rintro ⟨i, rfl⟩
        refine Fin.lastCases (Or.inr rfl) (fun j => Or.inl ⟨j, rfl⟩) i
      · rintro (⟨j, rfl⟩ | rfl)
        · exact ⟨j.castSucc, rfl⟩
        · exact ⟨Fin.last r, rfl⟩
    have hsub : minPrimesFinset (I' ⊔ Ideal.span {g}) ⊆
        (minPrimesFinset I').biUnion fun p => minPrimesFinset (p ⊔ Ideal.span {g}) := by
      intro q hq
      rw [mem_minPrimesFinset] at hq
      haveI : q.IsPrime := hq.isPrime
      have hI'q : I' ≤ q := le_sup_left.trans hq.le
      obtain ⟨p, hp_min, hpq⟩ := Ideal.exists_minimalPrimes_le hI'q
      refine Finset.mem_biUnion.mpr ⟨p, mem_minPrimesFinset.mpr hp_min, mem_minPrimesFinset.mpr ?_⟩
      refine ⟨⟨hq.isPrime, sup_le hpq (le_sup_right.trans hq.le)⟩, ?_⟩
      rintro P ⟨hP_prime, hP_sup⟩ hPq
      exact hq.2 ⟨hP_prime, sup_le (hp_min.le.trans (le_sup_left.trans hP_sup))
        (le_sup_right.trans hP_sup)⟩ hPq
    have hdeg_f' : ∀ i : Fin r, (f' i).totalDegree ≤ d := fun i => hf_deg i.castSucc
    have ih := cumulative_bezout hd r f' hdeg_f'
    rw [hI_eq]
    calc
      idealDegSum (minPrimesFinset (I' ⊔ Ideal.span {g}))
          ≤ idealDegSum ((minPrimesFinset I').biUnion fun p => minPrimesFinset (p ⊔ Ideal.span {g})) := by
            unfold idealDegSum
            exact Finset.sum_le_sum_of_subset hsub
      _ ≤ ∑ p ∈ minPrimesFinset I', idealDegSum (minPrimesFinset (p ⊔ Ideal.span {g})) := by
            unfold idealDegSum
            refine Finset.induction_on (minPrimesFinset I') (by simp) fun a s ha ihs => ?_
            rw [Finset.biUnion_insert, Finset.sum_insert ha]
            have hun : ∑ q ∈ minPrimesFinset (a ⊔ Ideal.span {g}) ∪
                  s.biUnion (fun p => minPrimesFinset (p ⊔ Ideal.span {g})),
                  (if hq : q.IsPrime then primeDeg q hq else 0) ≤
                (∑ q ∈ minPrimesFinset (a ⊔ Ideal.span {g}),
                  if hq : q.IsPrime then primeDeg q hq else 0) +
                (∑ q ∈ s.biUnion (fun p => minPrimesFinset (p ⊔ Ideal.span {g})),
                  if hq : q.IsPrime then primeDeg q hq else 0) := by
              have h := Finset.sum_union_inter
                (s₁ := minPrimesFinset (a ⊔ Ideal.span {g}))
                (s₂ := s.biUnion (fun p => minPrimesFinset (p ⊔ Ideal.span {g})))
                (f := fun q => if hq : q.IsPrime then primeDeg q hq else 0)
              omega
            exact hun.trans (Nat.add_le_add_left ihs _)
      _ ≤ ∑ p ∈ minPrimesFinset I', d * (if hp : p.IsPrime then primeDeg p hp else 0) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpp : p.IsPrime := (mem_minPrimesFinset.mp hp).isPrime
            rw [dif_pos hpp]
            exact bezout_step hd p hpp g (hf_deg (Fin.last r))
      _ = d * idealDegSum (minPrimesFinset I') := (Finset.mul_sum _ _ _).symm
      _ ≤ d * d ^ r := Nat.mul_le_mul_left d ih
      _ = d ^ (r + 1) := (pow_succ' d r).symm

private noncomputable def zeroLocus {K : Type} [Field K] [Fintype K] {m : ℕ}
    (I : Ideal (MvPolynomial (Fin m) K)) : Finset (Fin m → K) := by
  classical
  exact Finset.univ.filter fun x => ∀ g ∈ I, MvPolynomial.eval x g = 0

private theorem card_zeroLocus_prime_le {K : Type} [Field K] [Fintype K] {m : ℕ} :
    ∀ (l : ℕ) (p : Ideal (MvPolynomial (Fin m) K)) (hp : p.IsPrime),
      primeDim p ≤ l → (zeroLocus p).card ≤ primeDeg p hp * (Fintype.card K) ^ l
  | 0, p, hp, hdim => by
    classical
    haveI : p.IsPrime := hp
    haveI : IsDomain (MvPolynomial (Fin m) K ⧸ p) := Ideal.Quotient.isDomain p
    have hl0 : primeDim p = 0 := Nat.eq_zero_of_le_zero hdim
    have hdim0 : ringKrullDim (MvPolynomial (Fin m) K ⧸ p) = 0 := by
      have := (hilbPolyOfPrime_natDegree_eq_dim p hp).2.2
      change ringKrullDim (MvPolynomial (Fin m) K ⧸ p) = (primeDim p : WithBot ℕ∞) at this
      rwa [hl0, Nat.cast_zero] at this
    haveI : Ring.KrullDimLE 0 (MvPolynomial (Fin m) K ⧸ p) :=
      ringKrullDimZero_iff_ringKrullDim_eq_zero.mpr hdim0
    have hp_max : p.IsMaximal :=
      (Ideal.Quotient.maximal_ideal_iff_isField_quotient p).mpr Ring.KrullDimLE.isField_of_isDomain
    have hcard_le1 : (zeroLocus p).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun x hx y hy => ?_
      have hpx : p ≤ RingHom.ker (MvPolynomial.eval x) := fun g hg =>
        (Finset.mem_filter.mp hx).2 g hg
      have hpy : p ≤ RingHom.ker (MvPolynomial.eval y) := fun g hg =>
        (Finset.mem_filter.mp hy).2 g hg
      have hx_ne : RingHom.ker (MvPolynomial.eval x) ≠ ⊤ := fun htop => by
        have h1 : (1 : MvPolynomial (Fin m) K) ∈ RingHom.ker (MvPolynomial.eval x) :=
          htop ▸ Submodule.mem_top
        rw [RingHom.mem_ker, map_one] at h1
        exact one_ne_zero h1
      have hy_ne : RingHom.ker (MvPolynomial.eval y) ≠ ⊤ := fun htop => by
        have h1 : (1 : MvPolynomial (Fin m) K) ∈ RingHom.ker (MvPolynomial.eval y) :=
          htop ▸ Submodule.mem_top
        rw [RingHom.mem_ker, map_one] at h1
        exact one_ne_zero h1
      have hpeq_x : p = RingHom.ker (MvPolynomial.eval x) := hp_max.eq_of_le hx_ne hpx
      have hpeq_y : p = RingHom.ker (MvPolynomial.eval y) := hp_max.eq_of_le hy_ne hpy
      funext j
      have hmem : X j - C (x j) ∈ RingHom.ker (MvPolynomial.eval y) := by
        rw [← hpeq_y, hpeq_x, RingHom.mem_ker, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
          sub_self]
      rw [RingHom.mem_ker, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] at hmem
      exact hmem.symm
    rw [pow_zero, mul_one]
    exact hcard_le1.trans (primeDeg_pos p hp)
  | l + 1, p, hp, hdim => by
    classical
    by_cases hle : primeDim p ≤ l
    · calc
        (zeroLocus p).card ≤ primeDeg p hp * (Fintype.card K) ^ l :=
          card_zeroLocus_prime_le l p hp hle
        _ ≤ primeDeg p hp * (Fintype.card K) ^ (l + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Fintype.card_pos (Nat.le_succ l))
    · have hl_eq : primeDim p = l + 1 := by omega
      -- Must exist a coordinate j with X j - C c ∉ p for all c : K
      have hex_j : ∃ j : Fin m, ∀ c : K, X j - C c ∉ p := by
        by_contra hnone
        push Not at hnone
        let x : Fin m → K := fun j => Classical.choose (hnone j)
        have hx_mem : ∀ j : Fin m, X j - C (x j) ∈ p := fun j => Classical.choose_spec (hnone j)
        have hker_le : RingHom.ker (MvPolynomial.eval x) ≤ p := by
          have hall : ∀ g : MvPolynomial (Fin m) K, g - C (MvPolynomial.eval x g) ∈ p := by
            intro g
            refine MvPolynomial.induction_on (motive := fun h => h - C (MvPolynomial.eval x h) ∈ p)
              g ?_ ?_ ?_
            · intro a; simp [p.zero_mem]
            · intro g₁ g₂ h₁ h₂
              rw [map_add, map_add,
                show g₁ + g₂ - (C (MvPolynomial.eval x g₁) + C (MvPolynomial.eval x g₂)) =
                  (g₁ - C (MvPolynomial.eval x g₁)) + (g₂ - C (MvPolynomial.eval x g₂)) by ring]
              exact p.add_mem h₁ h₂
            · intro g₁ j h₁
              rw [map_mul, MvPolynomial.eval_X, map_mul,
                show g₁ * X j - C (MvPolynomial.eval x g₁) * C (x j) =
                  (g₁ - C (MvPolynomial.eval x g₁)) * X j +
                    C (MvPolynomial.eval x g₁) * (X j - C (x j)) by ring]
              exact p.add_mem (p.mul_mem_right _ h₁) (p.mul_mem_left _ (hx_mem j))
          intro g hg
          rw [RingHom.mem_ker] at hg
          have h := hall g
          rwa [hg, map_zero, sub_zero] at h
        have hker_max : (RingHom.ker (MvPolynomial.eval x)).IsMaximal := by
          rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
          have hsurj : Function.Surjective (MvPolynomial.eval x : MvPolynomial (Fin m) K →+* K) :=
            fun c => ⟨C c, MvPolynomial.eval_C c⟩
          let e := RingHom.quotientKerEquivOfSurjective hsurj
          refine ⟨⟨e.symm 0, e.symm 1, fun h => zero_ne_one (e.symm.injective h)⟩, mul_comm, fun {a} ha => ?_⟩
          refine ⟨e.symm (e a)⁻¹, ?_⟩
          apply e.injective
          rw [map_mul, e.apply_symm_apply, map_one,
            mul_inv_cancel₀ fun h0 => ha (e.injective (by rwa [map_zero]))]
        have hpeq : p = RingHom.ker (MvPolynomial.eval x) :=
          (hker_max.eq_of_le hp.ne_top hker_le).symm
        have hp_max : p.IsMaximal := hpeq ▸ hker_max
        have hdim0 : ringKrullDim (MvPolynomial (Fin m) K ⧸ p) = 0 :=
          ringKrullDim_eq_zero_of_isField ((Ideal.Quotient.maximal_ideal_iff_isField_quotient p).mp hp_max)
        have hdim1 := (hilbPolyOfPrime_natDegree_eq_dim p hp).2.2
        change ringKrullDim (MvPolynomial (Fin m) K ⧸ p) = (primeDim p : WithBot ℕ∞) at hdim1
        rw [hdim0, hl_eq] at hdim1
        have : (0 : ℕ) = l + 1 := by exact_mod_cast hdim1
        omega
      obtain ⟨j, hj_not⟩ := hex_j
      -- Partition zeroLocus p by the j-th coordinate c : K
      have hpart : zeroLocus p ⊆
          Finset.univ.biUnion fun c : K => zeroLocus (p ⊔ Ideal.span {X j - C c}) := by
        intro x hx
        refine Finset.mem_biUnion.mpr ⟨x j, Finset.mem_univ (x j), ?_⟩
        simp only [zeroLocus, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        intro g hg
        rcases Submodule.mem_sup.mp hg with ⟨u, hu, w, hw, rfl⟩
        rw [map_add, hx u hu, zero_add]
        rcases Ideal.mem_span_singleton.mp hw with ⟨r, rfl⟩
        rw [map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_self, zero_mul]
      have hdeg_lin : ∀ c : K, (X j - C c : MvPolynomial (Fin m) K).totalDegree ≤ 1 := fun c => by
        rw [sub_eq_add_neg, ← map_neg]
        exact (MvPolynomial.totalDegree_add _ _).trans (by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C])
      have hslice : ∀ c : K,
          (zeroLocus (p ⊔ Ideal.span {X j - C c})).card ≤ primeDeg p hp * (Fintype.card K) ^ l := by
        intro c
        have hcov : zeroLocus (p ⊔ Ideal.span {X j - C c}) ⊆
            (minPrimesFinset (p ⊔ Ideal.span {X j - C c})).biUnion zeroLocus := by
          intro x hx
          have hle_ker : p ⊔ Ideal.span {X j - C c} ≤ RingHom.ker (MvPolynomial.eval x) := fun g hg =>
            (Finset.mem_filter.mp hx).2 g hg
          have hker_prime : (RingHom.ker (MvPolynomial.eval x)).IsPrime := by
            rw [RingHom.ker_eq_comap_bot]
            exact Ideal.comap_isPrime (MvPolynomial.eval x) ⊥
          haveI : (RingHom.ker (MvPolynomial.eval x)).IsPrime := hker_prime
          obtain ⟨q, hq_min, hq_le⟩ := Ideal.exists_minimalPrimes_le hle_ker
          exact Finset.mem_biUnion.mpr ⟨q, mem_minPrimesFinset.mpr hq_min,
            Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun g hg => hq_le hg⟩⟩
        calc
          (zeroLocus (p ⊔ Ideal.span {X j - C c})).card
              ≤ ((minPrimesFinset (p ⊔ Ideal.span {X j - C c})).biUnion zeroLocus).card :=
                Finset.card_le_card hcov
          _ ≤ ∑ q ∈ minPrimesFinset (p ⊔ Ideal.span {X j - C c}), (zeroLocus q).card :=
                Finset.card_biUnion_le
          _ ≤ ∑ q ∈ minPrimesFinset (p ⊔ Ideal.span {X j - C c}),
                (if hq : q.IsPrime then primeDeg q hq else 0) * (Fintype.card K) ^ l := by
                refine Finset.sum_le_sum fun q hq => ?_
                have hq_min := mem_minPrimesFinset.mp hq
                have hqp : q.IsPrime := hq_min.isPrime
                rw [dif_pos hqp]
                have hq_dim : primeDim q ≤ l := by
                  have := primeDim_minimalPrime_drop hp (hj_not c) hq_min
                  omega
                exact card_zeroLocus_prime_le l q hqp hq_dim
          _ = idealDegSum (minPrimesFinset (p ⊔ Ideal.span {X j - C c})) * (Fintype.card K) ^ l :=
                (Finset.sum_mul _ _ _).symm
          _ ≤ (1 * primeDeg p hp) * (Fintype.card K) ^ l :=
                Nat.mul_le_mul_right _ (bezout_step le_rfl p hp (X j - C c) (hdeg_lin c))
          _ = primeDeg p hp * (Fintype.card K) ^ l := by rw [one_mul]
      calc
        (zeroLocus p).card
            ≤ (Finset.univ.biUnion fun c : K => zeroLocus (p ⊔ Ideal.span {X j - C c})).card :=
              Finset.card_le_card hpart
        _ ≤ ∑ c : K, (zeroLocus (p ⊔ Ideal.span {X j - C c})).card := Finset.card_biUnion_le
        _ ≤ ∑ _c : K, primeDeg p hp * (Fintype.card K) ^ l := Finset.sum_le_sum fun c _ => hslice c
        _ = Fintype.card K * (primeDeg p hp * (Fintype.card K) ^ l) := by simp
        _ = primeDeg p hp * (Fintype.card K) ^ (l + 1) := by rw [pow_succ']; ring

/-- Complete-intersection affine upper bound (`r = m - k`, Lachaud–Rolland 2015 Corollary 2.2). -/
private theorem upper_bound_complete_intersection (K : Type) [Field K] [Fintype K]
    (d m k r : ℕ) (hd : 2 ≤ d) (_hkm : k < m) (hreq : r = m - k)
    (_hq : d + 1 ≤ Fintype.card K) (f : Fin r → MvPolynomial (Fin m) K)
    (hf : IsAdmissible d k f) :
    rationalPointCount f ≤ predictedMaximum d m k r (Fintype.card K) := by
  classical
  unfold predictedMaximum
  rw [if_pos hreq]
  set I : Ideal (MvPolynomial (Fin m) K) := Ideal.span (Set.range f)
  have hcov : (Finset.univ.filter fun x : Fin m → K => ∀ i : Fin r, MvPolynomial.eval x (f i) = 0) ⊆
      (minPrimesFinset I).biUnion zeroLocus := by
    intro x hx
    have hfx : ∀ i : Fin r, MvPolynomial.eval x (f i) = 0 := (Finset.mem_filter.mp hx).2
    have hle_ker : I ≤ RingHom.ker (MvPolynomial.eval x) := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact hfx i
    have hker_prime : (RingHom.ker (MvPolynomial.eval x)).IsPrime := by
      rw [RingHom.ker_eq_comap_bot]
      exact Ideal.comap_isPrime (MvPolynomial.eval x) ⊥
    haveI : (RingHom.ker (MvPolynomial.eval x)).IsPrime := hker_prime
    obtain ⟨p, hp_min, hp_le⟩ := Ideal.exists_minimalPrimes_le hle_ker
    exact Finset.mem_biUnion.mpr ⟨p, mem_minPrimesFinset.mpr hp_min,
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun g hg => hp_le hg⟩⟩
  have hdim_I : ringKrullDim (MvPolynomial (Fin m) K ⧸ I) ≤ (k : WithBot ℕ∞) := hf.2.2
  calc
    rationalPointCount f
        ≤ ((minPrimesFinset I).biUnion zeroLocus).card := Finset.card_le_card hcov
    _ ≤ ∑ p ∈ minPrimesFinset I, (zeroLocus p).card := Finset.card_biUnion_le
    _ ≤ ∑ p ∈ minPrimesFinset I,
          (if hp : p.IsPrime then primeDeg p hp else 0) * (Fintype.card K) ^ k := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_min := mem_minPrimesFinset.mp hp
          have hpp : p.IsPrime := hp_min.isPrime
          rw [dif_pos hpp]
          have hdim_p : primeDim p ≤ k := by
            have hle_quot : ringKrullDim (MvPolynomial (Fin m) K ⧸ p) ≤
                ringKrullDim (MvPolynomial (Fin m) K ⧸ I) := by
              rw [← ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hp_min.le)]
              exact ringKrullDim_quotient_le _
            have hdp : (primeDim p : WithBot ℕ∞) ≤ (k : WithBot ℕ∞) := by
              have hdim_p_eq : ringKrullDim (MvPolynomial (Fin m) K ⧸ p) = (primeDim p : WithBot ℕ∞) :=
                (hilbPolyOfPrime_natDegree_eq_dim p hpp).2.2
              rw [← hdim_p_eq]
              exact hle_quot.trans hdim_I
            exact_mod_cast hdp
          exact card_zeroLocus_prime_le k p hpp hdim_p
    _ = idealDegSum (minPrimesFinset I) * (Fintype.card K) ^ k := (Finset.sum_mul _ _ _).symm
    _ ≤ d ^ r * (Fintype.card K) ^ k :=
          Nat.mul_le_mul_right _ (cumulative_bezout (by omega : 1 ≤ d) r f hf.2.1)
    _ = d ^ (m - k) * (Fintype.card K) ^ k := by rw [hreq]

end OMA.AffineLargestIntersectionH3

/-! ## Section 6: Final Solution Theorem -/

theorem OMA.solution : OMA.R_arxiv_2608_17771_R1.H3 := fun K _ _ d m k r hd hkm hkr hr hq =>
  ⟨OMA.AffineLargestIntersectionH3.attainment K d m k r hd hkm hkr hr hq, fun hcase f hf =>
    hcase.elim
      (fun hreq =>
        OMA.AffineLargestIntersectionH3.upper_bound_complete_intersection K d m k r hd hkm hreq hq f hf)
      (fun hkm1 =>
        OMA.AffineLargestIntersectionH3.upper_bound_hypersurface K d m k r hd hkm1 hkr hr hq f hf)⟩

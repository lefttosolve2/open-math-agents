import OMAStatements.S_mo_455832

/-!
# Proof of MathOverflow 455832

We prove that for every infinite field `K`, every `n : ℕ`, and every subgroup `G ≤ Equiv.Perm (Fin n)`,
the set `E K n G` of separable degree-`n` polynomials with Galois group contained in `G` is
Zariski dense in `K^(n+1)`.

Concretely, `E K n G` contains every completely split separable polynomial
`c * ∏ j : Fin n, (X - a j)` with `c ≠ 0` and pairwise distinct `a j ∈ K` (since every Galois
automorphism fixes `K`, hence every root, witnessed by `1 ∈ G`). Pulling `F` back along the
universal split-polynomial coefficients to `MvPolynomial (Option (Fin n)) K`, vanishing on the
nonzero locus `c * ∏_{i < j} (a_i - a_j) ≠ 0` over an infinite field forces the pullback `H` to
vanish identically. Passing to `AlgebraicClosure K`, every degree-`n` polynomial splits into `n`
linear factors, so `F` vanishes at all tuples with nonzero `n`-th coefficient, forcing `F = 0`.
-/

namespace OMA.P_mo_455832

open Polynomial MvPolynomial

private noncomputable def splitPoly (R : Type*) [CommRing R] (n : ℕ) (c : R) (a : Fin n → R) :
    Polynomial R :=
  Polynomial.C c * ∏ j : Fin n, (Polynomial.X - Polynomial.C (a j))

private lemma splitPoly_monic_factor (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ)
    (a : Fin n → R) :
    (∏ j : Fin n, (Polynomial.X - Polynomial.C (a j))).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (a j)

private lemma splitPoly_natDegree_factor (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ)
    (a : Fin n → R) :
    (∏ j : Fin n, (Polynomial.X - Polynomial.C (a j))).natDegree = n := by
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C (a j))]
  simp

private lemma splitPoly_mem_E (K : Type*) [Field K] (n : ℕ)
    (G : Subgroup (Equiv.Perm (Fin n))) {c : K} (hc : c ≠ 0) {a : Fin n → K}
    (ha : Function.Injective a) :
    splitPoly K n c a ∈ OMA.S_mo_455832.E K n G := by
  let q : Polynomial K := ∏ j : Fin n, (Polynomial.X - Polynomial.C (a j))
  have hq_monic : q.Monic := splitPoly_monic_factor K n a
  have hp_ne : splitPoly K n c a ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hq_monic.ne_zero
  have hdeg : (splitPoly K n c a).natDegree = n := by
    dsimp [splitPoly]
    rw [Polynomial.natDegree_C_mul hc, splitPoly_natDegree_factor K n a]
  have hq_sep : q.Separable := by
    refine Polynomial.separable_prod' ?_ (fun j _ => Polynomial.separable_X_sub_C)
    intro i _ j _ hij
    have hne : a j - a i ≠ 0 := sub_ne_zero.mpr (fun h => hij (ha h).symm)
    refine ⟨Polynomial.C ((a j - a i)⁻¹), -Polynomial.C ((a j - a i)⁻¹), ?_⟩
    calc Polynomial.C ((a j - a i)⁻¹) * (Polynomial.X - Polynomial.C (a i)) +
          -Polynomial.C ((a j - a i)⁻¹) * (Polynomial.X - Polynomial.C (a j))
        = Polynomial.C ((a j - a i)⁻¹ * (a j - a i)) := by
          simp only [map_sub, map_mul]; ring
      _ = Polynomial.C 1 := by rw [inv_mul_cancel₀ hne]
      _ = 1 := map_one _
  refine ⟨hdeg, ?_, ?_⟩
  · have hu : IsUnit (Polynomial.C c) := Polynomial.isUnit_C.mpr hc.isUnit
    have hass : Associated q (splitPoly K n c a) :=
      ⟨hu.unit, by dsimp [splitPoly]; exact mul_comm q (Polynomial.C c)⟩
    exact hass.separable hq_sep
  · let L := (splitPoly K n c a).SplittingField
    have hroot : ∀ j : Fin n, algebraMap K L (a j) ∈ (splitPoly K n c a).rootSet L := by
      intro j
      rw [Polynomial.mem_rootSet]
      refine ⟨hp_ne, ?_⟩
      simp only [splitPoly, map_mul, map_prod, map_sub, Polynomial.aeval_C, Polynomial.aeval_X]
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _))
    have hbij : Function.Bijective (fun j : Fin n =>
        (⟨algebraMap K L (a j), hroot j⟩ : (splitPoly K n c a).rootSet L)) := by
      constructor
      · intro i j hij
        have hij' : algebraMap K L (a i) = algebraMap K L (a j) := congrArg Subtype.val hij
        exact ha ((algebraMap K L).injective hij')
      · rintro ⟨z, hz⟩
        rw [Polynomial.mem_rootSet] at hz
        have hev : algebraMap K L c * ∏ j : Fin n, (z - algebraMap K L (a j)) = 0 := by
          simpa [splitPoly, map_mul, map_prod, map_sub, Polynomial.aeval_C, Polynomial.aeval_X]
            using hz.2
        have hcL : algebraMap K L c ≠ 0 := by
          intro h0; exact hc ((algebraMap K L).injective (h0.trans (map_zero _).symm))
        have hprod0 := (mul_eq_zero.mp hev).resolve_left hcL
        rcases Finset.prod_eq_zero_iff.mp hprod0 with ⟨j, _, hj⟩
        exact ⟨j, Subtype.ext (sub_eq_zero.mp hj).symm⟩
    let r : Fin n ≃ (splitPoly K n c a).rootSet L := Equiv.ofBijective _ hbij
    refine ⟨r, fun σ => ⟨1, G.one_mem, fun i => ?_⟩⟩
    change σ (algebraMap K L (a i)) = algebraMap K L (a i)
    exact AlgEquiv.commutes σ (a i)

private noncomputable def univPullback (K : Type*) [Field K] (n : ℕ)
    (F : MvPolynomial (Fin (n + 1)) K) : MvPolynomial (Option (Fin n)) K :=
  MvPolynomial.eval₂ MvPolynomial.C
    (fun i : Fin (n + 1) =>
      (splitPoly (MvPolynomial (Option (Fin n)) K) n
        (MvPolynomial.X none) (fun j => MvPolynomial.X (some j))).coeff (i : ℕ)) F

private lemma map_splitPoly_eval {K S : Type*} [Field K] [CommRing S] [Algebra K S]
    (n : ℕ) (v : Option (Fin n) → S) (k : ℕ) :
    MvPolynomial.aeval v
        ((splitPoly (MvPolynomial (Option (Fin n)) K) n
          (MvPolynomial.X none) (fun j => MvPolynomial.X (some j))).coeff k) =
      (splitPoly S n (v none) (fun j => v (some j))).coeff k := by
  let φ := (MvPolynomial.aeval v : MvPolynomial (Option (Fin n)) K →ₐ[K] S).toRingHom
  change φ ((splitPoly _ n _ _).coeff k) = (splitPoly S n (v none) (fun j => v (some j))).coeff k
  rw [← Polynomial.coeff_map]
  congr 1
  simp only [splitPoly, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod,
    Polynomial.map_sub, Polynomial.map_X]
  simp [φ]

private lemma aeval_eval₂_C {K S σ τ : Type*} [CommSemiring K] [CommSemiring S] [Algebra K S]
    (v : σ → S) (g : τ → MvPolynomial σ K) (F : MvPolynomial τ K) :
    MvPolynomial.aeval v (MvPolynomial.eval₂ MvPolynomial.C g F) =
      MvPolynomial.eval (fun i => MvPolynomial.aeval v (g i))
        (MvPolynomial.map (algebraMap K S) F) := by
  rw [← AlgHom.coe_toRingHom, MvPolynomial.hom_eval₂, MvPolynomial.eval_map]
  refine congrArg
    (fun r : K →+* S => MvPolynomial.eval₂ r (fun i => MvPolynomial.aeval v (g i)) F) ?_
  ext x
  simp

private lemma aeval_univPullback {K S : Type*} [Field K] [CommRing S] [Algebra K S]
    (n : ℕ) (F : MvPolynomial (Fin (n + 1)) K) (v : Option (Fin n) → S) :
    MvPolynomial.aeval v (univPullback K n F) =
      MvPolynomial.eval
        (fun i : Fin (n + 1) => (splitPoly S n (v none) (fun j => v (some j))).coeff (i : ℕ))
        (MvPolynomial.map (algebraMap K S) F) := by
  rw [univPullback, aeval_eval₂_C]
  simp_rw [map_splitPoly_eval]

private lemma pullback_eq_zero (K : Type*) [Field K] [Infinite K] (n : ℕ)
    (G : Subgroup (Equiv.Perm (Fin n))) (F : MvPolynomial (Fin (n + 1)) K)
    (hF : ∀ p ∈ OMA.S_mo_455832.E K n G,
      MvPolynomial.eval (fun i : Fin (n + 1) => p.coeff (i : ℕ)) F = 0) :
    univPullback K n F = 0 := by
  let R := MvPolynomial (Option (Fin n)) K
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 < p.2)
  let D : R := MvPolynomial.X none *
    ∏ p ∈ pairs, (MvPolynomial.X (some p.1) - MvPolynomial.X (some p.2))
  have hHD_zero : univPullback K n F * D = 0 := by
    apply MvPolynomial.funext
    intro v
    rw [map_mul, map_zero]
    by_cases hc : v none = 0
    · have hD0 : MvPolynomial.eval v D = 0 := by simp [D, hc]
      rw [hD0, mul_zero]
    · by_cases hinj : Function.Injective (fun j => v (some j))
      · have hmem : splitPoly K n (v none) (fun j => v (some j)) ∈ OMA.S_mo_455832.E K n G :=
          splitPoly_mem_E K n G hc hinj
        have hH0 : MvPolynomial.eval v (univPullback K n F) = 0 := by
          have h2 : MvPolynomial.eval v (univPullback K n F) =
              MvPolynomial.aeval v (univPullback K n F) := rfl
          rw [h2, aeval_univPullback]
          have hid : (algebraMap K K) = RingHom.id K := rfl
          rw [hid, MvPolynomial.map_id]
          exact hF _ hmem
        rw [hH0, zero_mul]
      · obtain ⟨i, j, hij, hne⟩ : ∃ i j : Fin n, v (some i) = v (some j) ∧ i ≠ j := by
          simpa [Function.Injective, not_forall] using hinj
        have hp_zero : (∏ p ∈ pairs, (v (some p.1) - v (some p.2))) = 0 := by
          rcases lt_trichotomy i j with hlt | rfl | hgt
          · exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hlt⟩)
              (sub_eq_zero.mpr hij)
          · exact absurd rfl hne
          · exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ (j, i), hgt⟩)
              (sub_eq_zero.mpr hij.symm)
        have hD0 : MvPolynomial.eval v D = 0 := by simp [D, hp_zero]
        rw [hD0, mul_zero]
  have hD_ne : D ≠ 0 := by
    let emb := Infinite.natEmbedding K
    let v0 : Option (Fin n) → K := fun o => match o with | none => 1 | some j => emb j
    intro hD0
    have hev : MvPolynomial.eval v0 D = 0 := by rw [hD0, map_zero]
    simp only [D, map_mul, map_prod, map_sub, MvPolynomial.eval_X, v0, mul_eq_zero,
      Finset.prod_eq_zero_iff] at hev
    rcases hev with h1 | ⟨⟨i, j⟩, hij, hsub⟩
    · exact one_ne_zero h1
    · have hlt : i < j := (Finset.mem_filter.mp hij).2
      exact hlt.ne (Fin.ext (emb.injective (sub_eq_zero.mp hsub)))
  exact (mul_eq_zero.mp hHD_zero).resolve_right hD_ne

private noncomputable def sumPoly (L : Type*) [Field L] (n : ℕ) (w : Fin (n + 1) → L) :
    Polynomial L :=
  ∑ i : Fin (n + 1), Polynomial.C (w i) * Polynomial.X ^ (i : ℕ)

private lemma sumPoly_props {L : Type*} [Field L] (n : ℕ) (w : Fin (n + 1) → L)
    (hw : w ⟨n, Nat.lt_succ_self n⟩ ≠ 0) :
    (sumPoly L n w).natDegree = n ∧
      (sumPoly L n w).leadingCoeff = w ⟨n, Nat.lt_succ_self n⟩ ∧
      ∀ i : Fin (n + 1), (sumPoly L n w).coeff (i : ℕ) = w i := by
  have hcoeff : ∀ k : ℕ, (sumPoly L n w).coeff k = if hk : k < n + 1 then w ⟨k, hk⟩ else 0 := by
    intro k
    simp only [sumPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro b _ hb
        have hne : (b : ℕ) ≠ k := fun h => hb (Fin.ext h)
        simp [hne.symm]
      · simp
    · apply Finset.sum_eq_zero
      intro b _
      have hne : (b : ℕ) ≠ k := by omega
      simp [hne.symm]
  have hcoeff_fin : ∀ i : Fin (n + 1), (sumPoly L n w).coeff (i : ℕ) = w i := by
    intro i
    rw [hcoeff i]
    simp [i.isLt]
  have hcoeff_n : (sumPoly L n w).coeff n = w ⟨n, Nat.lt_succ_self n⟩ :=
    hcoeff_fin ⟨n, Nat.lt_succ_self n⟩
  have hle : (sumPoly L n w).natDegree ≤ n := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [hcoeff k]
    have hnk : ¬ k < n + 1 := by omega
    simp [hnk]
  have hge : n ≤ (sumPoly L n w).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (hcoeff_n ▸ hw)
  have hdeg : (sumPoly L n w).natDegree = n := le_antisymm hle hge
  refine ⟨hdeg, ?_, hcoeff_fin⟩
  rw [Polynomial.leadingCoeff, hdeg, hcoeff_n]

private lemma splits_eq_prod_fin {L : Type*} [Field L] [IsAlgClosed L]
    (q : Polynomial L) {n : ℕ} (hdeg : q.natDegree = n) :
    ∃ a : Fin n → L, q = splitPoly L n q.leadingCoeff a := by
  have hsp : q.Splits := IsAlgClosed.splits q
  have hcard : q.roots.card = n := hdeg ▸ Polynomial.splits_iff_card_roots.mp hsp
  have hprod : q = Polynomial.C q.leadingCoeff *
      (q.roots.map fun α => Polynomial.X - Polynomial.C α).prod := hsp.eq_prod_roots
  let l := q.roots.toList
  have hlen : l.length = n := by simpa [l] using hcard
  let a : Fin n → L := fun j => l[j.1]'(by omega)
  refine ⟨a, ?_⟩
  conv_lhs => rw [hprod]
  dsimp [splitPoly]
  congr 1
  have hlist : List.ofFn a = l := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      simp [a]
  have hmset : (q.roots.map fun α => Polynomial.X - Polynomial.C α).prod =
      (l.map fun α => Polynomial.X - Polynomial.C α).prod := by
    have hml : (l : Multiset L) = q.roots := Multiset.coe_toList q.roots
    conv_lhs => rw [← hml]
    simp [Multiset.map_coe, Multiset.prod_coe]
  rw [hmset, ← hlist, List.map_ofFn, List.prod_ofFn]
  rfl

private lemma eq_zero_of_algClosed (K L : Type*) [Field K] [Field L] [Algebra K L]
    [IsAlgClosed L] [Infinite L] (n : ℕ) (F : MvPolynomial (Fin (n + 1)) K)
    (hH : univPullback K n F = 0) : F = 0 := by
  have hFL_X : MvPolynomial.map (algebraMap K L) F * MvPolynomial.X ⟨n, Nat.lt_succ_self n⟩ = 0 := by
    apply MvPolynomial.funext
    intro w
    rw [map_mul, map_zero]
    by_cases hw : w ⟨n, Nat.lt_succ_self n⟩ = 0
    · simp [hw]
    · obtain ⟨hdeg, hlead, hcoeffs⟩ := sumPoly_props n w hw
      obtain ⟨a, hq⟩ := splits_eq_prod_fin (sumPoly L n w) hdeg
      let v : Option (Fin n) → L := fun o =>
        match o with | none => w ⟨n, Nat.lt_succ_self n⟩ | some j => a j
      have hH_L : MvPolynomial.aeval v (univPullback K n F) = 0 := by rw [hH, map_zero]
      have hq_split : sumPoly L n w = splitPoly L n (v none) (fun j => v (some j)) := by
        change sumPoly L n w = splitPoly L n (w ⟨n, Nat.lt_succ_self n⟩) a
        rw [← hlead]
        exact hq
      have hcoeffs_split :
          (fun i : Fin (n + 1) => (splitPoly L n (v none) (fun j => v (some j))).coeff (i : ℕ)) = w := by
        ext i
        rw [← hq_split, hcoeffs i]
      have hev : MvPolynomial.aeval v (univPullback K n F) =
          MvPolynomial.eval w (MvPolynomial.map (algebraMap K L) F) := by
        rw [aeval_univPullback, hcoeffs_split]
      have hw_ev : MvPolynomial.eval w (MvPolynomial.map (algebraMap K L) F) = 0 :=
        hev.symm.trans hH_L
      rw [hw_ev, zero_mul]
  have hX_ne : (MvPolynomial.X ⟨n, Nat.lt_succ_self n⟩ : MvPolynomial (Fin (n + 1)) L) ≠ 0 := by
    intro h0
    have hev : MvPolynomial.eval (fun _ : Fin (n + 1) => (1 : L))
        (MvPolynomial.X ⟨n, Nat.lt_succ_self n⟩ : MvPolynomial (Fin (n + 1)) L) = 0 := by
      rw [h0, map_zero]
    simp at hev
  have hFL_zero : MvPolynomial.map (algebraMap K L) F = 0 :=
    (mul_eq_zero.mp hFL_X).resolve_right hX_ne
  exact MvPolynomial.map_injective (algebraMap K L) (algebraMap K L).injective
    (hFL_zero.trans (map_zero _).symm)

end OMA.P_mo_455832

theorem OMA.solution : type_of% @OMA.S_mo_455832.main := by
  intro K _ _ n G F hF
  have : Infinite (AlgebraicClosure K) :=
    Infinite.of_injective _ (algebraMap K (AlgebraicClosure K)).injective
  exact OMA.P_mo_455832.eq_zero_of_algClosed K (AlgebraicClosure K) n F
    (OMA.P_mo_455832.pullback_eq_zero K n G F hF)

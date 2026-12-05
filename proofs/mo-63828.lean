import OMAStatements.S_mo_63828

-- Problem: Ideal membership
-- Upstream: formal-conjectures statements/mo-63828.lean:0 (declaration OMA.S_mo_63828.main)
-- Credit: @JustinFleenor (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MvPolynomial Polynomial

namespace OMA.P_mo_63828

private def diagVal {K : Type*} [Zero K] {n : ℕ} (s : K) : Fin n × Fin n → K :=
  fun ij => if ij.1 = ij.2 then s else 0

private lemma eval₂_d_diag {F K : Type*} [Field F] [Field K] [Algebra F K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) (s : K) :
    MvPolynomial.eval₂ (algebraMap F K) (diagVal s) (OMA.S_mo_63828.d A) =
      Polynomial.aeval s A.charpoly := by
  let φ : OMA.S_mo_63828.P F n →+* K := MvPolynomial.eval₂Hom (algebraMap F K) (diagVal s)
  have h1 : φ (OMA.S_mo_63828.d A) =
      ((Matrix.of fun i j => (MvPolynomial.X (i, j) : OMA.S_mo_63828.P F n) -
        MvPolynomial.C (A i j)).map φ).det := by
    simpa [OMA.S_mo_63828.d] using RingHom.map_det φ
      (Matrix.of fun i j => (MvPolynomial.X (i, j) : OMA.S_mo_63828.P F n) - MvPolynomial.C (A i j))
  have h2 : Polynomial.aeval s A.charpoly =
      ((Matrix.charmatrix A).map (Polynomial.aeval s : F[X] →ₐ[F] K).toRingHom).det := by
    simpa [Matrix.charpoly] using
      RingHom.map_det (Polynomial.aeval s : F[X] →ₐ[F] K).toRingHom (Matrix.charmatrix A)
  change φ (OMA.S_mo_63828.d A) = Polynomial.aeval s A.charpoly
  rw [h1, h2]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [φ, diagVal, Matrix.charmatrix, Matrix.scalar_apply]
  · simp [φ, diagVal, Matrix.charmatrix, Matrix.scalar_apply, hij]

private lemma aeval_pow_card {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    (P : F[X]) (s : K) :
    (Polynomial.aeval s P) ^ Fintype.card F = Polynomial.aeval (s ^ Fintype.card F) P := by
  let p := ringChar F
  have hp_ne : p ≠ 0 := CharP.ringChar_ne_zero_of_finite F
  have hp : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right hp_ne
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := (RingHom.charP_iff_charP (algebraMap F K) p).mp (ringChar.charP F)
  obtain ⟨r, _, hr⟩ := FiniteField.card F p
  have hq : Fintype.card F = p ^ (r : ℕ) := hr
  have hq_pos : 0 < Fintype.card F := Fintype.card_pos
  let frobQ : K →+* K :=
    { toFun := fun x => x ^ Fintype.card F
      map_one' := one_pow _
      map_mul' := fun x y => mul_pow x y _
      map_zero' := zero_pow hq_pos.ne'
      map_add' := fun x y => by rw [hq]; exact add_pow_char_pow .. }
  have hcomp : frobQ.comp (algebraMap F K) = algebraMap F K := by
    ext c
    change (algebraMap F K c) ^ Fintype.card F = algebraMap F K c
    rw [← map_pow, FiniteField.pow_card]
  have h := Polynomial.hom_eval₂ P (algebraMap F K) frobQ s
  rw [hcomp] at h
  exact h

private lemma exists_large_fixed_set (F : Type) [Field F] [Fintype F] (hq4 : 4 ≤ Fintype.card F) :
    ∃ S : Finset (AlgebraicClosure F),
      Fintype.card F / 2 - 1 ≤ S.card ∧ ∀ s ∈ S, s ^ (Fintype.card F - 1) = s := by
  classical
  let K := AlgebraicClosure F
  let q := Fintype.card F
  let p := ringChar F
  have hp_ne : p ≠ 0 := CharP.ringChar_ne_zero_of_finite F
  have hp : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right hp_ne
  have : CharP K p := (RingHom.charP_iff_charP (algebraMap F K) p).mp (ringChar.charP F)
  obtain ⟨r, _, hr⟩ := FiniteField.card F p
  have hq : q = p ^ (r : ℕ) := hr
  have hr_pos : 1 ≤ (r : ℕ) := r.2
  let m : ℕ := if p = 2 then q / 2 - 1 else q - 2
  have hm_ge : q / 2 - 1 ≤ m := by
    dsimp [m]
    split_ifs <;> omega
  have hm_pos : 0 < m := by
    dsimp [m]
    split_ifs <;> omega
  have hm_dvd : m ∣ q - 2 := by
    dsimp [m]
    split_ifs with hp2
    · have h2q : 2 ∣ q := by
        rw [hq, hp2]
        exact dvd_pow_self 2 (by omega)
      refine ⟨2, ?_⟩
      omega
    · exact dvd_refl _
  have hm_ne_zero : (m : K) ≠ 0 := by
    intro h0
    have hpdvd : p ∣ m := (CharP.cast_eq_zero_iff K p m).mp h0
    dsimp [m] at hpdvd
    split_ifs at hpdvd with hp2
    · have hr2 : 2 ≤ (r : ℕ) := by
        by_contra hlt
        have hr1 : (r : ℕ) = 1 := by omega
        rw [hr1, hp2, pow_one] at hq
        omega
      have h4q : 4 ∣ q := by
        rw [hq, hp2]
        have : 2 ^ 2 ∣ 2 ^ (r : ℕ) := pow_dvd_pow 2 hr2
        simpa using this
      rw [hp2] at hpdvd
      omega
    · have hpq : p ∣ q := by
        rw [hq]
        exact dvd_pow_self p (by omega)
      have hp2' : p ∣ 2 := by
        have hsub : p ∣ q - (q - 2) := Nat.dvd_sub hpq hpdvd
        have hq2 : q - (q - 2) = 2 := by omega
        rwa [hq2] at hsub
      have hle := Nat.le_of_dvd (by decide) hp2'
      have hge := hp.two_le
      omega
  let g : K[X] := Polynomial.X ^ m - Polynomial.C 1
  have hg_sep : g.Separable := Polynomial.separable_X_pow_sub_C 1 hm_ne_zero one_ne_zero
  have hg_deg : g.natDegree = m := Polynomial.natDegree_X_pow_sub_C
  have hg_splits : g.Splits := IsAlgClosed.splits g
  have hcard_roots : g.roots.card = m := by
    rw [← hg_deg]
    exact (Polynomial.Splits.natDegree_eq_card_roots hg_splits).symm
  have hnodup : g.roots.Nodup := Polynomial.nodup_roots hg_sep
  refine ⟨g.roots.toFinset, ?_, ?_⟩
  · rw [Multiset.toFinset_card_of_nodup hnodup, hcard_roots]
    exact hm_ge
  · intro s hs
    have hs_root : g.IsRoot s := (Polynomial.mem_roots hg_sep.ne_zero).mp (Multiset.mem_toFinset.mp hs)
    have hsm : s ^ m = 1 := by
      simpa [g, Polynomial.IsRoot, sub_eq_zero] using hs_root
    obtain ⟨k, hk⟩ := hm_dvd
    have hsq2 : s ^ (q - 2) = 1 := by
      rw [hk, pow_mul, hsm, one_pow]
    have hq1 : q - 1 = (q - 2) + 1 := by omega
    rw [show Fintype.card F - 1 = (q - 2) + 1 from hq1, pow_succ, hsq2, one_mul]

private lemma eval_mem_I_eq_zero {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    {n : ℕ} (hq : 2 ≤ Fintype.card F) {s : K} (hs : s ^ (Fintype.card F - 1) = s)
    {f : OMA.S_mo_63828.P F n} (hf : f ∈ OMA.S_mo_63828.I F n) :
    MvPolynomial.eval₂ (algebraMap F K) (diagVal s) f = 0 := by
  let φ : OMA.S_mo_63828.P F n →+* K := MvPolynomial.eval₂Hom (algebraMap F K) (diagVal s)
  change f ∈ RingHom.ker φ
  refine Ideal.span_le.mpr ?_ hf
  rintro _ ⟨ij, rfl⟩
  simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_pow, φ,
    MvPolynomial.eval₂Hom_X', diagVal]
  by_cases h : ij.1 = ij.2
  · simp [h, hs]
  · simp [h, zero_pow (by omega : Fintype.card F - 1 ≠ 0)]

end OMA.P_mo_63828

theorem OMA.solution : type_of% @OMA.S_mo_63828.main := by
  classical
  intro t
  by_cases ht : t = 0
  · subst ht
    refine ⟨0, ?_⟩
    intro F _ _ _ A B _ hf
    have hzero : MvPolynomial.eval₂ (algebraMap F F) (OMA.P_mo_63828.diagVal (0 : F))
        ((∏ i : Fin 0, OMA.S_mo_63828.d (A i)) *
          (∏ i : Fin 0, (OMA.S_mo_63828.d (B i) ^ (Fintype.card F - 1) - 1))) = 0 := by
      apply OMA.P_mo_63828.eval_mem_I_eq_zero (Fintype.one_lt_card) _ hf
      exact zero_pow (by have := Fintype.one_lt_card (α := F); omega)
    simp at hzero
  · have ht_pos : 1 ≤ t := Nat.pos_of_ne_zero ht
    refine ⟨12 * t ^ 2 + 4, ?_⟩
    intro F _ _ hcard A B _ hf
    let K := AlgebraicClosure F
    let q := Fintype.card F
    have hq4 : 4 ≤ q := by omega
    obtain ⟨S, hScard, hSfix⟩ := OMA.P_mo_63828.exists_large_fixed_set F hq4
    let pA : Fin t → K[X] := fun i => (A i).charpoly.map (algebraMap F K)
    let qB : Fin t → F[X] := fun i => (B i).charpoly.comp (Polynomial.X ^ 2) - (B i).charpoly
    let pB : Fin t → K[X] := fun i => (qB i).map (algebraMap F K)
    let badA : Finset K := Finset.univ.biUnion fun i : Fin t => (pA i).roots.toFinset
    let badB : Finset K := Finset.univ.biUnion fun i : Fin t => (pB i).roots.toFinset
    let bad : Finset K := badA ∪ badB
    have hpA_deg : ∀ i : Fin t, (pA i).natDegree = 2 * t := by
      intro i
      dsimp [pA]
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap F K).injective,
        Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hpA_ne : ∀ i : Fin t, pA i ≠ 0 := by
      intro i
      dsimp [pA]
      exact Polynomial.map_ne_zero (Matrix.charpoly_monic (A i)).ne_zero
    have hqB_deg : ∀ i : Fin t, (qB i).natDegree = 4 * t := by
      intro i
      dsimp [qB]
      have h1 : ((B i).charpoly.comp (Polynomial.X ^ 2)).natDegree = 4 * t := by
        rw [Polynomial.natDegree_comp, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
          Polynomial.natDegree_X_pow]
        omega
      have h2 : (B i).charpoly.natDegree = 2 * t := by
        rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega)]
      exact h1
    have hpB_deg : ∀ i : Fin t, (pB i).natDegree = 4 * t := by
      intro i
      dsimp [pB]
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap F K).injective, hqB_deg i]
    have hpB_ne : ∀ i : Fin t, pB i ≠ 0 := by
      intro i h0
      have hd := hpB_deg i
      rw [h0, Polynomial.natDegree_zero] at hd
      omega
    have hbadA_card : badA.card ≤ 2 * t ^ 2 := by
      calc badA.card
          ≤ ∑ i : Fin t, ((pA i).roots.toFinset).card := Finset.card_biUnion_le
        _ ≤ ∑ i : Fin t, (pA i).roots.card :=
            Finset.sum_le_sum fun i _ => Multiset.toFinset_card_le _
        _ ≤ ∑ i : Fin t, (pA i).natDegree :=
            Finset.sum_le_sum fun i _ => Polynomial.card_roots' (pA i)
        _ = ∑ _i : Fin t, (2 * t) := Finset.sum_congr rfl fun i _ => hpA_deg i
        _ = t * (2 * t) := by simp
        _ = 2 * t ^ 2 := by ring
    have hbadB_card : badB.card ≤ 4 * t ^ 2 := by
      calc badB.card
          ≤ ∑ i : Fin t, ((pB i).roots.toFinset).card := Finset.card_biUnion_le
        _ ≤ ∑ i : Fin t, (pB i).roots.card :=
            Finset.sum_le_sum fun i _ => Multiset.toFinset_card_le _
        _ ≤ ∑ i : Fin t, (pB i).natDegree :=
            Finset.sum_le_sum fun i _ => Polynomial.card_roots' (pB i)
        _ = ∑ _i : Fin t, (4 * t) := Finset.sum_congr rfl fun i _ => hpB_deg i
        _ = t * (4 * t) := by simp
        _ = 4 * t ^ 2 := by ring
    have hbad_lt : bad.card < S.card := by
      have h1 : bad.card ≤ badA.card + badB.card := Finset.card_union_le badA badB
      omega
    obtain ⟨s, hsS, hs_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
    have hs_fix : s ^ (q - 1) = s := hSfix s hsS
    have hzero : MvPolynomial.eval₂ (algebraMap F K) (OMA.P_mo_63828.diagVal s)
        ((∏ i : Fin t, OMA.S_mo_63828.d (A i)) *
          (∏ i : Fin t, (OMA.S_mo_63828.d (B i) ^ (q - 1) - 1))) = 0 :=
      OMA.P_mo_63828.eval_mem_I_eq_zero (by omega) hs_fix hf
    let φ : OMA.S_mo_63828.P F (2 * t) →+* K :=
      MvPolynomial.eval₂Hom (algebraMap F K) (OMA.P_mo_63828.diagVal s)
    have hzero' : (∏ i : Fin t, φ (OMA.S_mo_63828.d (A i))) *
        (∏ i : Fin t, (φ (OMA.S_mo_63828.d (B i)) ^ (q - 1) - 1)) = 0 := by
      simpa [φ, map_mul, map_prod, map_sub, map_pow, map_one] using hzero
    have hA_ne : ∀ i : Fin t, φ (OMA.S_mo_63828.d (A i)) ≠ 0 := by
      intro i h0
      have hroot : (pA i).IsRoot s := by
        have hev : φ (OMA.S_mo_63828.d (A i)) = Polynomial.aeval s (A i).charpoly :=
          OMA.P_mo_63828.eval₂_d_diag (A i) s
        rw [hev, Polynomial.aeval_def, ← Polynomial.eval_map] at h0
        exact h0
      have hmem : s ∈ bad := Finset.mem_union_left badB (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ i, Multiset.mem_toFinset.mpr
          ((Polynomial.mem_roots (hpA_ne i)).mpr hroot)⟩)
      exact hs_not_bad hmem
    have hB_ne : ∀ i : Fin t, φ (OMA.S_mo_63828.d (B i)) ^ (q - 1) - 1 ≠ 0 := by
      intro i h0
      have h1 : (Polynomial.aeval s (B i).charpoly) ^ (q - 1) = 1 := by
        have hev : φ (OMA.S_mo_63828.d (B i)) = Polynomial.aeval s (B i).charpoly :=
          OMA.P_mo_63828.eval₂_d_diag (B i) s
        rw [hev] at h0
        exact sub_eq_zero.mp h0
      have hsq : s ^ q = s ^ 2 := by
        have hq1 : q = (q - 1) + 1 := by omega
        calc s ^ q = s ^ ((q - 1) + 1) := by rw [← hq1]
          _ = s ^ (q - 1) * s := pow_succ s (q - 1)
          _ = s * s := by rw [hs_fix]
          _ = s ^ 2 := (sq s).symm
      have hpowq : (Polynomial.aeval s (B i).charpoly) ^ q = Polynomial.aeval s (B i).charpoly := by
        have hq1 : q = (q - 1) + 1 := by omega
        calc (Polynomial.aeval s (B i).charpoly) ^ q
            = (Polynomial.aeval s (B i).charpoly) ^ ((q - 1) + 1) := by rw [← hq1]
          _ = (Polynomial.aeval s (B i).charpoly) ^ (q - 1) * Polynomial.aeval s (B i).charpoly :=
              pow_succ _ _
          _ = 1 * Polynomial.aeval s (B i).charpoly := by rw [h1]
          _ = Polynomial.aeval s (B i).charpoly := one_mul _
      have hfrob : (Polynomial.aeval s (B i).charpoly) ^ q =
          Polynomial.aeval (s ^ 2) (B i).charpoly := by
        rw [OMA.P_mo_63828.aeval_pow_card, hsq]
      have hroot : (pB i).IsRoot s := by
        dsimp [pB, qB, Polynomial.IsRoot]
        rw [Polynomial.eval_map, ← Polynomial.aeval_def, map_sub, Polynomial.aeval_comp,
          map_pow, Polynomial.aeval_X, ← hfrob, hpowq, sub_self]
      have hmem : s ∈ bad := Finset.mem_union_right badA (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ i, Multiset.mem_toFinset.mpr
          ((Polynomial.mem_roots (hpB_ne i)).mpr hroot)⟩)
      exact hs_not_bad hmem
    have hprod_ne : (∏ i : Fin t, φ (OMA.S_mo_63828.d (A i))) *
        (∏ i : Fin t, (φ (OMA.S_mo_63828.d (B i)) ^ (q - 1) - 1)) ≠ 0 := by
      refine mul_ne_zero ?_ ?_
      · exact Finset.prod_ne_zero_iff.mpr fun i _ => hA_ne i
      · exact Finset.prod_ne_zero_iff.mpr fun i _ => hB_ne i
    exact hprod_ne hzero'

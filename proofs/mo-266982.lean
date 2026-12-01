import OMAStatements.S_mo_266982
import Mathlib

open scoped BigOperators TensorProduct

namespace OMA.P_mo_266982

/-! ### Part 1: Homogeneous systems over algebraically closed fields -/

private lemma eval_zero_of_isHomogeneous_pos {F : Type*} [CommSemiring F] {m e : ℕ}
    {p : MvPolynomial (Fin m) F} (he : 0 < e) (hp : p.IsHomogeneous e) :
    MvPolynomial.eval (0 : Fin m → F) p = 0 := by
  rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  by_contra hne
  have hw := hp hne
  have h0 : Finsupp.weight 1 (0 : Fin m →₀ ℕ) = 0 := map_zero _
  omega

private lemma height_ker_eval_zero {F : Type*} [Field F] (m : ℕ) :
    (m : ℕ∞) ≤ (RingHom.ker (MvPolynomial.eval (0 : Fin m → F))).height := by
  let m0 : Ideal (MvPolynomial (Fin m) F) := RingHom.ker (MvPolynomial.eval (0 : Fin m → F))
  have hm0_prime : m0.IsPrime := RingHom.ker_isPrime (MvPolynomial.eval (0 : Fin m → F))
  let ψ : Fin (m + 1) → MvPolynomial (Fin m) F →+* MvPolynomial (Fin m) F := fun j =>
    MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i : Fin m => if i.val < j.val then (0 : MvPolynomial (Fin m) F) else MvPolynomial.X i)
  let P : Fin (m + 1) → PrimeSpectrum (MvPolynomial (Fin m) F) := fun j =>
    ⟨RingHom.ker (ψ j), RingHom.ker_isPrime (ψ j)⟩
  have hstep : ∀ j : Fin m, P j.castSucc < P j.succ := by
    intro j
    change RingHom.ker (ψ j.castSucc) < RingHom.ker (ψ j.succ)
    refine lt_of_le_of_ne ?_ ?_
    · intro p hp
      rw [RingHom.mem_ker] at hp ⊢
      let kill : MvPolynomial (Fin m) F →+* MvPolynomial (Fin m) F :=
        MvPolynomial.eval₂Hom MvPolynomial.C
          (fun i : Fin m => if i = j then (0 : MvPolynomial (Fin m) F) else MvPolynomial.X i)
      have hcomp : ψ j.succ = kill.comp (ψ j.castSucc) := by
        apply MvPolynomial.ringHom_ext
        · intro a; simp [ψ, kill]
        · intro i
          simp only [RingHom.comp_apply, ψ, kill, MvPolynomial.eval₂Hom_X']
          by_cases hlt : i.val < j.val
          · have hlt' : i.val < j.val + 1 := by omega
            simp [hlt, hlt']
          · by_cases heq : i = j
            · subst heq
              simp
            · have hnot : ¬ i.val < j.val + 1 := by
                intro h
                apply heq
                apply Fin.ext
                omega
              simp [hlt, heq, hnot]
      rw [hcomp, RingHom.comp_apply, hp, map_zero]
    · intro heq
      have hmem : (MvPolynomial.X j : MvPolynomial (Fin m) F) ∈ RingHom.ker (ψ j.succ) := by
        rw [RingHom.mem_ker]
        simp [ψ]
      rw [← heq, RingHom.mem_ker] at hmem
      have hval : ψ j.castSucc (MvPolynomial.X j) = MvPolynomial.X j := by
        simp [ψ]
      rw [hval] at hmem
      exact MvPolynomial.X_ne_zero j hmem
  have hlast : P (Fin.last m) = ⟨m0, hm0_prime⟩ := by
    apply PrimeSpectrum.ext
    ext p
    simp only [P, m0, RingHom.mem_ker]
    have hlast_eq : ψ (Fin.last m) = MvPolynomial.C.comp (MvPolynomial.eval (0 : Fin m → F)) := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp [ψ]
      · intro i; simp [ψ]
    rw [hlast_eq, RingHom.comp_apply]
    exact MvPolynomial.C_eq_zero
  let s : LTSeries (PrimeSpectrum (MvPolynomial (Fin m) F)) := ⟨m, P, hstep⟩
  have hle_height :
      (s.length : ℕ∞) ≤ Order.height (⟨m0, hm0_prime⟩ : PrimeSpectrum (MvPolynomial (Fin m) F)) :=
    Order.length_le_height (le_of_eq hlast)
  have h_eq : m0.height = Order.height (⟨m0, hm0_prime⟩ : PrimeSpectrum (MvPolynomial (Fin m) F)) :=
    (⟨m0, hm0_prime⟩ : PrimeSpectrum (MvPolynomial (Fin m) F)).height_eq_orderHeight
  rw [h_eq]
  exact hle_height

private lemma algClosed_homogeneous_system_zero {K : Type*} [Field K] [IsAlgClosed K]
    {m k : ℕ} (f : Fin k → MvPolynomial (Fin m) K) (e : Fin k → ℕ)
    (he : ∀ i, 0 < e i) (hf : ∀ i, (f i).IsHomogeneous (e i)) (hkm : k < m) :
    ∃ x : Fin m → K, x ≠ 0 ∧ ∀ i : Fin k, MvPolynomial.eval x (f i) = 0 := by
  classical
  by_contra hno
  push Not at hno
  let S : Finset (MvPolynomial (Fin m) K) := Finset.univ.image f
  let I : Ideal (MvPolynomial (Fin m) K) := Ideal.span (S : Set (MvPolynomial (Fin m) K))
  let m0 : Ideal (MvPolynomial (Fin m) K) := RingHom.ker (MvPolynomial.eval (0 : Fin m → K))
  have hm0_prime : m0.IsPrime := RingHom.ker_isPrime (MvPolynomial.eval (0 : Fin m → K))
  have hI_le_m0 : I ≤ m0 := by
    rw [Ideal.span_le]
    rintro p hp
    rw [Finset.mem_coe, Finset.mem_image] at hp
    obtain ⟨i, _, rfl⟩ := hp
    exact eval_zero_of_isHomogeneous_pos (he i) (hf i)
  have hzero : MvPolynomial.zeroLocus K I = {(0 : Fin m → K)} := by
    ext x
    rw [MvPolynomial.mem_zeroLocus_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      by_contra hx0
      obtain ⟨i, hi⟩ := hno x hx0
      have hfi : f i ∈ I :=
        Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_univ i)))
      have h0 := hx (f i) hfi
      rw [MvPolynomial.aeval_eq_eval] at h0
      exact hi h0
    · rintro rfl p hp
      rw [MvPolynomial.aeval_eq_eval]
      exact hI_le_m0 hp
  have hvan : MvPolynomial.vanishingIdeal K ({(0 : Fin m → K)} : Set (Fin m → K)) = m0 := by
    ext p
    rw [MvPolynomial.mem_vanishingIdeal_singleton_iff, RingHom.mem_ker, MvPolynomial.aeval_eq_eval]
  have hrad : I.radical = m0 := by
    have hrad0 := MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := K) I
    rw [hzero, hvan] at hrad0
    exact hrad0.symm
  have hmin : m0 ∈ I.minimalPrimes := by
    refine ⟨⟨hm0_prime, hI_le_m0⟩, ?_⟩
    rintro Q ⟨hQ_prime, hI_le_Q⟩ _
    rw [← hrad]
    exact hQ_prime.radical_le_iff.mpr hI_le_Q
  have hupper : m0.height ≤ (S.card : ℕ∞) :=
    Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
  have hScard : S.card ≤ k := by
    calc S.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := by simp
  have hlower : (m : ℕ∞) ≤ m0.height := height_ker_eval_zero m
  have hmk : (m : ℕ∞) ≤ (k : ℕ∞) := hlower.trans (hupper.trans (Nat.cast_le.mpr hScard))
  have hmk_nat : m ≤ k := Nat.cast_le.mp hmk
  omega

/-! ### Part 2: Tsen's Theorem for RatFunc K over an algebraically closed field K -/

private lemma poly_coeff_hom_mul {σ R : Type*} [CommSemiring R] {n₁ n₂ : ℕ}
    {p q : Polynomial (MvPolynomial σ R)}
    (hp : ∀ r, (p.coeff r).IsHomogeneous n₁) (hq : ∀ r, (q.coeff r).IsHomogeneous n₂) :
    ∀ r, ((p * q).coeff r).IsHomogeneous (n₁ + n₂) := by
  intro r
  rw [Polynomial.coeff_mul]
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun ij _ => (hp ij.1).mul (hq ij.2)

private lemma poly_coeff_hom_pow {σ R : Type*} [CommSemiring R] {n : ℕ}
    {p : Polynomial (MvPolynomial σ R)} (hp : ∀ r, (p.coeff r).IsHomogeneous n) :
    ∀ e r, ((p ^ e).coeff r).IsHomogeneous (e * n) := by
  intro e
  induction e with
  | zero =>
    intro r
    rw [pow_zero, Polynomial.coeff_one]
    split_ifs
    · simpa using (MvPolynomial.isHomogeneous_one σ R)
    · exact MvPolynomial.isHomogeneous_zero σ R (0 * n)
  | succ e ih =>
    intro r
    rw [pow_succ, Nat.succ_mul]
    exact poly_coeff_hom_mul ih hp r

private lemma poly_coeff_hom_prod {ι σ R : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → Polynomial (MvPolynomial σ R)) (deg : ι → ℕ)
    (hf : ∀ i ∈ s, ∀ r, ((f i).coeff r).IsHomogeneous (deg i)) :
    ∀ r, ((∏ i ∈ s, f i).coeff r).IsHomogeneous (∑ i ∈ s, deg i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro r
    simp only [Finset.prod_empty, Finset.sum_empty, Polynomial.coeff_one]
    split_ifs
    · exact MvPolynomial.isHomogeneous_one σ R
    · exact MvPolynomial.isHomogeneous_zero σ R 0
  | @insert a s ha ih =>
    intro r
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact poly_coeff_hom_mul (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))) r

private lemma poly_coeff_hom_sub {K : Type*} [CommSemiring K] {d s : ℕ} (i : Fin d) (r : ℕ) :
    ((∑ j : Fin (s + 1),
      Polynomial.C (MvPolynomial.X (i, j) : MvPolynomial (Fin d × Fin (s + 1)) K) *
        Polynomial.X ^ j.val).coeff r).IsHomogeneous 1 := by
  rw [Polynomial.finsetSum_coeff]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs
  · exact MvPolynomial.isHomogeneous_X K (i, j)
  · exact MvPolynomial.isHomogeneous_zero _ K 1

private lemma poly_natDegree_sub_le {K : Type*} [CommSemiring K] {d s : ℕ} (i : Fin d) :
    (∑ j : Fin (s + 1),
      Polynomial.C (MvPolynomial.X (i, j) : MvPolynomial (Fin d × Fin (s + 1)) K) *
        Polynomial.X ^ j.val).natDegree ≤ s := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  omega

private lemma tsen_ratFunc {K : Type*} [Field K] [IsAlgClosed K]
    {d n : ℕ} (hn : 0 < n) (hnd : n < d)
    (P : MvPolynomial (Fin d) (RatFunc K)) (hP : P.IsHomogeneous n) :
    ∃ x : Fin d → RatFunc K, x ≠ 0 ∧ MvPolynomial.eval x P = 0 := by
  classical
  let ι : Polynomial K →+* RatFunc K := algebraMap (Polynomial K) (RatFunc K)
  have hι_inj : Function.Injective ι := RatFunc.algebraMap_injective K
  have hfrac : ∀ c : Fin d →₀ ℕ, ∃ a b : Polynomial K, b ≠ 0 ∧ ι b * P.coeff c = ι a := by
    intro c
    obtain ⟨⟨a, ⟨b, hb⟩⟩, hab⟩ :=
      IsLocalization.surj (nonZeroDivisors (Polynomial K)) (P.coeff c)
    refine ⟨a, b, mem_nonZeroDivisors_iff_ne_zero.mp hb, ?_⟩
    simpa [ι, mul_comm] using hab
  choose num den hden_ne hden_eq using hfrac
  let D : Polynomial K := ∏ c ∈ P.support, den c
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun c _ => hden_ne c
  let Q : MvPolynomial (Fin d) (Polynomial K) :=
    ∑ c ∈ P.support,
      MvPolynomial.monomial c ((∏ c' ∈ P.support.erase c, den c') * num c)
  have hQ_hom : Q.IsHomogeneous n := by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun c hc => ?_
    have hw : Finsupp.weight 1 c = n := hP (MvPolynomial.mem_support_iff.mp hc)
    rw [MvPolynomial.IsHomogeneous]
    intro β hβ
    rw [MvPolynomial.coeff_monomial] at hβ
    split_ifs at hβ with hEq
    · exact hEq ▸ hw
    · exact absurd rfl hβ
  have hQ_map : MvPolynomial.map ι Q = MvPolynomial.C (ι D) * P := by
    apply MvPolynomial.ext
    intro c
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
    simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hc : c ∈ P.support
    · rw [Finset.sum_eq_single c]
      · simp only [ite_true, map_mul]
        have hD_eq : D = (∏ c' ∈ P.support.erase c, den c') * den c :=
          (Finset.prod_erase_mul P.support den hc).symm
        rw [hD_eq, map_mul, mul_assoc, hden_eq c]
      · intro b _ hbc; simp [hbc]
      · intro h; exact absurd hc h
    · rw [Finset.sum_eq_zero]
      · rw [MvPolynomial.notMem_support_iff.mp hc, mul_zero, map_zero]
      · intro b hb
        have hbc : b ≠ c := fun h => hc (h ▸ hb)
        simp [hbc]
  let M : ℕ := Q.support.sup fun c => (Q.coeff c).natDegree
  let s : ℕ := M + 1
  let σ := Fin d × Fin (s + 1)
  let sub : Fin d → Polynomial (MvPolynomial σ K) := fun i =>
    ∑ j : Fin (s + 1), Polynomial.C (MvPolynomial.X (i, j) : MvPolynomial σ K) * Polynomial.X ^ j.val
  let E : Polynomial (MvPolynomial σ K) :=
    MvPolynomial.eval₂ (Polynomial.mapRingHom (MvPolynomial.C : K →+* MvPolynomial σ K)) sub Q
  have hE_eq : E = ∑ c ∈ Q.support,
      Polynomial.map (MvPolynomial.C : K →+* MvPolynomial σ K) (Q.coeff c) *
        ∏ i : Fin d, (sub i) ^ (c i) := by
    simp only [E, MvPolynomial.eval₂_eq']
    rfl
  have hE_hom : ∀ r, (E.coeff r).IsHomogeneous n := by
    intro r
    rw [hE_eq, Polynomial.finsetSum_coeff]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun c hc => ?_
    have h0 : ∀ t, ((Polynomial.map (MvPolynomial.C : K →+* MvPolynomial σ K) (Q.coeff c)).coeff t).IsHomogeneous 0 := by
      intro t
      rw [Polynomial.coeff_map]
      exact MvPolynomial.isHomogeneous_C _ _
    have hprod : ∀ t, ((∏ i : Fin d, (sub i) ^ (c i)).coeff t).IsHomogeneous (∑ i : Fin d, c i * 1) :=
      poly_coeff_hom_prod Finset.univ (fun i => (sub i) ^ (c i)) (fun i => c i * 1)
        (fun i _ => poly_coeff_hom_pow (poly_coeff_hom_sub i) (c i))
    have hsum_c : ∑ i : Fin d, c i * 1 = n := by
      have hw : Finsupp.weight 1 c = n := hQ_hom (MvPolynomial.mem_support_iff.mp hc)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hw
    rw [hsum_c] at hprod
    simpa only [zero_add] using poly_coeff_hom_mul h0 hprod r
  have hE_deg : E.natDegree ≤ M + n * s := by
    rw [hE_eq]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun c hc => ?_
    refine (Polynomial.natDegree_mul_le).trans ?_
    have h1 : (Polynomial.map (MvPolynomial.C : K →+* MvPolynomial σ K) (Q.coeff c)).natDegree ≤ M := by
      refine Polynomial.natDegree_map_le.trans ?_
      exact Finset.le_sup (f := fun b => (Q.coeff b).natDegree) hc
    have h2 : (∏ i : Fin d, (sub i) ^ (c i)).natDegree ≤ n * s := by
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      have hle : ∑ i : Fin d, ((sub i) ^ (c i)).natDegree ≤ ∑ i : Fin d, c i * s := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left _ (poly_natDegree_sub_le i))
      have hsum_c : ∑ i : Fin d, c i = n := by
        have hw : Finsupp.weight 1 c = n := hQ_hom (MvPolynomial.mem_support_iff.mp hc)
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hw
      calc ∑ i : Fin d, ((sub i) ^ (c i)).natDegree
          ≤ ∑ i : Fin d, c i * s := hle
        _ = (∑ i : Fin d, c i) * s := (Finset.sum_mul _ _ _).symm
        _ = n * s := by rw [hsum_c]
    omega
  let eσ : σ ≃ Fin (d * (s + 1)) := finProdFinEquiv
  let eqs : Fin (M + n * s + 1) → MvPolynomial (Fin (d * (s + 1))) K :=
    fun r => MvPolynomial.rename eσ (E.coeff r.val)
  have heqs_hom : ∀ r, (eqs r).IsHomogeneous n := by
    intro r
    have hsum : MvPolynomial.rename eσ (E.coeff r.val) =
        ∑ c ∈ (E.coeff r.val).support,
          MvPolynomial.monomial (Finsupp.mapDomain eσ c) ((E.coeff r.val).coeff c) := by
      conv_lhs => rw [(E.coeff r.val).as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      exact MvPolynomial.rename_monomial eσ c _
    rw [show eqs r = MvPolynomial.rename eσ (E.coeff r.val) from rfl, hsum]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun c hc => ?_
    have hw : Finsupp.weight 1 c = n := hE_hom r.val (MvPolynomial.mem_support_iff.mp hc)
    intro β hβ
    rw [MvPolynomial.coeff_monomial] at hβ
    split_ifs at hβ with hEq
    · rw [← hEq, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp)]
      simpa [Finsupp.weight_apply] using hw
    · exact absurd rfl hβ
  have hcount : M + n * s + 1 < d * (s + 1) := by
    have h1 : n + 1 ≤ d := hnd
    have h2 : (n + 1) * (s + 1) ≤ d * (s + 1) := Nat.mul_le_mul_right _ h1
    dsimp only [s] at h2 ⊢
    nlinarith
  obtain ⟨y0, hy0_ne, hy0_zero⟩ :=
    algClosed_homogeneous_system_zero eqs (fun _ => n) (fun _ => hn) heqs_hom hcount
  let y : σ → K := y0 ∘ eσ
  have hy_ne : y ≠ 0 := by
    intro h0
    apply hy0_ne
    ext idx
    have := congrFun h0 (eσ.symm idx)
    simpa [y] using this
  have hE_eval_zero : Polynomial.map (MvPolynomial.eval y) E = 0 := by
    ext r
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hr : r < M + n * s + 1
    · have h0 := hy0_zero ⟨r, hr⟩
      simp only [eqs, MvPolynomial.eval_rename] at h0
      exact h0
    · have hgt : E.natDegree < r := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero]
  let g : Fin d → Polynomial K := fun i =>
    ∑ j : Fin (s + 1), Polynomial.C (y (i, j)) * Polynomial.X ^ j.val
  have hg_ne : g ≠ 0 := by
    intro hg0
    apply hy_ne
    funext ⟨i, j⟩
    have hgi : g i = 0 := congrFun hg0 i
    have hcoeff : (g i).coeff j.val = 0 := by rw [hgi, Polynomial.coeff_zero]
    rw [Polynomial.finsetSum_coeff] at hcoeff
    rw [Finset.sum_eq_single j] at hcoeff
    · simpa [Polynomial.coeff_C_mul_X_pow] using hcoeff
    · intro j' _ hj'
      have hval : j.val ≠ j'.val := fun h => hj' (Fin.ext h.symm)
      rw [Polynomial.coeff_C_mul_X_pow, if_neg hval]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hQ_eval_zero : MvPolynomial.eval g Q = 0 := by
    have hhom := MvPolynomial.hom_eval₂ Q
      (Polynomial.mapRingHom (MvPolynomial.C : K →+* MvPolynomial σ K))
      (Polynomial.mapRingHom (MvPolynomial.eval y : MvPolynomial σ K →+* K))
      sub
    have hcomp : (Polynomial.mapRingHom (MvPolynomial.eval y : MvPolynomial σ K →+* K)).comp
        (Polynomial.mapRingHom (MvPolynomial.C : K →+* MvPolynomial σ K)) =
        RingHom.id (Polynomial K) := by
      apply Polynomial.ringHom_ext
      · intro a; simp
      · simp
    have hsub : (fun i => Polynomial.map (MvPolynomial.eval y) (sub i)) = g := by
      funext i
      simp only [sub, g, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, MvPolynomial.eval_X]
    have h1 : Polynomial.map (MvPolynomial.eval y) E = MvPolynomial.eval g Q := by
      change (Polynomial.mapRingHom (MvPolynomial.eval y)) E = MvPolynomial.eval₂ (RingHom.id _) g Q
      rw [hhom, hcomp]
      exact congrArg (fun f => MvPolynomial.eval₂ (RingHom.id _) f Q) hsub
    rw [← h1, hE_eval_zero]
  let x : Fin d → RatFunc K := fun i => ι (g i)
  refine ⟨x, ?_, ?_⟩
  · intro hx0
    apply hg_ne
    funext i
    exact hι_inj (by simpa [x] using congrFun hx0 i)
  · have hev : ι (MvPolynomial.eval g Q) = MvPolynomial.eval x (MvPolynomial.map ι Q) := by
      rw [MvPolynomial.eval_map]
      have hhe := MvPolynomial.hom_eval₂ Q (RingHom.id (Polynomial K)) ι g
      rw [RingHom.comp_id] at hhe
      exact hhe
    rw [hQ_eval_zero, map_zero, hQ_map, map_mul, MvPolynomial.eval_C] at hev
    have hιD : ι D ≠ 0 := fun h => hD_ne (hι_inj (by simpa using h))
    exact (mul_eq_zero.mp hev.symm).resolve_left hιD

/-! ### Part 3: Base change of a central division algebra is simple -/

private lemma isSimpleRing_baseChange_division {k L D : Type*}
    [Field k] [Field L] [Algebra k L]
    [DivisionRing D] [Algebra k D] [Algebra.IsCentral k D] :
    IsSimpleRing (L ⊗[k] D) := by
  classical
  let B := Module.Basis.ofVectorSpace k L
  let ι := Module.Basis.ofVectorSpaceIndex k L
  let coord : ι → (L ⊗[k] D) →ₗ[k] D := fun i =>
    (TensorProduct.lid k D).toLinearMap.comp (TensorProduct.map (B.coord i) LinearMap.id)
  have hcoord_tmul : ∀ (i : ι) (a : L) (d : D), coord i (a ⊗ₜ[k] d) = (B.repr a i) • d := by
    intro i a d
    simp [coord, TensorProduct.lid_tmul, Module.Basis.coord_apply]
  have hcoord_left_mul : ∀ (i : ι) (x : D) (z : L ⊗[k] D),
      coord i ((1 ⊗ₜ[k] x) * z) = x * coord i z := by
    intro i x z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a d =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hcoord_tmul, hcoord_tmul, mul_smul_comm]
    | add z₁ z₂ ih₁ ih₂ =>
      rw [mul_add, map_add, map_add, mul_add, ih₁, ih₂]
  have hcoord_right_mul : ∀ (i : ι) (x : D) (z : L ⊗[k] D),
      coord i (z * (1 ⊗ₜ[k] x)) = coord i z * x := by
    intro i x z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a d =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, hcoord_tmul, hcoord_tmul, smul_mul_assoc]
    | add z₁ z₂ ih₁ ih₂ =>
      rw [add_mul, map_add, map_add, add_mul, ih₁, ih₂]
  have hexists_finset : ∀ z : L ⊗[k] D, ∃ s : Finset ι,
      (∀ i, coord i z ≠ 0 → i ∈ s) ∧ z = ∑ i ∈ s, B i ⊗ₜ[k] coord i z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero =>
      refine ⟨∅, by simp, by simp⟩
    | tmul a d =>
      refine ⟨(B.repr a).support, ?_, ?_⟩
      · intro i hi
        rw [hcoord_tmul] at hi
        rw [Finsupp.mem_support_iff]
        intro h0
        apply hi
        rw [h0, zero_smul]
      · conv_lhs => rw [← B.linearCombination_repr a]
        rw [Finsupp.linearCombination_apply, Finsupp.sum, TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hcoord_tmul, TensorProduct.smul_tmul]
    | add z₁ z₂ ih₁ ih₂ =>
      obtain ⟨s₁, hs₁, hz₁⟩ := ih₁
      obtain ⟨s₂, hs₂, hz₂⟩ := ih₂
      refine ⟨s₁ ∪ s₂, ?_, ?_⟩
      · intro i hi
        rw [map_add] at hi
        by_contra hnot
        rw [Finset.mem_union, not_or] at hnot
        have h1 : coord i z₁ = 0 := by_contra fun h => hnot.1 (hs₁ i h)
        have h2 : coord i z₂ = 0 := by_contra fun h => hnot.2 (hs₂ i h)
        exact hi (by rw [h1, h2, add_zero])
      · have hext₁ : ∑ i ∈ s₁, B i ⊗ₜ[k] coord i z₁ = ∑ i ∈ s₁ ∪ s₂, B i ⊗ₜ[k] coord i z₁ := by
          refine Finset.sum_subset Finset.subset_union_left fun i _ hi => ?_
          have h0 : coord i z₁ = 0 := by_contra fun h => hi (hs₁ i h)
          rw [h0, TensorProduct.tmul_zero]
        have hext₂ : ∑ i ∈ s₂, B i ⊗ₜ[k] coord i z₂ = ∑ i ∈ s₁ ∪ s₂, B i ⊗ₜ[k] coord i z₂ := by
          refine Finset.sum_subset Finset.subset_union_right fun i _ hi => ?_
          have h0 : coord i z₂ = 0 := by_contra fun h => hi (hs₂ i h)
          rw [h0, TensorProduct.tmul_zero]
        conv_lhs => rw [hz₁, hz₂, hext₁, hext₂, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_add, TensorProduct.tmul_add]
  have hcoord_eq_zero : ∀ z : L ⊗[k] D, (∀ i, coord i z = 0) → z = 0 := by
    intro z hz
    obtain ⟨s, _, hsum⟩ := hexists_finset z
    rw [hsum]
    exact Finset.sum_eq_zero fun i _ => by rw [hz i, TensorProduct.tmul_zero]
  have h_nontriv : Nontrivial (L ⊗[k] D) := by
    refine ⟨⟨1, 0, fun h => ?_⟩⟩
    have h1 : (1 : L) ≠ 0 := one_ne_zero
    have hsupp : (B.repr (1 : L)).support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      intro h0
      exact h1 (B.repr.injective (by simp [h0]))
    obtain ⟨i₀, hi₀⟩ := hsupp
    have hc := congrArg (coord i₀) h
    change coord i₀ (1 ⊗ₜ[k] (1 : D)) = coord i₀ 0 at hc
    rw [hcoord_tmul, map_zero, smul_eq_zero] at hc
    rcases hc with hL | hD
    · exact (Finsupp.mem_support_iff.mp hi₀) hL
    · exact one_ne_zero hD
  rw [isSimpleRing_iff_isTwoSided_imp]
  refine ⟨h_nontriv, fun I hI => ?_⟩
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · right
    have hne : ∃ z ∈ I, z ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hbot
      rw [eq_bot_iff]
      intro z hz
      exact Ideal.mem_bot.mpr (hall z hz)
    let supp : (L ⊗[k] D) → Finset ι := fun z =>
      (hexists_finset z).choose.filter fun i => coord i z ≠ 0
    have hmem_supp : ∀ z i, i ∈ supp z ↔ coord i z ≠ 0 := by
      intro z i
      simp only [supp, Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨(hexists_finset z).choose_spec.1 i h, h⟩⟩
    have hsum_supp : ∀ z : L ⊗[k] D, z = ∑ i ∈ supp z, B i ⊗ₜ[k] coord i z := by
      intro z
      conv_lhs => rw [(hexists_finset z).choose_spec.2]
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot => ?_).symm
      rw [Finset.mem_filter] at hnot
      push Not at hnot
      rw [hnot hi, TensorProduct.tmul_zero]
    have hex_card : ∃ r : ℕ, ∃ z ∈ I, z ≠ 0 ∧ (supp z).card = r := by
      obtain ⟨z, hzI, hz0⟩ := hne
      exact ⟨(supp z).card, z, hzI, hz0, rfl⟩
    let r := Nat.find hex_card
    obtain ⟨z, hzI, hz0, hcard⟩ := Nat.find_spec hex_card
    have hsupp_ne : (supp z).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply hz0
      apply hcoord_eq_zero
      intro i
      by_contra hci
      have : i ∈ supp z := (hmem_supp z i).mpr hci
      rw [hemp] at this
      exact Finset.notMem_empty i this
    obtain ⟨i₀, hi₀⟩ := hsupp_ne
    have hd₀ : coord i₀ z ≠ 0 := (hmem_supp z i₀).mp hi₀
    let z' : L ⊗[k] D := (1 ⊗ₜ[k] (coord i₀ z)⁻¹) * z
    have hz'I : z' ∈ I := I.mul_mem_left _ hzI
    have hz'_coord : ∀ i, coord i z' = (coord i₀ z)⁻¹ * coord i z :=
      fun i => hcoord_left_mul i (coord i₀ z)⁻¹ z
    have hz'_i₀ : coord i₀ z' = 1 := by
      rw [hz'_coord i₀, inv_mul_cancel₀ hd₀]
    have hz'_supp : supp z' = supp z := by
      ext i
      rw [hmem_supp, hmem_supp, hz'_coord]
      exact ⟨fun h => fun h0 => h (by rw [h0, mul_zero]),
             fun h => mul_ne_zero (inv_ne_zero hd₀) h⟩
    have hz'_central : ∀ i, coord i z' ∈ Subalgebra.center k D := by
      intro i
      rw [Subalgebra.mem_center_iff]
      intro x
      let w : L ⊗[k] D := (1 ⊗ₜ[k] x) * z' - z' * (1 ⊗ₜ[k] x)
      have hwI : w ∈ I := I.sub_mem (I.mul_mem_left _ hz'I) (hI.mul_mem_of_left _ hz'I)
      have hw_coord : ∀ j, coord j w = x * coord j z' - coord j z' * x := by
        intro j
        simp only [w, map_sub, hcoord_left_mul, hcoord_right_mul]
      have hw_zero : w = 0 := by
        by_contra hwne
        have hss : supp w ⊂ supp z' := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun j hj => ?_, fun heq => ?_⟩
          · rw [hmem_supp, hw_coord] at hj
            rw [hmem_supp]
            intro h0
            apply hj
            rw [h0, mul_zero, zero_mul, sub_self]
          · have : i₀ ∈ supp w := by
              rw [heq, hz'_supp]
              exact hi₀
            rw [hmem_supp, hw_coord, hz'_i₀, mul_one, one_mul, sub_self] at this
            exact this rfl
        have hlt : (supp w).card < Nat.find hex_card := by
          rw [← hcard, ← hz'_supp]
          exact Finset.card_lt_card hss
        exact Nat.find_min hex_card hlt ⟨w, hwI, hwne, rfl⟩
      have hwi := hw_coord i
      rw [hw_zero, map_zero] at hwi
      exact (sub_eq_zero.mp hwi.symm)
    have hcoeff_k : ∀ i, ∃ c : k, coord i z' = algebraMap k D c := by
      intro i
      have hmem := hz'_central i
      rw [Algebra.IsCentral.center_eq_bot, Algebra.mem_bot] at hmem
      obtain ⟨c, hc⟩ := hmem
      exact ⟨c, hc.symm⟩
    choose c hc using hcoeff_k
    let u : L := ∑ i ∈ supp z', c i • B i
    have hz'_eq : z' = u ⊗ₜ[k] (1 : D) := by
      conv_lhs => rw [hsum_supp z']
      simp only [u, TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hc i, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    have hu_ne : u ≠ 0 := by
      intro hu0
      have hz'0 : z' = 0 := by rw [hz'_eq, hu0, TensorProduct.zero_tmul]
      have : coord i₀ z' = 0 := by rw [hz'0, map_zero]
      rw [hz'_i₀] at this
      exact one_ne_zero this
    have h1I : (1 : L ⊗[k] D) ∈ I := by
      have hmul : (u⁻¹ ⊗ₜ[k] (1 : D)) * z' ∈ I := I.mul_mem_left _ hz'I
      rw [hz'_eq, Algebra.TensorProduct.tmul_mul_tmul, inv_mul_cancel₀ hu_ne, mul_one] at hmul
      exact hmul
    exact Ideal.eq_top_of_isUnit_mem I h1I isUnit_one

/-! ### Part 4: Reduced norm descent and triviality of Br(RatFunc K) -/

private lemma mvpoly_coeff_pow {σ R : Type*} [CommSemiring R] (p : MvPolynomial σ R) :
    ∀ (n : ℕ) (c : σ →₀ ℕ),
      ∃ s : Finset (Fin n → (σ →₀ ℕ)),
        (∀ f ∈ s, ∑ j : Fin n, f j = c) ∧
        (∀ f : Fin n → (σ →₀ ℕ),
          (∑ j : Fin n, f j = c ∧ ∀ j, f j ∈ p.support) → f ∈ s) ∧
        (p ^ n).coeff c = ∑ f ∈ s, ∏ j : Fin n, p.coeff (f j) := by
  classical
  intro n
  induction n with
  | zero =>
    intro c
    by_cases hc : c = 0
    · subst hc
      refine ⟨{Fin.elim0}, ?_, ?_, ?_⟩
      · intro f _; simp
      · intro f _; simp [Subsingleton.elim f Fin.elim0]
      · simp
    · refine ⟨∅, ?_, ?_, ?_⟩
      · intro f hf; exact absurd hf (Finset.notMem_empty f)
      · intro f ⟨hf, _⟩
        simp only [Finset.univ_eq_empty, Finset.sum_empty] at hf
        exact absurd hf.symm hc
      · simp [MvPolynomial.coeff_one, Ne.symm hc]
  | succ n ih =>
    intro c
    let ad := Finset.HasAntidiagonal.antidiagonal c
    have ih' : ∀ x ∈ ad, ∃ s : Finset (Fin n → (σ →₀ ℕ)),
        (∀ f ∈ s, ∑ j : Fin n, f j = x.1) ∧
        (∀ f, (∑ j : Fin n, f j = x.1 ∧ ∀ j, f j ∈ p.support) → f ∈ s) ∧
        (p ^ n).coeff x.1 = ∑ f ∈ s, ∏ j : Fin n, p.coeff (f j) :=
      fun x _ => ih x.1
    choose sf hsf_sum hsf_mem hsf_eq using ih'
    let snoc : (Fin n → (σ →₀ ℕ)) → (σ →₀ ℕ) → (Fin (n + 1) → (σ →₀ ℕ)) :=
      fun f a => Fin.snoc (α := fun _ => σ →₀ ℕ) f a
    let S : Finset (Fin (n + 1) → (σ →₀ ℕ)) :=
      ad.attach.biUnion fun x => (sf x.1 x.2).image fun f => snoc f x.1.2
    refine ⟨S, ?_, ?_, ?_⟩
    · intro g hg
      rw [Finset.mem_biUnion] at hg
      obtain ⟨x, _, hgx⟩ := hg
      rw [Finset.mem_image] at hgx
      obtain ⟨f, hf, rfl⟩ := hgx
      rw [Fin.sum_univ_castSucc]
      simp only [snoc, Fin.snoc_castSucc, Fin.snoc_last]
      rw [hsf_sum x.1 x.2 f hf]
      exact Finset.HasAntidiagonal.mem_antidiagonal.mp x.2
    · intro f ⟨hfsum, hfsupp⟩
      let x : (σ →₀ ℕ) × (σ →₀ ℕ) := (∑ j : Fin n, f j.castSucc, f (Fin.last n))
      have hx_ad : x ∈ ad := by
        rw [Finset.HasAntidiagonal.mem_antidiagonal]
        have := Fin.sum_univ_castSucc (fun j : Fin (n + 1) => f j)
        exact this.symm.trans hfsum
      rw [Finset.mem_biUnion]
      refine ⟨⟨x, hx_ad⟩, Finset.mem_attach _ _, ?_⟩
      rw [Finset.mem_image]
      refine ⟨Fin.init f, hsf_mem x hx_ad (Fin.init f) ⟨rfl, fun j => hfsupp j.castSucc⟩, ?_⟩
      exact Fin.snoc_init_self f
    · rw [pow_succ, MvPolynomial.coeff_mul]
      have hdisj : ∀ x₁ ∈ ad.attach, ∀ x₂ ∈ ad.attach, x₁ ≠ x₂ →
          Disjoint ((sf x₁.1 x₁.2).image fun f => snoc f x₁.1.2)
            ((sf x₂.1 x₂.2).image fun f => snoc f x₂.1.2) := by
        intro x₁ _ x₂ _ hne
        rw [Finset.disjoint_left]
        intro g hg₁ hg₂
        rw [Finset.mem_image] at hg₁ hg₂
        obtain ⟨f₁, _, rfl⟩ := hg₁
        obtain ⟨f₂, _, heq⟩ := hg₂
        have hlast : x₁.1.2 = x₂.1.2 := by
          have := congrFun heq (Fin.last n)
          simpa [snoc, Fin.snoc_last] using this.symm
        have hsum1 : x₁.1.1 + x₁.1.2 = c := Finset.HasAntidiagonal.mem_antidiagonal.mp x₁.2
        have hsum2 : x₂.1.1 + x₂.1.2 = c := Finset.HasAntidiagonal.mem_antidiagonal.mp x₂.2
        have hfst : x₁.1.1 = x₂.1.1 := by
          have : x₁.1.1 + x₁.1.2 = x₂.1.1 + x₁.1.2 := by rw [hsum1, hlast, hsum2]
          exact add_right_cancel this
        exact hne (Subtype.ext (Prod.ext hfst hlast))
      rw [Finset.sum_biUnion (fun a ha b hb hne => hdisj a ha b hb hne)]
      rw [← Finset.sum_attach ad]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hinj : Set.InjOn (fun f : Fin n → (σ →₀ ℕ) => snoc f x.1.2) (sf x.1 x.2) := by
        intro f₁ _ f₂ _ heq
        funext j
        have := congrFun heq j.castSucc
        simpa [snoc, Fin.snoc_castSucc] using this
      rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
      rw [hsf_eq x.1 x.2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Fin.prod_univ_castSucc]
      simp [snoc, Fin.snoc_castSucc, Fin.snoc_last]

private lemma descent_hom_root {k kbar : Type*} [Field k] [CharZero k]
    [Field kbar] [Algebra k kbar] {d n : ℕ} (hn : 0 < n) (hd : 0 < d)
    (N : MvPolynomial (Fin d) kbar) (hN_hom : N.IsHomogeneous n)
    (hN_one : N.coeff (Finsupp.single ⟨0, hd⟩ n) = 1)
    (R : MvPolynomial (Fin d) k)
    (hpow : MvPolynomial.map (algebraMap k kbar) R = N ^ n) :
    ∀ c : Fin d →₀ ℕ, N.coeff c ∈ Set.range (algebraMap k kbar) := by
  classical
  let i0 : Fin d := ⟨0, hd⟩
  let w : (Fin d →₀ ℕ) → ℕ := fun c => ∑ i ∈ Finset.univ.erase i0, c i
  have hw_eq : ∀ c : Fin d →₀ ℕ, c i0 + w c = Finsupp.weight 1 c := by
    intro c
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp only [w, smul_eq_mul, Pi.one_apply, mul_one]
    exact Finset.add_sum_erase Finset.univ (fun i => c i) (Finset.mem_univ i0)
  have hsingle_of_w0 : ∀ c : Fin d →₀ ℕ, Finsupp.weight 1 c = n → w c = 0 →
      c = Finsupp.single i0 n := by
    intro c hwt hw0
    ext i
    by_cases hi : i = i0
    · subst hi
      have := hw_eq c
      rw [hw0, add_zero, hwt] at this
      simpa using this
    · have hmem : i ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
      have h0 : c i = 0 := (Finset.sum_eq_zero_iff.mp hw0) i hmem
      simp [Ne.symm hi, h0]
  have hmain : ∀ m : ℕ, ∀ c : Fin d →₀ ℕ, w c = m → N.coeff c ∈ Set.range (algebraMap k kbar) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro c hwc
      by_cases hsupp : c ∈ N.support
      · have hc_wt : Finsupp.weight 1 c = n := hN_hom (MvPolynomial.mem_support_iff.mp hsupp)
        by_cases hm0 : m = 0
        · rw [hm0] at hwc
          rw [hsingle_of_w0 c hc_wt hwc, hN_one]
          exact ⟨1, map_one _⟩
        · let c0 : Fin d →₀ ℕ := Finsupp.single i0 n
          let c' : Fin d →₀ ℕ := c + Finsupp.single i0 ((n - 1) * n)
          have hw_c' : w c' = m := by
            simp only [c', w, Finsupp.add_apply]
            have : ∀ i ∈ Finset.univ.erase i0, (Finsupp.single i0 ((n - 1) * n)) i = 0 := by
              intro i hi
              exact Finsupp.single_eq_of_ne (Finset.mem_erase.mp hi).1
            calc ∑ i ∈ Finset.univ.erase i0, (c i + (Finsupp.single i0 ((n - 1) * n)) i)
                = ∑ i ∈ Finset.univ.erase i0, c i :=
                  Finset.sum_congr rfl fun i hi => by rw [this i hi, add_zero]
              _ = m := hwc
          obtain ⟨s, hs_sum, hs_mem, hs_eq⟩ := mvpoly_coeff_pow N n c'
          let sp : Fin n → (Fin n → (Fin d →₀ ℕ)) := fun j0 j => if j = j0 then c else c0
          have hsp_inj : Function.Injective sp := by
            intro j₁ j₂ heq
            by_contra hne
            have h1 := congrFun heq j₁
            simp only [sp, ite_true, if_neg hne] at h1
            have hw1 : w c = w c0 := congrArg w h1
            have hwc0 : w c0 = 0 := by
              refine Finset.sum_eq_zero fun i hi => ?_
              exact Finsupp.single_eq_of_ne (Finset.mem_erase.mp hi).1
            omega
          have hsp_mem : ∀ j0 : Fin n, sp j0 ∈ s := by
            intro j0
            apply hs_mem
            refine ⟨?_, ?_⟩
            · have hsum : ∑ j : Fin n, sp j0 j = c + ∑ j ∈ Finset.univ.erase j0, c0 := by
                rw [← Finset.add_sum_erase Finset.univ (sp j0) (Finset.mem_univ j0)]
                simp only [sp, ite_true]
                congr 1
                refine Finset.sum_congr rfl fun j hj => ?_
                simp [(Finset.mem_erase.mp hj).1]
              rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j0),
                Finset.card_univ, Fintype.card_fin]
              ext i
              simp [c', c0, Finsupp.single_apply]
            · intro j
              simp only [sp]
              split_ifs
              · exact hsupp
              · rw [MvPolynomial.mem_support_iff]
                change N.coeff (Finsupp.single ⟨0, hd⟩ n) ≠ 0
                rw [hN_one]
                exact one_ne_zero
          let T : Finset (Fin n → (Fin d →₀ ℕ)) := Finset.univ.image sp
          have hT_sub : T ⊆ s := by
            intro f hf
            rw [Finset.mem_image] at hf
            obtain ⟨j0, _, rfl⟩ := hf
            exact hsp_mem j0
          have hsplit : (N ^ n).coeff c' =
              (∑ f ∈ T, ∏ j : Fin n, N.coeff (f j)) +
              (∑ f ∈ s \ T, ∏ j : Fin n, N.coeff (f j)) := by
            rw [hs_eq, ← Finset.sum_sdiff hT_sub, add_comm]
          have hT_val : ∑ f ∈ T, ∏ j : Fin n, N.coeff (f j) = (n : kbar) * N.coeff c := by
            rw [Finset.sum_image (fun a _ b _ h => hsp_inj h)]
            have hterm : ∀ j0 : Fin n, ∏ j : Fin n, N.coeff (sp j0 j) = N.coeff c := by
              intro j0
              rw [← Finset.mul_prod_erase Finset.univ (fun j => N.coeff (sp j0 j)) (Finset.mem_univ j0)]
              simp only [sp, ite_true]
              have h1 : ∏ j ∈ Finset.univ.erase j0, N.coeff (if j = j0 then c else c0) = 1 := by
                refine Finset.prod_eq_one fun j hj => ?_
                rw [if_neg (Finset.mem_erase.mp hj).1]
                exact hN_one
              rw [h1, mul_one]
            simp [hterm]
          have hrest_range : (∑ f ∈ s \ T, ∏ j : Fin n, N.coeff (f j)) ∈
              Set.range (algebraMap k kbar) := by
            suffices h : ∀ f ∈ s \ T, (∏ j : Fin n, N.coeff (f j)) ∈ Set.range (algebraMap k kbar) by
              choose g hg using h
              refine ⟨∑ f ∈ (s \ T).attach, g f.1 f.2, ?_⟩
              rw [map_sum]
              rw [← Finset.sum_attach (s \ T)]
              exact Finset.sum_congr rfl fun f _ => hg f.1 f.2
            intro f hf
            rw [Finset.mem_sdiff] at hf
            by_cases hprod0 : ∃ j : Fin n, f j ∉ N.support
            · obtain ⟨j, hj⟩ := hprod0
              have h0 : ∏ j' : Fin n, N.coeff (f j') = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ j) (MvPolynomial.notMem_support_iff.mp hj)
              rw [h0]
              exact ⟨0, map_zero _⟩
            · push Not at hprod0
              have hsum_eq : ∑ j : Fin n, f j = c' := hs_sum f hf.1
              have hlt_all : ∀ j : Fin n, w (f j) < m := by
                intro j
                have hsum_w : ∑ j' : Fin n, w (f j') = m := by
                  calc ∑ j' : Fin n, w (f j')
                      = ∑ j' : Fin n, ∑ i ∈ Finset.univ.erase i0, f j' i := rfl
                    _ = ∑ i ∈ Finset.univ.erase i0, ∑ j' : Fin n, f j' i := Finset.sum_comm
                    _ = ∑ i ∈ Finset.univ.erase i0, c' i := by
                      refine Finset.sum_congr rfl fun i _ => ?_
                      rw [← hsum_eq, Finsupp.finsetSum_apply]
                    _ = m := hw_c'
                have hle : w (f j) ≤ m := by
                  rw [← hsum_w]
                  exact Finset.single_le_sum (f := fun j' => w (f j'))
                    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
                rcases lt_or_eq_of_le hle with hlt | heq
                · exact hlt
                · exfalso
                  apply hf.2
                  rw [Finset.mem_image]
                  refine ⟨j, Finset.mem_univ j, ?_⟩
                  have hrest0 : ∑ j' ∈ Finset.univ.erase j, w (f j') = 0 := by
                    have h1 := Finset.add_sum_erase Finset.univ (fun j' => w (f j')) (Finset.mem_univ j)
                    rw [hsum_w, heq] at h1
                    omega
                  have hfj'_eq : ∀ j' : Fin n, j' ≠ j → f j' = c0 := by
                    intro j' hj'
                    have hw0 : w (f j') = 0 :=
                      (Finset.sum_eq_zero_iff.mp hrest0) j' (Finset.mem_erase.mpr ⟨hj', Finset.mem_univ j'⟩)
                    have hwt : Finsupp.weight 1 (f j') = n :=
                      hN_hom (MvPolynomial.mem_support_iff.mp (hprod0 j'))
                    exact hsingle_of_w0 (f j') hwt hw0
                  have hfj_eq : f j = c := by
                    have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ j)
                    rw [hsum_eq] at h1
                    have h2 : ∑ j' ∈ Finset.univ.erase j, f j' = Finsupp.single i0 ((n - 1) * n) := by
                      calc ∑ j' ∈ Finset.univ.erase j, f j'
                          = ∑ j' ∈ Finset.univ.erase j, c0 :=
                            Finset.sum_congr rfl fun j' hj' => hfj'_eq j' (Finset.mem_erase.mp hj').1
                        _ = (n - 1) • c0 := by
                          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
                            Finset.card_univ, Fintype.card_fin]
                        _ = Finsupp.single i0 ((n - 1) * n) := by
                          ext i; simp [c0, Finsupp.single_apply]
                    rw [h2] at h1
                    exact add_right_cancel h1
                  funext j'
                  simp only [sp]
                  split_ifs with hjj
                  · subst hjj; exact hfj_eq.symm
                  · exact (hfj'_eq j' hjj).symm
              have hmem_each : ∀ j : Fin n, N.coeff (f j) ∈ Set.range (algebraMap k kbar) :=
                fun j => ih (w (f j)) (hlt_all j) (f j) rfl
              choose a ha using hmem_each
              refine ⟨∏ j : Fin n, a j, ?_⟩
              rw [map_prod]
              exact Finset.prod_congr rfl fun j _ => ha j
          -- Solve (n : kbar) * N.coeff c = (N ^ n).coeff c' - rest
          have hpow_mem : (N ^ n).coeff c' ∈ Set.range (algebraMap k kbar) := by
            rw [← hpow, MvPolynomial.coeff_map]
            exact ⟨R.coeff c', rfl⟩
          obtain ⟨r1, hr1⟩ := hpow_mem
          obtain ⟨r2, hr2⟩ := hrest_range
          have hn_ne : (n : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
          refine ⟨(r1 - r2) / (n : k), ?_⟩
          have heq_bar : (n : kbar) * N.coeff c = algebraMap k kbar (r1 - r2) := by
            rw [map_sub, hr1, hr2, hsplit, hT_val]
            ring
          rw [map_div₀, map_natCast, ← heq_bar]
          have hn_bar : (n : kbar) ≠ 0 := by
            rw [← map_natCast (algebraMap k kbar)]
            exact (map_ne_zero (algebraMap k kbar)).mpr hn_ne
          field_simp [hn_bar]
      · rw [MvPolynomial.notMem_support_iff.mp hsupp]
        exact ⟨0, map_zero _⟩
  exact fun c => hmain (w c) c rfl

private lemma det_linear_combo_isHomogeneous {F : Type*} [CommRing F] {d n : ℕ}
    (M : Fin d → Matrix (Fin n) (Fin n) F) :
    (Matrix.of (fun r c : Fin n =>
      ∑ i : Fin d, MvPolynomial.C (M i r c) * MvPolynomial.X i)).det.IsHomogeneous n := by
  rw [Matrix.det_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ => ?_
  have h1 : ∀ r : Fin n, (∑ i : Fin d, MvPolynomial.C (M i (σ r) r) * MvPolynomial.X i).IsHomogeneous 1 := by
    intro r
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
    simpa only [zero_add] using
      (MvPolynomial.isHomogeneous_C (Fin d) (M i (σ r) r)).mul (MvPolynomial.isHomogeneous_X F i)
  have hprod : (∏ r : Fin n, ∑ i : Fin d, MvPolynomial.C (M i (σ r) r) * MvPolynomial.X i).IsHomogeneous n := by
    have hp := MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun r : Fin n => ∑ i : Fin d, MvPolynomial.C (M i (σ r) r) * MvPolynomial.X i)
      (fun _ => 1) (fun r _ => h1 r)
    simpa using hp
  rw [Units.smul_def, zsmul_eq_mul]
  have hsign : (↑(Equiv.Perm.sign σ) : MvPolynomial (Fin d) F) = MvPolynomial.C (↑(Equiv.Perm.sign σ) : F) := by
    simp
  rw [hsign]
  simp only [Matrix.of_apply]
  simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (Fin d) _).mul hprod

private lemma det_mulLeft_matrix {F : Type*} [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    (LinearMap.mulLeft F A).det = A.det ^ n := by
  classical
  let e : Matrix (Fin n) (Fin n) F ≃ₗ[F] (Fin n × Fin n → F) :=
    { toFun := fun M p => M p.1 p.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f i j => f (i, j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let B : Module.Basis (Fin n × Fin n) F (Matrix (Fin n) (Fin n) F) :=
    (Pi.basisFun F (Fin n × Fin n)).map e.symm
  rw [← LinearMap.det_toMatrix B]
  have hmat : LinearMap.toMatrix B B (LinearMap.mulLeft F A) =
      Matrix.blockDiagonal (fun _ : Fin n => A) := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    rw [LinearMap.toMatrix_apply, Matrix.blockDiagonal_apply]
    have hB : ∀ p : Fin n × Fin n, B p = Matrix.single p.1 p.2 (1 : F) := by
      rintro ⟨i, j⟩
      ext r c
      rw [show B (i, j) = e.symm (Pi.single (M := fun _ : Fin n × Fin n => F) (i, j) 1) from by
        simp [B, Pi.basisFun_apply]]
      change Pi.single (M := fun _ : Fin n × Fin n => F) (i, j) (1 : F) (r, c) =
        Matrix.single i j (1 : F) r c
      rw [Matrix.single_apply]
      by_cases h1 : i = r ∧ j = c
      · rcases h1 with ⟨rfl, rfl⟩
        simp
      · rw [if_neg h1]
        have h2 : (r, c) ≠ (i, j) := fun h => h1 ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2.symm⟩
        exact Pi.single_eq_of_ne h2 _
    have hrepr : ∀ M : Matrix (Fin n) (Fin n) F, ∀ p : Fin n × Fin n, B.repr M p = M p.1 p.2 := by
      intro M p
      rfl
    rw [hrepr, LinearMap.mulLeft_apply, hB]
    simp only [Matrix.mul_apply, Matrix.single_apply]
    by_cases hj : j₁ = j₂
    · subst hj
      rw [if_pos rfl]
      rw [Finset.sum_eq_single i₂]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ i₂) h
    · rw [if_neg hj]
      refine Finset.sum_eq_zero fun k _ => ?_
      have : ¬ (i₂ = k ∧ j₂ = j₁) := fun h => hj h.2.symm
      simp [this]
  rw [hmat, Matrix.det_blockDiagonal]
  simp

private lemma exists_basis_first_one {k D : Type*} [Field k] [DivisionRing D] [Algebra k D]
    [FiniteDimensional k D] :
    ∃ (d : ℕ) (hd : 0 < d) (b : Module.Basis (Fin d) k D), b ⟨0, hd⟩ = 1 := by
  classical
  have h1ne : (1 : D) ≠ 0 := one_ne_zero
  have hli_set : LinearIndepOn k id ({(1 : D)} : Set D) := by
    rw [linearIndepOn_iff']
    intro s g hsub hsum i hi
    have hi1 : i = 1 := Set.mem_singleton_iff.mp (hsub hi)
    have hEq : s = {1} := by
      apply Finset.Subset.antisymm
      · intro x hx
        rw [Finset.mem_singleton]
        exact Set.mem_singleton_iff.mp (hsub hx)
      · intro x hx
        rw [Finset.mem_singleton] at hx
        rwa [hx, ← hi1]
    rw [hEq, Finset.sum_singleton, id_eq, smul_eq_zero] at hsum
    rw [hi1]
    exact hsum.resolve_right h1ne
  let B0 := Module.Basis.extend hli_set
  have hfin : Finite (hli_set.extend (Set.subset_univ _)) :=
    Module.Finite.finite_basis B0
  have : Fintype (hli_set.extend (Set.subset_univ _)) := Fintype.ofFinite _
  let d := Fintype.card (hli_set.extend (Set.subset_univ _))
  have h1mem : (1 : D) ∈ hli_set.extend (Set.subset_univ _) :=
    hli_set.subset_extend (Set.subset_univ _) (Set.mem_singleton 1)
  have hd : 0 < d := Fintype.card_pos_iff.mpr ⟨⟨1, h1mem⟩⟩
  let e0 := Fintype.equivFin (hli_set.extend (Set.subset_univ _))
  let idx0 : Fin d := e0 ⟨1, h1mem⟩
  let e : (hli_set.extend (Set.subset_univ _)) ≃ Fin d :=
    e0.trans (Equiv.swap idx0 ⟨0, hd⟩)
  refine ⟨d, hd, B0.reindex e, ?_⟩
  rw [Module.Basis.reindex_apply]
  have hsymm : e.symm ⟨0, hd⟩ = ⟨1, h1mem⟩ := by
    apply e.injective
    rw [Equiv.apply_symm_apply]
    simp [e, idx0]
  rw [hsymm]
  exact Module.Basis.extend_apply_self hli_set _

private lemma finrank_central_division_eq_one_ratFunc {K : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] (D : Type*) [DivisionRing D] [Algebra (RatFunc K) D]
    [Algebra.IsCentral (RatFunc K) D] [FiniteDimensional (RatFunc K) D] :
    Module.finrank (RatFunc K) D = 1 := by
  classical
  let k := RatFunc K
  let kbar := AlgebraicClosure k
  obtain ⟨d, hd, b, hb0⟩ := exists_basis_first_one (k := k) (D := D)
  have hfin_d : Module.finrank k D = d := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hsimp : IsSimpleRing (kbar ⊗[k] D) := isSimpleRing_baseChange_division
  have hfin_bar : FiniteDimensional kbar (kbar ⊗[k] D) := by
    have : Module.Finite k D := inferInstance
    infer_instance
  obtain ⟨n, hn_ne, ⟨φ⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed kbar (kbar ⊗[k] D)
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn_ne.out
  let b_bar : Module.Basis (Fin d) kbar (kbar ⊗[k] D) := b.baseChange kbar
  have hd_eq : d = n * n := by
    have h1 : Module.finrank kbar (kbar ⊗[k] D) = d := by
      rw [Module.finrank_eq_card_basis b_bar, Fintype.card_fin]
    have h2 : Module.finrank kbar (kbar ⊗[k] D) = Module.finrank kbar (Matrix (Fin n) (Fin n) kbar) :=
      φ.toLinearEquiv.finrank_eq
    rw [h1, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at h2
    exact h2
  by_contra hne1
  have hd_gt1 : 1 < d := by
    dsimp only [k] at hfin_d
    omega
  have hn_gt1 : 1 < n := by nlinarith
  have hnd : n < d := by nlinarith
  let Lmat : Fin d → Matrix (Fin d) (Fin d) k :=
    fun i => LinearMap.toMatrix b b (LinearMap.mulLeft k (b i))
  let R : MvPolynomial (Fin d) k :=
    (Matrix.of (fun r c : Fin d => ∑ i : Fin d, MvPolynomial.C (Lmat i r c) * MvPolynomial.X i)).det
  let Mmat : Fin d → Matrix (Fin n) (Fin n) kbar := fun i => φ ((1 : kbar) ⊗ₜ[k] b i)
  let N : MvPolynomial (Fin d) kbar :=
    (Matrix.of (fun r c : Fin n => ∑ i : Fin d, MvPolynomial.C (Mmat i r c) * MvPolynomial.X i)).det
  have hN_hom : N.IsHomogeneous n := det_linear_combo_isHomogeneous Mmat
  have hR_eval : ∀ x : Fin d → k, MvPolynomial.eval x R =
      (LinearMap.mulLeft k (∑ i : Fin d, x i • b i)).det := by
    intro x
    simp only [R, RingHom.map_det]
    rw [← LinearMap.det_toMatrix b]
    congr 1
    have hmul_sum : LinearMap.mulLeft k (∑ i : Fin d, x i • b i) =
        ∑ i : Fin d, x i • LinearMap.mulLeft k (b i) := by
      ext y
      simp [Finset.sum_mul]
    rw [hmul_sum, map_sum]
    ext r c
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul,
      MvPolynomial.eval_C, MvPolynomial.eval_X, Lmat, map_smul, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, mul_comm]
  have hR_map_eval : ∀ x : Fin d → kbar,
      MvPolynomial.eval x (MvPolynomial.map (algebraMap k kbar) R) =
      (LinearMap.mulLeft kbar (∑ i : Fin d, x i • ((1 : kbar) ⊗ₜ[k] b i))).det := by
    intro x
    rw [MvPolynomial.eval_map]
    simp only [R]
    have hmap_det : MvPolynomial.eval₂ (algebraMap k kbar) x
        (Matrix.of (fun r c : Fin d => ∑ i : Fin d, MvPolynomial.C (Lmat i r c) * MvPolynomial.X i)).det =
        (Matrix.of (fun r c : Fin d => ∑ i : Fin d, algebraMap k kbar (Lmat i r c) * x i)).det := by
      change (MvPolynomial.eval₂Hom (algebraMap k kbar) x) _ = _
      rw [RingHom.map_det]
      congr 1
      ext r c
      simp
    rw [hmap_det, ← LinearMap.det_toMatrix b_bar]
    congr 1
    have hmul_sum : LinearMap.mulLeft kbar (∑ i : Fin d, x i • ((1 : kbar) ⊗ₜ[k] b i)) =
        ∑ i : Fin d, x i • LinearMap.mulLeft kbar ((1 : kbar) ⊗ₜ[k] b i) := by
      ext y
      simp [Finset.sum_mul]
    rw [hmul_sum, map_sum]
    ext r c
    simp only [Matrix.of_apply, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hbase : ∀ i : Fin d,
        LinearMap.toMatrix b_bar b_bar (LinearMap.mulLeft kbar ((1 : kbar) ⊗ₜ[k] b i)) r c =
        algebraMap k kbar (Lmat i r c) := by
      intro i
      dsimp only [Lmat]
      rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
      have h1 : b_bar c = (1 : kbar) ⊗ₜ[k] b c := b.baseChange_apply kbar c
      rw [h1, LinearMap.mulLeft_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      have h2 : (1 : kbar) ⊗ₜ[k] (b i * b c) =
          ∑ j : Fin d, algebraMap k kbar (b.repr (b i * b c) j) • b_bar j := by
        conv_lhs => rw [← b.sum_repr (b i * b c)]
        rw [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [b.baseChange_apply kbar j, ← TensorProduct.smul_tmul, Algebra.smul_def,
          TensorProduct.smul_tmul', smul_eq_mul]
      rw [h2, map_sum]
      simp only [LinearMap.mulLeft_apply, Finsupp.coe_finsetSum, Finset.sum_apply,
        LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply, Module.Basis.repr_self,
        Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hbase i, mul_comm]
  have hN_eval : ∀ x : Fin d → kbar,
      MvPolynomial.eval x N = (∑ i : Fin d, x i • Mmat i).det := by
    intro x
    simp only [N, RingHom.map_det]
    congr 1
    ext r c
    simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]
  have hpow : MvPolynomial.map (algebraMap k kbar) R = N ^ n := by
    apply MvPolynomial.funext
    intro x
    rw [map_pow, hR_map_eval, hN_eval]
    let z : kbar ⊗[k] D := ∑ i : Fin d, x i • (1 ⊗ₜ[k] b i)
    let A : Matrix (Fin n) (Fin n) kbar := φ z
    have hA : A = ∑ i : Fin d, x i • Mmat i := by
      simp [A, z, Mmat, map_sum, map_smul]
    rw [← hA, ← det_mulLeft_matrix A]
    have hconj : LinearMap.mulLeft kbar A =
        φ.toLinearEquiv.toLinearMap.comp
          ((LinearMap.mulLeft kbar z).comp φ.toLinearEquiv.symm.toLinearMap) := by
      ext M
      simp [A]
    rw [hconj, LinearMap.det_conj]
  have hN_one : N.coeff (Finsupp.single ⟨0, hd⟩ n) = 1 := by
    let e0 : Fin d → kbar := Pi.single (M := fun _ : Fin d => kbar) ⟨0, hd⟩ 1
    have hev1 : MvPolynomial.eval e0 N = 1 := by
      rw [hN_eval]
      have hsum : ∑ i : Fin d, e0 i • Mmat i = 1 := by
        rw [Finset.sum_eq_single ⟨0, hd⟩]
        · simp [e0, Mmat, hb0, ← Algebra.TensorProduct.one_def]
        · intro i _ hi; simp [e0, Pi.single_eq_of_ne hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum, Matrix.det_one]
    have hev2 : MvPolynomial.eval e0 N = N.coeff (Finsupp.single ⟨0, hd⟩ n) := by
      rw [MvPolynomial.eval_eq']
      by_cases hmem : Finsupp.single ⟨0, hd⟩ n ∈ N.support
      · rw [Finset.sum_eq_single (Finsupp.single ⟨0, hd⟩ n)]
        · have hprod : ∏ i : Fin d, (e0 i) ^ ((Finsupp.single ⟨0, hd⟩ n) i) = 1 := by
            rw [Finset.prod_eq_single ⟨0, hd⟩]
            · simp [e0]
            · intro i _ hi
              rw [Finsupp.single_eq_of_ne hi, pow_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hprod, mul_one]
        · intro c hc hne
          have hw : Finsupp.weight 1 c = n := hN_hom (MvPolynomial.mem_support_iff.mp hc)
          have hex : ∃ i : Fin d, i ≠ ⟨0, hd⟩ ∧ c i ≠ 0 := by
            by_contra hall
            push Not at hall
            apply hne
            ext i
            by_cases hi : i = ⟨0, hd⟩
            · subst hi
              have hsum : ∑ j : Fin d, c j = n := by
                simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hw
              rw [Finset.sum_eq_single ⟨0, hd⟩] at hsum
              · simpa using hsum
              · intro j _ hj; exact hall j hj
              · intro h; exact absurd (Finset.mem_univ _) h
            · simp [Ne.symm hi, hall i hi]
          obtain ⟨i, hi_ne, hci⟩ := hex
          have hprod0 : ∏ j : Fin d, (e0 j) ^ (c j) = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
            rw [show e0 i = 0 from Pi.single_eq_of_ne hi_ne _, zero_pow hci]
          rw [hprod0, mul_zero]
        · intro h; exact absurd hmem h
      · rw [MvPolynomial.notMem_support_iff.mp hmem]
        refine Finset.sum_eq_zero fun c hc => ?_
        have hne : c ≠ Finsupp.single ⟨0, hd⟩ n := fun h => hmem (h ▸ hc)
        have hw : Finsupp.weight 1 c = n := hN_hom (MvPolynomial.mem_support_iff.mp hc)
        have hex : ∃ i : Fin d, i ≠ ⟨0, hd⟩ ∧ c i ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hne
          ext i
          by_cases hi : i = ⟨0, hd⟩
          · subst hi
            have hsum : ∑ j : Fin d, c j = n := by
              simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hw
            rw [Finset.sum_eq_single ⟨0, hd⟩] at hsum
            · simpa using hsum
            · intro j _ hj; exact hall j hj
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp [Ne.symm hi, hall i hi]
        obtain ⟨i, hi_ne, hci⟩ := hex
        have hprod0 : ∏ j : Fin d, (e0 j) ^ (c j) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          rw [show e0 i = 0 from Pi.single_eq_of_ne hi_ne _, zero_pow hci]
        rw [hprod0, mul_zero]
    rw [← hev2, hev1]
  have hdesc := descent_hom_root hn_pos hd N hN_hom hN_one R hpow
  choose ck hck using hdesc
  let Nk : MvPolynomial (Fin d) k := ∑ c ∈ N.support, MvPolynomial.monomial c (ck c)
  have hNk_map : MvPolynomial.map (algebraMap k kbar) Nk = N := by
    apply MvPolynomial.ext
    intro c
    rw [MvPolynomial.coeff_map]
    simp only [Nk, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hc : c ∈ N.support
    · rw [Finset.sum_eq_single c]
      · simp [hck c]
      · intro b _ hbc; simp [hbc]
      · intro h; exact absurd hc h
    · rw [Finset.sum_eq_zero]
      · rw [map_zero, MvPolynomial.notMem_support_iff.mp hc]
      · intro b hb
        have hbc : b ≠ c := fun h => hc (h ▸ hb)
        simp [hbc]
  have hNk_hom : Nk.IsHomogeneous n := by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun c hc => ?_
    have hw : Finsupp.weight 1 c = n := hN_hom (MvPolynomial.mem_support_iff.mp hc)
    intro β hβ
    rw [MvPolynomial.coeff_monomial] at hβ
    split_ifs at hβ with hEq
    · exact hEq ▸ hw
    · exact absurd rfl hβ
  obtain ⟨x, hx_ne, hx_zero⟩ := tsen_ratFunc hn_pos hnd Nk hNk_hom
  have hR_zero : MvPolynomial.eval x R = 0 := by
    apply (algebraMap k kbar).injective
    rw [map_zero]
    have h1 : algebraMap k kbar (MvPolynomial.eval x R) =
        MvPolynomial.eval (fun i => algebraMap k kbar (x i))
          (MvPolynomial.map (algebraMap k kbar) R) := by
      rw [MvPolynomial.eval_map]
      have hhe := MvPolynomial.hom_eval₂ R (RingHom.id k) (algebraMap k kbar) x
      rw [RingHom.comp_id] at hhe
      exact hhe
    have h2 : MvPolynomial.eval (fun i => algebraMap k kbar (x i)) N =
        algebraMap k kbar (MvPolynomial.eval x Nk) := by
      rw [← hNk_map, MvPolynomial.eval_map]
      have hhe := MvPolynomial.hom_eval₂ Nk (RingHom.id k) (algebraMap k kbar) x
      rw [RingHom.comp_id] at hhe
      exact hhe.symm
    rw [h1, hpow, map_pow, h2, hx_zero, map_zero, zero_pow (Nat.ne_of_gt hn_pos)]
  let u : D := ∑ i : Fin d, x i • b i
  have hu_ne : u ≠ 0 := by
    intro hu0
    apply hx_ne
    funext i
    have hrepr := congrArg (fun v => b.repr v i) hu0
    simp only [u, map_sum, map_smul, map_zero, Finsupp.coe_finsetSum, Finsupp.coe_smul,
      Finset.sum_apply, Pi.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hrepr
    exact hrepr
  have hdet_mul : (LinearMap.mulLeft k u).det * (LinearMap.mulLeft k u⁻¹).det = 1 := by
    rw [← LinearMap.det_comp]
    have hcomp : (LinearMap.mulLeft k u).comp (LinearMap.mulLeft k u⁻¹) = LinearMap.id := by
      ext y
      change u * (u⁻¹ * y) = y
      exact mul_inv_cancel_left₀ hu_ne y
    rw [hcomp, LinearMap.det_id]
  rw [hR_eval] at hR_zero
  rw [hR_zero, zero_mul] at hdet_mul
  exact zero_ne_one hdet_mul

private lemma isCentral_of_algEquiv_matrix {k : Type*} {A D : Type} [Field k] [Ring A] [Algebra k A]
    [Algebra.IsCentral k A] [Ring D] [Algebra k D] {m : ℕ} [NeZero m]
    (e : A ≃ₐ[k] Matrix (Fin m) (Fin m) D) :
    Algebra.IsCentral k D := by
  have : Algebra.IsCentral k (Matrix (Fin m) (Fin m) D) := Algebra.IsCentral.of_algEquiv k A _ e
  constructor
  intro z hz
  have hsc : Matrix.scalar (Fin m) z ∈ Subalgebra.center k (Matrix (Fin m) (Fin m) D) := by
    rw [Subalgebra.mem_center_iff]
    intro M
    ext i j
    simp only [Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    exact (Subalgebra.mem_center_iff.mp hz (M i j))
  have hmem := Algebra.IsCentral.out hsc
  rw [Algebra.mem_bot] at hmem
  obtain ⟨c, hc⟩ := hmem
  have h00 := congrFun (congrFun hc ⟨0, Nat.pos_of_ne_zero NeZero.out⟩) ⟨0, Nat.pos_of_ne_zero NeZero.out⟩
  simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq, Matrix.algebraMap_eq_diagonal] at h00
  rw [Algebra.mem_bot]
  exact ⟨c, h00⟩

private lemma subsingleton_brauerGroup_ratFunc {K : Type} [Field K] [CharZero K] [IsAlgClosed K] :
    Subsingleton (BrauerGroup.{0, 0} (RatFunc K)) := by
  let k := RatFunc K
  let kCSA : CSA.{0, 0} k :=
    { carrier := k
      isCentral := Algebra.IsCentral.self k
      isSimple := (isSimpleRing_iff_isField k).mpr (Field.toIsField k)
      fin_dim := inferInstance }
  have hall : ∀ A : CSA.{0, 0} k, IsBrauerEquivalent A kCSA := by
    intro A
    have : IsArtinianRing A := IsArtinianRing.of_finite k A
    obtain ⟨m, hm_ne, D, hDiv, hAlg, hFin, ⟨e⟩⟩ :=
      IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite k A
    have hCent : Algebra.IsCentral k D := isCentral_of_algEquiv_matrix e
    have hdim : Module.finrank k D = 1 := finrank_central_division_eq_one_ratFunc D
    have hbij : Function.Bijective (Algebra.ofId k D) := by
      refine ⟨(Algebra.ofId k D).injective, ?_⟩
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (Algebra.ofId k D).toLinearMap)
        (by rw [Module.finrank_self, hdim])).mp (Algebra.ofId k D).injective
    let eD : D ≃ₐ[k] k := (AlgEquiv.ofBijective (Algebra.ofId k D) hbij).symm
    let e1 : Matrix (Fin 1) (Fin 1) A ≃ₐ[k] A :=
      { toFun := fun M => M 0 0
        invFun := fun a _ _ => a
        left_inv := fun M => by
          ext i j
          rw [Fin.eq_zero i, Fin.eq_zero j]
        right_inv := fun _ => rfl
        map_mul' := fun M N => by simp [Matrix.mul_apply]
        map_add' := fun _ _ => rfl
        commutes' := fun _ => by simp [Matrix.algebraMap_eq_diagonal] }
    let eM : Matrix (Fin 1) (Fin 1) A ≃ₐ[k] Matrix (Fin m) (Fin m) k :=
      e1.trans (e.trans (eD.mapMatrix))
    exact ⟨1, m, one_ne_zero, hm_ne.out, ⟨eM⟩⟩
  constructor
  intro x y
  induction x using Quotient.inductionOn with
  | h A =>
    induction y using Quotient.inductionOn with
    | h B =>
      apply Quotient.sound
      exact IsBrauerEquivalent.trans (hall A) (IsBrauerEquivalent.symm (hall B))

/-! ### Part 5: Quadratic abelian Galois extension of RatFunc (AlgebraicClosure ℚ) -/

private lemma ratFunc_X_not_square {K : Type*} [Field K] :
    ∀ r : RatFunc K, r ^ 2 ≠ RatFunc.X := by
  intro r hr
  obtain ⟨⟨a, ⟨b, hb⟩⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial K)) r
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hEq : algebraMap (Polynomial K) (RatFunc K) (a ^ 2) =
      algebraMap (Polynomial K) (RatFunc K) (Polynomial.X * b ^ 2) := by
    rw [map_pow, map_mul, map_pow, RatFunc.algebraMap_X]
    have h1 : r * algebraMap (Polynomial K) (RatFunc K) b =
        algebraMap (Polynomial K) (RatFunc K) a := hab
    calc (algebraMap (Polynomial K) (RatFunc K) a) ^ 2
        = (r * algebraMap (Polynomial K) (RatFunc K) b) ^ 2 := by rw [← h1]
      _ = r ^ 2 * (algebraMap (Polynomial K) (RatFunc K) b) ^ 2 := by ring
      _ = RatFunc.X * (algebraMap (Polynomial K) (RatFunc K) b) ^ 2 := by rw [hr]
  have hpoly : a ^ 2 = Polynomial.X * b ^ 2 := RatFunc.algebraMap_injective K hEq
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hpoly
    exact mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 hb0) hpoly.symm
  have hdeg := congrArg Polynomial.natDegree hpoly
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hb0),
    Polynomial.natDegree_X, Polynomial.natDegree_pow] at hdeg
  omega

private lemma irreducible_X_sq_sub_ratFunc_X {K : Type*} [Field K] :
    Irreducible (Polynomial.X ^ 2 - Polynomial.C (RatFunc.X : RatFunc K)) := by
  have hdeg : (Polynomial.X ^ 2 - Polynomial.C (RatFunc.X : RatFunc K)).natDegree = 2 := by
    simp
  have hmonic : (Polynomial.X ^ 2 - Polynomial.C (RatFunc.X : RatFunc K)).Monic :=
    Polynomial.monic_X_pow_sub_C _ (by norm_num)
  have hne0 : (Polynomial.X ^ 2 - Polynomial.C (RatFunc.X : RatFunc K)) ≠ 0 := hmonic.ne_zero
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    have ha0 : a ≠ 0 := fun h => hne0 (by rw [hab, h, zero_mul])
    have hb0 : b ≠ 0 := fun h => hne0 (by rw [hab, h, mul_zero])
    have hd : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
    by_cases ha : a.natDegree = 0
    · left
      have haC := Polynomial.eq_C_of_natDegree_eq_zero ha
      have hc0 : a.coeff 0 ≠ 0 := fun h => ha0 (by rw [haC, h, map_zero])
      rw [haC]
      exact (Ne.isUnit hc0).map Polynomial.C
    · by_cases hb : b.natDegree = 0
      · right
        have hbC := Polynomial.eq_C_of_natDegree_eq_zero hb
        have hc0 : b.coeff 0 ≠ 0 := fun h => hb0 (by rw [hbC, h, map_zero])
        rw [hbC]
        exact (Ne.isUnit hc0).map Polynomial.C
      · exfalso
        have ha1 : a.natDegree = 1 := by omega
        have hlc : a.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr ha0
        let r : RatFunc K := -a.coeff 0 / a.leadingCoeff
        have haroot : a.eval r = 0 := by
          have ha_eq : a = Polynomial.C a.leadingCoeff * Polynomial.X + Polynomial.C (a.coeff 0) := by
            ext m
            rcases m with _ | _ | m
            · simp
            · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
              simp only [Polynomial.coeff_zero_eq_eval_zero]
              rw [Polynomial.leadingCoeff, ha1]
              simp
            · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
              have hgt : a.natDegree < m + 2 := by omega
              simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
          conv_lhs => rw [ha_eq]
          simp only [r, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          field_simp [hlc]
          ring
        have hproot : (Polynomial.X ^ 2 - Polynomial.C (RatFunc.X : RatFunc K)).eval r = 0 := by
          rw [hab, Polynomial.eval_mul, haroot, zero_mul]
        simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C] at hproot
        exact ratFunc_X_not_square r (sub_eq_zero.mp hproot)

private lemma exists_abelian_galois_quad {k : Type} [Field k] [CharZero k]
    (a : k) (hnsq : ∀ r : k, r ^ 2 ≠ a)
    (hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.C a)) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : IsGalois k L),
      (¬ Function.Surjective (algebraMap k L)) ∧
      (∀ σ τ : L ≃ₐ[k] L, σ.trans τ = τ.trans σ) := by
  have : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C a)) := ⟨hirr⟩
  let p : Polynomial k := Polynomial.X ^ 2 - Polynomial.C a
  let L := AdjoinRoot p
  let α : L := AdjoinRoot.root p
  have hα_sq : α ^ 2 = algebraMap k L a := by
    have h0 := AdjoinRoot.eval₂_root p
    simp only [p, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h0
    exact sub_eq_zero.mp h0
  have hsplit : Polynomial.IsSplittingField k L p := by
    refine ⟨?_, ?_⟩
    · have hfac : p.map (algebraMap k L) =
          (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C (-α)) := by
        simp only [p, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
        rw [← hα_sq, map_pow, map_neg]
        ring
      rw [hfac]
      exact (Polynomial.Splits.X_sub_C α).mul (Polynomial.Splits.X_sub_C (-α))
    · have hroot_mem : α ∈ p.rootSet L := by
        rw [Polynomial.mem_rootSet_of_ne hirr.ne_zero]
        exact AdjoinRoot.eval₂_root p
      have hα_in : α ∈ Algebra.adjoin k (p.rootSet L) :=
        Algebra.subset_adjoin hroot_mem
      have hall_in : ∀ x : L, x ∈ Algebra.adjoin k (p.rootSet L) := by
        intro x
        induction x using AdjoinRoot.induction_on with
        | ih f =>
          induction f using Polynomial.induction_on with
          | C c =>
            change algebraMap k L c ∈ _
            exact Subalgebra.algebraMap_mem _ c
          | add f₁ f₂ ih₁ ih₂ =>
            rw [map_add]
            exact Subalgebra.add_mem _ ih₁ ih₂
          | monomial n c ih =>
            rw [pow_succ, ← mul_assoc, map_mul]
            exact Subalgebra.mul_mem _ ih hα_in
      rw [eq_top_iff]
      intro x _
      exact hall_in x
  have : FiniteDimensional k L := (AdjoinRoot.powerBasis hirr.ne_zero).finite
  have : Normal k L := Normal.of_isSplittingField p
  have : IsGalois k L := ⟨⟩
  have hnot_surj : ¬ Function.Surjective (algebraMap k L) := by
    intro hsurj
    obtain ⟨r, hr⟩ := hsurj α
    have hr2 : r ^ 2 = a := by
      apply (algebraMap k L).injective
      rw [map_pow, hr, hα_sq]
    exact hnsq r hr2
  have hab : ∀ σ τ : L ≃ₐ[k] L, σ.trans τ = τ.trans σ := by
    have hpm : ∀ σ : L ≃ₐ[k] L, σ α = α ∨ σ α = -α := by
      intro σ
      have hsq : (σ α) ^ 2 = α ^ 2 := by
        rw [← map_pow, hα_sq, AlgEquiv.commutes]
      have hfac : (σ α - α) * (σ α + α) = 0 := by linear_combination hsq
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
    intro σ τ
    apply AlgEquiv.coe_toAlgHom_injective
    apply AdjoinRoot.algHom_ext
    change τ (σ α) = σ (τ α)
    rcases hpm σ with hσ | hσ <;> rcases hpm τ with hτ | hτ <;> simp [hσ, hτ]
  exact ⟨L, inferInstance, inferInstance, inferInstance, hnot_surj, hab⟩

end OMA.P_mo_266982

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_266982.main) := by
  intro hmain
  obtain ⟨L, _, _, _, hnot_surj, hab⟩ :=
    OMA.P_mo_266982.exists_abelian_galois_quad (k := RatFunc (AlgebraicClosure ℚ))
      RatFunc.X OMA.P_mo_266982.ratFunc_X_not_square
      OMA.P_mo_266982.irreducible_X_sq_sub_ratFunc_X
  have hnt : Nontrivial (BrauerGroup.{0, 0} (RatFunc (AlgebraicClosure ℚ))) :=
    hmain (RatFunc (AlgebraicClosure ℚ)) L hnot_surj hab
  have hsub : Subsingleton (BrauerGroup.{0, 0} (RatFunc (AlgebraicClosure ℚ))) :=
    OMA.P_mo_266982.subsingleton_brauerGroup_ratFunc
  exact not_nontrivial (BrauerGroup.{0, 0} (RatFunc (AlgebraicClosure ℚ))) hnt

